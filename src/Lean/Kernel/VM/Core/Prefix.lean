/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.DirectMinor
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Batch
import all Lean.Kernel.VM.Refinement.ChunkCode
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! A list literal may use a helper that prepends several elements at once.
Unfold the helper and accumulate its literal elements in a single array. -/

namespace Lean.Kernel.VM.Core.Prefix
open Lean Refinement

variable {env : Decls} {e : Expr}

@[inline] def number (std : Numerals env) : (a : @& Expr) →
    Option {n : Nat // Scalar.bounded n ∧ ∀ ρ : Locals,
      Returns (context env) (ρ.read a) [] (.nat n)}
  | .lit (.natVal n) =>
    if h : Scalar.bounded n then some ⟨n,h,fun _ => ⟨1,rfl⟩⟩ else none
  | .app (.app (.app (.const ``OfNat.ofNat [.zero]) t) (.lit (.natVal n)))
      (.app (.const ``instOfNatNat []) (.lit (.natVal j))) =>
    if h : Scalar.bounded n ∧ n = j then
      some ⟨n,h.1,fun ρ => by rw [← h.2]; exact std.readOf ρ n t ⟨1,rfl⟩⟩
    else none
  | _ => none

@[inline] def word (std : Numerals env) (ok : Word.checkNat (context env)) :
    (x : @& Expr) → Option {v : Value // ∀ p : Program, Packed.Cell (contextAt env p) Word.ty v x}
  | .app (.app (.const ``BitVec.ofNat []) width) arg => do
    let ⟨w,_,hw⟩ ← number std width
    if let some maxExp := env.maxExponent? then guard (w ≤ maxExp)
    let ⟨n,small,hn⟩ ← number std arg
    return ⟨Scalar.bits w n,fun p ρ _ => by
      have ha := ρ.read_closed width
      exact Word.ofNat (c := contextAt env p) (by change 1048576 * 8 ≤ 134217728; decide) ok
        (Soundness.slots_closed ha (ρ.read_closed arg) ha ha ha ha ha) (hw ρ) (hn ρ) small⟩
  | _ => none

def literal (std : Option (PLift (Numerals env))) (ok : Word.checkNat (context env))
    (e : Expr) : Option (Emitter env e) := do
  let some ⟨std⟩ := std | none
  let ⟨.nat v,cell⟩ ← word std ok e | none
  return fun _ ds =>
    some (.scalar ds (.lit (.natVal v)) Word.ty .refl fun p _ _ => by
      apply NatCode.ofSucc
      intro _ ρ _ _ _ s valid
      rw [eval.eq_def]
      apply Realizes.tick
      exact fun _ => ⟨cell p ρ s,valid⟩)

structure Segment (env : Decls) (e : Expr) where
  values : Array Value
  tail : Expr
  valid : ∀ p : Program, Chunk.Prefix (contextAt env p) Word.ty values.toList e tail

abbrev Layout (env : Decls) (p : Program) (s : Store) :=
  ArrayOps.Spine (contextAt env p).model
    (fun x u => (Word.ty.rep (contextAt env p)).holds (x,s) u)

def Before (env : Decls) (xs : Array Value) (e : Expr)
    (tail : Locals → Spec.Term) : Prop :=
  ∀ (p : Program) (ρ : Locals) (s : Store) ⦃more r⦄, Layout env p s more r (tail ρ) →
    Layout env p s (xs.toList ++ more) r (ρ.read e)

theorem atSlot {args : List Expr} {i : Nat} {a : Expr} (hit : args.toArray[i]? = some a)
    (ρ : Locals) : (Batch.bindings ρ .empty args).read (.bvar i) = ρ.read a := by
  change (Batch.bindings ρ .empty args).subst i = _
  rw [Batch.bindingAt,show args[i]? = some a by simpa using hit]

-- Interpret the helper's variables directly in its argument array.
def block (std : Numerals env) (ok : Word.checkNat (context env))
    (list : Packed.checkList (context env)) (args : List Expr) (table : @& Array Expr)
    (eq : table = args.toArray) (t : @& Expr) (xs : Array Value)
    (before : Before env xs e fun ρ => (Batch.bindings ρ .empty args).read t) :
    Option (Segment env e) :=
  match t with
  | .app (.app (.app (.const ``List.cons [u]) α) (.bvar i)) tail => do
    match hit : table[i]? with
    | none => none
    | some a =>
      let ⟨v,hv⟩ ← word std ok a
      block std ok list args table eq tail (xs.push v) fun p ρ s more r layout => by
        rw [Array.toList_push, List.append_assoc, List.singleton_append]
        apply before p ρ s
        let σ := Batch.bindings ρ .empty args
        have h : σ.read (.bvar i) = ρ.read a := atSlot (eq ▸ hit) ρ
        refine .cons (v := σ.read (.bvar i)) ?_ (σ.read_closed _) (σ.read_closed tail) ?_ layout
        · rw [h]; exact hv p ρ s
        · simp only [Packed.checkList,Bool.and_eq_true,decide_eq_true_eq] at list
          exact Soundness.run_ok (ctx := (contextAt env p).model) (c := [])
            (Packed.closed σ α (.bvar i) tail) (by simp [Soundness.holds]) list.2 ⟨0,fun _ _ => rfl⟩
  | .bvar i => do
    match hit : table[i]? with
    | none => none
    | some tail =>
      return ⟨xs,tail,fun p ρ s _ _ layout =>
        before p ρ s (by dsimp only; rw [atSlot (args := args) (i := i) (a := tail) (eq ▸ hit) ρ]; exact layout)⟩
  | _ => none

-- Traverse the spine from the last argument to the first, the order in
-- which the helper's body addresses its binders.
def arguments (name : Name) (k : Nat) (t : @& Expr) (acc : Array Expr) :
    Option {as : Array Expr // ∀ ρ : Locals,
      apps (ρ.read t) (acc.toList.reverse.map ρ.read) =
      apps (.const name k) (as.toList.reverse.map ρ.read)} :=
  go t acc (fun _ => rfl)
where
  go (x : @& Expr) (ys : Array Expr)
      (step : ∀ ρ : Locals, apps (ρ.read t) (acc.toList.reverse.map ρ.read) =
        apps (ρ.read x) (ys.toList.reverse.map ρ.read)) :
      Option {as : Array Expr // ∀ ρ : Locals,
        apps (ρ.read t) (acc.toList.reverse.map ρ.read) =
        apps (.const name k) (as.toList.reverse.map ρ.read)} :=
    match x with
    | .app f a => go f (ys.push a) fun ρ => by
      rw [step ρ]
      simp only [Array.toList_push,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.map_cons]
      rfl
    | .const n us =>
      if h : n = name ∧ us.length = k then
        some ⟨ys,fun ρ => by rw [step ρ,← h.1,← h.2]; rfl⟩
      else none
    | _ => none

structure Helper (env : Decls) where
  name : Name
  levels : Nat
  arity : Nat
  body : Expr
  reduce : ∀ (args : Array Expr), args.size = arity → ∀ ρ : Locals,
    Reduces (context env) (apps (.const name levels) (args.toList.reverse.map ρ.read))
      ((Batch.bindings ρ .empty args.toList).read body)

def helper {n k d} (info : SafeDefinition (context env) n k d) : Option (Helper env) := do
  let arity := d.value.getNumHeadLambdas
  match hit : DirectMinor.peel arity d.value with
  | none => none
  | some body =>
    return ⟨n,k,arity,body,by
      intro vs size ρ
      have h := DirectMinor.peelBeta (f := d.value) (b := body) (xs := vs.toList.reverse)
        (by simpa [size] using hit) ρ .empty
      rw [List.reverse_reverse] at h
      exact (info.unfold.applyMany _).trans (Reduces.betaMany h)⟩

def collect (std : Numerals env) (ok : Word.checkNat (context env))
    (list : Packed.checkList (context env)) (plan : Option (Helper env)) (fuel : Nat) (t : @& Expr)
    (xs : Array Value) (before : ∀ p : Program, Chunk.Prefix (contextAt env p) Word.ty xs.toList e t) :
    Option (Segment env e) :=
  match fuel, t with
  | 0, _ => none
  | k+1, .app (.app (.app (.const ``List.cons [_]) α) a) tail => do
    let some ⟨v,hv⟩ := word std ok a | return ⟨xs,_,before⟩
    collect std ok list plan k tail (xs.push v) fun p ρ s more r layout => by
      rw [Array.toList_push, List.append_assoc, List.singleton_append]
      exact before p ρ s (Chunk.Prefix.cons (c := contextAt env p) (a := α) list (hv p) .empty ρ s layout)
  | k+1, t => do
    let some plan := plan | return ⟨xs,t,before⟩
    let some ⟨vs,source⟩ := arguments plan.name plan.levels t #[] | return ⟨xs,t,before⟩
    if h : vs.size = plan.arity then
      let seg ← block (e := e) std ok list vs.toList vs (by simp) plan.body xs fun p ρ s more r layout => by
        apply before p ρ s
        refine layout.lift fun _ ret => ?_
        have eq : ρ.read t = apps (.const plan.name plan.levels) (vs.toList.reverse.map ρ.read) := source ρ
        rw [eq]
        exact ((plan.reduce vs h ρ) (.of_gives ret)).gives
      collect std ok list (some plan) k seg.tail seg.values seg.valid
    else none

def suffix (ok : Packed.checkList (context env)) (next : Lower env) : Lower env :=
    fun Γ t ds =>
  match t with
  | .app (.const ``List.nil [_]) _ =>
    some (.scalar ds (.list #[]) (.list Word.ty) .refl fun _ _ _ => Packed.list ok .nil)
  | tail => next Γ tail ds

def emit (next : Lower env) (n : Name) (Γ : List Slot) (seg : Segment env e)
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  if pos : 0 < seg.values.size then
    let x ← next Γ seg.tail ds
    let ⟨ty,hx⟩ ← x.list?
    if eq : ty = Word.ty then
      let d : Decl := ⟨n,1,1,0,.prim (.chunk seg.values),false⟩
      return .scalar (x.decls.push d) (.call x.decls.size #[x.code]) (.chunk Word.ty)
        (x.grows.trans (.push d)) fun p fields hp => by
          obtain ⟨lt,atIndex⟩ := hp.last
          exact Chunk.code lt (by rw [atIndex]) ⟨_,_,by rw [atIndex]⟩ pos (seg.valid p)
            (eq ▸ hx p fields ((Extends.push d).trans hp))
    else none
  else none

-- Keep the suffix as an ordinary expression. The same bvar may serve as
-- the tail of several independent literal prefixes.
def direct (std : Option (PLift (Numerals env)))
    (wordOK : Thunk (Decidable (Word.checkNat (context env) = true)))
    (listOK : Thunk (Decidable (Packed.checkList (context env) = true))) (next : Lower env) :
    Lower env := fun Γ e ds => do
  let .isTrue ok := wordOK.get | none
  let .isTrue list := listOK.get | none
  let seg ← collect (e := e) (← std).down ok list none 100000 e #[] (fun _ => .empty)
  guard (2 ≤ seg.values.size)
  emit (suffix list next) ``List.cons Γ seg ds

def consBody : (@& Expr) → Bool
  | .lam _ _ b _ | .mdata _ b => consBody b
  | e => e.isAppOfArity ``List.cons 3

@[inline] def lower {n k d} (std : Option (PLift (Numerals env)))
    (defn : SafeDefinition (context env) n k d) (next : Lower env) : Lower env := fun Γ e ds => do
  guard (consBody d.value)
  let info ← std
  if ok : Word.checkNat (context env) ∧ Packed.checkList (context env) then
    let plan ← helper defn
    let seg ← collect (e := e) info.down ok.1 ok.2 (some plan) 100000 e #[] (fun _ => .empty)
    emit next n Γ seg ds
  else none

end Lean.Kernel.VM.Core.Prefix
