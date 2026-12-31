/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Definition
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Literal
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ListCopy
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Drop a known number of cells before compiling a literal list, including let-bound tails. -/

namespace Lean.Kernel.VM.Core.DropLiteral
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}

-- The omitted cells serve only as witnesses for the source spine.
def Prefix (env : Decls) (n : Nat) (t u : Spec.Term) : Prop :=
  ∀ (p : Program) (ty : ScalarType) (vs : List Value),
    (∀ s, ArrayOps.Spine (context env).model (fun x z => (ty.rep (contextAt env p)).holds (x,s) z)
      vs none u) →
    ∀ s, ArrayOps.Spine (context env).model (fun x z => (ty.rep (contextAt env p)).holds (x,s) z)
      (List.replicate n (.stuck ``List.drop) ++ vs) none t

theorem Prefix.trans {a b d n m}
    (h : Prefix env n a b) (g : Prefix env m b d) : Prefix env (n+m) a d := by
  intro p ty vs l
  simpa only [← List.replicate_append_replicate,List.append_assoc] using h p ty _ (g p ty vs l)

theorem Prefix.expand {a b d n}
    (h : Prefix env n b d) (r : Reduces (context env) a b) : Prefix env n a d := by
  intro p ty vs l s
  exact (h p ty vs l s).lift fun _ x => (r (Returns.of_gives x)).gives

theorem Prefix.cons {n : Nat} {ρ : Locals} {a x t : Expr} {u} {z : Spec.Term}
    (h : Prefix env n (ρ.read t) z) (ok : Packed.checkList (context env)) :
    Prefix env (n+1) (ρ.read (.app (.app (.app (.const ``List.cons [u]) a) x) t)) z := by
  intro p ty vs l
  rw [List.replicate_succ,List.cons_append]
  exact Packed.cons (c := contextAt env p) (P := ty.rep (contextAt env p)) (a := a)
    (x := x) (t := t) (u := u) (ρ := ρ) ok (fun s => ty.stuck _ s _ _) (h p ty vs l)

theorem unlet {ρ : Locals} {nm t a b nd} :
    Reduces (context env) ((ρ.bind a).read b) (ρ.read (.letE nm t a b nd)) := by
  intro args v h
  obtain ⟨_|k,h⟩ := h
  · contradiction
  refine ⟨k,?_⟩
  simpa only [Spec.eval,Locals.read,Spec.read,Spec.step,Soundness.read_push b ρ.subst ρ.closed,Locals.bind,Locals.push] using h

-- A positive remainder reports a variable tail or the end of the literal.
structure Cut (env : Decls) (n : Nat) (e : Expr) where
  rest : Nat
  expr : Expr
  le : rest ≤ n
  valid : ∀ ρ : Locals, Prefix env (n-rest) (ρ.read e) (ρ.read expr)

def trim (ok : Packed.checkList (context env)) (n : Nat) (e : Expr)
    (fuel := 1024) : Option (Cut env n e) := do
  let k+1 := fuel | none
  match (dependent := true) n, e with
  | 0, e => return ⟨0,e,by omega,fun _ _ _ _ l => l⟩
  | n+1, .app (.const ``List.nil [u]) α =>
    return ⟨n+1,.app (.const ``List.nil [u]) α,Nat.le_refl _,fun _ => by
      rw [Nat.sub_self]; exact fun _ _ _ l => l⟩
  | n+1, .bvar i => return ⟨n+1,.bvar i,Nat.le_refl _,fun _ => by
      rw [Nat.sub_self]; exact fun _ _ _ l => l⟩
  | n+1, .app (.app (.app (.const ``List.cons [u]) a) x) t =>
    let ⟨r,y,le,h⟩ ← trim ok n t k
    return ⟨r,y,by omega,fun ρ => by
      rw [show n+1-r=n-r+1 by omega]
      exact (h ρ).cons ok⟩
  | n+1, .letE nm t a b nd =>
    let ⟨r,y,le,h⟩ ← trim ok (n+1) b k
    match (dependent := true) y with
    | .bvar 0 =>
      let ⟨s,z,ls,hz⟩ ← trim ok r a k
      return ⟨s,z,by omega,fun ρ => by
        rw [show n+1-s=(n+1-r)+(r-s) by omega]
        exact ((h (ρ.bind a)).trans (hz ρ)).expand .letE⟩
    | .bvar (i+1) =>
      return ⟨r,.bvar i,le,fun ρ => (h (ρ.bind a)).expand .letE⟩
    | y =>
      guard (r == 0)
      return ⟨r,.letE nm t a y nd,le,fun ρ => by
        apply Prefix.expand _ Reduces.letE
        intro p ty vs l
        exact h (ρ.bind a) p ty vs fun s =>
          (l s).lift fun _ x => (unlet (env := env) (Returns.of_gives x)).gives⟩
  | _, _ => none
termination_by structural fuel

theorem run {p : Program} {α i e y : Expr} {n id code ty u}
    (checked : Derive.Loop.detect? (context env).env (context env).limit ``List.drop 1 = some .drop)
    (cut : ∀ ρ : Locals, ∃ σ : Locals, Prefix env n (ρ.read e) (σ.read y))
    (index : NatCode (contextAt env p) p Γ (.lit (.natVal n)) i .nat)
    (entry : Nullary p id code)
    (source : NatCode (contextAt env p) p [] code y (.list ty)) :
    NatCode (contextAt env p) p Γ (.call id #[])
      (.app (.app (.app (.const ``List.drop [u]) α) i) e) (.list ty) := by
  constructor
  intro args ρ limit slots d s valid live
  obtain ⟨σ,h⟩ := cut ρ
  obtain ⟨res,prev⟩ := Realizes.nullary (d := d) (env := args) valid entry
    (source.sound limit (Slots.noVars _ σ)) (ScalarType.list ty).independent live
  refine ⟨?_,prev⟩
  rcases res with ⟨vs,eq,src⟩ | why
  · have full := h p ty vs src
    let padded := List.replicate n (Value.stuck ``List.drop) ++ vs
    have sound := drop_sound (c := contextAt env p) (ty := ty) (w := packList padded) checked limit
      (ρ.read_closed α) (ρ.read_closed i) (ρ.read_closed e)
      (index.literalAt limit slots (eval p d args (.call id #[]) s).2) (.inl ⟨_,rfl,full⟩)
    rw [Refinement.drop,drop_eq,show padded.drop n = vs by simp [padded]] at sound
    rw [← eq] at sound
    exact sound
  · exact .inr why

def expose (env : Decls) (e : Expr) :
    Option {x : Expr // ∀ ρ : Locals, ∃ σ : Locals, Reduces (context env) (ρ.read e) (σ.read x)} := do
  if e.isLet || e.isAppOf ``List.cons then return ⟨e,fun ρ => ⟨ρ,.refl⟩⟩
  let ⟨.const n us,args,src⟩ := site e [] | none
  let ⟨d,h⟩ ← definition? env n us.length
  have read : ∀ ρ : Locals, ρ.read e = apps (.const n us.length) (args.map ρ.read) := src
  if noArgs : args = [] then
    return ⟨d.value,fun ρ => ⟨.empty,by
      rw [read,noArgs]
      exact h.unfold⟩⟩
  let p ← projectionArgs d.value args
  let ⟨x,red⟩ ← constantProjection env h p
  return ⟨x,fun ρ => ⟨.empty,by
    rw [read]
    exact red ρ⟩⟩

-- While preserving the spine, omit elements the surrounding take never inspects.
def skipTail (ok : Packed.checkList (context env)) (next : Lower env) : Lower env :=
    fun Γ e ds => do
  let ⟨r,t,_,good⟩ ← trim ok 1024 e
  let pad := List.replicate (1024 - r) (Value.stuck ``List.drop)
  let y ← (match t with
    | .app (.const ``List.nil [_]) _ =>
      some (.scalar ds (.list #[]) (.list .bottom) .refl fun _ _ _ => Packed.list ok .nil)
    | .bvar i => next Γ (.bvar i) ds
    | _ => none : Option (Output env Γ t ds))
  let ⟨some (.list ty),kind⟩ := (⟨y.data?,rfl⟩ : {v // y.data? = v}) | none
  let f := pad.foldr (fun x xs => Value.ctor ``List.cons 1 #[x,xs])
  let d : Decl := ⟨.anonymous,1,1,0,.prim (.unary f),false⟩
  return .scalar (y.decls.push d) (.call y.decls.size #[y.code]) (.list ty)
    (y.grows.trans (.push d)) fun p fields keep => by
      obtain ⟨lt,atIndex⟩ := keep.last
      have arg := y.data kind p fields ((Extends.push d).trans keep)
      apply NatCode.ofSucc
      intro vs ρ limit bindings depth s valid
      refine Realizes.unaryPrim (f := f) valid lt ⟨_,_,by rw [atIndex]⟩
        (fun _ h => Realizes.demandOfEval (ty := .list ty) h (arg.ready limit bindings)) ?_
      intro v u h
      rcases h with ⟨xs,eq,l⟩|⟨why,eq⟩
      · change v = packList xs at eq
        subst v
        refine .inl ⟨pad ++ xs,?_,good ρ p ty xs l⟩
        have result : f (packList xs) = packList (pad ++ xs) := by
          simp only [packList,List.foldr_append,f]
        cases xs <;> exact result
      · change v = .stuck why at eq
        subst v
        exact .inr ⟨why,rfl⟩

-- A let-bound suffix contributes only the cells still needed after its body.
def window (list : PackedListCheck env) (ok : Packed.checkList (context env))
    (next : Lower env) (take : Nat) (fuel := 1024) : Lower env := fun Γ e ds =>
  match fuel, take, e with
  | _, _, .bvar i => next Γ (.bvar i) ds
  | _, 0, e => skipTail ok next Γ e ds
  | k+1, n+1, .letE _ _ a b _ => do
    let ⟨r,t,_,_⟩ ← trim ok (n+1) b
    guard (r == 0 || t == .bvar 0)
    let x ← window list ok next r k Γ a ds
    let y ← window list ok next (n+1) k (x.result.slot :: Γ) b x.decls
    return .letE x y
  | k+1, n+1, .app f tail =>
    Core.cons list (fun Γ v ds =>
      if v == tail then window list ok next n k Γ v ds
      -- A retained element must not itself inspect a tail we skip.
      else if v.hasLooseBVars then none else next Γ v ds)
      (fun _ _ _ => none) Γ (.app f tail) ds
  | _, _, _ => none
termination_by structural fuel

def drop (take : Option Nat) (checks : ListChecks env) (list : PackedListCheck env)
    (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.const ``List.drop [u]) α) i) xs => do
    guard (i.isRawNatLit || i.isAppOf ``OfNat.ofNat)
    let ⟨source,red⟩ ← expose env xs
    guard (source.isLet || source.isAppOf ``List.cons)
    -- A projected field may already be compiled. Let the ordinary drop
    -- reuse its declaration instead of compiling the suffix a second time.
    if xs.isApp && !xs.isAppOf ``List.cons then
      let key := Name.num .anonymous source.hash.toNat
      if let t :: _ := ds.index.getD key.hash [] then
        if t.name == key && t.rank ≤ ds.limit && t.source == source &&
            (t.result matches .data (.list ..) | .data (.chunk ..)) then none
    let x ← next Γ i ds
    let ⟨.lit (.natVal n),eq⟩ := (⟨x.code,rfl⟩ : {v : Code // x.code = v}) | none
    let .isTrue standard := list.get | none
    let .isTrue ok := checks.drop.get | none
    let ⟨0,out,_,good⟩ ← trim standard n source | none
    guard (!out.hasLooseBVars)
    let f : Frame env Γ [] out [] x.decls := ⟨x.decls,[],[],out,.refl,rfl,fun _ _ _ => .nil⟩
    if let some count := take then
      -- Flat literals already use a compact list instruction.
      guard (out.isLet && count > 0)
      let ⟨0,extra,_,_⟩ ← trim standard count out | none
      guard (!extra.isAppOf ``List.nil)
    -- A slice cannot satisfy a later request for a longer prefix or the full list.
    let name := take.elim .anonymous (fun n => Name.num ``List.take n)
    let b ← lowerBody (take.elim next (window list standard next ·)) (.num name out.hash.toNat) f
    if nat : x.data? = some .nat then
      match kind : b.result with
      | .data (.list ty) =>
        return .scalar b.decls (.call b.id #[]) (.list ty) (x.grows.trans b.grows) fun p view keep => by
          obtain ⟨lt,arity,body,op,valid⟩ := b.valid p view keep
          rw [kind] at valid
          refine run (n := n) ok ?_ ?_ ⟨lt,arity,op⟩ ⟨valid.sound⟩
          · intro ρ
            obtain ⟨σ,step⟩ := red ρ
            exact ⟨σ,(good σ).expand step⟩
          · exact eq ▸ x.data nat p view (b.grows.trans keep)
      | _ => none
    else none
  | _ => none

def lower (checks : ListChecks env) (list : PackedListCheck env) (next : Lower env) :
    Lower env := fun Γ e ds => do
  if e.isAppOf ``List.drop then return ← drop none checks list next Γ e ds
  let .app (.app _ i) xs := e | none
  guard (xs.isAppOf ``List.drop && (i.isRawNatLit || i.isAppOf ``OfNat.ofNat))
  let .lit (.natVal n) := (← next Γ i ds).code | none
  let emit ← selectList checks (fun Γ t ds =>
    if t.isAppOf ``List.drop then drop (some n) checks list next Γ t ds else next Γ t ds) e
  emit Γ ds

end Lean.Kernel.VM.Core.DropLiteral
