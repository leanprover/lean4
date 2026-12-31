/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Definition
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs

/-! Reduce iteration on a known empty list before compiling the loop callback. -/

namespace Lean.Kernel.VM.Core.EmptyLoop
open Lean Derive Refinement
open Soundness (run_ok)

variable {env : Decls} {p : Program} {Γ : List Slot}
  {β inst xs init : Expr} {elem ty : ScalarType} {x y : Code}

-- The result equation uses the accumulator type, monad, list and initial
-- value in slots 1, 3, 4 and 5. All other arguments are independent holes.
def plain : Pattern :=
  [.hole 0, .hole 1, .hole 2, .hole 3, .hole 4, .hole 5, .hole 6].foldl
    Pattern.app (.const ``List.forIn' 3)

def viaClass : Pattern :=
  let loop := [.hole 11, .hole 12, .hole 3].foldl Pattern.app
    (.const ``List.instForIn'InferInstanceMembershipOfMonad 3)
  let inst := [.hole 7, .hole 8, .hole 9, .hole 10, loop].foldl Pattern.app
    (.const ``instForInOfForIn' 4)
  [.hole 0, .hole 2, .hole 6, inst, .hole 1, .hole 4, .hole 5, .hole 13].foldl
    Pattern.app (.const ``ForIn.forIn 4)

abbrev check (env : Decls) (pat : Pattern) :=
  Derive.run (context env).env (context env).limit [⟨.call 4 [],``List.nil,[]⟩] pat =
    some (.jump (.app (.app (.proj ``Pure 0 (.proj ``Applicative 1 (.proj ``Monad 0 (.hole 3))))
      (.hole 1)) (.hole 5)))

structure Test (env : Decls) where
  direct : Thunk (Decidable (check env plain)) := Thunk.mk fun _ => inferInstance
  standard : Thunk (Decidable (check env viaClass)) := Thunk.mk fun _ => inferInstance

def initial (inst β init : Expr) :=
  Expr.app (.app (.proj ``Pure 0 (.proj ``Applicative 1 (.proj ``Monad 0 inst))) β) init

def OnNil (env : Decls) (e xs base : Expr) :=
  ∀ ρ : Locals, Returns (context env) (ρ.read xs) [] (.ctor ``List.nil []) →
    Observes (context env) (ρ.read e) (ρ.read base)

theorem checked {pat : Pattern} {e : Expr} (ok : check env pat) (slot : Nat → Expr)
    (source : ∀ ρ : Locals, ρ.read e = Soundness.fill (fun i => ρ.read (slot i)) pat) :
    OnNil env e (slot 4) (initial (slot 3) (slot 1) (slot 5)) := by
  intro ρ ret z ret'
  rw [source]
  unfold check at ok
  obtain ⟨k,done⟩ := run_ok (ctx := (context env).model)
    (σ := fun i => ρ.read (slot i)) (fun _ => ρ.read_closed _) (by
      intro key found
      simp only [List.mem_singleton] at found
      subst key
      exact ⟨_,ret.eventually,fun _ => rfl⟩) ok ret'.eventually
  exact ⟨k,done k (Nat.le_refl k)⟩

theorem sound {e seed : Expr} (view : HasFields p) (ok : OnNil env e xs seed)
    (major : NatCode (contextAt env p) p Γ x xs (.emptyList elem))
    (base : NatCode (contextAt env p) p Γ y seed ty) :
    NatCode (contextAt env p) p Γ (.cases ``List x #[``List.nil] #[y]) e ty := by
  constructor
  intro vs ρ limit inputs d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine dispatchWith (out := .data ty) view major limit inputs ?_ s valid
    intro v u h live
    rcases h with ⟨vs,hv,us,ret,fields⟩ | stuck
    · have eq : vs = #[] ∧ us = [] := by cases fields with | nil => simp_all
      obtain ⟨rfl,rfl⟩ := eq
      refine .inl ⟨⟨``List.nil,0,.nil⟩,#[],.direct hv,rfl,?_⟩
      rw [Array.append_empty]
      exact History.observe (c := contextAt env p) (ok ρ ret) (base.sound limit inputs d u live)
    · exact .inr stuck

def direct (env : Decls) (xs : Expr) : Bool := Id.run do
  if xs.isBVar || xs.isAppOf ``List.nil || (xs matches .proj _ _ (.bvar _)) then return true
  let .app fn (.bvar _) := xs | return false
  return projectionAlias env fn

def candidate (next : Lower env) (Γ : List Slot) (ds : DeclBuffer env) (xs : Expr) : Bool :=
  let empty (ys : Expr) :=
    match ys with
    | .app (.app (.const ``Option.toList _) _) a =>
      direct env a && (next Γ a ds).any (fun y => y.result matches .data (.record ``Option.none _ _))
    | _ => ys.isAppOf ``List.nil ||
      (direct env ys && (next Γ ys ds).any (fun y => y.result matches .data (.emptyList _)))
  -- Avoid compiling a nonempty collection twice. Probe only direct operands.
  match xs with
  | .app (.app (.app (.const ``List.zipIdx _) _) ys) start =>
    (start.isBVar || start.isLit || (start matches .app (.app (.app (.const ``OfNat.ofNat _) _)
      (.lit _)) (.app (.const ``instOfNatNat _) (.lit _)))) && empty ys
  | .app (.app (.app (.const ``List.append _) _) ys) zs
  | .app (.app (.app (.app (.app (.app (.const ``HAppend.hAppend _) _) _) _)
      (.app (.app (.const ``instHAppendOfAppend _) _) (.app (.const ``List.instAppend _) _))) ys) zs =>
    empty ys && empty zs
  | .app (.app (.const ``Option.toList _) _) _ => empty xs
  | _ => direct env xs

def known {e : Expr} {pat : Pattern} (next : Lower env) (inst β xs init : Expr)
    (ds : DeclBuffer env) (test : Thunk (Decidable (check env pat)))
    (rule : check env pat → OnNil env e xs (initial inst β init)) : Option (Output env Γ e ds) := do
  guard (candidate next Γ ds xs)
  let x ← next Γ xs ds
  match hold : x.result with
  | .data (.emptyList _) =>
    let .isTrue ok := test.get | none
    let (fields,method) ← projectField env x.decls.projections ``Pure 0
      (.proj ``Applicative 1 (.proj ``Monad 0 inst))
    let body ← beta method.expr [β,init]
    let out ← next Γ body.expr {x.decls with projections := fields}
    let y := out.expand (b := initial inst β init) fun ρ =>
      ((method.valid ρ).applyMany [ρ.read β,ρ.read init]).trans (body.valid ρ)
    match base : y.result with
    | .data ty =>
      return .scalar y.decls (.cases ``List x.code #[``List.nil] #[y.code]) ty (x.grows.trans y.grows)
        fun p view keep => sound view (rule ok) (x.raw hold p view (y.grows.trans keep))
          (y.raw base p view keep)
    | _ => none
  | _ => none

-- Both list folds must return the initial value on nil, without invoking the step.
def fold (n : Name) (u v : Level) (α β f : Expr) {seed xs : Expr} {ds : DeclBuffer env}
    (x : Output env Γ xs ds) (y : Output env Γ seed x.decls) :
    Option (Output env Γ
      (.app (.app (.app (.app (.app (.const n [u,v]) α) β) f) seed) xs) ds) := do
  match hold : x.result with
  | .data (.emptyList _) =>
    let pat := [Pattern.hole 0,.hole 1,.hole 2,.hole 3,.hole 4].foldl Pattern.app (.const n 2)
    if ok : Derive.run (context env).env (context env).limit [Loop.nilInput] pat = some (.call 3 []) then
      match base : y.result with
      | .data ty =>
        return .scalar y.decls (.cases ``List x.code #[``List.nil] #[y.code]) ty (x.grows.trans y.grows)
          fun p view keep => sound view (by
            intro ρ ret out value
            let slot := fun i => ρ.read (match i with | 0 => α | 1 => β | 2 => f | 3 => seed | _ => xs)
            exact .of_gives (run_ok (ctx := (context env).model) (σ := slot)
              (fun _ => ρ.read_closed _) (by
                intro key found
                obtain rfl := List.mem_singleton.mp found
                exact ⟨_,ret.eventually,fun _ => rfl⟩) ok value.eventually))
            (x.raw hold p view (y.grows.trans keep)) (y.raw base p view keep)
      | _ => none
    else none
  | _ => none

def emit (test : Test env) (next : Lower env) : Lower env
  | _, .app (.app (.app (.app (.app (.app (.app (.const ``List.forIn' [_,_,_])
      α) β) m) inst) xs) init) f, ds =>
    known next inst β xs init ds test.direct fun ok =>
      checked ok (fun | 0 => α | 1 => β | 2 => m | 3 => inst | 4 => xs | 5 => init | _ => f)
        (fun _ => rfl)
  | _, .app (.app (.app (.app (.app (.app (.app (.app (.const ``ForIn.forIn [_,_,_,_]) m) r) a)
      (.app (.app (.app (.app (.app (.const ``instForInOfForIn' [_,_,_,_]) d) h) g) k)
        (.app (.app (.app (.const ``List.instForIn'InferInstanceMembershipOfMonad [_,_,_])
          i) j) inst))) β) xs) init) f, ds =>
    known next inst β xs init ds test.standard fun ok =>
      checked ok (fun
        | 0 => m | 1 => β | 2 => r | 3 => inst | 4 => xs | 5 => init | 6 => a
        | 7 => d | 8 => h | 9 => g | 10 => k | 11 => i | 12 => j | _ => f) (fun _ => rfl)
  | _, _, _ => none

end Lean.Kernel.VM.Core.EmptyLoop
