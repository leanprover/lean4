/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Refinement.DivisionRules
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.DivisionBasic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic

/-! Relate the batched division primitive to the equations of the source Nat.brecOn. -/
namespace Lean.Kernel.VM.Refinement.Divide
open Lean Derive
open Soundness (Closed slots slots_closed holds)
open BRec.Accumulator (recur Laws)

variable {c : Context} {op : Division.Loop} {go : Pattern} {m f t u : Spec.Term}
  {k x : Nat} {s : Store} {p : Program}

-- If the exhausted case ignores its argument, the VM can return a
-- constant even when evaluating the dividend got stuck.
theorem base (laws : Laws c go 1) (rules : Rules c op f)
    (hm : Closed m) (hf : Closed f) (ht : Closed t) (hu : Closed u) (initial : Bool)
    (count : Returns c t [] (.nat 0))
    (arg : op.exhausted = .current → Returns c u [] (.nat x)) :
    Returns c (.app (recur go initial m f t) u) [] (.nat (op.exhausted.value x)) := by
  apply laws.empty (us := [u]) initial hm hf ht (by simpa) rfl count
  let σ := slots .stuck (.const ``Nat.zero 0) (.const ``PUnit.unit 1) u .stuck
  have obs : holds c.model σ zero := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    have ret : Returns c (.const ``Nat.zero 0) [] (.nat 0) := ⟨1,rfl⟩
    exact ⟨_,ret.gives,fun _ => rfl⟩
  exact rules.empty (slots_closed (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
    hu (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)) obs arg

theorem plain (laws : Laws c go 1) (rules : Rules c op f) (limit : EnoughBytes c)
    (hm : Closed m) (hf : Closed f) (ht : Closed t) (hu : Closed u) (initial : Bool)
    (count : Returns c t [] (.nat k)) (arg : Returns c u [] (.nat x))
    (fuel : Scalar.bounded k) (small : Scalar.bounded x) (ok : Scalar.bounded (Division.plain op k x)) :
    Returns c (.app (recur go initial m f t) u) [] (.nat (Division.plain op k x)) := by
  induction k generalizing t u x initial with
  | zero => exact base laws rules hm hf ht hu initial count (fun _ => arg)
  | succ k ih =>
    apply laws.full (us := [u]) initial hm hf ht (by simpa) rfl count
    let n := Spec.Term.lit (.natVal k)
    let next := Spec.Term.app (.const ``Nat.succ 0) n
    let h := BRec.history go m f n
    let σ := slots n next h u .stuck
    have hn : Closed n := fun _ _ => rfl
    have cl : ∀ i, Closed (σ i) := slots_closed hn (by intro _ _; rfl)
      (laws.start.history_closed hm hf hn) hu (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
    have obs : holds c.model σ step := by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      have ret : Returns c next [] (.nat (k+1)) := (show Returns c n [] (.nat k) from ⟨1,rfl⟩).succ limit fuel
      exact ⟨_,ret.gives,fun _ => rfl⟩
    rw [Division.plain] at ok ⊢
    by_cases lt : x < op.threshold
    · rw [ite_eq_left lt]
      exact rules.done cl obs limit small arg (by assumption)
    · rw [ite_eq_right lt] at ok ⊢
      refine rules.more ⟨cl,limit,small,arg,?_⟩ obs (by assumption) ok
      intro v hv hq
      exact ih hn hv false ⟨1,rfl⟩ hq (bounded_of_le fuel (Nat.le_succ k))
        (bounded_of_le small (Nat.div_le_self _ _)) (bounded_of_le ok (Nat.le_add_right _ _))

def safe : Division.Exit → Bool
  | .current => true
  | .const n => Scalar.bounded n

theorem result (laws : Laws c go 1) (rules : Rules c op f) (limit : EnoughBytes c)
    (ok : safe op.exhausted) (hm : Closed m) (hf : Closed f) (ht : Closed t) (hu : Closed u)
    {v w : Value} (hv : (NatRep c).holds (v,s) t) (hw : (NatRep c).holds (w,s) u)
    (name : Name) (mask : Nat) :
    (NatRep c).holds ((op.prim name mask).run #[v,.erased,w],s) (.app (recur go true m f t) u) := by
  rcases hv with ⟨k,eq,fuel,count⟩ | ⟨why,eq⟩
  · change v = .nat k at eq
    subst v
    cases k with
    | zero =>
      change (NatRep c).holds ((match op.exhausted with
        | .current => w | .const n => .nat n), s) _
      cases ex : op.exhausted with
      | current =>
        rcases hw with ⟨x,eq,small,arg⟩|stuck
        · have done := base laws rules hm hf ht hu true count (x := x) (fun _ => arg)
          rw [ex] at done
          exact .inl ⟨x,eq,small,done⟩
        · exact .inr stuck
      | const n =>
        have done := base laws rules hm hf ht hu true count (x := 0) (by simp [ex])
        rw [ex] at done ok
        exact .inl ⟨n,rfl,ok,done⟩
    | succ k =>
      rcases hw with ⟨x,eq,small,arg⟩ | ⟨why,eq⟩
      · change w = .nat x at eq
        subst w
        change (NatRep c).holds ((if Scalar.bounded (Division.run op (k+1) x) then
          .nat (Division.run op (k+1) x) else .stuck `scalarLimit), s) _
        rw [Division.run_eq_plain]
        split
        · exact .inl ⟨_,rfl,by assumption,plain laws rules limit hm hf ht hu true count arg fuel small (by assumption)⟩
        · exact .inr ⟨_,rfl⟩
      · change w = .stuck why at eq
        subst w
        exact .inr ⟨_,rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,rfl⟩

theorem code {Γ : List Slot} {i mask : Nat} {name : Name} {a b : Code}
    {motive body count arg : Expr} {level : Level}
    (bound : i < p.decls.size) (arity : p.decls[i]!.arity = 3)
    (link : Implements p.decls[i]!.op (op.prim name mask)) (ok : safe op.exhausted)
    (laws : Laws c go 1) (rules : Rules c op (Spec.term body)) (closed : Inline.closedAt 0 body)
    (major : NatCode c p Γ a count .nat) (dividend : NatCode c p Γ b arg .nat) :
    NatCode c p Γ (.call i #[a,.erased,b])
      (.app (.app (.app (.app (.const ``Nat.brecOn [level]) motive) count) body) arg) .nat := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  let out := Spec.Term.app (recur go true (ρ.read motive) (ρ.read body) (ρ.read count)) (ρ.read arg)
  let post := fun (xs : Array Value) (s : Store) => xs.size = 3 ∧ Strict xs ∧
    Produced p s.constants s.memo ∧ (NatRep c).holds ((op.prim name mask).run xs,s) out
  refine Realizes.saturatedGeneral (post := post) bound arity (by decide) link ?_
    (fun _ _ h => h.1) ?_
  · refine Arguments.scalar (major.ready limit bindings) valid Strict.empty ?_
    intro v s' prev strict hv
    refine Arguments.erased c prev strict ?_
    intro s'' prev strict
    refine Arguments.scalar (dividend.ready limit bindings) prev strict ?_
    intro w s''' prev strict hw
    have read : ρ.read body = Spec.term body := Inline.readAt closed ρ.subst _ 0
    rw [← read] at rules
    exact .nil ⟨rfl,strict,prev,result laws rules limit ok (ρ.read_closed motive) (ρ.read_closed body)
      (ρ.read_closed count) (ρ.read_closed arg) (ScalarType.restate (ty := .nat) hv s''') hw name mask⟩
  · rintro xs u ⟨_,strict,prev,ret⟩ k
    exact Realizes.invokePrim bound link strict ret prev

end Lean.Kernel.VM.Refinement.Divide
