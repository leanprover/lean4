/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
For each Boolean outcome, symbolically reduce the conditional to a hole
for the selected branch. The shape of the result is independent of the test.
-/

namespace Lean.Kernel.VM.Refinement.Branch
open Lean Derive
open Soundness (Closed Gives slots slots_closed holds fill job run_ok)

variable {c : Context} {p : Program} {Γ : List Slot} {ty : ScalarType}
  {e cond no yes : Expr} {x : Code} {arms : Array Code} {pat : Pattern} {input : Head}

def Select (c : Context) (e cond no yes : Expr) :=
  ∀ (ρ : Locals) (b : Bool), Returns c (ρ.read cond) [] (boolHead b) →
    Observes c (ρ.read e) (ρ.read (if b then yes else no))

def check (c : Context) (pat : Pattern) (input : Head) (args : List Pattern := []) :=
  [false,true].all fun b =>
    decide (Derive.run c.env c.limit [⟨input, boolName b, []⟩] pat =
      some (.call (if b then 3 else 4) args))

theorem select {args : List Pattern} (ok : check c pat input args) (embed : ∀ ρ : Locals, ∃ σ, (∀ i, Closed (σ i)) ∧
    fill σ pat = ρ.read e ∧ apps (σ 3) (args.map (fill σ)) = ρ.read yes ∧
    apps (σ 4) (args.map (fill σ)) = ρ.read no ∧
    ∀ b, Returns c (ρ.read cond) [] (boolHead b) → Gives (job c.model σ input) (boolHead b)) :
    Select c e cond no yes := by
  intro ρ b test v hv
  obtain ⟨σ, cl, src, hx, hy, arg⟩ := embed ρ
  rw [← src]
  have check := of_decide_eq_true (List.all_eq_true.mp ok b (by cases b <;> simp))
  refine Returns.of_gives (run_ok cl ?_ check ?_)
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨_, arg b test, fun _ => rfl⟩
  · have eq : apps (σ (if b then 3 else 4)) (args.map (fill σ)) = ρ.read (if b then yes else no) := by
      cases b
      · exact hy
      · exact hx
    rw [← eq] at hv
    have ret := (Returns.apps_iff _).mp hv
    rw [List.append_nil] at ret
    exact ret.gives

theorem decideInv {prop inst : Spec.Term} {v : Spec.Value}
    (proj : Definition c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0)))))
    (ret : Returns c (bin ``Decidable.decide prop inst) [] v) :
    Returns c (.proj ``Decidable 0 inst) [] v := by
  obtain ⟨d, lookup, arity, safe, shape⟩ := proj
  obtain ⟨_|k, run⟩ := ret.unapp.unapp
  · contradiction
  simp [Spec.eval, Spec.step, Spec.constant,
    show Spec.primitive? c.env c.limit ``Decidable.decide 0 = none by rfl, lookup,
    ConstantInfo.levelParams, ConstantInfo.toConstantVal, List.length_eq_zero_iff.mp arity, safe, guard, shape] at run
  have h : Spec.eval c.env c.limit k (.lam (.lam (.proj ``Decidable 0 (.var 0)))) [prop,inst] =
      some v := run
  cases k with
  | zero => contradiction
  | succ k => cases k with
    | zero => contradiction
    | succ k => exact ⟨k, h⟩

-- A comparison can justify a dependent rewrite in the chosen arm.
def Guard (c : Context) (test : Bool → Prop) : ValueRep c where
  holds x _ := (∃ b, x.1 = .bool b ∧ test b) ∨ ∃ reason, x.1 = .stuck reason
  expand _ _ _ _ h := h

theorem dispatchIf {env : Array Value} {u : Spec.Term} {test : Bool → Prop} {P : ValueRep c}
    (stuck : ∀ s why t, P.holds (.stuck why,s) t)
    (fields : ∀ reason, p.fields? ``Bool (.stuck reason) = none)
    (arg : ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p (Guard c test)) s (demand p d env x) .stuck)
    (choose : ∀ b, test b → ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p P) s (eval p d env arms[b.toNat]!) u) :
    ∀ d s, Produced p s.constants s.memo → Realizes (Remember p P) s
      (eval p d env (.cases ``Bool x #[``Bool.false, ``Bool.true] arms)) u := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval.eq_def]
    simp only [exposeSlot_demand]
    apply Realizes.tick
    refine Realizes.bind (arg d (debit s) valid) ?_ ?_
    · intro v
      repeat' first | exact NoRefuel.pure _ | exact NoRefuel.eval _ _ _ _ | dsimp only | split
    intro v u h live
    obtain ⟨h, prev⟩ := h
    rcases h with ⟨b, ev, hb⟩ | ⟨r, ev⟩
    · change v = .bool b at ev
      subst v
      rw [show Value.bool b = .ctor (boolName b) b.toNat #[] by cases b <;> rfl] at live ⊢
      have lookup : #[``Bool.false, ``Bool.true][b.toNat]? = some (boolName b) := by cases b <;> rfl
      obtain ⟨index, _⟩ := Array.getElem?_eq_some_iff.mp lookup
      simp only [index, ite_true, show extend env #[] = env from rfl] at live ⊢
      exact choose b hb d u prev live
    · change v = .stuck r at ev
      subst v
      simp only [fields]
      exact ⟨stuck _ _ _, prev⟩

theorem dispatchWith {env : Array Value} {t u : Spec.Term} {P : ValueRep c}
    (stuck : ∀ s why t, P.holds (.stuck why,s) t)
    (fields : ∀ reason, p.fields? ``Bool (.stuck reason) = none)
    (arg : ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p (BoolRep c)) s (demand p d env x) t)
    (choose : ∀ b, Returns c t [] (boolHead b) → ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p P) s (eval p d env arms[b.toNat]!) u) :
    ∀ d s, Produced p s.constants s.memo → Realizes (Remember p P) s
      (eval p d env (.cases ``Bool x #[``Bool.false, ``Bool.true] arms)) u :=
  dispatchIf (test := fun b => Returns c t [] (boolHead b)) stuck fields
    (fun d s h live => arg d s h live) choose

theorem dispatch {env : Array Value} {t u : Spec.Term}
    (fields : ∀ reason, p.fields? ``Bool (.stuck reason) = none)
    (arg : ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p (BoolRep c)) s (demand p d env x) t)
    (choose : ∀ b, Returns c t [] (boolHead b) → Ready c p env arms[b.toNat]! ty u) :
    Ready c p env (.cases ``Bool x #[``Bool.false, ``Bool.true] arms) ty u :=
  dispatchWith (ty.stuck c) fields arg choose

def Selected (c : Context) (ρ : Locals) (cond yes body : Expr) (b : Bool) :=
  Returns c (ρ.read cond) [] (boolHead b) ∧ (b = true → Reduces c (ρ.read yes) (ρ.read body))

def Condition (c : Context) (p : Program) (Γ : List Slot) (x : Code) (cond yes body : Expr) :=
  ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
    Realizes (Remember p (Guard c (Selected c ρ cond yes body))) s (demand p d env x) .stuck

theorem plain (arg : DemandCode c p Γ x cond .bool) : Condition c p Γ x cond yes yes := by
  intro env ρ limit slots d s valid live
  obtain ⟨ok,after⟩ := arg.sound limit slots d s valid live
  exact ⟨ok.imp_left (fun ⟨b,eq,ret⟩ => ⟨b,eq,ret,fun _ => .refl⟩),after⟩

theorem cases {body : Expr} (fields : ∀ reason, p.fields? ``Bool (.stuck reason) = none)
    (source : Select c e cond no yes) (arg : Condition c p Γ x cond yes body)
    (left : NatCode c p Γ arms[0]! no ty) (right : NatCode c p Γ arms[1]! body ty) :
    NatCode c p Γ (.cases ``Bool x #[``Bool.false, ``Bool.true] arms) e ty := by
  constructor
  intro env ρ limit slots
  refine dispatchIf (ty.stuck c) fields (arg limit slots) ?_
  intro b hb d s valid live
  have chosen : NatCode c p Γ arms[b.toNat]! (if b then body else no) ty := by
    cases b
    · exact left
    · exact right
  obtain ⟨out, after⟩ := chosen.sound limit slots d s valid live
  refine ⟨ScalarType.observes out ?_,after⟩
  have obs := source ρ b hb.1
  cases b
  · exact obs
  · exact fun _ ret => obs (hb.2 rfl ret)

end Lean.Kernel.VM.Refinement.Branch
