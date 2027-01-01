/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Validate replacements for Boolean expressions by symbolic evaluation under
a finite set of assumptions. A short-circuit case must succeed without an
assumption about the second argument. The checked reductions apply to all
closed terms satisfying the assumptions.
-/

namespace Lean.Kernel.VM.Refinement
open Lean Derive

abbrev Tests := List (Nat × Bool)

def casesOf (tests : Tests) : Case :=
  tests.map fun (i, b) => ⟨.call i [], boolName b, []⟩

def checkCase (c : Context) (p : Pattern) (tests : Tests) (b : Bool) : Bool :=
  match Derive.run c.env c.limit (casesOf tests) p with
  | some (.ctor n []) => n == boolName b
  | some (.call i []) => tests.contains (i, b)
  | _ => false

def checkUnary (c : Context) (p : Pattern) (f : Bool → Bool) :=
  [false, true].all fun x => checkCase c p [(0, x)] (f x)

def checkBinary (c : Context) (p : Pattern) (f : Bool → Bool → Bool) :=
  [false, true].all fun x =>
    [false, true].all fun y => checkCase c p [(0, x), (1, y)] (f x y)

def checkShort (c : Context) (p : Pattern) (stop out : Bool) :=
  checkCase c p [(0, stop)] out &&
    [false, true].all fun y => checkCase c p [(0, !stop), (1, y)] y

def Satisfies (c : Context) (σ : Nat → Spec.Term) (tests : Tests) :=
  ∀ i b, (i,b) ∈ tests → Returns c (σ i) [] (boolHead b)

def asContext (c : Context) : Model := ⟨c.env, c.limit⟩

variable {c : Context} {σ : Nat → Spec.Term} {tests : Tests} {p pat : Pattern} {x y b out : Bool}

theorem Satisfies.holds (h : Satisfies c σ tests) :
    Soundness.holds (asContext c) σ (casesOf tests) := by
  intro a ha
  obtain ⟨⟨i, b⟩, mem, rfl⟩ := List.mem_map.mp ha
  exact ⟨_, (h i b mem).eventually, fun _ => rfl⟩

theorem checkCase_sound (checked : checkCase c p tests b) (closed : ∀ i, Soundness.Closed (σ i))
    (ok : Satisfies c σ tests) :
    Returns c (Soundness.fill σ p) [] (boolHead b) := by
  suffices proof : Soundness.Gives (Soundness.call (asContext c) (Soundness.fill σ p) []) (boolHead b) by
    obtain ⟨k, hk⟩ := proof
    exact ⟨k, hk k (Nat.le_refl k)⟩
  unfold checkCase at checked
  split at checked
  · rename_i name run
    have eq := beq_iff_eq.mp checked
    subst name
    exact Soundness.run_ok closed ok.holds run ⟨0, fun _ _ => rfl⟩
  · rename_i i run
    exact Soundness.run_ok closed ok.holds run (ok i b (by simpa using checked)).eventually
  · contradiction

theorem checkUnary_sound {f : Bool → Bool} (checked : checkUnary c p f)
    (closed : ∀ i, Soundness.Closed (σ i))
    (hx : Returns c (σ 0) [] (boolHead x)) :
    Returns c (Soundness.fill σ p) [] (boolHead (f x)) := by
  have check := List.all_eq_true.mp checked x (by cases x <;> simp)
  apply checkCase_sound check closed
  intro i b h
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact hx

theorem satisfies_two (hx : Returns c (σ 0) [] (boolHead x)) (hy : Returns c (σ 1) [] (boolHead y)) :
    Satisfies c σ [(0, x), (1, y)] := by
  intro i b h
  simp at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx
  · exact hy

theorem checkBinary_sound {f : Bool → Bool → Bool} (checked : checkBinary c p f)
    (closed : ∀ i, Soundness.Closed (σ i))
    (hx : Returns c (σ 0) [] (boolHead x)) (hy : Returns c (σ 1) [] (boolHead y)) :
    Returns c (Soundness.fill σ p) [] (boolHead (f x y)) := by
  have check := List.all_eq_true.mp checked x (by cases x <;> simp)
  exact checkCase_sound (List.all_eq_true.mp check y (by cases y <;> simp)) closed (satisfies_two hx hy)

theorem checkShort_stop (checked : checkShort c p b out) (closed : ∀ i, Soundness.Closed (σ i))
    (hx : Returns c (σ 0) [] (boolHead b)) :
    Returns c (Soundness.fill σ p) [] (boolHead out) := by
  simp only [checkShort, Bool.and_eq_true] at checked
  apply checkCase_sound checked.1 closed
  intro i a h
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact hx

theorem checkShort_next (checked : checkShort c p b out) (closed : ∀ i, Soundness.Closed (σ i))
    (hx : Returns c (σ 0) [] (boolHead (!b))) (hy : Returns c (σ 1) [] (boolHead y)) :
    Returns c (Soundness.fill σ p) [] (boolHead y) := by
  simp only [checkShort, Bool.and_eq_true] at checked
  have check := checked.2
  exact checkCase_sound (List.all_eq_true.mp check y (by cases y <;> simp)) closed (satisfies_two hx hy)

/-- The symbolic reducer reserves holes 4 and 5 for binary operations.
Slots 6 and above represent free variables in the operator expression. -/
def operator (d : Nat) : Expr → Pattern
  | .bvar i => if i < d then .var i else .hole (i - d + 6)
  | .app f x => .app (operator d f) (operator d x)
  | .lam _ _ b _ => .lam (operator (d+1) b)
  | .letE _ _ x b _ => .letE (operator d x) (operator (d+1) b)
  | .forallE _ a b _ => .pi (b.hasLooseBVar 0) (operator d a) (operator (d+1) b)
  | .const n us => .const n us.length
  | .lit v => .lit v
  | .proj n i x => .proj n i (operator d x)
  | .mdata _ x => operator d x
  | _ => .stuck

def holeValues (ρ : Locals) (a b : Expr) (i : Nat) : Spec.Term :=
  if i == 0 || i == 4 then ρ.read a
  else if i == 1 || i == 5 then ρ.read b
  else ρ.subst (i - 6)

theorem holeValues_closed (ρ : Locals) (a b : Expr) : ∀ i, Soundness.Closed (holeValues ρ a b i) := by
  intro i
  unfold holeValues
  split
  · exact ρ.read_closed _
  · split
    · exact ρ.read_closed _
    · exact ρ.closed _

theorem operator_fill (ρ : Locals) (a b e : Expr) (d : Nat) :
    Soundness.fill (holeValues ρ a b) (operator d e) = Spec.read e d ρ.subst := by
  induction e generalizing d <;> simp_all only [Spec.read, operator, Soundness.fill]
  split
  · rfl
  · simp [Soundness.fill, holeValues]

/-- Every observation of the reduced scalar is an observation of the source.
Unlike `Reduces`, this only applies to an empty argument stack. -/
def Observes (c : Context) (t u : Spec.Term) :=
  ∀ ⦃v⦄, Returns c u [] v → Returns c t [] v

theorem Reduces.observes {t u : Spec.Term} (h : Reduces c t u) : Observes c t u := fun _ hv => h hv

theorem Observes.project {t u : Spec.Term} (h : Observes c t u) (n : Name) (i : Nat) :
    Reduces c (.proj n i t) (.proj n i u) := by
  intro args v ret
  obtain ⟨_|k,hk⟩ := ret
  · contradiction
  cases hu : Spec.eval c.env c.limit k u [] with
  | none => simp [Spec.eval,Spec.step,hu] at hk
  | some obj =>
    obtain ⟨l,hl⟩ := (h (show Returns c u [] obj from ⟨k,hu⟩)).eventually
    have eq := Spec.eval_mono _ _ (Nat.le_max_left k l) _ _ hu
    have more := Spec.eval_mono _ _ (Nat.succ_le_succ (Nat.le_max_left k l)) _ _ hk
    refine ⟨max k l+1,?_⟩
    simp only [Spec.eval,Spec.step,eq,hl _ (Nat.le_max_right k l)] at more ⊢
    exact more

theorem Reduces.project {t u : Spec.Term} (h : Reduces c t u) (n : Name) (i : Nat) :
    Reduces c (.proj n i t) (.proj n i u) := h.observes.project n i

theorem validateOperator {n : Name} {f a b : Expr}
    (checked : Derive.run c.env c.limit [] (.app (.app (operator 0 f) (.hole 4)) (.hole 5)) = some (.binary n))
    (ρ : Locals) :
    Observes c (ρ.read (.app (.app f a) b)) (bin n (ρ.read a) (ρ.read b)) := by
  intro v hv
  obtain ⟨k, hk⟩ := hv.unapp.unapp.eventually
  have observed : Soundness.Gives (Soundness.job (asContext c) (holeValues ρ a b) (.binary n)) v :=
    ⟨k, fun m hm => hk (m+1) (by omega)⟩
  have empty : Soundness.holds (asContext c) (holeValues ρ a b) [] := by intro _ h; contradiction
  obtain ⟨j, hj⟩ := Soundness.run_ok (holeValues_closed ρ a b) empty checked observed
  specialize hj j (Nat.le_refl j)
  simp only [Soundness.fill, operator_fill] at hj
  exact ⟨j, hj⟩

/-- The unreduced expression fills the same pattern for every closing substitution. -/
def InstanceOf (e a b : Expr) (pat : Derive.Pattern) :=
  ∀ ρ : Locals, ∃ σ, (∀ i, Soundness.Closed (σ i)) ∧ σ 0 = ρ.read a ∧ σ 1 = ρ.read b ∧
    ρ.read e = Soundness.fill σ pat

structure Pattern2 (e : Expr) where
  a : Expr
  b : Expr
  pat : Pattern
  source : InstanceOf e a b pat

def inst (ρ : Locals) (a b prop : Expr) : Nat → Spec.Term
  | 0 => ρ.read a
  | 1 => ρ.read b
  | _ => ρ.read prop

theorem inst_closed (ρ : Locals) (a b prop : Expr) : ∀ i, Soundness.Closed (inst ρ a b prop i) := by
  intro i
  unfold inst
  split <;> apply Locals.read_closed

def pattern2 : (e : Expr) → Option (Pattern2 e)
  | .app (.app (.const ``Decidable.decide []) prop) (.app (.app (.const n us) a) b) =>
    some ⟨a, b, .app (.app (.const ``Decidable.decide 0) (.hole 2))
      (.app (.app (.const n us.length) (.hole 0)) (.hole 1)),
      fun ρ => ⟨_, inst_closed ρ a b prop, rfl, rfl, rfl⟩⟩
  | .proj ``Decidable 0 (.app (.app f a) b) => do
    guard (Derive.fits 256 [f])
    return ⟨a, b, .proj ``Decidable 0 (.app (.app (operator 0 f) (.hole 0)) (.hole 1)),
      fun ρ => ⟨_, holeValues_closed ρ a b, rfl, rfl, by
        simp only [Locals.read, Spec.read, Soundness.fill, operator_fill]
        rfl⟩⟩
  | .app (.app f a) b => do
    guard (Derive.fits 256 [f])
    return ⟨a, b, .app (.app (operator 0 f) (.hole 0)) (.hole 1),
      fun ρ => ⟨_, holeValues_closed ρ a b, rfl, rfl, by
        simp only [Locals.read, Spec.read, Soundness.fill, operator_fill]
        rfl⟩⟩
  | _ => none

theorem validateOperation {e a b : Expr} {n : Name} (shape : InstanceOf e a b pat)
    (checked : Derive.run c.env c.limit [] pat = some (.op n [.hole 0, .hole 1])) (ρ : Locals) :
    Observes c (ρ.read e) (bin n (ρ.read a) (ρ.read b)) := by
  intro v hv
  obtain ⟨σ, closed, hx, hy, he⟩ := shape ρ
  rw [he]
  have observed : Soundness.Gives (Soundness.job (asContext c) σ (.op n [.hole 0, .hole 1])) v := by
    simp only [Soundness.job, List.map, Soundness.fill, hx, hy]
    exact hv.unapp.unapp.eventually
  have empty : Soundness.holds (asContext c) σ [] := by intro _ h; contradiction
  obtain ⟨j, hj⟩ := Soundness.run_ok closed empty checked observed
  exact ⟨j, hj j (Nat.le_refl j)⟩

theorem validateSuccessorOperation {e a b : Expr} {n : Name} (shape : InstanceOf e a b pat)
    (checked : Derive.run c.env c.limit [] pat = some (.op n [.app (.const ``Nat.succ 0) (.hole 0), .hole 1]))
    (ρ : Locals) :
    Observes c (ρ.read e) (bin n (.app (.const ``Nat.succ 0) (ρ.read a)) (ρ.read b)) := by
  intro v hv
  obtain ⟨σ, closed, hx, hy, he⟩ := shape ρ
  rw [he]
  have observed : Soundness.Gives (Soundness.job (asContext c) σ
      (.op n [.app (.const ``Nat.succ 0) (.hole 0), .hole 1])) v := by
    simp only [Soundness.job, List.map, Soundness.fill, hx, hy]
    exact hv.unapp.unapp.eventually
  have empty : Soundness.holds (asContext c) σ [] := by intro _ h; contradiction
  obtain ⟨j, hj⟩ := Soundness.run_ok closed empty checked observed
  exact ⟨j, hj j (Nat.le_refl j)⟩

end Lean.Kernel.VM.Refinement
