module
import Lean
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.DeriveProofs

/-!
For a closed lambda and a closed argument, prove that the specification's beta step
agrees with capture-avoiding de Bruijn substitution and preserves closedness.
-/

open Lean.Kernel.Nbe.Spec Lean.Kernel.Nbe.Soundness

def shift (t : Term) (amount cutoff : Nat) : Term :=
  match t with
  | .var i => .var (if i < cutoff then i else i + amount)
  | .app f a => .app (shift f amount cutoff) (shift a amount cutoff)
  | .lam b => .lam (shift b amount (cutoff + 1))
  | .pi dep a b => .pi dep (shift a amount cutoff) (shift b amount (cutoff + 1))
  | .proj n i e => .proj n i (shift e amount cutoff)
  | e => e

def generalSubst (b x : Term) (d : Nat) : Term :=
  match b with
  | .var i =>
    if i < d then .var i
    else if i = d then shift x d 0
    else .var (i - 1)
  | .app f a => .app (generalSubst f x d) (generalSubst a x d)
  | .lam b => .lam (generalSubst b x (d + 1))
  | .pi dep a b => .pi dep (generalSubst a x d) (generalSubst b x (d + 1))
  | .proj n i e => .proj n i (generalSubst e x d)
  | e => e

def Scoped (t : Term) (d : Nat) : Prop :=
  ∀ i ≥ d, ∀ x, subst t x i = t

theorem Scoped.var {i d : Nat} (h : Scoped (.var i) d) : i < d := by
  apply Nat.lt_of_not_ge
  intro hle
  have := h i hle .stuck
  simp [subst] at this

theorem Scoped.lam {b : Term} {d : Nat} (h : Scoped (.lam b) d) : Scoped b (d + 1) := by
  rintro (_ | i) hi x
  · omega
  · exact Term.lam.inj (h i (Nat.le_of_succ_le_succ hi) x)

theorem Scoped.app {f a : Term} {d : Nat} (h : Scoped (.app f a) d) :
    Scoped f d ∧ Scoped a d :=
  ⟨fun i hi x => (Term.app.inj (h i hi x)).1, fun i hi x => (Term.app.inj (h i hi x)).2⟩

theorem Scoped.pi {dep : Bool} {a b : Term} {d : Nat} (h : Scoped (.pi dep a b) d) :
    Scoped a d ∧ Scoped b (d + 1) := by
  refine ⟨fun i hi x => (Term.pi.inj (h i hi x)).2.1, ?_⟩
  rintro (_ | i) hi x
  · omega
  · exact (Term.pi.inj (h i (Nat.le_of_succ_le_succ hi) x)).2.2

theorem Scoped.proj {n : Lean.Name} {i d : Nat} {e : Term} (h : Scoped (.proj n i e) d) :
    Scoped e d :=
  fun j hj x => (Term.proj.inj (h j hj x)).2.2

theorem shift_eq (t : Term) (n d : Nat) (h : Scoped t d) : shift t n d = t := by
  induction t generalizing d with
  | var i => simp [shift, h.var]
  | app f a ihf iha => rw [shift, ihf d h.app.1, iha d h.app.2]
  | lam b ih => rw [shift, ih _ h.lam]
  | pi dep a b iha ihb => rw [shift, iha d h.pi.1, ihb _ h.pi.2]
  | proj n i b ih => rw [shift, ih _ h.proj]
  | _ => rfl

theorem subst_eq (b x : Term) (d : Nat) (hb : Scoped b (d + 1)) (hx : Closed x) :
    subst b x d = generalSubst b x d := by
  induction b generalizing d with
  | var i =>
    have := hb.var
    by_cases he : i = d
    · simp [subst, generalSubst, he, shift_eq x d 0 (fun i _ y => hx y i)]
    · simp [subst, generalSubst, he, show i < d by omega]
  | app f a ihf iha => rw [subst, generalSubst, ihf d hb.app.1, iha d hb.app.2]
  | lam b ih => rw [subst, generalSubst, ih _ hb.lam]
  | pi dep a b iha ihb => rw [subst, generalSubst, iha d hb.pi.1, ihb _ hb.pi.2]
  | proj n i b ih => rw [subst, generalSubst, ih _ hb.proj]
  | _ => rfl

theorem beta_scoped (b x : Term) (d : Nat) (hb : Scoped b (d + 1)) (hx : Closed x) :
    Scoped (subst b x d) d := by
  induction b generalizing d <;> intro i hi y
  case var j =>
    have := hb.var
    by_cases he : j = d
    · simpa [subst, he] using hx y i
    · simp [subst, he, show j ≠ i by omega]
  case app f a ihf iha => simp only [subst, ihf d hb.app.1 i hi, iha d hb.app.2 i hi]
  case lam b ih => simp only [subst, ih _ hb.lam (i + 1) (Nat.succ_le_succ hi)]
  case pi dep a b iha ihb =>
    simp only [subst, iha d hb.pi.1 i hi, ihb _ hb.pi.2 (i + 1) (Nat.succ_le_succ hi)]
  case proj n k b ih => simp only [subst, ih _ hb.proj i hi]
  all_goals rfl

example {b x : Term} (hb : Closed (.lam b)) (hx : Closed x) :
    subst b x = generalSubst b x 0 ∧ Closed (subst b x) := by
  have h : Scoped b 1 := Scoped.lam (d := 0) (fun i _ y => hb y i)
  exact ⟨subst_eq b x 0 h hx, fun y i => beta_scoped b x 0 h hx i (Nat.zero_le i) y⟩

-- An open argument can be captured, and an open body can refer past the binder.
example : subst (.lam (.var 1)) (.var 0) ≠ generalSubst (.lam (.var 1)) (.var 0) 0 := by
  simp [subst, generalSubst, shift]
example : subst (.var 1) .stuck ≠ generalSubst (.var 1) .stuck 0 := by
  simp [subst, generalSubst]
