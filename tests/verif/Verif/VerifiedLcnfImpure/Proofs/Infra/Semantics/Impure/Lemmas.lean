module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Lemmas
public import Lean.Compiler.LCNF.Semantics.Builtins
public import Lean.Compiler.LCNF.Semantics.Generic.Sigs
public import Lean.Compiler.LCNF.Semantics.Impure.Base
import all Lean.Compiler.LCNF.Basic

/-!
Metatheory of the definitions in `Semantics/Impure/Base.lean`: environment lemmas. The contracts of
the borrowing variants of the array accesses agree with those of the originals in
`BorrowedContractsAgree`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Impure

@[simp]
theorem Impure.Ctor.eta (c : Ctor) : (⟨c.tag, c.objs, c.usizes, c.scalars⟩ : Ctor) = c := by
  cases c; rfl

/-! ## Environments -/

namespace Impure.ValEnv

variable {x : FVarId} {ρ : ValEnv} {ps : List (Param .impure)}

theorem set_apply (ρ : ValEnv) (x : FVarId) (v : Val) (y : FVarId)
    : ρ.set x v y = if y = x then some v else ρ y :=
  rfl

@[simp]
theorem set_same (ρ : ValEnv) (x : FVarId) (v : Val) : ρ.set x v x = some v := by simp [set_apply]

@[simp]
theorem set_ne (ρ : ValEnv) {y : FVarId} (v : Val) (h : y ≠ x) : ρ.set x v y = ρ y := by
  simp [set_apply, h]

theorem set_set_same (ρ : ValEnv) (x : FVarId) (v w : Val) : (ρ.set x v).set x w = ρ.set x w := by
  funext y; simp only [set_apply]; split <;> rfl

theorem set_comm (ρ : ValEnv) {y : FVarId} (h : x ≠ y) (v w : Val)
    : (ρ.set x v).set y w = (ρ.set y w).set x v := by
  funext z; simp only [set_apply]; split <;> split <;> simp_all

@[simp]
theorem bindAll_nil_left (ρ : ValEnv) (vs : List Val) : ρ.bindAll [] vs = ρ := by cases vs <;> rfl

@[simp]
theorem bindAll_nil_right (ρ : ValEnv) (ps : List (Param .impure)) : ρ.bindAll ps [] = ρ := by
  cases ps <;> rfl

@[simp]
theorem bindAll_cons
    (ρ : ValEnv) (p : Param .impure) (ps : List (Param .impure)) (v : Val) (vs : List Val)
    : ρ.bindAll (p :: ps) (v :: vs) = (ρ.set p.fvarId v).bindAll ps vs :=
  rfl

theorem bindAll_apply_of_not_mem (h : x ∉ ps.map (·.fvarId)) (vs : List Val)
    : ρ.bindAll ps vs x = ρ x := by
  induction ps generalizing ρ vs with
  | nil => simp
  | cons p ps ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp [ih h.2, set_ne _ _ h.1]

/-- Binding the same parameters preserves agreement outside of the parameters. -/
theorem bindAll_agree
    {ρ₁ ρ₂ : ValEnv} {vs : List Val}
    (hlen : vs.length = ps.length) (h : x ∉ ps.map (·.fvarId) → ρ₁ x = ρ₂ x)
    : ρ₁.bindAll ps vs x = ρ₂.bindAll ps vs x := by
  induction ps generalizing ρ₁ ρ₂ vs with
  | nil => simpa using h
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [bindAll_cons]
      refine ih (by simpa using hlen) fun hx => ?_
      by_cases hp : x = p.fvarId
      · simp [hp]
      · simp only [List.map_cons, List.mem_cons, hp, false_or] at h
        simp [set_ne _ _ hp, h hx]

theorem evalArgs_congr
    {ρ₁ ρ₂ : ValEnv} {as : Array (Arg .impure)} (h : ∀ x, Arg.fvar x ∈ as → ρ₁ x = ρ₂ x)
    : ρ₁.evalArgs as = ρ₂.evalArgs as := by
  rcases as with ⟨as⟩
  simp only [evalArgs, List.mem_toArray] at *
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha : ρ₁.evalArg a = ρ₂.evalArg a := by
      cases a with
      | erased => rfl
      | fvar y => exact h y (by simp)
      | type _ h => nomatch h
    simp only [List.mapM_cons, ha, ih fun x hx => h x (by simp [hx])]

theorem evalArgs_length {as : Array (Arg .impure)} {vs : List Val} (h : ρ.evalArgs as = some vs)
    : vs.length = as.size := by
  rcases as with ⟨as⟩
  simp only [evalArgs, List.size_toArray] at *
  induction as generalizing vs with
  | nil => simp_all
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq]
      at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [ih hbs]

theorem evalArgs_isSome
    {ρ : ValEnv} {as : Array (Arg .impure)} {vs : List Val} (h : ρ.evalArgs as = some vs)
    {x : FVarId} (hx : Arg.fvar x ∈ as)
    : (ρ x).isSome := by
  rcases as with ⟨as⟩
  simp only [ValEnv.evalArgs, List.mem_toArray] at h hx
  induction as generalizing vs with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq]
      at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [ValEnv.evalArg] at hb; simp [hb]
    · exact ih hbs hx

theorem evalArgs_eq_none
    {ρ : ValEnv} {as : Array (Arg .impure)} {x : FVarId} (hx : Arg.fvar x ∈ as) (hn : ρ x = none)
    : ρ.evalArgs as = none := by
  cases h : ρ.evalArgs as with
  | none => rfl
  | some vs => have := ValEnv.evalArgs_isSome h hx; simp [hn] at this

end Impure.ValEnv

namespace Impure.JEnv

theorem set_apply (J : JEnv) (j : FVarId) (Jj : Impure.Trace → List Val → Prop) (i : FVarId)
    : J.set j Jj i = if i = j then Jj else J i :=
  rfl

@[simp]
theorem set_same (J : JEnv) (j : FVarId) (Jj : Impure.Trace → List Val → Prop)
    : J.set j Jj j = Jj := by
  simp [set_apply]

@[simp]
theorem set_ne (J : JEnv) {j i : FVarId} (Jj : Impure.Trace → List Val → Prop) (h : i ≠ j)
    : J.set j Jj i = J i := by
  simp [set_apply, h]

theorem set_imp
    {J J' : JEnv} {S : FVarId → Prop}
    (j : FVarId)
    {Jj Jj' : Impure.Trace → List Val → Prop} (hj : ∀ t vs, Jj t vs → Jj' t vs)
    (h : ∀ i t vs, i ≠ j → S i → J i t vs → J' i t vs)
    : ∀ i t vs, S i → J.set j Jj i t vs → J'.set j Jj' i t vs := by
  intro i t vs hi
  simp only [set_apply]
  split
  · exact hj t vs
  · exact h i t vs ‹_› hi

end Impure.JEnv

/-! ## Orders on environments -/

/-- `Δ₁` is stronger than `Δ₂`: every contract derivable from `Δ₁` is derivable from `Δ₂`. -/
def Impure.Env.Le (Δ₁ Δ₂ : Env) : Prop := ∀ f args t P, Δ₁ f args t P → Δ₂ f args t P

def Impure.JEnv.Le (J₁ J₂ : JEnv) : Prop := ∀ j t vs, J₁ j t vs → J₂ j t vs

theorem Impure.Env.Le.refl (Δ : Env) : Δ.Le Δ := fun _ _ _ _ => id

theorem Impure.Env.Le.trans {Δ₁ Δ₂ Δ₃ : Env} (h₁ : Δ₁.Le Δ₂) (h₂ : Δ₂.Le Δ₃) : Δ₁.Le Δ₃ :=
  fun f as t P h => h₂ f as t P (h₁ f as t P h)

theorem Impure.JEnv.Le.refl (J : JEnv) : J.Le J := fun _ _ _ => id

theorem Impure.JEnv.Le.trans {J₁ J₂ J₃ : JEnv} (h₁ : J₁.Le J₂) (h₂ : J₂.Le J₃) : J₁.Le J₃ :=
  fun j t vs h => h₂ j t vs (h₁ j t vs h)

theorem Impure.JEnv.Le.set
    {J₁ J₂ : JEnv} (h : J₁.Le J₂)
    (j : FVarId)
    {Jj₁ Jj₂ : Impure.Trace → List Val → Prop} (hj : ∀ t vs, Jj₁ t vs → Jj₂ t vs)
    : (J₁.set j Jj₁).Le (J₂.set j Jj₂) := by
  intro i t vs
  simp only [JEnv.set]
  split
  · exact hj t vs
  · exact h i t vs

/-! ## Environment agreement -/

theorem Impure.ValEnv.evalArg_congr
    {ρ₁ ρ₂ : ValEnv} {a : Arg .impure} (h : ∀ x, a = .fvar x → ρ₁ x = ρ₂ x)
    : ρ₁.evalArg a = ρ₂.evalArg a := by
  cases a with
  | erased => rfl
  | fvar y => exact h y rfl
  | type _ h => nomatch h

theorem Impure.ValEnv.agree_set
    {ρ₁ ρ₂ : ValEnv} {S : FVarId → Prop} {y : FVarId} (v : Val) (h : ∀ x, x ≠ y → S x → ρ₁ x = ρ₂ x)
    : ∀ x, S x → ρ₁.set y v x = ρ₂.set y v x := by
  intro x hx
  by_cases hxy : x = y
  · simp [hxy]
  · simp [ValEnv.set_ne _ _ hxy, h x hxy hx]

/-! ## Borrowing variants -/

/-- The borrowing variants of the array accesses have the contracts of the originals. -/
def BorrowedContractsAgree (Δ : Env) : Prop := ∀ f fB, (f, fB) ∈ borrowedVariants → Δ fB = Δ f

end Lean.Compiler.LCNF.Sem
