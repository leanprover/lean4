module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.ElimDead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Basic

/-!
`ElimDeadSpec.Code.elimDead` and `ElimDeadSpec.Decl.elimDeadVars` preserve the well-formedness
invariants of `Semantics/Generic/Invariants.lean`, and the used set only grows and contains the free
variables of the produced code.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem

/-! ## Used sets -/

variable {x : FVarId} {c c' : Code .impure} {s s' : Used} {decl : Decl .impure}

theorem Used.insert_iff (s : Used) (y x : FVarId) : s.insert y x = true ↔ x = y ∨ s x = true := by
  simp [Used.insert]

theorem collectArg_iff (s : Used) (a : Arg .impure) (x : FVarId)
    : collectArg s a x = true ↔ s x = true ∨ a = .fvar x := by
  cases a with
  | erased => simp [collectArg]
  | fvar y =>
    rw [collectArg, Used.insert_iff, Arg.fvar.injEq, or_comm]
    exact or_congr_right ⟨Eq.symm, Eq.symm⟩
  | type _ h => nomatch h

theorem collectArgs_iff (s : Used) (as : Array (Arg .impure)) (x : FVarId)
    : collectArgs s as x = true ↔ s x = true ∨ .fvar x ∈ as := by
  rcases as with ⟨l⟩
  simp only [collectArgs, List.foldl_toArray', List.mem_toArray]
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, collectArg_iff, List.mem_cons]
    constructor <;> grind

theorem collectLetValue_mono (s : Used) (v : LetValue .impure) (h : s x = true)
    : collectLetValue s v x = true := by
  cases v <;> simp [collectLetValue, collectArgs_iff, Used.insert_iff, h]

theorem collectLetValue_fv (s : Used) {v : LetValue .impure} (h : LetValue.fv v x)
    : collectLetValue s v x = true := by
  cases v <;> simp only [LetValue.fv] at h
    <;> simp only [collectLetValue, collectArgs_iff, Used.insert_iff] <;> grind

theorem collectLetValue_cases (s : Used) (v : LetValue .impure) (h : collectLetValue s v x = true)
    : s x = true ∨ LetValue.fv v x := by
  cases v <;> simp_all [collectLetValue, collectArgs_iff, Used.insert_iff, LetValue.fv] <;> grind

/-! ## Facts about `Code.elimDead` -/

def Used.Sub (s s' : Used) : Prop := ∀ x, s x = true → s' x = true

theorem Used.Sub.refl (s : Used) : Used.Sub s s := fun _ => id

theorem Used.Sub.trans {s₁ s₂ s₃ : Used} (h₁ : Used.Sub s₁ s₂) (h₂ : Used.Sub s₂ s₃)
    : Used.Sub s₁ s₃ := fun x hx =>
  h₂ x (h₁ x hx)

theorem Used.sub_insert (s : Used) (y : FVarId) : Used.Sub s (s.insert y) := fun x hx => by
  simp [Used.insert, hx]

theorem Used.sub_collectArg (s : Used) (a : Arg .impure) : Used.Sub s (collectArg s a) :=
  fun _ hx => (collectArg_iff _ _ _).2 (.inl hx)

theorem Used.sub_collectArgs (s : Used) (as : Array (Arg .impure))
    : Used.Sub s (collectArgs s as) := fun _ hx =>
  (collectArgs_iff _ _ _).2 (.inl hx)

theorem Used.sub_collectLetValue (s : Used) (v : LetValue .impure)
    : Used.Sub s (collectLetValue s v) := fun _ =>
  collectLetValue_mono _ _

/-- The used set only grows. -/
theorem Code.ED.sub (h : Code.ED c s c' s') : Used.Sub s s' := by
  induction h using Code.ED.rec (motive_2 := fun _ s _ s' _ => Used.Sub s s')
    <;> grind [Used.Sub.refl, Used.Sub.trans, Used.sub_insert, Used.sub_collectArg,
      Used.sub_collectArgs, Used.sub_collectLetValue]

theorem Alts.ED.sub
    {alts : List (Alt .impure)} {alts' : List (Alt .impure)} (h : Alts.ED alts s alts' s')
    : Used.Sub s s' := by
  induction h using Alts.ED.rec (motive_1 := fun _ _ _ _ _ => True) <;> try exact True.intro
  all_goals grind [→ Code.ED.sub, Used.Sub]

theorem Code.ED.mono (h : Code.ED c s c' s') : ∀ x, s x = true → s' x = true := h.sub

/-- The used set contains the free variables of the output. -/
theorem Code.ED.used_fv (h : Code.ED c s c' s')
    : (∀ x, Code.fv c' x → s' x = true) ∧ ∀ x, Code.jfv c' x → s' x = true := by
  induction h using
      Code.ED.rec
        (motive_2 := fun _ _ alts' s' _ =>
          (∀ x, Alts.fv alts' x → s' x = true) ∧ ∀ x, Alts.jfv alts' x → s' x = true)
    <;> grind [Code.fv, Code.jfv, Alts.fv, Alts.jfv, → Code.ED.sub, → Alts.ED.sub, Used.Sub,
      Used.insert_iff, collectArg_iff, collectArgs_iff, collectLetValue_mono, collectLetValue_fv]

theorem Code.ED.fv_used (h : Code.ED c s c' s') (hx : Code.fv c' x) : s' x = true :=
  h.used_fv.1 x hx

theorem Code.ED.jfv_used (h : Code.ED c s c' s') (hx : Code.jfv c' x) : s' x = true :=
  h.used_fv.2 x hx

/-- The free variables of the output are ones of the input. -/
theorem Code.ED.fv (h : Code.ED c s c' s') : ∀ x, Code.fv c' x → Code.fv c x := by
  induction h using
      Code.ED.rec (motive_2 := fun alts _ alts' _ _ => ∀ x, Alts.fv alts' x → Alts.fv alts x)
    <;> grind [Code.fv, Alts.fv, Code.ED.fv_used]

theorem Code.ED.jfv (h : Code.ED c s c' s') : ∀ x, Code.jfv c' x → Code.jfv c x := by
  induction h using
      Code.ED.rec (motive_2 := fun alts _ alts' _ _ => ∀ x, Alts.jfv alts' x → Alts.jfv alts x)
    <;> grind [Code.jfv, Alts.jfv, Code.ED.jfv_used]

theorem Code.ED.binders (h : Code.ED c s c' s') : (Code.binders c').Sublist (Code.binders c) := by
  induction h using
      Code.ED.rec
        (motive_2 := fun alts _ alts' _ _ => (Alts.binders alts').Sublist (Alts.binders alts))
    <;> grind [Code.binders, Alts.binders, List.Sublist.append, List.Sublist.trans]

/-! ## Conditions on all instructions -/

/-- `elimDead` only drops instructions, so it preserves every condition on the instructions. -/
theorem Code.ED.allH {H : Head → Prop} (h : Code.ED c s c' s')
    : Code.AllH H c → Code.AllH H c' := by
  induction h using
      Code.ED.rec
        (motive_2 := fun alts _ alts' _ _ =>
          (Alts.AllH H alts → Alts.AllH H alts') ∧ alts'.map Alt.info? = alts.map Alt.info?)
    <;> grind [Alt.info?, Alt.getCode, Code.all_cases_mk]

theorem Decl.elimDeadVars_allH {H : Head → Prop} (h : Decl.AllH H decl)
    : Decl.AllH H (Decl.elimDeadVars decl) :=
  h.mapCode fun c _ => (Code.ed_elimDead c _).allH

/-! ## Declarations -/

@[simp]
theorem Decl.name_elimDeadVars (decl : Decl .impure)
    : (ElimDeadSpec.Decl.elimDeadVars decl).name = decl.name :=
  rfl

@[simp]
theorem Decl.params_elimDeadVars (decl : Decl .impure)
    : (ElimDeadSpec.Decl.elimDeadVars decl).params = decl.params :=
  rfl

theorem Decl.value_elimDeadVars (decl : Decl .impure)
    : (ElimDeadSpec.Decl.elimDeadVars decl).value
      = decl.value.mapCode fun c => (ElimDeadSpec.Code.elimDead c fun _ => false).1 :=
  rfl

theorem Decl.elimDeadVars_uniqueBinders (hu : Decl.UniqueBinders decl)
    : Decl.UniqueBinders (ElimDeadSpec.Decl.elimDeadVars decl) := by
  have hp : Decl.paramIds (ElimDeadSpec.Decl.elimDeadVars decl) = Decl.paramIds decl := rfl
  rcases hv : decl.value with c | e
    <;> simp only [Decl.UniqueBinders, Decl.value_elimDeadVars, hv, DeclValue.mapCode, hp] at hu ⊢
  · exact hu.sublist ((Code.ed_elimDead c _).binders.append_left _)
  · exact hu

theorem Decl.elimDeadVars_closed (hcl : Decl.Closed decl)
    : Decl.Closed (ElimDeadSpec.Decl.elimDeadVars decl) := by
  have hp : Decl.paramIds (ElimDeadSpec.Decl.elimDeadVars decl) = Decl.paramIds decl := rfl
  rcases hv : decl.value with c | e
    <;> simp only [Decl.Closed, Decl.value_elimDeadVars, hv, DeclValue.mapCode, hp] at hcl ⊢
  have f := Code.ed_elimDead c fun _ => false
  exact ⟨fun x hx => hcl.1 x (f.fv x hx), fun x hx => hcl.2 x (f.jfv x hx)⟩

theorem Decl.elimDeadVars_wf (hwf : Decl.WF decl)
    : Decl.WF (ElimDeadSpec.Decl.elimDeadVars decl) := ⟨
  Decl.elimDeadVars_uniqueBinders hwf.uniqueBinders,
  Decl.elimDeadVars_closed hwf.closed,
  Decl.elimDeadVars_allH hwf.casesWF
⟩

end Lean.Compiler.LCNF.ElimDeadSpec
