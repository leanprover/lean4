module

public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Values
import all Lean.Compiler.LCNF.Types

/-!
Definitions and lemmas about the output of `explicitBoxing` (`Shape`) that its Impure-level refinement
(`Sem.lean`, `SemMain.lean`) uses: the values of the constants that auxiliary declarations box
(`ConstVal`, `ConstImpureWp`), the condition on the binders of the output (`SimInv`), and the auxiliary
declarations that casts call (`AuxSpec`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem
open Sem.Impure

/-! ## Environments -/

theorem Impure.ValEnv.evalArgs_empty (ρ : ValEnv) : ρ.evalArgs #[] = some [] := rfl

theorem orel_cases {r : α → β → Prop} {o₁ : Option α} {o₂ : Option β} (h : Option.Rel r o₁ o₂)
    : (o₁ = none ∧ o₂ = none) ∨ ∃ a b, o₁ = some a ∧ o₂ = some b ∧ r a b := by
  cases h <;> simp_all

/-! ## Related environments -/

/--
The value of a constant: the literal, or the value that the nullary call determines after any
history, without events.
-/
def ConstVal (Δ : Env) : LetValue .impure → Val → Prop
  | .lit l, r => r = Val.ofLit l
  | .fap c _, r => ∀ t, Δ c [] t (fun t' x => t' = [] ∧ x = r)
  | _, _ => True

/-- The binders of `c₂` are unique and capture no variable that the relation refers to. -/
def SimInv (Γ : Binds) (σ : CastVars) (c₁ c₂ : Code .impure) : Prop :=
  (Code.binders c₂).Nodup ∧ (∀ y, Code.fv c₁ y → y ∉ Code.binders c₂)
    ∧ (∀ y x, σ y = some x → y ∉ Code.binders c₂ ∧ x ∉ Code.binders c₂ ∧ ¬ Code.fv c₁ y)
    ∧ (∀ y v, Γ y = some v → y ∉ Code.binders c₂)

theorem SimInv.sub
    {Γ : Binds} {σ σ' : CastVars} {c₁ c₂ k₁ k₂ : Code .impure}
    (hi : SimInv Γ σ c₁ c₂) (hb : (Code.binders k₂).Sublist (Code.binders c₂))
    (hfv : ∀ y, Code.fv k₁ y → Code.fv c₁ y) (hσ : ∀ y x, σ' y = some x → σ y = some x)
    : SimInv Γ σ' k₁ k₂ := ⟨
  hi.1.sublist hb,
  fun y hy hm => hi.2.1 y (hfv y hy) (hb.subset hm),
  fun y x h =>
    have h' := hi.2.2.1 y x (hσ y x h)
    ⟨fun hm => h'.1 (hb.subset hm), fun hm => h'.2.1 (hb.subset hm), fun hy => h'.2.2 (hfv y hy)⟩,
  fun y v h hm => hi.2.2.2 y v h (hb.subset hm)
⟩

/-! ## Constants and auxiliary declarations -/

/-- The semantics of a nullary declaration that boxes the constant `v`. -/
def ConstImpureWp (sig : Sigs) (Δ : Env) : LetValue .impure → Impure.Trace → Impure.Post → Prop
  | .lit l, t, Q => Q t (Val.ofLit l)
  | .fap c _, t, Q => Impure.Call sig Δ c [] t Q
  | _, _, _ => False

/-- The auxiliary declarations that casts call. -/
abbrev AuxSpec
    (cache : List (AuxDeclCacheKey × Name)) (auxs : List (List (Decl .impure))) (Aux : AuxName)
    : Prop :=
  ∀ a v t₁ t₂,
    Aux a v t₁ t₂
      → (∃ as ∈ auxs, ∃ d ∈ as, d.name = a ∧ BoxConstDecl v t₁ t₂ d)
        ∨ CachedBoxConst cache a v t₁ t₂

/-! ## Boxed versions -/

theorem mapM_evalArg_eq_some {ρ : ValEnv}
    : (as : List (Arg .impure)) → (vs : List Val) → as.length = vs.length
      → (∀ i (h : i < as.length) (h' : i < vs.length), ρ.evalArg as[i] = some vs[i])
      → as.mapM ρ.evalArg = some vs
  | [], [], _, _ => rfl
  | a :: as, v :: vs, hl, h => by
    have h₀ := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h₀
    have ih :=
      mapM_evalArg_eq_some as vs (by simpa using hl) fun i hi hi' => by
        have := h (i + 1) (by simpa using hi) (by simpa using hi')
        simpa only [List.getElem_cons_succ] using this
    simp [List.mapM_cons, h₀, ih]
  | [], _ :: _, hl, _
  | _ :: _, [], hl, _ => by
    simp at hl

theorem bindAll_getElem {ρ : ValEnv}
    : (ps : List (Param .impure)) → (vs : List Val) → (ps.map (·.fvarId)).Nodup
      → ∀ i (h : i < ps.length) (h' : i < vs.length), ρ.bindAll ps vs ps[i].fvarId = some vs[i]
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h' => by simp at h'
  | p :: ps, v :: vs, hnd, i, h, h' => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [ValEnv.bindAll_cons]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [ValEnv.bindAll_apply_of_not_mem hnd.1]
      simp
    | succ i => simpa using bindAll_getElem ps vs hnd.2 i (by simpa using h) (by simpa using h')

/-! ## Modules -/

theorem mem_pre
    {auxs : List (List (Decl .impure))} {outs : List (Decl .impure)} {d : Decl .impure}
    (h : d ∈ (List.zipWith (fun as d => as ++ [d]) auxs outs).flatten)
    : (∃ as ∈ auxs, d ∈ as) ∨ d ∈ outs := by
  induction auxs generalizing outs with
  | nil => simp at h
  | cons as auxs ih =>
    cases outs with
    | nil => simp at h
    | cons o outs =>
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.mem_append, List.mem_singleton]
        at h
      rcases h with (h | rfl) | h
      · exact .inl ⟨as, List.mem_cons_self, h⟩
      · exact .inr List.mem_cons_self
      · grind

theorem Rel.params_eq
    {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout}
    {d₁ d₂ : Decl .impure} (h : Rel B Aux S R d₁ d₂)
    : d₂.params = d₁.params := by
  obtain ⟨mid, hm, -, -, rfl⟩ := h
  exact congrArg (·.params) hm

/-! ## Step-indexed contracts -/

theorem RequiresBoxedVersion.params_ne
    {env : Environment} {sig : Sig}
    (h : RequiresBoxedVersion env sig = true) (hrl : sig.resultLayout = none)
    : sig.signature.params ≠ #[] := by
  intro hp
  simp [RequiresBoxedVersion, hp, hrl] at h

end Lean.Compiler.LCNF.ExplicitBoxingSpec
