module

public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpTypesEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic

/-!
The glue of the end-to-end theorems that belongs to no pass: the facts of `ToImpureOk` about the
environment, the store and the cache and the assumptions on the contracts carry over to the input
of `explicitBoxing` along `PassFrame` (`ToImpureOk.boxingEnv`, `ModuleAssumptions.of_sigTypes`),
and the side conditions of `rc_adequate` on the choice of the constants (`RcSide`) carry over along
the passes after `explicitRc` (`RcSide.of_kept`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec
open Sem.Impure

variable
  {f : Name} {auxs : List (List (Decl .impure))} {env : Environment} {bsigs : Sigs} {Δ : Env}
  {sigs sigs' : Std.HashMap Name (Signature .impure)}

/-! ## Before `explicitBoxing` -/

theorem AuxCacheSound.of_sigTypes
    {cache : List (AuxDeclCacheKey × Name)} (h : AuxCacheSound sigs cache)
    (he : ∀ f : Name, (sigs'[f]?).map sigTypes = (sigs[f]?).map sigTypes)
    : AuxCacheSound sigs' cache := by
  intro d a hm
  obtain ⟨hb, sig, hs, hps, h₁, h₂⟩ := h d a hm
  have hf := he a
  rw [hs] at hf
  obtain ⟨sig', hs', heq⟩ := Option.map_eq_some_iff.1 hf
  simp only [sigTypes, paramTypes, Prod.mk.injEq] at heq
  have hlen := congrArg List.length heq.2
  simp only [List.length_map, Array.length_toList] at hlen
  exact ⟨hb, sig', hs', hlen.trans hps, heq.1 ▸ h₁, heq.1 ▸ h₂⟩

/-- Stores related by `PassFrame` have the same parameter types, result types and result layouts. -/
theorem sameTypes_of_sigTypes {s s' : CompilerM.State}
    (he : ∀ f : Name, (s'.impureSigs[f]?).map sigTypes = (s.impureSigs[f]?).map sigTypes)
    (hrl : s'.resultLayouts = s.resultLayouts)
    : Sigs.SameTypes s.sigs s'.sigs := by
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩ <;> have hf := he f <;>
    cases h₁ : s.impureSigs[f]? <;> cases h₂ : s'.impureSigs[f]? <;>
    simp_all [Sigs.params, Sigs.ret, Sigs.resultLayout, CompilerM.StateModel.sigs, sigTypes, paramTypes]

theorem Sem.Sigs.SameTypes.params_empty {S S' : Sigs} (h : Sigs.SameTypes S S') {f : Name}
    (hf : S.params f = some #[]) : S'.params f = some #[] := by
  have := h.params f
  rw [hf] at this
  cases h' : S'.params f with
  | none => rw [h'] at this; cases this
  | some ps =>
    rw [h'] at this
    simp only [Option.map_some, Option.some.injEq, paramTypes] at this
    have hl := congrArg List.length this
    simp only [List.length_map, Array.length_toList, List.length_nil] at hl
    exact congrArg some (Array.eq_empty_of_size_eq_zero (by simpa using hl.symm))

theorem ExplicitBoxingSpec.ModuleAssumptions.nullaryTotal
    {cache : List (AuxDeclCacheKey × Name)} {S : Sigs}
    (h : ModuleAssumptions env bsigs cache Δ S) : Env.NullaryTotal S Δ :=
  fun f t P hP => let ⟨r, hr, ht, _⟩ := h.nullaryDet f t P hP; ⟨r, hr, ht⟩

/-- The assumptions on the contracts only depend on the types and result layouts of the store. -/
theorem ExplicitBoxingSpec.ModuleAssumptions.of_sameTypes
    {cache : List (AuxDeclCacheKey × Name)} {S S' : Sigs}
    (h : ModuleAssumptions env bsigs cache Δ S) (hst : Sigs.SameTypes S S')
    : ModuleAssumptions env bsigs cache Δ S' := by
  refine ⟨
    ⟨fun f args t P hΔ sig' hs' => ?_⟩,
    h.noBoxedVals,
    fun f t P hP => ?_,
    h.nullaryConst,
    fun d a hm t P hw => h.cached d a hm t P (Decl.wp_of_typesEq hst.symm hw)
  ⟩
  · have hp' : S'.params f = some sig'.signature.params := by simp [Sigs.params, hs']
    obtain ⟨ps, hps, he⟩ := hst.exists_params hp'
    simp only [Sigs.params, Option.map_eq_some_iff] at hps
    obtain ⟨sig, hs, rfl⟩ := hps
    exact Val.HasTys.of_types_eq he (h.typed.args f args t P hΔ sig hs)
  · obtain ⟨r, hr, ht, hd⟩ := h.nullaryDet f t P hP
    exact ⟨r, hr, fun rt hrt => ht rt ((hst.ret f).trans hrt), hd⟩

/--
The facts of `ToImpureOk` about the environment, the store and the cache before the impure passes
hold at the input of `explicitBoxing`.
-/
theorem _root_.Lean.Compiler.LCNF.Sem.ToImpureOk.boxingEnv
    {d₀ d : Array (Decl .impure)} {s₀ s : CompilerM.State} {c : CompilerM.Context}
    (h₀ : ToImpureOk d₀ s₀ c) (hf : PassFrame d₀ s₀ d s) (hb : BoxingInputOk d s)
    : BoxingEnvOk d s c := by
  have hmem := mem_names_iff hf.names
  have hform : ∀ n, BoxingNameForm n → s.impureSigs[n]? = s₀.impureSigs[n]? := fun n hn =>
    hf.sigs n fun x hx he => (hb.names x hx).2.1 (he ▸ hn)
  have hname₀ : ∀ x ∈ d, ∃ y ∈ d₀, y.name = x.name := fun x hx => (hmem x.name).1 ⟨x, hx, rfl⟩
  have hsig₀ : ∀ (g : Name) (sig : Signature .impure), s.impureSigs[g]? = some sig →
      ∃ sig₀ : Signature .impure, s₀.impureSigs[g]? = some sig₀ ∧ sig₀.type = sig.type
        ∧ sig₀.params.size = sig.params.size := by
    intro g sig hs
    have := hf.sigTypes g
    rw [hs] at this
    obtain ⟨sig₀, hs₀, he⟩ := Option.map_eq_some_iff.1 this.symm
    simp only [sigTypes, paramTypes, Prod.mk.injEq] at he
    have hl := congrArg List.length he.2
    simp only [List.length_map, Array.length_toList] at hl
    exact ⟨sig₀, hs₀, he.1, hl⟩
  refine {
    phase := h₀.phase
    imported := fun g sig hnb hs hg => ?_
    unsaved := fun x hx => ?_
    unsavedResultLayouts := fun x hx => ?_
    nullaryResultLayout := fun g sig hs hemp => ?_
    resultLayoutsOk := fun g rl hrl => ?_
    sigNames := fun g sig hs => ?_
    cacheNames := by rw [hf.cache]; exact h₀.cacheNames
    cacheFresh := fun x hx i => ?_
    cacheSound := by rw [hf.cache]; exact AuxCacheSound.of_sigTypes h₀.cacheSound hf.sigTypes
  }
  · have hg₀ : ∀ y ∈ d₀, y.name ≠ g := fun y hy he => by
      obtain ⟨x, hx, he'⟩ := (hmem g).2 ⟨y, hy, he⟩
      exact hg x hx he'
    have hsg : s.sigs g = s₀.sigs g := by
      simp only [CompilerM.StateModel.sigs, hf.sigs g hg, hf.resultLayouts]
    obtain ⟨hnb, sig₁, hs₁, hreq⟩ := hnb
    rw [hsg] at hs₁
    rw [hf.env] at hreq
    rw [hf.sigs g hg] at hs
    obtain ⟨sig', h₁, h₂⟩ := h₀.imported g sig ⟨hnb, sig₁, hs₁, hreq⟩ hs hg₀
    refine ⟨sig', by rw [hform _ (.inl ⟨_, rfl⟩)]; exact h₁, h₂, ?_⟩
    rw [hf.resultLayouts]
    cases hr : s₀.resultLayouts[mkBoxedName g]? with
    | none => rfl
    | some rl => exact ((h₀.resultLayoutsOk _ _ hr).2.2.1 ⟨g, rfl⟩).elim
  · obtain ⟨y, hy, he⟩ := hname₀ x hx
    obtain ⟨h₁, h₂⟩ := h₀.unsaved y hy
    rw [← he, hform _ (.inl ⟨_, rfl⟩)]
    exact ⟨h₁, fun i => by rw [hform _ (.inr ⟨_, _, rfl⟩)]; exact h₂ i⟩
  · obtain ⟨y, hy, he⟩ := hname₀ x hx
    rw [hf.resultLayouts, ← he]
    refine ⟨?_, h₀.unsavedResultLayouts y hy⟩
    cases hr : s₀.resultLayouts[mkBoxedName y.name]? with
    | none => rfl
    | some rl => exact ((h₀.resultLayoutsOk _ _ hr).2.2.1 ⟨y.name, rfl⟩).elim
  · obtain ⟨sig₀, hs₀, -, hsz⟩ := hsig₀ g sig hs
    rw [hf.resultLayouts]
    refine h₀.nullaryResultLayout g sig₀ hs₀ ?_
    simp only [Array.isEmpty_iff_size_eq_zero] at hemp ⊢
    omega
  · rw [hf.resultLayouts] at hrl
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h₀.resultLayoutsOk g rl hrl
    refine ⟨h₁, h₂, h₃, by rw [hf.env]; exact h₄, fun sig hs => ?_⟩
    obtain ⟨sig₀, hs₀, ht, -⟩ := hsig₀ g sig hs
    exact ht ▸ h₅ sig₀ hs₀
  · by_cases hg : ∃ x ∈ d, x.name = g
    · obtain ⟨x, hx, rfl⟩ := hg
      rw [hb.savedEq x hx] at hs
      cases hs
      rfl
    · rw [hf.sigs g fun x hx he => hg ⟨x, hx, he⟩] at hs
      exact h₀.sigNames g sig hs
  · obtain ⟨y, hy, he⟩ := hname₀ x hx
    rw [hf.cache, ← he]
    exact h₀.cacheFresh y hy i

/-! ## After `explicitRc` -/

theorem StoreEq.sigs_eq {s s' : CompilerM.State} (h : StoreEq s s') : s'.sigs = s.sigs :=
  CompilerM.StateModel.sigs_eq h.2.1 h.2.2.2.2

/--
`rc_adequate` needs no result layouts for names without parameters and for the borrowing variants
of the builtins.
-/
theorem CompilerM.State.resultLayoutsOk {s : CompilerM.State}
    (hnull : ∀ (f : Name) (sig : Signature .impure),
      s.impureSigs[f]? = some sig → sig.params.isEmpty → s.resultLayouts[f]? = none)
    (hb : ∀ f ∈ builtinNames, s.resultLayouts[f]? = none)
    : s.sigs.ResultLayoutsOk := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · simp only [Sigs.params, Sigs.resultLayout, CompilerM.StateModel.sigs] at hf ⊢
    cases hs : s.impureSigs[f]? with
    | none => simp
    | some sig =>
      simp only [hs, Option.map_some, Option.some.injEq] at hf
      simp [hnull f sig hs (by simp [hf])]
  · have hmem : f ∈ builtinNames := by
      unfold borrowedDerived at hf
      obtain ⟨ds, hfind⟩ := Option.isSome_iff_exists.1 hf
      obtain ⟨b, hb, hsome⟩ := List.exists_of_findSome?_eq_some hfind
      cases hbv : b.borrowed? with
      | none => simp [hbv] at hsome
      | some bv =>
        simp only [hbv, Option.bind_some] at hsome
        split at hsome
        · rename_i he
          have he' : bv.name = f := by simpa using he
          exact he' ▸ Builtin.mem_builtinNames hb (Builtin.borrowed_mem_names hbv)
        · cases hsome
    simp only [Sigs.resultLayout, CompilerM.StateModel.sigs]
    cases s.impureSigs[f]? <;> simp [hb f hmem]

theorem Sem.Code.NullaryIn.nullaryOk
    {S : Sigs} {consts : Name → Prop} {c : Code .impure}
    (h : Code.NullaryIn (fun f => S.params f = some #[]) c)
    : Code.NullaryIn (NullaryOk S consts consts) c := by
  classical
  refine ExplicitBoxingSpec.Code.NullaryIn.mono_refs (fun f _ hf => ?_) h
  by_cases hc : consts f
  · exact .inl hc
  · exact .inr ⟨hc, hf⟩

/--
The side conditions of `rc_adequate` on `decls` for the signature `S` and the constants `consts`
other than the typing: the signatures agree, the constants of `decls` and only names without
parameters are in `consts`, and the calls without arguments are of constants or of declarations
without parameters.
-/
structure RcSide (S : Sigs) (consts : Name → Prop) (decls : Array (Decl .impure)) : Prop where
  agrees : S.Agrees decls
  constsIn : ∀ decl ∈ decls, Decl.IsConst decl → consts decl.name
  constParams : ∀ c, consts c → S.params c = some #[]
  nullary : Decls.NullaryIn (NullaryOk S consts consts) decls

theorem RcSide.of_kept
    {S : Sigs} {consts : Name → Prop} {d d' : Array (Decl .impure)} (h : RcSide S consts d)
    (hk : SigsKept d d') (hn : ∀ P, Decls.NullaryIn P d → Decls.NullaryIn P d')
    : RcSide S consts d' where
  agrees := hk.agrees h.agrees
  constsIn x hx hc := by
    obtain ⟨y, hy, he, hc⟩ := hk.consts x hx hc
    exact he ▸ h.constsIn y hy hc
  constParams := h.constParams
  nullary := hn _ h.nullary

end Lean.Compiler.LCNF
