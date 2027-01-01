module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
import all Lean.Compiler.LCNF.Basic

/-!
`ImpureOk` after relational passes (`ImpureOk.of_rel`) and per-declaration `map` passes (`ImpureOk.map`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ExplicitBoxingSpec

/-- The `let` values that apply `f`. -/
def RefsVal (f : Name) (v : LetValue .impure) : Prop := ∃ args, v = .fap f args ∨ v = .pap f args

mutual

/-- Some `letValues` in `c` calls `f`. -/
def Code.HasLetValues (f : Name) : Code .impure → Prop
  | .letValues _ f' _ k _ => f = f' ∨ Code.HasLetValues f k
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ => Code.HasLetValues f k
  | .jp ⟨_, _, _, _, b⟩ k => Code.HasLetValues f b ∨ Code.HasLetValues f k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.HasLetValues f alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => False

def Alts.HasLetValues (f : Name) : List (Alt .impure) → Prop
  | [] => False
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.HasLetValues f k ∨ Alts.HasLetValues f alts

end

mutual

theorem Code.refs_iff (f : Name)
    : ∀ c : Code .impure, Code.Refs c f ↔ Code.HasLet (RefsVal f) c ∨ Code.HasLetValues f c
  | .let decl k => by
    simp only [Code.Refs, Code.HasLet, Code.HasLetValues, RefsVal, Code.refs_iff f k, or_assoc]
  | .letValues _ f' _ k _ => by
    simp only [Code.Refs, Code.HasLet, Code.HasLetValues, Code.refs_iff f k]
    grind
  | .jp ⟨_, _, _, _, b⟩ k => by
    simp only [Code.Refs, Code.HasLet, Code.HasLetValues, Code.refs_iff f b, Code.refs_iff f k]
    grind
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => by
    simp only [Code.Refs, Code.HasLet, Code.HasLetValues, Alts.refs_iff f alts]
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ => by
    simp only [Code.Refs, Code.HasLet, Code.HasLetValues, Code.refs_iff f k]
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => by
    simp [Code.Refs, Code.HasLet, Code.HasLetValues]

theorem Alts.refs_iff (f : Name)
    : ∀ alts : List (Alt .impure),
      Alts.Refs alts f ↔ Alts.HasLet (RefsVal f) alts ∨ Alts.HasLetValues f alts
  | [] => by simp [Alts.Refs, Alts.HasLet, Alts.HasLetValues]
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts => by
    simp only [Alts.Refs, Alts.HasLet, Alts.HasLetValues, Code.refs_iff f k, Alts.refs_iff f alts]
    grind

end

/-! ## Relational `ImpureOk` transport -/

theorem BoxingNamesFree.of_rel
    {decls decls' : Array (Decl .impure)} {R : Decl .impure → Decl .impure → Prop}
    (h : BoxingNamesFree decls)
    (hex : ∀ d' ∈ decls', ∃ d ∈ decls, R d d')
    (hname : ∀ d d', d ∈ decls → R d d' → d'.name = d.name)
    (hrefs : ∀ d d', d ∈ decls → R d d' → ∀ c', d'.value = .code c' → ∀ f, Code.Refs c' f →
      ∃ c, d.value = .code c ∧ Code.Refs c f)
    : BoxingNamesFree decls' := by
  intro d' hd'
  obtain ⟨d, hd, hr⟩ := hex d' hd'
  obtain ⟨h₁, h₂, h₃⟩ := h d hd
  refine ⟨by rw [hname d d' hd hr]; exact h₁, by rw [hname d d' hd hr]; exact h₂, fun c' hv f hf => ?_⟩
  obtain ⟨c, hc, hr'⟩ := hrefs d d' hd hr c' hv f hf
  exact h₃ c hc f hr'

theorem SigsKnown.of_rel
    {sigs sigs' : Std.HashMap Name (Signature .impure)} {d d' : Decl .impure}
    (h : SigsKnown sigs d)
    (hs : ∀ f : Name, (sigs[f]?).isSome → (sigs'[f]?).isSome)
    (hrefs : ∀ c', d'.value = .code c' → ∀ f, Code.Refs c' f →
      ∃ c, d.value = .code c ∧ Code.Refs c f)
    : SigsKnown sigs' d' := by
  unfold SigsKnown at *
  rcases hv' : d'.value with c' | e'
  · intro f hf
    obtain ⟨c, hv, hf'⟩ := hrefs c' hv' f hf
    rw [hv] at h
    exact hs f (h f hf')
  · trivial

theorem NGenFresh.of_genRange
    {decls : Array (Decl .impure)} {g g' : NameGenerator} {d' : Decl .impure}
    (hngen : ∀ d ∈ decls, NGenFresh g d) (hngle : NGLe g g')
    (hvars : ∀ x ∈ Decl.vars d', (∃ d ∈ decls, x ∈ Decl.vars d) ∨ GenRange g g' x)
    : NGenFresh g' d' := fun x hx i hi he => by
  rcases hvars x hx with ⟨d, hd, hxd⟩ | hgr
  · exact NGenFresh.mono (hngen d hd) hngle x hxd i hi he
  · exact GenRange.not_genFrom hgr ⟨i, hi, he⟩ (Nat.le_refl _)

/--
Transports `ImpureOk` across a relational pass from `decls` in `s` to `decls'` in `s'`, preserving
names, references, and `env`, and keeping existing signatures present (possibly updated).
-/
theorem ImpureOk.of_rel
    {st st' : ImpureStage} {decls decls' : Array (Decl .impure)} {s s' : CompilerM.State}
    {R : Decl .impure → Decl .impure → Prop}
    (hok : ImpureOk st decls s)
    (hex : ∀ d' ∈ decls', ∃ d ∈ decls, R d d')
    (hname : ∀ d d', d ∈ decls → R d d' → d'.name = d.name)
    (hrefs : ∀ d d', d ∈ decls → R d d' → ∀ c', d'.value = .code c' → ∀ f, Code.Refs c' f →
      ∃ c, d.value = .code c ∧ Code.Refs c f)
    (henv : s'.env = s.env)
    (hsigsSome : ∀ f : Name, (s.impureSigs[f]?).isSome → (s'.impureSigs[f]?).isSome)
    (hwf : Decls.WF decls')
    (htyped : ∀ d' ∈ decls', Decl.ImpureTypedInv st' s'.sigs d')
    (hvars : VarsDisjoint decls')
    (hlctx : ∀ d' ∈ decls', Decl.InLCtx s'.lctx d')
    (hlctxTypes : LCtx.TypesClosed s'.lctx)
    (hngen : ∀ d' ∈ decls', NGenFresh s'.ngen d')
    (hletsFresh : LetsFresh s'.ngen s'.lctx)
    (hsaved : ∀ d' ∈ decls', ∃ sig, s'.impureSigs[d'.name]? = some sig ∧ Impure.Decl.SigAgrees sig d')
    (hsigTypes : SigImpureTypesKnown s'.impureSigs)
    (hbuiltinSigs : BuiltinSigsAgree s'.impureSigs)
    (hctorArity : ∀ d' ∈ decls', Decl.CtorArity d')
    (hreuseSizes : ∀ d' ∈ decls', Decl.ReuseSizes d')
    (hresetsDead : ∀ d' ∈ decls', Decl.ResetsDead d')
    (himpureTypes : ∀ d' ∈ decls', Decl.ImpureTypesKnown d')
    (hcasesObj : ∀ d' ∈ decls', Decl.CasesOk CasesObjTy d')
    (hcovered : ∀ d' ∈ decls', Decl.CtorsCoveredR d' ∧ Decl.ReuseCovered d')
    (hcasesImpure : ∀ d' ∈ decls', Decl.CasesImpureTypesKnown d')
    : ImpureOk st' decls' s' := by
  exact {
    wf := hwf
    typed := htyped
    names := BoxingNamesFree.of_rel hok.names hex hname hrefs
    vars := hvars
    lctx := hlctx
    lctxTypes := hlctxTypes
    ngen := hngen
    letsFresh := hletsFresh
    sigsKnown := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact SigsKnown.of_rel (hok.sigsKnown d hd) hsigsSome (hrefs d d' hd hr)
    saved := hsaved
    sigImpureTypesKnown := hsigTypes
    builtinSigs := hbuiltinSigs
    builtinNames := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      rw [hname d d' hd hr]
      exact hok.builtinNames d hd
    ctorArity := hctorArity
    reuseSizes := hreuseSizes
    resetsDead := hresetsDead
    impureTypesKnown := himpureTypes
    casesObj := hcasesObj
    builtinsExtern := by rw [henv]; exact hok.builtinsExtern
    covered := hcovered
    casesImpureTypesKnown := hcasesImpure
  }

/-- The facts of `ImpureOk` that the transformation `g` of a declaration `d` keeps. -/
structure MapOk (st st' : ImpureStage) (S : Sigs) (g : Decl .impure → Decl .impure) (d : Decl .impure)
    : Prop where
  sig : (g d).toSignature = d.toSignature
  vars : ∀ x ∈ Decl.vars (g d), x ∈ Decl.vars d
  refs : ∀ c', (g d).value = .code c' → ∀ f, Code.Refs c' f → ∃ c, d.value = .code c ∧ Code.Refs c f
  code : (∃ c, (g d).value = .code c) → ∃ c, d.value = .code c
  wf : Decl.WF (g d)
  typed : Decl.ImpureTypedInv st' S (g d)
  ctorArity : Decl.CtorArity (g d)
  reuseSizes : Decl.ReuseSizes (g d)
  resetsDead : Decl.ResetsDead (g d)
  impureTypesKnown : Decl.ImpureTypesKnown (g d)
  casesObj : Decl.CasesOk CasesObjTy (g d)
  covered : Decl.CtorsCoveredR (g d) ∧ Decl.ReuseCovered (g d)
  casesImpureTypesKnown : Decl.CasesImpureTypesKnown d → Decl.CasesImpureTypesKnown (g d)

theorem MapOk.name
    {st st' : ImpureStage} {S : Sigs} {g : Decl .impure → Decl .impure} {d : Decl .impure}
    (h : MapOk st st' S g d)
    : (g d).name = d.name :=
  congrArg Signature.name h.sig

theorem MapOk.type
    {st st' : ImpureStage} {S : Sigs} {g : Decl .impure → Decl .impure} {d : Decl .impure}
    (h : MapOk st st' S g d)
    : (g d).type = d.type :=
  congrArg Signature.type h.sig

theorem MapOk.params
    {st st' : ImpureStage} {S : Sigs} {g : Decl .impure → Decl .impure} {d : Decl .impure}
    (h : MapOk st st' S g d)
    : (g d).params = d.params :=
  congrArg Signature.params h.sig

/--
A pass that transforms each declaration of `decls` by `g` keeping the facts `MapOk`, and that only
changes the local context, only at the variables of `decls`, to one recording its output, keeps
`ImpureOk` and what `PassFrame` records.
-/
theorem ImpureOk.map
    {st st' : ImpureStage} {decls : Array (Decl .impure)} {s s' : CompilerM.State}
    {g : Decl .impure → Decl .impure}
    (hok : ImpureOk st decls s) (hg : ∀ d ∈ decls, MapOk st st' s.sigs g d)
    (hs : s' = { s with lctx := s'.lctx }) (hl : ∀ d' ∈ decls.map g, Decl.InLCtx s'.lctx d')
    (hfr : LCtxFrame (fun x => ∃ d ∈ decls, x ∈ Decl.vars d) s.lctx s'.lctx)
    : ImpureOk st' (decls.map g) s' ∧ PassFrame decls s (decls.map g) s' := by
  have hsig : s'.impureSigs = s.impureSigs := by rw [hs]
  have hrl : s'.resultLayouts = s.resultLayouts := by rw [hs]
  have hngle : NGLe s.ngen s'.ngen := by rw [hs]; exact NGLe.refl _
  have hex : ∀ d' ∈ decls.map g, ∃ d ∈ decls, d' = g d := fun d' hd' => by
    obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
    exact ⟨d, hd, rfl⟩
  refine ⟨
    hok.of_rel hex
      (fun d _ hd hr => hr ▸ (hg d hd).name)
      (fun d _ hd hr => hr ▸ (hg d hd).refs)
      (by rw [hs]) (fun _ h => by rwa [hsig])
      ⟨?_, fun d' hd' => by obtain ⟨d, hd, rfl⟩ := hex d' hd'; exact (hg d hd).wf⟩
      (fun d' hd' => by
        obtain ⟨d, hd, rfl⟩ := hex d' hd'
        rw [CompilerM.StateModel.sigs_eq hsig hrl]; exact (hg d hd).typed)
      ?_ hl (hfr.types hok.lctxTypes)
      (fun d' hd' =>
        NGenFresh.of_genRange hok.ngen hngle fun x hx => by
          obtain ⟨d, hd, rfl⟩ := hex d' hd'; exact .inl ⟨d, hd, (hg d hd).vars x hx⟩)
      (letsFresh_step hok.letsFresh (fun d hd => hok.ngen d (Array.mem_toList_iff.1 hd))
        hngle.1 hngle.2 fun x hx =>
        hfr.lets x fun ⟨d, hd, hxd⟩ => hx (.inl ⟨d, Array.mem_toList_iff.2 hd, hxd⟩))
      (fun d' hd' => by
        obtain ⟨d, hd, rfl⟩ := hex d' hd'
        obtain ⟨sig, hs₁, h₁, h₂⟩ := hok.saved d hd
        exact ⟨sig, by rw [hsig, (hg d hd).name]; exact hs₁,
          by rw [(hg d hd).type]; exact h₁, by rw [(hg d hd).params]; exact h₂⟩)
      (by rw [hsig]; exact hok.sigImpureTypesKnown)
      (by rw [hsig]; exact hok.builtinSigs)
      (fun d' hd' => by obtain ⟨d, hd, rfl⟩ := hex d' hd'; exact (hg d hd).ctorArity)
      (fun d' hd' => by obtain ⟨d, hd, rfl⟩ := hex d' hd'; exact (hg d hd).reuseSizes)
      (fun d' hd' => by obtain ⟨d, hd, rfl⟩ := hex d' hd'; exact (hg d hd).resetsDead)
      (fun d' hd' => by obtain ⟨d, hd, rfl⟩ := hex d' hd'; exact (hg d hd).impureTypesKnown)
      (fun d' hd' => by obtain ⟨d, hd, rfl⟩ := hex d' hd'; exact (hg d hd).casesObj)
      (fun d' hd' => by obtain ⟨d, hd, rfl⟩ := hex d' hd'; exact (hg d hd).covered)
      (fun d' hd' => by
        obtain ⟨d, hd, rfl⟩ := hex d' hd'
        exact (hg d hd).casesImpureTypesKnown (hok.casesImpureTypesKnown d hd)),
    .map (fun d hd => ⟨(hg d hd).name, (hg d hd).params, (hg d hd).code⟩) hs
  ⟩
  · rw [Array.toList_map, List.map_map]
    have : decls.toList.map ((·.name) ∘ g) = decls.toList.map (·.name) :=
      List.map_congr_left fun d hd => (hg d (Array.mem_toList_iff.1 hd)).name
    rw [this]
    exact hok.wf.namesNodup
  · unfold VarsDisjoint
    rw [Array.toList_map, List.map_map]
    have := List.pairwise_map.1 hok.vars
    refine List.pairwise_map.2 (this.imp_of_mem fun {a b} ha hb h x hx hx' => ?_)
    exact h x ((hg a (Array.mem_toList_iff.1 ha)).vars x hx)
      ((hg b (Array.mem_toList_iff.1 hb)).vars x hx')

end Lean.Compiler.LCNF.Sem
