module

public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpTypesEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.SemMain
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Sem
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Pass

/-!
The pieces of the correctness of `explicitBoxing` that its top file assembles: the input facts of
the pass from `ImpureOk` (`ImpureOk.boxingPre`), its refinement with the names of the new declarations
(`explicitBoxing_run_refines`), and that the contracts after the pass give the borrowing array
accesses the contracts of the originals (`borrowedContractsAgree_boxingContracts`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec
open Sem.Impure

variable
  {f fB : Name} {d₅ : Array (Decl .impure)} {auxs : List (List (Decl .impure))} {env : Environment}
  {Δ : Env} {s₆ : CompilerM.State}

/-! ## Names -/

theorem borrowedVariants_not_boxed (h : (f, fB) ∈ borrowedVariants)
    : ¬ IsBoxedName f ∧ ¬ IsBoxedName fB := by
  obtain ⟨b, hb, bv, hbv, rfl, rfl⟩ := mem_borrowedVariants.1 h
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbv <;> refine ⟨fun ⟨g, h⟩ => ?_, fun ⟨g, h⟩ => ?_⟩
    <;> simp [mkBoxedName] at h

theorem borrowedVariants_not_boxedConst
    (h : (f, fB) ∈ borrowedVariants) {m : Name} (hm : m.hasMacroScopes = false) (i : Nat)
    : m ++ (`_boxed_const).appendIndexAfter i ≠ f
      ∧ m ++ (`_boxed_const).appendIndexAfter i ≠ fB := by
  rw [PassProof.boxedConstName_eq m hm]
  obtain ⟨b, hb, bv, hbv, rfl, rfl⟩ := mem_borrowedVariants.1 h
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbv <;> refine ⟨fun h => ?_, fun h => ?_⟩
    <;> · have :=
            congrArg
              (fun n =>
                match n with
                | .str _ s => s.toList.head?
                | _ => none)
              h
          simp [PassProof.bcStr] at this

/-- The borrowing variants and their originals are not auxiliary declarations of the pass. -/
theorem borrowedVariants_not_aux
    (hnames : BoxingNamesFree d₅)
    (haux : ∀ d ∈ auxs.flatten, ∃ src ∈ d₅.toList, ∃ i,
      d.name = src.name ++ (`_boxed_const).appendIndexAfter i)
    (h : (f, fB) ∈ borrowedVariants)
    : (∀ d ∈ auxs.flatten, d.name ≠ f) ∧ ∀ d ∈ auxs.flatten, d.name ≠ fB := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    <;> · obtain ⟨src, hsrc, i, hn⟩ := haux d hd
          have hm := (hnames src (by simpa using hsrc)).1
          rw [hn]
          first
          | exact (borrowedVariants_not_boxedConst h hm i).1
          | exact (borrowedVariants_not_boxedConst h hm i).2

/-! ## Contracts -/

theorem boxCloTransport_borrowed
    {sigs : Sigs}
    (hBC : BorrowedContractsAgree Δ) (hS : sigs.ret fB = sigs.ret f)
    (hRL : sigs.resultLayout fB = sigs.resultLayout f)
    (h : (f, fB) ∈ borrowedVariants)
    : Env.boxCloTransport env sigs Δ fB = Env.boxCloTransport env sigs Δ f := by
  have hn := borrowedVariants_not_boxed h
  funext args t P
  simp only [Env.boxCloTransport, unboxedName_of_not hn.1, unboxedName_of_not hn.2,
    hBC f fB h, hS, hRL]

theorem borrowedContractsAgree_boxingContracts
    (hnames : BoxingNamesFree d₅)
    (haux : ∀ d ∈ auxs.flatten, ∃ src ∈ d₅.toList, ∃ i,
      d.name = src.name ++ (`_boxed_const).appendIndexAfter i)
    (hBC : BorrowedContractsAgree Δ) (hS : BorrowedSigsAgree s₆.impureSigs)
    (hRL : ∀ f fB, (f, fB) ∈ borrowedVariants → s₆.sigs.resultLayout fB = s₆.sigs.resultLayout f)
    : BorrowedContractsAgree (boxingContracts env s₆ auxs Δ) := by
  intro f fB h
  obtain ⟨hf, hfB⟩ := borrowedVariants_not_aux hnames haux h
  unfold boxingContracts
  rw [withDecls_of_not hf, withDecls_of_not hfB]
  exact boxCloTransport_borrowed hBC (hS.ret h) (hRL f fB h) h

/-! ## Input facts -/

mutual

private theorem Code.ImpureTypedInv.returnValues_rl
    {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {P : Prop} (hP : rl?.isSome → P)
    : ∀ {c : Code .impure} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop},
      Code.ImpureTypedInv st S R retTy rl? JK K E c
        → Code.All (fun | .returnValues .. => P | _ => True) c
  | .let _ k, _, _, _, h => ⟨trivial, Code.ImpureTypedInv.returnValues_rl hP h.2.2.2.2.2.2⟩
  | .letValues _ _ _ k _, _, _, _, h =>
    ⟨trivial, Code.ImpureTypedInv.returnValues_rl hP h.2.2.2.2.2.2⟩
  | .jp ⟨_, _, _, _, b⟩ k, _, _, _, h =>
    ⟨trivial, Code.ImpureTypedInv.returnValues_rl hP h.2.2.2.1,
      Code.ImpureTypedInv.returnValues_rl hP h.2.2.2.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, _, _, h => by
    obtain ⟨-, _, -, -, -, -, -, halts⟩ := h
    exact ⟨trivial, Alts.ImpureTypedInv.returnValues_rl hP halts⟩
  | .sset _ _ _ _ _ k _, _, _, _, h =>
    ⟨trivial, Code.ImpureTypedInv.returnValues_rl hP h.2.2.2.2.2.2.2.2⟩
  | .uset _ _ _ k _, _, _, _, h =>
    ⟨trivial, Code.ImpureTypedInv.returnValues_rl hP h.2.2.2.2.2.2⟩
  | .returnValues .., _, _, _, h => by
    obtain ⟨rl, -, -, hrl, -⟩ := h
    exact hP (by simp [hrl])
  | .return .., _, _, _, _ | .jmp .., _, _, _, _ | .unreach .., _, _, _, _ => trivial
  | .oset .., _, _, _, h | .setTag .., _, _, _, h | .inc .., _, _, _, h
  | .dec .., _, _, _, h | .del .., _, _, _, h | .fun .., _, _, _, h => h.elim

private theorem Alts.ImpureTypedInv.returnValues_rl
    {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {P : Prop} (hP : rl?.isSome → P)
    : ∀ {alts : List (Alt .impure)} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop}
        {d : FVarId} {rf : Bool},
      Alts.ImpureTypedInv st S R retTy rl? JK K E d rf alts
        → Alts.All (fun | .returnValues .. => P | _ => True) alts
  | [], _, _, _, _, _, _ => trivial
  | .ctorAlt _ _ _ :: _, _, _, _, _, _, h =>
    ⟨Code.ImpureTypedInv.returnValues_rl hP h.1, Alts.ImpureTypedInv.returnValues_rl hP h.2⟩
  | .default _ :: _, _, _, _, _, _, h =>
    ⟨Code.ImpureTypedInv.returnValues_rl hP h.1, Alts.ImpureTypedInv.returnValues_rl hP h.2⟩
  | .alt .. :: _, _, _, _, _, _, h => h.elim

end

theorem Sem.Decl.InLCtx.lctxRecords
    {l : LCtx} {d : Decl .impure} (hwf : Decl.WF d) (h : Decl.InLCtx l d)
    : LCtxRecords l d := by
  have hcl := hwf.closed
  obtain ⟨hp, hc⟩ := h
  unfold LCtxRecords
  unfold Decl.Closed at hcl
  rcases hv : d.value with c | e <;> simp only [hv] at hcl ⊢
  replace hc := hc.code hv
  refine
    ⟨fun ld hld => ⟨ld, (Code.All.letDecls hc ld hld).elim fun _ h => h, rfl⟩, fun p hp' => ?_, ?_⟩
  · rcases List.mem_append.1 hp' with hp' | hp'
    · exact ⟨(hp p hp').2, by rw [(hp p hp').1]; rfl⟩
    · obtain ⟨_, _, hp', h⟩ := Code.All.jpParams hc p hp'
      exact ⟨(h.2 p hp').2, by rw [(h.2 p hp').1]; rfl⟩
  · unfold JmpsInLCtx
    simp only [hv]
    exact fun j hjc => (Code.InLCtx.jumpsTo hc hjc).resolve_left (hcl.2 j)

theorem Sem.ImpureOk.boxingPre
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (hok : ImpureOk st decls s)
    : ∀ d ∈ decls, ExplicitBoxingSpec.Pre d s := fun d hd => ⟨
  (hok.lctx d hd).lctxRecords (hok.wf.decls d hd),
  hok.sigsKnown d hd,
  hok.ngen d hd,
  hok.lctx d hd,
  by
    unfold ResultLayoutKnown
    rcases hv : d.value with c | e
    · have ht := hok.typed d hd
      unfold Decl.ImpureTypedInv at ht
      rw [hv] at ht
      exact Code.ImpureTypedInv.returnValues_rl
        (fun h => by
          simp only [Sigs.resultLayout, CompilerM.StateModel.sigs] at h
          cases hS : s.impureSigs[d.name]? with
          | none => simp [hS] at h
          | some _ => simpa [hS] using h)
        ht.2
    · trivial
⟩

/-! ## Refinement -/

/--
The facts about a run of `explicitBoxing` from `decls` in the state `s` to `decls'` in the state
`s'`, with the new auxiliary declarations `auxs` and the boxed versions `boxeds`: the shape of the
output and the names of the new declarations, and the refinement of the Impure-level semantics, where
the output satisfies the transported contracts with the signatures after the pass and the new
auxiliary declarations have their own semantics, plain and step-indexed.
-/
structure BoxingRun
    (decls : Array (Decl .impure)) (s : CompilerM.State) (auxs : List (List (Decl .impure)))
    (boxeds : List (Decl .impure)) (decls' : Array (Decl .impure)) (s' : CompilerM.State)
    : Prop where
  wf : Decls.WF decls'
  jps : ∀ d ∈ decls', Decl.JpsInLCtx s'.lctx d
  shape
    : ∃ outs,
      Shape s.env (BoxedRequired s.env s.sigs) s.impureSigs s.resultLayouts s.auxDeclCache
        decls auxs outs boxeds decls'
  fresh : NamesFresh decls auxs boxeds
  saved : Saved s.impureSigs s.impureDecls (auxs.flatten ++ boxeds) s'
  rls : s'.resultLayouts = s.resultLayouts
  boxedSigs : BoxedSigsExist s.env s.impureSigs s'.impureSigs s.resultLayouts s'.resultLayouts
  boxedNames : ∀ b ∈ boxeds, IsBoxedName b.name
  auxNames
    : ∀ d ∈ auxs.flatten,
      d ∈ decls'.toList
        ∧ ∃ src ∈ decls.toList, ∃ i, d.name = src.name ++ (`_boxed_const).appendIndexAfter i
  refines
    : NeedsBoxed s.env s'.sigs = NeedsBoxed s.env s.sigs
      → ∀ Δ,
        ModuleAssumptions s.env s'.sigs s.auxDeclCache Δ s.sigs → ModuleOk s.sigs Δ decls
          → ModuleOk s'.sigs
            (Env.withDecls s'.sigs (Env.boxCloTransport s.env s'.sigs Δ) auxs.flatten) decls'

/-- A run of `explicitBoxing` on input that satisfies the preconditions of the pass. -/
theorem explicitBoxing_run_refines
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitBoxingSpec.Runs decls ctx s decls' s') (hwf : Decls.WF decls)
    (hvd : VarsDisjoint decls) (hpre : ∀ decl ∈ decls, Decl.PreBoxing decl)
    (hnames : BoxingNamesFree decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hextra : ∀ decl ∈ decls, Decl.ExtraTypesClosed decl) (hphase : ctx.phase = .impure)
    (hs : ∀ decl ∈ decls, ExplicitBoxingSpec.Pre decl s) (hl : LCtx.TypesClosed s.lctx)
    (hsig : SigsTypesClosed s.impureSigs)
    (hsn : ∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f)
    (hsaved : ∀ d ∈ decls, s.impureSigs[d.name]? = some d.toSignature)
    (hfresh : ∀ d ∈ decls, ∀ i,
      s.impureSigs[d.name ++ (`_boxed_const).appendIndexAfter i]? = none
        ∧ ∀ e ∈ s.auxDeclCache, e.2 ≠ d.name ++ (`_boxed_const).appendIndexAfter i)
    (hunsavedRL : ∀ d ∈ decls,
      s.resultLayouts[mkBoxedName d.name]? = none
        ∧ ∀ i, s.resultLayouts[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hnullRL : ∀ (f : Name) (sg : Signature .impure),
      s.impureSigs[f]? = some sg → sg.params.isEmpty → s.resultLayouts[f]? = none)
    (hcacheB : ∀ e ∈ s.auxDeclCache, ¬ IsBoxedName e.2)
    (hcacheSound : AuxCacheSound s.impureSigs s.auxDeclCache)
    (himp : ∀ f sig,
      NeedsBoxed s.env s.sigs f → s.impureSigs[f]? = some sig → (∀ d ∈ decls, d.name ≠ f)
        → ∃ sig', s.impureSigs[mkBoxedName f]? = some sig' ∧ sig'.IsBoxedOf sig
          ∧ s.resultLayouts[mkBoxedName f]? = none)
    : ∃ auxs boxeds, BoxingRun decls s auxs boxeds decls' s' := by
  obtain ⟨auxs, outs, boxeds, hshape, hfr, hjps, -, hsv, -, hrls⟩ :=
    explicitBoxing_run_shape (s := s) (s' := s') (decls' := decls') hrun hwf hvd hpre hnames htc
      hextra hphase hs hl hsig hsn
  have hsigs' : s'.sigs = mkSigs s'.impureSigs s.resultLayouts := by
    funext f; simp only [CompilerM.StateModel.sigs, mkSigs, hrls]; rfl
  have hwf' : Decls.WF decls' :=
    decls_explicitBoxing_wf hwf hshape hfr fun as has d hd => by
      obtain ⟨_, -, -, hauxs, -⟩ := hshape
      obtain ⟨v, t₁, t₂, -, hb, -⟩ := hauxs as has d hd
      exact hb.uniqueBinders
  have hex : BoxedSigsExist s.env s.impureSigs s'.impureSigs s.resultLayouts s.resultLayouts :=
    boxedSigsExist_of hnames hshape hfr hsaved hunsavedRL
      (fun d hd => by
        obtain ⟨d', hd', hn, hS, -⟩ := hsv.saved d hd
        exact ⟨d', hd', hn, hS⟩)
      hsv.sigsFrame himp
  have haux
      : ∀ d ∈ auxs.flatten,
        d ∈ decls'.toList
          ∧ ∃ src ∈ decls.toList, ∃ i, d.name = src.name ++ (`_boxed_const).appendIndexAfter i := by
    intro d hd
    obtain ⟨as, has, hd'⟩ := List.mem_flatten.1 hd
    obtain ⟨_, -, hlen, -, -, -, hdecls'⟩ := hshape
    refine ⟨?_, hfr.auxNames as has d hd'⟩
    rw [hdecls']
    exact List.mem_append_left _ ((perm_pre hlen).mem_iff.2 (List.mem_append_left _ hd))
  have hauxSigs : ∀ d ∈ auxs.flatten, s'.impureSigs[d.name]? = some d.toSignature := by
    intro d hd
    obtain ⟨d', hd', hn, hS, -⟩ := hsv.saved d (List.mem_append_left _ hd)
    rw [hS, nodup_name_eq hfr.nodup (List.mem_append_left _ hd) hd' hn]
  have hboxeds : ∀ b ∈ boxeds, IsBoxedName b.name := by
    intro b hb
    obtain ⟨_, -, -, -, -, hbox, -⟩ := hshape
    obtain ⟨o, -, hbv⟩ := hbox.exists_of_mem_right hb
    exact ⟨o.name, hbv.name⟩
  have h :=
    impureModuleOk_explicitBoxing hwf hnames hshape hfr hsaved hsv.sigsFrame hfresh hunsavedRL
      hnullRL hcacheB hcacheSound hex hauxSigs
  exact ⟨
    auxs,
    boxeds,
    hwf',
    hjps,
    ⟨outs, hshape⟩,
    hfr,
    hsv,
    hrls,
    hrls ▸ hex,
    hboxeds,
    haux,
    by rw [hsigs']; exact h
  ⟩

end Lean.Compiler.LCNF
