module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.SetsFollow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedLets
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ReadIn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpTypesEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Lean.Compiler.LCNF.Semantics.Heap.Contracts
import all Lean.Compiler.LCNF.Basic

/-!
The syntactic and state facts that the passes from `toImpure` up to `explicitBoxing` maintain
(`ImpureOk`), and the facts about the input of `explicitBoxing` that they establish
(`BoxingInputOk`), and what they keep of the state and the declarations (`PassFrame`).

`ImpureOk st decls s` holds of the declarations `decls` of an SCC and the compiler state `s` between
two of these passes, where `st` records the passes that have run. The signatures of the processed
declarations in the impure declaration store agree with the declarations only up to the names and
borrow annotations of the parameters (`Impure.Decl.SigAgrees`), since `pushProj` renames the
parameters and `insertResetReuse` changes their borrow annotations without saving the declarations.
`inferBorrow` saves them again.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ExplicitBoxingSpec

theorem ToImpureStateOk.borrowedSigs
    {s : CompilerM.State} {ctx : CompilerM.Context} (h : ToImpureStateOk s ctx)
    : BorrowedSigsAgree s.impureSigs :=
  h.builtinSigs.borrowedSigsAgree

/--
The facts that the passes before `explicitBoxing` maintain, after the passes recorded in `st`.
-/
structure ImpureOk (st : ImpureStage) (decls : Array (Decl .impure)) (s : CompilerM.State) : Prop where
  wf : Decls.WF decls
  typed : ∀ decl ∈ decls, Decl.ImpureTypedInv st s.sigs decl
  names : BoxingNamesFree decls
  vars : VarsDisjoint decls
  lctx : ∀ decl ∈ decls, Decl.InLCtx s.lctx decl
  lctxTypes : LCtx.TypesClosed s.lctx
  ngen : ∀ decl ∈ decls, NGenFresh s.ngen decl
  letsFresh : LetsFresh s.ngen s.lctx
  sigsKnown : ∀ decl ∈ decls, SigsKnown s.impureSigs decl
  saved : ∀ decl ∈ decls, ∃ sig, s.impureSigs[decl.name]? = some sig ∧ Impure.Decl.SigAgrees sig decl
  sigImpureTypesKnown : SigImpureTypesKnown s.impureSigs
  builtinSigs : BuiltinSigsAgree s.impureSigs
  builtinNames : ∀ decl ∈ decls, decl.name ∉ builtinNames
  ctorArity : ∀ decl ∈ decls, Decl.CtorArity decl
  reuseSizes : ∀ decl ∈ decls, Decl.ReuseSizes decl
  resetsDead : ∀ decl ∈ decls, Decl.ResetsDead decl
  impureTypesKnown : ∀ decl ∈ decls, Decl.ImpureTypesKnown decl
  casesObj : ∀ decl ∈ decls, Decl.CasesOk CasesObjTy decl
  builtinsExtern : BuiltinsExtern s.env
  covered : ∀ decl ∈ decls, Decl.CtorsCoveredR decl ∧ Decl.ReuseCovered decl
  casesImpureTypesKnown : ∀ decl ∈ decls, Decl.CasesImpureTypesKnown decl

theorem ImpureOk.borrowedSigs
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ImpureOk st decls s)
    : BorrowedSigsAgree s.impureSigs :=
  h.builtinSigs.borrowedSigsAgree

theorem ImpureOk.setsFollow
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State}
    (h : ImpureOk st decls s) : ∀ decl ∈ decls, Decl.SetsFollow decl := fun decl hd =>
  Decl.setsFollow_of_typed (h.typed decl hd)

theorem ImpureOk.derivedParamsObj
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ImpureOk st decls s)
    : DerivedParamsObj s.impureSigs :=
  h.builtinSigs.derivedParamsObj

theorem ImpureOk.borrowedNames
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ImpureOk st decls s)
    : ∀ decl ∈ decls, ∀ f fB, (f, fB) ∈ borrowedVariants → decl.name ≠ fB :=
  fun decl hd _ _ hf heq => h.builtinNames decl hd (heq ▸ borrowed_mem_builtinNames hf)

section
variable {st : ImpureStage} {S : Sigs}

/-- Typed code has no instructions of the passes from `explicitBoxing` on. -/
theorem Decl.ImpureTypedInv.preBoxing {decl : Decl .impure} (h : Decl.ImpureTypedInv st S decl)
    : Decl.PreBoxing decl := by
  have hn := h.allH (H := Head.NoRC) (fun _ _ _ => trivial) fun _ hi _ => hi
  have hp :=
    h.allH (H := Head.LetValuesPreBoxing)
      (fun _ decl hv => by
        show LetValue.PreBoxing decl.value
        revert hv
        cases decl.value <;> simp [LetValue.ImpureTypedInv, LetValue.PreBoxing])
      fun i _ hi => by cases i <;> first | trivial | exact (hi _ rfl).elim
  unfold Decl.PreBoxing
  split
  · rename_i hv; exact ⟨hn.code hv, hp.code hv⟩
  · trivial

end

theorem Code.ImpureTypesKnown.ssetTypesClosed {c : Code .impure} (h : Code.ImpureTypesKnown c)
    : Code.SsetTypesClosed c :=
  h.mono fun i hi => by
    cases i with
    | sset => exact KnownImpureTy.hasFVar hi
    | _ => trivial

theorem Decl.ImpureTypesKnown.extraTypesClosed
    {decl : Decl .impure} (h : Decl.ImpureTypesKnown decl)
    : Decl.ExtraTypesClosed decl := ⟨
  h.1.hasFVar,
  fun p hp => (h.2.1 p hp).hasFVar,
  fun _ hc => Code.ImpureTypesKnown.ssetTypesClosed (h.2.2.code hc)
⟩

theorem SigImpureTypesKnown.sigsTypesClosed
    {sigs : Std.HashMap Name (Signature .impure)} (h : SigImpureTypesKnown sigs)
    : SigsTypesClosed sigs := fun n sig hs =>
  ⟨(h n sig hs).1.hasFVar, fun p hp => ((h n sig hs).2 p hp).hasFVar⟩

theorem ImpureOk.sigsTypes
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ImpureOk st decls s)
    : SigsTypesClosed s.impureSigs :=
  h.sigImpureTypesKnown.sigsTypesClosed

theorem ImpureOk.preBoxing
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ImpureOk st decls s)
    : ∀ decl ∈ decls, Decl.PreBoxing decl := fun decl hd =>
  (h.typed decl hd).preBoxing

theorem ToImpureDeclsOk.typesClosed
    {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ToImpureDeclsOk decls s)
    : ∀ decl ∈ decls, Decl.TypesClosed decl := fun decl hd =>
  (h.impureTypesKnown decl hd).typesClosed

theorem ImpureOk.typesClosed
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ImpureOk st decls s)
    : ∀ decl ∈ decls, Decl.TypesClosed decl := fun decl hd =>
  (h.impureTypesKnown decl hd).typesClosed

theorem ImpureOk.extraTypes
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (h : ImpureOk st decls s)
    : ∀ decl ∈ decls, Decl.ExtraTypesClosed decl := fun decl hd =>
  (h.impureTypesKnown decl hd).extraTypesClosed

/--
The input `decls` of `explicitBoxing` in the state `s`, after `inferBorrow`: the facts of `ImpureOk`
after all passes before `explicitBoxing`, and the declarations are saved in the impure declaration
store as they are.
-/
structure BoxingInputOk (decls : Array (Decl .impure)) (s : CompilerM.State) : Prop
    extends ImpureOk ⟨true, true⟩ decls s where
  savedEq : ∀ decl ∈ decls, s.impureSigs[decl.name]? = some decl.toSignature

/--
The facts on the environment, the impure declaration store and the auxiliary declaration cache at
the input `decls` of `explicitBoxing` in the state `s`, and on the context `ctx`, that carry over
from `ToImpureOk` (`ToImpureOk.boxingEnv`).
-/
structure BoxingEnvOk (decls : Array (Decl .impure)) (s : CompilerM.State) (ctx : CompilerM.Context)
    : Prop where
  phase : ctx.phase = .impure
  imported
    : ∀ f sig,
      NeedsBoxed s.env s.sigs f → s.impureSigs[f]? = some sig → (∀ d ∈ decls, d.name ≠ f)
        → ∃ sig', s.impureSigs[mkBoxedName f]? = some sig' ∧ sig'.IsBoxedOf sig
          ∧ s.resultLayouts[mkBoxedName f]? = none
  unsaved : BoxingNamesUnsaved decls s.impureSigs
  unsavedResultLayouts : ∀ decl ∈ decls,
    s.resultLayouts[mkBoxedName decl.name]? = none
      ∧ ∀ i, s.resultLayouts[decl.name ++ (`_boxed_const).appendIndexAfter i]? = none
  nullaryResultLayout
    : ∀ (f : Name) (sig : Signature .impure),
      s.impureSigs[f]? = some sig → sig.params.isEmpty → s.resultLayouts[f]? = none
  resultLayoutsOk : ∀ (f : Name) (rl : ResultLayout), s.resultLayouts[f]? = some rl →
    0 < rl.numObjs ∧ f ∉ builtinNames ∧ ¬ IsBoxedName f ∧ isExtern s.env f = false
      ∧ ∀ (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.type = ImpureType.object
  sigNames : ∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f
  cacheNames : ∀ e ∈ s.auxDeclCache, ¬ IsBoxedName e.2
  cacheFresh
    : ∀ d ∈ decls, ∀ i, ∀ e ∈ s.auxDeclCache, e.2 ≠ d.name ++ (`_boxed_const).appendIndexAfter i
  cacheSound : AuxCacheSound s.impureSigs s.auxDeclCache

theorem BoxingEnvOk.borrowedNames
    {decls : Array (Decl .impure)} {s : CompilerM.State} {ctx : CompilerM.Context}
    (h : BoxingEnvOk decls s ctx)
    : ∀ f fB, (f, fB) ∈ borrowedVariants → ∀ sig, s.impureSigs[fB]? = some sig → sig.name = fB :=
  fun _ _ _ _ hs => h.sigNames _ _ hs

def sigTypes (sig : Signature .impure) : Expr × List Expr := (sig.type, paramTypes sig.params)

/--
What the passes before `explicitBoxing` keep, from the declarations `d` in the state `s` to `d'` in
`s'`: the environment, the auxiliary declaration cache, the result and parameter types of the
store and its entries of other names than the ones of `d'`, the names of the declarations, and
each constant of `d'` comes from a constant of `d` with its name.
-/
structure PassFrame
    (d : Array (Decl .impure)) (s : CompilerM.State) (d' : Array (Decl .impure))
    (s' : CompilerM.State)
    : Prop where
  env : s'.env = s.env
  cache : s'.auxDeclCache = s.auxDeclCache
  resultLayouts : s'.resultLayouts = s.resultLayouts
  sigTypes : ∀ f : Name, (s'.impureSigs[f]?).map Sem.sigTypes = (s.impureSigs[f]?).map Sem.sigTypes
  sigs : ∀ f : Name, (∀ x ∈ d', x.name ≠ f) → s'.impureSigs[f]? = s.impureSigs[f]?
  names : d'.toList.map (·.name) = d.toList.map (·.name)
  consts : ∀ x' ∈ d', Decl.IsConst x' → ∃ x ∈ d, x.name = x'.name ∧ Decl.IsConst x

section
variable {d₁ d₂ d₃ : Array (Decl .impure)} {s₁ s₂ s₃ : CompilerM.State}

theorem mem_names_iff
    {ds ds' : Array (Decl .impure)} (h : ds'.toList.map (·.name) = ds.toList.map (·.name))
    (n : Name)
    : (∃ x ∈ ds', x.name = n) ↔ ∃ x ∈ ds, x.name = n := by
  have e
      : ∀ ds : Array (Decl .impure),
        (∃ x ∈ ds, x.name = n) ↔ n ∈ ds.toList.map (·.name) := fun ds => by
    simp [List.mem_map]
  rw [e, e, h]

theorem PassFrame.trans (h₁ : PassFrame d₁ s₁ d₂ s₂) (h₂ : PassFrame d₂ s₂ d₃ s₃)
    : PassFrame d₁ s₁ d₃ s₃ where
  env := h₂.env.trans h₁.env
  cache := h₂.cache.trans h₁.cache
  resultLayouts := h₂.resultLayouts.trans h₁.resultLayouts
  sigTypes f := (h₂.sigTypes f).trans (h₁.sigTypes f)
  sigs f hf :=
    (h₂.sigs f hf).trans
      (h₁.sigs f fun x hx he => by
        obtain ⟨y, hy, hn⟩ := (mem_names_iff h₂.names f).2 ⟨x, hx, he⟩
        exact hf y hy hn)
  names := h₂.names.trans h₁.names
  consts x hx hc := by
    obtain ⟨y, hy, hn, hc⟩ := h₂.consts x hx hc
    obtain ⟨z, hz, hn', hc⟩ := h₁.consts y hy hc
    exact ⟨z, hz, hn'.trans hn, hc⟩

/--
`PassFrame` for a pass that keeps the store, relating each output declaration to an input
declaration with its name, as many parameters, and code if the output has code.
-/
theorem PassFrame.of_listRel
    {R : Decl .impure → Decl .impure → Prop}
    (hR : ∀ x x',
      R x x'
        → x'.name = x.name ∧ x'.params.size = x.params.size
          ∧ ((∃ c, x'.value = .code c) → ∃ c, x.value = .code c))
    (hrel : AlphaEqv.ListRel R d₁.toList d₂.toList)
    (henv : s₂.env = s₁.env) (hcache : s₂.auxDeclCache = s₁.auxDeclCache)
    (hsigs : s₂.impureSigs = s₁.impureSigs)
    (hrl : s₂.resultLayouts = s₁.resultLayouts)
    : PassFrame d₁ s₁ d₂ s₂ where
  env := henv
  cache := hcache
  resultLayouts := hrl
  sigTypes f := by rw [hsigs]
  sigs f _ := by rw [hsigs]
  names :=
    AlphaEqv.ListRel.map_eq (f := (·.name)) (g := (·.name)) (fun _ _ hr => (hR _ _ hr).1) hrel
  consts x' hx' := fun ⟨hsz, hc⟩ => by
    obtain ⟨x, hx, hr⟩ := hrel.exists_of_mem_array hx'
    obtain ⟨hn, hp, hcd⟩ := hR x x' hr
    exact ⟨x, hx, hn.symm, hp ▸ hsz, hcd hc⟩

/-- `PassFrame` for a pass that maps each declaration and only changes the local context. -/
theorem PassFrame.map
    {g : Decl .impure → Decl .impure}
    (hg : ∀ x ∈ d₁,
      (g x).name = x.name ∧ (g x).params = x.params
        ∧ ((∃ c, (g x).value = .code c) → ∃ c, x.value = .code c))
    (hs : s₂ = { s₁ with lctx := s₂.lctx })
    : PassFrame d₁ s₁ (d₁.map g) s₂ where
  env := by rw [hs]
  cache := by rw [hs]
  resultLayouts := by rw [hs]
  sigTypes f := by rw [hs]
  sigs f _ := by rw [hs]
  names := by
    rw [Array.toList_map, List.map_map]
    exact List.map_congr_left fun x hx => (hg x (Array.mem_toList_iff.1 hx)).1
  consts x' hx' := fun ⟨hsz, hc⟩ => by
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
    obtain ⟨hn, hp, hcd⟩ := hg x hx
    exact ⟨x, hx, hn.symm, hp ▸ hsz, hcd hc⟩

end

end Lean.Compiler.LCNF.Sem
