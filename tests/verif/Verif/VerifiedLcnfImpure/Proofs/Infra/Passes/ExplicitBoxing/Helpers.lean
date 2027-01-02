module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.PassInv
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.PhaseExt
import all Verif.VerifiedLcnfImpure.Base.LCtx
import all Init.Meta.Defs

/-!
Specifications of the helpers of `explicitBoxing`: lookups, `mkCast`, `castArgsIfNeededAux`,
`castResultIfNeeded` and `unboxResultIfNeeded`.
-/

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof

open Sem InternalizeSpec ImpureType

variable {s' s : CompilerM.State} {epost : Exception → Prop}

abbrev BAssn := Ctx → State → CompilerM.Context → CompilerM.State → Prop

/--
An auxiliary declaration created for the declaration `cur` with an index below `n`, boxing the value
of a `let` of the input from its corrected scalar type.
-/
structure AuxGood (G : Glob) (cur : Name) (n : Nat) (d : Decl .impure) : Prop where
  type : d.type.hasFVar = false
  callees : ∀ c, (∃ t₁ t₂, BoxConstDecl (.fap c #[]) t₁ t₂ d) → ¬ BoxingNameForm c
  name : ∃ i < n, d.name = cur ++ (`_boxed_const).appendIndexAfter i
  typed
    : ∃ v t₁ t₂,
      IsConst v ∧ BoxConstDeclEx v t₁ t₂ d ∧ TypesEqv t₁ t₂ = false ∧ t₂.isScalar = false
        ∧ (GKnown G → KnownImpureTy t₂) ∧ ConstTyped G v t₁

/-- The invariant of the processing of a declaration whose predecessors created `prev`. -/
structure Inv (G : Glob) (prev : List (Decl .impure)) (ctx : Ctx) (st : State) (s : CompilerM.State)
    : Prop where
  store : Store G (prev ++ st.auxDecls.toList) (prev ++ st.auxDecls.toList) s
  lctxTypes : LCtx.TypesClosed s.lctx
  sigsTypes : SigsTypesClosed s.impureSigs
  sigNames : ∀ (f : Name) (sig : Signature .impure), G.sigs[f]? = some sig → sig.name = f
  aux : ∀ d ∈ st.auxDecls.toList, AuxGood G ctx.currDecl st.nextAuxIdx d
  nodup : (st.auxDecls.toList.map (·.name)).Nodup
  noMacro : ctx.currDecl.hasMacroScopes = false
  sigsFrame : ∀ f, ¬ BoxingNameForm f → s.impureSigs[f]? = G.sigs[f]?
  auxFresh : ∀ d ∈ st.auxDecls.toList, NGFresh s.ngen (Decl.vars d)
  auxDisj : (st.auxDecls.toList.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys

/--
From the state `st` at the name generator `g` to `st'` and `s'`, the pass generated the pairwise
distinct variables `ts` and the variables of the auxiliary declarations it added, and the local
context of `s'` records these declarations.
-/
def FreshAux (st st' : State) (g : NameGenerator) (s' : CompilerM.State) (ts : List FVarId)
    : Prop :=
  ∃ news,
    st'.auxDecls.toList = st.auxDecls.toList ++ news
      ∧ Fresh g s'.ngen (ts ++ news.flatMap Decl.vars) ∧ ∀ d ∈ news, Decl.InLCtx s'.lctx d

theorem FreshAux.fresh
    {st st' : State} {g : NameGenerator} {ts : List FVarId} (h : FreshAux st st' g s' ts)
    : Fresh g s'.ngen ts := by
  obtain ⟨_, -, hf, -⟩ := h
  exact Fresh.left hf

theorem FreshAux.of_fresh
    {st : State} {g : NameGenerator} {ts : List FVarId} (h : Fresh g s'.ngen ts)
    : FreshAux st st g s' ts :=
  ⟨[], by simp, by simpa using h, nofun⟩

/--
The declarations of an earlier step stay recorded if a later step does not change their entries.
-/
theorem FreshAux.lframe
    {st st' : State} {g : NameGenerator} {s₁ s₂ : CompilerM.State} {ts : List FVarId}
    {S : FVarId → Prop}
    (h : FreshAux st st' g s₁ ts) (hf : LFrame S s₁ s₂) (hS : ∀ x, S x → ¬ GenRange g s₁.ngen x)
    : FreshAux st st' g s₂ ts := by
  obtain ⟨news, he, hfr, hin⟩ := h
  refine ⟨
    news,
    he,
    by simpa using hfr.trans (Fresh.nil hf.ngen),
    fun d hd => Decl.InLCtx.lframe (hin d hd) hf fun x hx => ?_
  ⟩
  have hg : GenRange g s₁.ngen x :=
    Fresh.genRange hfr (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, hx⟩))
  exact ⟨fun hs => hS x hs hg, hg.not_gen⟩

theorem FreshAux.trans
    {st st₁ st₂ : State} {g : NameGenerator} {s₁ s₂ : CompilerM.State} {ts₁ ts₂ : List FVarId}
    {S : FVarId → Prop} (h₁ : FreshAux st st₁ g s₁ ts₁) (h₂ : FreshAux st₁ st₂ s₁.ngen s₂ ts₂)
    (hf : LFrame S s₁ s₂) (hS : ∀ x, S x → ¬ GenRange g s₁.ngen x)
    : FreshAux st st₂ g s₂ (ts₁ ++ ts₂) := by
  obtain ⟨n₁, he₁, hf₁, hin₁⟩ := h₁
  obtain ⟨n₂, he₂, hf₂, hin₂⟩ := h₂
  refine ⟨n₁ ++ n₂, by rw [he₂, he₁, List.append_assoc], ?_, fun d hd => ?_⟩
  · refine (hf₁.trans hf₂).perm ?_
    rw [List.flatMap_append, List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  · rcases List.mem_append.1 hd with hd | hd
    · refine Decl.InLCtx.lframe (hin₁ d hd) hf fun x hx => ?_
      have hg : GenRange g s₁.ngen x :=
        Fresh.genRange hf₁ (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, hx⟩))
      exact ⟨fun hs => hS x hs hg, hg.not_gen⟩
    · exact hin₂ d hd

@[spec]
theorem panic_box_spec
    {α : Type} [Inhabited α] (m d : String) (l c : Nat) (msg : String) {post : α → BAssn}
    : ⦃fun _ _ _ _ => False⦄ (panicWithPosWithDecl m d l c msg : BoxM α) ⦃post; epost⦄ :=
  ⟨fun _ _ _ _ h => h.elim⟩

/-! ## `CompilerM` helpers -/

@[spec]
theorem getType_spec (x : FVarId) {post : Expr → CompilerM.Assn}
    : ⦃fun c s =>
      c.phase = .impure ∧ LCtx.TypesClosed s.lctx
        ∧ (((s.lctx.letDecls .impure)[x]?).isSome ∨ ((s.lctx.params .impure)[x]?).isSome)
        ∧ ∀ t, lctxType s.lctx x = some t → t.hasFVar = false → post t c s⦄
      getType x
      ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]
  rintro ⟨phase, config⟩ s ⟨hc, ht, hx, hp⟩
  simp only at hc
  subst hc
  simp only [getType, getPurity, getPhase, bind, ReaderT.bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure, read,
    readThe, MonadReaderOf.read, liftM, monadLift, MonadLift.monadLift, PhaseModel.toPurity,
    ReaderT.read]
  rcases h₁ : (s.lctx.letDecls .impure)[x]? with _ | d
  · rcases h₂ : (s.lctx.params .impure)[x]? with _ | p
    · simp [h₁, h₂] at hx
    · simp [hp _ (by simp [lctxType, h₁, h₂]) (ht.2.1 _ _ h₂), ReaderT.pure, StateT.pure, pure,
        Except.pure]
  · simp [hp _ (by simp [lctxType, h₁]) (ht.1 _ _ h₁), ReaderT.pure, StateT.pure, pure, Except.pure]

@[spec]
theorem findLetValue?_spec (x : FVarId) {post : Option (LetValue .impure) → CompilerM.Assn}
    : ⦃fun c s => post (((s.lctx.letDecls .impure)[x]?).map (·.value)) c s⦄
      findLetValue? x
      ⦃post; epost⦄ := by
  vcgen [findLetValue?]
  all_goals try simp_all
  rename_i o h hn _
  cases o with
  | none => exact h
  | some d => exact absurd rfl (hn d.fvarId d.binderName d.type d.value)

@[spec]
theorem saveImpure_spec (d : Decl .impure) {post : Unit → CompilerM.Assn}
    : ⦃fun c s =>
      post () c {
        s with
        impureDecls := s.impureDecls.insert d.name d
        impureSigs := s.impureSigs.insert d.name d.toSignature
      }⦄
      d.saveImpure
      ⦃post; epost⦄ := by
  vcgen [Decl.saveImpure] with finish

@[spec]
theorem getResultLayout?_spec (n : Name) {post : Option ResultLayout → CompilerM.Assn}
    : ⦃fun c s => post s.resultLayouts[n]? c s⦄
      getResultLayout? n
      ⦃post; epost⦄ := by
  vcgen [getResultLayout?] with finish

@[spec]
theorem requiresBoxedVersion_spec (sig : Signature .impure) {post : Bool → CompilerM.Assn}
    : ⦃fun c s => post (RequiresBoxedVersion s.env ⟨sig, s.resultLayouts[sig.name]?⟩) c s⦄
      requiresBoxedVersion sig
      ⦃post; epost⦄ := by
  vcgen [requiresBoxedVersion, getEnv, getResultLayout?] <;>
    (rename_i h; dsimp only [ps] at h; simp_all [RequiresBoxedVersion])

theorem eraseCode_boxConst (l : LCtx) (d₁ d₂ : LetDecl .impure) (z : FVarId)
    : (l.eraseCode (.let d₁ (.let d₂ (.return z)))) = (l.eraseLetDecl d₁).eraseLetDecl d₂ := by
  rw [LCtxModel.eraseCode, LCtxModel.eraseCode, LCtxModel.eraseCode]

@[spec]
theorem erase_spec (d : Decl .impure) {post : Unit → CompilerM.Assn}
    : ⦃fun c s =>
      (∀ cd,
          d.value = .code cd
            → post () c { s with lctx := (s.lctx.eraseParams d.params).eraseCode cd })
        ∧ (∀ e, d.value = .extern e → post () c { s with lctx := s.lctx.eraseParams d.params })⦄
      d.erase
      ⦃post; epost⦄ := by
  vcgen [Decl.erase, eraseDecl, DeclValue.forCodeM] with finish

@[spec]
theorem cacheAuxDecl_spec' (d : Decl .impure) {post : CacheAuxDeclResult → CompilerM.Assn}
    : ⦃fun c st =>
      (∃ v t₁ t₂, IsConst v ∧ t₁.isScalar = true ∧ BoxConstDeclEx v t₁ t₂ d)
        ∧ ∀ v t₁ t₂,
          IsConst v → BoxConstDeclEx v t₁ t₂ d
            → (∀ a, CachedBoxConst st.auxDeclCache a v t₁ t₂ → post (.alreadyCached a) c st)
              ∧ ∀ k,
                BoxConstDeclEx v t₁ t₂ k
                  → post .new c {
                    st with
                    auxDeclCache := (⟨.impure, k⟩, d.name) :: st.auxDeclCache
                  }⦄
      cacheAuxDecl d
      ⦃post; epost⦄ :=
  ⟨fun c st ⟨⟨v, t₁, t₂, hv, hs, hd⟩, h⟩ =>
    (cacheAuxDecl_spec d v hv hs hd).le_wp c st (h v t₁ t₂ hv hd)⟩

theorem TypesEqv.refl (t : Expr) : TypesEqv t t = true := by simp [TypesEqv, exprBEq_refl]

theorem TypesEqv.isScalar_of_false {t T : Expr} (h : TypesEqv t T = false) (hT : T.isScalar = false)
    : t.isScalar = true := by
  grind [TypesEqv]

theorem lctxType_of_let
    {l : LCtx} {x : FVarId} {d : LetDecl .impure} (h : (l.letDecls .impure)[x]? = some d)
    : lctxType l x = some d.type := by
  simp [lctxType, h]

/-! ## `mkCast` -/

@[spec]
theorem isExpensive_spec (x : FVarId) (t : Expr) {post : Option (LetValue .impure) → BAssn}
    : ⦃fun ctx st c s =>
      ∀ r,
        (∀ v, r = some v → IsConst v ∧ ∃ d, (s.lctx.letDecls .impure)[x]? = some d ∧ d.value = v)
          → post r ctx st c s⦄
      isExpensiveConstantValueBoxing x t
      ⦃post; epost⦄ := by
  unfold isExpensiveConstantValueBoxing
  split
  · vcgen; rename_i h; exact h _ (by simp)
  · vcgen; rename_i h; exact h _ (by simp)
  · vcgen
    case vc1 =>
      rename_i h v hm l hl
      subst hl
      obtain ⟨d, hd, hdv⟩ := Option.map_eq_some_iff.1 hm
      exact h _ fun w hw => by cases hw; exact ⟨trivial, d, hd, hdv⟩
    case vc2 =>
      rename_i h v hm f as hf
      subst hf
      obtain ⟨d, hd, hdv⟩ := Option.map_eq_some_iff.1 hm
      refine h _ fun w hw => ?_
      split at hw
      · grind [IsConst]
      · cases hw
    case vc3 => rename_i h _ _ _ _ _ _; exact h _ (by simp)
    case vc4 => rename_i h _ _ _; exact h _ (by simp)

theorem EntryOk.mono
    {auxs auxs' : List (Decl .impure)} (h : ∀ d ∈ auxs, d ∈ auxs')
    {e : AuxDeclCacheKey × Name} (he : EntryOk auxs e)
    : EntryOk auxs' e := by
  grind [EntryOk]

theorem Inv.of_eq
    {G : Glob} {prev : List (Decl .impure)} {ctx : Ctx} {st : State} (h : Inv G prev ctx st s)
    (he : s'.env = s.env) (hs : s'.impureSigs = s.impureSigs)
    (hrl : s'.resultLayouts = s.resultLayouts) (hd : s'.impureDecls = s.impureDecls)
    (hc : s'.auxDeclCache = s.auxDeclCache) (hl : LCtx.TypesClosed s'.lctx)
    (hg : NGLe s.ngen s'.ngen)
    : Inv G prev ctx st s' where
  store := ⟨
    he.trans h.store.env,
    hs.trans h.store.sigs,
    hrl.trans h.store.rls,
    hd.trans h.store.decls,
    h.store.auxOk,
    by rw [hc]; exact h.store.cache
  ⟩
  lctxTypes := hl
  sigsTypes := by rw [hs]; exact h.sigsTypes
  sigNames := h.sigNames
  aux := h.aux
  nodup := h.nodup
  noMacro := h.noMacro
  sigsFrame f hf := by rw [hs]; exact h.sigsFrame f hf
  auxFresh d hd := (h.auxFresh d hd).mono hg
  auxDisj := h.auxDisj

theorem Inv.push
    {G : Glob} {prev : List (Decl .impure)} {ctx : Ctx} {st st' : State} (h : Inv G prev ctx st s)
    {d k : Decl .impure} {v : LetValue .impure} {t₁ t₂ : Expr}
    (hv : IsConst v) (hd : BoxConstDeclEx v t₁ t₂ d) (hk : BoxConstDeclEx v t₁ t₂ k)
    (hst : st'.auxDecls = st.auxDecls.push d)
    (hidx : st'.nextAuxIdx = st.nextAuxIdx + 1)
    (hname : d.name = ctx.currDecl ++ (`_boxed_const).appendIndexAfter st.nextAuxIdx)
    (htype : d.type.hasFVar = false) (hcallees : ∀ c, v = .fap c #[] → ¬ BoxingNameForm c)
    (hte : TypesEqv t₁ t₂ = false) (hsc : t₂.isScalar = false) (hkn : GKnown G → KnownImpureTy t₂)
    (hct : ConstTyped G v t₁) (he : s'.env = s.env)
    (hs : s'.impureSigs = s.impureSigs.insert d.name d.toSignature)
    (hrl : s'.resultLayouts = s.resultLayouts)
    (hds : s'.impureDecls = s.impureDecls.insert d.name d)
    (hc : s'.auxDeclCache = (⟨.impure, k⟩, d.name) :: s.auxDeclCache)
    (hl : LCtx.TypesClosed s'.lctx) (hg : NGLe s.ngen s'.ngen)
    (hgen : ∀ x ∈ Decl.vars d, GenRange s.ngen s'.ngen x)
    : Inv G prev ctx st' s' := by
  have hl' : prev ++ st'.auxDecls.toList = (prev ++ st.auxDecls.toList) ++ [d] := by rw [hst]; simp
  have hp : d.params = #[] := hd.1
  obtain ⟨new, hcache, hnew⟩ := h.store.cache
  refine ⟨?_, hl, ?_, h.sigNames, ?_, ?_, h.noMacro, fun f hf => ?_, fun a ha => ?_, ?_⟩
  · rw [hl']
    refine ⟨he.trans h.store.env, ?_, hrl.trans h.store.rls, ?_, ?_, ?_⟩
    · rw [hs, h.store.sigs]; simp [saveSigs, List.foldl_append]
    · rw [hds, h.store.decls]; simp [saveDecls, List.foldl_append]
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h.store.auxOk a ha
      · simp at ha; subst ha; exact ⟨v, t₁, t₂, hv, hd.boxConstDecl⟩
    · refine ⟨(⟨.impure, k⟩, d.name) :: new, by rw [hc, hcache]; rfl, ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨k, v, t₁, t₂, rfl, hv, hk, d, by simp, rfl, hd⟩
      · exact EntryOk.mono (fun a ha => List.mem_append_left _ ha) (hnew e he)
  · rw [hs]
    exact h.sigsTypes.insert _ htype (by simp [hp])
  · rw [hst, hidx]
    intro a ha
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨t1, t2, ⟨i, hi, hn⟩, t3⟩ := h.aux a ha
      exact ⟨t1, t2, ⟨i, by omega, hn⟩, t3⟩
    · refine ⟨
        htype,
        fun c ⟨_, _, hc⟩ => ?_,
        ⟨st.nextAuxIdx, by omega, hname⟩,
        v,
        t₁,
        t₂,
        hv,
        hd,
        hte,
        hsc,
        hkn,
        hct
      ⟩
      exact hcallees c (BoxConstDecl.const_unique hd.boxConstDecl hc)
  · rw [hst]
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨h.nodup, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨-, -, ⟨i, hi, hn⟩, -⟩ := h.aux a' ha'
    rw [hn, hname] at hab
    have := (boxedConstName_inj h.noMacro h.noMacro hab).2
    omega
  · have hne : d.name ≠ f := fun he => hf (Or.inr ⟨ctx.currDecl, st.nextAuxIdx, he ▸ hname⟩)
    rw [hs, Std.HashMap.getElem?_insert]
    simp only [beq_iff_eq, hne, ite_false]
    exact h.sigsFrame f hf
  · rw [hst] at ha
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact (h.auxFresh a ha).mono hg
    · exact fun x hx => GenRange.vfresh (hgen x hx)
  · rw [hst]
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    refine List.pairwise_append.2 ⟨h.auxDisj, List.pairwise_singleton _ _, ?_⟩
    intro xs hxs ys hys x hx hy
    rw [List.mem_singleton] at hys
    subst hys
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hxs
    exact (h.auxFresh a ha).not_gen hx (hgen x hy)

theorem boxConstDecl_of
    (d : Decl .impure) (d₁ d₂ : LetDecl .impure) (hp : d.params = #[]) (ht : d.type = d₂.type)
    (hv : d.value = .code (.let d₁ (.let d₂ (.return d₂.fvarId))))
    (h₂ : d₂.value = .box d₁.type d₁.fvarId) (hne : d₂.fvarId ≠ d₁.fvarId)
    : BoxConstDeclEx d₁.value d₁.type d₂.type d := by
  refine ⟨hp, ht, _, hv, ?_⟩
  rcases d₁ with ⟨x₁, n₁, t₁, v₁⟩
  rcases d₂ with ⟨x₂, n₂, t₂, v₂⟩
  simp only at h₂ hne
  subst h₂
  exact ⟨_, _, _, _, hne, rfl⟩

theorem next_curr_ne_curr (g : NameGenerator) : (⟨g.next.curr⟩ : FVarId) ≠ ⟨g.curr⟩ := by
  simp [NameGenerator.next, NameGenerator.curr]

theorem next_curr_ne_curr' (g : NameGenerator) : g.next.curr ≠ g.curr := by
  simp [NameGenerator.next, NameGenerator.curr]

theorem not_gen_two {g : NameGenerator} {y : FVarId} (h : ¬ GenRange g g.next.next y)
    : y ≠ ⟨g.curr⟩ ∧ y ≠ ⟨g.next.curr⟩ := by
  constructor
  · rintro rfl; exact h ⟨g.idx, Nat.le_refl _, by simp [NameGenerator.next]; omega, rfl⟩
  · rintro rfl
    exact h ⟨
      g.idx + 1,
      by omega,
      by simp [NameGenerator.next],
      by simp [NameGenerator.next, NameGenerator.curr]
    ⟩

theorem lframe_addLetDecl
    (d : LetDecl .impure) (hd : d.fvarId = ⟨s.ngen.curr⟩)
    (hng : s'.ngen = s.ngen.next) (hl : s'.lctx = s.lctx.addLetDecl d)
    (hc : s'.auxDeclCache = s.auxDeclCache)
    : LFrame (fun _ => False) s s' where
  ngen := by rw [hng]; exact NGLe.next _
  lets y _ hy := by
    rw [hl, LCtx.letDecls_addLetDecl, Std.HashMap.getElem?_insert]
    have : ¬ (d.fvarId == y) = true := by
      rw [hd, beq_iff_eq]; rintro rfl; exact hy (hng ▸ GenRange.curr _)
    simp [this]
  params := by rw [hl]; rfl
  funsEq j _ := by rw [hl, LCtx.funDecls_addLetDecl]
  funsKept _ d h := ⟨d, by rw [hl, LCtx.funDecls_addLetDecl]; exact h, rfl⟩
  cache := ⟨[], by rw [hc]; rfl⟩

theorem lframe_update
    (d : LetDecl .impure) (hl : s'.lctx = s.lctx.addLetDecl d)
    (hng : s'.ngen = s.ngen) (hc : s'.auxDeclCache = s.auxDeclCache)
    : LFrame (fun y => y = d.fvarId) s s' where
  ngen := by rw [hng]; exact NGLe.refl _
  lets y hy _ := by
    rw [hl, LCtx.letDecls_addLetDecl, Std.HashMap.getElem?_insert]
    have : ¬ (d.fvarId == y) = true := by rw [beq_iff_eq]; exact fun h => hy h.symm
    simp [this]
  params := by rw [hl]; rfl
  funsEq j _ := by rw [hl, LCtx.funDecls_addLetDecl]
  funsKept _ d h := ⟨d, by rw [hl, LCtx.funDecls_addLetDecl]; exact h, rfl⟩
  cache := ⟨[], by rw [hc]; rfl⟩

theorem lframe_add_update
    {x : FVarId}
    (a d : LetDecl .impure) (ha : a.fvarId = ⟨s.ngen.curr⟩)
    (hng : s'.ngen = s.ngen.next) (hl : s'.lctx = (s.lctx.addLetDecl a).addLetDecl d)
    (hc : s'.auxDeclCache = s.auxDeclCache) (hx : d.fvarId = x)
    : LFrame (fun y => y = x) s s' :=
  LFrame.trans (s₂ := { s with lctx := s.lctx.addLetDecl a, ngen := s.ngen.next })
    (lframe_addLetDecl a ha rfl rfl rfl) (lframe_update d (by rw [hl]) hng hc)
    (fun _ h => h.elim)
    (fun _ h => hx ▸ h)

theorem lframe_lets
    (hng : s'.ngen = s.ngen.next.next)
    (hl : ∀ y : FVarId,
      y ≠ ⟨s.ngen.curr⟩ → y ≠ ⟨s.ngen.next.curr⟩
        → (s'.lctx.letDecls .impure)[y]? = (s.lctx.letDecls .impure)[y]?)
    (hp : s'.lctx.params .impure = s.lctx.params .impure)
    (hf : s'.lctx.funDecls .impure = s.lctx.funDecls .impure)
    (hc : ∃ more, s'.auxDeclCache = more ++ s.auxDeclCache)
    : LFrame (fun _ => False) s s' where
  ngen := by rw [hng]; exact (NGLe.next _).trans (NGLe.next _)
  lets y _ hy := by
    rw [hng] at hy
    exact hl y (not_gen_two hy).1 (not_gen_two hy).2
  params := hp
  funsEq j _ := by rw [hf]
  funsKept _ d h := ⟨d, by rw [hf]; exact h, rfl⟩
  cache := hc

/--
The cast `w` of `x` of type `xt` to `et` is a cast for every binding of constants that agrees with
the local context and every type context that gives `x` the type `xt`.
-/
def CastOf (Aux : AuxName) (s : CompilerM.State) (x : FVarId) (xt et : Expr) (w : LetValue .impure)
    : Prop :=
  ∀ (Γ : Binds) (Θ : TyCtx),
    (∀ d, (s.lctx.letDecls .impure)[x]? = some d → Γ x = some d.value) → Θ x = some xt
      → Cast Aux Γ Θ x et w

theorem mkCast_spec
    (G : Glob) (prev : List (Decl .impure)) (x : FVarId) (xt et : Expr)
    {post : LetValue .impure → BAssn}
    : ⦃fun ctx st c s =>
      Inv G prev ctx st s ∧ xt.hasFVar = false ∧ et.hasFVar = false ∧ (GKnown G → KnownImpureTy et)
        ∧ TypesEqv xt et = false
        ∧ (∀ d,
          (s.lctx.letDecls .impure)[x]? = some d → ∀ f, d.value = .fap f #[] → ¬ BoxingNameForm f)
        ∧ (∀ d, (s.lctx.letDecls .impure)[x]? = some d → ConstTyped G d.value xt)
        ∧ ∀ w st' s',
          CastOf (CachedBoxConst s'.auxDeclCache) s x xt et w → LFrame (fun _ => False) s s'
            → FreshAux st st' s.ngen s' [] → Inv G prev ctx st' s'
            → post w ctx st' c s'⦄
      mkCast x xt et
      ⦃post; epost⦄ := by
  unfold mkCast
  split
  next hsc =>
    vcgen
    rename_i h₁ _ _ _ hte _ _ h₃
    exact h₃ _ _ _
      (fun _ _ _ hΘ => .unbox xt hΘ hte hsc)
      (LFrame.refl _ _) (FreshAux.of_fresh (Fresh.refl _)) h₁
  next hsc =>
    have hsc' : et.isScalar = false := by simpa using hsc
    · vcgen
      all_goals have hinv := ‹Inv G prev _ _ _›
      all_goals have hpost := ‹∀ (w : LetValue .impure) (st' : State) (s' : CompilerM.State), _›
      all_goals have hxt := ‹xt.hasFVar = false›
      all_goals have het := ‹et.hasFVar = false›
      all_goals have hte := ‹TypesEqv xt et = false›
      all_goals have hkn := ‹GKnown G → KnownImpureTy et›
      all_goals
        have hcal := ‹∀ d : LetDecl .impure, _ → ∀ f, d.value = .fap f #[] → ¬ BoxingNameForm f›
      all_goals have hct := ‹∀ d : LetDecl .impure, _ → ConstTyped G d.value xt›
      case vc1 =>
        exact hpost _ _ _
          (fun _ _ _ hΘ => .box xt hΘ hte hsc')
          (LFrame.refl _ _) (FreshAux.of_fresh (Fresh.refl _)) hinv
      all_goals have hexp := ‹∀ v : LetValue .impure, _ = some v → _›
      all_goals obtain ⟨hcv, d₀, hd₀, hd₀v⟩ := hexp _ ‹_ = some _›
      case vc2 =>
        refine ⟨_, _, _, ?_, ?_, boxConstDecl_of _ _ _ rfl rfl rfl rfl (next_curr_ne_curr _)⟩
        · exact hcv
        · exact TypesEqv.isScalar_of_false hte hsc'
      case vc4 => rename_i e he; cases he
      case vc3 =>
        rename_i v' t₁' t₂' hv' hb' a hca cd hcd
        cases hcd
        obtain ⟨rfl, rfl, rfl⟩ :=
          (boxConstDecl_of _ _ _ rfl rfl rfl rfl (next_curr_ne_curr _)).unique hb'
        refine hpost _ _ _
          (fun Γ Θ hΓ hΘ => .aux a _ _ (hd₀v ▸ hΓ d₀ hd₀) hcv hΘ hca hte hsc')
          ?_ (FreshAux.of_fresh (Fresh.nil (NGLe.next_next _))) ?_
        · refine lframe_lets rfl (fun y h1 h2 => ?_) ?_ ?_ ⟨[], rfl⟩
          · simp (config := { zetaDelta := true }) only [LCtx.eraseParams_empty, eraseCode_boxConst,
              LCtx.letDecls_eraseLetDecl, LCtx.letDecls_addLetDecl]
            simp (config := { zetaDelta := true }) [Std.HashMap.getElem?_erase,
              Std.HashMap.getElem?_insert, Ne.symm h1, Ne.symm h2]
          · simp (config := { zetaDelta := true }) only [LCtx.eraseParams_empty, eraseCode_boxConst,
              LCtx.params_eraseLetDecl, LCtx.params_addLetDecl]
          · simp (config := { zetaDelta := true }) only [LCtx.eraseParams_empty, eraseCode_boxConst,
              LCtx.funDecls_eraseLetDecl, LCtx.funDecls_addLetDecl]
        · refine hinv.of_eq rfl rfl rfl rfl rfl ?_ (NGLe.next_next _)
          simp (config := { zetaDelta := true }) only [LCtx.eraseParams_empty, eraseCode_boxConst]
          exact ((hinv.lctxTypes.addLetDecl hxt).addLetDecl het).eraseLetDecl _ |>.eraseLetDecl _
      case vc5 =>
        rename_i v' t₁' t₂' hv' hb' k hk
        obtain ⟨rfl, rfl, rfl⟩ :=
          (boxConstDecl_of _ _ _ rfl rfl rfl rfl (next_curr_ne_curr _)).unique hb'
        refine hpost _ _ _
          (fun Γ Θ hΓ hΘ =>
            .aux _ _ _ (hd₀v ▸ hΓ d₀ hd₀) hcv hΘ ⟨k, List.mem_cons_self .., hk.boxConstDecl⟩ hte
              hsc')
          ?_ ?_ ?_
        · refine lframe_lets rfl (fun y h1 h2 => ?_) ?_ ?_ ⟨[_], rfl⟩
          · simp (config := { zetaDelta := true }) [Std.HashMap.getElem?_insert, Ne.symm h1,
              Ne.symm h2]
          · simp only [LCtx.params_addLetDecl]
          · simp only [LCtx.funDecls_addLetDecl]
        · refine ⟨[_], Array.toList_push .., ?_, fun d hd => ?_⟩
          · simpa (config := { zetaDelta := true }) [Decl.vars, Decl.paramIds, Code.binders] using
              (Fresh.next _).trans (Fresh.next _)
          · rw [List.mem_singleton] at hd
            subst hd
            simp (config := { zetaDelta := true }) [Decl.InLCtx, Decl.All, Code.HeadInLCtx,
              Std.HashMap.getElem?_insert, Std.HashMap.getElem_insert, next_curr_ne_curr']
        · refine hinv.push hcv hb' hk rfl rfl rfl het
            (fun f hf => hcal d₀ hd₀ f (hd₀v.trans hf))
            hte hsc' hkn (hd₀v ▸ hct d₀ hd₀) rfl rfl rfl rfl rfl
            ((hinv.lctxTypes.addLetDecl hxt).addLetDecl het) (NGLe.next_next _) ?_
          intro y hy
          simp (config := { zetaDelta := true }) only [Decl.vars, Decl.paramIds, Code.binders,
              List.map, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
            at hy
          rcases hy with rfl | rfl
          · exact GenRange.trans (NGLe.next _) (NGLe.next _) (Or.inl (GenRange.curr _))
          · exact GenRange.trans (NGLe.next _) (NGLe.next _) (Or.inr (GenRange.curr _))

/-! ## `castArgsIfNeededAux` -/

/-- The facts about the variables `x` with `P x` that casting them relies on. -/
def CastableVars (G : Glob) (Γ : Binds) (P : FVarId → Prop) (s : CompilerM.State) : Prop :=
  ∀ x,
    P x
      → (((s.lctx.letDecls .impure)[x]?).isSome ∨ ((s.lctx.params .impure)[x]?).isSome)
        ∧ (∀ d,
          (s.lctx.letDecls .impure)[x]? = some d
            → Γ x = some d.value ∧ (∀ f, d.value = .fap f #[] → ¬ BoxingNameForm f)
              ∧ ConstTyped G d.value d.type)
        ∧ ∀ i, s.ngen.idx ≤ i → x ≠ ⟨.num s.ngen.namePrefix i⟩

theorem CastableVars.frame
    {G : Glob} {Γ : Binds} {P : FVarId → Prop} (h : CastableVars G Γ P s)
    (hf : LFrame (fun _ => False) s s')
    : CastableVars G Γ P s' := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h x hx
  have hng : ¬ GenRange s.ngen s'.ngen x := by rintro ⟨i, hi, -, rfl⟩; exact h3 i hi rfl
  have hl := hf.lets x id hng
  refine ⟨by rw [hl, hf.params]; exact h1, by rw [hl]; exact h2, ?_⟩
  intro i hi
  have := h3 i (Nat.le_trans hf.ngen.2 hi)
  rwa [hf.ngen.1]

theorem CastableVars.lctxType
    {G : Glob} {Γ : Binds} {P : FVarId → Prop} (h : CastableVars G Γ P s)
    (hf : LFrame (fun _ => False) s s')
    {x : FVarId} (hx : P x)
    : PassProof.lctxType s'.lctx x = PassProof.lctxType s.lctx x :=
  hf.lctxType id fun ⟨i, hi, _, he⟩ => (h x hx).2.2 i hi he

/-- The facts that `mkCast` needs about the let declaration of a castable variable. -/
theorem CastableVars.letFacts
    {G : Glob} {Γ : Binds} {P : FVarId → Prop} (h : CastableVars G Γ P s)
    {x : FVarId} (hx : P x)
    {xt : Expr} (ht : PassProof.lctxType s.lctx x = some xt)
    : (∀ d, (s.lctx.letDecls .impure)[x]? = some d → ∀ f, d.value = .fap f #[] → ¬ BoxingNameForm f)
      ∧ ∀ d, (s.lctx.letDecls .impure)[x]? = some d → ConstTyped G d.value xt := by
  refine ⟨fun d hd => ((h x hx).2.1 d hd).2.1, fun d hd => ?_⟩
  rw [lctxType_of_let hd] at ht
  cases ht
  exact ((h x hx).2.1 d hd).2.2

/--
The output argument `a₂` for the input argument `a₁` that is expected to be of type `t`: `a₁`
itself, of a type equivalent to `t` in the local context `l`, or a cast of it to `t` in `ps`.
-/
def ArgCast (l : LCtx) (ps : List (FVarId × FVarId × Expr)) (t : Expr)
    : Arg .impure → Arg .impure → Prop
  | .erased, .erased => True
  | .fvar x, .fvar y =>
    (y = x ∧ ∃ tx, lctxType l x = some tx ∧ TypesEqv tx t = true) ∨ (y, x, t) ∈ ps
  | _, _ => False

theorem ArgCast.mono
    {l : LCtx} {ps ps' : List (FVarId × FVarId × Expr)} (h : ∀ e ∈ ps, e ∈ ps')
    {t : Expr} {a₁ a₂ : Arg .impure} (ha : ArgCast l ps t a₁ a₂)
    : ArgCast l ps' t a₁ a₂ := by
  cases a₁ <;> cases a₂ <;> simp only [ArgCast] at ha ⊢
  exact ha.imp id (h _)

/-- The casts `cs` that `castArgsIfNeededAux` creates for `args`, each to the expected type. -/
abbrev ArgCastOf (args : Array (Arg .impure)) (tf : Nat → Expr) (x : FVarId) (t : Expr) : Prop :=
  ∃ i, args[i]? = some (.fvar x) ∧ t = tf i

/--
The result of `castArgsIfNeededAux` started in the states `st₀` and `s₀`, at the states `st'` and
`s'`.
-/
def CastsResult
    (Γ : Binds) (args : Array (Arg .impure)) (tf : Nat → Expr) (st₀ : State) (s₀ : CompilerM.State)
    (st' : State) (s' : CompilerM.State) (args' : Array (Arg .impure))
    (cs : Array (CodeDecl .impure))
    : Prop :=
  ∃ ps,
    CastDecls (CachedBoxConst s'.auxDeclCache) Γ (lctxType s₀.lctx) (ArgCastOf args tf) cs.toList ps
      ∧ args'.size = args.size
      ∧ (∀ i (h₁ : i < args.size) (h₂ : i < args'.size), ArgCast s₀.lctx ps (tf i) args[i] args'[i])
      ∧ FreshAux st₀ st' s₀.ngen s' (ps.map (·.1)) ∧ LetsRec s₀.ngen s' cs.toList

theorem argCast_push
    {l : LCtx} {ps ps' : List (FVarId × FVarId × Expr)} {tf : Nat → Expr}
    {args acc : Array (Arg .impure)} {a : Arg .impure} {n : Nat} (hn : acc.size = n)
    (h : ∀ i (h₁ : i < args.size) (h₂ : i < acc.size), ArgCast l ps (tf i) args[i] acc[i])
    (hps : ∀ e ∈ ps, e ∈ ps') (hlt : n < args.size) (ha : ArgCast l ps' (tf n) args[n] a)
    : ∀ i (h₁ : i < args.size) (h₂ : i < (acc.push a).size),
      ArgCast l ps' (tf i) args[i] (acc.push a)[i] := by
  intro i h₁ h₂
  rw [Array.getElem_push]
  split
  · exact (h i h₁ ‹_›).mono hps
  · grind

theorem castArgsIfNeededAux_spec₀
    (G : Glob) (prev : List (Decl .impure)) (Γ : Binds) (args : Array (Arg .impure))
    (tf : Nat → Expr) (st₀ : State) (s₀ : CompilerM.State)
    {post : Array (Arg .impure) × Array (CodeDecl .impure) → BAssn}
    : ⦃fun ctx st c s =>
      (s = s₀ ∧ st = st₀) ∧ c.phase = .impure ∧ Inv G prev ctx st s ∧ (∀ i, (tf i).hasFVar = false)
        ∧ (GKnown G → ∀ i x, args[i]? = some (.fvar x) → KnownImpureTy (tf i))
        ∧ CastableVars G Γ (fun x => .fvar x ∈ args) s
        ∧ ∀ args' cs st' s',
          CastsResult Γ args tf st₀ s₀ st' s' args' cs → LFrame (fun _ => False) s₀ s'
            → Inv G prev ctx st' s'
            → post (args', cs) ctx st' c s'⦄
      castArgsIfNeededAux args tf
      ⦃post; epost⦄ := by
  unfold castArgsIfNeededAux
  simp only [Std.Rco.forIn'_eq_forIn'_toList]
  vcgen [mkCast_spec G prev] invariants
    · fun pref _ (acc : Array (Arg .impure) × Array (CodeDecl .impure)) ctx st c s =>
        c.phase = .impure ∧ Inv G prev ctx st s ∧ LFrame (fun _ => False) s₀ s
          ∧ (∀ i, (tf i).hasFVar = false)
          ∧ (GKnown G → ∀ i x, args[i]? = some (.fvar x) → KnownImpureTy (tf i))
          ∧ CastableVars G Γ (fun x => .fvar x ∈ args) s₀
          ∧ (∃ ps,
            CastDecls (CachedBoxConst s.auxDeclCache) Γ (lctxType s₀.lctx) (ArgCastOf args tf)
                acc.2.toList ps
              ∧ acc.1.size = pref.length
              ∧ (∀ i (h₁ : i < args.size) (h₂ : i < acc.1.size),
                ArgCast s₀.lctx ps (tf i) args[i] acc.1[i])
              ∧ FreshAux st₀ st s₀.ngen s (ps.map (·.1)) ∧ LetsRec s₀.ngen s acc.2.toList)
          ∧ ∀ args' cs st' s',
            CastsResult Γ args tf st₀ s₀ st' s' args' cs → LFrame (fun _ => False) s₀ s'
              → Inv G prev ctx st' s'
              → post (args', cs) ctx st' c s'
  all_goals try assumption
  all_goals
    try (apply ‹∀ args' cs st' s', CastsResult Γ args tf st₀ s₀ st' s' args' cs → _› <;> assumption)
  all_goals try exact ‹∀ i, (tf i).hasFVar = false› _
  all_goals
    try (exact ‹GKnown G → ∀ i x, args[i]? = some (.fvar x) → KnownImpureTy (tf i)› ‹_› _ _ ‹_›)
  case vc3 => exact LFrame.refl _ _
  case vc32 =>
    have hr := ‹(0...args.size).toList = _ ++ _ :: _›
    have ha := ‹_ = Arg.fvar _›
    obtain ⟨hcur, hlt⟩ := range_eq_append hr
    subst hcur
    exact ‹GKnown G → ∀ i x, args[i]? = some (.fvar x) → KnownImpureTy (tf i)› ‹_› _ _
      (by rw [Array.getElem?_eq_getElem hlt, ha])
  case vc7 =>
    exact ⟨
      [],
      .nil,
      rfl,
      fun _ _ h₂ => absurd h₂ (by simp),
      FreshAux.of_fresh (Fresh.refl _),
      LetsRec.nil _ _
    ⟩
  case vc9 =>
    rename_i hinv hfr _ _ _ hps hcont
    obtain ⟨ps, hcd, hsz, hrel, hfresh⟩ := hps
    refine hcont _ _ _ _ ⟨ps, hcd, ?_, hrel, hfresh⟩ hfr hinv
    rw [hsz, Nat.length_toList_rco, Nat.sub_zero]
  case vc16 =>
    have hr := ‹(0...args.size).toList = _ ++ _ :: _›
    have hps := ‹∃ ps, CastDecls _ _ _ _ _ ps ∧ _›
    have ha := ‹_ = Arg.erased›
    obtain ⟨hcur, hlt⟩ := range_eq_append hr
    subst hcur
    obtain ⟨ps, hcd, hsz, hrel, hfresh⟩ := hps
    refine ⟨ps, hcd, by simp [hsz], argCast_push hsz hrel (fun _ h => h) hlt ?_, hfresh⟩
    rw [ha]
    trivial
  case vc27 =>
    have hr := ‹(0...args.size).toList = _ ++ _ :: _›
    have hps := ‹∃ ps, CastDecls _ _ _ _ _ ps ∧ _›
    have ha := ‹_ = Arg.fvar _›
    have hfr := ‹LFrame (fun _ => False) s₀ _›
    have hc := ‹CastableVars G Γ _ s₀›
    rename_i x _ ht _ heq
    obtain ⟨hcur, hlt⟩ := range_eq_append hr
    subst hcur
    obtain ⟨ps, hcd, hsz, hrel, hfresh⟩ := hps
    have hmem : Arg.fvar x ∈ args := by rw [← ha]; exact Array.getElem_mem _
    refine ⟨ps, hcd, by simp [hsz], argCast_push hsz hrel (fun _ h => h) hlt ?_, hfresh⟩
    rw [ha]
    exact .inl ⟨rfl, _, (hc.lctxType hfr hmem).symm.trans ht, heq⟩
  case vc19 => exact ‹Inv G prev _ _ _›.lctxTypes
  case vc20 =>
    have hfr := ‹LFrame (fun _ => False) s₀ _›
    have hc := ‹CastableVars G Γ _ s₀›
    have ha := ‹_ = Arg.fvar _›
    refine ((hc.frame hfr) _ ?_).1
    show Arg.fvar _ ∈ args
    rw [← ha]
    exact Array.getElem_mem _
  case vc33 => exact Bool.eq_false_iff.2 (by assumption)
  case vc34 =>
    have hfr := ‹LFrame (fun _ => False) s₀ _›
    have hc := ‹CastableVars G Γ _ s₀›
    have ha := ‹_ = Arg.fvar _›
    refine (((hc.frame hfr) _ ?_).2.1 _ ‹_›).2.1 _ ‹_›
    show Arg.fvar _ ∈ args
    rw [← ha]
    exact Array.getElem_mem _
  case vc35 =>
    have hfr := ‹LFrame (fun _ => False) s₀ _›
    have hc := ‹CastableVars G Γ _ s₀›
    have ha := ‹_ = Arg.fvar _›
    exact ((hc.frame hfr).letFacts (by rw [← ha]; exact Array.getElem_mem _) ‹_›).2 _ ‹_›
  case vc37 =>
    rename_i hinv
    exact Inv.of_eq hinv rfl rfl rfl rfl rfl
      (hinv.lctxTypes.addLetDecl (‹∀ i, (tf i).hasFVar = false› _)) (NGLe.next _)
  case vc38 =>
    rename_i _ _ _ hfr₂ _ _
    have hfr₁ := ‹LFrame (fun _ => False) s₀ _›
    exact (hfr₁.trans hfr₂ (fun _ h => h) (fun _ h => h)).trans
      (lframe_addLetDecl _ rfl rfl rfl rfl)
      (fun _ h => h)
      (fun _ h => h)
  case vc42 =>
    rename_i x _ _ _ _ _ s₂ hcast hfr₂ hfa₂ _
    have hr := ‹(0...args.size).toList = _ ++ _ :: _›
    have hps := ‹∃ ps, CastDecls _ _ _ _ _ ps ∧ _›
    have ha := ‹_ = Arg.fvar _›
    have hfr := ‹LFrame (fun _ => False) s₀ _›
    have hc := ‹CastableVars G Γ _ s₀›
    obtain ⟨hcur, hlt⟩ := range_eq_append hr
    subst hcur
    obtain ⟨ps, hcd, hsz, hrel, hfresh, hlr⟩ := hps
    have hmem : Arg.fvar x ∈ args := by rw [← ha]; exact Array.getElem_mem _
    refine ⟨
      ps ++ [(⟨s₂.ngen.curr⟩, x, decl.type)],
      ?_,
      by simp [hsz],
      argCast_push hsz hrel (fun _ h => List.mem_append_left _ h) hlt ?_,
      ?_,
      ?_
    ⟩
    · rw [Array.toList_push]
      have ht := ‹lctxType _ x = some _›
      exact (hcd.mono hfr₂.auxLe).snoc _ _ _ _ _ ⟨_, by rw [Array.getElem?_eq_getElem hlt, ha], rfl⟩
        (hcast Γ _
          (fun d hd => (((hc.frame hfr) _ hmem).2.1 d hd).1)
          ((hc.lctxType hfr hmem).symm.trans ht))
        (‹∀ i, (tf i).hasFVar = false› _)
    · rw [ha]; exact .inr (List.mem_append_right _ (List.mem_singleton.2 rfl))
    · have hl
          : (ps ++ [((⟨s₂.ngen.curr⟩ : FVarId), x, decl.type)]).map (·.1)
            = (ps.map (·.1) ++ []) ++ [⟨s₂.ngen.curr⟩] := by
        simp
      rw [hl]
      exact (hfresh.trans hfa₂ hfr₂ (fun _ h => h.elim)).trans (FreshAux.of_fresh (Fresh.next _))
        (lframe_addLetDecl _ rfl rfl rfl rfl) (fun _ h => h.elim)
    · rw [Array.toList_push]
      have hle : NGLe s₀.ngen s₂.ngen := hfr.ngen.trans hfr₂.ngen
      refine LetsRec.snoc ?_ ?_ ?_
      · exact LetsRec.lframe (hlr.lframe hfr₂ (fun _ h => h.elim))
          (lframe_addLetDecl _ rfl rfl rfl rfl) (fun _ h => h.elim)
      · simp
      · exact GenRange.trans hle (NGLe.next _) (Or.inr (GenRange.curr _))

theorem castArgsIfNeededAux_spec
    (G : Glob) (prev : List (Decl .impure)) (Γ : Binds) (args : Array (Arg .impure))
    (tf : Nat → Expr)
    {post : Array (Arg .impure) × Array (CodeDecl .impure) → BAssn}
    : ⦃fun ctx st c s =>
      c.phase = .impure ∧ Inv G prev ctx st s ∧ (∀ i, (tf i).hasFVar = false)
        ∧ (GKnown G → ∀ i x, args[i]? = some (.fvar x) → KnownImpureTy (tf i))
        ∧ CastableVars G Γ (fun x => .fvar x ∈ args) s
        ∧ ∀ args' cs st' s',
          CastsResult Γ args tf st s st' s' args' cs → LFrame (fun _ => False) s s'
            → Inv G prev ctx st' s'
            → post (args', cs) ctx st' c s'⦄
      castArgsIfNeededAux args tf
      ⦃post; epost⦄ :=
  ⟨fun ctx st c s h =>
    (castArgsIfNeededAux_spec₀ G prev Γ args tf st s).le_wp ctx st c s ⟨⟨rfl, rfl⟩, h⟩⟩

/-! ## Casting results -/

/--
The result `r` of `unboxResultIfNeeded` on `code = .let decl₀ k₀` with the updated declaration
`decl` and the new continuation `k`, from the state `s` to `s'`: `code` with `decl` and `k` in the
same state if the type of `decl` is not scalar, and the closure call bound at `tobject` and
unboxed, with both `let` declarations added to the local context, if it is.
-/
def ResultCast
    (code : Code .impure) (decl : LetDecl .impure) (k r : Code .impure) (s s' : CompilerM.State)
    : Prop :=
  (r = code.updateLet! decl k ∧ decl.type.isScalar = false ∧ s' = s)
    ∨ ∃ n,
      r = .let ⟨⟨s.ngen.curr⟩, n, ImpureType.tobject, decl.value⟩
          (.let { decl with value := .unbox ⟨s.ngen.curr⟩ } k)
        ∧ decl.type.isScalar = true ∧ NGLe s.ngen.next s'.ngen
        ∧ s'.lctx
          = (s.lctx.addLetDecl ⟨⟨s.ngen.curr⟩, n, ImpureType.tobject, decl.value⟩).addLetDecl {
            decl with
            value := .unbox ⟨s.ngen.curr⟩
          }

/-- The casting branch of `castResultIfNeeded` is dead when the types are equivalent. -/
@[spec]
theorem castResultIfNeeded_spec
    (code : Code .impure) (decl : LetDecl .impure) (et : Expr) (k : Code .impure)
    {post : Code .impure → BAssn}
    : ⦃fun ctx st c s => TypesEqv decl.type et = true ∧ post (code.updateLet! decl k) ctx st c s⦄
      castResultIfNeeded code decl et k
      ⦃post; epost⦄ := by
  unfold castResultIfNeeded
  split
  · vcgen
  · rename_i hne
    exact ⟨fun _ _ _ _ h => absurd h.1 hne⟩

theorem unboxResultIfNeeded_spec
    (G : Glob) (prev : List (Decl .impure)) (code : Code .impure) (decl : LetDecl .impure)
    (k : Code .impure)
    {post : Code .impure → BAssn}
    : ⦃fun ctx st c s =>
      Inv G prev ctx st s ∧ decl.type.hasFVar = false
        ∧ ∀ r s',
          ResultCast code decl k r s s' → LFrame (fun y => y = decl.fvarId) s s'
            → Inv G prev ctx st s'
            → post r ctx st c s'⦄
      unboxResultIfNeeded code decl k
      ⦃post; epost⦄ := by
  unfold unboxResultIfNeeded
  split
  next hsc =>
    vcgen
    rename_i hinv hty hpost
    refine hpost _ _ (Or.inr ⟨_, rfl, hsc, NGLe.refl _, rfl⟩) ?_ ?_
    · exact lframe_add_update _ _ rfl rfl rfl rfl rfl
    · exact Inv.of_eq hinv rfl rfl rfl rfl rfl
        ((hinv.lctxTypes.addLetDecl (Expr.hasFVar_const _ _)).addLetDecl hty) (NGLe.next _)
  next hsc =>
    vcgen
    rename_i h₁ _ h₂
    exact h₂ _ _ (Or.inl ⟨rfl, by simpa using hsc, rfl⟩) (LFrame.refl _ _) h₁

theorem correctType_hasFVar
    {sigs : Std.HashMap Name (Signature .impure)} (hs : SigsTypesClosed sigs)
    {currentType : Expr} (hc : currentType.hasFVar = false)
    (v : LetValue .impure)
    : (correctType sigs currentType v).hasFVar = false := by
  unfold correctType
  split
  · grind [SigsTypesClosed, correctType]
  all_goals first | exact Expr.hasFVar_const _ _ | exact hc | exact CtorInfo.type_hasFVar _ | skip
  split
  · exact hc
  · exact Expr.hasFVar_const _ _

@[spec]
theorem tryCorrectLetDeclType_spec
    (currentType : Expr) (value : LetValue .impure) {post : Expr → BAssn}
    : ⦃fun ctx st c s =>
      LetValue.PreBoxing value ∧ (∀ f args, value = .fap f args → (s.impureSigs[f]?).isSome)
        ∧ post (correctType s.impureSigs currentType value) ctx st c s⦄
      Code.explicitBoxing.tryCorrectLetDeclType currentType value
      ⦃post; epost⦄ := by
  unfold Code.explicitBoxing.tryCorrectLetDeclType Code.explicitBoxing.tryCorrectLetDeclType.match_3
  cases value with
  | fap f args =>
    dsimp only
    vcgen <;> simp_all [LetValue.PreBoxing, correctType]
    rename_i hn heq
    exact hn _ heq.symm
  | lit l =>
    cases l <;> dsimp only <;> vcgen <;> simp_all [correctType]
  | box _ _ _ | unbox _ _ | isShared _ _ =>
    exact ⟨fun _ _ _ _ h => nomatch h.1⟩
  | proj _ _ _ h | const _ _ _ h => cases h
  | _ => dsimp only; vcgen <;> simp_all [correctType]

end Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof
