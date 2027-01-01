module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Start
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Boxed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Helpers
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Traverse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Start
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Boxed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec

/-!
`explicitBoxing` satisfies `PassSpec`: it does not throw, its output has the shape `Shape`, the new
declarations have fresh names, the local context records the join points of the output with their
parameters, the auxiliary declaration cache is extended by the new auxiliary
declarations and the new declarations are saved. Distinct declarations of the output have disjoint
variables, and the local context records the output (`explicitBoxing_run_lctx`).
-/

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof

open Sem InternalizeSpec ImpureType

/-! ## The impure declaration store -/

variable
  {s : CompilerM.State} {d cur : Decl .impure} {G : Glob} {auxs : List (List (Decl .impure))}
  {pref suff outs : List (Decl .impure)} {decls acc : Array (Decl .impure)} {cc : CompilerM.Context}

theorem saveDecls_frame (m : Std.HashMap Name (Decl .impure))
    : ∀ (ds : List (Decl .impure)) (n : Name), (∀ x ∈ ds, x.name ≠ n) → (saveDecls m ds)[n]? = m[n]?
  | [], _, _ => rfl
  | d :: ds, n, h => by
    rw [show saveDecls m (d :: ds) = saveDecls (m.insert d.name d) ds from rfl,
      saveDecls_frame _ ds n fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [Std.HashMap.getElem?_insert, h d (List.mem_cons_self ..)]

theorem save_lookup
    : ∀ (ds : List (Decl .impure)) (sigs : Std.HashMap Name (Signature .impure))
        (decls : Std.HashMap Name (Decl .impure)) (d : Decl .impure),
      d ∈ ds
        → ∃ d' ∈ ds,
          d'.name = d.name ∧ (saveSigs sigs ds)[d.name]? = some d'.toSignature
            ∧ (saveDecls decls ds)[d.name]? = some d'
  | [], _, _, _, h => by cases h
  | e :: rest, sigs, decls, d, hd => by
    by_cases hx : ∃ x ∈ rest, x.name = d.name
    · obtain ⟨x, hx, hxn⟩ := hx
      obtain ⟨d', hd', hn, h1, h2⟩ :=
        save_lookup rest (sigs.insert e.name e.toSignature) (decls.insert e.name e) x hx
      rw [hxn] at h1 h2
      exact ⟨d', List.mem_cons_of_mem _ hd', hn.trans hxn, h1, h2⟩
    · have hx' : ∀ x ∈ rest, x.name ≠ d.name := fun x hm he => hx ⟨x, hm, he⟩
      have hde : d = e := by grind
      subst hde
      refine ⟨d, List.mem_cons_self .., rfl, ?_, ?_⟩
      · rw [show saveSigs sigs (d :: rest) = saveSigs (sigs.insert d.name d.toSignature) rest from
            rfl,
          saveSigs_frame _ rest _ hx']
        simp
      · rw [show saveDecls decls (d :: rest) = saveDecls (decls.insert d.name d) rest from rfl,
          saveDecls_frame _ rest _ hx']
        simp

theorem saved_of
    {sigs : Std.HashMap Name (Signature .impure)} {decls : Std.HashMap Name (Decl .impure)}
    {news : List (Decl .impure)}
    (hs : s.impureSigs = saveSigs sigs news) (hd : s.impureDecls = saveDecls decls news)
    : Saved sigs decls news s where
  saved d hd' := by
    rw [hs, hd]
    exact save_lookup news sigs decls d hd'
  sigsFrame n hn := by rw [hs]; exact saveSigs_frame _ _ _ hn
  declsFrame n hn := by rw [hd]; exact saveDecls_frame _ _ _ hn

/-! ## The auxiliary declaration cache -/

theorem cacheKey_inj {d' : Decl .impure} (h : (⟨.impure, d⟩ : AuxDeclCacheKey) = ⟨.impure, d'⟩)
    : d = d' := by
  cases h; rfl

theorem cacheExtended_of (h : Store G auxs.flatten auxs.flatten s)
    : CacheExtended G.cache s.auxDeclCache auxs := by
  obtain ⟨new, hc, hnew⟩ := h.cache
  refine ⟨new, hc, fun e he => ?_⟩
  obtain ⟨d, v, t₁, t₂, h1, h2, h3, a, ha, h4, h5⟩ := hnew e he
  obtain ⟨as, has, ha'⟩ := List.mem_flatten.1 ha
  exact ⟨d, v, t₁, t₂, h1, h2, h3.boxConstDecl, as, has, a, ha', h4, h5.boxConstDecl⟩

theorem aux_cases
    (h : Store G auxs.flatten auxs.flatten s)
    (a : Name) (v : LetValue .impure) (t₁ t₂ : Expr) (ha : CachedBoxConst s.auxDeclCache a v t₁ t₂)
    : (∃ as ∈ auxs, ∃ d ∈ as, d.name = a ∧ BoxConstDecl v t₁ t₂ d)
      ∨ CachedBoxConst G.cache a v t₁ t₂ := by
  obtain ⟨new, hc, hnew⟩ := h.cache
  obtain ⟨d, hm, hb⟩ := ha
  rw [hc] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨d', v', u₁, u₂, h1, -, h3, x, hx, h4, h5⟩ := hnew _ hm
    cases cacheKey_inj h1
    cases BoxConstDecl.const_unique hb h3.boxConstDecl
    obtain ⟨as, has, hx'⟩ := List.mem_flatten.1 hx
    exact Or.inl ⟨as, has, x, hx', h4, h3.transfer h5 hb⟩
  · exact Or.inr ⟨d, hm, hb⟩

/-! ## Specifications in the form for `vcgen` -/

@[spec]
theorem addBoxedVersions_spec
    (decls : Array (Decl .impure))
    {post : Array (Decl .impure) → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun c s => AddBoxedPost decls s post c⦄ addBoxedVersions decls ⦃post; epost⦄ :=
  ⟨fun c s h => (addBoxedVersions_spec₀ decls s).le_wp c s ⟨rfl, h⟩⟩

theorem elimDeadVars_frame_spec'
    (decl : Decl .impure) {post : Decl .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun cc s =>
      Decl.TypesClosed decl ∧ Decl.UniqueBinders decl ∧ Decl.InLCtx s.lctx decl
        ∧ ∀ s',
          LFrameFrom (fun x => ∃ c, decl.value = .code c ∧ x ∈ Code.binders c) s s'
            → Decl.InLCtx s'.lctx (ElimDeadSpec.Decl.elimDeadVars decl)
            → post (ElimDeadSpec.Decl.elimDeadVars decl) cc s'⦄
      decl.elimDeadVars
      ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]
  intro cc s ⟨ht, hu, hin, h⟩
  have h₁ :=
    CompilerM.triple_iff.1 (Decl.elimDeadVars_lctx_binders decl hu ht post) cc s
      ⟨hin, fun l hfr h' => h { s with lctx := l } ⟨l, rfl, hfr⟩ h'⟩
  revert h₁
  cases decl.elimDeadVars cc s with
  | ok p => exact id
  | error e => intro h'; exact (bot_le (x := fun _ : Exception => False) _ h').elim

theorem BoxedCode.jpsInLCtx
    {f : Name} {ps qs : Array (Param .impure)} {rt : Expr} {σ : CastVars} {c : Code .impure}
    (h : BoxedCode f ps qs rt σ c)
    (l : LCtx)
    : Code.JpsInLCtx l c := by
  induction h with
  | unbox _ _ _ _ _ _ ih => exact ⟨trivial, ih⟩
  | call _ _ _ _ _ _ _ _ htail =>
    refine ⟨trivial, ?_⟩
    unfold BoxedTail at htail
    split at htail
    · exact trivial
    · exact ⟨trivial, trivial⟩
    · exact htail.elim

/-! ## The loop over the declarations -/

/--
The invariant of the loop of `run` after processing the declarations `pref` of `decls` into the
auxiliary declarations `auxs` and outputs `outs`, collected in `acc`.
-/
structure RunInv
    (G : Glob) (decls : Array (Decl .impure)) (pref : List (Decl .impure))
    (auxs : List (List (Decl .impure))) (outs : List (Decl .impure)) (acc : Array (Decl .impure))
    (cc : CompilerM.Context) (s : CompilerM.State)
    : Prop where
  phase : cc.phase = .impure
  accEq : acc.toList = (List.zipWith (fun as d => as ++ [d]) auxs outs).flatten
  len : auxs.length = outs.length
  rel : AlphaEqv.ListRel (Rel (BR G) (CachedBoxConst s.auxDeclCache) G.sigs G.rls) pref outs
  store : Store G auxs.flatten auxs.flatten s
  auxGood
    : ∀ a ∈ auxs.flatten,
      (∀ c, (∃ t₁ t₂, BoxConstDecl (.fap c #[]) t₁ t₂ a) → ¬ BoxingNameForm c)
        ∧ (∃ d ∈ pref, ∃ i, a.name = d.name ++ (`_boxed_const).appendIndexAfter i)
        ∧ ∃ v t₁ t₂,
          IsConst v ∧ BoxConstDeclEx v t₁ t₂ a ∧ TypesEqv t₁ t₂ = false ∧ t₂.isScalar = false
            ∧ (GKnown G → KnownImpureTy t₂) ∧ ConstTyped G v t₁
  auxNodup : (auxs.flatten.map (·.name)).Nodup
  lctxTypes : LCtx.TypesClosed s.lctx
  sigsTypes : SigsTypesClosed s.impureSigs
  sigNames : ∀ (f : Name) (sig : Signature .impure), G.sigs[f]? = some sig → sig.name = f
  fresh : ∃ g₀, NGLe g₀ s.ngen ∧ ∀ d ∈ decls, NGenFresh g₀ d
  records : ∀ d ∈ decls.toList.drop pref.length, LCtxRecords s.lctx d
  inLCtx : ∀ d ∈ decls.toList.drop pref.length, Decl.InLCtx s.lctx d
  auxFresh : ∀ a ∈ auxs.flatten, NGFresh s.ngen (Decl.vars a)
  outsFresh : ∀ d ∈ outs, NGFresh s.ngen (Decl.vars d)
  accIn : ∀ d ∈ acc, Decl.InLCtx s.lctx d
  accDisj : (acc.toList.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys
  accVars : ∀ d ∈ acc, ∀ d' ∈ decls.toList.drop pref.length, ∀ x ∈ Decl.vars d, x ∉ Decl.vars d'
  letsFresh : LetsFresh G.ngen G.lctx → LetsFresh s.ngen s.lctx

/-! ### Lemmas about the collected declarations -/

theorem zipWith_snoc
    (auxs : List (List (Decl .impure))) (outs : List (Decl .impure)) (h : auxs.length = outs.length)
    (as : List (Decl .impure)) (d : Decl .impure)
    : (List.zipWith (fun as d => as ++ [d]) (auxs ++ [as]) (outs ++ [d])).flatten
      = (List.zipWith (fun as d => as ++ [d]) auxs outs).flatten ++ (as ++ [d]) := by
  simp_all [List.zipWith_append]

theorem listRel_names {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout}
    : ∀ {l₁ l₂ : List (Decl .impure)},
      AlphaEqv.ListRel (Rel B Aux S R) l₁ l₂ → l₂.map (·.name) = l₁.map (·.name)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h₁, h₂⟩ => by simp [(Rel.name_eq' h₁).1, listRel_names h₂]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem listRel_boxed_names
    : ∀ {l bs : List (Decl .impure)},
      AlphaEqv.ListRel IsBoxedVersion l bs → bs.map (·.name) = l.map (mkBoxedName ·.name)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h₁, h₂⟩ => by simp [h₁.name, listRel_boxed_names h₂]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem drop_succ_eq (pref suff : List (Decl .impure)) (cur : Decl .impure)
    : (pref ++ cur :: suff).drop (pref ++ [cur]).length = suff := by
  rw [show (pref ++ [cur]).length = pref.length + 1 by simp, List.drop_append]
  simp

theorem mem_drop_succ
    {l : List (Decl .impure)} (hl : l = pref ++ cur :: suff) (h : d ∈ l.drop (pref ++ [cur]).length)
    : d ∈ l.drop pref.length := by
  subst hl
  have h1 : (pref ++ cur :: suff).drop (pref ++ [cur]).length = suff := by
    rw [show (pref ++ [cur]).length = pref.length + 1 by simp, List.drop_append]
    simp
  have h2 : (pref ++ cur :: suff).drop pref.length = cur :: suff := by simp
  rw [h1] at h
  rw [h2]
  exact List.mem_cons_of_mem _ h

theorem RunInv.acc_mem (h : RunInv G decls pref auxs outs acc cc s) (hd : d ∈ acc.toList)
    : d ∈ auxs.flatten ∨ d ∈ outs := by
  rw [h.accEq] at hd
  exact List.mem_append.1 ((perm_pre h.len).mem_iff.1 hd)

theorem RunInv.accFresh (h : RunInv G decls pref auxs outs acc cc s) (hd : d ∈ acc)
    : NGFresh s.ngen (Decl.vars d) := by
  rcases h.acc_mem (Array.mem_def.1 hd) with hd | hd
  · exact h.auxFresh d hd
  · exact h.outsFresh d hd

theorem varsDisjoint_suff (hvd : VarsDisjoint decls) (hd : decls.toList = pref ++ cur :: suff)
    : ∀ d ∈ suff, ∀ x ∈ Decl.vars cur, x ∉ Decl.vars d := by
  grind [List.pairwise_cons, VarsDisjoint]

/-- The initial invariant of the loop. -/
theorem runInv_init
    (hphase : cc.phase = .impure) (henv : s.env = G.env) (hsigs : s.impureSigs = G.sigs)
    (hrls : s.resultLayouts = G.rls)
    (hdecls : s.impureDecls = G.decls) (hcache : s.auxDeclCache = G.cache) (hng : s.ngen = G.ngen)
    (hlc : s.lctx = G.lctx) (hP : ∀ decl ∈ decls, ExplicitBoxingSpec.Pre decl s)
    (hl : LCtx.TypesClosed s.lctx) (hst : SigsTypesClosed s.impureSigs)
    (hsn : ∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f)
    : RunInv G decls [] [] [] #[] cc s where
  phase := hphase
  accEq := rfl
  len := rfl
  rel := trivial
  store :=
    ⟨henv, hsigs, hrls, hdecls, (fun _ h => by cases h),
      ⟨[], by simp [hcache], (fun _ h => by cases h)⟩⟩
  auxGood _ h := by cases h
  auxNodup := List.nodup_nil
  lctxTypes := hl
  sigsTypes := hst
  sigNames f sig hf := hsn f sig (hsigs.symm ▸ hf)
  fresh := ⟨s.ngen, NGLe.refl _, fun d hd => (hP d hd).2.2.1⟩
  records d hd := (hP d (Array.mem_def.2 (by simpa using hd))).1
  inLCtx d hd := (hP d (Array.mem_def.2 (by simpa using hd))).2.2.2.1
  auxFresh _ h := by cases h
  outsFresh _ h := by cases h
  accIn _ h := by simp at h
  accDisj := List.Pairwise.nil
  accVars _ h := by simp at h
  letsFresh h := by rwa [hng, hlc]

theorem rel_extern
    {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout}
    {e : ExternAttrData} (hv : d.value = .extern e)
    (hub : Decl.UniqueBinders d)
    : Rel B Aux S R d d := by
  refine ⟨d, rfl, ?_, hub, ?_⟩
  · simp only [DeclValue.Box, hv]
  · rcases d with ⟨sig, value, r, inl⟩
    simp only at hv
    subst hv
    rfl

/-- The invariant after a declaration without code. -/
theorem runInv_extern
    {e : ExternAttrData}
    (h : RunInv G decls pref auxs outs acc cc s) (hd : decls.toList = pref ++ cur :: suff)
    (hv : cur.value = .extern e) (hwf : Decl.WF cur) (hvd : VarsDisjoint decls)
    : RunInv G decls (pref ++ [cur]) (auxs ++ [[]]) (outs ++ [cur]) (acc.push cur) cc s where
  phase := h.phase
  accEq := by rw [zipWith_snoc _ _ h.len, Array.toList_push, h.accEq]; simp
  len := by simp [h.len]
  rel := AlphaEqv.ListRel.append_singleton h.rel (rel_extern hv hwf.uniqueBinders)
  store := by simpa using h.store
  auxGood a ha := by
    obtain ⟨t1, ⟨d, hd', i, hi⟩, t2⟩ := h.auxGood a (by simpa using ha)
    exact ⟨t1, ⟨d, List.mem_append_left _ hd', i, hi⟩, t2⟩
  auxNodup := by simpa using h.auxNodup
  lctxTypes := h.lctxTypes
  sigsTypes := h.sigsTypes
  sigNames := h.sigNames
  fresh := h.fresh
  records d hd' := h.records d (mem_drop_succ hd hd')
  inLCtx d hd' := h.inLCtx d (mem_drop_succ hd hd')
  auxFresh a ha := h.auxFresh a (by simpa using ha)
  outsFresh d hd' := by
    rcases List.mem_append.1 hd' with hd' | hd'
    · exact h.outsFresh d hd'
    · simp only [List.mem_singleton] at hd'
      subst hd'
      obtain ⟨g₀, hg₀, hng⟩ := h.fresh
      exact NGFresh.mono (hng d (Array.mem_def.2 (by rw [hd]; simp))) hg₀
  accIn d hd' := by
    rcases Array.mem_push.1 hd' with hd' | rfl
    · exact h.accIn d hd'
    · exact h.inLCtx d (by rw [hd]; simp)
  accDisj := by
    rw [Array.toList_push, List.map_append, List.map_singleton]
    refine List.pairwise_append.2 ⟨h.accDisj, List.pairwise_singleton _ _, ?_⟩
    intro xs hxs ys hys x hx hy
    rw [List.mem_singleton] at hys
    subst hys
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hxs
    exact h.accVars d (Array.mem_def.2 hd') cur (by rw [hd]; simp) x hx hy
  accVars d hd' d' hd'' x hx := by
    rcases Array.mem_push.1 hd' with hd' | rfl
    · exact h.accVars d hd' d' (mem_drop_succ hd hd'') x hx
    · rw [hd, drop_succ_eq] at hd''
      exact varsDisjoint_suff hvd hd d' hd'' x hx
  letsFresh := h.letsFresh

theorem name_not_mem_pref (hwf : Decls.WF decls) (hd : decls.toList = pref ++ cur :: suff)
    : ∀ d ∈ pref, d.name ≠ cur.name := by
  intro d hd' he
  have := hwf.namesNodup
  rw [hd, List.map_append, List.map_cons, List.nodup_append] at this
  exact this.2.2 _ (List.mem_map_of_mem hd') _ (List.mem_cons_self ..) he

/--
The invariant after a declaration with code `c`, rewritten to `c'` with auxiliary declarations
`st.auxDecls`.
-/
theorem runInv_code
    {env : Environment} {sigs : Std.HashMap Name (Signature .impure)}
    {rls : Std.HashMap Name ResultLayout}
    {impureDecls : Std.HashMap Name (Decl .impure)} {cache : List (AuxDeclCacheKey × Name)}
    {ngen : NameGenerator} {lctx : LCtx} {s₁ s₂ : CompilerM.State} {c c' : Code .impure}
    {st : State}
    (h : RunInv ⟨env, sigs, rls, impureDecls, cache, decls, ngen, lctx⟩ decls pref auxs outs acc cc s)
    (hd : decls.toList = pref ++ cur :: suff) (hv : cur.value = .code c) (hwf : Decls.WF decls)
    (hvd : VarsDisjoint decls) (hnames : BoxingNamesFree decls)
    (hbox : Code.Box (BoxedRequired env (mkSigs sigs rls)) (CachedBoxConst s₁.auxDeclCache) sigs
      cur.type rls[cur.name]?
      (fun _ => none)
      (fun _ => none)
      (fun _ => none)
      (TyCtx.ofParams cur.params) c c')
    (hfresh : ∃ ts, FreshAux {} st s.ngen s₁ ts ∧ (Code.binders c').Perm (Code.binders c ++ ts))
    (hfr : LFrame (fun x => x ∈ Code.binders c) s s₁)
    (hinv : Inv ⟨env, sigs, rls, impureDecls, cache, decls, ngen, lctx⟩ auxs.flatten (declCtx cur) st s₁)
    (hfr₂ : LFrameFrom
      (fun x => ∃ c₀, (DeclValue.code c' : DeclValue .impure) = .code c₀ ∧ x ∈ Code.binders c₀)
      s₁ s₂)
    (hin₂ : Decl.InLCtx s₂.lctx (ElimDeadSpec.Decl.elimDeadVars { cur with value := .code c' }))
    : RunInv ⟨env, sigs, rls, impureDecls, cache, decls, ngen, lctx⟩ decls (pref ++ [cur])
      (auxs ++ [st.auxDecls.toList])
      (outs ++ [ElimDeadSpec.Decl.elimDeadVars { cur with value := .code c' }])
      ((acc ++ st.auxDecls).push (ElimDeadSpec.Decl.elimDeadVars { cur with value := .code c' })) cc
      s₂ := by
  obtain ⟨ts, hfa, hperm⟩ := hfresh
  have hts := hfa.fresh
  obtain ⟨news, hnews, hfts, hnewsIn⟩ := hfa
  have hnews : st.auxDecls.toList = news := by simpa using hnews
  subst hnews
  obtain ⟨l, rfl, hl⟩ := hfr₂
  have hcur : cur ∈ decls.toList := by
    rw [hd]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hwfc := hwf.decls cur (Array.mem_def.2 hcur)
  obtain ⟨g₀, hg₀, hng⟩ := h.fresh
  have hvf : ∀ d ∈ decls.toList, NGFresh s.ngen (Decl.vars d) := fun d hd' =>
    NGFresh.mono (hng d (Array.mem_def.2 hd')) hg₀
  have hcl := hinv.store
  have hcurV : ∀ x ∈ Code.binders c, x ∈ Decl.vars cur := fun x hx => by simp [Decl.vars, hv, hx]
  have hcurDrop : cur ∈ decls.toList.drop pref.length := by rw [hd]; simp
  have hsub := (ElimDeadSpec.Code.ed_elimDead c' fun _ => false).binders
  have hout
      : ∀ x ∈ Decl.vars (ElimDeadSpec.Decl.elimDeadVars { cur with value := .code c' }),
        x ∈ Decl.vars cur ∨ x ∈ ts := by
    intro x hx
    simp only [Decl.vars, ElimDeadSpec.Decl.elimDeadVars, DeclValue.mapCode, Decl.paramIds,
        List.mem_append]
      at hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [Decl.vars, Decl.paramIds, hx])
    · rcases List.mem_append.1 (hperm.mem_iff.1 (hsub.subset hx)) with hb | hb
      · exact Or.inl (hcurV x hb)
      · exact Or.inr hb
  have hauxGen : ∀ a ∈ st.auxDecls.toList, ∀ x ∈ Decl.vars a, GenRange s.ngen s₁.ngen x :=
    fun a ha x hx => Fresh.genRange hfts (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hx⟩))
  have hauxTs : ∀ a ∈ st.auxDecls.toList, ∀ x ∈ Decl.vars a, x ∉ ts := fun a ha x hx hxt =>
    Fresh.disjoint hfts hxt (List.mem_flatMap.2 ⟨a, ha, hx⟩)
  have haccCur : ∀ d ∈ acc, ∀ x ∈ Decl.vars d, x ∉ Decl.vars cur := fun d hd' x hx =>
    h.accVars d hd' cur hcurDrop x hx
  have hXc'
      : ∀ x,
        (∃ c₀, (DeclValue.code c' : DeclValue .impure) = .code c₀ ∧ x ∈ Code.binders c₀)
          → x ∈ Decl.vars cur ∨ x ∈ ts := by
    rintro x ⟨c₀, hc₀, hb⟩
    cases hc₀
    rcases List.mem_append.1 (hperm.mem_iff.1 hb) with hb | hb
    · exact Or.inl (hcurV x hb)
    · exact Or.inr hb
  have hsuff
      : ∀ d,
        d ∈ decls.toList.drop (pref ++ [cur]).length
          → d ∈ suff ∧ d ∈ decls.toList := fun d hd' => by
    rw [hd, drop_succ_eq] at hd'
    exact ⟨hd', by rw [hd]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')⟩
  refine ⟨
    h.phase,
    ?_,
    by simp [h.len],
    ?_,
    ?_,
    ?_,
    ?_,
    hl.types hinv.lctxTypes,
    hinv.sigsTypes,
    h.sigNames,
    ⟨g₀, hg₀.trans hfr.ngen, hng⟩,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_
  ⟩
  · rw [zipWith_snoc _ _ h.len, Array.toList_push, Array.toList_append, h.accEq]
    simp
  · refine AlphaEqv.ListRel.append_singleton
      (AlphaEqv.ListRel.imp (fun _ _ => Rel.mono_aux hfr.auxLe) h.rel)
      ⟨_, rfl, by simp only [hv, DeclValue.Box]; exact hbox, ?_, rfl⟩
    exact mid_uniqueBinders hv hwfc.uniqueBinders hts hperm (hvf cur hcur)
  · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hs := hinv.store
    exact ⟨hs.env, hs.sigs, hs.rls, hs.decls, hs.auxOk, hs.cache⟩
  · intro a ha
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_append]
      at ha
    rcases ha with ha | ha
    · obtain ⟨t1, ⟨d, hd', i, hi⟩, t2⟩ := h.auxGood a ha
      exact ⟨t1, ⟨d, List.mem_append_left _ hd', i, hi⟩, t2⟩
    · obtain ⟨-, t1, ⟨i, -, hi⟩, t2⟩ := hinv.aux a ha
      exact ⟨t1, ⟨cur, List.mem_append_right _ (List.mem_singleton_self _), i, hi⟩, t2⟩
  · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_append]
    refine List.nodup_append.2 ⟨h.auxNodup, hinv.nodup, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    obtain ⟨-, ⟨d, hd', i, hi⟩, -⟩ := h.auxGood a ha
    obtain ⟨-, -, ⟨j, -, hj⟩, -⟩ := hinv.aux b hb
    have hdecls : d ∈ decls.toList := by rw [hd]; exact List.mem_append_left _ hd'
    rw [hi, hj] at hxy
    exact name_not_mem_pref hwf hd d hd'
      (boxedConstName_inj (hnames d (Array.mem_def.2 hdecls)).1 hinv.noMacro hxy).1
  · intro d hd'
    obtain ⟨hdm, hdd⟩ := hsuff d hd'
    have hrec := h.records d (by rw [hd]; simp [hdm])
    have hdisj := varsDisjoint_suff hvd hd d hdm
    have hnot : ∀ x ∈ Decl.vars d, x ∉ Code.binders c := fun x hx hb =>
      hdisj x (by simp [Decl.vars, hv, hb]) hx
    refine LCtxRecords.frame hrec (hwf.decls d (Array.mem_def.2 hdd))
      (fun x hx => hfr.lets x (hnot x hx) ((hvf d hdd).not_gen hx))
      hfr.params hfr.funs hl ?_
    intro x hx hX
    rcases hXc' x hX with hb | hb
    · exact hdisj x hb hx
    · exact (hvf d hdd).not_gen hx (Fresh.genRange hts hb)
  · intro d hd'
    obtain ⟨hdm, hdd⟩ := hsuff d hd'
    have hin := h.inLCtx d (by rw [hd]; simp [hdm])
    have hdisj := varsDisjoint_suff hvd hd d hdm
    have hnot : ∀ x ∈ Decl.vars d, x ∉ Code.binders c := fun x hx hb =>
      hdisj x (by simp [Decl.vars, hv, hb]) hx
    refine Decl.InLCtx.frame hin
      (fun x hx => hfr.lets x (hnot x hx) ((hvf d hdd).not_gen hx))
      hfr.params
      (fun x hx => hfr.funsEq x (hnot x hx))
      hl ?_
    intro x hx hX
    rcases hXc' x hX with hb | hb
    · exact hdisj x hb hx
    · exact (hvf d hdd).not_gen hx (Fresh.genRange hts hb)
  · intro a ha
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_append]
      at ha
    rcases ha with ha | ha
    · exact (h.auxFresh a ha).mono hfr.ngen
    · exact hinv.auxFresh a ha
  · intro d hd'
    rcases List.mem_append.1 hd' with hd' | hd'
    · exact (h.outsFresh d hd').mono hfr.ngen
    · simp only [List.mem_singleton] at hd'
      subst hd'
      have hsub := (ElimDeadSpec.Code.ed_elimDead c' fun _ => false).binders
      intro x hx
      simp only [Decl.vars, ElimDeadSpec.Decl.elimDeadVars, DeclValue.mapCode, Decl.paramIds,
          List.mem_append]
        at hx
      rcases hx with hx | hx
      · exact (hvf cur hcur).mono hfr.ngen x (by simp [Decl.vars, Decl.paramIds, hx])
      · rcases List.mem_append.1 (hperm.mem_iff.1 (hsub.subset hx)) with hb | hb
        · exact (hvf cur hcur).mono hfr.ngen x (hcurV x hb)
        · exact GenRange.vfresh (Fresh.genRange hts hb)
  · intro d hd'
    rcases Array.mem_push.1 hd' with hd' | rfl
    · rcases Array.mem_append.1 hd' with hd' | hd'
      · have hnot : ∀ x ∈ Decl.vars d, x ∉ Code.binders c := fun x hx hb =>
          haccCur d hd' x hx (hcurV x hb)
        refine Decl.InLCtx.frame (h.accIn d hd')
          (fun x hx => hfr.lets x (hnot x hx) ((h.accFresh hd').not_gen hx))
          hfr.params
          (fun x hx => hfr.funsEq x (hnot x hx))
          hl
          fun x hx hX => ?_
        rcases hXc' x hX with hb | hb
        · exact haccCur d hd' x hx hb
        · exact (h.accFresh hd').not_gen hx (Fresh.genRange hts hb)
      · have hd'' := Array.mem_def.1 hd'
        refine Decl.InLCtx.congr (hnewsIn d hd'') fun x hx => ?_
        have hX : ¬ ∃ c₀,
            (DeclValue.code c' : DeclValue .impure) = .code c₀ ∧ x ∈ Code.binders c₀ := fun hX => by
          rcases hXc' x hX with hb | hb
          · exact (hvf cur hcur).not_gen hb (hauxGen d hd'' x hx)
          · exact hauxTs d hd'' x hx hb
        exact ⟨hl.lets x hX, hl.funs x hX, hl.params x hX⟩
    · exact hin₂
  · rw [Array.toList_push, Array.toList_append, List.map_append, List.map_singleton,
      List.map_append]
    refine List.pairwise_append.2
      ⟨List.pairwise_append.2 ⟨h.accDisj, hinv.auxDisj, ?_⟩, List.pairwise_singleton _ _, ?_⟩
    · intro xs hxs ys hys x hx hy
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hxs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hys
      exact (h.accFresh (Array.mem_def.2 hd')).not_gen hx (hauxGen a ha x hy)
    · intro xs hxs ys hys x hx hy
      rw [List.mem_singleton] at hys
      subst hys
      rcases List.mem_append.1 hxs with hxs | hxs
      · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hxs
        rcases hout x hy with hb | hb
        · exact haccCur d (Array.mem_def.2 hd') x hx hb
        · exact (h.accFresh (Array.mem_def.2 hd')).not_gen hx (Fresh.genRange hts hb)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hxs
        rcases hout x hy with hb | hb
        · exact (hvf cur hcur).not_gen hb (hauxGen a ha x hx)
        · exact hauxTs a ha x hx hb
  · intro d hd' d' hd'' x hx
    obtain ⟨hdm, hdd⟩ := hsuff d' hd''
    rcases Array.mem_push.1 hd' with hd' | rfl
    · rcases Array.mem_append.1 hd' with hd' | hd'
      · exact h.accVars d hd' d' (mem_drop_succ hd hd'') x hx
      · exact fun hx' => (hvf d' hdd).not_gen hx' (hauxGen d (Array.mem_def.1 hd') x hx)
    · rcases hout x hx with hb | hb
      · exact varsDisjoint_suff hvd hd d' hdm x hb
      · exact fun hx' => (hvf d' hdd).not_gen hx' (Fresh.genRange hts hb)
  · intro hlf
    refine LetsFresh.of_eq (h.letsFresh hlf) hfr.ngen ?_
    rintro _ ⟨i, hi, rfl⟩
    have hV : (⟨.num s₁.ngen.namePrefix i⟩ : FVarId) ∉ Decl.vars cur := fun hm =>
      (hvf cur hcur) _ hm i (Nat.le_trans hfr.ngen.2 hi) (by rw [hfr.ngen.1])
    rw [hl.lets _ fun hX => ?_, hfr.lets _ (fun hb => hV (hcurV _ hb)) (not_genRange_of_le hi)]
    rcases hXc' _ hX with hb | hb
    · exact hV hb
    · exact not_genRange_of_le hi (Fresh.genRange hts hb)

theorem RunInv.inv_start
    (h : RunInv G decls pref auxs outs acc cc s)
    {ctx : Ctx} (hm : ctx.currDecl.hasMacroScopes = false)
    : Inv G auxs.flatten ctx {} s := by
  have hs := h.store
  have he : auxs.flatten ++ ({} : State).auxDecls.toList = auxs.flatten := by simp
  refine ⟨
    ?_,
    h.lctxTypes,
    h.sigsTypes,
    h.sigNames,
    (fun _ h => by cases h),
    List.nodup_nil,
    hm,
    fun f hf => ?_,
    (fun _ h => by cases h),
    List.Pairwise.nil
  ⟩
  · grind
  · rw [hs.sigs]
    refine saveSigs_frame _ _ _ fun a ha hn => hf ?_
    obtain ⟨-, ⟨d, -, i, hi⟩, -⟩ := h.auxGood a ha
    exact Or.inr ⟨d.name, i, hn ▸ hi⟩

/-- The postcondition of the pass from the invariant at the end of the loop. -/
theorem RunInv.finish
    {env : Environment} {sigs : Std.HashMap Name (Signature .impure)}
    {rls : Std.HashMap Name ResultLayout}
    {impureDecls : Std.HashMap Name (Decl .impure)} {cache : List (AuxDeclCacheKey × Name)}
    {ngen : NameGenerator} {lctx : LCtx}
    (h : RunInv ⟨env, sigs, rls, impureDecls, cache, decls, ngen, lctx⟩ decls decls.toList auxs outs acc
      cc s)
    (hwf : Decls.WF decls) (hnames : BoxingNamesFree decls)
    : AddBoxedPost acc s
      (fun r _ s' =>
        ∃ auxs outs boxeds,
          Shape env (BoxedRequired env (mkSigs sigs rls)) sigs rls cache decls auxs outs boxeds r
            ∧ NamesFresh decls auxs boxeds ∧ (∀ d ∈ r, Decl.JpsInLCtx s'.lctx d)
            ∧ CacheExtended cache s'.auxDeclCache auxs
            ∧ Saved sigs impureDecls (auxs.flatten ++ boxeds) s' ∧ s'.env = env
            ∧ s'.resultLayouts = rls
            ∧ (∀ d ∈ r, NGenFresh s'.ngen d) ∧ VarsDisjoint r
            ∧ (LetsFresh ngen lctx → ∀ d ∈ r, Decl.InLCtx s'.lctx d))
      cc := by
  intro boxeds s' hrel hng henv hsig hrl hdecl hcache hfd hbf hbl
  have hst := h.store
  have hinput : ∀ d ∈ decls.toList, d.name.hasMacroScopes = false ∧ ¬ BoxingNameForm d.name :=
    fun d hd => ⟨(hnames d (Array.mem_def.2 hd)).1, (hnames d (Array.mem_def.2 hd)).2.1⟩
  have hauxForm
      : ∀ a ∈ auxs.flatten, ∃ d ∈ decls.toList,
        d.name.hasMacroScopes = false
          ∧ ∃ i, a.name = d.name ++ (`_boxed_const).appendIndexAfter i := by
    intro a ha
    obtain ⟨-, ⟨d, hd, i, hi⟩, -⟩ := h.auxGood a ha
    exact ⟨d, hd, (hinput d hd).1, i, hi⟩
  have houtNames := listRel_names h.rel
  have hacc_names : (acc.toList.map (·.name)).Nodup := by
    rw [h.accEq]
    refine ((perm_pre h.len).map _).nodup_iff.2 ?_
    rw [List.map_append, houtNames]
    refine List.nodup_append.2 ⟨h.auxNodup, hwf.namesNodup, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    obtain ⟨d', -, -, i, hi⟩ := hauxForm a ha
    exact (hinput d hd).2 (Or.inr ⟨d'.name, i, hxy ▸ hi⟩)
  have hboxNames := listRel_boxed_names hrel
  have hnew : ∀ n ∈ newNames auxs boxeds, BoxingNameForm n := by
    intro n hn
    simp only [newNames, List.map_append, List.mem_append] at hn
    rcases hn with hn | hn
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      obtain ⟨d, -, -, i, hi⟩ := hauxForm a ha
      exact Or.inr ⟨d.name, i, hi⟩
    · rw [hboxNames] at hn
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hn
      exact Or.inl ⟨y.name, rfl⟩
  refine ⟨auxs, outs, boxeds, ?_, ?_, ?_, ?_, ?_, henv.trans hst.env, hrl.trans hst.rls, ?_, ?_, ?_⟩
  · refine ⟨CachedBoxConst s'.auxDeclCache, ?_, h.len, ?_, ?_, ?_, ?_⟩
    · rw [hcache]; exact h.rel
    · intro as has d hd
      obtain ⟨-, -, v, t₁, t₂, hv, hb, hte, hsc, hkn, hct⟩ :=
        h.auxGood d (List.mem_flatten.2 ⟨as, has, hd⟩)
      exact ⟨v, t₁, t₂, hv, hb.boxConstDecl, hte, hsc, hkn, hct⟩
    · intro a v t₁ t₂ hav
      rw [hcache] at hav
      exact aux_cases hst a v t₁ t₂ hav
    · have he : s.env = env := hst.env
      have hr : s.resultLayouts = rls := hst.rls
      rw [← h.accEq, ← he, ← hr]
      exact hrel
    · simp [h.accEq]
  · refine ⟨?_, fun n hn hin => ?_, fun as has d hd c hc hcn => ?_, fun as has d hd => ?_⟩
    · simp only [newNames, List.map_append]
      refine List.nodup_append.2 ⟨h.auxNodup, ?_, ?_⟩
      · rw [hboxNames]
        have :=
          List.Pairwise.map
            (S := fun a b : Name => a ≠ b)
            mkBoxedName
            (fun x y hxy he => hxy (mkBoxedName_inj he))
            (((List.filter_sublist (l := acc.toList)
                (p := fun d : Decl .impure =>
                  RequiresBoxedVersion s.env ⟨d.toSignature, s.resultLayouts[d.name]?⟩)).map
              (fun d : Decl .impure => d.name)).nodup hacc_names)
        rw [List.map_map] at this
        exact this
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        rw [hboxNames] at hy
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        obtain ⟨d, -, hm, i, hi⟩ := hauxForm a ha
        exact boxedConstName_ne_mkBoxedName hm i b.name (hi ▸ hxy)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hin
      exact (hinput d hd).2 (hnew _ hn)
    · exact (h.auxGood d (List.mem_flatten.2 ⟨as, has, hd⟩)).1 c hc (hnew c hcn)
    · obtain ⟨-, ⟨src, hsrc, i, hi⟩, -⟩ := h.auxGood d (List.mem_flatten.2 ⟨as, has, hd⟩)
      exact ⟨src, hsrc, i, hi⟩
  · intro d hd
    simp only [Array.mem_append, List.mem_toArray] at hd
    rcases hd with hd | hd
    · exact (h.accIn d hd).2.mono fun c hc => by
        cases c <;> first | exact trivial | exact ⟨_, by rw [hfd]; exact hc.1, rfl⟩
    · obtain ⟨d₀, -, hbv⟩ := AlphaEqv.ListRel.exists_of_mem_right hrel hd
      obtain ⟨c, hv, hc | ⟨_, _, _, _, rfl⟩⟩ := hbv.body
      · exact (Decl.all_of_code hv).2 (PassProof.BoxedCode.jpsInLCtx hc _)
      · exact (Decl.all_of_code hv).2 trivial
  · rw [hcache]; exact cacheExtended_of hst
  · refine saved_of ?_ ?_
    · rw [hsig, hst.sigs, saveSigs_append]
    · rw [hdecl, hst.decls, saveDecls_append]
  · intro d hd
    simp only [Array.mem_append, List.mem_toArray] at hd
    rcases hd with hd | hd
    · rcases h.acc_mem (Array.mem_def.1 hd) with hd | hd
      · exact (h.auxFresh d hd).mono hng
      · exact (h.outsFresh d hd).mono hng
    · exact hbf d hd
  · unfold VarsDisjoint
    rw [Array.toList_append, List.map_append]
    refine List.pairwise_append.2 ⟨h.accDisj, hbl.disj, ?_⟩
    intro xs hxs ys hys x hx hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hxs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hys
    exact (h.accFresh (Array.mem_def.2 hd)).not_gen hx (hbl.gen b hb x hy)
  · intro hlf d hd
    simp only [Array.mem_append, List.mem_toArray] at hd
    rcases hd with hd | hd
    · refine Decl.InLCtx.congr (h.accIn d hd) fun x hx => ?_
      have hf := hbl.frame x ((h.accFresh hd).not_gen hx)
      exact ⟨hf.1, by rw [hfd], hf.2⟩
    · exact hbl.inLCtx (h.letsFresh hlf) d hd

theorem passSpec : PassSpec := by
  unfold PassSpec
  intro decls hwf hvd hpre hnames htc hextra env sigs rls impureDecls cache ngen lctx
  let G : Glob := ⟨env, sigs, rls, impureDecls, cache, decls, ngen, lctx⟩
  have hmem
      : ∀ {pref suff : List (Decl .impure)} {cur : Decl .impure},
        decls.toList = pref ++ cur :: suff → cur ∈ decls := fun hd =>
    Array.mem_def.2 (by rw [hd]; exact List.mem_append_right _ (List.mem_cons_self ..))
  show ⦃_⦄ run decls ⦃_; _⦄
  unfold run
  vcgen [-Decl.elimDeadVars_spec, runCode_spec' G, elimDeadVars_frame_spec'] invariants
    · fun pref _ (acc : Array (Decl .impure)) cc s =>
        ∃ auxs outs, RunInv G decls pref auxs outs acc cc s
  case vc10 => rename_i cur _ _ _ _ _ _ c _; exact declP cur c
  case vc11 => rename_i cur _ _ _ _ _ _ _ _; exact Decl.vars cur
  case vc12 => rename_i hex _ _; exact (Classical.choose hex).flatten
  case vc13 => rename_i cur _ _ _ _ _ _ _ _; exact cur.params
  case vc1 =>
    rename_i hphase henv hsigs hrls hdecls hcache hng hlc hP hl hst hsn
    exact ⟨[], [], runInv_init hphase henv hsigs hrls hdecls hcache hng hlc hP hl hst hsn⟩
  case vc2 =>
    obtain ⟨_, _, h⟩ := ‹∃ auxs outs, RunInv G decls decls.toList auxs outs _ _ _›
    exact h.finish hwf hnames
  case vc4 =>
    rename_i hsigs _ _ _ _ _ hP _ _ _ _ _ _ hd _ _ _ _ _ hv
    have hcur := hmem hd
    refine static_of hv (Array.mem_def.1 hcur) (hwf.decls _ hcur) (hpre _ hcur)
      (fun f hf => (hnames _ hcur).2.2 _ hv f hf)
      ?_ (htc _ hcur) (hextra _ hcur)
    have := (hP _ hcur).2.1
    rwa [hsigs] at this
  case vc3 =>
    rename_i hv x hxm
    simp only [declP, Decl.paramIds, List.mem_append, List.mem_map] at hxm
    simp only [Decl.vars, Decl.paramIds, hv, List.mem_append, List.mem_map]
    rcases hxm with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr (Code.jpParams_binders _ p hp)
    · exact Or.inr (Code.letValuesParams_binders _ p hp)
  case vc5 =>
    rename_i hrls _ _ _ _ hP _ _ _ _ _ _ hd _ _ _ hex _ hv
    have hcur := hmem hd
    have hR := Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨g₀, hg₀, hng⟩ := hR.fresh
    have hrec := hR.records _ (by rw [hd, List.drop_left]; exact List.mem_cons_self ..)
    have hin := hR.inLCtx _ (by rw [hd, List.drop_left]; exact List.mem_cons_self ..)
    have hinv : Inv G (Classical.choose hex).flatten s {} _ := hR.inv_start (hnames _ hcur).1
    have hrlk := (hP _ hcur).2.2.2.2
    simp only [ResultLayoutKnown, hv, hrls] at hrlk
    refine pre_of hv (hwf.decls _ hcur) hrec hin (hng _ hcur) hg₀ hR.phase hinv (hextra _ hcur).1
      (fun hg => ?_) hrlk
    have := hg _ hcur
    simpa only [Decl.ExpectsKnown, hv] using this
  case vc6 => simpa [Decl.All] using ‹Code.TypesClosed _›
  case vc7 =>
    rename_i hd _ _ s₀ hex c hv _ s₁ _ hfresh _ _ _ _ _
    have hcur := hmem hd
    have hR := Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨g₀, hg₀, hng⟩ := hR.fresh
    obtain ⟨ts, hts, hperm⟩ := hfresh
    exact mid_uniqueBinders hv (hwf.decls _ hcur).uniqueBinders hts.fresh hperm
      (NGFresh.mono (hng _ hcur) hg₀)
  case vc8 =>
    rename_i cur _ hd _ _ s₀ hex c hv _ s₁ _ _ _ hfr _ hink _
    have hcur := hmem hd
    have hR := Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨g₀, hg₀, hng⟩ := hR.fresh
    have hin := hR.inLCtx _ (by rw [hd, List.drop_left]; exact List.mem_cons_self ..)
    refine ⟨fun p hp => ?_, hink⟩
    have hpP : p.fvarId ∈ Decl.paramIds cur := List.mem_map_of_mem hp
    have hnb : p.fvarId ∉ Code.binders c := fun hb => by
      have hu := (hwf.decls _ hcur).uniqueBinders
      simp only [Decl.UniqueBinders, hv] at hu
      exact (List.nodup_append.1 hu).2.2 _ hpP _ hb rfl
    rw [hfr.params,
      hfr.lets _ hnb ((NGFresh.mono (hng _ hcur) hg₀).not_gen (by simp [Decl.vars, hpP]))]
    exact hin.1 p hp
  case vc9 =>
    rename_i hd _ _ _ hex _ hv _ _ hbox hfresh _ hfr _ _ hinv _ hfr₂ hin₂
    have hR := Classical.choose_spec (Classical.choose_spec hex)
    exact ⟨_, _, runInv_code hR hd hv hwf hvd hnames hbox hfresh hfr hinv hfr₂ hin₂⟩
  case vc14 =>
    rename_i hd _ _ _ hex _ hv
    obtain ⟨_, _, h⟩ := hex
    exact ⟨_, _, runInv_extern h hd hv (hwf.decls _ (hmem hd)) hvd⟩

end Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof

public section

set_option experimental.vcgen true

open Std.WP

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

variable {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}

theorem passSpec : PassSpec := PassProof.passSpec

/--
The facts about a run of the pass from `decls` in the state `s` to `decls'` in the state `s'`, with
the new auxiliary declarations `auxs`, the outputs `outs` of `decls` and the boxed versions
`boxeds`: the output has the shape `Shape`, the new declarations have fresh names, the join points
of the output are in the local context with their parameters, the cache is extended by the new
auxiliary declarations, the new declarations are saved and the environment is kept.
-/
structure RunShape
    (s : CompilerM.State) (decls : Array (Decl .impure)) (auxs : List (List (Decl .impure)))
    (outs boxeds : List (Decl .impure)) (decls' : Array (Decl .impure)) (s' : CompilerM.State)
    : Prop where
  shape
    : Shape s.env (BoxedRequired s.env s.sigs) s.impureSigs s.resultLayouts s.auxDeclCache decls
      auxs outs boxeds decls'
  fresh : NamesFresh decls auxs boxeds
  jps : ∀ d ∈ decls', Decl.JpsInLCtx s'.lctx d
  cache : CacheExtended s.auxDeclCache s'.auxDeclCache auxs
  saved : Saved s.impureSigs s.impureDecls (auxs.flatten ++ boxeds) s'
  env : s'.env = s.env
  resultLayouts : s'.resultLayouts = s.resultLayouts

/-- A successful run of the pass on input that satisfies the preconditions of `PassSpec`. -/
theorem explicitBoxing_run_shape
    (h : Runs decls ctx s decls' s') (hwf : Decls.WF decls) (hvd : VarsDisjoint decls)
    (hpre : ∀ decl ∈ decls, Decl.PreBoxing decl) (hnames : BoxingNamesFree decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hextra : ∀ decl ∈ decls, Decl.ExtraTypesClosed decl) (hphase : ctx.phase = .impure)
    (hs : ∀ decl ∈ decls, Pre decl s) (hl : LCtx.TypesClosed s.lctx)
    (hsig : SigsTypesClosed s.impureSigs)
    (hsn : ∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f)
    : ∃ auxs outs boxeds, RunShape s decls auxs outs boxeds decls' s' := by
  have :=
    CompilerM.triple_iff.1
      (passSpec decls hwf hvd hpre hnames htc hextra s.env s.impureSigs s.resultLayouts
        s.impureDecls s.auxDeclCache s.ngen s.lctx)
      ctx s ⟨hphase, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs, hl, hsig, hsn⟩
  unfold Runs at h
  rw [h] at this
  obtain ⟨auxs, outs, boxeds, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := this
  exact ⟨auxs, outs, boxeds, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/--
After a successful run of the pass on input that satisfies the preconditions of `PassSpec`, the
name generator does not generate the variables of the output: those of the input declarations, which
it did not generate before, and the new ones, which it generated during the run.
-/
theorem explicitBoxing_run_ngenFresh
    (h : Runs decls ctx s decls' s') (hwf : Decls.WF decls) (hvd : VarsDisjoint decls)
    (hpre : ∀ decl ∈ decls, Decl.PreBoxing decl) (hnames : BoxingNamesFree decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hextra : ∀ decl ∈ decls, Decl.ExtraTypesClosed decl) (hphase : ctx.phase = .impure)
    (hs : ∀ decl ∈ decls, Pre decl s) (hl : LCtx.TypesClosed s.lctx)
    (hsig : SigsTypesClosed s.impureSigs)
    (hsn : ∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f)
    : ∀ d ∈ decls', NGenFresh s'.ngen d := by
  have :=
    CompilerM.triple_iff.1
      (passSpec decls hwf hvd hpre hnames htc hextra s.env s.impureSigs s.resultLayouts
        s.impureDecls s.auxDeclCache s.ngen s.lctx)
      ctx s ⟨hphase, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs, hl, hsig, hsn⟩
  unfold Runs at h
  rw [h] at this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h₈, -⟩ := this
  exact h₈

/--
After a successful run of the pass on input that satisfies the preconditions of `PassSpec`,
distinct declarations of the output have disjoint variables. If the name generator did not generate
a variable that the local context recorded as a `let` declaration before the run, then the local
context records the output.
-/
theorem explicitBoxing_run_lctx
    (h : Runs decls ctx s decls' s') (hwf : Decls.WF decls) (hvd : VarsDisjoint decls)
    (hpre : ∀ decl ∈ decls, Decl.PreBoxing decl) (hnames : BoxingNamesFree decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hextra : ∀ decl ∈ decls, Decl.ExtraTypesClosed decl) (hphase : ctx.phase = .impure)
    (hs : ∀ decl ∈ decls, Pre decl s) (hl : LCtx.TypesClosed s.lctx)
    (hsig : SigsTypesClosed s.impureSigs)
    (hsn : ∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f)
    : VarsDisjoint decls' ∧ (LetsFresh s.ngen s.lctx → ∀ d ∈ decls', Decl.InLCtx s'.lctx d) := by
  have :=
    CompilerM.triple_iff.1
      (passSpec decls hwf hvd hpre hnames htc hextra s.env s.impureSigs s.resultLayouts
        s.impureDecls s.auxDeclCache s.ngen s.lctx)
      ctx s ⟨hphase, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs, hl, hsig, hsn⟩
  unfold Runs at h
  rw [h] at this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h₉⟩ := this
  exact h₉

end Lean.Compiler.LCNF.ExplicitBoxingSpec

end
