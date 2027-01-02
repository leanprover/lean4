module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.LCtxErase
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx

/-!
Passes that record their output in the local context: such a pass turns code `c` in a state `s`
into `c'` in `s'` changing only the local context, only at the binders of `c`, so that it records
`c'` (`EOut`); per-declaration passes of this kind (`perDecl_array_lctx`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.Sem

theorem Code.InLCtx.frame
    {X : FVarId → Prop} {l l' : LCtx} (h : LCtxFrame X l l')
    {c : Code .impure} (hB : ∀ x ∈ Code.binders c, ¬ X x) (hl : Code.InLCtx l c)
    : Code.InLCtx l' c :=
  hl.congr c fun x hx => ⟨h.lets x (hB x hx), h.funs x (hB x hx), h.params x (hB x hx)⟩

theorem Alts.InLCtx.frame
    {X : FVarId → Prop} {l l' : LCtx} (h : LCtxFrame X l l')
    {alts : List (Alt .impure)} (hB : ∀ x ∈ Alts.binders alts, ¬ X x) (hl : Alts.InLCtx l alts)
    : Alts.InLCtx l' alts :=
  hl.congr alts fun x hx => ⟨h.lets x (hB x hx), h.funs x (hB x hx), h.params x (hB x hx)⟩

theorem Decl.InLCtx.frame
    {X : FVarId → Prop} {l l' : LCtx} (h : LCtxFrame X l l')
    {d : Decl .impure} (hB : ∀ x ∈ Decl.vars d, ¬ X x) (hl : Decl.InLCtx l d)
    : Decl.InLCtx l' d :=
  hl.congr fun x hx => ⟨h.lets x (hB x hx), h.funs x (hB x hx), h.params x (hB x hx)⟩

/--
The facts that a pass that records its output in the local context needs of its input `c` in `s`.
-/
structure EPre (c : Code .impure) (s : CompilerM.State) : Prop where
  inl : Code.InLCtx s.lctx c
  nodup : (Code.binders c).Nodup
  types : Code.TypesClosed c

/--
A pass turning `c` in `s` into `c'` in `s'`: only the local context changes, only at the
binders of `c`, and it records `c'`.
-/
def EOut (c c' : Code .impure) (s s' : CompilerM.State) : Prop :=
  ∃ l, s' = { s with lctx := l } ∧ LCtxFrame (· ∈ Code.binders c) s.lctx l ∧ Code.InLCtx l c'

theorem EPre.let_k
    {decl : LetDecl .impure} {k : Code .impure} {s : CompilerM.State} (h : EPre (.let decl k) s)
    : EPre k s := by
  have hi := h.inl
  have hn := h.nodup
  have ht := h.types
  simp only [Code.binders, Code.TypesClosed, List.nodup_cons] at hn ht
  exact ⟨hi.2, hn.2, ht.2⟩

theorem EOut.let_keep
    {decl : LetDecl .impure} {k k' : Code .impure} {s s₁ : CompilerM.State}
    (hp : EPre (.let decl k) s) (h : EOut k k' s s₁)
    : EOut (.let decl k) (.let decl k') s s₁ := by
  obtain ⟨l, rfl, hfr, hl⟩ := h
  have hi := hp.inl
  have hn := hp.nodup
  simp only [Code.binders, List.nodup_cons] at hn
  exact ⟨l, rfl, hfr.mono fun x hx => by simp [Code.binders, hx], (hfr.lets _ hn.1).trans hi.1, hl⟩

theorem EOut.let_drop
    {decl : LetDecl .impure} {k k' : Code .impure} {s s₁ : CompilerM.State}
    (h : EOut k k' s s₁) (hk : decl.fvarId ∉ Code.binders k')
    : EOut (.let decl k) k' s { s₁ with lctx := s₁.lctx.eraseLetDecl decl } := by
  obtain ⟨l, rfl, hfr, hl⟩ := h
  refine ⟨
    _,
    rfl,
    (hfr.mono fun x hx => by simp [Code.binders, hx]).trans
      (LCtxFrame.eraseLetDecl _ _ decl (by simp [Code.binders])),
    ?_
  ⟩
  exact Code.InLCtx.frame (LCtxFrame.eraseLetDecl (· = decl.fvarId) l decl rfl)
    (fun x hx he => hk (he ▸ hx))
    hl

/-- The continuation of an instruction without binders. -/
theorem EOut.cont
    {c k k' c' : Code .impure} {s s₁ : CompilerM.State} (hb : Code.binders c = Code.binders k)
    (hin : Code.InLCtx s₁.lctx k' → Code.InLCtx s₁.lctx c') (h : EOut k k' s s₁)
    : EOut c c' s s₁ := by
  obtain ⟨l, rfl, hfr, hl⟩ := h
  exact ⟨l, rfl, by rw [hb]; exact hfr, hin hl⟩

theorem EOut.refl {c : Code .impure} {s : CompilerM.State} (h : EPre c s) : EOut c c s s :=
  ⟨s.lctx, rfl, LCtxFrame.refl _ _, h.inl⟩

/-- The parts of a join point in `EPre`. -/
theorem EPre.jp
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {s : CompilerM.State} (h : EPre (.jp ⟨j, n, ps, t, b⟩ k) s)
    : EPre k s ∧ (∀ p ∈ ps.toList, p.type.hasFVar = false) ∧ j ∉ Code.binders b
      ∧ (∀ x ∈ Code.binders k, x ≠ j ∧ x ∉ ps.toList.map (·.fvarId) ∧ x ∉ Code.binders b)
      ∧ (∀ x ∈ ps.toList.map (·.fvarId), x ≠ j ∧ x ∉ Code.binders b)
      ∧ (∀ k' s₁, EOut k k' s s₁ → EPre b s₁) := by
  have hn := h.nodup
  have ht := h.types
  simp only [Code.TypesClosed] at ht
  simp only [Code.binders] at hn
  rw [List.nodup_append, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨⟨⟨hjP, hP⟩, hB, hPB⟩, hK, hPBK⟩ := hn
  have hdk : ∀ x ∈ Code.binders k, x ≠ j ∧ x ∉ ps.toList.map (·.fvarId) ∧ x ∉ Code.binders b :=
    fun x hx => ⟨
      fun h => hPBK j (List.mem_append_left _ List.mem_cons_self) x hx h.symm,
      fun h => hPBK x (List.mem_append_left _ (List.mem_cons_of_mem _ h)) x hx rfl,
      fun h => hPBK x (List.mem_append_right _ h) x hx rfl
    ⟩
  refine ⟨
    ⟨Code.InLCtx.jpCont h.inl, hK, ht.2.2⟩,
    ht.1.2,
    fun h => hPB j List.mem_cons_self j h rfl,
    hdk,
    fun x hx => ⟨fun h => hjP (h ▸ hx), fun h => hPB x (List.mem_cons_of_mem _ hx) x h rfl⟩,
    fun _ s₁ ⟨l, hs, hfr, _⟩ => ?_
  ⟩
  subst hs
  exact ⟨
    Code.InLCtx.frame hfr (fun x hx hk => (hdk x hk).2.2 hx) (Code.InLCtx.jpBody h.inl),
    hB,
    ht.2.1
  ⟩

theorem EOut.jp_keep
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k k' : Code .impure}
    {s : CompilerM.State} {l₁ l₂ : LCtx} (hp : EPre (.jp ⟨j, n, ps, t, b⟩ k) s)
    (hk : EOut k k' s { s with lctx := l₁ }) (hk' : ∀ x ∈ Code.binders k', x ∈ Code.binders k)
    (hfr : LCtxFrame (fun x => x = j ∨ x ∈ Code.binders b) l₁ l₂) (hb : Code.InLCtx l₂ b')
    (hj : (l₂.funDecls .impure)[j]? = some ⟨j, n, ps, t, b'⟩)
    : EOut (.jp ⟨j, n, ps, t, b⟩ k) (.jp ⟨j, n, ps, t, b'⟩ k') s { s with lctx := l₂ } := by
  obtain ⟨l, hs, hfr₁, hl⟩ := hk
  have hl₁ : l₁ = l := congrArg CompilerM.StateModel.lctx hs
  subst hl₁
  obtain ⟨-, -, -, hdk, hdp, -⟩ := hp.jp
  refine ⟨
    l₂,
    rfl,
    (hfr₁.mono fun x hx => by
        simp only [Code.binders, List.mem_cons, List.mem_append, or_assoc]
        exact .inr (.inr (.inr hx))).trans
      (hfr.mono fun x hx => by
        simp only [Code.binders, List.mem_cons, List.mem_append, or_assoc]
        rcases hx with rfl | hx
        · exact .inl rfl
        · exact .inr (.inr (.inl hx))),
    ?_
  ⟩
  refine Code.inLCtx_jp.2 ⟨hj, fun p hp' => ?_, hb, Code.InLCtx.frame hfr (fun x hx hx' => ?_) hl⟩
  · have hq : p.fvarId ∈ ps.toList.map (·.fvarId) := List.mem_map_of_mem hp'
    have h₁ : ¬(p.fvarId = j ∨ p.fvarId ∈ Code.binders b) := fun h =>
      h.elim (hdp _ hq).1 (hdp _ hq).2
    have h₂ : p.fvarId ∉ Code.binders k := fun h => (hdk _ h).2.1 hq
    rw [hfr.params _ h₁, hfr.lets _ h₁, hfr₁.params _ h₂, hfr₁.lets _ h₂]
    exact Code.InLCtx.jpParam hp.inl p hp'
  · grind

theorem EOut.jp_drop
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k k' : Code .impure}
    {s s₁ : CompilerM.State} (hp : EPre (.jp ⟨j, n, ps, t, b⟩ k) s) (hk : EOut k k' s s₁)
    (hk' : ∀ x ∈ Code.binders k', x ∈ Code.binders k)
    : EOut (.jp ⟨j, n, ps, t, b⟩ k) k' s {
      s₁ with
      lctx := s₁.lctx.eraseFunDecl ⟨j, n, ps, t, b⟩
    } := by
  obtain ⟨l, rfl, hfr₁, hl⟩ := hk
  obtain ⟨-, -, -, hdk, -, -⟩ := hp.jp
  refine ⟨
    _,
    rfl,
    (hfr₁.mono fun x hx => by
        simp only [Code.binders, List.mem_cons, List.mem_append, or_assoc]
        exact .inr (.inr (.inr hx))).trans
      ((LCtxFrame.eraseFunDecl j n ps t b l).mono fun x hx => by
        simp only [Code.binders, List.mem_cons, List.mem_append, or_assoc]
        rcases hx with rfl | hx | hx
        · exact .inl rfl
        · exact .inr (.inl hx)
        · exact .inr (.inr (.inl hx))),
    ?_
  ⟩
  refine Code.InLCtx.frame (LCtxFrame.eraseFunDecl j n ps t b l) (fun x hx hx' => ?_) hl
  have := hdk x (hk' x hx)
  rcases hx' with rfl | hx' | hx'
  · exact this.1 rfl
  · exact this.2.1 hx'
  · exact this.2.2 hx'

theorem Alts.typesClosed_cons (a : Alt .impure) (alts : List (Alt .impure))
    : Alts.TypesClosed (a :: alts) ↔ Code.TypesClosed a.getCode ∧ Alts.TypesClosed alts :=
  Alts.all_cons a alts

/-- `EPre` for the alternatives `alts` of a `cases`. -/
structure EPreA (alts : List (Alt .impure)) (s : CompilerM.State) : Prop where
  inl : Alts.InLCtx s.lctx alts
  nodup : (Alts.binders alts).Nodup
  types : Alts.TypesClosed alts

/-- `EOut` for `cases` alternatives. -/
def EOutA (alts alts' : List (Alt .impure)) (s s' : CompilerM.State) : Prop :=
  ∃ l, s' = { s with lctx := l } ∧ LCtxFrame (· ∈ Alts.binders alts) s.lctx l ∧ Alts.InLCtx l alts'

theorem EPreA.head
    {a : Alt .impure} {alts : List (Alt .impure)} {s : CompilerM.State} (h : EPreA (a :: alts) s)
    : EPre a.getCode s := by
  have hi := (Alts.all_cons ..).1 h.inl
  have hn := h.nodup
  rw [Alts.binders_cons, List.nodup_append] at hn
  exact ⟨hi.1, hn.1, ((Alts.typesClosed_cons _ _).1 h.types).1⟩

theorem EPreA.tail
    {a : Alt .impure} {alts : List (Alt .impure)} {s s₁ : CompilerM.State} {k' : Code .impure}
    (h : EPreA (a :: alts) s) (ho : EOut a.getCode k' s s₁)
    : EPreA alts s₁ := by
  obtain ⟨l, rfl, hfr, -⟩ := ho
  have hi := (Alts.all_cons ..).1 h.inl
  have hn := h.nodup
  rw [Alts.binders_cons, List.nodup_append] at hn
  exact ⟨
    Alts.InLCtx.frame hfr (fun x hx hx' => hn.2.2 x hx' x hx rfl) hi.2,
    hn.2.1,
    ((Alts.typesClosed_cons _ _).1 h.types).2
  ⟩

theorem EOutA.cons
    {a : Alt .impure} {alts as' : List (Alt .impure)} {k' : Code .impure}
    {s s₁ s₂ : CompilerM.State} (h : EPreA (a :: alts) s) (ho : EOut a.getCode k' s s₁)
    (hk' : ∀ x ∈ Code.binders k', x ∈ Code.binders a.getCode) (hos : EOutA alts as' s₁ s₂)
    : EOutA (a :: alts) (Alt.updateCode a k' :: as') s s₂ := by
  obtain ⟨l₁, rfl, hfr₁, hl₁⟩ := ho
  obtain ⟨l₂, rfl, hfr₂, hl₂⟩ := hos
  have hn := h.nodup
  rw [Alts.binders_cons, List.nodup_append] at hn
  refine ⟨
    l₂,
    rfl,
    (hfr₁.mono fun x hx => by simp [hx]).trans (hfr₂.mono fun x hx => by simp [hx]),
    (Alts.all_cons ..).2 ⟨?_, hl₂⟩
  ⟩
  have : (Alt.updateCode a k').getCode = k' := by cases a <;> rfl
  rw [this]
  exact Code.InLCtx.frame hfr₂ (fun x hx hx' => hn.2.2 x (hk' x hx) x hx' rfl) hl₁

/--
Summary of running a per-declaration pass over `ds`, producing `ds'` while transitioning from
state `s` to `s'`.
-/
structure PerDeclOut
    (SRel : CompilerM.State → CompilerM.State → Prop)
    (Rel : Decl .impure → Decl .impure → NameGenerator → NameGenerator → Prop)
    (ds ds' : List (Decl .impure)) (s s' : CompilerM.State) : Prop where
  srel : SRel s s'
  ngle : NGLe s.ngen s'.ngen
  fr : LCtxFrame (fun x => (∃ d ∈ ds, x ∈ Decl.vars d) ∨ GenRange s.ngen s'.ngen x) s.lctx s'.lctx
  rel : AlphaEqv.ListRel (fun d d' => Rel d d' s.ngen s'.ngen) ds ds'
  inl : ∀ d' ∈ ds', Decl.InLCtx s'.lctx d'
  disj : (ds'.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys

/--
General local-context lifting for a per-declaration `mapM` pass over a list of declarations:
threads a state invariant `SPre`, a reflexive-transitive state relation `SRel`, a per-declaration
precondition `DPre`, and a generator-monotone input/output relation `Rel` across the list,
maintaining `Decl.InLCtx`, the combined `LCtxFrame`, and pairwise variable disjointness.
-/
theorem perDecl_list_lctx_gen
    (f : Decl .impure → CompilerM (Decl .impure))
    (E : Exception → Prop)
    (SPre : CompilerM.State → Prop)
    (DPre : Decl .impure → CompilerM.State → Prop)
    (SRel : CompilerM.State → CompilerM.State → Prop)
    (Rel : Decl .impure → Decl .impure → NameGenerator → NameGenerator → Prop)
    (PDisj : Decl .impure → Decl .impure → Prop)
    (hsrefl : ∀ s, SRel s s)
    (hstrans : ∀ s₁ s₂ s₃, SRel s₁ s₂ → SRel s₂ s₃ → SRel s₁ s₃)
    (hrel_mono : ∀ d d' g₁ g₂ G₁ G₂,
      Rel d d' g₁ g₂ → NGLe G₁ g₁ → NGLe g₂ G₂ → Rel d d' G₁ G₂)
    (hstep_pre : ∀ d d' d₂ s s₁,
      PDisj d d₂ → DPre d₂ s → SRel s s₁ → NGLe s.ngen s₁.ngen
        → LCtxFrame (fun x => x ∈ Decl.vars d ∨ GenRange s.ngen s₁.ngen x) s.lctx s₁.lctx
        → Rel d d' s.ngen s₁.ngen → DPre d₂ s₁)
    (havoid : ∀ (d d' : Decl .impure) (ds : List (Decl .impure)) (s s₁ s₂ : CompilerM.State),
      (∀ d₂ ∈ ds, PDisj d d₂) → DPre d s → (∀ d₂ ∈ ds, DPre d₂ s)
        → SRel s s₁ → SRel s₁ s₂ → NGLe s.ngen s₁.ngen → NGLe s₁.ngen s₂.ngen
        → Rel d d' s.ngen s₁.ngen
        → ∀ x ∈ Decl.vars d', ¬((∃ d₂ ∈ ds, x ∈ Decl.vars d₂) ∨ GenRange s₁.ngen s₂.ngen x))
    (hdisj_step : ∀ (d d' d₂ d₂' : Decl .impure) (s s₁ s₂ : CompilerM.State),
      PDisj d d₂ → DPre d s → DPre d₂ s → NGLe s.ngen s₁.ngen → NGLe s₁.ngen s₂.ngen
        → Rel d d' s.ngen s₁.ngen → Rel d₂ d₂' s₁.ngen s₂.ngen
        → ∀ x ∈ Decl.vars d', x ∉ Decl.vars d₂')
    : ∀ ds : List (Decl .impure),
      (∀ d ∈ ds, ∀ post : Decl .impure → CompilerM.Assn,
          ⦃fun c s =>
            SPre s ∧ DPre d s
              ∧ ∀ d' s',
                SPre s' → SRel s s' → NGLe s.ngen s'.ngen
                  → LCtxFrame (fun x => x ∈ Decl.vars d ∨ GenRange s.ngen s'.ngen x) s.lctx s'.lctx
                  → Rel d d' s.ngen s'.ngen → Decl.InLCtx s'.lctx d' → post d' c s'⦄
          f d
          ⦃post; E⦄)
        → ds.Pairwise PDisj
        → ∀ post : List (Decl .impure) → CompilerM.Assn,
          ⦃fun c s =>
            SPre s ∧ (∀ d ∈ ds, DPre d s)
              ∧ ∀ ds' s', PerDeclOut SRel Rel ds ds' s s' → post ds' c s'⦄
          ds.mapM (fun decl => do checkSystem "LCNF compiler"; f decl)
          ⦃post; E⦄
  | [], _, _, post => by
    rw [List.mapM_nil]
    vcgen
    rename_i h
    exact h [] _ ⟨hsrefl _, NGLe.refl _, LCtxFrame.refl _ _, trivial, nofun, List.Pairwise.nil⟩
  | d :: ds, hf, hdisj, post => by
    rw [List.pairwise_cons] at hdisj
    have hd := hf d (by simp)
    have hrest :=
      perDecl_list_lctx_gen f E SPre DPre SRel Rel PDisj hsrefl hstrans hrel_mono hstep_pre havoid
        hdisj_step ds (fun d' hd' => hf d' (by simp [hd'])) hdisj.2
    clear hf
    rw [List.mapM_cons]
    vcgen
    · assumption
    · rename_i hp _; exact hp d (by simp)
    · assumption
    · rename_i _ hp _ d' s₁ _ hs₁ hng₁ hfr₁ hr₁ _ d₂ hd₂
      exact hstep_pre d d' d₂ _ s₁ (hdisj.1 d₂ hd₂) (hp d₂ (by simp [hd₂])) hs₁ hng₁ hfr₁ hr₁
    · rename_i _ hp hpost d' s₁ _ hs₁ hng₁ hfr₁ hr₁ hin₁ ds' s₂ hos
      refine hpost (d' :: ds') s₂ ⟨
        hstrans _ _ _ hs₁ hos.srel,
        hng₁.trans hos.ngle,
        hfr₁.trans' hos.fr
          (fun x hx => hx.imp (fun h => ⟨d, by simp, h⟩) (fun h => GenRange.of_le (NGLe.refl _) hos.ngle.2 h))
          (fun x hx => hx.imp (fun ⟨d₂, hd₂, h⟩ => ⟨d₂, by simp [hd₂], h⟩)
            (fun h => GenRange.of_le hng₁ (Nat.le_refl _) h)),
        ⟨
          hrel_mono _ _ _ _ _ _ hr₁ (NGLe.refl _) hos.ngle,
          AlphaEqv.ListRel.imp (fun _ _ hab => hrel_mono _ _ _ _ _ _ hab hng₁ (NGLe.refl _)) hos.rel
        ⟩,
        fun d₂ hd₂ => ?_,
        ?_
      ⟩
      · rcases List.mem_cons.1 hd₂ with rfl | hd₂
        · exact Decl.InLCtx.frame hos.fr
            (havoid d d₂ ds _ s₁ s₂ hdisj.1 (hp d (by simp))
              (fun d₃ hd₃ => hp d₃ (by simp [hd₃])) hs₁ hos.srel hng₁ hos.ngle hr₁)
            hin₁
        · exact hos.inl d₂ hd₂
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun ys hys x hx hy => ?_, hos.disj⟩
        obtain ⟨d₂', hd₂', rfl⟩ := List.mem_map.1 hys
        obtain ⟨d₂, hd₂, hr₂⟩ := AlphaEqv.ListRel.exists_of_mem_right hos.rel hd₂'
        exact hdisj_step d d' d₂ d₂' _ s₁ s₂ (hdisj.1 d₂ hd₂) (hp d (by simp))
          (hp d₂ (by simp [hd₂])) hng₁ hos.ngle hr₁ hr₂ x hx hy

/--
A per-declaration step `f` computing `g` that only changes the local context, only at the variables
of its input, and records its output.
-/
abbrev DeclLCtxSpec
    (f : Decl .impure → CompilerM (Decl .impure)) (g : Decl .impure → Decl .impure)
    (d : Decl .impure)
    : Prop :=
  ∀ post : Decl .impure → CompilerM.Assn,
    ⦃fun ctx s =>
      Decl.InLCtx s.lctx d
        ∧ ∀ l,
          LCtxFrame (· ∈ Decl.vars d) s.lctx l → Decl.InLCtx l (g d)
            → post (g d) ctx { s with lctx := l }⦄
    f d
    ⦃post⦄

private theorem listRel_eq_map {α β : Type} (g : α → β)
    : ∀ {xs : List α} {ys : List β}, AlphaEqv.ListRel (fun a b => b = g a) xs ys → ys = xs.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => by simp [h, listRel_eq_map g hs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem perDecl_list_lctx
    (f : Decl .impure → CompilerM (Decl .impure))
    (g : Decl .impure → Decl .impure) (hg : ∀ d x, x ∈ Decl.vars (g d) → x ∈ Decl.vars d)
    (ds : List (Decl .impure))
    (hf : ∀ d ∈ ds, DeclLCtxSpec f g d)
    (hdisj : (ds.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys)
    (post : List (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      (∀ d ∈ ds, Decl.InLCtx s.lctx d)
        ∧ ∀ l,
          LCtxFrame (fun x => ∃ d ∈ ds, x ∈ Decl.vars d) s.lctx l
            → (∀ d ∈ ds, Decl.InLCtx l (g d))
            → post (ds.map g) c { s with lctx := l }⦄
      ds.mapM (fun decl => do checkSystem "LCNF compiler"; f decl)
      ⦃post⦄ := by
  have hgen :=
    perDecl_list_lctx_gen f ⊥ (fun _ => True) (fun d s => Decl.InLCtx s.lctx d)
      (fun s s' => s' = { s with lctx := s'.lctx })
      (fun d d' _ _ => d' = g d)
      (fun d₁ d₂ => ∀ x ∈ Decl.vars d₁, x ∉ Decl.vars d₂)
      (fun _ => rfl) (fun _ _ _ h₁ h₂ => by rw [h₂, h₁])
      (fun _ _ _ _ _ _ h _ _ => h)
      (fun d _ d₂ s s₁ hd hpre hs₁ _ hfr _ =>
        Decl.InLCtx.frame hfr
          (fun x hx h => h.elim (fun h' => hd x h' hx) (by rw [hs₁]; exact GenRange.irrefl _ _))
          hpre)
      (fun d d' ds _ s₁ s₂ hd _ _ _ hs₂ _ _ hr x hx h => by
        subst hr
        rcases h with ⟨d₂, hd₂, hx₂⟩ | hgr
        · exact hd d₂ hd₂ x (hg d x hx) hx₂
        · rw [hs₂] at hgr; exact GenRange.irrefl _ _ hgr)
      (fun d d' d₂ d₂' _ _ _ hd _ _ _ _ hr₁ hr₂ x hx hy => by
        subst hr₁ hr₂; exact hd x (hg d x hx) (hg d₂ x hy))
      ds
      (fun d hd post' => ⟨fun c s ⟨_, hin, hpost⟩ =>
        (hf d hd post').le_wp c s ⟨hin, fun l hfr h' =>
          hpost (g d) { s with lctx := l } trivial rfl (NGLe.refl _)
            (hfr.mono fun _ h => .inl h) rfl h'⟩⟩)
      (List.pairwise_map.1 hdisj) post
  refine ⟨fun c s ⟨hin, hpost⟩ => hgen.le_wp c s ⟨trivial, hin, fun ds' s' ho => ?_⟩⟩
  have hmap := listRel_eq_map g ho.rel
  subst hmap
  rw [ho.srel]
  refine hpost s'.lctx (ho.fr.mono fun x hx => ?_) fun d hd => ho.inl (g d) (List.mem_map_of_mem hd)
  rcases hx with hx | hgr
  · exact hx
  · rw [ho.srel] at hgr; exact (GenRange.irrefl _ _ hgr).elim

/-- `perDecl_list_lctx` for the arrays of a pass made with `Pass.mkPerDeclaration`. -/
theorem perDecl_array_lctx
    (f : Decl .impure → CompilerM (Decl .impure))
    (g : Decl .impure → Decl .impure) (hg : ∀ d x, x ∈ Decl.vars (g d) → x ∈ Decl.vars d)
    (decls : Array (Decl .impure)) (hf : ∀ d ∈ decls, DeclLCtxSpec f g d)
    (hvars : (decls.toList.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys)
    (s : CompilerM.State) (hl : ∀ d ∈ decls, Decl.InLCtx s.lctx d)
    : ⦃fun _ s₀ => s₀ = s⦄
      decls.mapM (fun decl => do checkSystem "LCNF compiler"; f decl)
      ⦃fun r _ s'' =>
        s'' = { s with lctx := s''.lctx }
          ∧ LCtxFrame (fun x => ∃ d ∈ decls, x ∈ Decl.vars d) s.lctx s''.lctx
          ∧ ∀ d' ∈ r, Decl.InLCtx s''.lctx d'⦄ := by
  have :=
    perDecl_list_lctx f g hg decls.toList
      (fun d hd => hf d (Array.mem_toList_iff.1 hd))
      hvars
      (fun ds _ s'' =>
        s'' = { s with lctx := s''.lctx }
          ∧ LCtxFrame (fun x => ∃ d ∈ decls, x ∈ Decl.vars d) s.lctx s''.lctx
          ∧ ∀ d' ∈ ds.toArray, Decl.InLCtx s''.lctx d')
  rw [Array.mapM_eq_mapM_toList]
  vcgen
  · rename_i d hd; exact hl d (Array.mem_toList_iff.1 hd)
  · grind
  · grind

end Lean.Compiler.LCNF.Sem
