module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LCtxDecl
import all Lean.Compiler.LCNF.Basic
import all Init.Meta.Defs

/-!
`S` relates its input to its output by `Code.RRDead`: `S.go` only turns allocations into `reuse`s of
its token, and `S x` inserts a `reset x` in front of them, which is dead when `x` is not read by its
input (`S_dead`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec ResetReuseProof

/-! ## Join points in the local context -/

mutual

theorem Code.jps_sublist : ∀ c : Code .impure, (Code.jps c).Sublist (Code.binders c)
  | .let _ k => (Code.jps_sublist k).cons _
  | .letValues ps _ _ k _ =>
    (Code.jps_sublist k).trans (List.sublist_append_right _ _)
  | .jp ⟨_, _, ps, _, b⟩ k => by
    simp only [Code.jps, Code.binders, List.cons_append, List.append_assoc]
    exact ((Code.jps_sublist b).append (Code.jps_sublist k)).trans (List.sublist_append_right _ _)
      |>.cons_cons _
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.jps_sublist alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.jps_sublist k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => List.nil_sublist _

theorem Alts.jps_sublist : ∀ alts : List (Alt .impure), (Alts.jps alts).Sublist (Alts.binders alts)
  | [] => List.nil_sublist _
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    (Code.jps_sublist k).append (Alts.jps_sublist alts)

end

def FAgree (B : List FVarId) (l l' : LCtx) : Prop :=
  ∀ j ∈ B, (l'.funDecls .impure)[j]? = (l.funDecls .impure)[j]?

theorem _root_.Lean.Compiler.LCNF.Sem.LCtxFrame.agree
    {B : VarSet} {l l' : LCtx} (h : LCtxFrame B l l') {C : List FVarId} (hC : ∀ j ∈ C, ¬ B j)
    : FAgree C l l' := fun j hj =>
  h.funs j (hC j hj)

mutual

theorem Code.JpsIn.congr {l l' : LCtx}
    : ∀ c : Code .impure, FAgree (Code.jps c) l l' → Code.JpsIn l c → Code.JpsIn l' c
  | .let _ k, h, hj
  | .oset _ _ _ k _, h, hj
  | .uset _ _ _ k _, h, hj
  | .sset _ _ _ _ _ k _, h, hj
  | .setTag _ _ k _, h, hj
  | .inc _ _ _ _ k _, h, hj
  | .dec _ _ _ _ _ k _, h, hj
  | .del _ k _, h, hj
  | .letValues _ _ _ k _, h, hj =>
    ⟨trivial, Code.JpsIn.congr k h hj.2⟩
  | .jp ⟨j, _, _, _, b⟩ k, h, hj => ⟨
    (h j (by simp [Code.jps])).trans hj.1,
    Code.JpsIn.congr b (fun i hi => h i (by simp [Code.jps, hi])) hj.2.1,
    Code.JpsIn.congr k (fun i hi => h i (by simp [Code.jps, hi])) hj.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h, hj =>
    ⟨trivial, Alts.JpsIn.congr alts h hj.2⟩
  | .jmp .., _, _
  | .return .., _, _
  | .returnValues .., _, _
  | .unreach .., _, _
  | .fun .., _, _ =>
    trivial

theorem Alts.JpsIn.congr {l l' : LCtx}
    : ∀ alts : List (Alt .impure),
      FAgree (Alts.jps alts) l l' → Alts.JpsIn l alts → Alts.JpsIn l' alts
  | [], _, _ => trivial
  | .ctorAlt _ k _ :: alts, h, hj
  | .default k :: alts, h, hj
  | .alt _ _ k _ :: alts, h, hj => ⟨
    Code.JpsIn.congr k (fun i hi => h i (by simp [Alts.jps, hi])) hj.1,
    Alts.JpsIn.congr alts (fun i hi => h i (by simp [Alts.jps, hi])) hj.2
  ⟩

end

theorem Code.InLCtx.jpsIn {l : LCtx} {c : Code .impure} (h : Code.InLCtx l c) : Code.JpsIn l c :=
  h.mono fun c h => by cases c <;> first | exact h.1 | exact trivial

/-! ## Alternatives -/

theorem not_readIn_of
    {JL : FVarId → FVarId → Prop} {c : Code .impure} {w : FVarId}
    (hf : ¬ Code.fv c w) (hJ : ∀ j, ¬ JL j w)
    : ¬ Code.ReadIn JL c w := fun hr => by
  rcases Code.ReadIn.fv_or c w hr with h | ⟨j, -, h⟩
  · exact hf h
  · exact hJ j h

/-! ## `S` -/

/--
`S.go` only turns allocations into `reuse`s of `w`, which is not read afterwards if the join
points do not read it.
-/
def SGoRel (T : VarSet) (w : FVarId) (k k' : Code .impure) : Prop :=
  ∀ JL, (∀ j, ¬ JL j w) → Code.RRDeadCore false (fun _ => False) T JL (· = w) k k'

theorem Alts.rrx_of_forall₂_core
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet}
    {P : Code .impure → Code .impure → Prop}
    (hP : ∀ k k', P k k' → Code.RRDeadCore b X T JL W k k')
    : ∀ {alts alts' : List (Alt .impure)},
      AlphaEqv.ListRel (AltX P) alts alts' → Alts.RRDeadCore b X T JL W alts alts'
  | [], [], _ => .nil
  | .ctorAlt i k _ :: as, .ctorAlt i' k' _ :: as', ⟨h, hs⟩ => by
    obtain ⟨rfl, h⟩ := h; exact .ctorAlt i' (hP _ _ h) (Alts.rrx_of_forall₂_core hP hs)
  | .default k :: as, .default k' :: as', ⟨h, hs⟩ =>
    .default (hP _ _ h) (Alts.rrx_of_forall₂_core hP hs)
  | .ctorAlt .. :: _, .default _ :: _, ⟨h, _⟩
  | .default _ :: _, .ctorAlt .. :: _, ⟨h, _⟩
  | .alt .. :: _, _ :: _, ⟨h, _⟩
  | .ctorAlt .. :: _, .alt .. :: _, ⟨h, _⟩
  | .default _ :: _, .alt .. :: _, ⟨h, _⟩ =>
    h.elim

theorem sgo_pairs {T : VarSet} {w : FVarId}
    : ∀ {alts : List (Alt .impure)} {ps : List (Alt .impure × Bool)} {g g' : NameGenerator},
      Chain
          (fun a p (_ _ : NameGenerator) => AltX (SGoRel T w) a p.1 ∧ (p.2 = false → p.1 = a))
          alts ps g g'
        → AlphaEqv.ListRel (AltX (SGoRel T w)) alts (ps.map Prod.fst)
          ∧ ((ps.map Prod.snd).any id = false → ps.map Prod.fst = alts)
  | [], [], _, _, _ => ⟨trivial, fun _ => rfl⟩
  | a :: as, p :: ps, _, _, ⟨_, ⟨hx, hb⟩, hs⟩ => by
    obtain ⟨hs', hb'⟩ := sgo_pairs hs
    refine ⟨⟨hx, hs'⟩, fun hany => ?_⟩
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff, id] at hany
    simp only [List.map_cons, hb hany.1, hb' hany.2]
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

theorem S_go_dead (T : VarSet) (info : CtorInfo) (w : FVarId)
    : ∀ c : Code .impure,
      Code.NoRC c → ¬ Code.fv c w → w ∉ Code.binders c
        → ∀ post : Code .impure × Bool → RAssn,
          ⦃fun r ctx _ =>
            ∀ c' b s', (b = false → c' = c) ∧ SGoRel T w c c' → post (c', b) r ctx s'⦄
          S.go info w c
          ⦃post; fun _ => True⦄ := by
  intro c
  induction c using S.go.induct with
  | case11 _ _ hne ih | case8 _ _ _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ ih =>
    intro hrc hf hb post
    have :=
      ih hrc.2
        (fun h =>
          hf (by
            simp only [Code.fv]
            first
            | exact .inr ⟨fun hm => hb (by simp only [Code.binders, List.mem_append]; exact .inl hm), h⟩
            | exact .inr ⟨fun he => hb (by simp [Code.binders, ← he]), h⟩
            | exact .inr (.inr h)))
        (fun h => hb (by simp [Code.binders, h]))
    clear ih
    rw [S.go]
    vcgen
    all_goals first | exact hne | skip
    rename_i h s' hb hrr
    simp only [Code.updateCont!]
    first
    | exact h _ _ _ ⟨fun h0 => by rw [hb h0], fun JL hJ => .let _ (hrr JL hJ)⟩
    | exact h _ _ _ ⟨fun h0 => by rw [hb h0], fun JL hJ => .letValues _ _ _ (hrr JL hJ)⟩
    | exact h _ _ _ ⟨fun h0 => by rw [hb h0], fun JL hJ => .sset _ _ _ _ _ (hrr JL hJ)⟩
    | exact h _ _ _ ⟨fun h0 => by rw [hb h0], fun JL hJ => .uset _ _ _ (hrr JL hJ)⟩
  | case4 | case5 | case6 | case7 =>
    intro hrc _ _ post
    rw [S.go]
    vcgen
    rename_i h
    exact h _ _ _ ⟨fun _ => rfl, fun _ _ => Code.RRDeadCore.refl _ hrc⟩
  | case12 | case13 | case14 | case15 | case16 =>
    intro hrc; exact nomatch hrc.root
  | case1 fv bn ty info' ys hc k ih =>
    intro hrc hf hb post
    have hne : w ≠ fv := fun he => hb (by simp [Code.binders, he])
    have hfk : ¬ Code.fv k w := fun h => hf (by simp only [Code.fv]; exact .inr ⟨hne, h⟩)
    have := ih hrc.2 hfk (fun h => hb (by simp [Code.binders, h]))
    clear ih
    rw [S.go]
    vcgen
    all_goals
      apply ‹∀ c' b s', (b = false → c' = _) ∧ SGoRel T w _ c' → post (c', b) _ _ s'›
      first
      | (
          simp only [Code.updateCont!]
          rename_i hb hrr
          exact ⟨fun h0 => by rw [hb h0], fun JL hJ => .let _ (hrr JL hJ)⟩
        )
      | exact ⟨
          by simp,
          fun JL hJ =>
            .reuse _ w info' _ ys rfl (not_readIn_of hfk hJ) rfl (Code.RRDeadCore.refl k hrc.2)
        ⟩
  | case2 decl k ihv ihk =>
    intro hrc hf hbi₀ post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hps : w ∉ ps.toList.map (·.fvarId) := fun h => hbi₀ (by simp [Code.binders, h])
    have hfb : ¬ Code.fv b w := fun h => hf (by simp only [Code.fv]; exact .inl ⟨hps, h⟩)
    have hfk : ¬ Code.fv k w := fun h => hf (by simp only [Code.fv]; exact .inr h)
    have hv := ihv hrc.2.1 hfb (fun h => hbi₀ (by simp [Code.binders, h]))
    have hk := ihk hrc.2.2 hfk (fun h => hbi₀ (by simp [Code.binders, h]))
    clear ihv ihk
    rw [S.go]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    · rename_i h b' ch s₁ hb hrr hch
      simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
      exact h _ _ _ ⟨
        fun h0 => absurd hch (by simp [h0]),
        fun JL hJ =>
          .jp f bn ps ps t (Params.BorrowEq.refl ps) (hrr JL hJ) (Code.RRDeadCore.refl k hrc.2.2)
      ⟩
    · rename_i h b' ch s₁ hb hrr hch k' ch' s₂ hb' hrr'
      obtain rfl := hb (by simpa using hch)
      simp only [Code.updateCont!]
      exact h _ _ _ ⟨
        fun h0 => by rw [hb' h0],
        fun JL hJ =>
          .jp f bn ps ps t (Params.BorrowEq.refl ps) (Code.RRDeadCore.refl _ hrc.2.1)
            (hrr' _ fun j hj => by
              unfold JLExt at hj
              split at hj
              · exact not_readIn_of hfb hJ hj.1
              · exact hJ j hj)
      ⟩
  | case3 cs ih =>
    intro hrc hf hbi₀ post
    rcases cs with ⟨tn, rt, d, alts⟩
    have hstep : ∀ a ∈ alts, ∀ post' : Alt .impure × Bool → RAssn,
        ⦃fun r c s => ∀ y s',
          (AltX (SGoRel T w) a y.1 ∧ (y.2 = false → y.1 = a)) → post' y r c s'⦄
        (do
          let __x ← S.go info w a.getCode
          pure (a.updateCode __x.fst, __x.snd) : ReuseM (Alt .impure × Bool))
        ⦃post'; fun _ => True⦄ := fun a ha post' => by
      have iha :=
        ih a ha ((Code.noRC_cases _).1 hrc a ha)
          (fun h => hf ((Code.fv_cases _ _).2 (.inr ⟨a, ha, h⟩)))
          (fun h => hbi₀ ((Code.binders_sublist_of_mem ha).subset h))
      clear ih
      vcgen
      rename_i h k' b s' hb hrr
      cases a with
      | ctorAlt i k hk =>
        simp only [Alt.updateCode]
        exact h _ _ ⟨⟨rfl, hrr⟩, fun h0 => by dsimp only; rw [hb h0]; rfl⟩
      | default k =>
        simp only [Alt.updateCode]
        exact h _ _ ⟨hrr, fun h0 => by dsimp only; rw [hb h0]; rfl⟩
      | alt _ _ _ h => nomatch h
    clear ih
    have hm : ∀ post' : Array (Alt .impure × Bool) → RAssn,
        ⦃fun r c s => ∀ ys s',
          Chain (fun a (p : Alt .impure × Bool) _ _ =>
              AltX (SGoRel T w) a p.1 ∧ (p.2 = false → p.1 = a))
            alts.toList ys.toList s.ngen s'.ngen → post' ys r c s'⦄
        (alts.mapM fun a => do
          let __x ← S.go info w a.getCode
          pure (a.updateCode __x.fst, __x.snd))
        ⦃post'; fun _ => True⦄ := fun post' =>
      ⟨fun r c s h =>
        (Array.mapM_chainR
          (fun a => do
            let __x ← S.go info w a.getCode
            pure (a.updateCode __x.fst, __x.snd))
          (fun _ => True) (·.ngen)
          (fun a (p : Alt .impure × Bool) _ _ =>
            AltX (SGoRel T w) a p.1 ∧ (p.2 = false → p.1 = a))
          alts post').le_wp r c s ⟨hstep, h⟩⟩
    rw [S.go]
    dsimp only [Cases.alts]
    vcgen [hm]
    rename_i h s' hys
    obtain ⟨hp, hb⟩ := sgo_pairs hys
    simp only [Code.updateAlts!, Cases.updateAlts, Array.fst_unzip,
      Array.snd_unzip]
    refine h _ _ _ ⟨fun h0 => ?_, fun JL hJ => .cases tn rt d ?_⟩
    · have := hb (by simpa using h0)
      congr 2
      rcases alts with ⟨alts⟩
      rcases result with ⟨ys⟩
      simpa using this
    · show Alts.RRDeadCore false _ _ _ _ alts.toList (result.map Prod.fst).toList
      rw [Array.toList_map]
      exact Alts.rrx_of_forall₂_core (fun _ _ h => h JL hJ) hp

theorem S_go_dead'
    (T : VarSet) (info : CtorInfo) (w : FVarId) (c : Code .impure)
    (post : Code .impure × Bool → RAssn)
    : ⦃fun r ctx _ =>
      (Code.NoRC c ∧ ¬ Code.fv c w ∧ w ∉ Code.binders c)
        ∧ ∀ c' b s', (b = false → c' = c) ∧ SGoRel T w c c' → post (c', b) r ctx s'⦄
      S.go info w c
      ⦃post; fun _ => True⦄ :=
  ⟨fun r ctx s h => (S_go_dead T info w c h.1.1 h.1.2.1 h.1.2.2 post).le_wp r ctx s h.2⟩

/--
`S` keeps the `reset`s of `x` dead: a step that ends in `c` at `g` and does not read `x` continues
to `c'` at `g'`.
-/
def SOut (x : FVarId) (g g' : NameGenerator) (c c' : Code .impure) : Prop :=
  ∀ JL a (G : NameGenerator),
    NGLe G g → (∀ j y, JL j y → ¬ GenRange g g' y) → ¬ Code.ReadIn JL c x
      → Code.RRDeadCore false (· = x) (GenRange G g) JL (fun _ => False) a c
      → Code.RRDeadCore false (· = x) (GenRange G g') JL (fun _ => False) a c'

theorem S_dead (x : FVarId) (info : CtorInfo) (c : Code .impure) (post : Code .impure → RAssn)
    : ⦃fun r ctx s =>
      (LPre c s ∧ ¬ GenFrom s.ngen x ∧ ∀ y, Code.fv c y → ¬ GenFrom s.ngen y)
        ∧ ∀ c' s', SOut x s.ngen s'.ngen c c' → post c' r ctx s'⦄
      S x info c
      ⦃post; fun _ => True⦄ := by
  have hgo := fun w => triple_conj₂ (S_go_lctx info w c) (S_go_dead' (· = w) info w c)
  rw [S]
  vcgen
  case vc1 => rename_i hp _ _ _; exact hp.ngen rfl (Fresh.ngle (Fresh.next _))
  case vc2 => rename_i hp _ _ _; exact hp.norc
  case vc3 =>
    rename_i s hp _ hfv _
    exact fun hf => hfv _ hf ⟨s.ngen.idx, Nat.le_refl _, by simp [NameGenerator.curr, Name.mkNum]⟩
  case vc4 =>
    rename_i s hp _ _ _
    exact fun hb =>
      hp.fresh _ hb s.ngen.idx (Nat.le_refl _) (by simp [NameGenerator.curr, Name.mkNum])
  case vc5 =>
    rename_i r ctx s hp hx _ h s₁ ho _ _ hrr _
    have hw₀ : (⟨s.ngen.curr⟩ : FVarId) = ⟨.num s.ngen.namePrefix s.ngen.idx⟩ := by
      simp [NameGenerator.curr, Name.mkNum]
    have l₁ : NGLe s.ngen.next s₁.ngen := ho.ngle
    have hxw : x ≠ ⟨s.ngen.curr⟩ := fun he => hx ⟨s.ngen.idx, Nat.le_refl _, he.trans hw₀⟩
    have hwr : GenRange s.ngen s₁.ngen ⟨s.ngen.curr⟩ := ⟨s.ngen.idx, Nat.le_refl _, l₁.2, hw₀⟩
    refine h _ _ fun JL a g hg' hJ hnr ha => ?_
    have h2 := hrr JL fun j hj' => hJ j _ hj' hwr
    have hwg : GenRange g s₁.ngen ⟨s.ngen.curr⟩ :=
      GenRange.mono hg'.1.symm hg'.2 (Nat.le_refl _) hwr
    refine
      .reset _ _ _ _ x rfl hwg (fun hr => hnr (h2.readIn (fun h => h) hxw (fun _ h => h) hr)) ?_
    exact ha.trans (.inl rfl) h2
      (fun _ hy => ⟨id, fun he => hxw (hy ▸ he)⟩)
      (fun _ h => h)
      (fun _ h => h.elim)
      (fun y hy => ⟨id, fun he => GenRange.disj (Nat.le_refl _) hy (he ▸ hwr)⟩)
      (fun _ h => h)
      (fun _ h => h.elim)
      (fun _ hy => GenRange.mono rfl (Nat.le_refl _) (Nat.le_of_succ_le l₁.2) hy)
      (fun _ hy => hy ▸ hwg)
      (fun _ h => h.elim)
      (fun _ h => .inl h)
  case vc6 =>
    rename_i r ctx s hp hx _ h s₁ ho hb _ hrr hch
    obtain rfl := hb (by simpa using hch)
    exact h _ _ fun _ _ _ _ _ _ ha =>
      ha.monoT fun _ hy =>
        GenRange.mono rfl (Nat.le_refl _) (Nat.le_trans (Nat.le_succ _) ho.ngle.2) hy

end Lean.Compiler.LCNF.ResetReuseSpec
