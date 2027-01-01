module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
`elimDeadVars` preserves the typing before `explicitBoxing`. Comparing liveness needs hygiene: a
dropped variable is not read by a join point declared before its binder.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem

/-! ## Join point contexts that lack dropped join points -/

/-- `JK'` lacks the join points `ZJ` of `JK` and knows the others with fewer live variables. -/
def JPreCtx.LeZ (ZJ : FVarId → Prop) (JK JK' : JPreCtx) : Prop :=
  ∀ j,
    (JK j = none → JK' j = none)
      ∧ (∀ jp',
        JK' j = some jp'
          → ∃ jp, JK j = some jp ∧ jp'.params = jp.params ∧ ∀ y, jp'.live y → jp.live y)
      ∧ (∀ jp, JK j = some jp → JK' j = none → ZJ j)

theorem JPreCtx.LeZ.refl (JK : JPreCtx) : JPreCtx.LeZ (fun _ => False) JK JK := fun _ =>
  ⟨id, fun jp' h => ⟨jp', h, rfl, fun _ => id⟩, fun _ h h' => by rw [h] at h'; cases h'⟩

theorem JPreCtx.LeZ.live
    {ZJ : FVarId → Prop} {JK JK' : JPreCtx} (h : JPreCtx.LeZ ZJ JK JK')
    (j y : FVarId) (hl : JK'.live j y)
    : JK.live j y := by
  obtain ⟨jp', hj', hy⟩ := hl
  obtain ⟨jp, hj, -, hl⟩ := (h j).2.1 jp' hj'
  exact ⟨jp, hj, hl y hy⟩

theorem JPreCtx.LeZ.get
    {ZJ : FVarId → Prop} {JK JK' : JPreCtx} (h : JPreCtx.LeZ ZJ JK JK')
    {j : FVarId} {jp : JPre} (hj : JK j = some jp) (hz : ¬ ZJ j)
    : ∃ jp', JK' j = some jp' ∧ jp'.params = jp.params := by
  cases hj' : JK' j with
  | none => exact absurd ((h j).2.2 jp hj hj') hz
  | some jp' =>
    obtain ⟨jp₀, h₀, hp, -⟩ := (h j).2.1 jp' hj'
    rw [hj] at h₀
    cases h₀
    exact ⟨jp', rfl, hp⟩

theorem JPreCtx.LeZ.set
    {ZJ : FVarId → Prop} {JK JK' : JPreCtx} (h : JPreCtx.LeZ ZJ JK JK')
    (j : FVarId)
    {jp jp' : JPre} (hp : jp'.params = jp.params) (hl : ∀ y, jp'.live y → jp.live y)
    : JPreCtx.LeZ (fun j' => ZJ j' ∧ j' ≠ j) (JK.set j jp) (JK'.set j jp') := by
  intro j'
  by_cases hj : j' = j
  · grind [JPreCtx.set]
  · simp only [JPreCtx.set, hj, ↓ reduceIte]
    exact ⟨(h j').1, (h j').2.1, fun jp h₁ h₂ => ⟨(h j').2.2 jp h₁ h₂, hj⟩⟩

theorem JPreCtx.LeZ.set_left
    {ZJ : FVarId → Prop} {JK JK' : JPreCtx} (h : JPreCtx.LeZ ZJ JK JK')
    (j : FVarId)
    (jp : JPre) (hj : JK j = none)
    : JPreCtx.LeZ (fun j' => ZJ j' ∨ j' = j) (JK.set j jp) JK' := by
  intro j'
  by_cases he : j' = j
  · subst he
    refine ⟨fun h' => ?_, fun jp' h' => ?_, fun _ _ _ => .inr rfl⟩
      <;> simp only [JPreCtx.set, ↓ reduceIte] at *
    · cases h'
    · rw [(h j').1 hj] at h'; cases h'
  · simp only [JPreCtx.set, he, ↓ reduceIte]
    exact ⟨(h j').1, (h j').2.1, fun jp h₁ h₂ => .inl ((h j').2.2 jp h₁ h₂)⟩

theorem KCtx.Le.bind_left
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K')
    (x : FVarId) (hx : K' x = none)
    (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u : Prop)
    : KCtx.Le (fun y => Z y ∨ y = x) (K.bind x ty kind ctor? u) K' := by
  intro y
  by_cases hy : y = x
  · grind
  · simp only [KCtx.bind, KCtx.set_apply, hy, ↓ reduceIte]
    exact ⟨(h y).1, (h y).2.1, fun i h₁ h₂ => .inl ((h y).2.2 i h₁ h₂)⟩

/-! ## Liveness -/

theorem Code.Hygienic.sset_cont
    {x : FVarId} {i o : Nat} {y : FVarId} {ty : Expr} {k : Code .impure}
    {hh : Purity.impure = .impure} (h : Code.Hygienic (.sset x i o y ty k hh))
    : Code.Hygienic k :=
  h.cont rfl (fun _ hx => .inr (.inr hx)) fun _ hx => hx

theorem Code.Hygienic.uset_cont
    {x : FVarId} {i : Nat} {y : FVarId} {k : Code .impure} {hh : Purity.impure = .impure}
    (h : Code.Hygienic (.uset x i y k hh))
    : Code.Hygienic k :=
  h.cont rfl (fun _ hx => .inr (.inr hx)) fun _ hx => hx

theorem Alts.Hygienic.cases
    {tn : Name} {rt : Expr} {d : FVarId} {alts : List (Alt .impure)}
    (h : Code.Hygienic (.cases ⟨tn, rt, d, ⟨alts⟩⟩))
    : ∀ a ∈ alts, Code.Hygienic a.getCode := fun _ ha =>
  h.alt (c := ⟨tn, rt, d, ⟨alts⟩⟩) (Array.mem_def.2 ha)

theorem binders_jp_cont
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {z : FVarId} (hm : z ∈ Code.binders k)
    : z ∈ Code.binders (.jp ⟨j, n, ps, t, b⟩ k) := by
  simp only [Code.binders]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hm)

theorem binders_jp_value
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {z : FVarId} (hm : z ∈ Code.binders b)
    : z ∈ Code.binders (.jp ⟨j, n, ps, t, b⟩ k) := by
  grind [Code.binders, List.mem_cons_of_mem]

/--
The output of `elimDead` reads fewer variables, given join point environments that do not read its
binders.
-/
theorem Code.ED.liveIn
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : ∀ {JL JL' : FVarId → FVarId → Prop},
      Code.Hygienic c → Code.NoRC c → (∀ j z, JL' j z → z ∉ Code.binders c)
        → (∀ j z, JL' j z → JL j z)
        → ∀ y, Code.LiveIn JL' c' y → Code.LiveIn JL c y := by
  induction h using
    Code.ED.rec
      (motive_2 := fun alts _ alts' _ _ =>
        ∀ {JL JL' : FVarId → FVarId → Prop},
          (∀ a ∈ alts, Code.Hygienic a.getCode) → Alts.NoRC alts
            → (∀ j z, JL' j z → z ∉ Alts.binders alts) → (∀ j z, JL' j z → JL j z)
            → ∀ y, Alts.LiveIn JL' alts' y → Alts.LiveIn JL alts y) with
  | letKeep _ _ ih =>
    intro JL JL' hyg hrc hb hJ y h
    exact h.imp id fun ⟨hne, h⟩ =>
      ⟨hne, ih hyg.let_cont hrc.2 (fun j z hz hm => hb j z hz (List.mem_cons_of_mem _ hm)) hJ y h⟩
  | letDrop hk hu _ ih =>
    intro JL JL' hyg hrc hb hJ y h
    refine .inr
      ⟨?_, ih hyg.let_cont hrc.2 (fun j z hz hm => hb j z hz (List.mem_cons_of_mem _ hm)) hJ y h⟩
    rintro rfl
    rcases Code.LiveIn.fv_or _ _ h with h' | ⟨j, -, h'⟩
    · simp [hk.fv_used h'] at hu
    · exact hb j _ h' List.mem_cons_self
  | @jpKeep j _ ps _ b _ _ _ _ b' _ _ _ _ ihk ihb =>
    intro JL JL' hyg hrc hb hJ y h
    have hygb := hyg.jp_value (decl := ⟨j, _, ps, _, b⟩)
    have hbb : ∀ j' z, JL' j' z → z ∉ Code.binders b := fun j' z hz hm =>
      hb j' z hz (binders_jp_value hm)
    refine ihk hyg.jp_cont hrc.2.2
      (JL' := fun j' z =>
        if j' = j then
          Code.LiveIn JL' b' z ∧ z ∉ ps.toList.map (fun p : Param .impure => p.fvarId)
        else
          JL' j' z)
      (fun j' z hz hm => ?_)
      (fun j' z hz => ?_)
      y h
    · by_cases hj : j' = j
      · simp only [hj, ↓ reduceIte] at hz
        rcases Code.LiveIn.fv_or _ z hz.1 with hf | ⟨j'', -, hz'⟩
        · exact hyg.2 z (.inl ((Code.fv_jp _ _ _).2 (.inl ⟨hz.2, (Code.ED.fv ‹_›) z hf⟩)))
            (binders_jp_cont hm)
        · exact hb j'' z hz' (binders_jp_cont hm)
      · simp only [hj, ↓ reduceIte] at hz
        exact hb j' z hz (binders_jp_cont hm)
    · exact jpReads_le hJ (ihb hygb hrc.2.1 hbb hJ) j' z hz
  | @jpDrop j _ ps _ b _ _ _ _ hk hu ih =>
    intro JL JL' hyg hrc hb hJ y h
    have h' : Code.LiveIn (fun j' z => j' ≠ j ∧ JL' j' z) _ y :=
      Code.LiveIn.congr _
        (fun j' hj' z hz => ⟨fun he => by simp [he ▸ hk.jfv_used hj'] at hu, hz⟩)
        y h
    exact ih hyg.jp_cont hrc.2.2
      (fun j' z hz hm => hb j' z hz.2 (binders_jp_cont hm))
      (fun j' z hz => by simp only [hz.1, ↓ reduceIte]; exact hJ j' z hz.2)
      y h'
  | letValues _ ih =>
    intro JL JL' hyg hrc hb hJ y h
    exact h.imp id fun ⟨hn, h⟩ =>
      ⟨hn, ih hyg.letValues_cont hrc.2 (fun j z hz hm => hb j z hz (by simp [Code.binders, hm])) hJ y h⟩
  | returnValues =>
    exact fun _ _ _ _ _ h => h
  | cases _ ih =>
    intro JL JL' hyg hrc hb hJ y h
    exact h.imp id (ih (Alts.Hygienic.cases hyg) hrc.2 hb hJ y)
  | jmp =>
    exact fun _ _ _ hJ _ h => h.imp (hJ _ _) id
  | usetKeep _ _ ih | ssetKeep _ _ ih =>
    exact fun hyg hrc hb hJ y h =>
      h.imp id (ih (hyg.cont rfl (fun _ h => .inr (.inr h)) fun _ h => h) hrc.2 hb hJ y)
  | usetDrop _ _ ih | ssetDrop _ _ ih =>
    exact fun hyg hrc hb hJ y h =>
      .inr (ih (hyg.cont rfl (fun _ h => .inr (.inr h)) fun _ h => h) hrc.2 hb hJ y h)
  | osetKeep | osetDrop | setTag | inc | dec | del =>
    exact fun _ hrc => nomatch hrc.root
  | ctor _ _ ihk iha | default _ _ ihk iha =>
    rename_i JL JL' hyg hrc hb hJ y h
    exact h.imp
      (ihk (hyg _ List.mem_cons_self) hrc.1
        (fun j z hz hm => hb j z hz (List.mem_append_left _ hm))
        hJ y)
      (iha
        (fun a ha => hyg a (List.mem_cons_of_mem _ ha))
        hrc.2
        (fun j z hz hm => hb j z hz (List.mem_append_right _ hm))
        hJ y)
  | nil => rename_i h; exact h.elim
  | _ => exact fun _ _ _ _ _ h => h

/-! ## `let` values -/

theorem Code.ED.hasLet
    {p : LetValue .impure → Prop} {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used}
    (h : Code.ED c s c' s')
    : Code.HasLet p c' → Code.HasLet p c := by
  induction h using
      Code.ED.rec (motive_2 := fun alts _ alts' _ _ => Alts.HasLet p alts' → Alts.HasLet p alts)
    <;> grind [Code.HasLet, Alts.HasLet]

/-! ## Typing -/

section Typed

variable {st : ImpureStage} {S : Sigs} {R R' : FVarId → Prop} {retTy : Expr}
  {rl? : Option ResultLayout}

theorem nextExclImpure_bound
    {E : FVarId → Prop} {K : KCtx} {x : FVarId} {v : LetValue .impure} (hEK : ∀ y, E y → K y ≠ none)
    (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u : Prop)
    : ∀ y, LetValue.nextExclImpure E x v y → K.bind x ty kind ctor? u y ≠ none := by
  rintro y (⟨rfl, -⟩ | ⟨-, -, -, -, hy, -⟩)
  · simp [KCtx.bind, KCtx.set_apply]
  · by_cases he : y = x
    · subst he; simp [KCtx.bind, KCtx.set_apply]
    · simpa [KCtx.bind, KCtx.set_apply, he] using hEK y hy

theorem refine_ne_none
    {E : FVarId → Prop} {K : KCtx} {d : FVarId} {info : CtorInfo} {rf : Bool}
    (hEK : ∀ x, E x → K x ≠ none)
    : ∀ x, E x → (if rf then K.refine d info else K) x ≠ none := by
  intro x hx
  have := hEK x hx
  cases rf
  · exact this
  simp only [ite_true]
  rw [KCtx.refine_eq]
  split
  · grind [KCtx.set_apply]
  · exact this

/-- A join point context extended by `j` does not read the binders of the continuation. -/
theorem jp_live_binders
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {JK : JPreCtx} (hyg : Code.Hygienic (.jp ⟨j, n, ps, t, b⟩ k))
    (hinv : ∀ j' z, JK.live j' z → z ∉ Code.binders (.jp ⟨j, n, ps, t, b⟩ k))
    : ∀ j' z,
      (JK.set j ⟨ps, fun x => Code.LiveIn JK.live b x ∧ x ∉ ps.toList.map (·.fvarId)⟩).live j' z
        → z ∉ Code.binders k := by
  rintro j' z ⟨jp, hjp, hz'⟩ hm
  by_cases hj' : j' = j
  · simp only [JPreCtx.set, hj', ↓ reduceIte, Option.some.injEq] at hjp
    subst hjp
    rcases Code.LiveIn.fv_or b z hz'.1 with hf | ⟨j'', -, hz''⟩
    · exact hyg.2 z (.inl ((Code.fv_jp _ _ _).2 (.inl ⟨hz'.2, hf⟩))) (binders_jp_cont hm)
    · exact hinv j'' z hz'' (binders_jp_cont hm)
  · simp only [JPreCtx.set, hj', ↓ reduceIte] at hjp
    exact hinv j' z ⟨jp, hjp, hz'⟩ (binders_jp_cont hm)

/--
Before `inferBorrow`, `elimDead` preserves the typing, in contexts that lack the dropped variables
and join points.
-/
theorem Code.ED.impureTypedInv
    (hb : st.borrows = false)
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : ∀ {JK JK' : JPreCtx} {K K' : KCtx} {E E' Z ZJ : FVarId → Prop},
      Code.Hygienic c → Code.NoRC c → Code.ImpureTypedInv st S R retTy rl? JK K E c → KCtx.Le Z K K'
        → JPreCtx.LeZ ZJ JK JK' → (∀ j z, JK.live j z → z ∉ Code.binders c)
        → (∀ x, E x → K x ≠ none) → (∀ x, E x → E' x ∨ Z x) → (∀ x, Z x → ¬ Code.fv c' x)
        → (∀ j, ZJ j → ¬ Code.jfv c' j)
        → Code.ImpureTypedInv st S R' retTy rl? JK' K' E' c' := by
  induction h using
    Code.ED.rec
      (motive_2 := fun alts _ alts' _ _ =>
        ∀ {JK JK' : JPreCtx} {K K' : KCtx} {E E' Z ZJ : FVarId → Prop} {d : FVarId} {rf : Bool},
          (∀ a ∈ alts, Code.Hygienic a.getCode) → Alts.NoRC alts
            → Alts.ImpureTypedInv st S R retTy rl? JK K E d rf alts → KCtx.Le Z K K'
            → JPreCtx.LeZ ZJ JK JK' → (∀ j z, JK.live j z → z ∉ Alts.binders alts)
            → (∀ x, E x → K x ≠ none) → (∀ x, E x → E' x ∨ Z x) → (∀ x, Z x → ¬ Alts.fv alts' x)
            → (∀ j, ZJ j → ¬ Alts.jfv alts' j)
            → Alts.ImpureTypedInv st S R' retTy rl? JK' K' E' d rf alts') with
  | @letKeep x _ ty v k _ k' _ hk _ ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hx, hty, hv, hres, hreu, hcst, hk'⟩ := h
    have hinv' : ∀ j z, JK.live j z → z ∉ Code.binders k := fun j z hz hm =>
      hinv j z hz (List.mem_cons_of_mem _ hm)
    have hlive := hk.liveIn hyg.let_cont hrc.2 (fun j z hz => hinv' j z (hJ.live j z hz)) hJ.live
    refine ⟨
      hK.get_none hx,
      hty,
      hv.mono' hb (Sigs.SameTypes.refl S) hK fun x hx hzx => hz x hzx (.inl hx),
      fun n y hh he hl => hres n y hh he (hlive y hl),
      fun w info u as hh he hl => hreu w info u as hh he (hlive w hl),
      fun hp hr => hcst hp (by rw [Code.resetTarget_iff_hasLet] at hr ⊢; exact hk.hasLet hr),
      ?_
    ⟩
    refine ih hyg.let_cont hrc.2 hk' (hK.bind _ _ _ _ _ _) hJ hinv' (nextExclImpure_bound hEK _ _ _ _)
      (fun y hy => ?_)
      (fun y hy hf => hz y hy.1 (.inr ⟨hy.2, hf⟩))
      (fun j hj hf => hzj j hj hf)
    · rcases hy with hy | ⟨n, z, hh, hv', hy, hne⟩
      · exact .inl (.inl hy)
      · rcases hE y hy with h' | h'
        · exact .inl (.inr ⟨n, z, hh, hv', h', hne⟩)
        · exact .inr ⟨h', fun he => hEK y hy (he ▸ hx)⟩
  | @letDrop x _ ty v k _ k' _ hk hu _ ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h
    obtain ⟨hx, -, -, -, -, -, hk'⟩ := h
    refine ih hyg.let_cont hrc.2 hk' (KCtx.Le.bind_left hK _ (hK.get_none hx) _ _ _ _) hJ
      (fun j z hz hm => hinv j z hz (List.mem_cons_of_mem _ hm))
      (nextExclImpure_bound hEK _ _ _ _)
      (fun y hy => ?_)
      (fun y hy hf => ?_)
      hzj
    · rcases hy with hy | ⟨-, -, -, -, hy, -⟩
      · exact .inr (.inr hy.1)
      · exact (hE y hy).imp_right .inl
    · rcases hy with hy | rfl
      · exact hz y hy hf
      · simp [hk.fv_used hf] at hu
  | @jpKeep j _ ps _ b _ _ _ _ _ _ hk _ hbd ihk ihb =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hj, hps, hnd, hbody, hk'⟩ := h
    have hygb : Code.Hygienic b := hyg.jp_value (decl := ⟨j, _, ps, _, b⟩)
    have hinvb : ∀ j' z, JK.live j' z → z ∉ Code.binders b := fun j' z hz hm =>
      hinv j' z hz (binders_jp_value hm)
    refine ⟨
      (hJ j).1 hj,
      fun p hp => ⟨hK.get_none (hps p hp).1, (hps p hp).2⟩,
      hnd,
      ihb hygb hrc.2.1 hbody (hK.bindParams ps.toList) hJ hinvb
        (fun _ h => h.elim)
        (fun _ h => h.elim)
        (fun y hy hf => hz y hy.1 (.inl ⟨hy.2, hf⟩))
        (fun j' hj' hf => hzj j' hj' (.inl hf)),
      ihk hyg.jp_cont hrc.2.2 hk' hK
        (hJ.set j rfl fun y hy =>
          ⟨hbd.liveIn hygb hrc.2.1 (fun j z hz => hinvb j z (hJ.live j z hz)) hJ.live y hy.1, hy.2⟩)
        (jp_live_binders hyg hinv)
        (fun _ h => h.elim)
        (fun _ h => h.elim)
        (fun y hy hf => hz y hy (.inr hf))
        (fun j' hj' hf => hzj j' hj'.1 (.inr ⟨hj'.2, hf⟩))
    ⟩
  | @jpDrop j _ ps _ b _ _ _ _ hk hu ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h
    obtain ⟨hj, -, -, -, hk'⟩ := h
    refine ih hyg.jp_cont hrc.2.2 hk' hK (hJ.set_left j _ hj) (jp_live_binders hyg hinv)
      (fun _ h => h.elim)
      (fun _ h => h.elim)
      hz
      (fun j' hj' hf => ?_)
    rcases hj' with hj' | rfl
    · exact hzj j' hj' hf
    · simp [hk.jfv_used hf] at hu
  | @cases _ _ d alts _ alts' _ ha ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h
    obtain ⟨hne, i, hi, hk, hig, hsc, hte, halts⟩ := h
    simp only [Code.fv, Code.jfv] at hz hzj
    simp only [Code.ImpureTypedInv]
    obtain ⟨i', hi', hle⟩ := hK.get hi fun hzd => hz d hzd (.inl rfl)
    refine ⟨
      fun hst hn => hne hst ?_,
      i',
      hi',
      hle.kind_ne_token hk,
      hle.1 ▸ hig,
      hle.1 ▸ hsc,
      hte,
      hle.1 ▸ ih (Alts.Hygienic.cases hyg) hrc.2 halts hK hJ hinv
        (fun _ h => h.elim)
        (fun _ h => h.elim)
        (fun y hy hf => hz y hy (.inr hf))
        hzj
    ⟩
    subst hn
    cases ha
    rfl
  | @letValues ps f as k _ _ k' _ hk ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hps, hnd, hrl, hbd, hne, ⟨fps, hfps, hsz, hfit⟩, hk'⟩ := h
    refine ⟨
      fun p hp => ⟨hK.get_none (hps p hp).1, (hps p hp).2⟩,
      hnd,
      hrl,
      hbd,
      hne,
      ⟨fps, hfps, hsz, hfit.mono hK rfl fun x hx hzx => hz x hzx (.inl (Array.mem_def.2 hx))⟩,
      ih hyg.letValues_cont hrc.2 hk' (hK.bindParams ps.toList) hJ
        (fun j z hz hm => hinv j z hz (by simp [Code.binders, hm]))
        (fun _ h => h.elim)
        (fun _ h => h.elim)
        (fun y hy hf => hz y hy.1 (.inr ⟨hy.2, hf⟩))
        hzj
    ⟩
  | @returnValues as _ _ =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨rl, objs, t, hrl, hpos, has, hlen, hobjs, it, hit, hne, hty⟩ := h
    have hmem : ∀ a ∈ objs, a ∈ as := fun a ha =>
      Array.mem_def.2 (by rw [has]; exact List.mem_append_left _ ha)
    have htmem : .fvar t ∈ as := Array.mem_def.2 (by rw [has]; exact List.mem_append_right _ List.mem_cons_self)
    obtain ⟨it', hit', hle⟩ := hK.get hit fun hzt => hz t hzt htmem
    exact ⟨
      rl, objs, t, hrl, hpos, has, hlen,
      fun a ha => (hobjs a ha).mono hK fun x hx hzx => hz x hzx (by subst hx; exact hmem _ ha),
      it', hit', hle.kind_ne_token hne, hle.1 ▸ hty
    ⟩
  | ret =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨i, hi, hk, hig, hsc⟩ := h
    obtain ⟨i', hi', hle⟩ := hK.get hi (fun hzx => hz _ hzx rfl)
    exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ hig, hle.1 ▸ hsc⟩
  | @jmp j as =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨jp, hjp, hsz, hfit, -⟩ := h
    obtain ⟨jp', hjp', hps⟩ := hJ.get hjp fun hzj' => hzj j hzj' rfl
    exact ⟨
      jp',
      hjp',
      hps ▸ hsz,
      hfit.mono hK (by rw [hps]) fun x hx hzx => hz x hzx (Array.mem_def.2 hx),
      by simp [hb]
    ⟩
  | unreach =>
    exact fun _ _ h _ _ _ _ _ _ _ => h
  | @ssetKeep x _ _ y _ _ _ _ _ _ _ _ ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hex, hne, hx, hy, hsc, hty, hi, ho, hk⟩ := h
    exact ⟨
      (hE x hex).resolve_right fun h => hz x h (.inl rfl),
      hne,
      kind_obj_mono hK hx (fun h => hz x h (.inl rfl)),
      hy.mono hK (fun z hz' => by cases hz'; exact fun h => hz y h (.inr (.inl rfl))),
      scalarsAgree_mono hK hsc (fun h => hz y h (.inr (.inl rfl))),
      hty,
      hi,
      ho,
      ih (Code.Hygienic.sset_cont hyg) hrc.2 hk hK hJ hinv hEK hE
        (fun z hz' hf => hz z hz' (.inr (.inr hf)))
        hzj
    ⟩
  | @usetKeep x _ y _ _ _ _ _ _ _ ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hex, hne, hx, hy, hsc, hi, hk⟩ := h
    exact ⟨
      (hE x hex).resolve_right fun h => hz x h (.inl rfl),
      hne,
      kind_obj_mono hK hx (fun h => hz x h (.inl rfl)),
      hy.mono hK (fun z hz' => by cases hz'; exact fun h => hz y h (.inr (.inl rfl))),
      scalarsAgree_mono hK hsc (fun h => hz y h (.inr (.inl rfl))),
      hi,
      ih (Code.Hygienic.uset_cont hyg) hrc.2 hk hK hJ hinv hEK hE
        (fun z hz' hf => hz z hz' (.inr (.inr hf)))
        hzj
    ⟩
  | ssetDrop _ _ ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h
    exact ih (Code.Hygienic.sset_cont hyg) hrc.2 h.2.2.2.2.2.2.2.2 hK hJ hinv hEK hE hz hzj
  | usetDrop _ _ ih =>
    intro JK JK' K K' E E' Z ZJ hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Code.ImpureTypedInv] at h
    exact ih (Code.Hygienic.uset_cont hyg) hrc.2 h.2.2.2.2.2.2 hK hJ hinv hEK hE hz hzj
  | osetKeep | osetDrop | setTag | inc | dec | del =>
    exact fun _ hrc => nomatch hrc.root
  | nil =>
    rename_i h _ _ _ _ _ _ _ _; exact h
  | @ctor info _ _ _ _ _ _ _ _ _ _ ihk iha =>
    rename_i JK JK' K K' E E' Z ZJ d rf hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Alts.ImpureTypedInv] at h
    obtain ⟨hk, hrest⟩ := h
    simp only [Alts.fv, Alts.jfv] at hz hzj
    simp only [Alts.ImpureTypedInv]
    have hKr
        : KCtx.Le Z (if rf then K.refine d info else K) (if rf then K'.refine d info else K') := by
      cases rf
      · exact hK
      · exact hK.refine d info
    exact ⟨
      ihk (hyg _ List.mem_cons_self) hrc.1 hk hKr hJ
        (fun j z hz hm => hinv j z hz (List.mem_append_left _ hm))
        (refine_ne_none hEK) hE
        (fun y hy hf => hz y hy (.inl hf))
        (fun j hj hf => hzj j hj (.inl hf)),
      iha
        (fun a ha => hyg a (List.mem_cons_of_mem _ ha))
        hrc.2 hrest hK hJ
        (fun j z hz hm => hinv j z hz (List.mem_append_right _ hm))
        hEK hE
        (fun y hy hf => hz y hy (.inr hf))
        (fun j hj hf => hzj j hj (.inr hf))
    ⟩
  | default _ _ ihk iha =>
    rename_i JK JK' K K' E E' Z ZJ d rf hyg hrc h hK hJ hinv hEK hE hz hzj
    simp only [Alts.ImpureTypedInv] at h
    simp only [Alts.fv, Alts.jfv] at hz hzj
    simp only [Alts.ImpureTypedInv]
    exact ⟨
      ihk (hyg _ List.mem_cons_self) hrc.1 h.1 hK hJ
        (fun j z hz hm => hinv j z hz (List.mem_append_left _ hm))
        hEK hE
        (fun y hy hf => hz y hy (.inl hf))
        (fun j hj hf => hzj j hj (.inl hf)),
      iha
        (fun a ha => hyg a (List.mem_cons_of_mem _ ha))
        hrc.2 h.2 hK hJ
        (fun j z hz hm => hinv j z hz (List.mem_append_right _ hm))
        hEK hE
        (fun y hy hf => hz y hy (.inr hf))
        (fun j hj hf => hzj j hj (.inr hf))
    ⟩

end Typed

/-- `elimDeadVars` preserves the typing before `inferBorrow`. -/
theorem Decl.elimDeadVars_impureTypedInv
    {st : ImpureStage} (hb : st.borrows = false)
    {S : Sigs} {decl : Decl .impure} (hwf : Decl.WF decl)
    (hrc : ∀ c, decl.value = .code c → Code.NoRC c) (h : Decl.ImpureTypedInv st S decl)
    : Decl.ImpureTypedInv st S (ElimDeadSpec.Decl.elimDeadVars decl) := by
  obtain ⟨hps, hv⟩ := h
  refine ⟨hps, ?_⟩
  simp only [ElimDeadSpec.Decl.elimDeadVars]
  cases hd : decl.value with
  | code c =>
    simp only [hd] at hv
    simp only [DeclValue.mapCode]
    exact (Code.ed_elimDead c _).impureTypedInv hb (hwf.hygienic hd) (hrc c hd) hv
      (KCtx.Le.refl (fun _ => False) _) (JPreCtx.LeZ.refl _)
      (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ h => h.elim)
      (fun _ h => .inl h)
      (fun _ h => h.elim)
      (fun _ h => h.elim)
  | extern e => simp [DeclValue.mapCode]

end Lean.Compiler.LCNF.ElimDeadSpec
