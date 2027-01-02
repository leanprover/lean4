module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.AlphaEqv
import all Verif.VerifiedLcnfImpure.Base.Axioms

/-!
`Code.alphaEqv` is symmetric and transitive on code whose binders do not capture free variables
of the other code, and whose types are constants.

`eqvFVar` falls back to the identity on variables that the renaming does not map, so symmetry needs
the renamed free variables of the second code to be distinct from the binders of the first one, and
the renaming of the reverse direction to invert it on the free variables (`SI`). Types are compared
with the opaque `==` on `Expr`, which is only known to be reflexive and symmetric, and to identify
constants (`Base/Axioms.lean`), so the lemmas require the types of the code to be constants, as
the types of impure code are.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.AlphaEqv

open Sem InternalizeSpec

/-! ## Constant types -/

def IsConstTy (e : Expr) : Prop := ∃ n us, e = .const n us

def LetValue.TypesConst : LetValue .impure → Prop
  | .box ty _ _ => IsConstTy ty
  | _ => True

mutual

/-- The types of `c` are constants. -/
def Code.TypesConst : Code .impure → Prop
  | .let d k => IsConstTy d.type ∧ LetValue.TypesConst d.value ∧ Code.TypesConst k
  | .letValues ps _ _ k _ => (∀ p ∈ ps.toList, IsConstTy p.type) ∧ Code.TypesConst k
  | .jp ⟨_, _, ps, t, b⟩ k =>
    IsConstTy t ∧ (∀ p ∈ ps.toList, IsConstTy p.type) ∧ Code.TypesConst b ∧ Code.TypesConst k
  | .cases ⟨_, rt, _, ⟨alts⟩⟩ =>
    IsConstTy rt ∧ Alts.TypesConst alts
  | .unreach t =>
    IsConstTy t
  | .sset _ _ _ _ ty k _ =>
    IsConstTy ty ∧ Code.TypesConst k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.TypesConst k
  | .return _ | .returnValues .. | .jmp .. | .fun .. => True

def Alts.TypesConst : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.TypesConst k ∧ Alts.TypesConst alts

end

theorem Alts.typesConst_iff (alts : List (Alt .impure))
    : Alts.TypesConst alts ↔ ∀ a ∈ alts, Code.TypesConst a.getCode := by
  induction alts with
  | nil => simp [Alts.TypesConst]
  | cons a as ih => cases a <;> simp [Alts.TypesConst, ih, Alt.getCode]

theorem Code.typesConst_cases (cs : Cases .impure)
    : Code.TypesConst (.cases cs)
      ↔ IsConstTy cs.resultType ∧ ∀ a ∈ cs.alts, Code.TypesConst a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.TypesConst, Alts.typesConst_iff, Cases.alts, List.mem_toArray]
  rfl

theorem eqvType_const_eq {σ : FVarIdMap FVarId} (e : Expr) (n : Name) (us : List Level)
    : (eqvType e (.const n us)).run σ = (e == .const n us) := by
  cases e <;> rfl

theorem eqvType_const_eq' {σ : FVarIdMap FVarId} (e : Expr) (n : Name) (us : List Level)
    : (eqvType (.const n us) e).run σ = (.const n us == e) := by
  cases e <;> rfl

theorem eqvType_const_right {σ : FVarIdMap FVarId} {e₁ e₂ : Expr} (h : IsConstTy e₂)
    : (eqvType e₁ e₂).run σ = true ↔ e₁ = e₂ := by
  obtain ⟨n, us, rfl⟩ := h
  rw [eqvType_const_eq]
  refine ⟨fun h => ?_, fun h => h ▸ exprBEq_refl _⟩
  rw [exprBEq_symm] at h
  exact exprBEq_const _ _ _ h

theorem eqvType_const_left {σ : FVarIdMap FVarId} {e₁ e₂ : Expr} (h : IsConstTy e₁)
    : (eqvType e₁ e₂).run σ = true ↔ e₁ = e₂ := by
  obtain ⟨n, us, rfl⟩ := h
  rw [eqvType_const_eq']
  exact ⟨fun h => (exprBEq_const _ _ _ h).symm, fun h => h ▸ exprBEq_refl _⟩

/-! ## Arguments and values as renamings -/

theorem eqvArg_iff {σ : FVarIdMap FVarId} {a₁ a₂ : Arg .impure}
    : (eqvArg a₁ a₂).run σ = true ↔ a₁ = Arg.rename (ren σ) a₂ := by
  cases a₂ with
  | fvar x₂ =>
    cases a₁ with
    | fvar x₁ =>
      simp only [eqvArg, eqvFVar_run, Arg.rename, Arg.fvar.injEq]
      exact ⟨LawfulBEq.eq_of_beq, fun h => h ▸ beq_self_eq_true _⟩
    | erased => simp [eqvArg, Arg.rename, id_pure]
    | type _ h => nomatch h
  | erased =>
    cases a₁ with
    | fvar x₁ => simp [eqvArg, Arg.rename, id_pure]
    | erased => simp [eqvArg, Arg.rename, id_pure]
    | type _ h => nomatch h
  | type _ h => nomatch h

theorem listRel_eq_map {f : β → α} {l₁ : List α} {l₂ : List β}
    : ListRel (fun a b => a = f b) l₁ l₂ ↔ l₁ = l₂.map f := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [ListRel]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [ListRel]
    | cons b l₂ => simp only [ListRel.cons_cons, ih, List.map_cons, List.cons.injEq]

theorem eqvArgs_iff {σ : FVarIdMap FVarId} {as₁ as₂ : Array (Arg .impure)}
    : (eqvArgs as₁ as₂).run σ = true ↔ as₁ = as₂.map (Arg.rename (ren σ)) := by
  rw [eqvArgs_run]
  simp only [eqvArg_iff]
  rcases as₁ with ⟨l₁⟩
  rcases as₂ with ⟨l₂⟩
  simp only [List.map_toArray, Array.mk.injEq]
  exact listRel_eq_map

theorem Arg.rename_rename (f g : Ren) (a : Arg .impure)
    : Arg.rename f (Arg.rename g a) = Arg.rename (fun y => f (g y)) a := by
  cases a <;> rfl

theorem Args.rename_rename (f g : Ren) (as : Array (Arg .impure))
    : (as.map (Arg.rename g)).map (Arg.rename f) = as.map (Arg.rename fun y => f (g y)) := by
  simp [Array.map_map, Function.comp_def, Arg.rename_rename]

theorem Args.rename_id {f : Ren} {as : Array (Arg .impure)} (h : ∀ y, .fvar y ∈ as → f y = y)
    : as.map (Arg.rename f) = as := by
  rw [Args.rename_congr (g := id) h]
  have : Arg.rename (pu := .impure) id = id := funext fun a => by cases a <;> rfl
  simp [this]

theorem mem_map_rename_of {σ : Ren} {as : Array (Arg .impure)} {y : FVarId} (h : .fvar y ∈ as)
    : .fvar (σ y) ∈ as.map (Arg.rename σ) :=
  Array.mem_map.2 ⟨_, h, rfl⟩

theorem LetValue.eqv_iff
    {σ : FVarIdMap FVarId} {v₁ v₂ : LetValue .impure} (hc : LetValue.TypesConst v₂)
    : (eqvLetValue v₁ v₂).run σ = true ↔ v₁ = LetValue.rename (ren σ) v₂ := by
  constructor
  · intro h
    unfold eqvLetValue at h
    split at h <;> simp only [andM_run, ReaderT.run_pure, id_pure, id_bool_eq, Bool.and_eq_true,
        beq_iff_eq, eqvFVar_run, Bool.false_eq_true]
      at h
    all_goals try contradiction
    all_goals
      first
      | (
          simp only [LetValue.TypesConst] at hc
          obtain ⟨h1, h2⟩ := h
          rw [eqvType_const_right hc] at h1
          subst_vars
          rfl
        )
      | ((try rw [eqvArgs_iff] at h); simp_all [LetValue.rename]; done)
  · rintro rfl
    cases v₂
      <;> simp [eqvLetValue, LetValue.rename, eqvArgs_iff, id_pure, LetValue.TypesConst] at hc ⊢
    all_goals first | contradiction | exact (eqvType_const_right hc).2 rfl

theorem LetValue.rename_rename (f g : Ren) (v : LetValue .impure)
    : LetValue.rename f (LetValue.rename g v) = LetValue.rename (fun y => f (g y)) v := by
  cases v <;> simp only [LetValue.rename, Args.rename_rename]

theorem LetValue.rename_id' (v : LetValue .impure) : LetValue.rename (fun y => y) v = v := by
  cases v <;> simp only [LetValue.rename] <;> first | rfl | rw [Args.rename_id fun _ _ => rfl]

theorem LetValue.rename_id {f : Ren} {v : LetValue .impure} (h : ∀ y, LetValue.fv v y → f y = y)
    : LetValue.rename f v = v :=
  (LetValue.rename_congr (g := fun y => y) h).trans (LetValue.rename_id' v)

theorem LetValue.fv_rename_of {σ : Ren} {v : LetValue .impure} {y : FVarId} (h : LetValue.fv v y)
    : LetValue.fv (LetValue.rename σ v) (σ y) := by
  cases v with
  | lit | erased => exact h.elim
  | proj _ _ _ h' | const _ _ _ h' => nomatch h'
  | fvar f' as | reuse f' _ _ as _ =>
    simp only [LetValue.fv] at h
    simp only [LetValue.rename, LetValue.fv]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_map_rename_of h)
  | ctor _ as _ | fap _ as _ | pap _ as _ =>
    simp only [LetValue.fv] at h
    simp only [LetValue.rename, LetValue.fv]
    exact mem_map_rename_of h
  | oproj _ y _
  | uproj _ y _
  | sproj _ _ y _
  | reset _ y _
  | box _ y _
  | unbox y _
  | isShared y _ =>
    simp only [LetValue.fv] at h
    simp only [LetValue.rename, LetValue.fv]
    rw [h]

theorem LetValue.typesConst_rename {σ : Ren} {v : LetValue .impure}
    : LetValue.TypesConst (LetValue.rename σ v) ↔ LetValue.TypesConst v := by
  cases v <;> simp [LetValue.rename, LetValue.TypesConst]

/-! ## Parameters -/

theorem withParams_go_iff
    {ps₁ ps₂ : Array (Param .impure)} {x : EqvM Bool} (hsize : ps₂.size = ps₁.size)
    (hc : (∀ p ∈ ps₁.toList, IsConstTy p.type) ∨ ∀ p ∈ ps₂.toList, IsConstTy p.type)
    : ∀ (i : Nat) (σ : FVarIdMap FVarId),
      (withParams.go ps₁ ps₂ x hsize i).run σ = true
        ↔ (∀ j (h : j < ps₁.size), i ≤ j → ps₁[j].type = ps₂[j].type)
          ∧ x.run (insertParams σ (ps₁.toList.drop i) (ps₂.toList.drop i)) = true := by
  intro i
  induction i using withParams.go.induct ps₁ ps₂ hsize with
  | case1 i h₁ h₂ ih =>
    intro σ
    rw [withParams.go.eq_def]
    simp only [h₁, ↓ reduceDIte]
    rw [List.drop_eq_getElem_cons (l := ps₁.toList) (by simpa using h₁),
      List.drop_eq_getElem_cons (l := ps₂.toList) (by simpa using h₂)]
    simp only [insertParams, Array.getElem_toList]
    rw [ReaderT.run_bind, id_bind]
    have hiff : (eqvType ps₁[i].type ps₂[i].type).run σ = true ↔ ps₁[i].type = ps₂[i].type := by
      rcases hc with hc | hc
      · exact eqvType_const_left (hc _ (Array.mem_toList_iff.2 (Array.getElem_mem h₁)))
      · exact eqvType_const_right (hc _ (Array.mem_toList_iff.2 (Array.getElem_mem h₂)))
    by_cases ht : ps₁[i].type = ps₂[i].type
    · rw [hiff.2 ht]
      simp only [id_run, ↓ reduceIte, withFVar_run]
      rw [ih]
      constructor
      · rintro ⟨hj, hx⟩
        refine ⟨fun j hj' hle => ?_, hx⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact hj j hj' hlt
        · exact ht
      · rintro ⟨hj, hx⟩
        exact ⟨fun j hj' hle => hj j hj' (Nat.le_of_lt hle), hx⟩
    · have : (eqvType ps₁[i].type ps₂[i].type).run σ = false := by
        cases he : (eqvType ps₁[i].type ps₂[i].type).run σ
        · rfl
        · exact absurd (hiff.1 he) ht
      rw [this]
      simp only [id_run, Bool.false_eq_true, ↓ reduceIte]
      constructor
      · intro h; simp [id_pure] at h
      · rintro ⟨hj, -⟩; exact absurd (hj i h₁ (Nat.le_refl _)) ht
  | case2 i h₁ =>
    intro σ
    rw [withParams.go.eq_def]
    simp only [h₁, ↓ reduceDIte]
    rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp only [insertParams]
    exact ⟨fun h => ⟨fun j hj hle => absurd hj (by omega), h⟩, fun h => h.2⟩

theorem withParams_iff
    {ps₁ ps₂ : Array (Param .impure)} {x : EqvM Bool} {σ : FVarIdMap FVarId}
    (hc : (∀ p ∈ ps₁.toList, IsConstTy p.type) ∨ ∀ p ∈ ps₂.toList, IsConstTy p.type)
    : (withParams ps₁ ps₂ x).run σ = true
      ↔ ps₂.size = ps₁.size ∧ ps₁.toList.map (·.type) = ps₂.toList.map (·.type)
        ∧ x.run (insertParams σ ps₁.toList ps₂.toList) = true := by
  unfold withParams
  split
  · next hsize =>
      rw [withParams_go_iff hsize hc 0 σ]
      simp only [List.drop_zero, Nat.zero_le, true_imp_iff]
      refine ⟨fun ⟨hj, hx⟩ => ⟨hsize, ?_, hx⟩, fun ⟨_, ht, hx⟩ => ⟨fun j hj => ?_, hx⟩⟩
      · apply List.ext_getElem (by simp [hsize])
        intro j h₁ h₂
        simp only [List.getElem_map, Array.getElem_toList]
        exact hj j (by simpa using h₁)
      · have := congrArg (·[j]?) ht
        simp only [List.getElem?_map, Array.getElem?_toList] at this
        rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem (by omega)] at this
        simpa using this
  · next hsize => simp [id_pure, hsize]

/-! ## Symmetry -/

/--
The invariant of `eqv` in the reverse direction: the binders `B` of the first code are distinct and
distinct from the renamed free variables `F₂` of the second code, and `τ` inverts `σ` on them.
-/
structure SI (σ τ : FVarIdMap FVarId) (F₁ F₂ : FVarId → Prop) (B : List FVarId) : Prop where
  nodup : B.Nodup
  fresh : ∀ y, F₂ y → ren σ y ∉ B
  inv : ∀ y₂ y₁, F₂ y₂ → F₁ y₁ → ren σ y₂ = y₁ → ren τ y₁ = y₂

theorem SI.weaken
    {σ τ : FVarIdMap FVarId} {F₁ F₂ F₁' F₂' : FVarId → Prop} {B B' : List FVarId}
    (h : SI σ τ F₁ F₂ B) (hB : B'.Sublist B) (h₂ : ∀ y, F₂' y → F₂ y) (h₁ : ∀ y, F₁' y → F₁ y)
    : SI σ τ F₁' F₂' B' := ⟨
  h.nodup.sublist hB,
  fun y hy hm => h.fresh y (h₂ y hy) (hB.subset hm),
  fun y₂ y₁ hy₂ hy₁ he => h.inv y₂ y₁ (h₂ y₂ hy₂) (h₁ y₁ hy₁) he
⟩

theorem SI.bind
    {σ τ : FVarIdMap FVarId} {F₁ F₂ F₁' F₂' : FVarId → Prop} {B : List FVarId} {x₁ x₂ : FVarId}
    (h : SI σ τ F₁ F₂ (x₁ :: B)) (h₂ : ∀ y, F₂' y → y ≠ x₂ → F₂ y) (h₁ : ∀ y, F₁' y → y ≠ x₁ → F₁ y)
    : SI (σ.insert x₂ x₁) (τ.insert x₁ x₂) F₁' F₂' B := by
  have hn := h.nodup
  rw [List.nodup_cons] at hn
  refine ⟨hn.2, fun y hy hm => ?_, fun y₂ y₁ hy₂ hy₁ he => ?_⟩
  · rw [ren_insert] at hm
    split at hm
    · exact hn.1 hm
    · next hne => exact h.fresh y (h₂ y hy hne) (List.mem_cons_of_mem _ hm)
  · rw [ren_insert] at he
    split at he
    · next hy => subst hy he; rw [ren_insert]; simp
    · next hne =>
        have hf := h.fresh y₂ (h₂ y₂ hy₂ hne)
        have hne₁ : y₁ ≠ x₁ := fun he' => hf (he ▸ he' ▸ List.mem_cons_self ..)
        rw [ren_insert]
        simp only [hne₁, ite_false]
        exact h.inv y₂ y₁ (h₂ y₂ hy₂ hne) (h₁ y₁ hy₁ hne₁) he

theorem SI.params {σ τ : FVarIdMap FVarId}
    : ∀ {ps₁ ps₂ : List (Param .impure)} {F₁ F₂ F₁' F₂' : FVarId → Prop} {B : List FVarId},
      ps₁.length = ps₂.length → SI σ τ F₁ F₂ (ps₁.map (·.fvarId) ++ B)
        → (∀ y, F₂' y → y ∉ ps₂.map (·.fvarId) → F₂ y)
        → (∀ y, F₁' y → y ∉ ps₁.map (·.fvarId) → F₁ y)
        → SI (insertParams σ ps₁ ps₂) (insertParams τ ps₂ ps₁) F₁' F₂' B
  | [], [], _, _, _, _, _, _, h, h₂, h₁ =>
    h.weaken (.refl _) (fun y hy => h₂ y hy (by simp)) (fun y hy => h₁ y hy (by simp))
  | p₁ :: ps₁, p₂ :: ps₂, F₁, F₂, F₁', F₂', B, hlen, h, h₂, h₁ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [insertParams]
    have hb : SI (σ.insert p₂.fvarId p₁.fvarId) (τ.insert p₁.fvarId p₂.fvarId)
        (fun y => F₁' y ∧ y ∉ ps₁.map (·.fvarId))
        (fun y => F₂' y ∧ y ∉ ps₂.map (·.fvarId))
        (ps₁.map (·.fvarId) ++ B) :=
      SI.bind (x₁ := p₁.fvarId) (x₂ := p₂.fvarId) (by simpa using h)
        (fun y hy hne => h₂ y hy.1 (by simp [hne, hy.2]))
        (fun y hy hne => h₁ y hy.1 (by simp [hne, hy.2]))
    exact SI.params hlen hb (fun y hy hm => ⟨hy, hm⟩) (fun y hy hm => ⟨hy, hm⟩)
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _ => by
    simp at hlen

theorem ListRel.swap {R : α → β → Prop} {S : β → α → Prop}
    : ∀ {l₁ : List α} {l₂ : List β},
      ListRel R l₁ l₂ → (∀ a ∈ l₁, ∀ b ∈ l₂, R a b → S b a) → ListRel S l₂ l₁
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, hs => ⟨
    hs _ List.mem_cons_self _ List.mem_cons_self h.1,
    ListRel.swap h.2 fun a ha b hb => hs a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
  ⟩
  | [], _ :: _, h, _
  | _ :: _, [], h, _ =>
    h.elim

theorem LetValue.rename_symm
    {f g : Ren} {v₁ v₂ : LetValue .impure}
    (h : v₁ = LetValue.rename f v₂) (hinv : ∀ y, LetValue.fv v₂ y → g (f y) = y)
    : v₂ = LetValue.rename g v₁ := by
  rw [h, LetValue.rename_rename, LetValue.rename_id hinv]

theorem Args.rename_symm
    {f g : Ren} {as₁ as₂ : Array (Arg .impure)}
    (h : as₁ = as₂.map (Arg.rename f)) (hinv : ∀ y, .fvar y ∈ as₂ → g (f y) = y)
    : as₂ = as₁.map (Arg.rename g) := by
  rw [h, Args.rename_rename, Args.rename_id hinv]

theorem consts_of_types_eq
    {ps₁ ps₂ : Array (Param .impure)} (ht : ps₁.toList.map (·.type) = ps₂.toList.map (·.type))
    (hc : ∀ p ∈ ps₂.toList, IsConstTy p.type)
    : ∀ p ∈ ps₁.toList, IsConstTy p.type := by
  intro p hp
  have : p.type ∈ ps₂.toList.map (·.type) := ht ▸ List.mem_map_of_mem hp
  obtain ⟨q, hq, he⟩ := List.mem_map.1 this
  exact he ▸ hc q hq

theorem SI.code
    {σ τ : FVarIdMap FVarId} {c₁ c₂ k₁ k₂ : Code .impure}
    (h : SI σ τ (FV c₁) (FV c₂) (Code.binders c₁))
    (hb : (Code.binders k₁).Sublist (Code.binders c₁)) (h₂ : ∀ y, FV k₂ y → FV c₂ y)
    (h₁ : ∀ y, FV k₁ y → FV c₁ y)
    : SI σ τ (FV k₁) (FV k₂) (Code.binders k₁) :=
  h.weaken hb h₂ h₁

theorem SI.var
    {σ τ : FVarIdMap FVarId} {F₁ F₂ : FVarId → Prop} {B : List FVarId} (hi : SI σ τ F₁ F₂ B)
    {x : FVarId} (h₂ : F₂ x) (h₁ : F₁ (ren σ x))
    : x = ren τ (ren σ x) :=
  (hi.inv x _ h₂ h₁ rfl).symm

theorem SI.args
    {σ τ : FVarIdMap FVarId} {F₁ F₂ : FVarId → Prop} {B : List FVarId} (hi : SI σ τ F₁ F₂ B)
    {as₁ as₂ : Array (Arg .impure)} (h₂ : ∀ y, .fvar y ∈ as₂ → F₂ y)
    (h₁ : ∀ y, .fvar y ∈ as₁ → F₁ y) (he : (eqvArgs as₁ as₂).run σ = true)
    : (eqvArgs as₂ as₁).run τ = true := by
  rw [eqvArgs_iff] at he ⊢
  refine Args.rename_symm he fun y hy => (hi.var (h₂ y hy) (h₁ _ ?_)).symm
  exact he ▸ mem_map_rename_of hy

theorem eqvType_symm
    {σ τ : FVarIdMap FVarId} {t₁ t₂ : Expr} (hc : IsConstTy t₂) (h : (eqvType t₁ t₂).run σ = true)
    : (eqvType t₂ t₁).run τ = true :=
  (eqvType_const_left hc).2 ((eqvType_const_right hc).1 h).symm

/--
`eqv` is symmetric on code whose binders do not capture the renamed variables of the other code.
-/
theorem eqv_symm
    (c₁ c₂ : Code .impure) (σ τ : FVarIdMap FVarId)
    (h : (eqv c₁ c₂).run σ = true) (hi : SI σ τ (FV c₁) (FV c₂) (Code.binders c₁))
    (hc : Code.TypesConst c₂)
    : (eqv c₂ c₁).run τ = true := by
  induction h using eqv_induction generalizing τ with unfold_eqv
  | let_ σ d₁ k₁ d₂ k₂ _ ht hv _ ih =>
    obtain ⟨hct, hcv, hck⟩ := hc
    have hv' := (LetValue.eqv_iff hcv).1 hv
    refine ⟨
      eqvType_symm hct ht,
      (LetValue.eqv_iff (hv' ▸ LetValue.typesConst_rename.2 hcv)).2
        (LetValue.rename_symm hv' fun y hy => ?_),
      ?_
    ⟩
    · exact (hi.var (.inl (.inl hy)) (.inl (.inl (hv' ▸ LetValue.fv_rename_of hy)))).symm
    · refine ih _ (SI.bind hi (fun y hy hne => ?_) (fun y hy hne => ?_)) hck
      · rcases hy with hy | hy
        · exact .inl (.inr ⟨hne, hy⟩)
        · exact .inr hy
      · rcases hy with hy | hy
        · exact .inl (.inr ⟨hne, hy⟩)
        · exact .inr hy
  | jp σ decl₁ k₁ decl₂ k₂ _ ht hb _ _ ihb ihk =>
    have hc'
        : IsConstTy decl₂.type ∧ (∀ p ∈ decl₂.params.toList, IsConstTy p.type)
          ∧ Code.TypesConst decl₂.value ∧ Code.TypesConst k₂ := by
      cases decl₂; exact hc
    obtain ⟨hct, hcp, hcb, hck⟩ := hc'
    obtain ⟨hsize, hts, -⟩ := (withParams_iff (.inr hcp)).1 hb
    have hlen : decl₁.params.toList.length = decl₂.params.toList.length := by simp [hsize]
    have hfv₁ := Code.fv_jp decl₁ k₁
    have hfv₂ := Code.fv_jp decl₂ k₂
    have hjfv₁ := Code.jfv_jp decl₁ k₁
    have hjfv₂ := Code.jfv_jp decl₂ k₂
    have hbs := Code.binders_jp decl₁ k₁
    refine ⟨eqvType_symm hct ht, (withParams_iff (.inl hcp)).2 ⟨hsize.symm, hts.symm, ?_⟩, ?_⟩
    · refine ihb _
        (SI.params (F₁ := FV (.jp decl₁ k₁)) (F₂ := FV (.jp decl₂ k₂)) hlen ?_
          (fun y hy hm => ?_)
          (fun y hy hm => ?_))
        hcb
      · refine hi.weaken ?_ (fun _ => id) (fun _ => id)
        rw [hbs]
        exact (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)
      · rcases hy with hy | hy
        · exact .inl ((hfv₂ y).2 (.inl ⟨hm, hy⟩))
        · exact .inr ((hjfv₂ y).2 (.inl hy))
      · rcases hy with hy | hy
        · exact .inl ((hfv₁ y).2 (.inl ⟨hm, hy⟩))
        · exact .inr ((hjfv₁ y).2 (.inl hy))
    · refine ihk _
        (SI.bind (hi.weaken ?_ (fun _ => id) (fun _ => id))
          (fun y hy hne => ?_)
          (fun y hy hne => ?_))
        hck
      · rw [hbs]; exact .cons_cons _ (List.sublist_append_right _ _)
      · rcases hy with hy | hy
        · exact .inl ((hfv₂ y).2 (.inr hy))
        · exact .inr ((hjfv₂ y).2 (.inr ⟨hne, hy⟩))
      · rcases hy with hy | hy
        · exact .inl ((hfv₁ y).2 (.inr hy))
        · exact .inr ((hjfv₁ y).2 (.inr ⟨hne, hy⟩))
  | ret σ x =>
    exact hi.var (.inl rfl) (.inl rfl)
  | unreach σ t₁ t₂ _ ht =>
    exact eqvType_symm hc ht
  | jmp σ j as₁ as₂ _ ha =>
    exact ⟨hi.var (.inr rfl) (.inr rfl), hi.args (fun y hy => .inl hy) (fun y hy => .inl hy) ha⟩
  | cases σ cs₁ cs₂ _ htn hd ht halts ih =>
    obtain ⟨hct, hca⟩ := (Code.typesConst_cases cs₂).1 hc
    have hfv₁ := Code.fv_cases cs₁
    have hfv₂ := Code.fv_cases cs₂
    refine ⟨
      htn.symm,
      hd ▸ hi.var (.inl ((hfv₂ _).2 (.inl rfl))) (.inl ((hfv₁ _).2 (.inl hd.symm))),
      eqvType_symm hct ht,
      ?_
    ⟩
    rw [eqvAlts_run]
    refine ListRel.swap halts fun a ha b hb hab => ?_
    have ha' : a ∈ cs₁.alts := by simpa using (sortAlts_perm cs₁.alts).mem_iff.1 ha
    have hb' : b ∈ cs₂.alts := by simpa using (sortAlts_perm cs₂.alts).mem_iff.1 hb
    have hsub :=
      hi.code (k₁ := a.getCode) (k₂ := b.getCode) (Code.binders_sublist_of_mem ha')
        (fun y hy =>
          hy.imp
            (fun hy => (hfv₂ _).2 (.inr ⟨b, hb', hy⟩))
            (fun hy => (Code.jfv_cases _ _).2 ⟨b, hb', hy⟩))
        (fun y hy =>
          hy.imp
            (fun hy => (hfv₁ _).2 (.inr ⟨a, ha', hy⟩))
            (fun hy => (Code.jfv_cases _ _).2 ⟨a, ha', hy⟩))
    have ih := fun hk => ih a ha' b.getCode hk _ hsub (hca _ hb')
    cases a <;> cases b
      <;> simp only [altEqvB, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, Alt.getCode]
        at hab ih ⊢
    all_goals first | contradiction | exact ⟨hab.1.symm, ih hab.2⟩ | exact ih hab
  | sset σ x i o y t₁ t₂ k₁ k₂ _ _ _ ht _ ih =>
    exact ⟨hi.var (.inl (.inl rfl)) (.inl (.inl rfl)),
      hi.var (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))), eqvType_symm hc.1 ht,
      ih _ (hi.code (.refl _) (fun _ hy => hy.imp (.inr ∘ .inr) id)
        (fun _ hy => hy.imp (.inr ∘ .inr) id)) hc.2⟩
  | uset σ x i y k₁ k₂ _ _ _ _ ih =>
    exact ⟨hi.var (.inl (.inl rfl)) (.inl (.inl rfl)),
      hi.var (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))),
      ih _ (hi.code (.refl _) (fun _ hy => hy.imp (.inr ∘ .inr) id)
        (fun _ hy => hy.imp (.inr ∘ .inr) id)) hc⟩
  | oset σ x i a₁ a₂ k₁ k₂ _ _ _ ha _ ih =>
    have ha := hi.args (as₁ := #[a₁]) (as₂ := #[a₂])
      (fun _ hy => by simp at hy; subst hy; exact .inl (.inr (.inl rfl)))
      (fun _ hy => by simp at hy; subst hy; exact .inl (.inr (.inl rfl)))
      (by rw [eqvArgs_run]; exact ⟨ha, trivial⟩)
    rw [eqvArgs_run] at ha
    exact ⟨hi.var (.inl (.inl rfl)) (.inl (.inl rfl)), ha.1,
      ih _ (hi.code (.refl _) (fun _ hy => hy.imp (.inr ∘ .inr) id)
        (fun _ hy => hy.imp (.inr ∘ .inr) id)) hc⟩
  | setTag _ _ _ _ _ _ _ _ _ ih
  | del _ _ _ _ _ _ _ _ ih
  | inc _ _ _ _ _ _ _ _ _ _ _ ih
  | dec _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨hi.var (.inl (.inl rfl)) (.inl (.inl rfl)),
      ih _ (hi.code (.refl _) (fun _ hy => hy.imp .inr id) (fun _ hy => hy.imp .inr id)) hc⟩
  | letValues σ ps₁ ps₂ f as₁ as₂ k₁ k₂ _ _ _ ha hwp _ ih =>
    obtain ⟨hcp, hck⟩ := hc
    obtain ⟨hsize, hts, -⟩ := (withParams_iff (.inr hcp)).1 hwp
    have hlen : ps₁.toList.length = ps₂.toList.length := by simp [hsize]
    refine ⟨
      hi.args (fun y hy => .inl (.inl hy)) (fun y hy => .inl (.inl hy)) ha,
      (withParams_iff (.inl hcp)).2 ⟨hsize.symm, hts.symm, ?_⟩
    ⟩
    refine ih _
      (SI.params hlen hi
        (fun y hy hm => by rcases hy with hy | hy; exact .inl (.inr ⟨hm, hy⟩); exact .inr hy)
        (fun y hy hm => by rcases hy with hy | hy; exact .inl (.inr ⟨hm, hy⟩); exact .inr hy))
      hck
  | returnValues σ as₁ as₂ _ _ _ ha =>
    exact hi.args (fun y hy => .inl hy) (fun y hy => .inl hy) ha

theorem LetValue.typesConst_of_eqv
    {σ : FVarIdMap FVarId} {v₂ v₃ : LetValue .impure}
    (h : (eqvLetValue v₂ v₃).run σ = true) (hc : LetValue.TypesConst v₂)
    : LetValue.TypesConst v₃ := by
  cases v₃ with
  | box ty₃ y₃ _ =>
    cases v₂ <;> simp only [eqvLetValue, andM_run, ReaderT.run_pure, id_pure, id_bool_eq,
        Bool.and_eq_true, Bool.false_eq_true]
      at h
    simp only [LetValue.TypesConst] at hc ⊢
    exact ((eqvType_const_left hc).1 h.1) ▸ hc
  | _ => trivial

/-! ## Transitivity -/

/--
The invariant of composing `eqv` from `c₁` to `c₂` under `σ` with `eqv` from `c₂` to `c₃` under
`σ'`: the binders `B` of the middle code are distinct and distinct from the renamed free variables
`F₃` of the last code, and `σ''` is the composition on them.
-/
structure TI (σ σ' σ'' : FVarIdMap FVarId) (F₂ F₃ : FVarId → Prop) (B : List FVarId) : Prop where
  nodup : B.Nodup
  fresh : ∀ y, F₃ y → ren σ' y ∉ B
  inv : ∀ y₃ y₂, F₃ y₃ → F₂ y₂ → ren σ' y₃ = y₂ → ren σ'' y₃ = ren σ y₂

theorem TI.weaken
    {σ σ' σ'' : FVarIdMap FVarId} {F₂ F₃ F₂' F₃' : FVarId → Prop} {B B' : List FVarId}
    (h : TI σ σ' σ'' F₂ F₃ B) (hB : B'.Sublist B) (h₃ : ∀ y, F₃' y → F₃ y) (h₂ : ∀ y, F₂' y → F₂ y)
    : TI σ σ' σ'' F₂' F₃' B' := ⟨
  h.nodup.sublist hB,
  fun y hy hm => h.fresh y (h₃ y hy) (hB.subset hm),
  fun y₃ y₂ hy₃ hy₂ he => h.inv y₃ y₂ (h₃ y₃ hy₃) (h₂ y₂ hy₂) he
⟩

theorem TI.bind
    {σ σ' σ'' : FVarIdMap FVarId} {F₂ F₃ F₂' F₃' : FVarId → Prop} {B : List FVarId}
    {x₁ x₂ x₃ : FVarId} (h : TI σ σ' σ'' F₂ F₃ (x₂ :: B)) (h₃ : ∀ y, F₃' y → y ≠ x₃ → F₃ y)
    (h₂ : ∀ y, F₂' y → y ≠ x₂ → F₂ y)
    : TI (σ.insert x₂ x₁) (σ'.insert x₃ x₂) (σ''.insert x₃ x₁) F₂' F₃' B := by
  have hn := h.nodup
  rw [List.nodup_cons] at hn
  refine ⟨hn.2, fun y hy hm => ?_, fun y₃ y₂ hy₃ hy₂ he => ?_⟩
  · rw [ren_insert] at hm
    split at hm
    · exact hn.1 hm
    · next hne => exact h.fresh y (h₃ y hy hne) (List.mem_cons_of_mem _ hm)
  · rw [ren_insert] at he
    split at he
    · next hy => subst hy he; simp [ren_insert]
    · next hne =>
        have hf := h.fresh y₃ (h₃ y₃ hy₃ hne)
        have hne₂ : y₂ ≠ x₂ := fun he' => hf (he ▸ he' ▸ List.mem_cons_self ..)
        rw [ren_insert, ren_insert]
        simp only [hne, hne₂, ite_false]
        exact h.inv y₃ y₂ (h₃ y₃ hy₃ hne) (h₂ y₂ hy₂ hne₂) he

theorem TI.params {σ σ' σ'' : FVarIdMap FVarId}
    : ∀ {ps₁ ps₂ ps₃ : List (Param .impure)} {F₂ F₃ F₂' F₃' : FVarId → Prop} {B : List FVarId},
      ps₁.length = ps₂.length → ps₂.length = ps₃.length
        → TI σ σ' σ'' F₂ F₃ (ps₂.map (·.fvarId) ++ B) → (∀ y, F₃' y → y ∉ ps₃.map (·.fvarId) → F₃ y)
        → (∀ y, F₂' y → y ∉ ps₂.map (·.fvarId) → F₂ y)
        → TI (insertParams σ ps₁ ps₂) (insertParams σ' ps₂ ps₃) (insertParams σ'' ps₁ ps₃) F₂' F₃' B
  | [], [], [], _, _, _, _, _, _, _, h, h₃, h₂ =>
    h.weaken (.refl _) (fun y hy => h₃ y hy (by simp)) (fun y hy => h₂ y hy (by simp))
  | p₁ :: ps₁, p₂ :: ps₂, p₃ :: ps₃, F₂, F₃, F₂', F₃', B, hl₁, hl₂, h, h₃, h₂ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₁ hl₂
    simp only [insertParams]
    have hb : TI (σ.insert p₂.fvarId p₁.fvarId) (σ'.insert p₃.fvarId p₂.fvarId)
        (σ''.insert p₃.fvarId p₁.fvarId)
        (fun y => F₂' y ∧ y ∉ ps₂.map (·.fvarId))
        (fun y => F₃' y ∧ y ∉ ps₃.map (·.fvarId))
        (ps₂.map (·.fvarId) ++ B) :=
      TI.bind (by simpa using h)
        (fun y hy hne => h₃ y hy.1 (by simp [hne, hy.2]))
        (fun y hy hne => h₂ y hy.1 (by simp [hne, hy.2]))
    exact TI.params hl₁ hl₂ hb (fun y hy hm => ⟨hy, hm⟩) (fun y hy hm => ⟨hy, hm⟩)
  | [], _ :: _, _, _, _, _, _, _, hl₁, _, _, _, _
  | _ :: _, [], _, _, _, _, _, _, hl₁, _, _, _, _ => by
    simp at hl₁
  | [], [], _ :: _, _, _, _, _, _, _, hl₂, _, _, _
  | _ :: _, _ :: _, [], _, _, _, _, _, _, hl₂, _, _, _ => by
    simp at hl₂

theorem ListRel.trans' {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ},
      ListRel R l₁ l₂ → ListRel S l₂ l₃ → (∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, R a b → S b c → T a c)
        → ListRel T l₁ l₃
  | [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h₁, h₂, ht => ⟨
    ht _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self h₁.1 h₂.1,
    ListRel.trans' h₁.2 h₂.2 fun a ha b hb c hc =>
      ht a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
  ⟩
  | [], _ :: _, _, h, _, _
  | _ :: _, [], _, h, _, _ =>
    h.elim
  | _, [], _ :: _, _, h, _
  | _, _ :: _, [], _, h, _ =>
    h.elim

theorem LetValue.rename_trans
    {f g k : Ren} {v₁ v₂ v₃ : LetValue .impure} (h₁ : v₁ = LetValue.rename f v₂)
    (h₂ : v₂ = LetValue.rename g v₃) (hk : ∀ y, LetValue.fv v₃ y → f (g y) = k y)
    : v₁ = LetValue.rename k v₃ := by
  rw [h₁, h₂, LetValue.rename_rename, LetValue.rename_congr hk]

theorem Args.rename_trans
    {f g k : Ren} {as₁ as₂ as₃ : Array (Arg .impure)} (h₁ : as₁ = as₂.map (Arg.rename f))
    (h₂ : as₂ = as₃.map (Arg.rename g)) (hk : ∀ y, .fvar y ∈ as₃ → f (g y) = k y)
    : as₁ = as₃.map (Arg.rename k) := by
  rw [h₁, h₂, Args.rename_rename, Args.rename_congr hk]

theorem TI.code
    {σ σ' σ'' : FVarIdMap FVarId} {c₂ c₃ k₂ k₃ : Code .impure}
    (h : TI σ σ' σ'' (FV c₂) (FV c₃) (Code.binders c₂))
    (hb : (Code.binders k₂).Sublist (Code.binders c₂)) (h₃ : ∀ y, FV k₃ y → FV c₃ y)
    (h₂ : ∀ y, FV k₂ y → FV c₂ y)
    : TI σ σ' σ'' (FV k₂) (FV k₃) (Code.binders k₂) :=
  h.weaken hb h₃ h₂

theorem TI.var
    {σ σ' σ'' : FVarIdMap FVarId} {F₂ F₃ : FVarId → Prop} {B : List FVarId}
    (hi : TI σ σ' σ'' F₂ F₃ B)
    {x₁ x₃ : FVarId} (h₃ : F₃ x₃) (h₂ : F₂ (ren σ' x₃)) (h₁ : x₁ = ren σ (ren σ' x₃))
    : x₁ = ren σ'' x₃ :=
  h₁.trans (hi.inv x₃ _ h₃ h₂ rfl).symm

theorem TI.args
    {σ σ' σ'' : FVarIdMap FVarId} {F₂ F₃ : FVarId → Prop} {B : List FVarId}
    (hi : TI σ σ' σ'' F₂ F₃ B)
    {as₁ as₂ as₃ : Array (Arg .impure)}
    (h₃ : ∀ y, .fvar y ∈ as₃ → F₃ y) (h₂ : ∀ y, .fvar y ∈ as₂ → F₂ y)
    (e₁ : (eqvArgs as₁ as₂).run σ = true) (e₂ : (eqvArgs as₂ as₃).run σ' = true)
    : (eqvArgs as₁ as₃).run σ'' = true := by
  rw [eqvArgs_iff] at e₁ e₂ ⊢
  refine Args.rename_trans e₁ e₂ fun y hy => (hi.inv y _ (h₃ y hy) (h₂ _ ?_) rfl).symm
  exact e₂ ▸ mem_map_rename_of hy

theorem eqvType_trans
    {σ σ' σ'' : FVarIdMap FVarId} {t₁ t₂ t₃ : Expr}
    (hc : IsConstTy t₂) (e₁ : (eqvType t₁ t₂).run σ = true) (e₂ : (eqvType t₂ t₃).run σ' = true)
    : (eqvType t₁ t₃).run σ'' = true := by
  have e₁ := (eqvType_const_right hc).1 e₁
  have e₂ := (eqvType_const_left hc).1 e₂
  subst e₁ e₂
  exact (eqvType_const_right hc).2 rfl

/--
`eqv` is transitive on code whose middle code does not bind the renamed free variables of the last
one.
-/
theorem eqv_trans
    (c₂ c₁ c₃ : Code .impure) (σ σ' σ'' : FVarIdMap FVarId) (h₁ : (eqv c₁ c₂).run σ = true)
    (h₂ : (eqv c₂ c₃).run σ' = true) (hi : TI σ σ' σ'' (FV c₂) (FV c₃) (Code.binders c₂))
    (hc : Code.TypesConst c₂)
    : (eqv c₁ c₃).run σ'' = true := by
  induction h₂ using eqv_induction generalizing
    c₁ σ σ'' with (cases c₁ <;> unfold_eqv at h₁ <;> unfold_eqv)
  | let_ σ' d₂ k₂ d₃ k₃ _ ht₂ hv₂ _ ih =>
    obtain ⟨ht₁, hv₁, hk₁⟩ := h₁
    obtain ⟨hct, hcv, hck⟩ := hc
    have hv₁' := (LetValue.eqv_iff hcv).1 hv₁
    have hcv₃ := LetValue.typesConst_of_eqv hv₂ hcv
    have hv₂' := (LetValue.eqv_iff hcv₃).1 hv₂
    refine ⟨
      eqvType_trans hct ht₁ ht₂,
      (LetValue.eqv_iff hcv₃).2 (LetValue.rename_trans hv₁' hv₂' fun y hy => ?_),
      ?_
    ⟩
    · exact (hi.inv y _ (.inl (.inl hy)) (.inl (.inl (hv₂' ▸ LetValue.fv_rename_of hy))) rfl).symm
    · refine ih _ _ _ hk₁ (TI.bind hi (fun y hy hne => ?_) (fun y hy hne => ?_)) hck
      · rcases hy with hy | hy
        · exact .inl (.inr ⟨hne, hy⟩)
        · exact .inr hy
      · rcases hy with hy | hy
        · exact .inl (.inr ⟨hne, hy⟩)
        · exact .inr hy
  | jp σ' decl₂ k₂ decl₃ k₃ _ ht₂ hb₂ _ _ ihb ihk =>
    rename_i decl₁ k₁
    obtain ⟨ht₁, hb₁, hk₁⟩ := h₁
    have hc'
        : IsConstTy decl₂.type ∧ (∀ p ∈ decl₂.params.toList, IsConstTy p.type)
          ∧ Code.TypesConst decl₂.value ∧ Code.TypesConst k₂ := by
      cases decl₂; exact hc
    obtain ⟨hct, hcp, hcb, hck⟩ := hc'
    obtain ⟨hs₁, hts₁, hb₁⟩ := (withParams_iff (.inr hcp)).1 hb₁
    obtain ⟨hs₂, hts₂, -⟩ := (withParams_iff (.inl hcp)).1 hb₂
    have hl₁ : decl₁.params.toList.length = decl₂.params.toList.length := by simp [hs₁]
    have hl₂ : decl₂.params.toList.length = decl₃.params.toList.length := by simp [hs₂]
    have hfv₂ := Code.fv_jp decl₂ k₂
    have hfv₃ := Code.fv_jp decl₃ k₃
    have hjfv₂ := Code.jfv_jp decl₂ k₂
    have hjfv₃ := Code.jfv_jp decl₃ k₃
    have hbs := Code.binders_jp decl₂ k₂
    refine ⟨
      eqvType_trans hct ht₁ ht₂,
      (withParams_iff (.inr (consts_of_types_eq hts₂.symm hcp))).2 ⟨by omega, hts₁.trans hts₂, ?_⟩,
      ?_
    ⟩
    · refine ihb _ _ _ hb₁
        (TI.params (F₂ := FV (.jp decl₂ k₂)) (F₃ := FV (.jp decl₃ k₃)) hl₁ hl₂ ?_
          (fun y hy hm => ?_)
          (fun y hy hm => ?_))
        hcb
      · refine hi.weaken ?_ (fun _ => id) (fun _ => id)
        rw [hbs]
        exact (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)
      · rcases hy with hy | hy
        · exact .inl ((hfv₃ y).2 (.inl ⟨hm, hy⟩))
        · exact .inr ((hjfv₃ y).2 (.inl hy))
      · rcases hy with hy | hy
        · exact .inl ((hfv₂ y).2 (.inl ⟨hm, hy⟩))
        · exact .inr ((hjfv₂ y).2 (.inl hy))
    · refine ihk _ _ _ hk₁
        (TI.bind (hi.weaken ?_ (fun _ => id) (fun _ => id))
          (fun y hy hne => ?_)
          (fun y hy hne => ?_))
        hck
      · rw [hbs]; exact .cons_cons _ (List.sublist_append_right _ _)
      · rcases hy with hy | hy
        · exact .inl ((hfv₃ y).2 (.inr hy))
        · exact .inr ((hjfv₃ y).2 (.inr ⟨hne, hy⟩))
      · rcases hy with hy | hy
        · exact .inl ((hfv₂ y).2 (.inr hy))
        · exact .inr ((hjfv₂ y).2 (.inr ⟨hne, hy⟩))
  | ret σ' x =>
    exact hi.var (.inl rfl) (.inl rfl) h₁
  | unreach σ' t₂ t₃ _ ht₂ =>
    exact eqvType_trans hc h₁ ht₂
  | jmp σ' j as₂ as₃ _ ha₂ =>
    exact ⟨
      hi.var (.inr rfl) (.inr rfl) h₁.1,
      hi.args (fun y hy => .inl hy) (fun y hy => .inl hy) h₁.2 ha₂
    ⟩
  | cases σ' cs₂ cs₃ _ htn₂ hd₂ ht₂ halts₂ ih =>
    rename_i cs₁
    obtain ⟨htn₁, hd₁, ht₁, halts₁⟩ := h₁
    obtain ⟨hct, hca⟩ := (Code.typesConst_cases cs₂).1 hc
    refine ⟨
      htn₁.trans htn₂,
      hi.var (.inl ((Code.fv_cases _ _).2 (.inl rfl)))
        (.inl ((Code.fv_cases _ _).2 (.inl hd₂.symm))) (hd₂ ▸ hd₁),
      eqvType_trans hct ht₁ ht₂,
      ?_
    ⟩
    rw [eqvAlts_run] at halts₁ ⊢
    refine ListRel.trans' halts₁ halts₂ fun a _ b hb c hc' hab hbc => ?_
    have hb' : b ∈ cs₂.alts := by simpa using (sortAlts_perm cs₂.alts).mem_iff.1 hb
    have hc'' : c ∈ cs₃.alts := by simpa using (sortAlts_perm cs₃.alts).mem_iff.1 hc'
    have hsub :=
      hi.code (k₂ := b.getCode) (k₃ := c.getCode) (Code.binders_sublist_of_mem hb')
        (fun y hy =>
          hy.imp
            (fun hy => (Code.fv_cases _ _).2 (.inr ⟨c, hc'', hy⟩))
            (fun hy => (Code.jfv_cases _ _).2 ⟨c, hc'', hy⟩))
        (fun y hy =>
          hy.imp
            (fun hy => (Code.fv_cases _ _).2 (.inr ⟨b, hb', hy⟩))
            (fun hy => (Code.jfv_cases _ _).2 ⟨b, hb', hy⟩))
    have ih := fun hbc hab => ih b hb' c.getCode hbc a.getCode σ σ'' hab hsub (hca _ hb')
    cases a <;> cases b <;> cases c
      <;> simp only [altEqvB, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, Alt.getCode]
        at hab hbc ih ⊢
    all_goals first | contradiction | exact ⟨hab.1.trans hbc.1, ih hbc.2 hab.2⟩ | exact ih hbc hab
  | sset σ' x i o y t₂ t₃ k₂ k₃ _ _ _ ht₂ _ ih =>
    obtain ⟨hi₁, ho₁, hx₁, hy₁, ht₁, hk₁⟩ := h₁
    exact ⟨hi₁, ho₁, hi.var (.inl (.inl rfl)) (.inl (.inl rfl)) hx₁,
      hi.var (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))) hy₁, eqvType_trans hc.1 ht₁ ht₂,
      ih _ _ _ hk₁ (hi.code (.refl _) (fun _ hy => hy.imp (.inr ∘ .inr) id)
        (fun _ hy => hy.imp (.inr ∘ .inr) id)) hc.2⟩
  | uset σ' x i y k₂ k₃ _ _ _ _ ih =>
    obtain ⟨hi₁, hx₁, hy₁, hk₁⟩ := h₁
    exact ⟨hi₁, hi.var (.inl (.inl rfl)) (.inl (.inl rfl)) hx₁,
      hi.var (.inl (.inr (.inl rfl))) (.inl (.inr (.inl rfl))) hy₁,
      ih _ _ _ hk₁ (hi.code (.refl _) (fun _ hy => hy.imp (.inr ∘ .inr) id)
        (fun _ hy => hy.imp (.inr ∘ .inr) id)) hc⟩
  | oset σ' x i a₂ a₃ k₂ k₃ _ _ _ ha₂ _ ih =>
    rename_i _ _ a₁ _ _
    obtain ⟨hi₁, hx₁, ha₁, hk₁⟩ := h₁
    have ha := hi.args (as₁ := #[a₁]) (as₂ := #[a₂]) (as₃ := #[a₃])
      (fun _ hy => by simp at hy; subst hy; exact .inl (.inr (.inl rfl)))
      (fun _ hy => by simp at hy; subst hy; exact .inl (.inr (.inl rfl)))
      (by rw [eqvArgs_run]; exact ⟨ha₁, trivial⟩) (by rw [eqvArgs_run]; exact ⟨ha₂, trivial⟩)
    rw [eqvArgs_run] at ha
    exact ⟨hi₁, hi.var (.inl (.inl rfl)) (.inl (.inl rfl)) hx₁, ha.1,
      ih _ _ _ hk₁ (hi.code (.refl _) (fun _ hy => hy.imp (.inr ∘ .inr) id)
        (fun _ hy => hy.imp (.inr ∘ .inr) id)) hc⟩
  | setTag _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨h₁.1, hi.var (.inl (.inl rfl)) (.inl (.inl rfl)) h₁.2.1,
      ih _ _ _ h₁.2.2 (hi.code (.refl _) (fun _ hy => hy.imp .inr id) (fun _ hy => hy.imp .inr id))
        hc⟩
  | del _ _ _ _ _ _ _ _ ih =>
    exact ⟨hi.var (.inl (.inl rfl)) (.inl (.inl rfl)) h₁.1,
      ih _ _ _ h₁.2 (hi.code (.refl _) (fun _ hy => hy.imp .inr id) (fun _ hy => hy.imp .inr id))
        hc⟩
  | inc _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨a₁, b₁, d₁, hx₁, hk₁⟩ := h₁
    exact ⟨a₁, b₁, d₁, hi.var (.inl (.inl rfl)) (.inl (.inl rfl)) hx₁,
      ih _ _ _ hk₁ (hi.code (.refl _) (fun _ hy => hy.imp .inr id) (fun _ hy => hy.imp .inr id))
        hc⟩
  | dec _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨a₁, b₁, d₁, e₁, hx₁, hk₁⟩ := h₁
    exact ⟨a₁, b₁, d₁, e₁, hi.var (.inl (.inl rfl)) (.inl (.inl rfl)) hx₁,
      ih _ _ _ hk₁ (hi.code (.refl _) (fun _ hy => hy.imp .inr id) (fun _ hy => hy.imp .inr id))
        hc⟩
  | letValues σ' ps₂ ps₃ f as₂ as₃ k₂ k₃ _ _ _ ha₂ hwp₂ _ ih =>
    rename_i ps₁ f₁ as₁ k₁ _
    obtain ⟨rfl, ha₁, hwp₁⟩ := h₁
    obtain ⟨hcp, hck⟩ := hc
    obtain ⟨hs₁, hts₁, hk₁⟩ := (withParams_iff (.inr hcp)).1 hwp₁
    obtain ⟨hs₂, hts₂, -⟩ := (withParams_iff (.inl hcp)).1 hwp₂
    have hl₁ : ps₁.toList.length = ps₂.toList.length := by simp [hs₁]
    have hl₂ : ps₂.toList.length = ps₃.toList.length := by simp [hs₂]
    refine ⟨
      rfl,
      hi.args (fun y hy => .inl (.inl hy)) (fun y hy => .inl (.inl hy)) ha₁ ha₂,
      (withParams_iff (.inr (consts_of_types_eq hts₂.symm hcp))).2 ⟨by omega, hts₁.trans hts₂, ?_⟩
    ⟩
    refine ih _ _ _ hk₁
      (TI.params hl₁ hl₂ hi
        (fun y hy hm => by rcases hy with hy | hy; exact .inl (.inr ⟨hm, hy⟩); exact .inr hy)
        (fun y hy hm => by rcases hy with hy | hy; exact .inl (.inr ⟨hm, hy⟩); exact .inr hy))
      hck
  | returnValues σ' as₂ as₃ _ _ _ ha₂ =>
    exact hi.args (fun y hy => .inl hy) (fun y hy => .inl hy) h₁ ha₂

end Lean.Compiler.LCNF.AlphaEqv
