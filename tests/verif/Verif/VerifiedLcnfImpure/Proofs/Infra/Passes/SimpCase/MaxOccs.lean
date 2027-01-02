module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaSymm
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
The alternative that `getMaxOccs` picks is the first of the alternatives that are alpha-equivalent
to it, so `addDefaultAlt` keeps its code (and only erases the codes of later equivalent
alternatives).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem AlphaEqv

theorem length_filter_le_of_mem
    {α : Type} (l : List α) (p q : α → Bool) (hqp : ∀ y ∈ l, q y = true → p y = true)
    : (l.filter q).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have ih := ih fun y hy => hqp y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons]
    cases hq : q b <;> cases hp : p b <;> simp
      <;> first | omega | (have := hqp b List.mem_cons_self hq; simp_all)

theorem length_filter_lt
    {α : Type} (l : List α) (p q : α → Bool) (hqp : ∀ y ∈ l, q y = true → p y = true)
    (h : ∃ y ∈ l, p y = true ∧ q y = false)
    : (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    have hle := length_filter_le_of_mem l p q fun y hy => hqp y (List.mem_cons_of_mem _ hy)
    obtain ⟨y, hy, hpy, hqy⟩ := h
    simp only [List.filter_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [hpy, hqy]; simp; omega
    · grind

/-- The later alternatives of `alts` whose codes are alpha-equivalent to the code of `alts[i]`. -/
def LaterEqv (alts : Array (Alt .impure)) (i k : Nat) : Bool :=
  decide (i < k) && (alts[k]!.getCode.alphaEqv alts[i]!.getCode)

theorem forIn'_count' (l : List Nat) (q : Nat → Bool) (init : Nat)
    : (forIn' l init fun a _ acc =>
          if q a = true then pure (ForInStep.yield (acc + 1)) else pure (ForInStep.yield acc)
        : Id Nat).run
      = init + (l.filter q).length := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn'_cons]
    cases hq : q a
    · simp only [hq, Bool.false_eq_true, ↓ reduceIte, List.filter_cons]
      exact ih init
    · grind

theorem filter_rco_length (n i : Nat) (q : Nat → Bool)
    : (((i + 1)...n).toList.filter q).length
      = ((List.range n).filter fun k => decide (i < k) && q k).length := by
  by_cases hi : i + 1 ≤ n
  · have hr : List.range n = List.range' 0 (i + 1) ++ List.range' (i + 1) (n - (i + 1)) := by
      have := @List.range'_append_1 0 (i + 1) (n - (i + 1))
      simp only [Nat.zero_add] at this
      rw [this, List.range_eq_range']
      congr 1
      omega
    have ht : ((i + 1)...n).toList = List.range' (i + 1) (n - (i + 1)) := by
      rw [List.range'_eq_toList_rco]; congr; omega
    rw [hr, ht, List.filter_append, List.length_append]
    have h₀ : (List.range' 0 (i + 1)).filter (fun k => decide (i < k) && q k) = [] := by
      grind [List.filter_eq_nil_iff, List.mem_range']
    rw [h₀, List.length_nil, Nat.zero_add]
    congr 1
    apply List.filter_congr
    intro k hk
    simp only [List.mem_range'] at hk
    simp
    omega
  · have h₁ : ((i + 1)...n).toList = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro k hk
      simp only [Std.Rco.mem_toList_iff_mem, Std.Rco.mem_iff] at hk
      omega
    rw [h₁]
    symm
    simp only [List.filter_nil, List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro k hk hik
    omega

theorem getNumOccsOf_eq (alts : Array (Alt .impure)) (i : Nat)
    : getMaxOccs.getNumOccsOf alts i
      = 1 + ((List.range alts.size).filter (LaterEqv alts i)).length := by
  unfold getMaxOccs.getNumOccsOf
  simp only [Std.Rco.forIn'_eq_forIn'_toList, Id.run_bind, Id.run_pure]
  simp only [show ∀ a (h : a < alts.size), alts[a] = alts[a]! from fun a h =>
    (getElem!_pos alts a h).symm]
  rw [forIn'_count', filter_rco_length]
  rfl

theorem forIn'_max
    {α : Type} {l : List Nat} (o : Nat → Nat) (g : (k : Nat) → k ∈ l → α) (init : α × Nat)
    : let r :=
        (forIn' l init fun a ha acc =>
            if acc.snd < o a then
              pure (ForInStep.yield (g a ha, o a))
            else
              pure (ForInStep.yield (acc.fst, acc.snd))
          : Id (α × Nat)).run
      (r = init ∨ ∃ k hk, r = (g k hk, o k)) ∧ init.2 ≤ r.2 ∧ ∀ k ∈ l, o k ≤ r.2 := by
  induction l generalizing init with
  | nil => exact ⟨.inl rfl, Nat.le_refl _, fun k hk => by simp at hk⟩
  | cons a l ih =>
    simp only
    rw [List.forIn'_cons]
    by_cases ho : init.2 < o a
    · simp only [ho, ↓ reduceIte, Id.run_bind, Id.run_pure]
      obtain ⟨h₁, h₂, h₃⟩ :=
        ih (fun k hk => g k (List.mem_cons_of_mem _ hk)) (g a List.mem_cons_self, o a)
      refine ⟨?_, by simp at h₂; omega, fun k hk => ?_⟩
      · rcases h₁ with h | ⟨k, hk, h⟩
        · exact .inr ⟨a, List.mem_cons_self, h⟩
        · exact .inr ⟨k, List.mem_cons_of_mem _ hk, h⟩
      · rcases List.mem_cons.1 hk with rfl | hk
        · simpa using h₂
        · exact h₃ k hk
    · simp only [ho, ↓ reduceIte, Id.run_bind, Id.run_pure]
      obtain ⟨h₁, h₂, h₃⟩ := ih (fun k hk => g k (List.mem_cons_of_mem _ hk)) (init.1, init.2)
      refine ⟨?_, h₂, fun k hk => ?_⟩
      · rcases h₁ with h | ⟨k, hk, h⟩
        · exact .inl h
        · exact .inr ⟨k, List.mem_cons_of_mem _ hk, h⟩
      · rcases List.mem_cons.1 hk with rfl | hk
        · simp at h₂; omega
        · exact h₃ k hk

theorem getMaxOccs_eq (alts : Array (Alt .impure))
    : getMaxOccs alts
      = (forIn' (1...alts.size).toList (alts[0]!, getMaxOccs.getNumOccsOf alts 0) fun a ha acc =>
          if acc.snd < getMaxOccs.getNumOccsOf alts a then
            pure (ForInStep.yield (
              alts[a]'(by simp only [Std.Rco.mem_toList_iff_mem, Std.Rco.mem_iff] at ha; omega),
              getMaxOccs.getNumOccsOf alts a
            ))
          else
            pure (ForInStep.yield (acc.fst, acc.snd))
        : Id _).run := by
  unfold getMaxOccs
  simp only [Std.Rco.forIn'_eq_forIn'_toList, Id.run_bind, Id.run_pure, gt_iff_lt]

/-- `getMaxOccs` picks an alternative `alts[i]` that occurs at least as often as every other one. -/
theorem getMaxOccs_spec {alts : Array (Alt .impure)} (h : 0 < alts.size)
    : ∃ i, ∃ hi : i < alts.size,
      getMaxOccs alts = (alts[i], getMaxOccs.getNumOccsOf alts i)
        ∧ ∀ j < alts.size, getMaxOccs.getNumOccsOf alts j ≤ getMaxOccs.getNumOccsOf alts i := by
  rw [getMaxOccs_eq]
  obtain ⟨h₁, h₂, h₃⟩ :=
    forIn'_max (l := (1...alts.size).toList) (getMaxOccs.getNumOccsOf alts)
      (fun k hk =>
        alts[k]'(by simp only [Std.Rco.mem_toList_iff_mem, Std.Rco.mem_iff] at hk; omega))
      (alts[0]!, getMaxOccs.getNumOccsOf alts 0)
  generalize (forIn' (1...alts.size).toList _ _ : Id _).run = r at h₁ h₂ h₃ ⊢
  have hmem : ∀ j, 0 < j → j < alts.size → j ∈ (1...alts.size).toList := fun j hj hj' => by
    simp only [Std.Rco.mem_toList_iff_mem, Std.Rco.mem_iff]; omega
  rcases h₁ with rfl | ⟨k, hk, rfl⟩ <;> grind

theorem KnownImpureTy.isConstTy {ty : Expr} (h : KnownImpureTy ty) : IsConstTy ty := by
  rcases h with rfl | rfl | rfl | rfl | rfl | h
  any_goals exact ⟨_, _, rfl⟩
  unfold ScalarTy.ofExpr? at h
  split at h <;> first | exact ⟨_, _, rfl⟩ | simp at h

mutual

theorem Code.ImpureTypesKnown.typesConst
    : ∀ {c : Code .impure}, Code.ImpureTypesKnown c → AlphaEqv.Code.TypesConst c
  | .let d k, h => ⟨
    KnownImpureTy.isConstTy h.1.1,
    by
      have := h.1.2
      revert this
      cases d.value <;> simp [LetValue.ImpureTypesKnown, LetValue.TypesConst]
      exact KnownImpureTy.isConstTy,
    Code.ImpureTypesKnown.typesConst (c := k) h.2
  ⟩
  | .jp ⟨_, _, ps, _, b⟩ k, h => ⟨
    KnownImpureTy.isConstTy h.1.1,
    fun p hp => KnownImpureTy.isConstTy (h.1.2 p hp),
    Code.ImpureTypesKnown.typesConst (c := b) h.2.1,
    Code.ImpureTypesKnown.typesConst (c := k) h.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    ⟨KnownImpureTy.isConstTy h.1, Alts.ImpureTypesKnown.typesConst (alts := alts) h.2⟩
  | .unreach _, h =>
    KnownImpureTy.isConstTy h
  | .sset _ _ _ _ _ k _, h =>
    ⟨KnownImpureTy.isConstTy h.1, Code.ImpureTypesKnown.typesConst (c := k) h.2⟩
  | .letValues ps _ _ k _, h =>
    ⟨fun p hp => KnownImpureTy.isConstTy (h.1 p hp), Code.ImpureTypesKnown.typesConst (c := k) h.2⟩
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h =>
    Code.ImpureTypesKnown.typesConst (c := k) h.2
  | .return _, _
  | .returnValues .., _
  | .jmp .., _
  | .fun .., _ =>
    trivial

theorem Alts.ImpureTypesKnown.typesConst
    : ∀ {alts : List (Alt .impure)}, Alts.ImpureTypesKnown alts → AlphaEqv.Alts.TypesConst alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => ⟨
    Code.ImpureTypesKnown.typesConst (c := k) h.1,
    Alts.ImpureTypesKnown.typesConst (alts := alts) h.2
  ⟩

end

/--
The codes of the alternatives have constant types and unique binders that are distinct from the free
variables of the other alternatives.
-/
structure AltsHyg (alts : Array (Alt .impure)) : Prop where
  types : ∀ a ∈ alts, AlphaEqv.Code.TypesConst a.getCode
  nodup : ∀ a ∈ alts, (Code.binders a.getCode).Nodup
  fresh : ∀ a ∈ alts, ∀ b ∈ alts, ∀ y, FV a.getCode y → y ∉ Code.binders b.getCode

theorem alphaEqv_symm
    {c₁ c₂ : Code .impure} (h : c₁.alphaEqv c₂ = true) (hn : (Code.binders c₁).Nodup)
    (hf : ∀ y, FV c₂ y → y ∉ Code.binders c₁) (hc : AlphaEqv.Code.TypesConst c₂)
    : c₂.alphaEqv c₁ = true :=
  eqv_symm c₁ c₂ {} {} h
    ⟨hn, fun y hy => by simpa using hf y hy, fun y₂ y₁ _ _ he => by simpa using he.symm⟩ hc

theorem alphaEqv_trans
    {c₁ c₂ c₃ : Code .impure}
    (h₁ : c₁.alphaEqv c₂ = true) (h₂ : c₂.alphaEqv c₃ = true) (hn : (Code.binders c₂).Nodup)
    (hf : ∀ y, FV c₃ y → y ∉ Code.binders c₂) (hc : AlphaEqv.Code.TypesConst c₂)
    : c₁.alphaEqv c₃ = true :=
  eqv_trans c₂ c₁ c₃ {} {} {} h₁ h₂
    ⟨hn, fun y hy => by simpa using hf y hy, fun y₃ y₂ _ _ he => by simpa using he⟩ hc

/-- No alternative before the one that `getMaxOccs` picks is alpha-equivalent to it. -/
theorem getMaxOccs_first {alts : Array (Alt .impure)} (h : 0 < alts.size) (hh : AltsHyg alts)
    : ∃ i, ∃ hi : i < alts.size,
      (getMaxOccs alts).1 = alts[i]
        ∧ ∀ j (hj : j < i), alts[j].getCode.alphaEqv alts[i].getCode = false := by
  obtain ⟨i, hi, he, hmax⟩ := getMaxOccs_spec h
  refine ⟨i, hi, by rw [he], fun j hj => ?_⟩
  have hj' : j < alts.size := by omega
  cases heq : alts[j].getCode.alphaEqv alts[i].getCode
  · rfl
  exfalso
  have hmem : ∀ k (hk : k < alts.size), alts[k] ∈ alts := fun k hk => Array.getElem_mem hk
  have hlt
      : ((List.range alts.size).filter (LaterEqv alts i)).length
        < ((List.range alts.size).filter (LaterEqv alts j)).length := by
    refine length_filter_lt _ _ _ (fun k hkr hk => ?_) ⟨i, List.mem_range.2 hi, ?_, ?_⟩
    · simp only [LaterEqv, Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
      have hk' : k < alts.size := List.mem_range.1 hkr
      rw [getElem!_pos alts k hk', getElem!_pos alts i hi] at hk
      rw [getElem!_pos alts k hk', getElem!_pos alts j hj']
      refine ⟨
        by omega,
        alphaEqv_trans hk.2
          (alphaEqv_symm heq (hh.nodup _ (hmem j hj'))
            (fun y hy => hh.fresh _ (hmem i hi) _ (hmem j hj') y hy)
            (hh.types _ (hmem i hi)))
          (hh.nodup _ (hmem i hi))
          (fun y hy => hh.fresh _ (hmem j hj') _ (hmem i hi) y hy)
          (hh.types _ (hmem i hi))
      ⟩
    · simp only [LaterEqv, Bool.and_eq_true, decide_eq_true_eq, getElem!_pos alts i hi,
        getElem!_pos alts j hj']
      exact ⟨
        hj,
        alphaEqv_symm heq (hh.nodup _ (hmem j hj'))
          (fun y hy => hh.fresh _ (hmem i hi) _ (hmem j hj') y hy)
          (hh.types _ (hmem i hi))
      ⟩
    · simp [LaterEqv]
  have := hmax j hj'
  rw [getNumOccsOf_eq, getNumOccsOf_eq] at this
  omega

/-- The alternatives of a hygienic `cases` of impure types satisfy `AltsHyg`. -/
theorem AltsHyg.of_hygienic
    {cs : Cases .impure} (hh : Code.Hygienic (.cases cs)) (ht : Code.ImpureTypesKnown (.cases cs))
    : AltsHyg cs.alts where
  types a ha := Code.ImpureTypesKnown.typesConst (((Code.impureTypesKnown_cases _).1 ht).2 a ha)
  nodup a ha := (Code.binders_sublist_of_mem ha).nodup hh.1
  fresh a ha b hb y hy hyb := by
    refine hh.2 y ?_ ((Code.binders_sublist_of_mem hb).subset hyb)
    rcases hy with hy | hy
    · exact .inl ((Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩))
    · exact .inr ((Code.jfv_cases _ _).2 ⟨a, ha, hy⟩)

end Lean.Compiler.LCNF.SimpCaseSpec
