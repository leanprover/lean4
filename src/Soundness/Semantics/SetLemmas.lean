/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from leanprover/con-leche. See ../README.md for the source revision.
-/
module

public import Semantics

/-! Lemmas about the set operations used by `Expr.eval`. -/

@[expose] public section

namespace Lean.Semantics.SetTheory

universe u
variable {V : Type u} [SetTheory V]

theorem not_mem_empty (z : V) : ¬ z ∈ˢ (empty : V) :=
  Classical.choose_spec empty_exists z

theorem ne_empty_of_mem {x z : V} (h : z ∈ˢ x) : x ≠ empty :=
  fun he => not_mem_empty z (he ▸ h)

theorem mem_sep {a z : V} {p : V → Prop} : z ∈ˢ sep a p ↔ z ∈ˢ a ∧ p z := by
  unfold sep
  split
  · next h =>
    obtain ⟨hw₀a, hw₀p⟩ := Classical.choose_spec h
    rw [mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      split
      · next hpw => exact ⟨hw, hpw⟩
      · exact ⟨hw₀a, hw₀p⟩
    · rintro ⟨hz, hp⟩
      exact ⟨z, hz, by simp [hp]⟩
  · next h =>
    constructor
    · intro hz; exact absurd hz (not_mem_empty z)
    · intro ⟨hz, hp⟩; exact absurd ⟨z, hz, hp⟩ h

theorem mem_sing {z a : V} : z ∈ˢ sing a ↔ z = a := by
  rw [sing, mem_upair]; exact ⟨fun h => h.elim id id, Or.inl⟩

theorem sing_inj {a b : V} (h : sing a = sing b) : a = b :=
  mem_sing.mp (h ▸ mem_sing.mpr rfl)

theorem sUnion_sing (a : V) : sUnion (sing a) = a :=
  ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨y, hy, hz⟩; rwa [mem_sing.mp hy] at hz
    · exact fun hz => ⟨a, mem_sing.mpr rfl, hz⟩

theorem upair_eq_sing {a b c : V} (h : upair a b = sing c) : a = c ∧ b = c := by
  constructor
  · exact mem_sing.mp (h ▸ mem_upair.mpr (Or.inl rfl))
  · exact mem_sing.mp (h ▸ mem_upair.mpr (Or.inr rfl))

theorem mem_upair_left (a b : V) : a ∈ˢ upair a b := mem_upair.mpr (Or.inl rfl)
theorem mem_upair_right (a b : V) : b ∈ˢ upair a b := mem_upair.mpr (Or.inr rfl)

theorem kpair_inj_left {a b c d : V} (h : kpair a b = kpair c d) : a = c := by
  have hac : sing a ∈ˢ kpair c d := h ▸ mem_upair_left (sing a) (upair a b)
  rcases mem_upair.mp hac with h1 | h1
  · exact sing_inj h1
  · obtain ⟨hc, -⟩ := upair_eq_sing (h1.symm)
    exact hc.symm

theorem kpair_inj {a b c d : V} (h : kpair a b = kpair c d) : a = c ∧ b = d := by
  obtain rfl : a = c := kpair_inj_left h
  refine ⟨rfl, ?_⟩

  have hb : upair a b ∈ˢ kpair a d := by
    rw [← h]; exact mem_upair_right _ _
  have hd : upair a d ∈ˢ kpair a b := by
    rw [h]; exact mem_upair_right _ _
  rcases mem_upair.mp hb with h1 | h1
  · obtain ⟨-, hba⟩ := upair_eq_sing h1
    rcases mem_upair.mp hd with h2 | h2
    · obtain ⟨-, hda⟩ := upair_eq_sing h2
      exact hba.trans hda.symm
    · rcases mem_upair.mp (h2 ▸ mem_upair_right a d) with hda | hdb
      · exact hba.trans hda.symm
      · exact hdb.symm
  · rcases mem_upair.mp (h1 ▸ mem_upair_right a b) with hba | hbd
    · rcases mem_upair.mp (h1.symm ▸ mem_upair_right a d) with hda | hdb
      · exact hba.trans hda.symm
      · exact hdb.symm
    · exact hbd

theorem mem_kpair_nonempty {a b z : V} (hz : z ∈ˢ kpair a b) : ∃ w, w ∈ˢ z := by
  rcases mem_upair.mp hz with h | h <;> subst h
  · exact ⟨a, mem_sing.mpr rfl⟩
  · exact ⟨a, mem_upair_left a b⟩

theorem mem_ptTag {z : V} :
    z ∈ˢ (ptTag : V) ↔ z = empty ∨ z = sing (sing empty) := mem_upair

theorem empty_mem_ptTag : (empty : V) ∈ˢ ptTag :=
  mem_ptTag.mpr (Or.inl rfl)

theorem ptTag_ne_sing (a : V) : (ptTag : V) ≠ sing a := by
  intro h
  obtain ⟨h1, h2⟩ := upair_eq_sing h
  exact ne_empty_of_mem (mem_sing.mpr rfl) (h2.trans h1.symm)

theorem ptTag_ne_kpair (a b : V) : (ptTag : V) ≠ kpair a b := by
  intro h
  obtain ⟨w, hw⟩ := mem_kpair_nonempty (h ▸ empty_mem_ptTag)
  exact not_mem_empty w hw

theorem mem_pt {z : V} : z ∈ˢ (pt : V) ↔ z = ptTag := mem_sing

theorem ptTag_mem_pt : (ptTag : V) ∈ˢ pt := mem_pt.mpr rfl

theorem pt_ne_kpair (a b : V) : (pt : V) ≠ kpair a b := by
  intro h
  obtain ⟨h1, -⟩ := upair_eq_sing h.symm
  exact ptTag_ne_sing a h1.symm

theorem sfst_kpair (a b : V) : sfst (kpair a b) = a := by
  unfold sfst
  rw [dite_eq_left ⟨a, b, rfl⟩]
  have hs := Classical.choose_spec
    (⟨a, b, rfl⟩ : ∃ a' b', (kpair a b : V) = kpair a' b')
  have hs2 := Classical.choose_spec hs
  exact (kpair_inj hs2).1.symm

theorem ssnd_kpair (a b : V) : ssnd (kpair a b) = b := by
  unfold ssnd
  rw [dite_eq_left ⟨a, b, rfl⟩]
  have hs := Classical.choose_spec
    (⟨a, b, rfl⟩ : ∃ a' b', (kpair a b : V) = kpair a' b')
  have hs2 := Classical.choose_spec hs
  exact (kpair_inj hs2).2.symm

theorem mem_graph {F : V → V} {A p : V} :
    p ∈ˢ graph F A ↔ ∃ x, x ∈ˢ A ∧ p = kpair x (F x) := mem_image

theorem graph_ne_pt {F : V → V} {A : V} : graph F A ≠ (pt : V) := by
  intro h
  obtain ⟨x, -, hx⟩ :=
    mem_graph.mp (h ▸ ptTag_mem_pt : (ptTag : V) ∈ˢ graph F A)
  exact ptTag_ne_kpair x (F x) hx

theorem app_pt (a : V) : app (pt : V) a = pt := by
  unfold app; exact ite_eq_left rfl

theorem app_eq_of_unique {f a b : V} (hf : f ≠ pt) (hab : kpair a b ∈ˢ f)
    (huniq : ∀ y, kpair a y ∈ˢ f → y = b) : app f a = b := by
  unfold app
  rw [ite_eq_right hf]
  have : sep (sUnion (sUnion f)) (fun y => kpair a y ∈ˢ f) = sing b := by
    apply ext fun z => ?_
    rw [mem_sep, mem_sing]
    constructor
    · exact fun ⟨_, hz⟩ => huniq z hz
    · rintro rfl
      refine ⟨?_, hab⟩
      exact mem_sUnion.mpr ⟨upair a z, mem_sUnion.mpr ⟨kpair a z, hab, mem_upair_right _ _⟩,
        mem_upair_right a z⟩
  rw [this, sUnion_sing]

theorem app_graph {F : V → V} {A a : V} (ha : a ∈ˢ A) :
    app (graph F A) a = F a := by
  refine app_eq_of_unique graph_ne_pt (mem_graph.mpr ⟨a, ha, rfl⟩) ?_
  intro y hy
  obtain ⟨x, -, hx⟩ := mem_graph.mp hy
  obtain ⟨rfl, rfl⟩ := kpair_inj hx
  rfl

theorem mem_sigmaPairs {A p : V} {B : V → V} :
    p ∈ˢ sigmaPairs A B ↔ ∃ x, x ∈ˢ A ∧ ∃ y, y ∈ˢ B x ∧ p = kpair x y := by
  unfold sigmaPairs
  rw [mem_sUnion]
  constructor
  · rintro ⟨s, hs, hps⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hps
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨image (fun y => kpair x y) (B x), mem_image.mpr ⟨x, hx, rfl⟩,
      mem_image.mpr ⟨y, hy, rfl⟩⟩

theorem mem_piSet {A f : V} {B : V → V} :
    f ∈ˢ piSet A B ↔ (∀ z, z ∈ˢ f → z ∈ˢ sigmaPairs A B) ∧
      ∀ x, x ∈ˢ A → ∃ y, kpair x y ∈ˢ f ∧ ∀ y', kpair x y' ∈ˢ f → y' = y := by
  unfold piSet
  rw [mem_sep, mem_power]

theorem graph_mem_piSet {A : V} {B F : V → V}
    (hF : ∀ x, x ∈ˢ A → F x ∈ˢ B x) : graph F A ∈ˢ piSet A B := by
  rw [mem_piSet]
  constructor
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_graph.mp hp
    exact mem_sigmaPairs.mpr ⟨x, hx, F x, hF x hx, rfl⟩
  · intro x hx
    refine ⟨F x, mem_graph.mpr ⟨x, hx, rfl⟩, ?_⟩
    intro y' hy'
    obtain ⟨x', -, hx'⟩ := mem_graph.mp hy'
    obtain ⟨rfl, rfl⟩ := kpair_inj hx'
    rfl

theorem ne_pt_of_mem_piSet {A f : V} {B : V → V} (hf : f ∈ˢ piSet A B) :
    f ≠ pt := by
  rintro rfl
  have := (mem_piSet.mp hf).1 ptTag ptTag_mem_pt
  obtain ⟨x, -, y, -, hy⟩ := mem_sigmaPairs.mp this
  exact ptTag_ne_kpair x y hy

theorem app_mem_of_mem_piSet {A f a : V} {B : V → V}
    (hf : f ∈ˢ piSet A B) (ha : a ∈ˢ A) : app f a ∈ˢ B a := by
  obtain ⟨hsub, htot⟩ := mem_piSet.mp hf
  obtain ⟨y, hy, huniq⟩ := htot a ha
  rw [app_eq_of_unique (ne_pt_of_mem_piSet hf) hy huniq]
  obtain ⟨x', -, y', hy', hp⟩ := mem_sigmaPairs.mp (hsub _ hy)
  obtain ⟨rfl, rfl⟩ := kpair_inj hp
  exact hy'

theorem mem_pt_only {T x : V} (h : T ∈ˢ (univZero : V)) (hx : x ∈ˢ T) : x = pt :=
  mem_sing.mp (mem_power.mp h x hx)

theorem mem_truth {p : Prop} (hp : p) : (pt : V) ∈ˢ truthVal p := by
  rw [truthVal, ite_eq_left hp]
  exact mem_sing.mpr rfl

theorem of_truth {p : Prop} {x : V} (h : x ∈ˢ truthVal p) : p ∧ x = pt := by
  unfold truthVal at h
  split at h
  · exact ⟨by assumption, mem_sing.mp h⟩
  · exact (not_mem_empty x h).elim

theorem beta {A a : V} {F : V → V} (ha : a ∈ˢ A) : app (lamV A F) a = F a := by
  unfold lamV lamR ptN
  split
  · next h => simp [app_pt, h a ha]
  · exact app_graph ha

theorem app_mem {A f a : V} {B : V → V} (hf : f ∈ˢ piV A B) (ha : a ∈ˢ A) :
    app f a ∈ˢ B a := by
  unfold piV piR propN at hf
  split at hf
  · next h =>
    simp only [ite_true] at hf
    obtain ⟨he, rfl⟩ := of_truth hf
    obtain ⟨y, hy⟩ := he a ha
    rw [app_pt, ← mem_pt_only (h a ha) hy]
    exact hy
  · exact app_mem_of_mem_piSet hf ha

theorem lam_mem {A : V} {F B : V → V}
    (hF : ∀ x, x ∈ˢ A → F x ∈ˢ B x)
    (hB : ∀ x, x ∈ˢ A → IsTy (B x)) : lamV A F ∈ˢ piV A B := by
  have eq : (∀ x, x ∈ˢ A → F x = pt) ↔ (∀ x, x ∈ˢ A → B x ∈ˢ (univZero : V)) := by
    refine ⟨fun h x hx => (hB x hx).resolve_right (fun hs => hs.2 ?_), ?_⟩
    · exact h x hx ▸ hF x hx
    · exact fun h x hx => mem_pt_only (h x hx) (hF x hx)
  unfold lamV piV ptN propN lamR piR
  rw [eq]
  split
  · exact mem_truth fun x hx => ⟨F x, hF x hx⟩
  · exact graph_mem_piSet hF

theorem pi_type (A : V) (B : V → V) : IsTy (piV A B) := by
  unfold piV piR
  split
  · left
    apply mem_power.mpr
    intro w hw
    exact mem_sing.mpr (of_truth hw).2
  · right
    refine ⟨fun h => ?_, fun h => ne_pt_of_mem_piSet h rfl⟩
    have hh : (ptTag : V) ∈ˢ piSet A B := h.symm ▸ ptTag_mem_pt
    obtain ⟨x, _, y, _, hy⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hh).1 _ empty_mem_ptTag)
    exact not_mem_empty (sing x) (hy.symm ▸ mem_upair_left (sing x) (upair x y))

theorem is_type {T : V} {l} (h : T ∈ˢ univ l) : IsTy T := by
  cases l with
  | zero => exact Or.inl h
  | succ n => exact (mem_sep.mp h).2

theorem power_mem {A : V} (h : A ∈ˢ univChain 2) : power A ∈ˢ univChain 2 := by
  obtain ⟨_, sub, pow, _⟩ := univChain_tg (V := V) 2
  obtain ⟨z, hz, hz'⟩ := pow A h
  exact sub z _ hz fun w hw => hz' w (mem_power.mp hw)

theorem pair_power {x y A : V} (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    kpair x y ∈ˢ power (power A) := by
  apply mem_power.mpr
  intro p hp
  apply mem_power.mpr
  intro z hz
  rcases mem_upair.mp hp with rfl | rfl
  · rwa [mem_sing.mp hz]
  · rcases mem_upair.mp hz with rfl | rfl <;> assumption

end Lean.Semantics.SetTheory
