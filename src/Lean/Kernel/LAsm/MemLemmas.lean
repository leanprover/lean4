/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Mem

namespace Lean.Kernel.LAsm
open Lean.Kernel.LAsm

public section

@[simp] theorem Mem.empty_apply {w} (k : BitVec w) : (∅ : Mem w) k = none := rfl

@[simp] theorem Mem.not_mem_empty {w} (k : BitVec w) : k ∉ (∅ : Mem w) := by
  change ((∅ : Mem w) k).isSome ≠ true; simp

@[simp] theorem Mem.mem_iff_isSome {w} (m : Mem w) (k : BitVec w) :
    k ∈ m ↔ (m k).isSome = true := Iff.rfl

@[simp] theorem Mem.mem_union_iff {w} (m₁ m₂ : Mem w) (k : BitVec w) :
    k ∈ m₁.union m₂ ↔ k ∈ m₁ ∨ k ∈ m₂ := by
  simp [Mem.union, or_comm]

@[simp] theorem Mem.get?_erase {w} (m : Mem w) (a k : BitVec w) :
    (m.erase a) k = if k = a then none else m k := rfl

theorem Mem.get?_union_left_of_disjoint {w} {m₁ m₂ : Mem w}
    (hdisj : m₁.inter m₂ = ∅) {k : BitVec w} (hk : k ∈ m₁) :
    (m₁.union m₂).get? k = m₁.get? k := by
  have := congrFun hdisj k
  cases h₂ : m₂ k <;> simp_all [Mem.inter, Mem.get?, Mem.union]

theorem Mem.get?_union_right_of_mem {w} {m₁ m₂ : Mem w} {k : BitVec w} (hk : k ∈ m₂) :
    (m₁.union m₂).get? k = m₂.get? k := by
  cases h₂ : m₂ k <;> simp_all [Mem.get?, Mem.union]

theorem Mem.inter_empty_of_disjoint {w} {m₁ m₂ : Mem w}
    (h : ∀ k, k ∈ m₁ → k ∉ m₂) : m₁.inter m₂ = ∅ := by
  funext k; have := h k; cases h₁ : m₁ k <;> cases h₂ : m₂ k <;> simp_all [Mem.inter]

theorem Mem.not_mem_of_inter_empty {w} {m₁ m₂ : Mem w}
    (h : m₁.inter m₂ = ∅) {k : BitVec w} (hk : k ∈ m₁) : k ∉ m₂ := by
  have := congrFun h k; cases h₁ : m₁ k <;> cases h₂ : m₂ k <;> simp_all [Mem.inter]

@[simp] theorem Mem.union_empty_left {w} (m : Mem w) : (∅ : Mem w).union m = m := by
  funext k; simp [Mem.union]

@[simp] theorem Mem.union_empty_right {w} (m : Mem w) : m.union ∅ = m := by
  funext k; simp [Mem.union]

theorem Mem.union_assoc {w} (m₁ m₂ m₃ : Mem w) :
    (m₁.union m₂).union m₃ = m₁.union (m₂.union m₃) := by
  funext k; simp [Mem.union, Option.or_assoc]

@[simp] theorem Mem.inter_empty_left {w} (m : Mem w) : (∅ : Mem w).inter m = ∅ := by
  funext k; simp [Mem.inter]

@[simp] theorem Mem.inter_empty_right {w} (m : Mem w) : m.inter ∅ = ∅ := by
  funext k; simp [Mem.inter]

theorem Mem.inter_union_right_iff {w} {m₁ m₂ m₃ : Mem w} :
    m₁.inter (m₂.union m₃) = ∅ ↔ m₁.inter m₂ = ∅ ∧ m₁.inter m₃ = ∅ :=
  ⟨fun h => ⟨
      Mem.inter_empty_of_disjoint fun _ h1 h2 =>
        Mem.not_mem_of_inter_empty h h1 ((Mem.mem_union_iff ..).mpr (.inl h2)),
      Mem.inter_empty_of_disjoint fun _ h1 h3 =>
        Mem.not_mem_of_inter_empty h h1 ((Mem.mem_union_iff ..).mpr (.inr h3))⟩,
   fun ⟨h12, h13⟩ => Mem.inter_empty_of_disjoint fun _ h1 h23 =>
      ((Mem.mem_union_iff ..).mp h23).elim
        (Mem.not_mem_of_inter_empty h12 h1) (Mem.not_mem_of_inter_empty h13 h1)⟩

theorem Mem.inter_symm_empty {w} {m₁ m₂ : Mem w} (h : m₁.inter m₂ = ∅) : m₂.inter m₁ = ∅ :=
  Mem.inter_empty_of_disjoint fun _ hk₂ hk₁ => Mem.not_mem_of_inter_empty h hk₁ hk₂

theorem Mem.union_comm_of_disjoint {w} {m₁ m₂ : Mem w} (h : m₁.inter m₂ = ∅) :
    m₁.union m₂ = m₂.union m₁ := by
  funext k; have := congrFun h k; cases h₁ : m₁ k <;> cases h₂ : m₂ k <;> simp_all [Mem.inter, Mem.union]

theorem Mem.sep_comm {w} {P Q : Mem w → Prop} {m : Mem w} :
    (m =⋆ (P ⋆ Q)) ↔ (m =⋆ (Q ⋆ P)) :=
  let go {A B : Mem w → Prop} : (m =⋆ (A ⋆ B)) → (m =⋆ (B ⋆ A)) :=
    fun ⟨a, b, hu, hd, hA, hB⟩ =>
      ⟨b, a, (Mem.union_comm_of_disjoint hd).symm.trans hu, Mem.inter_symm_empty hd, hB, hA⟩
  ⟨go, go⟩

theorem Mem.sep_assoc {w} {P Q R : Mem w → Prop} {m : Mem w} :
    (m =⋆ ((P ⋆ Q) ⋆ R)) ↔ (m =⋆ (P ⋆ (Q ⋆ R))) := by
  constructor
  · rintro ⟨_, c, rfl, hd, ⟨a, b, rfl, hdab, hP, hQ⟩, hR⟩
    have hdc := Mem.inter_union_right_iff.mp (Mem.inter_symm_empty hd)
    exact ⟨a, b.union c, (Mem.union_assoc a b c).symm,
      Mem.inter_union_right_iff.mpr ⟨hdab, Mem.inter_symm_empty hdc.1⟩,
      hP, ⟨b, c, rfl, Mem.inter_symm_empty hdc.2, hQ, hR⟩⟩
  · rintro ⟨a, _, rfl, hd, hP, ⟨b, c, rfl, hdbc, hQ, hR⟩⟩
    have hda := Mem.inter_union_right_iff.mp hd
    exact ⟨a.union b, c, Mem.union_assoc a b c,
      Mem.inter_symm_empty (Mem.inter_union_right_iff.mpr
        ⟨Mem.inter_symm_empty hda.2, Mem.inter_symm_empty hdbc⟩),
      ⟨a, b, rfl, hda.1, hP, hQ⟩, hR⟩

theorem Mem.sep_comm_eq {w : Nat} (P Q : Mem w → Prop) : (P ⋆ Q) = (Q ⋆ P) :=
  funext fun _ => propext Mem.sep_comm

theorem Mem.sep_assoc_eq {w : Nat} (P Q R : Mem w → Prop) : ((P ⋆ Q) ⋆ R) = (P ⋆ (Q ⋆ R)) :=
  funext fun _ => propext Mem.sep_assoc

instance {w : Nat} : Std.Commutative (Mem.sep (w := w)) where
  comm := Mem.sep_comm_eq

instance {w : Nat} : Std.Associative (Mem.sep (w := w)) where
  assoc := Mem.sep_assoc_eq

theorem Mem.sep_mono {w} {P₁ P₂ Q₁ Q₂ : Mem w → Prop} {m : Mem w}
    (hP : ∀ x, P₁ x → P₂ x) (hQ : ∀ x, Q₁ x → Q₂ x)
    (hm : m =⋆ (P₁ ⋆ Q₁)) : m =⋆ (P₂ ⋆ Q₂) :=
  let ⟨a, b, hu, hd, ha, hb⟩ := hm
  ⟨a, b, hu, hd, hP a ha, hQ b hb⟩

@[simp] theorem Mem.sep_empty_left {w : Nat} {P : Mem w → Prop} {m : Mem w} :
    (m =⋆ (Eq (∅ : Mem w) ⋆ P)) ↔ P m :=
  ⟨fun ⟨_, b, hu, _, rfl, hP⟩ => by rw [Mem.union_empty_left] at hu; exact hu ▸ hP,
   fun hP => ⟨∅, m, Mem.union_empty_left m, Mem.inter_empty_left m, rfl, hP⟩⟩

@[simp] theorem Mem.sep_empty_right {w : Nat} {P : Mem w → Prop} {m : Mem w} :
    (m =⋆ (P ⋆ Eq (∅ : Mem w))) ↔ P m :=
  Mem.sep_comm.trans Mem.sep_empty_left

theorem mem_At_iff {w} (bs : List UInt8) (a : BitVec w) (k : BitVec w) :
    k ∈ bs.At a ↔ ∃ i < bs.length, k = a + .ofNat w i := by
  simp only [Mem.mem_iff_isSome, List.At, Option.isSome_iff_exists, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨_, hlt, _⟩
    exact ⟨(k - a).toNat, hlt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  · rintro ⟨i, hi, rfl⟩
    have hmod : (a + BitVec.ofNat w i - a).toNat < bs.length := by
      rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
    exact ⟨bs[(a + BitVec.ofNat w i - a).toNat], hmod, rfl⟩

theorem get?_At_idx {w} (bs : List UInt8) (a : BitVec w) (i : Nat) (hi : i < 2 ^ w) :
    (bs.At a).get? (a + .ofNat w i) = bs[i]? := by
  simp [Mem.get?, List.At, BitVec.add_comm a, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

private theorem List.mapM_id_map_some {α} (l : List α) :
    (l.map some).mapM id = some l := by
  induction l <;> grind

private theorem List.mapM_id_map_congr {α β} {l : List α} {f g : α → Option β} {r}
    (h : (l.map f).mapM id = some r)
    (hfg : ∀ a ∈ l, ∀ b, f a = some b → g a = some b) :
    (l.map g).mapM id = some r := by
  induction l generalizing r with
  | nil => exact h
  | cons a as ih =>
    simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h ⊢
    grind

private theorem list_mapM_id_some {α} {l : List (Option α)} {r : List α}
    (h : l.mapM id = some r) : ∀ x ∈ l, x.isSome := by
  induction l generalizing r with
  | nil => simp
  | cons ox xs ih =>
    cases ox with
    | none => simp [List.mapM_cons] at h
    | some _ =>
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at h
      rcases h with ⟨_, hrs, _⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact ih hrs x hx

theorem Mem.loadBytes_At {w} (bs : List UInt8) (a : BitVec w) (h : bs.length ≤ 2 ^ w) :
    Mem.loadBytes (bs.At a) a bs.length = some bs := by
  unfold Mem.loadBytes
  have hmap : (List.range bs.length).map (fun i => (bs.At a).get? (a + .ofNat w i)) = bs.map some := by
    apply List.ext_getElem
    · simp
    · intro i _ hi2
      have hi : i < bs.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [get?_At_idx bs a i (Nat.lt_of_lt_of_le hi h), List.getElem?_eq_getElem hi]
  rw [hmap]
  exact List.mapM_id_map_some bs

theorem Mem.loadBytes_union_left_of_disjoint {w} {m₁ m₂ : Mem w} {a n bs}
    (hdisj : m₁.inter m₂ = ∅) (hload : m₁.loadBytes a n = some bs) :
    Mem.loadBytes (m₁.union m₂) a n = some bs :=
  List.mapM_id_map_congr hload fun _ _ _ hget => by
    rw [Mem.get?_union_left_of_disjoint hdisj (by simp [Mem.get?] at hget; simp [hget]), hget]

theorem Mem.loadBytes_union_right {w} {m₁ m₂ : Mem w} {a n bs}
    (hload : m₂.loadBytes a n = some bs) :
    Mem.loadBytes (m₁.union m₂) a n = some bs :=
  List.mapM_id_map_congr hload fun _ _ _ hget => by
    rw [Mem.get?_union_right_of_mem (by simp [Mem.get?] at hget; simp [hget]), hget]

theorem Mem.loadBytes_of_sub {w} {m₁ m₂ : Mem w} {a : BitVec w} {n : Nat} {bs : List UInt8}
    (hsub : m₁.Sub m₂) (hload : m₁.loadBytes a n = some bs) :
    m₂.loadBytes a n = some bs :=
  List.mapM_id_map_congr hload fun _ _ _ hget => hsub _ _ hget

theorem Mem.sep_of_sub {w : Nat} {m₁ m₂ : Mem w} {P : Mem w → Prop}
    (hsub : m₁.Sub m₂) (hP : m₁ =⋆ P) : ∃ F, m₂ =⋆ (P ⋆ F) := by
  let diff : Mem w := fun k => if (m₁ k).isSome then none else m₂ k
  refine ⟨Eq diff, m₁, diff, funext fun k => ?_, funext fun k => ?_, hP, rfl⟩
  · cases h1 : m₁ k with
    | none => cases h2 : m₂ k <;> simp [Mem.union, diff, h1, h2]
    | some b =>
      have h2 := hsub k b h1
      simp [Mem.union, diff, h1, h2]
  · cases h1 : m₁ k <;> simp [Mem.inter, diff, h1, Mem.empty_apply]

theorem Mem.Sub.refl {w : Nat} (m : Mem w) : m.Sub m :=
  fun _ _ h => h

theorem Mem.Sub.trans {w : Nat} {m₁ m₂ m₃ : Mem w}
    (h₁ : m₁.Sub m₂) (h₂ : m₂.Sub m₃) : m₁.Sub m₃ :=
  fun k b h => h₂ k b (h₁ k b h)

theorem Mem.Sub.sep {w : Nat} {m m' : Mem w} {P R : Mem w → Prop}
    (hsub : m.Sub m') (hsep : m =⋆ (P ⋆ R)) : ∃ R', m' =⋆ (P ⋆ R') :=
  let ⟨G, hG⟩ := Mem.sep_of_sub hsub hsep
  ⟨R ⋆ G, Mem.sep_assoc.mp hG⟩

theorem Mem.storeBytes_union_At_same_len {w : Nat} {m₂ : Mem w} {a : BitVec w}
    {oldBs newBs : List UInt8} (hlen : newBs.length = oldBs.length)
    (hdisj : (oldBs.At a).inter m₂ = ∅) :
    ((oldBs.At a).union m₂).storeBytes a newBs = (newBs.At a).union m₂ ∧
    (newBs.At a).inter m₂ = ∅ := by
  have hiff (k : BitVec w) : k ∈ newBs.At a ↔ k ∈ oldBs.At a := by
    rw [mem_At_iff, mem_At_iff, hlen]
  have hdisj' : (newBs.At a).inter m₂ = ∅ :=
    Mem.inter_empty_of_disjoint fun k hk =>
      Mem.not_mem_of_inter_empty hdisj ((hiff k).mp hk)
  refine ⟨funext fun k => ?_, hdisj'⟩
  have hnone {m : Mem w} (h : k ∉ m) : m k = none := by
    cases hm : m k <;> simp_all [Mem.mem_iff_isSome]
  by_cases hk : k ∈ newBs.At a
  · have hk2 := hnone (Mem.not_mem_of_inter_empty hdisj' hk)
    cases hn : (newBs.At a) k with
    | none => simp only [Mem.mem_iff_isSome, hn, Option.isSome_none, Bool.false_eq_true] at hk
    | some _ => simp only [Mem.storeBytes, Mem.union, hn, hk2]; rfl
  · simp only [Mem.storeBytes, Mem.union, hnone hk, hnone fun h => hk ((hiff k).mpr h)]; rfl

theorem Mem.loadBytes_sep3 {w} {m : Mem w} {bs₁ bs₂ bs₃ : List UInt8} {a₁ a₂ a₃} {R}
    (h₁ : bs₁.length ≤ 2 ^ w) (h₂ : bs₂.length ≤ 2 ^ w) (h₃ : bs₃.length ≤ 2 ^ w)
    (hsep : m =⋆ (Eq (bs₁.At a₁) ⋆ Eq (bs₂.At a₂) ⋆ Eq (bs₃.At a₃) ⋆ R)) :
    m.loadBytes a₁ bs₁.length = some bs₁ ∧
      m.loadBytes a₂ bs₂.length = some bs₂ ∧
      m.loadBytes a₃ bs₃.length = some bs₃ := by
  rcases hsep with ⟨_, _, rfl, hdisjR, ⟨_, _, rfl, hdisj3, ⟨_, _, rfl, hdisj2, rfl, rfl⟩, rfl⟩, _⟩
  exact ⟨
    loadBytes_union_left_of_disjoint hdisjR
      (loadBytes_union_left_of_disjoint hdisj3
        (loadBytes_union_left_of_disjoint hdisj2 (loadBytes_At bs₁ a₁ h₁))),
    loadBytes_union_left_of_disjoint hdisjR
      (loadBytes_union_left_of_disjoint hdisj3
        (loadBytes_union_right (loadBytes_At bs₂ a₂ h₂))),
    loadBytes_union_left_of_disjoint hdisjR
      (loadBytes_union_right (loadBytes_At bs₃ a₃ h₃))⟩

private theorem List.mapM_id_map_eq_some {α β} {l : List α} {f : α → Option β} {r : List β}
    (h : (l.map f).mapM id = some r) :
    ∃ hlen : r.length = l.length,
      ∀ (i : Nat) (hi : i < l.length), f (l[i]'hi) = some (r[i]'(hlen ▸ hi)) := by
  induction l generalizing r with
  | nil =>
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hi => by simp at hi⟩
  | cons a as ih =>
    simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨b, hfa, rs, hrs, rfl⟩
    obtain ⟨hlen, hget⟩ := ih hrs
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => simpa using hfa
    | succ j => simpa using hget j (by simpa using hi)

theorem Mem.loadBytes_length {w} {m : Mem w} {a : BitVec w} {k : Nat} {bs : List UInt8}
    (h : m.loadBytes a k = some bs) : bs.length = k := by
  simpa using (List.mapM_id_map_eq_some h).1

theorem Mem.loadBytes_getElem {w} {m : Mem w} {a : BitVec w} {k : Nat} {bs : List UInt8}
    (h : m.loadBytes a k = some bs) :
    ∀ (i : Nat) (hi : i < k),
      m (a + BitVec.ofNat w i) = some (bs[i]'(by rw [loadBytes_length h]; exact hi)) := by
  obtain ⟨_, hget⟩ := List.mapM_id_map_eq_some h
  intro i hi
  have := hget i (by simpa using hi)
  simpa [Mem.get?] using this

theorem Mem.loadBytes_some_mem {w} {m : Mem w} {a : BitVec w} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) {i : Nat} (hi : i < n) :
    a + BitVec.ofNat w i ∈ m :=
  list_mapM_id_some h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem Mem.storeBytes_mem_of_loadBytes_isSome {w} {m : Mem w} {a : BitVec w}
    {bs : List UInt8} (h : (m.loadBytes a bs.length).isSome = true)
    {k : BitVec w} (hk : k ∈ m.storeBytes a bs) : k ∈ m := by
  rw [Mem.storeBytes, Mem.mem_union_iff, mem_At_iff] at hk
  obtain ⟨_, hload⟩ := Option.isSome_iff_exists.mp h
  rcases hk with hkm | ⟨i, hi, rfl⟩
  · exact hkm
  · exact Mem.loadBytes_some_mem hload hi

theorem Mem.loadBytes_disjoint_none {w} {m₁ m₂ : Mem w} {a : BitVec w} {n : Nat}
    {bs : List UInt8} (hdisj : m₁.inter m₂ = ∅) (hn : 0 < n)
    (h : m₂.loadBytes a n = some bs) : m₁.loadBytes a n = none := by
  cases h₁ : m₁.loadBytes a n with
  | none => rfl
  | some _ =>
    exact absurd (Mem.loadBytes_some_mem h hn)
      (Mem.not_mem_of_inter_empty hdisj (Mem.loadBytes_some_mem h₁ hn))

theorem Mem.mem_At_toNat_range {w} {bs : List UInt8} {base : Nat}
    (hbound : base + bs.length ≤ 2 ^ w) {k : BitVec w}
    (hk : k ∈ bs.At (BitVec.ofNat w base)) :
    base ≤ k.toNat ∧ k.toNat < base + bs.length := by
  rcases (mem_At_iff ..).mp hk with ⟨i, hi, rfl⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := base) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Mem.At_apply_of_le {w} {a p : BitVec w} {bs : List UInt8}
    (h : a.toNat + bs.length ≤ 2 ^ w) :
    (bs.At a) p =
      if hin : a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + bs.length then
        some (bs[p.toNat - a.toNat]'(by omega))
      else
        none := by
  unfold List.At
  have : (p - a).toNat =
      if a.toNat ≤ p.toNat then p.toNat - a.toNat else 2 ^ w - a.toNat + p.toNat := by
    rw [BitVec.toNat_sub]
    split
    · rw [show 2 ^ w - a.toNat + p.toNat = p.toNat - a.toNat + 2 ^ w by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  grind [List.getElem?_eq_getElem, List.getElem?_eq_none]

theorem Mem.storeBytes_union_right_of_disjoint {w} {m₁ m₂ : Mem w} {a : BitVec w}
    {bs : List UInt8} (hdisj : m₁.inter m₂ = ∅) (hok : (m₂.loadBytes a bs.length).isSome = true) :
    (m₁.union m₂).storeBytes a bs = m₁.union (m₂.storeBytes a bs) ∧
      m₁.inter (m₂.storeBytes a bs) = ∅ :=
  ⟨Mem.union_assoc m₁ m₂ (bs.At a), Mem.inter_empty_of_disjoint (fun _ h1 hst =>
    Mem.not_mem_of_inter_empty hdisj h1 (Mem.storeBytes_mem_of_loadBytes_isSome hok hst))⟩

theorem Mem.reclaim_mem_subset {w} {m memM m_end : Mem w} {p : BitVec w}
    {bs bs' : List UInt8} (hlen : bs.length = bs'.length)
    (hdisj : memM.inter (bs'.At p) = ∅)
    (hunion : (bs'.At p).union memM = m_end)
    (hsub : ∀ k, k ∈ m_end → k ∈ m.storeBytes p bs) :
    ∀ k, k ∈ memM → k ∈ m := by
  intro k hkM
  have hkAll := hsub k (by rw [← hunion, Mem.mem_union_iff]; exact .inr hkM)
  rw [Mem.storeBytes, Mem.mem_union_iff] at hkAll
  rcases hkAll with hkm | hkmb
  · exact hkm
  · rw [mem_At_iff, hlen, ← mem_At_iff] at hkmb
    exact absurd hkmb (Mem.not_mem_of_inter_empty hdisj hkM)

private theorem ByteArray.toList_loop_eq (bs : ByteArray) :
    ∀ d i (r : List UInt8), bs.size - i = d →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  cases bs with | mk data =>
  intro d
  induction d with
  | zero =>
    intro i r hd
    rw [ByteArray.toList.loop.eq_1]
    grind [ByteArray.size, List.drop_eq_nil_iff]
  | succ d ih =>
    intro i r hd
    rw [ByteArray.toList.loop.eq_1, ite_eq_left (by omega), ih (i + 1) _ (by omega)]
    have hlt : i < data.size := by grind [ByteArray.size]
    simp only [ByteArray.get!, getElem!_pos data i hlt, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rw [← Array.getElem_toList (h := hlt), List.getElem_cons_drop]

theorem ByteArray.toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList
  simpa using ByteArray.toList_loop_eq b b.size 0 [] (Nat.sub_zero b.size)

@[simp] theorem ByteArray.length_toList (b : ByteArray) : b.toList.length = b.size := by
  rw [toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

end

end Lean.Kernel.LAsm
