module

public import Simple.ToBytes
public import Std.Data.ExtHashMap

public section sep

namespace Std.ExtHashMap

variable {key value : Type} [BEq key] [EquivBEq key] [Hashable key] [LawfulHashable key] [LawfulBEq key]

@[expose] def sep (p q : ExtHashMap key value → Prop) (m : ExtHashMap key value) : Prop :=
 ∃ a b, a.union b = m ∧ a.inter b = ∅ ∧ p a ∧ q b

-- type with: \st
infixl:60 " ⋆ " => sep
notation:70 m " =⋆ " P => P m

end Std.ExtHashMap
end sep
public section

/-!
# Kraken Memory Access

This module provides definitions and basic theorems about individual
memory-accessing operations supported by Kraken semantics. Compound structures
defined for programs, even if common, belong elsewhere. This file does not
depend on separation-logic definitions.
-/

open Std
open Std.ExtHashMap
open List

abbrev Mem (w) := ExtHashMap (BitVec w) UInt8

@[expose] def Mem.loadBytes {w} (m : Mem w) (a : BitVec w) (n : Nat) : Option (List UInt8) :=
  ((List.range n).map (fun i => m.get? (a + .ofNat _ i))).mapM id

def Mem.loadInt {w} (m : Mem w) (a : BitVec w) (n : Nat) : Option Int :=
  (loadBytes m a n).map Int.ofBytes


-- JP: can't use the Mem abbreviation here because it resolves to List.Mem (the
-- predicate)
def List.At {w} (bs : List UInt8) (a : BitVec w) : ExtHashMap (BitVec w) UInt8 :=
  .ofList (bs.mapIdx (fun i b => (a + .ofNat w i, b)))

@[expose] def Mem.storeBytes {w} (m : Mem w) (a : BitVec w) (bs : List UInt8) : Mem w :=
  m.union (bs.At a)

def Mem.storeInt {w} (m : Mem w) (a : BitVec w) (n : Nat) (v : Int) : Mem w :=
  storeBytes m a (Int.toBytes n v)


@[expose] def UInt64.At {w} (val : UInt64) (a : BitVec w) : Mem w :=
  val.toBytes.At a

@[expose] def UInt32.At {w} (val : UInt32) (a : BitVec w) : Mem w :=
  val.toBytes.At a

@[expose] def UInt16.At {w} (val : UInt16) (a : BitVec w) : Mem w :=
  val.toBytes.At a

@[expose] def UInt8.At {w} (val : UInt8) (a : BitVec w) : Mem w :=
  val.toBytes.At a


theorem mem_At_iff {w} (bs : List UInt8) (a : BitVec w) (k : BitVec w) :
    k ∈ bs.At a ↔ ∃ i < bs.length, k = a + .ofNat w i := by
  simp only [List.At, mem_ofList, List.elem_iff, mem_map, mem_mapIdx, Prod.mk.injEq, exists_and_right, exists_eq_right, Prod.exists]; grind

theorem get?_At {w} (bs : List UInt8) (a : BitVec w) (p : BitVec w) (hw : bs.length ≤ 2 ^ w) :
    (bs.At a)[p]? = bs[(p - a).toNat]? := by
  if h : (p - a).toNat < bs.length then
    rw [getElem?_eq_getElem h, List.At]
    have h_self : .ofNat w (p - a).toNat = p - a := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
    have hp : p = a + .ofNat w (p - a).toNat := by rw [h_self, BitVec.add_comm, BitVec.sub_add_cancel]
    conv => lhs; rw [hp]
    have h_mem : ⟨a + .ofNat w (p - a).toNat, bs[(p - a).toNat]⟩ ∈ bs.mapIdx (fun i b => (a + .ofNat w i, b)) := by
      rw [mem_mapIdx]; exact ⟨_, h, rfl⟩
    apply getElem?_ofList_of_mem (k_beq := by simp) _ h_mem
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_mapIdx] at hi hj
    have hi_w : i < 2 ^ w := Nat.lt_of_lt_of_le hi hw
    have hj_w : j < 2 ^ w := Nat.lt_of_lt_of_le hj hw
    simp only [List.getElem_mapIdx, beq_eq_false_iff_ne, Ne] at *
    intro h_eq
    have h_cancel := congrArg (fun x => (x - a).toNat) h_eq
    simp [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_w, Nat.mod_eq_of_lt hj_w] at h_cancel
    omega
  else
    rw [ExtHashMap.getElem?_eq_none, List.getElem?_eq_none (by omega)]; rw [mem_At_iff]; rintro ⟨j, hj, rfl⟩; apply h
    simp (discharger := omega) [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega

theorem get?_At_idx {w} (bs : List UInt8) (a : BitVec w) (i : Nat) (hi : i < 2 ^ w) (hw : bs.length ≤ 2 ^ w) :
    (bs.At a).get? (a + .ofNat w i) = bs[i]? := by
  simpa [get?_eq_getElem?, BitVec.add_comm a, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] using get?_At bs a (a + .ofNat w i) hw

theorem List.disjoint_At_append {w} (bs1 bs2 : List UInt8) (a : BitVec w)
    (h_len : bs1.length + bs2.length ≤ 2 ^ w) :
    (bs1.At a).inter (bs2.At (a + .ofNat w bs1.length)) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro k
  rw [inter_eq, mem_inter_iff]; rintro ⟨h1, h2⟩
  rw [mem_At_iff] at h1 h2; rcases h1 with ⟨i, hi, rfl⟩; rcases h2 with ⟨j, hj, h_eq2⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h_eq2
  have h_cancel := congrArg (fun x => (x - a).toNat) h_eq2
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h_cancel
  omega

theorem List.At_append {w} (bs1 bs2 : List UInt8) (a : BitVec w)
    (h_len : bs1.length + bs2.length ≤ 2 ^ w) :
    (bs1 ++ bs2).At a = (bs1.At a).union (bs2.At (a + .ofNat w bs1.length)) := by
  have := @List.length_append _ bs1 bs2
  apply ExtHashMap.ext_getElem?; intro k
  simp (discharger := omega) only [get?_At, union_eq, getElem?_union, List.getElem?_append]; split
  · next h_lt =>
    have h_not2 : ¬ k ∈ bs2.At (a + .ofNat w bs1.length) := by
      intro h2
      have h_disj := eq_empty_iff_forall_not_mem.mp (List.disjoint_At_append bs1 bs2 a h_len) k
      apply h_disj
      rw [inter_eq, mem_inter_iff, mem_At_iff]
      refine ⟨⟨(k - a).toNat, h_lt, ?_⟩, h2⟩
      have h_self : .ofNat w (k - a).toNat = k - a := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
      rw [h_self, BitVec.add_comm, BitVec.sub_add_cancel]
    have h_none : bs2[(k - (a + .ofNat w bs1.length)).toNat]? = none :=
      (get?_At bs2 _ _ (by omega)).symm.trans (ExtHashMap.getElem?_eq_none h_not2)
    simp only [h_none, Option.none_or]
  · next h_ge =>
    have h_bs1 : bs1[(k - a).toNat]? = none := List.getElem?_eq_none (by omega)
    have h_idx : (k - (a + .ofNat w bs1.length)).toNat = (k - a).toNat - bs1.length := by
      rw [← BitVec.sub_sub]
      have h_le : .ofNat w bs1.length ≤ k - a := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [BitVec.toNat_sub_of_le h_le]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [h_bs1, Option.or_none, h_idx]

theorem List.At_nil {w} (a : BitVec w) : ([] : List UInt8).At a = ∅ := by
  simp [List.At]

theorem List.At_size {w} (bs : List UInt8) (a : BitVec w) (hw : bs.length ≤ 2 ^ w) :
    (bs.At a).size = bs.length := by
  unfold List.At
  rw [ExtHashMap.size_ofList]
  · simp
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_mapIdx] at hi hj
    have hi_w := Nat.lt_of_lt_of_le hi hw
    have hj_w := Nat.lt_of_lt_of_le hj hw
    simp only [List.getElem_mapIdx, beq_eq_false_iff_ne, Ne]
    intro h_eq
    have h_cancel := congrArg (fun x => (x - a).toNat) h_eq
    simp [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi_w, Nat.mod_eq_of_lt hj_w] at h_cancel
    omega

namespace Std.ExtHashMap

section
variable {key value : Type} [BEq key] [Hashable key] [LawfulHashable key] [LawfulBEq key]

theorem get?_union_left_of_disjoint {m₁ m₂ : ExtHashMap key value}
    (hdisj : m₁.inter m₂ = ∅) {k} (hk : k ∈ m₁) :
    (m₁.union m₂).get? k = m₁.get? k := by
  have : k ∉ m₂ := fun h2 =>
    eq_empty_iff_forall_not_mem.mp hdisj k (by grind [inter_eq, mem_inter_iff])
  grind [union_eq, getElem?_union]

theorem get?_union_right_of_mem {m₁ m₂ : ExtHashMap key value} {k} (hk : k ∈ m₂) :
    (m₁.union m₂).get? k = m₂.get? k := by
  grind [union_eq, getElem?_union]

end

end Std.ExtHashMap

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
    simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h ⊢
    grind

theorem Mem.loadBytes_At {w} (bs : List UInt8) (a : BitVec w) (h : bs.length ≤ 2 ^ w) :
    Mem.loadBytes (bs.At a) a bs.length = some bs := by
  unfold Mem.loadBytes
  have hmap : (List.range bs.length).map (fun i => (bs.At a).get? (a + .ofNat w i)) = bs.map some := by
    apply List.ext_getElem
    · simp
    · intro i _ hi2
      have hi : i < bs.length := by simpa using hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [get?_At_idx bs a i (Nat.lt_of_lt_of_le hi h) h, List.getElem?_eq_getElem hi]
  rw [hmap]
  exact List.mapM_id_map_some bs

theorem Mem.loadBytes_union_left_of_disjoint {w} {m₁ m₂ : Mem w} {a n bs}
    (hdisj : m₁.inter m₂ = ∅) (hload : m₁.loadBytes a n = some bs) :
    Mem.loadBytes (m₁.union m₂) a n = some bs :=
  List.mapM_id_map_congr hload fun _ _ _ hget => by
    grind [ExtHashMap.get?_union_left_of_disjoint, ExtHashMap.mem_iff_isSome_getElem?]

theorem Mem.loadBytes_union_right {w} {m₁ m₂ : Mem w} {a n bs}
    (hload : m₂.loadBytes a n = some bs) :
    Mem.loadBytes (m₁.union m₂) a n = some bs :=
  List.mapM_id_map_congr hload fun _ _ _ hget => by
    grind [ExtHashMap.get?_union_right_of_mem, ExtHashMap.mem_iff_isSome_getElem?]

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
