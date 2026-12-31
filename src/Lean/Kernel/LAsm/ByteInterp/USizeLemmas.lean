/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public section

namespace Lean.Kernel.LAsm.ByteInterp

private theorem numBits_ge_32 : 32 ≤ System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> omega

theorem usize_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n :=
  USize.toNat_ofNat_of_lt_32 h

theorem usize_add_toNat {x : USize} {k : Nat} (hk : k < 2 ^ 32)
    (h : x.toNat + k < USize.size) : (x + OfNat.ofNat k).toNat = x.toNat + k := by
  rw [USize.toNat_add, show (OfNat.ofNat k : USize).toNat = k from usize_ofNat_lt hk,
    ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

theorem usize_shl_toNat {x : USize} {k : Nat} (hk : k < 32)
    (h : x.toNat * 2 ^ k < USize.size) : (x <<< OfNat.ofNat k).toNat = x.toNat * 2 ^ k := by
  have := numBits_ge_32
  rw [USize.toNat_shiftLeft, show (OfNat.ofNat k : USize).toNat = k from usize_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega : k < System.Platform.numBits), Nat.shiftLeft_eq,
    ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

theorem lt_usize_of_lt_u32 {n : Nat} (h : n < 2 ^ 32) : n < USize.size :=
  Nat.lt_of_lt_of_le h USize.le_size

theorem usize_shl3_toNat {pc : USize} (h : pc.toNat * 8 < USize.size) :
    (pc <<< 3).toNat = pc.toNat * 8 :=
  usize_shl_toNat (k := 3) (by decide) h

theorem usize_shr3_toNat (x : USize) : (x >>> 3).toNat = x.toNat / 8 := by
  have hnb : 3 < System.Platform.numBits := by have := numBits_ge_32; omega
  rw [USize.toNat_shiftRight, show (3 : USize).toNat = 3 from usize_ofNat_lt (by decide),
    Nat.mod_eq_of_lt hnb, Nat.shiftRight_eq_div_pow]

theorem usize_pc_add1_shl3 {pc : USize} {n : Nat} (hpc : pc.toNat < n)
    (hn : n * 8 < USize.size) : (pc <<< 3) + (8 : USize) = (pc + 1) <<< 3 := by
  have hpc1 : (pc + 1).toNat = pc.toNat + 1 := usize_add_toNat (k := 1) (by decide) (by omega)
  apply USize.toNat.inj
  rw [usize_add_toNat (k := 8) (by decide) (by rw [usize_shl3_toNat (by omega)]; omega),
    usize_shl3_toNat (by omega), usize_shl3_toNat (by rw [hpc1]; omega), hpc1]
  omega

theorem usize_shl3_u8 (s : UInt8) : (s.toUSize <<< 3).toNat = s.toNat * 8 := by
  have := s.toNat_lt
  have := USize.le_size
  simpa using usize_shl3_toNat (pc := s.toUSize) (by simp; omega)

theorem usize_add8_sub8 (x : USize) : x + 8 - 8 = x :=
  USize.eq_of_toBitVec_eq (by simp)

theorem usize_sub8_add8 (x : USize) : x - 8 + 8 = x :=
  USize.eq_of_toBitVec_eq (by simp)

theorem usize_add1_lt {d : USize} (hd : d.toNat < 2 ^ 31) : (d + 1).toNat = d.toNat + 1 := by
  have := USize.le_size
  exact usize_add_toNat (k := 1) (by decide) (by omega)

theorem usize_sub1_pos {d : USize} (hd : (0 : USize) < d) : (d - 1).toNat = d.toNat - 1 := by
  have hpos := USize.lt_iff_toNat_lt.mp hd
  have h1 : (1 : USize) ≤ d := USize.le_iff_toNat_le.mpr (by rw [USize.toNat_one]; omega)
  rw [USize.toNat_sub_of_le d 1 h1, USize.toNat_one]

theorem usize_toUInt64_toUSize (x : USize) : x.toUInt64.toUSize = x :=
  USize.toNat.inj (by
    rw [UInt64.toNat_toUSize, USize.toNat_toUInt64, ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt x.toNat_lt_size])

theorem u64_toUSize_add_le {n k : Nat} {addr : UInt64} (hn : n < USize.size)
    (hb : addr.toNat + k ≤ n) : addr.toUSize.toNat + k ≤ n := by
  rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  exact hb

theorem array_usize_lt {α : Type} {a : Array α} {i : USize} (h : i < a.usize) :
    i.toNat < a.size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) USize.toNat_ofNat_le

theorem array_usize_ge {α : Type} {a : Array α} {i : USize} (h : ¬i < a.usize)
    (ha : a.size < 2 ^ 32) : a.size ≤ i.toNat := by
  have hle : a.usize.toNat ≤ i.toNat :=
    Nat.le_of_not_lt (fun hlt => h (USize.lt_iff_toNat_lt.mpr hlt))
  rw [show a.usize.toNat = a.size from usize_ofNat_lt ha] at hle
  exact hle

end Lean.Kernel.LAsm.ByteInterp
