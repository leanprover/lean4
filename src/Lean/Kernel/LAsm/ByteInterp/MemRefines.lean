/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Mem
import Lean.Kernel.LAsm.MemLemmas
import Lean.Kernel.LAsm.ByteInterp.ByteArrayLemmas
import Lean.Kernel.LAsm.ByteInterp.USizeLemmas
import Lean.Kernel.LAsm.ByteInterp.BvBitTactics

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.ByteInterp

@[expose] def BufFit (buf : ByteArray) : Prop :=
  buf.size + 8 < USize.size

@[expose] def MemRefines (buf : ByteArray) (m : Mem 64) : Prop :=
  ∀ (p : BitVec 64) (b : UInt8), m p = some b → ∃ h : p.toNat < buf.size, buf[p.toNat]'h = b

theorem BufFit.size_lt_usize {buf : ByteArray} (h : BufFit buf) : buf.size < USize.size := by
  unfold BufFit at h
  omega

private theorem BufFit.size_add_8_lt_2p64 {buf : ByteArray} (h : BufFit buf) :
    buf.size + 8 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h USize.size_le

theorem BufFit.size_lt_2p64 {buf : ByteArray} (h : BufFit buf) : buf.size < 2 ^ 64 := by
  have := h.size_add_8_lt_2p64
  omega

theorem BufFit.of_size_eq {buf₁ buf₂ : ByteArray} (heq : buf₁.size = buf₂.size)
    (hfit : BufFit buf₂) : BufFit buf₁ := by
  rwa [BufFit, heq]

private theorem MemRefines.lt_size {buf : ByteArray} {m : Mem 64} (href : MemRefines buf m)
    {p : BitVec 64} {b : UInt8} (h : m p = some b) : p.toNat < buf.size :=
  (href p b h).1

private theorem ba_getElem_uset (a : ByteArray) (i : USize) (b : UInt8) (h : i.toNat < a.size)
    (j : Nat) (hj : j < (a.uset i b h).size) :
    (a.uset i b h)[j]'hj =
      if j = i.toNat then b
      else a[j]'(by have : (a.uset i b h).size = a.size := Array.size_uset h; omega) := by
  change (a.data.set i.toNat b h)[j]'(by
    rw [Array.size_set]; exact Nat.lt_of_lt_of_eq hj (Array.size_uset h)) = _
  rw [Array.getElem_set]
  split <;> simp_all [ByteArray.getElem_eq_getElem_data, eq_comm]

private theorem bv64_add_ofNat_toNat {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem loadBytes_bounds_of_refines {buf : ByteArray} {m : Mem 64} {a : BitVec 64} {n : Nat}
    {bs : List UInt8} (href : MemRefines buf m) (hload : m.loadBytes a n = some bs)
    (hwrap : a.toNat + n ≤ 2 ^ 64) (hpos : 0 < n) : a.toNat + n ≤ buf.size := by
  have hlast_lt := href.lt_size (Mem.loadBytes_getElem hload (n - 1) (by omega))
  rw [bv64_add_ofNat_toNat (by omega)] at hlast_lt
  omega

theorem loadBytes_bounds_usize_of_refines {buf : ByteArray} {m : Mem 64} {a : BitVec 64} {k : Nat}
    {bs : List UInt8} (hfit : BufFit buf) (href : MemRefines buf m)
    (hload : m.loadBytes a k = some bs) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    a.toNat + k ≤ buf.size ∧ a.toNat < USize.size ∧
      (USize.ofNat a.toNat).toNat = a.toNat ∧ (UInt64.ofBitVec a).toUSize.toNat = a.toNat := by
  have ha_lt : a.toNat < buf.size :=
    href.lt_size (by simpa using Mem.loadBytes_getElem hload 0 (by omega))
  have h2p64 := hfit.size_add_8_lt_2p64
  have hsz := hfit.size_lt_usize
  refine ⟨loadBytes_bounds_of_refines href hload (by omega) (by omega), by omega, ?_, ?_⟩
  · rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
  · rw [UInt64.toNat_toUSize, UInt64.toNat_ofBitVec, ← USize.size_eq_two_pow,
      Nat.mod_eq_of_lt (by omega)]

theorem storeBytesOk_bounds_usize_of_refines {buf : ByteArray} {m : Mem 64} {a : BitVec 64}
    {k : Nat} (hfit : BufFit buf) (href : MemRefines buf m)
    (hok : (m.loadBytes a k).isSome = true) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    a.toNat + k ≤ buf.size ∧ a.toNat < USize.size ∧
      (USize.ofNat a.toNat).toNat = a.toNat ∧ (UInt64.ofBitVec a).toUSize.toNat = a.toNat := by
  obtain ⟨_, hload⟩ := Option.isSome_iff_exists.mp hok
  exact loadBytes_bounds_usize_of_refines hfit href hload hk1 hk8

private theorem loadBytes_eq_ofFn_small {buf : ByteArray} {m : Mem 64} {a : BitVec 64} {k : Nat}
    {bs : List UInt8} {off : USize} (hfit : BufFit buf) (href : MemRefines buf m)
    (hload : m.loadBytes a k = some bs)
    (hoff : off.toNat = a.toNat) (hb : off.toNat + k ≤ buf.size) :
    bs = List.ofFn (fun i : Fin k => buf[off.toNat + i.val]'(by omega)) := by
  have h2p64 := hfit.size_add_8_lt_2p64
  apply List.ext_getElem (by simp [Mem.loadBytes_length hload])
  intro i hi _
  rw [List.getElem_ofFn]
  have hi' : i < k := by rw [Mem.loadBytes_length hload] at hi; exact hi
  have haddr := bv64_add_ofNat_toNat (a := a) (i := i) (by omega)
  obtain ⟨_, heq⟩ := href _ _ (Mem.loadBytes_getElem hload i hi')
  exact heq.symm.trans (by congr 1; simp [haddr, hoff])

private theorem u64_byte_eq_ofNat (b : UInt8) : b.toUInt64 = UInt64.ofNat (Nat.ofBytes [b]) :=
  UInt64.toNat.inj (by have := b.toNat_lt; simp [Nat.ofBytes])

private theorem nat_or_shl (x y k : Nat) (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + y * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

private theorem u64_or_shl_ofBytes (bs : List UInt8) (b : UInt8) (s : UInt64)
    (hs : s.toNat = 8 * bs.length) (hlen : bs.length < 8) :
    UInt64.ofNat (Nat.ofBytes bs) ||| (b.toUInt64 <<< s) =
      UInt64.ofNat (Nat.ofBytes (bs ++ [b])) := by
  have hlt := Nat.ofBytes_lt bs
  have hpow64 : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul_lt : b.toNat * 2 ^ (8 * bs.length) < 2 ^ 64 := by
    calc b.toNat * 2 ^ (8 * bs.length)
        < 2 ^ 8 * 2 ^ (8 * bs.length) := Nat.mul_lt_mul_of_pos_right b.toNat_lt (Nat.two_pow_pos _)
      _ = 2 ^ (8 + 8 * bs.length) := (Nat.pow_add 2 8 _).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hres_lt : Nat.ofBytes (bs ++ [b]) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.ofBytes_lt _) (Nat.pow_le_pow_right (by decide) (by simp; omega))
  apply UInt64.toNat.inj
  rw [UInt64.toNat_or, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow64),
    UInt64.toNat_shiftLeft, hs, Nat.mod_eq_of_lt (by omega : 8 * bs.length < 64),
    UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (by rwa [Nat.shiftLeft_eq]), nat_or_shl _ _ _ hlt,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hres_lt, Nat.ofBytes_append, Nat.mul_comm]
  simp [Nat.ofBytes]

private theorem u32_or_toUInt64 (a b : UInt32) :
    (a ||| b).toUInt64 = a.toUInt64 ||| b.toUInt64 :=
  UInt64.toNat.inj (by simp [UInt32.toNat_toUInt64])

private theorem u8_toUInt32_shl_toUInt64 (b : UInt8) (s : UInt32) (hs : s.toNat ≤ 24) :
    (b.toUInt32 <<< s).toUInt64 = b.toUInt64 <<< s.toUInt64 :=
  UInt64.toBitVec_inj.mp (by bv_bit_grind)

theorem uget_of_loadBytes1 {buf : ByteArray} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {off : USize} (hfit : BufFit buf) (href : MemRefines buf m)
    (hload : m.loadBytes a 1 = some bs) (hoff : off.toNat = a.toNat) (h : off.toNat < buf.size) :
    (buf.uget off h).toUInt64 = UInt64.ofNat (Nat.ofBytes bs) := by
  rw [loadBytes_eq_ofFn_small hfit href hload hoff (by omega)]
  change (buf[off.toNat]'h).toUInt64 = _
  rw [u64_byte_eq_ofNat]
  simp [List.ofFn_succ]

theorem uget2_of_loadBytes2 {buf : ByteArray} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {off : USize} (hfit : BufFit buf) (href : MemRefines buf m)
    (hload : m.loadBytes a 2 = some bs) (hoff : off.toNat = a.toNat)
    (h0 : off.toNat < buf.size) (h1 : (off + 1).toNat < buf.size)
    (hb : off.toNat + 2 ≤ buf.size) :
    (buf.uget off h0).toUInt64 ||| ((buf.uget (off + 1) h1).toUInt64 <<< 8) =
      UInt64.ofNat (Nat.ofBytes bs) := by
  have hsz := hfit.size_lt_usize
  have hadd : (off + 1).toNat = off.toNat + 1 := usize_add_toNat (k := 1) (by decide) (by omega)
  rw [loadBytes_eq_ofFn_small hfit href hload hoff hb]
  change (buf[off.toNat]'h0).toUInt64 ||| ((buf[(off + 1).toNat]'h1).toUInt64 <<< 8) = _
  rw [show buf[(off + 1).toNat]'h1 = buf[off.toNat + 1]'(by omega) by congr 1,
    u64_byte_eq_ofNat, u64_or_shl_ofBytes _ _ _ (by simp) (by simp)]
  simp [List.ofFn_succ]

theorem ugetUInt32LE_of_loadBytes4 {buf : ByteArray} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {off : USize} (hfit : BufFit buf) (href : MemRefines buf m)
    (hload : m.loadBytes a 4 = some bs) (hoff : off.toNat = a.toNat)
    (h : off.toNat + 4 ≤ buf.size) :
    (buf.ugetUInt32LE off h).toUInt64 = UInt64.ofNat (Nat.ofBytes bs) := by
  rw [loadBytes_eq_ofFn_small hfit href hload hoff h, ByteArray.ugetUInt32LE_eq_bytes]
  repeat rw [u32_or_toUInt64]
  rw [show (buf[off.toNat].toUInt32).toUInt64 = buf[off.toNat].toUInt64 from rfl,
    u8_toUInt32_shl_toUInt64 _ 8 (by decide), u8_toUInt32_shl_toUInt64 _ 16 (by decide),
    u8_toUInt32_shl_toUInt64 _ 24 (by decide), u64_byte_eq_ofNat]
  repeat rw [u64_or_shl_ofBytes _ _ _ (by simp) (by simp)]
  simp [List.ofFn_succ]

theorem ugetUInt64LE_of_loadBytes8 {buf : ByteArray} {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    {off : USize} (hfit : BufFit buf) (href : MemRefines buf m)
    (hload : m.loadBytes a 8 = some bs) (hoff : off.toNat = a.toNat)
    (h : off.toNat + 8 ≤ buf.size) :
    buf.ugetUInt64LE off h = UInt64.ofNat (Nat.ofBytes bs) := by
  rw [loadBytes_eq_ofFn_small hfit href hload hoff h, ByteArray.ugetUInt64LE_eq_bytes,
    u64_byte_eq_ofNat]
  repeat rw [u64_or_shl_ofBytes _ _ _ (by simp) (by simp)]
  simp [List.ofFn_succ]

@[expose] def SliceUpdate (buf buf' : ByteArray) (off : Nat) (bs : List UInt8) : Prop :=
  ∃ hsz : buf'.size = buf.size, ∀ (j : Nat) (hj : j < buf'.size),
    buf'[j]'hj =
      if h : off ≤ j ∧ j < off + bs.length then bs[j - off]'(by omega) else buf[j]'(hsz ▸ hj)

private theorem sliceUpdate_compose {b0 b1 b2 : ByteArray} {off1 off2 : Nat} {xs ys : List UInt8}
    (h1 : SliceUpdate b0 b1 off1 xs) (h2 : SliceUpdate b1 b2 off2 ys)
    (hcat : off2 = off1 + xs.length) : SliceUpdate b0 b2 off1 (xs ++ ys) := by
  obtain ⟨s1, g1⟩ := h1
  obtain ⟨s2, g2⟩ := h2
  refine ⟨s2.trans s1, fun j hj => ?_⟩
  grind

private theorem sliceUpdate_uset (buf : ByteArray) (off : USize) (b : UInt8)
    (h : off.toNat < buf.size) :
    SliceUpdate buf (buf.uset off b h) off.toNat [b] :=
  ⟨Array.size_uset h, fun j hj => by rw [ba_getElem_uset]; grind⟩

private theorem memRefines_of_sliceUpdate {buf buf' : ByteArray} {m : Mem 64} {a : BitVec 64}
    {bs : List UInt8} (hfit : BufFit buf) (href : MemRefines buf m)
    (hbounds : a.toNat + bs.length ≤ buf.size) (hupd : SliceUpdate buf buf' a.toNat bs) :
    MemRefines buf' (m.storeBytes a bs) := by
  obtain ⟨hsz, hget⟩ := hupd
  have := hfit.size_lt_2p64
  intro p b hm
  unfold Mem.storeBytes Mem.union at hm
  rw [Mem.At_apply_of_le (by omega)] at hm
  split at hm
  · cases hm
    exact ⟨by omega, by grind⟩
  · obtain ⟨hlt, heq⟩ := href p b hm
    exact ⟨by omega, by grind⟩

theorem memRefines_union_storeBytes {buf buf' : ByteArray} {romem m : Mem 64} {a : BitVec 64}
    {bs : List UInt8} (hfit : BufFit buf) (hdisj : romem.inter m = ∅)
    (href : MemRefines buf (romem.union m)) (hok : (m.loadBytes a bs.length).isSome = true)
    (hbounds : a.toNat + bs.length ≤ buf.size) (hupd : SliceUpdate buf buf' a.toNat bs) :
    MemRefines buf' (romem.union (m.storeBytes a bs)) ∧
      romem.inter (m.storeBytes a bs) = ∅ := by
  have ⟨heq, hdisj'⟩ := Mem.storeBytes_union_right_of_disjoint hdisj hok
  exact ⟨heq ▸ memRefines_of_sliceUpdate hfit href hbounds hupd, hdisj'⟩

private theorem nat_toBytes_u64_getElem (v : UInt64) (k i : Nat) (hi : i < k) (hi8 : i < 8) :
    (Nat.toBytes k v.toNat)[i]'(by rw [Nat.toBytes_length]; exact hi) =
      (v >>> UInt64.ofNat (i * 8)).toUInt8 := by
  rw [Nat.toBytes_getElem k v.toNat i hi]
  apply UInt8.toNat.inj
  have hshift : (UInt64.ofNat (i * 8)).toNat % 64 = i * 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpow : 256 ^ i = 2 ^ (i * 8) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.mul_comm]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hshift, Nat.shiftRight_eq_div_pow, ← hpow]
  simp [Nat.toUInt8, UInt8.toNat_ofNat']

private theorem nat_toBytes_u32_getElem (v : UInt64) (i : Nat) (hi : i < 4) :
    (Nat.toBytes 4 v.toNat)[i]'(by rw [Nat.toBytes_length]; exact hi) =
      (v.toUInt32 >>> UInt32.ofNat (i * 8)).toUInt8 := by
  rw [nat_toBytes_u64_getElem v 4 i hi (by omega)]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    exact UInt8.eq_of_toBitVec_eq (by bv_bit_grind)

private theorem nat_toBytes_u64_eq_ofFn (v : UInt64) (k : Nat) (hk : k ≤ 8) :
    Nat.toBytes k v.toNat =
      List.ofFn (fun i : Fin k => (v >>> UInt64.ofNat (i.val * 8)).toUInt8) := by
  apply List.ext_getElem (by simp [Nat.toBytes_length])
  intro i hi _
  simp only [Nat.toBytes_length] at hi
  simpa using nat_toBytes_u64_getElem v k i hi (by omega)

theorem sliceUpdate_uset1 (buf : ByteArray) (off : USize) (a : BitVec 64) (v : UInt64)
    (hoff : off.toNat = a.toNat) (h : off.toNat < buf.size) :
    SliceUpdate buf (buf.uset off v.toUInt8 h) a.toNat (Nat.toBytes 1 v.toNat) := by
  rw [nat_toBytes_u64_eq_ofFn v 1 (by decide), ← hoff]
  simpa [List.ofFn_succ] using sliceUpdate_uset buf off v.toUInt8 h

theorem sliceUpdate_uset2 (buf : ByteArray) (off : USize) (a : BitVec 64) (v : UInt64)
    (hoff : off.toNat = a.toNat) (h0 : off.toNat < buf.size)
    (h1 : (off + 1).toNat < (buf.uset off v.toUInt8 h0).size) (hsz : buf.size < USize.size) :
    SliceUpdate buf ((buf.uset off v.toUInt8 h0).uset (off + 1) (v >>> 8).toUInt8 h1)
      a.toNat (Nat.toBytes 2 v.toNat) := by
  have hadd : (off + 1).toNat = off.toNat + 1 := usize_add_toNat (k := 1) (by decide) (by omega)
  rw [nat_toBytes_u64_eq_ofFn v 2 (by decide), ← hoff]
  simpa [List.ofFn_succ] using sliceUpdate_compose (sliceUpdate_uset buf off v.toUInt8 h0)
    (sliceUpdate_uset _ (off + 1) (v >>> 8).toUInt8 h1) (by simp [hadd])

theorem sliceUpdate_usetUInt32LE (buf : ByteArray) (off : USize) (a : BitVec 64) (v : UInt64)
    (hoff : off.toNat = a.toNat) (h : off.toNat + 4 ≤ buf.size) :
    SliceUpdate buf (buf.usetUInt32LE off v.toUInt32 h) a.toNat (Nat.toBytes 4 v.toNat) := by
  refine ⟨ByteArray.size_usetUInt32LE .., fun j hj => ?_⟩
  rw [ByteArray.getElem_usetUInt32LE]
  simp only [Nat.toBytes_length, ← hoff]
  split
  · next hin => rw [nat_toBytes_u32_getElem v (j - off.toNat) (by omega)]
  · rfl

theorem sliceUpdate_usetUInt64LE (buf : ByteArray) (off : USize) (a : BitVec 64) (v : UInt64)
    (hoff : off.toNat = a.toNat) (h : off.toNat + 8 ≤ buf.size) :
    SliceUpdate buf (buf.usetUInt64LE off v h) a.toNat (Nat.toBytes 8 v.toNat) := by
  refine ⟨ByteArray.size_usetUInt64LE .., fun j hj => ?_⟩
  rw [ByteArray.getElem_usetUInt64LE]
  simp only [Nat.toBytes_length, ← hoff]
  split
  · next hin =>
    have hlt : j - off.toNat < 8 := by omega
    rw [nat_toBytes_u64_getElem v 8 (j - off.toNat) hlt hlt]
  · rfl

theorem memRefines_union {buf : ByteArray} {m₁ m₂ : Mem 64}
    (h₁ : MemRefines buf m₁) (h₂ : MemRefines buf m₂) : MemRefines buf (m₁.union m₂) := by
  intro p b hm
  unfold Mem.union at hm
  cases hm2 : m₂ p with
  | none =>
    rw [hm2] at hm
    exact h₁ p b hm
  | some b' =>
    rw [hm2] at hm
    cases hm
    exact h₂ p b hm2

theorem memRefines_union_right {buf : ByteArray} {m₁ m₂ : Mem 64}
    (h : MemRefines buf (m₁.union m₂)) : MemRefines buf m₂ :=
  fun p b hm2 => h p b (by unfold Mem.union; rw [hm2]; rfl)

theorem memRefines_atBytes_of_eq_slice {buf : ByteArray} {off : Nat} {bs : List UInt8}
    (hbounds : off + bs.length ≤ buf.size) (h2p64 : buf.size ≤ 2 ^ 64)
    (hslice : ∀ (i : Nat) (hi : i < bs.length), buf[off + i]'(by omega) = bs[i]'hi) :
    MemRefines buf (bs.At (BitVec.ofNat 64 off)) := by
  intro p b hm
  cases bs with
  | nil => simp [List.At] at hm
  | cons _ _ =>
    have hoff : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]
      simp at hbounds
      omega
    rw [Mem.At_apply_of_le (by omega)] at hm
    simp only [hoff] at hm
    split at hm
    · cases hm
      exact ⟨by omega, by
        simpa [show off + (p.toNat - off) = p.toNat by omega] using
          hslice (p.toNat - off) (by omega)⟩
    · cases hm

end Lean.Kernel.LAsm.ByteInterp
