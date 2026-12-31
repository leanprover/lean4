/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Boxed
public import Lean.Kernel.LAsm.ByteInterp.Decode
public import Lean.Kernel.LAsm.ByteInterp.Packed
public import Lean.Kernel.LAsm.ByteInterp.PackedLemmas
public import Lean.Kernel.LAsm.ByteInterp.MemRefines
import Lean.Kernel.LAsm.MemLemmas
import Lean.Kernel.LAsm.ByteInterp.InstrLemmas
import Lean.Kernel.LAsm.ByteInterp.BoxedLemmas
import Lean.Kernel.LAsm.ByteInterp.DecodeLemmas
import Lean.Kernel.LAsm.ByteInterp.BvBitTactics

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.ByteInterp.BoxedToPacked

open Lean.Kernel.LAsm.ByteInterp.Packed

private theorem decodeAluWidth_fast {b : UInt8} {w : AluWidth}
    (h : decodeAluWidth b = some w) : fastAluWidth b = w := by
  rw [(decodeAluWidth_eq_some_iff b w).mp h]; cases w <;> rfl

private theorem decodeAluWidth_is64 {b : UInt8} {w : AluWidth}
    (h : decodeAluWidth b = some w) : (b != 0) = (w == .W64) := by
  rw [(decodeAluWidth_eq_some_iff b w).mp h]; cases w <;> rfl

private theorem decodeAluWidth_shift {b : UInt8} {w : AluWidth}
    (h : decodeAluWidth b = some w) : (if b == 0 then 32 else 0) = aluShift w := by
  rw [(decodeAluWidth_eq_some_iff b w).mp h]; cases w <;> rfl

private theorem decodeFloatFmt_fast {b : UInt8} {f : FloatFmt}
    (h : decodeFloatFmt b = some f) : fastFloatFmt b = f := by
  rw [(decodeFloatFmt_eq_some_iff b f).mp h]; cases f <;> rfl

private theorem decodeFCmpOp_fast {b : UInt8} {c : FCmpOp}
    (h : decodeFCmpOp b = some c) : fastFCmpOp b = c := by
  rw [(decodeFCmpOp_eq_some_iff b c).mp h]; cases c <;> rfl

structure FrameRel (frame : List UInt64) (hi : ByteArray) : Prop where
  hiSize : hi.size = 2048
  lenLe  : frame.length ≤ 256
  slotEq : ∀ (s : UInt8), s.toNat < frame.length →
    slotGet hi s hiSize = Boxed.frameGet frame s.toUInt16

private theorem slotGet_slotSet_self (hi : ByteArray) (s : UInt8) (v : UInt64)
    (hhi : hi.size = 2048) :
    slotGet (slotSet hi s v hhi) s (slotSet_size hi s v hhi) = v :=
  ByteArray.ugetUInt64LE_usetUInt64LE_self hi (s.toUSize <<< 3) v (slot_ok_of_2048 s hhi)

private theorem slotGet_slotSet_ne (hi : ByteArray) (s t : UInt8) (v : UInt64) (hne : t ≠ s)
    (hhi : hi.size = 2048) :
    slotGet (slotSet hi s v hhi) t (slotSet_size hi s v hhi) = slotGet hi t hhi :=
  ugetUInt64LE_usetUInt64LE_disj hi (s.toUSize <<< 3) (t.toUSize <<< 3) v
    (slot_ok_of_2048 s hhi) (slot_ok_of_2048 t hhi)
    (by
      have : t.toNat ≠ s.toNat := fun h => hne (UInt8.toNat.inj h)
      rw [usize_shl3_u8, usize_shl3_u8]
      omega)

private theorem slotGet_ite_slotSet (hi : ByteArray) (hhi : hi.size = 2048) (p : Prop)
    [Decidable p] (k : UInt8) (v : UInt64) (s : UInt8)
    (hsz : (if p then slotSet hi k v hhi else hi).size = 2048) :
    slotGet (if p then slotSet hi k v hhi else hi) s hsz =
      if p ∧ s = k then v else slotGet hi s hhi := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, true_and]
    by_cases hs : s = k
    · subst hs; rw [slotGet_slotSet_self]; simp
    · rw [slotGet_slotSet_ne _ _ _ _ hs, ite_eq_right hs]
  · simp [hp]

private theorem slotGet_zero2048 (s : UInt8) :
    slotGet (ByteArray.replicate 2048 0) s (ByteArray.size_replicate 2048 0) = 0 := by
  simp only [slotGet, ByteArray.ugetUInt64LE_eq_bytes, ByteArray.getElem_replicate]
  decide

private theorem frameRel_slotSet {frame : List UInt64} {hi : ByteArray} (h : FrameRel frame hi)
    (s : UInt8) (v : UInt64) :
    FrameRel (Boxed.frameSet frame s.toUInt16 v) (slotSet hi s v h.hiSize) := by
  refine ⟨slotSet_size .., by simpa using h.lenLe, fun t ht => ?_⟩
  rw [Boxed.frameSet_length] at ht
  by_cases hteq : t = s
  · subst hteq
    rw [slotGet_slotSet_self, Boxed.frameGet_frameSet_same _ _ _ (by simpa using ht)]
  · have hne16 : t.toUInt16 ≠ s.toUInt16 :=
      fun hc => hteq (UInt8.toNat.inj (by have := congrArg UInt16.toNat hc; simpa using this))
    rw [slotGet_slotSet_ne hi s t v hteq h.hiSize, h.slotEq t ht,
      Boxed.frameGet_frameSet_ne _ _ _ _ hne16]

private theorem frameRel_slotSet2 {frame : List UInt64} {hi : ByteArray} (h : FrameRel frame hi)
    (s1 s2 : UInt8) {v1 v2 v1' v2' : UInt64} (h1 : v1 = v1') (h2 : v2 = v2') :
    FrameRel (Boxed.frameSet (Boxed.frameSet frame s1.toUInt16 v1') s2.toUInt16 v2')
      (slotSet (slotSet hi s1 v1 h.hiSize) s2 v2 (slotSet_size ..)) := by
  subst h1 h2
  exact frameRel_slotSet (frameRel_slotSet h s1 v1) s2 v2

private theorem frameRel_writeArgs2048 {frame : List UInt64} {hi : ByteArray}
    (h : FrameRel frame hi) (args : List UInt64) (idx : Nat) (hbd : idx + args.length ≤ 256) :
    FrameRel (Boxed.writeSlice frame idx args) (writeArgs2048 hi h.hiSize args idx hbd) := by
  induction args generalizing frame hi idx with
  | nil => exact h
  | cons v vs ih =>
    have hlt : idx < 256 := by simp at hbd; omega
    dsimp only [writeArgs2048, Boxed.writeSlice]
    have hstep := frameRel_slotSet h (UInt8.ofNat idx) v
    have hsNat : (UInt8.ofNat idx).toUInt16.toNat = idx := by
      rw [UInt8.toNat_toUInt16, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    unfold Boxed.frameSet at hstep
    rw [hsNat] at hstep
    exact ih hstep (idx + 1) (by simp at hbd; omega)

private theorem writeSlice_initFrame_nil_eq (numSlots : Nat) (args : List UInt64) :
    Boxed.writeSlice (Boxed.initFrame numSlots []) 0 args = Boxed.initFrame numSlots args := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  rw [Boxed.initFrame_length] at h2
  rw [Boxed.getElem_writeSlice]
  split
  · simpa using (Boxed.getElem_initFrame_lt numSlots args i (by omega) h2).symm
  · rw [Boxed.getElem_initFrame_ge numSlots [] i (Nat.zero_le i) h2,
      Boxed.getElem_initFrame_ge numSlots args i (by omega) h2]

private theorem u16_add1_toNat {i : UInt16} (h : i.toNat + 1 < 65536) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [UInt16.toNat_add]
  simp [Nat.mod_eq_of_lt h]

private theorem FrameRel.slotGet_add {frame : List UInt64} {hi : ByteArray}
    (h : FrameRel frame hi) (base k : UInt8) (hlt : base.toNat + k.toNat < frame.length) :
    slotGet hi (base + k) h.hiSize = frame.getD (base.toNat + k.toNat) 0 := by
  have := h.lenLe
  have hsum : (base + k).toNat = base.toNat + k.toNat := by
    rw [UInt8.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [h.slotEq _ (by omega), Boxed.frameGet, UInt8.toNat_toUInt16, hsum]

private theorem copySlotsLoopCold_size (src dst : ByteArray) (srcBase dstBase : UInt8)
    (i count : UInt16) (hsrc : src.size = 2048) (hdst : dst.size = 2048) :
    (copySlotsLoopCold src dst srcBase dstBase i count hsrc hdst).size = 2048 := by
  fun_induction copySlotsLoopCold src dst srcBase dstBase i count hsrc hdst <;> assumption

private theorem copySlotsLoopCold_slotGet (src dst : ByteArray) (srcBase dstBase : UInt8)
    (i count : UInt16) (hsrc : src.size = 2048) (hdst : dst.size = 2048)
    (hdstB : dstBase.toNat + count.toNat ≤ 256)
    (s : UInt8) (hsz : (copySlotsLoopCold src dst srcBase dstBase i count hsrc hdst).size = 2048) :
    slotGet (copySlotsLoopCold src dst srcBase dstBase i count hsrc hdst) s hsz =
      if dstBase.toNat + i.toNat ≤ s.toNat ∧ s.toNat < dstBase.toNat + count.toNat then
        slotGet src (srcBase + (s - dstBase)) hsrc
      else
        slotGet dst s hdst := by
  fun_induction copySlotsLoopCold src dst srcBase dstBase i count hsrc hdst with
  | case1 dst i hdst hlt v _ ih =>
    have hiLt := UInt16.lt_iff_toNat_lt.mp hlt
    have hiU8 : i.toUInt8.toNat = i.toNat := by
      rw [UInt16.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
    have hi1 := u16_add1_toNat (i := i) (by omega)
    have hsumD : (dstBase + i.toUInt8).toNat = dstBase.toNat + i.toNat := by
      rw [UInt8.toNat_add, hiU8, Nat.mod_eq_of_lt (by omega)]
    rw [ih hsz]
    by_cases hse : s = dstBase + i.toUInt8
    · subst hse
      have hsub : (dstBase + i.toUInt8) - dstBase = i.toUInt8 := UInt8.toNat.inj (by
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by omega)), hsumD, hiU8]; omega)
      rw [slotGet_slotSet_self, hsumD, hsub, hi1, ite_eq_right (by omega), ite_eq_left (by omega)]
    · have hne : s.toNat ≠ dstBase.toNat + i.toNat :=
        fun hc => hse (UInt8.toNat.inj (hc.trans hsumD.symm))
      rw [slotGet_slotSet_ne _ _ _ _ hse, hi1]
      grind
  | case2 dst i hdst hge =>
    have : count.toNat ≤ i.toNat := Nat.le_of_not_lt (fun h => hge (UInt16.lt_iff_toNat_lt.mpr h))
    rw [ite_eq_right (by omega)]

private def candTail (cand : ByteArray) (hcand : cand.size = 2048) (arity numSlots : UInt16) :
    List UInt64 :=
  List.ofFn (fun i : Fin (numSlots.toNat - arity.toNat) =>
    slotGet cand (UInt8.ofNat (arity.toNat + i.val)) hcand)

private theorem candTail_length (cand : ByteArray) (hcand : cand.size = 2048)
    (arity numSlots : UInt16) :
    (candTail cand hcand arity numSlots).length = numSlots.toNat - arity.toNat :=
  List.length_ofFn

private theorem args_append_tail_length (srcFrame : List UInt64) (cand : ByteArray)
    (hcand : cand.size = 2048) (argBase : Nat) (arity numSlots : UInt16)
    (har : arity.toNat ≤ numSlots.toNat) :
    (Boxed.readSlice srcFrame argBase arity.toNat ++ candTail cand hcand arity numSlots).length =
      numSlots.toNat := by
  simp [candTail_length]
  omega

private theorem frameGet_args_append_tail {srcFrame : List UInt64} {cand : ByteArray}
    (hcand : cand.size = 2048) (argBase : UInt8) (arity numSlots : UInt16)
    (har : arity.toNat ≤ numSlots.toNat) (hns : numSlots.toNat ≤ 256) (s : UInt8)
    (hs : s.toNat < numSlots.toNat) :
    Boxed.frameGet
      (Boxed.readSlice srcFrame argBase.toNat arity.toNat ++ candTail cand hcand arity numSlots)
      s.toUInt16 =
      if s.toNat < arity.toNat then srcFrame.getD (argBase.toNat + s.toNat) 0
      else slotGet cand s hcand := by
  have hlen := args_append_tail_length srcFrame cand hcand argBase.toNat arity numSlots har
  rw [Boxed.frameGet_eq_getElem _ _ (by simpa [hlen] using hs)]
  by_cases hlt : s.toNat < arity.toNat
  · rw [ite_eq_left hlt, List.getElem_append_left (by simp [hlt])]
    simpa [UInt8.toNat_toUInt16] using
      Boxed.readSlice_getElem srcFrame argBase.toNat arity.toNat s.toNat hlt
  · rw [ite_eq_right hlt, List.getElem_append_right (by simp; omega)]
    simp only [candTail, Boxed.readSlice_length, UInt8.toNat_toUInt16, List.getElem_ofFn]
    congr 1
    apply UInt8.toNat.inj
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega

private theorem frameRel_calleeDemonic {srcFrame : List UInt64} {srcHi cand : ByteArray}
    (hsrcRel : FrameRel srcFrame srcHi) (hcand : cand.size = 2048) (argBase : UInt8)
    (arity numSlots : UInt16) (har : arity.toNat ≤ numSlots.toNat) (hns : numSlots.toNat ≤ 256)
    (hargLen : argBase.toNat + arity.toNat ≤ srcFrame.length) :
    FrameRel
      (Boxed.readSlice srcFrame argBase.toNat arity.toNat ++ candTail cand hcand arity numSlots)
      (copySlotsLoopCold srcHi cand argBase 0 0 arity hsrcRel.hiSize hcand) := by
  have hlen := args_append_tail_length srcFrame cand hcand argBase.toNat arity numSlots har
  refine ⟨copySlotsLoopCold_size .., hlen ▸ hns, fun s hs => ?_⟩
  rw [hlen] at hs
  rw [copySlotsLoopCold_slotGet _ _ _ _ _ _ _ _ (by simp; omega),
    frameGet_args_append_tail hcand argBase arity numSlots har hns s hs]
  by_cases hlt : s.toNat < arity.toNat
  · rw [ite_eq_left (by simp [hlt]), ite_eq_left hlt, show s - 0 = s by simp]
    exact hsrcRel.slotGet_add argBase s (by omega)
  · simp [hlt]

private theorem frameRel_calleeFastDemonic {srcFrame : List UInt64} {srcHi cand : ByteArray}
    (hsrcRel : FrameRel srcFrame srcHi) (hcand : cand.size = 2048) (argBase : UInt8)
    (arity numSlots : UInt16) (har3 : arity ≤ 3) (har : arity.toNat ≤ numSlots.toNat)
    (hns : numSlots.toNat ≤ 256) (hargLen : argBase.toNat + arity.toNat ≤ srcFrame.length) :
    let v0 : UInt64 := if (1 : UInt16) ≤ arity then slotGet srcHi argBase hsrcRel.hiSize else 0
    let v1 : UInt64 :=
      if (2 : UInt16) ≤ arity then slotGet srcHi (argBase + 1) hsrcRel.hiSize else 0
    let v2 : UInt64 := if arity == 3 then slotGet srcHi (argBase + 2) hsrcRel.hiSize else 0
    let c1 := if (1 : UInt16) ≤ arity then slotSet cand 0 v0 hcand else cand
    let hc1Sz : c1.size = 2048 := by
      dsimp only [c1]; split <;> first | exact slotSet_size .. | exact hcand
    let c2 := if (2 : UInt16) ≤ arity then slotSet c1 1 v1 hc1Sz else c1
    let hc2Sz : c2.size = 2048 := by
      dsimp only [c2]; split <;> first | exact slotSet_size .. | exact hc1Sz
    FrameRel
      (Boxed.readSlice srcFrame argBase.toNat arity.toNat ++ candTail cand hcand arity numSlots)
      (if arity == 3 then slotSet c2 2 v2 hc2Sz else c2) := by
  intro v0 v1 v2 c1 hc1Sz c2 hc2Sz
  have hle3 : arity.toNat ≤ 3 := UInt16.le_iff_toNat_le.mp har3
  have hlen := args_append_tail_length srcFrame cand hcand argBase.toNat arity numSlots har
  refine ⟨by split <;> first | exact slotSet_size .. | exact hc2Sz, hlen ▸ hns, fun s hs => ?_⟩
  rw [hlen] at hs
  rw [frameGet_args_append_tail hcand argBase arity numSlots har hns s hs,
    slotGet_ite_slotSet, slotGet_ite_slotSet, slotGet_ite_slotSet]
  by_cases hs2 : s = 2
  · subst hs2
    by_cases ha3 : arity = 3 <;> simp [v2, ha3]
    · simpa [ha3] using hsrcRel.slotGet_add argBase 2 (by simp [ha3] at hargLen ⊢; omega)
    · have : arity.toNat ≠ 3 := fun h => ha3 (UInt16.toNat.inj h); omega
  · by_cases hs1 : s = 1
    · subst hs1
      by_cases ha2 : (2 : UInt16) ≤ arity <;> simp [v1, ha2]
      · have : 2 ≤ arity.toNat := UInt16.le_iff_toNat_le.mp ha2
        simpa [show 1 < arity.toNat by omega] using hsrcRel.slotGet_add argBase 1 (by simp; omega)
      · intro h
        exact absurd (UInt16.le_iff_toNat_le.mpr (by simp; omega)) ha2
    · by_cases hs0 : s = 0
      · subst hs0
        by_cases ha1 : (1 : UInt16) ≤ arity <;> simp [v0, ha1]
        · have : 1 ≤ arity.toNat := UInt16.le_iff_toNat_le.mp ha1
          simpa [show 0 < arity.toNat by omega] using hsrcRel.slotGet_add argBase 0 (by simp; omega)
        · intro h
          exact absurd (UInt16.le_iff_toNat_le.mpr (by simp; omega)) ha1
      · have hne (k : UInt8) (n : Nat) (hk : s ≠ k) (hkn : k.toNat = n) : s.toNat ≠ n :=
          fun h => hk (UInt8.toNat.inj (h.trans hkn.symm))
        have := hne 0 0 hs0 rfl; have := hne 1 1 hs1 rfl; have := hne 2 2 hs2 rfl
        simp [hs0, hs1, hs2, show ¬s.toNat < arity.toNat by omega]

private theorem frameRel_copyRet {srcFrame dstFrame : List UInt64} {srcHi dstHi : ByteArray}
    (hsrcRel : FrameRel srcFrame srcHi) (hdstRel : FrameRel dstFrame dstHi)
    (resBase retBase : UInt8) (retCount : UInt16)
    (hresLen : resBase.toNat + retCount.toNat ≤ srcFrame.length)
    (hretLen : retBase.toNat + retCount.toNat ≤ dstFrame.length) :
    FrameRel
      (Boxed.writeSlice dstFrame retBase.toNat
        (Boxed.readSlice srcFrame resBase.toNat retCount.toNat))
      (copySlotsLoopCold srcHi dstHi resBase retBase 0 retCount hsrcRel.hiSize hdstRel.hiSize) := by
  refine ⟨copySlotsLoopCold_size .., by rw [Boxed.writeSlice_length]; exact hdstRel.lenLe,
    fun s hs => ?_⟩
  rw [Boxed.writeSlice_length] at hs
  rw [copySlotsLoopCold_slotGet _ _ _ _ _ _ _ _ (Nat.le_trans hretLen hdstRel.lenLe)]
  by_cases hin : retBase.toNat ≤ s.toNat ∧ s.toNat < retBase.toNat + retCount.toNat
  · have hsub : (s - retBase).toNat = s.toNat - retBase.toNat :=
      UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr hin.1)
    rw [ite_eq_left (by simpa using hin), hsrcRel.slotGet_add resBase (s - retBase) (by omega),
      hsub, Boxed.frameGet_writeSlice_in _ _ _ _ (by simpa using hin.1) (by simp; omega)
        (by simp; omega),
      Boxed.readSlice_getElem _ _ _ _ (by simp; omega), UInt8.toNat_toUInt16]
  · rw [ite_eq_right (by simpa using hin), hdstRel.slotEq s hs,
      Boxed.frameGet_writeSlice_out _ _ _ _ (by simp; omega)]

private theorem frameRel_readRetSliceCold {frame : List UInt64} {hi : ByteArray}
    (hrel : FrameRel frame hi) (resBase : UInt8) (i retCount : UInt16)
    (hresLen : resBase.toNat + retCount.toNat ≤ frame.length) :
    readRetSliceCold hi resBase i retCount hrel.hiSize =
      Boxed.readSlice frame (resBase.toNat + i.toNat) (retCount.toNat - i.toNat) := by
  have hres := Nat.le_trans hresLen hrel.lenLe
  fun_induction readRetSliceCold hi resBase i retCount hrel.hiSize with
  | case1 i hlt ih =>
    have hiLt := UInt16.lt_iff_toNat_lt.mp hlt
    have hiU8 : i.toUInt8.toNat = i.toNat := by
      rw [UInt16.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
    have hi1 := u16_add1_toNat (i := i) (by omega)
    rw [show retCount.toNat - i.toNat = (retCount.toNat - (i + 1).toNat) + 1 by omega,
      Boxed.readSlice, ih, hi1, hrel.slotGet_add resBase i.toUInt8 (by omega), hiU8, Nat.add_assoc]
  | case2 i hge =>
    have := Nat.le_of_not_lt (fun h => hge (UInt16.lt_iff_toNat_lt.mpr h))
    rw [show retCount.toNat - i.toNat = 0 by omega]
    rfl

private theorem unpackRetBase_pack (rb : UInt8) (rc : UInt16) :
    unpackRetBase (packRetMeta rb rc) = rb := by
  unfold unpackRetBase packRetMeta
  apply UInt8.eq_of_toBitVec_eq
  bv_bit_grind

private theorem unpackRetCount_pack (rb : UInt8) (rc : UInt16) :
    unpackRetCount (packRetMeta rb rc) = rc := by
  unfold unpackRetCount packRetMeta
  apply UInt16.eq_of_toBitVec_eq
  bv_bit_grind

private theorem toStack_length (ctl : CallCtl) (hinv : CallCtlInv ctl) :
    (ctl.toStack hinv).length = ctl.depth.toNat := by
  simp [CallCtl.toStack]

private theorem toStack_cons {ctl : CallCtl} (hinv : CallCtlInv ctl) (hpos : 0 < ctl.depth.toNat) :
    ctl.toStack hinv = ctl.bankEntry hinv (ctl.depth.toNat - 1) (by omega) ::
      (List.range (ctl.depth.toNat - 1)).reverse.map (fun i =>
        if h : i < ctl.depth.toNat then ctl.bankEntry hinv i h else default) := by
  have hrange : (List.range ctl.depth.toNat).reverse =
      (ctl.depth.toNat - 1) :: (List.range (ctl.depth.toNat - 1)).reverse := by
    rw [show ctl.depth.toNat = (ctl.depth.toNat - 1) + 1 by omega, List.range_succ,
      List.reverse_append]
    rfl
  unfold CallCtl.toStack
  rw [hrange, List.map_cons, dite_eq_left (by omega)]

private theorem toStack_cons_depth_pos {ctl : CallCtl} {hinv : CallCtlInv ctl}
    {bf : SavedFrame} {rest : List SavedFrame} (hstk : ctl.toStack hinv = bf :: rest) :
    0 < ctl.depth.toNat := by
  have := congrArg List.length hstk
  rw [toStack_length] at this
  simp at this
  omega

private theorem swapSavedFrames_size (fs : Array ByteArray) (d d1 : USize) (hi : ByteArray)
    (hd : d.toNat < fs.size) (hd1 : d1.toNat < fs.size) :
    (swapSavedFrames fs d d1 hi hd hd1).size = fs.size := by
  simp [swapSavedFrames]

private theorem swapSavedFrames_spec (fs : Array ByteArray) (d d1 : USize) (hi : ByteArray)
    (hd : d.toNat < fs.size) (hd1 : d1.toNat < fs.size) (hne : d.toNat ≠ d1.toNat) :
    let fs2 := swapSavedFrames fs d d1 hi hd hd1
    have hsz : fs2.size = fs.size := swapSavedFrames_size ..
    fs2[d1.toNat]'(hsz ▸ hd1) = emptyFrame ∧
      fs2[d.toNat]'(hsz ▸ hd) = hi ∧
      ∀ (i : Nat) (hi' : i < fs.size), i ≠ d.toNat → i ≠ d1.toNat →
        fs2[i]'(hsz ▸ hi') = fs[i]'hi' := by
  dsimp only [swapSavedFrames]
  simp only [Array.uset]
  refine ⟨?_, Array.getElem_set_self _, fun _ hi' _ _ => ?_⟩
  · rw [Array.getElem_set_ne (h := by omega) (pj := by simp [hd1]), Array.getElem_set_self]
  · rw [Array.getElem_set_ne (h := by omega) (pj := by simp [hi']),
      Array.getElem_set_ne (h := by omega)]

private theorem swapSavedFrames_callCtlInv {fs : Array ByteArray} {ctlBuf hi : ByteArray}
    {d d1 : USize} {rc : UInt16} {sp : UInt64}
    (hd : d.toNat < fs.size) (hd1 : d1.toNat < fs.size) (hne : d.toNat ≠ d1.toNat)
    (hfLe : fs.size ≤ maxFastDepth) (hbufSz : ctlBuf.size = fs.size * 16) (hhi : hi.size = 2048)
    (h2048 : ∀ (i : Nat) (hi' : i < fs.size), i ≠ d.toNat → (fs[i]'hi').size = 2048) :
    CallCtlInv
      { frames := swapSavedFrames fs d d1 hi hd hd1, ctlBuf, depth := d1, retCount := rc, sp } := by
  have hsz := swapSavedFrames_size fs d d1 hi hd hd1
  have hsw := swapSavedFrames_spec fs d d1 hi hd hd1 hne
  refine ⟨by simpa [hsz] using hfLe, by simpa [hsz] using hd1, by simpa [hsz] using hbufSz,
    hsw.1, fun i hi' hne1 => ?_⟩
  have hi0 : i < fs.size := hsz ▸ hi'
  by_cases hid : i = d.toNat
  · subst hid; simpa only [hsw.2.1] using hhi
  · simpa only [hsw.2.2 i hi0 hid hne1] using h2048 i hi0 hid

private theorem pushCtlBuf_size (ctlBuf : ByteArray) (d pcNext : USize) (retBase : UInt8)
    (retCount : UInt16) (hdBd : d.toNat < maxFastDepth) (hsz : d.toNat * 16 + 16 ≤ ctlBuf.size) :
    (pushCtlBuf ctlBuf d pcNext retBase retCount hdBd hsz).size = ctlBuf.size := by
  simp [pushCtlBuf]

private theorem ctlBuf_push_reads (ctlBuf : ByteArray) (d pcNext : USize) (retBase : UInt8)
    (retCount : UInt16) (hdBd : d.toNat < maxFastDepth) (hsz : d.toNat * 16 + 16 ≤ ctlBuf.size) :
    let c2 := pushCtlBuf ctlBuf d pcNext retBase retCount hdBd hsz
    have hc2 : c2.size = ctlBuf.size := pushCtlBuf_size ..
    c2.ugetUInt64LE (d <<< 4) (by rw [hc2, ctl_off0 hdBd]; omega) = pcNext.toUInt64 ∧
      c2.ugetUInt64LE ((d <<< 4) + 8) (by rw [hc2, ctl_off1 hdBd]; omega) =
        packRetMeta retBase retCount ∧
      ∀ (off : USize) (hoff : off.toNat + 8 ≤ d.toNat * 16),
        c2.ugetUInt64LE off (by rw [hc2]; omega) = ctlBuf.ugetUInt64LE off (by omega) := by
  dsimp only [pushCtlBuf]
  have hc1Sz : (ctlBuf.usetUInt64LE (d <<< 4) pcNext.toUInt64
      (by rw [ctl_off0 hdBd]; omega)).size = ctlBuf.size := ByteArray.size_usetUInt64LE ..
  refine ⟨?_, ByteArray.ugetUInt64LE_usetUInt64LE_self .., fun off hoff => ?_⟩
  · rw [ugetUInt64LE_usetUInt64LE_disj _ _ _ _ _ _
      (by left; rw [ctl_off0 hdBd, ctl_off1 hdBd]; omega)]
    exact ByteArray.ugetUInt64LE_usetUInt64LE_self ..
  · rw [ugetUInt64LE_usetUInt64LE_disj _ _ _ _ _ (by rw [hc1Sz]; omega)
          (by left; rw [ctl_off1 hdBd]; omega),
        ugetUInt64LE_usetUInt64LE_disj _ _ _ _ _ (by omega)
          (by left; rw [ctl_off0 hdBd]; omega)]

private theorem bankPush_inv_and_toStack {ctl : CallCtl} (hinv : CallCtlInv ctl)
    {framesG : Array ByteArray} {ctlBufG hi : ByteArray} {pcNext : USize} {retBase : UInt8}
    {calleeRc : UInt16} (hhi : hi.size = 2048) (hltMax : ctl.depth.toNat + 1 < maxFastDepth)
    (hfLeG : framesG.size ≤ maxFastDepth) (hfsGe : ctl.frames.size ≤ framesG.size)
    (hd1G : (ctl.depth + 1).toNat < framesG.size) (hbufG : ctlBufG.size = framesG.size * 16)
    (hfOld : ∀ (i : Nat) (h : i < ctl.frames.size),
      framesG[i]'(Nat.lt_of_lt_of_le h hfsGe) = ctl.frames[i]'h)
    (hfNew : ∀ (i : Nat) (_h1 : ctl.frames.size ≤ i) (h2 : i < framesG.size),
      (framesG[i]'h2).size = 2048)
    (hbufOld : ∀ (off : USize) (hoff : off.toNat + 8 ≤ ctl.ctlBuf.size),
      ctlBufG.ugetUInt64LE off (by rw [hbufG]; have := hinv.ctlBufSz; omega) =
        ctl.ctlBuf.ugetUInt64LE off hoff) :
    have hdBd : ctl.depth.toNat < maxFastDepth := by omega
    have hdG : ctl.depth.toNat < framesG.size := Nat.lt_of_lt_of_le hinv.depthLt hfsGe
    let d1 := ctl.depth + 1
    let frames2 := swapSavedFrames framesG ctl.depth d1 hi hdG hd1G
    let c2 := pushCtlBuf ctlBufG ctl.depth pcNext retBase ctl.retCount hdBd (by rw [hbufG]; omega)
    let ctl' : CallCtl :=
      { frames := frames2, ctlBuf := c2, depth := d1, retCount := calleeRc, sp := ctl.sp }
    ∃ hinv' : CallCtlInv ctl',
      ctl'.toStack hinv' = ⟨pcNext, hi, retBase, ctl.retCount⟩ :: ctl.toStack hinv := by
  intro hdBd hdG d1 frames2 c2 ctl'
  have hd1U : d1.toNat = ctl.depth.toNat + 1 := usize_add1_lt (Nat.lt_trans hdBd (by decide))
  have hne : ctl.depth.toNat ≠ d1.toNat := by omega
  have hsw := swapSavedFrames_spec framesG ctl.depth d1 hi hdG hd1G hne
  have hbuf := ctlBuf_push_reads ctlBufG ctl.depth pcNext retBase ctl.retCount hdBd
    (by rw [hbufG]; omega)
  have hinv' : CallCtlInv ctl' :=
    swapSavedFrames_callCtlInv hdG hd1G hne hfLeG
      (by simpa [c2, pushCtlBuf_size] using hbufG) hhi
      (fun i hiG hid => if hlt : i < ctl.frames.size then
        by rw [hfOld i hlt]; exact hinv.frames2048 i hlt hid else hfNew i (by omega) hiG)
  refine ⟨hinv', ?_⟩
  rw [toStack_cons hinv' (by change 0 < d1.toNat; omega)]
  have hsub : ctl'.depth.toNat - 1 = ctl.depth.toNat := by change d1.toNat - 1 = _; omega
  congr 1
  · have hdEq : USize.ofNat ctl.depth.toNat = ctl.depth :=
      USize.toNat.inj (usize_ofNat_lt (by unfold maxFastDepth at hdBd; omega))
    unfold CallCtl.bankEntry
    simp only [hsub, hdEq, ctl']
    rw [hbuf.1, hbuf.2.1, usize_toUInt64_toUSize, unpackRetBase_pack, unpackRetCount_pack]
    congr 1
    exact hsw.2.1
  · rw [hsub]; unfold CallCtl.toStack
    apply List.map_congr_left
    intro i hiMem
    have hiLt : i < ctl.depth.toNat := List.mem_range.mp (List.mem_reverse.mp hiMem)
    rw [dite_eq_left (by change i < d1.toNat; omega), dite_eq_left hiLt]
    have hiU : (USize.ofNat i).toNat = i :=
      usize_ofNat_lt (by unfold maxFastDepth at hdBd; omega)
    have hread (off : USize) (hoff : off.toNat + 8 ≤ ctl.depth.toNat * 16) :
        c2.ugetUInt64LE off (by rw [pushCtlBuf_size, hbufG]; omega) =
          ctl.ctlBuf.ugetUInt64LE off (by rw [hinv.ctlBufSz]; have := hinv.depthLt; omega) :=
      (hbuf.2.2 off hoff).trans (hbufOld off _)
    simp only [CallCtl.bankEntry, ctl',
      hread (USize.ofNat i <<< 4) (by rw [ctl_off0 (by omega), hiU]; omega),
      hread ((USize.ofNat i <<< 4) + 8) (by rw [ctl_off1 (by omega), hiU]; omega)]
    congr 1
    exact (hsw.2.2 i (by omega) (by omega) (by omega)).trans
      (hfOld i (Nat.lt_trans hiLt hinv.depthLt))

private theorem bankPop_inv_and_toStack {ctl : CallCtl} (hinv : CallCtlInv ctl) {hi : ByteArray}
    {bf : SavedFrame} {rest : List SavedFrame} (hhi : hi.size = 2048)
    (hstk : ctl.toStack hinv = bf :: rest) :
    have hdPos : 0 < ctl.depth.toNat := toStack_cons_depth_pos hstk
    have hpos : (0 : USize) < ctl.depth := USize.lt_iff_toNat_lt.mpr (by simpa using hdPos)
    have hd1U : (ctl.depth - 1).toNat = ctl.depth.toNat - 1 := usize_sub1_pos hpos
    have hd1Lt : (ctl.depth - 1).toNat < ctl.frames.size := by have := hinv.depthLt; omega
    have hdBd : ctl.depth.toNat < maxFastDepth := Nat.lt_of_lt_of_le hinv.depthLt hinv.framesLeMax
    have hd1Bd : (ctl.depth - 1).toNat < maxFastDepth := by omega
    let d1 := ctl.depth - 1
    let frames2 := swapSavedFrames ctl.frames ctl.depth d1 hi hinv.depthLt hd1Lt
    let retPcByte : USize :=
      (ctl.ctlBuf.ugetUInt64LE (d1 <<< 4) (by rw [ctl_off0 hd1Bd, hinv.ctlBufSz]; omega)).toUSize
    let metaW : UInt64 :=
      ctl.ctlBuf.ugetUInt64LE ((d1 <<< 4) + 8) (by rw [ctl_off1 hd1Bd, hinv.ctlBufSz]; omega)
    let ctl' : CallCtl :=
      { frames := frames2, ctlBuf := ctl.ctlBuf, depth := d1,
        retCount := unpackRetCount metaW, sp := ctl.sp }
    retPcByte = bf.pcByte ∧ ctl.frames.uget d1 hd1Lt = bf.hi ∧
      unpackRetBase metaW = bf.retBase ∧ unpackRetCount metaW = bf.retCount ∧
      ∃ hinv' : CallCtlInv ctl', ctl'.toStack hinv' = rest := by
  intro hdPos hpos hd1U hd1Lt hdBd hd1Bd d1 frames2 retPcByte metaW ctl'
  rw [toStack_cons hinv hdPos] at hstk
  have ⟨hbf, hrest⟩ := List.cons.inj hstk
  have hd1Eq : d1 = USize.ofNat (ctl.depth.toNat - 1) :=
    USize.toNat.inj (by rw [hd1U, usize_ofNat_lt (by unfold maxFastDepth at hd1Bd; omega)])
  have hne : ctl.depth.toNat ≠ d1.toNat := by change ctl.depth.toNat ≠ (ctl.depth - 1).toNat; omega
  have hsw := swapSavedFrames_spec ctl.frames ctl.depth d1 hi hinv.depthLt hd1Lt hne
  have hinv' : CallCtlInv ctl' :=
    swapSavedFrames_callCtlInv hinv.depthLt hd1Lt hne hinv.framesLeMax hinv.ctlBufSz hhi
      hinv.frames2048
  refine ⟨by rw [← hbf]; simp only [CallCtl.bankEntry, retPcByte, ← hd1Eq],
    by rw [← hbf]; simp only [CallCtl.bankEntry, Array.uget]; congr 1,
    by rw [← hbf]; simp only [CallCtl.bankEntry, metaW, ← hd1Eq],
    by rw [← hbf]; simp only [CallCtl.bankEntry, metaW, ← hd1Eq], hinv', ?_⟩
  rw [← hrest]
  simp only [CallCtl.toStack, ctl', show d1.toNat = ctl.depth.toNat - 1 from hd1U]
  apply List.map_congr_left
  intro i hiMem
  have hiLt : i < ctl.depth.toNat - 1 := List.mem_range.mp (List.mem_reverse.mp hiMem)
  rw [dite_eq_left hiLt, dite_eq_left (by omega)]
  dsimp only [CallCtl.bankEntry]
  congr 1
  exact hsw.2.2 i (by have := hinv.depthLt; omega) (by omega)
    (by rw [show d1.toNat = ctl.depth.toNat - 1 from hd1U]; omega)

private theorem initCallBank_inv (rc : UInt16) (sp : UInt64) :
    let ctl : CallCtl :=
      { frames := (initCallBank ()).1, ctlBuf := (initCallBank ()).2, depth := 0,
        retCount := rc, sp }
    ∃ hinv : CallCtlInv ctl, ctl.toStack hinv = [] := by
  intro ctl
  have hfsSz : (initCallBank ()).1.size = 2 := by
    simp [initCallBank]
  refine ⟨{
    framesLeMax := by change (initCallBank ()).1.size ≤ maxFastDepth; rw [hfsSz]; decide
    depthLt := by change (0 : USize).toNat < (initCallBank ()).1.size; rw [hfsSz]; decide
    ctlBufSz := by
      change (zeroBytes 32).size = (initCallBank ()).1.size * 16; rw [hfsSz]
      exact zeroBytes_size 32
    activeEmpty := by simp [ctl, initCallBank]
    frames2048 := fun i hi hne => by
      have hi1 : i = 1 := by
        have hlt : i < 2 := by simpa [ctl, hfsSz] using hi
        have h0 : i ≠ 0 := by simpa [ctl] using hne
        omega
      subst hi1
      simp [ctl, initCallBank, allocZero, zeroBytes_size] },
    by unfold CallCtl.toStack; simp [ctl]⟩

structure FnFrameOk (P : Boxed.Prog) (curFnIdx : Nat) (pc : UInt32) (frame : List UInt64)
    (retCount : UInt16) : Prop where
  fnLt       : curFnIdx < P.fns.size
  pcGe       : (P.fns[curFnIdx]'fnLt).entry.toNat ≤ pc.toNat
  pcLt       : pc.toNat < (P.fns[curFnIdx]'fnLt).entry.toNat + (P.fns[curFnIdx]'fnLt).codeLen.toNat
  frameLen   : frame.length = (P.fns[curFnIdx]'fnLt).numSlots.toNat
  retCountEq : retCount = (P.fns[curFnIdx]'fnLt).retCount

inductive StackRel (P : Boxed.Prog) :
    Nat → UInt16 → List Boxed.SavedFrame → List SavedFrame → Prop where
  | nil {fnIdx : Nat} {rc : UInt16} : StackRel P fnIdx rc [] []
  | cons {calleeFnIdx callerFnIdx : Nat} {calleeRc : UInt16}
      {sf : Boxed.SavedFrame} {bf : SavedFrame}
      {as : List Boxed.SavedFrame} {bs : List SavedFrame} :
      calleeFnIdx < callerFnIdx →
      FnFrameOk P callerFnIdx sf.pc sf.frame sf.retCount →
      bf.pcByte = sf.pc.toUSize <<< 3 →
      FrameRel sf.frame bf.hi →
      sf.retBase = bf.retBase.toUInt16 →
      bf.retBase.toNat + calleeRc.toNat ≤ sf.frame.length →
      bf.retCount = sf.retCount →
      StackRel P callerFnIdx sf.retCount as bs →
      StackRel P calleeFnIdx calleeRc (sf :: as) (bf :: bs)

private theorem StackRel.depth_add_fn_lt {P : Boxed.Prog} {curFn : Nat} {rc : UInt16}
    {astk : List Boxed.SavedFrame} {cstk : List SavedFrame}
    (h : StackRel P curFn rc astk cstk) (hlt : curFn < P.fns.size) :
    cstk.length + curFn < P.fns.size := by
  induction h with
  | nil => simpa using hlt
  | cons _ hok _ _ _ _ _ _ ih => have := ih hok.fnLt; simp; omega

structure MemRel (buf : ByteArray) (romem m : Mem 64) : Prop where
  fit      : BufFit buf
  disjoint : romem.inter m = ∅
  refines  : MemRefines buf (romem.union m)

private theorem MemRel.fitLt {buf : ByteArray} {romem m : Mem 64} (h : MemRel buf romem m) :
    buf.size + 8 < USize.size :=
  h.fit

structure StateRel (P : Boxed.Prog) (a : Boxed.State) (c : State) : Prop where
  pcByteEq   : c.pcByte = a.pc.toUSize <<< 3
  frameRel   : FrameRel a.frame c.hi
  memRel     : MemRel c.mem a.romem a.m
  ctlInv     : CallCtlInv c.ctl
  retCountEq : c.ctl.retCount = a.retCount
  spEq       : c.ctl.sp = a.sp
  spInitFit  : a.spInit.toNat ≤ c.mem.size
  fnStack    : ∃ curFnIdx : Nat, FnFrameOk P curFnIdx a.pc a.frame a.retCount ∧
                 StackRel P curFnIdx a.retCount a.stk (c.ctl.toStack ctlInv)

theorem stateInit_rel {P : Boxed.Prog} {pp : Packed.Prog} {fnIdx : Nat} {args : List UInt64}
    {mem : ByteArray} {romem m : Mem 64} {spInit spLo : UInt64}
    (hwf : P.Wf) (hchk : checkEncoded P pp = true) (hfn : fnIdx < P.fns.size)
    (hlen : args.length = (P.fns[fnIdx]'hfn).arity.toNat) (hfit : BufFit mem)
    (href : MemRefines mem (romem.union m)) (hdisj : romem.inter m = ∅)
    (hspFit : spInit.toNat ≤ mem.size) :
    ∃ c0 : State, Packed.State.init pp fnIdx args mem spInit = some c0 ∧ c0.mem = mem ∧
      StateRel P (Boxed.State.init (P.fns[fnIdx]'hfn) args romem m spInit spLo) c0 := by
  have hv := checkEncoded_sound hchk
  have hfnW := hwf.fnsWf fnIdx hfn
  have hfn' : fnIdx < pp.fns.size := by rw [hv.fnsEq]; exact hfn
  have hfmEq : pp.fns[fnIdx]'hfn' = P.fns[fnIdx]'hfn := by simp [hv.fnsEq]
  have hns : (P.fns[fnIdx]'hfn).numSlots.toNat ≤ 256 := by
    rw [← hfmEq]; exact hv.slotsLe256 fnIdx hfn'
  have hcond : args.length = (pp.fns[fnIdx]'hfn').arity.toNat ∧
      (pp.fns[fnIdx]'hfn').arity.toNat ≤ (pp.fns[fnIdx]'hfn').numSlots.toNat ∧
      (pp.fns[fnIdx]'hfn').numSlots.toNat ≤ 256 := by
    rw [hfmEq]; exact ⟨hlen, hfnW.arityLe, hns⟩
  obtain ⟨hinv, hstk⟩ := initCallBank_inv (P.fns[fnIdx]'hfn).retCount spInit
  have hfr0 : FrameRel (Boxed.initFrame (P.fns[fnIdx]'hfn).numSlots.toNat [])
      (ByteArray.replicate 2048 0) :=
    ⟨ByteArray.size_replicate 2048 0, by simpa using hns, fun s hs => by
      rw [Boxed.initFrame_length] at hs
      rw [slotGet_zero2048, Boxed.frameGet_initFrame_ge _ _ _ (by simp)]⟩
  have hfr := frameRel_writeArgs2048 hfr0 args 0 (by have := hfnW.arityLe; omega)
  rw [writeSlice_initFrame_nil_eq] at hfr
  refine ⟨⟨(P.fns[fnIdx]'hfn).entry.toUSize <<< 3,
    writeArgs2048 (allocZero 2048) (zeroBytes_size 2048) args 0
      (by have := hfnW.arityLe; omega), mem,
    { frames := (initCallBank ()).1, ctlBuf := (initCallBank ()).2, depth := 0,
      retCount := (P.fns[fnIdx]'hfn).retCount, sp := spInit }⟩, ?_, rfl, ?_⟩
  · unfold Packed.State.init; rw [dite_eq_left hfn', dite_eq_left hcond]; simp [hfmEq]
  · exact ⟨rfl, hfr, ⟨hfit, hdisj, href⟩, hinv, rfl, rfl, hspFit,
      ⟨fnIdx, ⟨hfn, Nat.le_refl _,
        by dsimp only [Boxed.State.init]; have := hfnW.codeLenPos; omega,
        Boxed.initFrame_length .., rfl⟩, hstk ▸ .nil⟩⟩

private theorem pc_info {P : Boxed.Prog} {pp : Packed.Prog} {curFnIdx : Nat} {pc : UInt32}
    {frame : List UInt64} {rc : UInt16} {pcByte : USize}
    (hwf : P.Wf) (hv : EncodedValid P pp) (hfn : FnFrameOk P curFnIdx pc frame rc)
    (hpcB : pcByte = pc.toUSize <<< 3) :
    pc.toNat < P.code.size ∧ pcByte.toNat = pc.toNat * 8 ∧
      (pcByte >>> 3).toNat = pc.toNat ∧ pcByte.toNat + 8 ≤ pp.words.size := by
  have hlt : pc.toNat < P.code.size :=
    Nat.lt_of_lt_of_le hfn.pcLt (hwf.fnsWf curFnIdx hfn.fnLt).codeBound
  have hszU := lt_usize_of_lt_u32 hwf.codeByteSize_lt_u32
  have hpcU : pc.toUSize.toNat = pc.toNat := UInt32.toNat_toUSize pc
  have hmul : pcByte.toNat = pc.toNat * 8 := by
    rw [hpcB, usize_shl3_toNat (by rw [hpcU]; omega), hpcU]
  exact ⟨hlt, hmul, by rw [usize_shr3_toNat, hmul]; omega, by rw [hv.wordsSize]; omega⟩

private theorem pcNext_eq_add1_shl3 {P : Boxed.Prog} {pc : UInt32} (hwf : P.Wf)
    (hlt : pc.toNat < P.code.size) :
    (pc.toUSize <<< 3) + (8 : USize) = (pc + 1).toUSize <<< 3 := by
  have hszU := lt_usize_of_lt_u32 hwf.codeByteSize_lt_u32
  have hpc1 : (pc + 1).toNat = pc.toNat + 1 := Boxed.pc_add_one_toNat_u32 hlt hwf.codeSizeU32
  have h1 : pc.toUSize + 1 = (pc + 1).toUSize := USize.toNat.inj (by
    rw [usize_add_toNat (k := 1) (by decide) (by rw [UInt32.toNat_toUSize]; omega),
      UInt32.toNat_toUSize, UInt32.toNat_toUSize, hpc1])
  rw [← h1]
  exact usize_pc_add1_shl3 (n := P.code.size) (by rw [UInt32.toNat_toUSize]; exact hlt) hszU

private theorem fnFrameOk_next {P : Boxed.Prog} {curFnIdx : Nat} {pc : UInt32} {frame : List UInt64}
    {rc : UInt16} {ins : Instr} (hwf : P.Wf) (hfn : FnFrameOk P curFnIdx pc frame rc)
    (hget : P.code[pc.toNat]? = some ins) (hnot : ins.isTerminator = false) :
    FnFrameOk P curFnIdx (pc + 1) frame rc :=
  have hnx := closed_next_in_range_get? (hwf.fnsWf curFnIdx hfn.fnLt) hfn.pcGe hfn.pcLt hget hnot
  have hpc1 := Boxed.pc_add_one_toNat_u32
    (Nat.lt_of_lt_of_le hfn.pcLt (hwf.fnsWf curFnIdx hfn.fnLt).codeBound) hwf.codeSizeU32
  ⟨hfn.fnLt, by have := hfn.pcGe; omega, by omega, hfn.frameLen, hfn.retCountEq⟩

private theorem stateRel_frame {P : Boxed.Prog} {a : Boxed.State} {c : State}
    {curFnIdx : Nat} {ins : Instr} {frame' : List UInt64} {hi' : ByteArray}
    (hwf : P.Wf) (hrel : StateRel P a c) (hfn : FnFrameOk P curFnIdx a.pc a.frame a.retCount)
    (hstk : StackRel P curFnIdx a.retCount a.stk (c.ctl.toStack hrel.ctlInv))
    (hget : P.code[a.pc.toNat]? = some ins) (hnot : ins.isTerminator = false)
    (hlen : frame'.length = a.frame.length) (hfr : FrameRel frame' hi') :
    StateRel P { a with pc := a.pc + 1, frame := frame' } ⟨c.pcByte + 8, hi', c.mem, c.ctl⟩ :=
  have hlt := Nat.lt_of_lt_of_le hfn.pcLt (hwf.fnsWf curFnIdx hfn.fnLt).codeBound
  have hfn' := fnFrameOk_next hwf hfn hget hnot
  ⟨by rw [hrel.pcByteEq]; exact pcNext_eq_add1_shl3 hwf hlt, hfr, hrel.memRel, hrel.ctlInv,
    hrel.retCountEq, hrel.spEq, hrel.spInitFit,
    ⟨curFnIdx, ⟨hfn'.fnLt, hfn'.pcGe, hfn'.pcLt, hlen.trans hfn'.frameLen, hfn'.retCountEq⟩, hstk⟩⟩

private theorem stateRel_branch_prop {P : Boxed.Prog} {a : Boxed.State} {c : State}
    {curFnIdx : Nat} {ins : Instr} {imm32 : UInt32} (hwf : P.Wf) (hrel : StateRel P a c)
    (hfn : FnFrameOk P curFnIdx a.pc a.frame a.retCount)
    (hstk : StackRel P curFnIdx a.retCount a.stk (c.ctl.toStack hrel.ctlInv))
    (hget : P.code[a.pc.toNat]? = some ins) (htgt : ins.tgt? = some (imm32 >>> 3))
    (halign : (imm32 &&& 7) = 0) (cond : Prop) [Decidable cond]
    (hnot : ¬cond → ins.isTerminator = false) :
    StateRel P { a with pc := if cond then imm32 >>> 3 else a.pc + 1 }
      ⟨if cond then imm32.toUSize else c.pcByte + 8, c.hi, c.mem, c.ctl⟩ := by
  have hlt := Nat.lt_of_lt_of_le hfn.pcLt (hwf.fnsWf curFnIdx hfn.fnLt).codeBound
  by_cases hc : cond
  · have hwfI : ins.wf P curFnIdx (P.fns[curFnIdx]'hfn.fnLt) = true := by
      have := (hwf.fnsWf curFnIdx hfn.fnLt).instrWf a.pc.toNat hfn.pcGe hfn.pcLt
      rw [Array.getElem?_eq_getElem hlt] at hget; cases hget; exact this
    have hrange := Instr.wf_tgt_in_range hwfI htgt
    simp only [hc, ↓reduceIte]
    exact ⟨(u32_aligned_shl3_eq halign).symm, hrel.frameRel, hrel.memRel, hrel.ctlInv,
      hrel.retCountEq, hrel.spEq, hrel.spInitFit,
      ⟨curFnIdx, ⟨hfn.fnLt, hrange.1, hrange.2, hfn.frameLen, hfn.retCountEq⟩, hstk⟩⟩
  · simp only [hc, ↓reduceIte]
    exact ⟨by rw [hrel.pcByteEq]; exact pcNext_eq_add1_shl3 hwf hlt, hrel.frameRel, hrel.memRel,
      hrel.ctlInv, hrel.retCountEq, hrel.spEq, hrel.spInitFit,
      ⟨curFnIdx, fnFrameOk_next hwf hfn hget (hnot hc), hstk⟩⟩

private theorem setCtlSpCold_inv {ctl : CallCtl} (hinv : CallCtlInv ctl) (p : UInt64) :
    ∃ hinv' : CallCtlInv (setCtlSpCold ctl p),
      (setCtlSpCold ctl p).toStack hinv' = ctl.toStack hinv :=
  ⟨⟨hinv.framesLeMax, hinv.depthLt, hinv.ctlBufSz, hinv.activeEmpty, hinv.frames2048⟩, rfl⟩

private def isPlainOp (k : UInt8) : Bool :=
  k != 9 && k != 10 && k != 11 && k != 12 && k != 13 && k != 14 && k != 15 && k != 16 &&
    k != 34 && k != 37 && k != 50 && decide (k.toNat < 64)

private theorem opOk_plain {pp word hi mem ctl hhi} {k : UInt8} (hb : word.toUInt8 = k)
    (hok : isPlainOp k = true := by decide) : OpOk pp word hi mem ctl hhi := by
  simp only [isPlainOp, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hok
  unfold OpOk; dsimp only; rw [hb]; simp_all

private theorem stepHotOp_ctl_eq {pp pcNext word hi mem ctl hhi hmem hok} :
    (word.toUInt8 = 34 → stepHotOp pp pcNext word hi mem ctl hhi hmem hok = .doCall) ∧
    (word.toUInt8 = 35 → stepHotOp pp pcNext word hi mem ctl hhi hmem hok = .doRet) :=
  ⟨fun hb => (stepHotOp_eq_aux (by rw [hb]; rfl : opCodeOfByte word.toUInt8 = .call)).trans rfl,
   fun hb => (stepHotOp_eq_aux (by rw [hb]; rfl : opCodeOfByte word.toUInt8 = .ret)).trans rfl⟩

private theorem op_of_decode_ret {consts : ByteArray} {op b1 b2 b3 b4 b5 b6 : UInt8}
    {imm32 : UInt32} {resBase : Slot}
    (h : decodeWordFields consts op b1 b2 b3 b4 b5 b6 imm32 = some (.hot (.ret resBase))) :
    op = 35 ∧ resBase = b1.toUInt16 := by
  unfold decodeWordFields at h; dsimp only at h
  split at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | cases h
    | (split at h <;> cases h)
    | simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h

private theorem memRefines_atBytes_extract (buf : ByteArray) (p : BitVec 64) (sz : Nat)
    (hfit : BufFit buf) (hbd : p.toNat + sz ≤ buf.size) :
    let bs := List.ofFn (fun i : Fin sz => buf[p.toNat + i.val]'(by omega))
    bs.length = sz ∧ MemRefines buf (bs.At p) := by
  intro bs
  refine ⟨List.length_ofFn, ?_⟩
  have hmr := memRefines_atBytes_of_eq_slice (buf := buf) (off := p.toNat) (bs := bs)
    (by simp [bs, hbd]) (Nat.le_of_lt hfit.size_lt_2p64) (fun _ _ => by simp [bs])
  rwa [show BitVec.ofNat 64 p.toNat = p from BitVec.eq_of_toNat_eq (by simp)] at hmr

private theorem memRel_unmapRegion {buf : ByteArray} {romem m : Mem 64} (hmr : MemRel buf romem m)
    (pBv : BitVec 64) (sz : Nat) : MemRel buf romem (Boxed.unmapRegion m pBv sz) :=
  ⟨hmr.fit, Boxed.unmapRegion_disjoint hmr.disjoint, fun a b hm => by
    unfold Mem.union Boxed.unmapRegion at hm
    by_cases hin : Boxed.inRange pBv sz a = true
    · simp only [hin, ↓reduceIte] at hm
      have hro : romem a = some b := by simpa using hm
      have hmNone : m a = none := by
        cases hma : m a with
        | none => rfl
        | some _ =>
          exact False.elim (Mem.not_mem_of_inter_empty hmr.disjoint (k := a)
            (by simp [Mem.mem_iff_isSome, hro]) (by simp [Mem.mem_iff_isSome, hma]))
      exact hmr.refines a b (by unfold Mem.union; rw [hmNone]; exact hro)
    · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hm; exact hmr.refines a b hm⟩

private theorem memLoad_spec {buf : ByteArray} {romem m : Mem 64} {addr : UInt64} {k : Nat}
    {v : UInt64} (hmr : MemRel buf romem m) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (h : Boxed.memLoad (romem.union m) addr.toBitVec k = some v) :
    ∃ bs : List UInt8, (romem.union m).loadBytes addr.toBitVec k = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) ∧ addr.toNat + k ≤ buf.size ∧
      addr.toUSize.toNat = addr.toNat := by
  unfold Boxed.memLoad at h
  split at h
  · next bs hload =>
    cases h
    have ⟨hb, _, _, hu⟩ := loadBytes_bounds_usize_of_refines hmr.fit hmr.refines hload hk1 hk8
    exact ⟨bs, hload, rfl, by simpa using hb, by simpa using hu⟩
  · cases h

private theorem memStore_spec {buf : ByteArray} {romem m m' : Mem 64} {addr v : UInt64} {k : Nat}
    (hmr : MemRel buf romem m) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (h : Boxed.memStore m addr.toBitVec v k = some m') :
    (m.loadBytes addr.toBitVec k).isSome = true ∧
      m' = m.storeBytes addr.toBitVec (Nat.toBytes k v.toNat) ∧
      addr.toNat + k ≤ buf.size ∧ addr.toUSize.toNat = addr.toNat := by
  unfold Boxed.memStore at h
  split at h
  · next hok =>
    cases h
    have ⟨hb, _, _, hu⟩ := storeBytesOk_bounds_usize_of_refines hmr.fit
      (memRefines_union_right hmr.refines) hok hk1 hk8
    exact ⟨hok, rfl, by simpa using hb, by simpa using hu⟩
  · cases h

private theorem memStore_rel {buf buf' : ByteArray} {romem m m' : Mem 64} {addr v : UInt64}
    {k : Nat} (hmr : MemRel buf romem m) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (h : Boxed.memStore m addr.toBitVec v k = some m')
    (hupd : addr.toUSize.toNat = addr.toNat → addr.toNat + k ≤ buf.size →
      SliceUpdate buf buf' addr.toBitVec.toNat (Nat.toBytes k v.toNat)) :
    buf'.size = buf.size ∧ MemRel buf' romem m' := by
  have ⟨hok, hm', hbd, hu⟩ := memStore_spec hmr hk1 hk8 h
  have hup := hupd hu hbd
  have ⟨href', hdisj'⟩ := memRefines_union_storeBytes hmr.fit hmr.disjoint hmr.refines
    (by rwa [Nat.toBytes_length]) (by rw [Nat.toBytes_length]; simpa using hbd) hup
  exact ⟨hup.1, ⟨hmr.fit.of_size_eq hup.1, hm' ▸ hdisj', hm' ▸ href'⟩⟩

private theorem decode_map_some {α : Type} {o : Option α} {f : α → Instr} {ins : Instr}
    (h : o.map f = some ins) : ∃ x, o = some x ∧ ins = f x :=
  let ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp h; ⟨x, hx, heq.symm⟩

private theorem decode_bind_map_some {α β : Type} {o1 : Option α} {o2 : Option β}
    {f : α → β → Instr} {ins : Instr}
    (h : o1.bind (fun x => o2.map (fun y => f x y)) = some ins) :
    ∃ x y, o1 = some x ∧ o2 = some y ∧ ins = f x y := by
  obtain ⟨x, hx, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, heq⟩ := decode_map_some h2
  exact ⟨x, y, hx, hy, heq⟩

private theorem decodeGuard_map_some {p : Prop} [Decidable p] {α : Type} {o : Option α}
    {f : α → Instr} {ins : Instr} (h : (if p then o.map f else none) = some ins) :
    p ∧ ∃ x, o = some x ∧ ins = f x := by
  split at h <;> first | exact ⟨‹_›, decode_map_some h⟩ | cases h

private theorem decode_br_some {f : UInt32 → HotOp} {imm32 : UInt32} {ins : Instr}
    (h : (if (imm32 &&& 7) == 0 then some (.hot (f (imm32 >>> 3))) else none) = some ins) :
    (imm32 &&& 7) = 0 ∧ ins = .hot (f (imm32 >>> 3)) := by
  split at h <;> first | (cases h; exact ⟨beq_iff_eq.mp ‹_›, rfl⟩) | cases h

private theorem u8_cases_0_3 {b : UInt8} (h : b < 4) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
  have : b.toNat < 4 := UInt8.lt_iff_toNat_lt.mp h
  simp only [← UInt8.toNat_inj]
  exact (by omega : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 2 ∨ b.toNat = 3)

private theorem u8_cases_55_63 {b : UInt8} (hlo : 55 ≤ b.toNat) (hhi : b.toNat < 64) :
    b = 55 ∨ (b = 56 ∨ b = 57) ∨ (b = 58 ∨ b = 59) ∨ b = 60 ∨ b = 61 ∨ b = 62 ∨ b = 63 := by
  simp only [← UInt8.toNat_inj]
  exact (by omega : b.toNat = 55 ∨ (b.toNat = 56 ∨ b.toNat = 57) ∨
    (b.toNat = 58 ∨ b.toNat = 59) ∨ b.toNat = 60 ∨ b.toNat = 61 ∨ b.toNat = 62 ∨ b.toNat = 63)

private structure SimCtx (P : Boxed.Prog) (pp : Packed.Prog) (a : Boxed.State) (c : State)
    (curFnIdx : Nat) (hfnOk : FnFrameOk P curFnIdx a.pc a.frame a.retCount) where
  hwf : P.Wf
  hv : EncodedValid P pp
  hrel : StateRel P a c
  hstk : StackRel P curFnIdx a.retCount a.stk (c.ctl.toStack hrel.ctlInv)
  hlt : a.pc.toNat < P.code.size
  hfb : c.pcByte.toNat + 8 ≤ pp.words.size
  hdf : decodeWordFields pp.consts
    (pp.words.ugetUInt64LE c.pcByte hfb).toUInt8
    (pp.words.ugetUInt64LE c.pcByte hfb >>> 8).toUInt8
    (pp.words.ugetUInt64LE c.pcByte hfb >>> 16).toUInt8
    (pp.words.ugetUInt64LE c.pcByte hfb >>> 24).toUInt8
    (pp.words.ugetUInt64LE c.pcByte hfb >>> 32).toUInt8
    (pp.words.ugetUInt64LE c.pcByte hfb >>> 40).toUInt8
    (pp.words.ugetUInt64LE c.pcByte hfb >>> 48).toUInt8
    (pp.words.ugetUInt64LE c.pcByte hfb >>> 32).toUInt32 = some (P.code[a.pc.toNat]'hlt)

private abbrev SimCtx.word {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk) :
    UInt64 :=
  pp.words.ugetUInt64LE c.pcByte ctx.hfb

private abbrev StepTarget (P : Boxed.Prog) (pp : Packed.Prog) (a : Boxed.State) (c : State)
    (K : Boxed.State → Prop) : Prop :=
  stepWp pp c (fun c' =>
    ∃ a', K a' ∧ a'.romem = a.romem ∧ c'.mem.size = c.mem.size ∧ StateRel P a' c')

private theorem mkSimCtx {P : Boxed.Prog} {pp : Packed.Prog} {a : Boxed.State} {c : State}
    {curFnIdx : Nat} (hwf : P.Wf) (hv : EncodedValid P pp) (hrel : StateRel P a c)
    (hfnOk : FnFrameOk P curFnIdx a.pc a.frame a.retCount)
    (hstk : StackRel P curFnIdx a.retCount a.stk (c.ctl.toStack hrel.ctlInv)) :
    SimCtx P pp a c curFnIdx hfnOk := by
  have ⟨hlt, hmul, hshr, hfb⟩ := pc_info hwf hv hfnOk hrel.pcByteEq
  exact ⟨hwf, hv, hrel, hstk, hlt, hfb,
    by simpa [hshr] using
      hv.decodeFields_of_ugetUInt64LE (hshr.symm ▸ hlt) (by rw [hshr]; exact hmul) hfb⟩

private theorem SimCtx.get_eq {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {ins : Instr} (h : P.code[a.pc.toNat]'ctx.hlt = ins) :
    P.code[a.pc.toNat]? = some ins ∧ ins.wf P curFnIdx (P.fns[curFnIdx]'hfnOk.fnLt) = true :=
  ⟨by rw [Array.getElem?_eq_getElem ctx.hlt, h],
    h ▸ (ctx.hwf.fnsWf curFnIdx hfnOk.fnLt).instrWf a.pc.toNat hfnOk.pcGe hfnOk.pcLt⟩

private theorem SimCtx.hHot {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} {op : HotOp} (hsw : Boxed.stepWp P a K)
    (h : P.code[a.pc.toNat]'ctx.hlt = .hot op) :
    Boxed.hotWp P a op K ∧ P.code[a.pc.toNat]? = some (.hot op) ∧
      (Instr.hot op).wf P curFnIdx (P.fns[curFnIdx]'hfnOk.fnLt) = true :=
  have ⟨hg, hw⟩ := ctx.get_eq h
  ⟨by simpa only [Boxed.stepWp, hg, Boxed.instrWp] using hsw, hg, hw⟩

private theorem SimCtx.hSlow {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} {op : SlowOp} (hsw : Boxed.stepWp P a K)
    (h : P.code[a.pc.toNat]'ctx.hlt = .slow op) :
    Boxed.slowWp P a op K ∧ P.code[a.pc.toNat]? = some (.slow op) ∧
      (Instr.slow op).wf P curFnIdx (P.fns[curFnIdx]'hfnOk.fnLt) = true :=
  have ⟨hg, hw⟩ := ctx.get_eq h
  ⟨by simpa only [Boxed.stepWp, hg, Boxed.instrWp] using hsw, hg, hw⟩

private theorem SimCtx.hFp {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} {op : FpOp} (hsw : Boxed.stepWp P a K)
    (h : P.code[a.pc.toNat]'ctx.hlt = .fp op) :
    K (Boxed.interpFp a op) ∧ P.code[a.pc.toNat]? = some (.fp op) ∧
      (Instr.fp op).wf P curFnIdx (P.fns[curFnIdx]'hfnOk.fnLt) = true :=
  have ⟨hg, hw⟩ := ctx.get_eq h
  ⟨by simpa only [Boxed.stepWp, hg, Boxed.instrWp] using hsw, hg, hw⟩

private theorem SimCtx.slot {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    (s : UInt8) (hs : s.toUInt16.toNat < (P.fns[curFnIdx]'hfnOk.fnLt).numSlots.toNat) :
    slotGet c.hi s ctx.hrel.frameRel.hiSize = Boxed.frameGet a.frame s.toUInt16 :=
  ctx.hrel.frameRel.slotEq s (by rw [hfnOk.frameLen]; simpa using hs)

private theorem SimCtx.stepOk {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    (hop : OpOk pp ctx.word c.hi c.mem c.ctl ctx.hrel.frameRel.hiSize) :
    StepOk pp c.pcByte c.hi c.mem c.ctl :=
  ⟨ctx.hrel.frameRel.hiSize, ctx.hrel.memRel.fitLt, ctx.hrel.ctlInv, ctx.hfb, hop⟩

private theorem SimCtx.finishFrame {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} {ins : Instr} {d : UInt8} {v v' : UInt64}
    (hop : OpOk pp ctx.word c.hi c.mem c.ctl ctx.hrel.frameRel.hiSize)
    (hhot : stepHotOp pp (c.pcByte + 8) ctx.word c.hi c.mem c.ctl
      ctx.hrel.frameRel.hiSize ctx.hrel.memRel.fitLt hop =
      .cont (c.pcByte + 8) (slotSet c.hi d v ctx.hrel.frameRel.hiSize) c.mem c.ctl)
    (hget : P.code[a.pc.toNat]? = some ins) (hnot : ins.isTerminator = false)
    (hk : K { a with pc := a.pc + 1, frame := Boxed.frameSet a.frame d.toUInt16 v' })
    (hv : v = v') : StepTarget P pp a c K := by
  subst hv
  exact ⟨c.pcByte + 8, slotSet c.hi d v ctx.hrel.frameRel.hiSize, c.mem, c.ctl,
    ⟨ctx.stepOk hop, by dsimp only; rw [hhot]⟩, _, hk, rfl, rfl,
    stateRel_frame ctx.hwf ctx.hrel hfnOk ctx.hstk hget hnot (Boxed.frameSet_length ..)
      (frameRel_slotSet ctx.hrel.frameRel d v)⟩

private theorem SimCtx.pcNextEq {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk) :
    c.pcByte + (8 : USize) = (a.pc + 1).toUSize <<< 3 := by
  rw [ctx.hrel.pcByteEq]
  exact pcNext_eq_add1_shl3 ctx.hwf ctx.hlt

private theorem SimCtx.finishPlain {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} {ins : Instr} {op : OpCode} {k d : UInt8} {v v' : UInt64}
    (hOp : opCodeOfByte ctx.word.toUInt8 = op) (hb : ctx.word.toUInt8 = k)
    (haux : ∀ hop, stepHotOpAux pp (c.pcByte + 8) ctx.word c.hi c.mem c.ctl
      ctx.hrel.frameRel.hiSize ctx.hrel.memRel.fitLt hop op hOp =
      .cont (c.pcByte + 8) (slotSet c.hi d v ctx.hrel.frameRel.hiSize) c.mem c.ctl)
    (hget : P.code[a.pc.toNat]? = some ins)
    (hk : K { a with pc := a.pc + 1, frame := Boxed.frameSet a.frame d.toUInt16 v' })
    (hv : v = v') (hok : isPlainOp k = true := by decide)
    (hnot : ins.isTerminator = false := by rfl) : StepTarget P pp a c K :=
  ctx.finishFrame (opOk_plain hb hok) (by rw [stepHotOp_eq_aux hOp, haux]) hget hnot hk hv

private theorem SimCtx.finishFrame2 {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} {ins : Instr} {op : OpCode} {k d1 d2 : UInt8}
    {v1 v2 v1' v2' : UInt64} (hOp : opCodeOfByte ctx.word.toUInt8 = op)
    (hb : ctx.word.toUInt8 = k)
    (haux : ∀ hop, stepHotOpAux pp (c.pcByte + 8) ctx.word c.hi c.mem c.ctl
      ctx.hrel.frameRel.hiSize ctx.hrel.memRel.fitLt hop op hOp =
      .cont (c.pcByte + 8)
        (slotSet (slotSet c.hi d1 v1 ctx.hrel.frameRel.hiSize) d2 v2 (slotSet_size ..))
        c.mem c.ctl)
    (hget : P.code[a.pc.toNat]? = some ins)
    (hk : K { a with
      pc := a.pc + 1
      frame := Boxed.frameSet (Boxed.frameSet a.frame d1.toUInt16 v1') d2.toUInt16 v2' })
    (h1 : v1 = v1') (h2 : v2 = v2') (hok : isPlainOp k = true := by decide)
    (hnot : ins.isTerminator = false := by rfl) : StepTarget P pp a c K :=
  ⟨c.pcByte + 8, _, c.mem, c.ctl,
    ⟨ctx.stepOk (opOk_plain hb hok), by dsimp only; rw [stepHotOp_eq_aux hOp, haux]⟩, _, hk, rfl,
    rfl, stateRel_frame ctx.hwf ctx.hrel hfnOk ctx.hstk hget hnot (by simp)
      (frameRel_slotSet2 ctx.hrel.frameRel d1 d2 h1 h2)⟩

private theorem SimCtx.finishBr {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} {ins : Instr} {op : OpCode} {k : UInt8} {imm32 : UInt32}
    (cond : Prop) [Decidable cond] (hOp : opCodeOfByte ctx.word.toUInt8 = op)
    (hb : ctx.word.toUInt8 = k)
    (haux : ∀ hop, stepHotOpAux pp (c.pcByte + 8) ctx.word c.hi c.mem c.ctl
      ctx.hrel.frameRel.hiSize ctx.hrel.memRel.fitLt hop op hOp =
      .cont (if cond then imm32.toUSize else c.pcByte + 8) c.hi c.mem c.ctl)
    (hget : P.code[a.pc.toNat]? = some ins) (htgt : ins.tgt? = some (imm32 >>> 3))
    (halign : (imm32 &&& 7) = 0) (hnot : ¬cond → ins.isTerminator = false)
    (hk : K { a with pc := if cond then imm32 >>> 3 else a.pc + 1 })
    (hok : isPlainOp k = true := by decide) : StepTarget P pp a c K :=
  ⟨if cond then imm32.toUSize else c.pcByte + 8, c.hi, c.mem, c.ctl,
    ⟨ctx.stepOk (opOk_plain hb hok), by dsimp only; rw [stepHotOp_eq_aux hOp, haux]⟩, _, hk, rfl,
    rfl, stateRel_branch_prop ctx.hwf ctx.hrel hfnOk ctx.hstk hget htgt halign cond hnot⟩

private theorem SimCtx.finishStore {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} {ins : Instr} {m' : Mem 64} {mem' : ByteArray} {addr v : UInt64}
    {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (hst : Boxed.memStore a.m addr.toBitVec v k = some m')
    (hop : OpOk pp ctx.word c.hi c.mem c.ctl ctx.hrel.frameRel.hiSize)
    (hhot : stepHotOp pp (c.pcByte + 8) ctx.word c.hi c.mem c.ctl
      ctx.hrel.frameRel.hiSize ctx.hrel.memRel.fitLt hop = .cont (c.pcByte + 8) c.hi mem' c.ctl)
    (hget : P.code[a.pc.toNat]? = some ins) (hnot : ins.isTerminator = false)
    (hk : K { a with pc := a.pc + 1, m := m' })
    (hupd : addr.toUSize.toNat = addr.toNat → addr.toNat + k ≤ c.mem.size →
      SliceUpdate c.mem mem' addr.toBitVec.toNat (Nat.toBytes k v.toNat)) :
    StepTarget P pp a c K :=
  have ⟨hsz, hmr⟩ := memStore_rel ctx.hrel.memRel hk1 hk8 hst hupd
  ⟨c.pcByte + 8, c.hi, mem', c.ctl, ⟨ctx.stepOk hop, by dsimp only; rw [hhot]⟩, _, hk, rfl, hsz,
    ⟨ctx.pcNextEq, ctx.hrel.frameRel, hmr,
      ctx.hrel.ctlInv, ctx.hrel.retCountEq, ctx.hrel.spEq, hsz ▸ ctx.hrel.spInitFit,
      ⟨curFnIdx, fnFrameOk_next ctx.hwf hfnOk hget hnot, ctx.hstk⟩⟩⟩

local macro "unpack_op " hOp:ident hdf:ident hb:ident : tactic =>
  `(tactic| (have $hb:ident := byte_eq_of_opCode $hOp:ident
             dsimp only [OpCode.ctorIdx] at $hb:ident
             rw [$hb:term] at $hdf:ident))

local macro "simp_wf " w:ident hwf:ident : tactic =>
  `(tactic| simp only [Instr.wf, $w:term, Bool.and_eq_true, decide_eq_true_eq] at $hwf:ident)

local macro "prove_opOk " hb:ident "(" t:tacticSeq ")" : tactic =>
  `(tactic| (unfold OpOk; dsimp only; rw [$hb:term]
             repeat (split <;> first | $t | (exfalso; grind))))

local macro "interp_slow " hb:ident : tactic =>
  `(tactic| (intro _; dsimp only [stepHotOpAux]; unfold execSlowCold; dsimp only [withWord]
             rw [$hb:term]; rfl))

local macro "hot_plain " ctx:ident hsw:ident hOp:ident hdf:ident hwf:ident " => " t:tacticSeq :
    tactic =>
  `(tactic| (unpack_op $hOp $hdf hb
             obtain ⟨hk, hget, $hwf:ident⟩ := ($ctx).hHot $hsw (Option.some.inj $hdf).symm
             simp_wf HotOp.wf $hwf
             exact ($ctx).finishPlain $hOp hb (fun _ => rfl) hget hk (by $t)))

private theorem step_sim_call {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {callee : FnMeta} (hb34 : ctx.word.toUInt8 = 34)
    (hget : P.code[a.pc.toNat]? = some (.hot (.call (ctx.word >>> 32).toUInt32
      (ctx.word >>> 8).toUInt8.toUInt16 (ctx.word >>> 16).toUInt8.toUInt16)))
    (hwfI : (Instr.hot (.call (ctx.word >>> 32).toUInt32
      (ctx.word >>> 8).toUInt8.toUInt16 (ctx.word >>> 16).toUInt8.toUInt16)).wf P curFnIdx
        (P.fns[curFnIdx]'hfnOk.fnLt) = true)
    (hcal : P.fns[(ctx.word >>> 32).toUInt32.toNat]? = some callee) :
    ∃ (tail : List UInt64) (pc' : USize) (hi' : ByteArray) (ctl' : CallCtl),
      tail.length = callee.numSlots.toNat - callee.arity.toNat ∧
      StepRes pp c (.cont pc' hi' c.mem ctl') ∧
      StateRel P (Boxed.callNextState a callee (ctx.word >>> 8).toUInt8.toUInt16
        (ctx.word >>> 16).toUInt8.toUInt16 tail) ⟨pc', hi', c.mem, ctl'⟩ := by
  let b1 := (ctx.word >>> 8).toUInt8
  let b2 := (ctx.word >>> 16).toUInt8
  let fnIdx := (ctx.word >>> 32).toUInt32
  dsimp only [Instr.wf] at hwfI
  obtain ⟨hfnLt, hfnAcyc, hargLe, hretLe⟩ := hotOp_wf_call_iff.mp hwfI
  have hcalEq : callee = P.fns[fnIdx.toNat]'hfnLt := by
    rw [Array.getElem?_eq_getElem hfnLt] at hcal; exact (Option.some.inj hcal).symm
  have hfnW := ctx.hwf.fnsWf fnIdx.toNat hfnLt
  have hfnLtPP : fnIdx.toNat < pp.fns.size := by rw [ctx.hv.fnsEq]; exact hfnLt
  have hfmEq : pp.fns[fnIdx.toNat]'hfnLtPP = callee := by simp [ctx.hv.fnsEq, hcalEq]
  have hns : callee.numSlots.toNat ≤ 256 := by
    rw [← hfmEq]; exact ctx.hv.slotsLe256 fnIdx.toNat hfnLtPP
  have har : callee.arity.toNat ≤ callee.numSlots.toNat := hcalEq ▸ hfnW.arityLe
  have hdepthLt : c.ctl.depth.toNat + 1 < maxFastDepth := by
    have h1 := ctx.hstk.depth_add_fn_lt hfnOk.fnLt
    rw [toStack_length] at h1; have := ctx.hwf.fnsSizeLe; omega
  have hop : OpOk pp ctx.word c.hi c.mem c.ctl ctx.hrel.frameRel.hiSize := by
    prove_opOk hb34 (exact ⟨hdepthLt, hfnLtPP⟩)
  have hss := ctx.stepOk hop
  have hfnNx := fnFrameOk_next ctx.hwf hfnOk hget rfl
  have hpcNextEq := ctx.pcNextEq
  have hargLen : b1.toNat + callee.arity.toNat ≤ a.frame.length := by
    rw [hfnOk.frameLen, hcalEq]; simpa [b1, fnIdx] using hargLe
  have hretLen : b2.toNat + callee.retCount.toNat ≤ a.frame.length := by
    rw [hfnOk.frameLen, hcalEq]; simpa [b2, fnIdx] using hretLe
  suffices ∃ (cand calleeHi : ByteArray) (hcand : cand.size = 2048) (ctl' : CallCtl)
      (hinv' : CallCtlInv ctl'),
      stepCallCore pp (c.pcByte + 8) c.hi c.mem c.ctl fnIdx b1 b2
        hss.hiSize hss.ctlInv hdepthLt hfnLtPP =
        .cont (callee.entry.toUSize <<< 3) calleeHi c.mem ctl' ∧
      ctl'.retCount = callee.retCount ∧ ctl'.sp = c.ctl.sp ∧
      ctl'.toStack hinv' =
        ⟨c.pcByte + 8, c.hi, b2, c.ctl.retCount⟩ :: c.ctl.toStack ctx.hrel.ctlInv ∧
      FrameRel (Boxed.readSlice a.frame b1.toNat callee.arity.toNat ++
        candTail cand hcand callee.arity callee.numSlots) calleeHi by
    obtain ⟨cand, _, hcand, _, hinv', heq, hrc, hsp, htoStk, hfr⟩ := this
    exact ⟨candTail cand hcand callee.arity callee.numSlots, callee.entry.toUSize <<< 3, _, _,
      candTail_length ..,
      ⟨hss, by dsimp only; rw [stepHotOp_ctl_eq.1 hb34]; exact ⟨⟨hdepthLt, hfnLtPP⟩, heq.symm⟩⟩,
      ⟨rfl, by dsimp only [Boxed.callNextState]; simpa [b1] using hfr, ctx.hrel.memRel, hinv',
        hrc, hsp.trans ctx.hrel.spEq, ctx.hrel.spInitFit,
        ⟨fnIdx.toNat, ⟨hfnLt, hcalEq ▸ Nat.le_refl _,
          by dsimp only [Boxed.callNextState]; rw [hcalEq]; have := hfnW.codeLenPos; omega,
          by dsimp only [Boxed.callNextState]; rw [← hcalEq]
             exact args_append_tail_length _ _ _ _ _ _ har,
          by dsimp only [Boxed.callNextState]; rw [hcalEq]⟩,
          htoStk ▸ StackRel.cons hfnAcyc hfnNx hpcNextEq ctx.hrel.frameRel rfl hretLen
            ctx.hrel.retCountEq ctx.hstk⟩⟩⟩
  rcases c with ⟨pcByte, hi, mem, ⟨frames, ctlBuf, depth, rc, sp⟩⟩
  have hinv := ctx.hrel.ctlInv
  dsimp only at hdepthLt hinv
  have hfLe : frames.size ≤ maxFastDepth := hinv.framesLeMax
  have hbufSz : ctlBuf.size = frames.size * 16 := hinv.ctlBufSz
  have hdLt : depth.toNat < frames.size := hinv.depthLt
  have hdBd : depth.toNat < maxFastDepth := by omega
  have hd1U : (depth + 1).toNat = depth.toNat + 1 := usize_add1_lt (Nat.lt_trans hdBd (by decide))
  by_cases hfast : depth + 1 < frames.usize
  · have hd1Lt : (depth + 1).toNat < frames.size := array_usize_lt hfast
    have hcandSz : (frames.uget (depth + 1) hd1Lt).size = 2048 := by
      simpa [Array.uget] using
        hinv.frames2048 _ hd1Lt (by change (depth + 1).toNat ≠ depth.toNat; omega)
    obtain ⟨hinv', htoStk⟩ := bankPush_inv_and_toStack hinv (framesG := frames) (ctlBufG := ctlBuf)
      (hi := hi) (pcNext := pcByte + 8) (retBase := b2) (calleeRc := callee.retCount)
      ctx.hrel.frameRel.hiSize hdepthLt hfLe (Nat.le_refl _) hd1Lt hbufSz
      (fun _ _ => rfl) (fun _ h1 h2 => by change frames.size ≤ _ at h1; omega) (fun _ _ => rfl)
    by_cases har3 : callee.arity ≤ 3 <;>
      refine ⟨_, _, hcandSz, _, hinv', by
        unfold stepCallCore; dsimp only; rw [dite_eq_left hfast]
        simp only [Array.uget, UInt32.toNat_toUSize, hfmEq, har3, ↓reduceIte]; rfl,
        rfl, rfl, htoStk, ?_⟩
    · exact frameRel_calleeFastDemonic ctx.hrel.frameRel hcandSz b1 callee.arity callee.numSlots
        har3 har hns hargLen
    · exact frameRel_calleeDemonic ctx.hrel.frameRel hcandSz b1 callee.arity callee.numSlots
        har hns hargLen
  · have hge : frames.size ≤ (depth + 1).toNat :=
      array_usize_ge hfast (by have := USize.le_size; unfold maxFastDepth at hfLe; omega)
    have hsp := growCallBankCold_spec frames ctlBuf
    have hsz1 := hsp.1
    have hsz2 := hsp.2.1
    have hg1 : (depth + 1).toNat < (growCallBankCold frames ctlBuf).1.size := by omega
    have hg2048 : ((growCallBankCold frames ctlBuf).1[(depth + 1).toNat]'hg1).size = 2048 :=
      hsp.2.2.2 _ hge hg1
    obtain ⟨hinv', htoStk⟩ := bankPush_inv_and_toStack hinv
      (framesG := (growCallBankCold frames ctlBuf).1)
      (ctlBufG := (growCallBankCold frames ctlBuf).2)
      (hi := hi) (pcNext := pcByte + 8) (retBase := b2) (calleeRc := callee.retCount)
      ctx.hrel.frameRel.hiSize hdepthLt (by omega) (by dsimp only; omega) hg1
      (by omega) hsp.2.2.1 hsp.2.2.2 (fun off hoff => ugetUInt64LE_append_left ctlBuf _ off hoff)
    exact ⟨_, _, hg2048, _, hinv', by
        unfold stepCallCore; dsimp only; rw [dite_eq_right hfast]; unfold stepCallSlowCold
        simp only [Array.uget, UInt32.toNat_toUSize, hfmEq],
      rfl, rfl, htoStk,
      frameRel_calleeDemonic ctx.hrel.frameRel hg2048 b1 callee.arity callee.numSlots
        har hns hargLen⟩

private theorem stateRel_retCore_cont {P : Boxed.Prog} {a : Boxed.State} {c : State}
    {curFnIdx : Nat} {resBase : UInt8} {sf : Boxed.SavedFrame} {rest : List Boxed.SavedFrame}
    (hrel : StateRel P a c)
    (hstk : StackRel P curFnIdx a.retCount (sf :: rest) (c.ctl.toStack hrel.ctlInv))
    (hresLen : resBase.toNat + a.retCount.toNat ≤ a.frame.length) :
    ∃ pc' hi' ctl',
      stepRetCore c.hi c.mem c.ctl resBase hrel.frameRel.hiSize hrel.ctlInv =
        .cont pc' hi' c.mem ctl' ∧
      StateRel P
        { a with
          pc := sf.pc
          frame := Boxed.writeSlice sf.frame sf.retBase.toNat
            (Boxed.readSlice a.frame resBase.toNat a.retCount.toNat)
          stk := rest
          retCount := sf.retCount }
        ⟨pc', hi', c.mem, ctl'⟩ := by
  cases hcs : c.ctl.toStack hrel.ctlInv with
  | nil => rw [hcs] at hstk; cases hstk
  | cons bf brest =>
    rw [hcs] at hstk
    cases hstk with
    | cons _ hcallerOk hbfPc hbfFr hsfRb hrbLen hbfRc hrestStk =>
      obtain ⟨hpopPc, hpopHi, hpopRb, hpopRc, hinv', hpopStk⟩ :=
        bankPop_inv_and_toStack hrel.ctlInv hrel.frameRel.hiSize hcs
      have hrcEq := hrel.retCountEq
      have hdPos := toStack_cons_depth_pos hcs
      have hpos : (0 : USize) < c.ctl.depth :=
        USize.lt_iff_toNat_lt.mpr (by rw [USize.toNat_zero]; exact hdPos)
      rcases c with ⟨pcByte, hi, mem, ⟨frames, ctlBuf, depth, rc, sp⟩⟩
      dsimp only at hrcEq hpos hpopPc hpopHi hpopRb hpopRc hinv' hpopStk ⊢
      let retFrame := Boxed.writeSlice sf.frame sf.retBase.toNat
        (Boxed.readSlice a.frame resBase.toNat a.retCount.toNat)
      suffices ∃ hi',
          stepRetCore hi mem ⟨frames, ctlBuf, depth, rc, sp⟩ resBase hrel.frameRel.hiSize
            hrel.ctlInv = .cont _ hi' mem _ ∧ FrameRel retFrame hi' by
        obtain ⟨hi', hstep, hfr⟩ := this
        exact ⟨_, hi', _, hstep, hpopPc.trans hbfPc, hfr, hrel.memRel, hinv',
          hpopRc.trans hbfRc, hrel.spEq, hrel.spInitFit,
          ⟨_, ⟨hcallerOk.fnLt, hcallerOk.pcGe, hcallerOk.pcLt,
            by rw [Boxed.writeSlice_length]; exact hcallerOk.frameLen, hcallerOk.retCountEq⟩,
            by dsimp only; rw [hpopStk]; exact hrestStk⟩⟩
      by_cases hrc1 : rc ≤ 1
      · refine ⟨_, by
            unfold stepRetCore; dsimp only; rw [dite_eq_left (by simp [hpos, hrc1])]
            unfold withPoppedFrame; rfl, ?_⟩
        have hle1 : rc.toNat ≤ 1 := UInt16.le_iff_toNat_le.mp hrc1
        by_cases h1 : rc = 1
        · have h1a : a.retCount.toNat = 1 := by rw [← hrcEq, h1]; decide
          simp only [h1, beq_self_eq_true, ↓reduceIte, hpopHi, hpopRb, retFrame, h1a,
            Boxed.readSlice, Boxed.writeSlice, hsfRb]
          rw [hrel.frameRel.slotEq resBase (by omega)]
          exact frameRel_slotSet hbfFr bf.retBase _
        · have h0a : a.retCount.toNat = 0 := by
            rw [← hrcEq]; have : rc.toNat ≠ 1 := fun h => h1 (UInt16.toNat.inj h); omega
          simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte, hpopHi, retFrame,
            h0a, Boxed.readSlice_zero, Boxed.writeSlice_nil]
          exact hbfFr
      · have hfrRet := frameRel_copyRet hrel.frameRel hbfFr resBase bf.retBase a.retCount
          hresLen hrbLen
        exact ⟨_, by
            unfold stepRetCore; dsimp only; rw [dite_eq_right (by simp [hrc1])]
            unfold stepRetSlowCold; dsimp only; rw [dite_eq_left hpos]
            unfold withPoppedFrame; rfl,
          by simpa only [retFrame, hpopHi, hpopRb, hrcEq, hsfRb, UInt8.toNat_toUInt16] using hfrRet⟩

private theorem step_sim_done {P : Boxed.Prog} {pp : Packed.Prog} {a : Boxed.State} {c : State}
    {Q : Mem 64 → List UInt64 → Prop} (hwf : P.Wf) (hv : EncodedValid P pp) (hrel : StateRel P a c)
    (hdone : Boxed.doneWp P Q a) :
    doneWp pp (fun buf' ws => ∃ m', buf'.size = c.mem.size ∧ MemRel buf' a.romem m' ∧ Q m' ws)
      c := by
  obtain ⟨resBase, hget, hastk, hq⟩ := hdone
  obtain ⟨curFnIdx, hfnOk, hstk⟩ := hrel.fnStack
  have hnpos : ¬(0 : USize) < c.ctl.depth := by
    have hnil : c.ctl.toStack hrel.ctlInv = [] := by
      cases hcs : c.ctl.toStack hrel.ctlInv with
      | nil => rfl
      | cons _ _ => rw [hcs, hastk] at hstk; cases hstk
    have hd0 : c.ctl.depth.toNat = 0 := by rw [← toStack_length _ hrel.ctlInv, hnil]; rfl
    intro h
    have := USize.lt_iff_toNat_lt.mp h
    rw [USize.toNat_zero] at this
    omega
  let ctx := mkSimCtx hwf hv hrel hfnOk hstk
  have hcodeAt : P.code[a.pc.toNat]'ctx.hlt = .hot (.ret resBase) := by
    rw [Array.getElem?_eq_getElem ctx.hlt] at hget; exact Option.some.inj hget
  have ⟨hb35, hresEq⟩ := op_of_decode_ret (hcodeAt ▸ ctx.hdf)
  have hresLen : resBase.toNat + a.retCount.toNat ≤ a.frame.length := by
    have hwfI := (ctx.get_eq hcodeAt).2
    simp only [Instr.wf, HotOp.wf, decide_eq_true_eq] at hwfI
    have := hfnOk.frameLen; have := congrArg UInt16.toNat hfnOk.retCountEq; omega
  refine ⟨c.mem, Boxed.readSlice a.frame resBase.toNat a.retCount.toNat,
    ⟨ctx.stepOk (opOk_plain hb35), ?_⟩, _, rfl, hrel.memRel, hq⟩
  dsimp only; rw [stepHotOp_ctl_eq.2 hb35]
  have hrcEq := hrel.retCountEq
  rcases c with ⟨pcByte, hi, mem, ⟨frames, ctlBuf, depth, rc, sp⟩⟩
  dsimp only at hnpos hrcEq ⊢
  unfold stepRetCore stepRetSlowCold
  simp only [hnpos, decide_false, Bool.false_and, ↓reduceDIte]
  congr 1
  rw [frameRel_readRetSliceCold hrel.frameRel _ 0 rc (by
    have := congrArg UInt16.toNat hrcEq
    have := congrArg UInt16.toNat hresEq
    simp only [UInt8.toNat_toUInt16] at this
    omega)]
  simp [hresEq, hrcEq]

private theorem step_sim_stackAlloc {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    (hOp : opCodeOfByte ctx.word.toUInt8 = .stackAlloc) (hb53 : ctx.word.toUInt8 = 53)
    (hget : P.code[a.pc.toNat]? = some (.slow (.stackAlloc (ctx.word >>> 8).toUInt8.toUInt16
      (ctx.word >>> 16).toUInt8.toUInt16 (ctx.word >>> 32).toUInt32 (ctx.word >>> 24).toUInt8)))
    (hok : Boxed.stackAllocOk a (ctx.word >>> 32).toUInt32 (ctx.word >>> 24).toUInt8) :
    ∃ bs : List UInt8, ∃ pc' hi' ctl', bs.length = (ctx.word >>> 32).toUInt32.toNat ∧
      StepRes pp c (.cont pc' hi' c.mem ctl') ∧
      StateRel P (Boxed.stackAllocNextState a (ctx.word >>> 8).toUInt8.toUInt16
        (ctx.word >>> 16).toUInt8.toUInt16 (ctx.word >>> 32).toUInt32 (ctx.word >>> 24).toUInt8 bs)
        ⟨pc', hi', c.mem, ctl'⟩ := by
  let b1 := (ctx.word >>> 8).toUInt8
  let b2 := (ctx.word >>> 16).toUInt8
  let b3 := (ctx.word >>> 24).toUInt8
  let sz := (ctx.word >>> 32).toUInt32
  have ⟨_, _, _, _, _, _, hbdInit, _⟩ := hok
  let pBv := Boxed.stackAllocPtr a.sp sz b3
  have hbd : pBv.toNat + sz.toNat ≤ c.mem.size := by
    have := ctx.hrel.spInitFit
    dsimp only [pBv, sz, b3] at *
    simp only [UInt64.toNat_ofBitVec] at hbdInit
    omega
  obtain ⟨hbsLen, hrefBs⟩ := memRefines_atBytes_extract c.mem pBv sz.toNat ctx.hrel.memRel.fit hbd
  have hdisj' := Boxed.stackAllocNextState_disjoint_romem (d := b1.toUInt16)
    (saveSlot := b2.toUInt16) ctx.hrel.memRel.disjoint hok hbsLen
  have hpEq : (c.ctl.sp - sz.toUInt64) &&& alignMask b3 = UInt64.ofBitVec pBv := by
    rw [ctx.hrel.spEq]; rfl
  obtain ⟨hinv', htoStk⟩ :=
    setCtlSpCold_inv ctx.hrel.ctlInv ((c.ctl.sp - sz.toUInt64) &&& alignMask b3)
  have hfn' := fnFrameOk_next ctx.hwf hfnOk hget rfl
  refine ⟨_, c.pcByte + 8, _, _, hbsLen,
    ⟨ctx.stepOk (opOk_plain hb53), by dsimp only; rw [stepHotOp_eq_aux hOp]; rfl⟩,
    ⟨ctx.pcNextEq,
      frameRel_slotSet2 ctx.hrel.frameRel b2 b1 ctx.hrel.spEq hpEq,
      ⟨ctx.hrel.memRel.fit, hdisj',
        by
          dsimp only [Boxed.stackAllocNextState]
          rw [← Mem.union_assoc]
          exact memRefines_union ctx.hrel.memRel.refines hrefBs⟩,
      hinv', ctx.hrel.retCountEq, hpEq, ctx.hrel.spInitFit,
      ⟨curFnIdx,
        ⟨hfn'.fnLt, hfn'.pcGe, hfn'.pcLt,
          by dsimp only [Boxed.stackAllocNextState]; simp [hfn'.frameLen], hfn'.retCountEq⟩,
        htoStk ▸ ctx.hstk⟩⟩⟩

private def interpDivRem (t : UInt8) (w : AluWidth) (va vb : UInt64) : UInt64 :=
  match t with
  | 0 => va / vb
  | 1 => va % vb
  | 2 => interpSdiv w va vb
  | _ => interpSrem w va vb

private theorem divRem_wp_inv {P : Boxed.Prog} {a : Boxed.State} {d aS bS : Slot}
    {w : AluWidth} {t : UInt8} {K : Boxed.State → Prop} (ht : t < 4)
    (h : Boxed.slowWp P a (.divRem d aS bS w t) K) :
    K { a with
      pc := a.pc + 1
      frame := Boxed.frameSet a.frame d
        (interpDivRem t w (Boxed.frameGet a.frame aS) (Boxed.frameGet a.frame bS)) } := by
  rcases u8_cases_0_3 ht with rfl | rfl | rfl | rfl <;>
    simpa only [Boxed.slowWp, interpDivRem] using h

private def interpBitUn (t : UInt8) (w : AluWidth) (va : UInt64) : UInt64 :=
  match t with
  | 0 => interpClz w va
  | 1 => interpCtz w va
  | _ => interpPopcnt w va

private theorem bitUn_wp_inv {P : Boxed.Prog} {a : Boxed.State} {d aS : Slot} {w : AluWidth}
    {t : UInt8} {K : Boxed.State → Prop} (ht : t < 3)
    (h : Boxed.slowWp P a (.bitUn d aS w t) K) :
    K { a with
      pc := a.pc + 1
      frame := Boxed.frameSet a.frame d (interpBitUn t w (Boxed.frameGet a.frame aS)) } := by
  rcases u8_cases_0_3 (UInt8.lt_trans ht (by decide)) with rfl | rfl | rfl | rfl <;>
    first | exact h | cases h

local macro "fp_arm " hfin:ident hb:ident hins:ident hwf:ident " => " t:tacticSeq : tactic =>
  `(tactic| exact $hfin $hb $hins
    (by unfold execSlowCold; dsimp only [withWord]; rw [$hb:term]; rfl)
    rfl (fun $hwf:ident => by simp_wf FpOp.wf $hwf; ($t)))

private theorem step_sim_fp {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} (hsw : Boxed.stepWp P a K) (hnlt : ¬ctx.word.toUInt8 < 55) :
    StepTarget P pp a c K := by
  have hge : 55 ≤ ctx.word.toUInt8.toNat := by
    have := Nat.le_of_not_lt (fun h => hnlt (UInt8.lt_iff_toNat_lt.mpr h)); simpa using this
  by_cases hlt64 : ctx.word.toUInt8.toNat < 64
  · have hdf := ctx.hdf
    have hfin {k : UInt8} (hb : ctx.word.toUInt8 = k)
        {op : FpOp} (hins : P.code[a.pc.toNat]'ctx.hlt = .fp op) {d : UInt8} {v v' : UInt64}
        (hcold : execSlowCold c.hi ctx.word ctx.hrel.frameRel.hiSize =
          slotSet c.hi d v ctx.hrel.frameRel.hiSize)
        (hfp : Boxed.interpFp a op =
          { a with pc := a.pc + 1, frame := Boxed.frameSet a.frame d.toUInt16 v' })
        (hv : (Instr.fp op).wf P curFnIdx (P.fns[curFnIdx]'hfnOk.fnLt) = true → v = v')
        (hok : isPlainOp k = true := by decide) :
        StepTarget P pp a c K :=
      let ⟨hk, hget, hwf⟩ := ctx.hFp hsw hins
      ctx.finishFrame (opOk_plain hb hok)
        (by rw [stepHotOp_eq_aux (opCodeOfByte_eq_fp hge)]; dsimp only [stepHotOpAux]; rw [hcold])
        hget rfl (hfp ▸ hk) (hv hwf)
    rcases u8_cases_55_63 hge hlt64 with hb | h | h | hb | hb | hb | hb
    · rw [hb] at hdf
      obtain ⟨_, hf, hins⟩ := decode_map_some hdf
      fp_arm hfin hb hins hwf =>
        rw [decodeFloatFmt_fast hf, ctx.slot _ hwf.1.1.2, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]
    · rcases h with hb | hb <;> (
        rw [hb] at hdf
        obtain ⟨_, _, hf, hw, hins⟩ := decode_bind_map_some hdf
        fp_arm hfin hb hins hwf =>
          rw [decodeFloatFmt_fast hf, decodeAluWidth_fast hw, ctx.slot _ hwf.2])
    · rcases h with hb | hb <;> (
        rw [hb] at hdf
        obtain ⟨_, _, hw, hf, hins⟩ := decode_bind_map_some hdf
        fp_arm hfin hb hins hwf =>
          rw [decodeAluWidth_fast hw, decodeFloatFmt_fast hf, ctx.slot _ hwf.2])
    · rw [hb] at hdf
      obtain ⟨_, _, hf, hins⟩ := decodeGuard_map_some hdf
      fp_arm hfin hb hins hwf =>
        rw [decodeFloatFmt_fast hf, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]
    · rw [hb] at hdf
      obtain ⟨_, _, hf, hins⟩ := decodeGuard_map_some hdf
      fp_arm hfin hb hins hwf => rw [decodeFloatFmt_fast hf, ctx.slot _ hwf.2]
    · rw [hb] at hdf
      obtain ⟨_, _, hf, hop, hins⟩ := decode_bind_map_some hdf
      fp_arm hfin hb hins hwf =>
        rw [decodeFloatFmt_fast hf, decodeFCmpOp_fast hop, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]
    · rw [hb] at hdf
      obtain ⟨_, _, hsrc, hdst, hins⟩ := decode_bind_map_some hdf
      fp_arm hfin hb hins hwf =>
        rw [decodeFloatFmt_fast hsrc, decodeFloatFmt_fast hdst, ctx.slot _ hwf.2]
  · have hnone := decodeWordFields_unused pp.consts ctx.word.toUInt8 (ctx.word >>> 8).toUInt8
      (ctx.word >>> 16).toUInt8 (ctx.word >>> 24).toUInt8 (ctx.word >>> 32).toUInt8
      (ctx.word >>> 40).toUInt8 (ctx.word >>> 48).toUInt8 (ctx.word >>> 32).toUInt32
      (by unfold isSpareOp firstSpareOp; omega)
    have hdf := ctx.hdf; rw [hnone] at hdf; cases hdf

private theorem step_sim_0_18 {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} (hsw : Boxed.stepWp P a K)
    {op : OpCode} (hOp : opCodeOfByte ctx.word.toUInt8 = op) (hr : op.ctorIdx < 19) :
    StepTarget P pp a c K := by
  have hdf := ctx.hdf
  have hmr := ctx.hrel.memRel
  cases op
  case add | sub | mul | and | or | xor | sll | srl | sra =>
    all_goals hot_plain ctx hsw hOp hdf hwf => rw [ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]
  case lbu | lhu | lwu | ld =>
    all_goals
      unpack_op hOp hdf hb
      obtain ⟨⟨v, hml, hk⟩, hget, hwf⟩ := ctx.hHot hsw (Option.some.inj hdf).symm
      simp_wf HotOp.wf hwf
      rw [Boxed.dispAddr, ← ctx.slot _ hwf.2] at hml
      have ⟨_, hload, hvEq, hbd, hu⟩ := memLoad_spec hmr (by decide) (by decide) hml
      have hop : OpOk pp ctx.word c.hi c.mem c.ctl ctx.hrel.frameRel.hiSize := by
        prove_opOk hb (exact hbd)
      exact ctx.finishFrame hop (by
        rw [stepHotOp_eq_aux hOp]; dsimp only [stepHotOpAux, withWordEq]; congr 2
        first
          | rw [uget_of_loadBytes1 hmr.fit hmr.refines hload (by simpa using hu), ← hvEq]
          | (unfold memLd2
             rw [uget2_of_loadBytes2 hmr.fit hmr.refines hload (by simpa using hu) _ _
               (u64_toUSize_add_le hmr.fit.size_lt_usize hbd), ← hvEq])
          | rw [ugetUInt32LE_of_loadBytes4 hmr.fit hmr.refines hload (by simpa using hu), ← hvEq]
          | rw [ugetUInt64LE_of_loadBytes8 hmr.fit hmr.refines hload (by simpa using hu), ← hvEq])
        hget rfl hk rfl
  case sb | sh | sw | sd =>
    all_goals
      unpack_op hOp hdf hb
      obtain ⟨⟨_, hst, hk⟩, hget, hwf⟩ := ctx.hHot hsw (Option.some.inj hdf).symm
      simp_wf HotOp.wf hwf
      rw [Boxed.dispAddr, ← ctx.slot _ hwf.1, ← ctx.slot _ hwf.2] at hst
      have ⟨_, _, hbd, _⟩ := memStore_spec hmr (by decide) (by decide) hst
      have hop : OpOk pp ctx.word c.hi c.mem c.ctl ctx.hrel.frameRel.hiSize := by
        prove_opOk hb (exact hbd)
      exact ctx.finishStore (by decide) (by decide) hst hop
        (by rw [stepHotOp_eq_aux hOp]; rfl) hget rfl hk (fun hu hbd' => by
          have hbU := u64_toUSize_add_le hmr.fit.size_lt_usize hbd'
          have hu' : _ = BitVec.toNat _ := hu.trans (UInt64.toNat_toBitVec _).symm
          first
            | exact sliceUpdate_uset1 _ _ _ _ hu' (by omega)
            | exact sliceUpdate_uset2 _ _ _ _ hu' (by omega)
                (by refine Nat.lt_of_lt_of_eq ?_ (Array.size_uset _).symm
                    rw [usize_add_toNat (k := 1) (by decide)
                      (by have := hmr.fit.size_lt_usize; omega)]
                    exact show _ < c.mem.size by omega)
                hmr.fit.size_lt_usize
            | exact sliceUpdate_usetUInt32LE _ _ _ _ hu' hbU
            | exact sliceUpdate_usetUInt64LE _ _ _ _ hu' hbU)
  case mov | addi =>
    all_goals hot_plain ctx hsw hOp hdf hwf => rw [ctx.slot _ hwf.2]
  all_goals (exfalso; simp only [OpCode.ctorIdx] at hr; omega)

private theorem step_sim_19_35 {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} (hsw : Boxed.stepWp P a K)
    {op : OpCode} (hOp : opCodeOfByte ctx.word.toUInt8 = op)
    (hr : 19 ≤ op.ctorIdx ∧ op.ctorIdx < 36) : StepTarget P pp a c K := by
  have hdf := ctx.hdf
  cases op
  case andi | ori | xori | addizw =>
    all_goals hot_plain ctx hsw hOp hdf hwf => rw [ctx.slot _ hwf.2]
  case slli | srli | srai =>
    all_goals
      unpack_op hOp hdf hb
      obtain ⟨_, hw, hins⟩ := decode_map_some hdf
      obtain ⟨hk, hget, hwf⟩ := ctx.hHot hsw hins; simp_wf HotOp.wf hwf
      exact ctx.finishPlain hOp hb (fun _ => rfl) hget hk
        (by rw [decodeAluWidth_is64 hw, ctx.slot _ hwf.2])
  case addzw | subzw | mulzw | sllzw | srlzw | srazw =>
    all_goals hot_plain ctx hsw hOp hdf hwf => rw [ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]
  case jmp =>
    unpack_op hOp hdf hb
    obtain ⟨halign, hins⟩ := decode_br_some hdf
    obtain ⟨hk, hget, _⟩ := ctx.hHot hsw hins
    exact ctx.finishBr True hOp hb (fun _ => rfl) hget rfl halign (fun h => absurd trivial h) hk
  case beqz =>
    unpack_op hOp hdf hb
    obtain ⟨halign, hins⟩ := decode_br_some hdf
    obtain ⟨hk, hget, hwf⟩ := ctx.hHot hsw hins; simp_wf HotOp.wf hwf
    exact ctx.finishBr _ hOp hb
      (fun _ => by dsimp only [stepHotOpAux, withWord]; rw [ctx.slot _ hwf.1.1])
      hget rfl halign (fun _ => rfl) hk
  case call =>
    unpack_op hOp hdf hb
    obtain ⟨⟨_, hcal, hcont⟩, hget, hwf⟩ := ctx.hHot hsw (Option.some.inj hdf).symm
    obtain ⟨tail, pc', hi', ctl', htailLen, hsr, hrel'⟩ := step_sim_call ctx hb hget hwf hcal
    exact ⟨pc', hi', c.mem, ctl', hsr, _, hcont tail htailLen, rfl, rfl, hrel'⟩
  case ret =>
    unpack_op hOp hdf hb
    obtain ⟨hs, _, hwf⟩ := ctx.hHot hsw (Option.some.inj hdf).symm
    have hresLen : (ctx.word >>> 8).toUInt8.toNat + a.retCount.toNat ≤ a.frame.length := by
      simp_wf HotOp.wf hwf
      simp only [UInt8.toNat_toUInt16] at hwf
      dsimp only [SimCtx.word]
      have := hfnOk.frameLen; have := congrArg UInt16.toNat hfnOk.retCountEq; omega
    cases hastk : a.stk with
    | nil => simp [Boxed.hotWp, hastk] at hs
    | cons _ _ =>
      simp only [Boxed.hotWp, hastk] at hs
      obtain ⟨pc', hi', ctl', hretEq, hrel'⟩ :=
        stateRel_retCore_cont ctx.hrel (hastk ▸ ctx.hstk) hresLen
      exact ⟨pc', hi', c.mem, ctl',
        ⟨ctx.stepOk (opOk_plain hb), by dsimp only; rw [stepHotOp_ctl_eq.2 hb]; exact hretEq.symm⟩,
        _, hs, rfl, rfl, by simpa only [UInt8.toNat_toUInt16] using hrel'⟩
  all_goals (exfalso; simp only [OpCode.ctorIdx] at hr; omega)

private theorem step_sim_36_44 {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} (hsw : Boxed.stepWp P a K)
    {op : OpCode} (hOp : opCodeOfByte ctx.word.toUInt8 = op)
    (hr : 36 ≤ op.ctorIdx ∧ op.ctorIdx < 45) : StepTarget P pp a c K := by
  have hdf := ctx.hdf
  cases op
  case movi32 => hot_plain ctx hsw hOp hdf _hwf => rfl
  case ldconst =>
    unpack_op hOp hdf hb
    obtain ⟨h1, h2, hins⟩ := decodeConst_map_eq_some hdf
    obtain ⟨hk, hget, _⟩ := ctx.hHot hsw hins
    have hop : OpOk pp ctx.word c.hi c.mem c.ctl ctx.hrel.frameRel.hiSize := by
      prove_opOk hb (exact ⟨h1, h2⟩)
    exact ctx.finishFrame hop (by rw [stepHotOp_eq_aux hOp]; rfl) hget rfl hk rfl
  case extNarrow =>
    unpack_op hOp hdf hb
    obtain ⟨w, hw, h2⟩ := Option.bind_eq_some_iff.mp hdf
    obtain ⟨mb, sg, hmb, hsg, hins⟩ := decode_bind_map_some h2
    obtain ⟨hk, hget, hwf⟩ := ctx.hHot hsw hins; simp_wf HotOp.wf hwf
    exact ctx.finishPlain hOp hb (fun _ => rfl) hget hk
      (by rw [(decodeAluWidth_eq_some_iff _ _).mp hw, (decodeLaneWidth_eq_some_iff _ _).mp hmb,
            (decodeBool_eq_some_iff _ _).mp hsg, ctx.slot _ hwf.2]
          cases w <;> cases mb <;> cases sg <;> rfl)
  case cmp =>
    unpack_op hOp hdf hb
    obtain ⟨_, _, hw, hins⟩ := decodeGuard_map_some hdf
    obtain ⟨hk, hget, hwf⟩ := ctx.hHot hsw hins; simp_wf HotOp.wf hwf
    exact ctx.finishPlain hOp hb (fun _ => rfl) hget hk
      (by rw [decodeAluWidth_shift hw, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]; rfl)
  case cmpi =>
    unpack_op hOp hdf hb
    obtain ⟨_, _, hw, hins⟩ := decodeGuard_map_some hdf
    obtain ⟨hk, hget, hwf⟩ := ctx.hHot hsw hins; simp_wf HotOp.wf hwf
    exact ctx.finishPlain hOp hb (fun _ => rfl) hget hk
      (by rw [decodeAluWidth_shift hw, decodeAluWidth_is64 hw, ctx.slot _ hwf.2]; rfl)
  case select =>
    hot_plain ctx hsw hOp hdf hwf =>
      rw [ctx.slot _ hwf.1.1.2, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]
  case addc | subb =>
    all_goals
      unpack_op hOp hdf hb
      obtain ⟨_, hw, hins⟩ := decode_map_some hdf
      obtain ⟨hk, hget, hwf⟩ := ctx.hHot hsw hins; simp_wf HotOp.wf hwf
      exact ctx.finishFrame2 hOp hb (fun _ => rfl) hget hk
        (by rw [decodeAluWidth_is64 hw, ctx.slot _ hwf.1.1.2, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]
            rfl)
        (by simp only [decodeAluWidth_is64 hw, ctx.slot _ hwf.1.1.2, ctx.slot _ hwf.1.2,
              ctx.slot _ hwf.2]
            rfl)
  case umulw =>
    unpack_op hOp hdf hb
    obtain ⟨_, hw, hins⟩ := decode_map_some hdf
    obtain ⟨hk, hget, hwf⟩ := ctx.hHot hsw hins; simp_wf HotOp.wf hwf
    exact ctx.finishFrame2 hOp hb (fun _ => rfl) hget hk
      (by rw [decodeAluWidth_is64 hw, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]; rfl)
      (by rw [decodeAluWidth_is64 hw, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]; rfl)
  all_goals (exfalso; simp only [OpCode.ctorIdx] at hr; omega)

private theorem step_sim_45_54 {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} (hsw : Boxed.stepWp P a K)
    {op : OpCode} (hOp : opCodeOfByte ctx.word.toUInt8 = op)
    (hr : 45 ≤ op.ctorIdx ∧ op.ctorIdx < 55) : StepTarget P pp a c K := by
  have hdf := ctx.hdf
  cases op
  case divRem =>
    unpack_op hOp hdf hb
    obtain ⟨ht, _, hw, hins⟩ := decodeGuard_map_some hdf
    obtain ⟨hs, hget, hwf⟩ := ctx.hSlow hsw hins; simp_wf SlowOp.wf hwf
    exact ctx.finishPlain hOp hb (by interp_slow hb) hget (divRem_wp_inv ht hs)
      (by rw [decodeAluWidth_fast hw, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]; rfl)
  case bitUn =>
    unpack_op hOp hdf hb
    obtain ⟨ht, _, hw, hins⟩ := decodeGuard_map_some hdf
    obtain ⟨hs, hget, hwf⟩ := ctx.hSlow hsw hins; simp_wf SlowOp.wf hwf
    exact ctx.finishPlain hOp hb (by interp_slow hb) hget (bitUn_wp_inv ht hs)
      (by rw [decodeAluWidth_fast hw, ctx.slot _ hwf.2]; rfl)
  case rotl | rotr =>
    all_goals
      unpack_op hOp hdf hb
      obtain ⟨_, hw, hins⟩ := decode_map_some hdf
      obtain ⟨hk, hget, hwf⟩ := ctx.hSlow hsw hins; simp_wf SlowOp.wf hwf
      exact ctx.finishPlain hOp hb (by interp_slow hb) hget hk
        (by rw [decodeAluWidth_fast hw, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2])
  case smulw =>
    unpack_op hOp hdf hb
    obtain ⟨_, hw, hins⟩ := decode_map_some hdf
    obtain ⟨hk, hget, hwf⟩ := ctx.hSlow hsw hins; simp_wf SlowOp.wf hwf
    exact ctx.finishFrame2 hOp hb (by interp_slow hb) hget hk
      (by rw [decodeAluWidth_is64 hw, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]; rfl)
      (by rw [decodeAluWidth_is64 hw, ctx.slot _ hwf.1.2, ctx.slot _ hwf.2]; rfl)
  case trap =>
    unpack_op hOp hdf hb; obtain ⟨hs, _, _⟩ := ctx.hSlow hsw (Option.some.inj hdf).symm; cases hs
  case roAddr | rwAddr =>
    all_goals
      unpack_op hOp hdf hb
      obtain ⟨hk, hget, _⟩ := ctx.hSlow hsw (Option.some.inj hdf).symm
      exact ctx.finishPlain hOp hb (fun _ => rfl) hget hk
        (by simp only [ctx.hv.roBaseEq, ctx.hv.rwBaseEq])
  case stackAlloc =>
    unpack_op hOp hdf hb
    obtain ⟨⟨hok, hcont⟩, hget, _⟩ := ctx.hSlow hsw (Option.some.inj hdf).symm
    obtain ⟨bs, pc', hi', ctl', hbsLen, hsr, hrel'⟩ := step_sim_stackAlloc ctx hOp hb hget hok
    exact ⟨pc', hi', c.mem, ctl', hsr, _, hcont bs hbsLen, rfl, rfl, hrel'⟩
  case stackFree =>
    unpack_op hOp hdf hb
    obtain ⟨hs, hget, hwf⟩ := ctx.hSlow hsw (Option.some.inj hdf).symm
    simp_wf SlowOp.wf hwf
    cases hsl : a.slabs with
    | nil => simp [Boxed.slowWp, hsl] at hs
    | cons sl _ =>
      rcases sl with ⟨pBv, sz, _⟩
      simp only [Boxed.slowWp, hsl] at hs
      obtain ⟨heq, hk⟩ := hs
      obtain ⟨hinv', htoStk⟩ :=
        setCtlSpCold_inv ctx.hrel.ctlInv (slotGet c.hi _ ctx.hrel.frameRel.hiSize)
      exact ⟨c.pcByte + 8, c.hi, c.mem,
        setCtlSpCold c.ctl (slotGet c.hi _ ctx.hrel.frameRel.hiSize),
        ⟨ctx.stepOk (opOk_plain hb), by dsimp only; rw [stepHotOp_eq_aux hOp]; rfl⟩, _, hk, rfl,
        rfl,
        ⟨ctx.pcNextEq,
          ctx.hrel.frameRel, memRel_unmapRegion ctx.hrel.memRel pBv sz, hinv',
          ctx.hrel.retCountEq, (ctx.slot _ hwf).trans heq, ctx.hrel.spInitFit,
          ⟨curFnIdx, fnFrameOk_next ctx.hwf hfnOk hget rfl, htoStk ▸ ctx.hstk⟩⟩⟩
  all_goals (exfalso; simp only [OpCode.ctorIdx] at hr; omega)

private theorem step_sim_cont {P pp a c curFnIdx hfnOk} (ctx : SimCtx P pp a c curFnIdx hfnOk)
    {K : Boxed.State → Prop} (hsw : Boxed.stepWp P a K) : StepTarget P pp a c K := by
  by_cases hlt55 : ctx.word.toUInt8 < 55
  · generalize hOp : opCodeOfByte ctx.word.toUInt8 = op
    have hlt : op.ctorIdx < 55 := by
      have hc := opCodeOfByte_ctorIdx ctx.word.toUInt8
      have h55 : ctx.word.toUInt8.toNat < 55 := UInt8.lt_iff_toNat_lt.mp hlt55
      rw [hOp] at hc; omega
    if h1 : op.ctorIdx < 19 then exact step_sim_0_18 ctx hsw hOp h1
    else if h2 : op.ctorIdx < 36 then exact step_sim_19_35 ctx hsw hOp ⟨by omega, h2⟩
    else if h3 : op.ctorIdx < 45 then exact step_sim_36_44 ctx hsw hOp ⟨by omega, h3⟩
    else exact step_sim_45_54 ctx hsw hOp ⟨by omega, hlt⟩
  · exact step_sim_fp ctx hsw hlt55

theorem packedWp_of_boxedWp {P : Boxed.Prog} {pp : Packed.Prog}
    {Q : Mem 64 → List UInt64 → Prop} {a : Boxed.State} {c : State}
    (hwf : P.Wf) (hchk : checkEncoded P pp = true) (hrel : StateRel P a c)
    (h : Boxed.Wp P a Q) :
    Wp pp c (fun mem' rets =>
      ∃ m', mem'.size = c.mem.size ∧ MemRel mem' a.romem m' ∧ Q m' rets) := by
  have hv := checkEncoded_sound hchk
  refine Eventually.sim
    (fun a' c' => a'.romem = a.romem ∧ c'.mem.size = c.mem.size ∧ StateRel P a' c')
    (fun _ _ ⟨hro, hsz, hr⟩ hd =>
      let ⟨mem', ws, hsr, m', hsz', hmr, hq⟩ := step_sim_done hwf hv hr hd
      ⟨mem', ws, hsr, m', hsz'.trans hsz, hro ▸ hmr, hq⟩)
    (fun _ _ _ ⟨hro, hsz, hr⟩ hsw =>
      let ⟨_, hfnOk, hstk⟩ := hr.fnStack
      let ⟨pc', hi', mem', ctl', hsr, a', hk, hro', hsz', hr'⟩ :=
        step_sim_cont (mkSimCtx hwf hv hr hfnOk hstk) hsw
      ⟨pc', hi', mem', ctl', hsr, a', ⟨hro'.trans hro, hsz'.trans hsz, hr'⟩, hk⟩)
    ⟨rfl, rfl, hrel⟩ h

theorem interpOfWp_refines_boxed {P : Boxed.Prog} {pp : Packed.Prog}
    {Q : Mem 64 → List UInt64 → Prop}
    {a : Boxed.State} {c : State} (hwf : P.Wf) (hchk : checkEncoded P pp = true)
    (hrel : StateRel P a c) (h : Boxed.Wp P a Q) :
    let hph := packedWp_of_boxedWp hwf hchk hrel h
    ∃ m', (interpOfWp pp c hph).1.size = c.mem.size ∧
      MemRel (interpOfWp pp c hph).1 a.romem m' ∧ Q m' (interpOfWp pp c hph).2 :=
  interpOfWp_sound pp c (packedWp_of_boxedWp hwf hchk hrel h)

theorem fn_wp {P : Boxed.Prog} {pp : Packed.Prog} {fnIdx : Nat}
    (hfn : fnIdx < P.fns.size) {args : List UInt64} {mem : ByteArray}
    {romem m₀ : Mem 64} {spInit spLo : UInt64} {Q : Mem 64 → List UInt64 → Prop}
    (hwf : P.Wf) (hchk : checkEncoded P pp = true)
    (hlen : args.length = (P.fns[fnIdx]'hfn).arity.toNat) (hfit : BufFit mem)
    (href : MemRefines mem (romem.union m₀)) (hdisj : romem.inter m₀ = ∅)
    (hspFit : spInit.toNat ≤ mem.size)
    (hwp : Boxed.Wp P (Boxed.State.init (P.fns[fnIdx]'hfn) args romem m₀ spInit spLo) Q) :
    ∃ c0, State.init pp fnIdx args mem spInit = some c0 ∧
      Wp pp c0 (fun mem' rets => ∃ m', mem'.size = mem.size ∧
        MemRefines mem' (romem.union m') ∧ romem.inter m' = ∅ ∧ Q m' rets) := by
  obtain ⟨c0, hinit, hmemEq, hrel⟩ :=
    stateInit_rel hwf hchk hfn hlen hfit href hdisj hspFit
  refine ⟨c0, hinit, (packedWp_of_boxedWp hwf hchk hrel hwp).mono ?_⟩
  intro mem' rets ⟨m', hsz, hmr, hq⟩
  exact ⟨m', hsz.trans (congrArg ByteArray.size hmemEq), hmr.refines, hmr.disjoint, hq⟩

end Lean.Kernel.LAsm.ByteInterp.BoxedToPacked
