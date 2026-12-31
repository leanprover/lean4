/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Packed

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.ByteInterp.Packed

structure SavedFrame where
  pcByte   : USize
  hi       : ByteArray
  retBase  : UInt8
  retCount : UInt16
  deriving Inhabited

@[expose] def CallCtl.bankEntry (ctl : CallCtl) (hinv : CallCtlInv ctl) (i : Nat)
    (hi : i < ctl.depth.toNat) :
    SavedFrame :=
  have hlt : i < ctl.frames.size := Nat.lt_trans hi hinv.depthLt
  have hmax : i < maxFastDepth := Nat.lt_of_lt_of_le hlt hinv.framesLeMax
  have hiU : (USize.ofNat i).toNat = i := usize_ofNat_lt (by unfold maxFastDepth at hmax; omega)
  let off0 : USize := USize.ofNat i <<< 4
  let pcW := ctl.ctlBuf.ugetUInt64LE off0
    (by rw [ctl_off0 (by rw [hiU]; exact hmax), hiU, hinv.ctlBufSz]; omega)
  let metaW := ctl.ctlBuf.ugetUInt64LE (off0 + 8)
    (by rw [ctl_off1 (by rw [hiU]; exact hmax), hiU, hinv.ctlBufSz]; omega)
  ⟨pcW.toUSize, ctl.frames[i]'hlt, unpackRetBase metaW, unpackRetCount metaW⟩

@[expose] def CallCtl.toStack (ctl : CallCtl) (hinv : CallCtlInv ctl) : List SavedFrame :=
  (List.range ctl.depth.toNat).reverse.map (fun i =>
    if h : i < ctl.depth.toNat then ctl.bankEntry hinv i h else default)

theorem opCodeOfByte_eq_fp {b : UInt8} (h : 55 ≤ b.toNat) : opCodeOfByte b = .fp := by
  have hc := opCodeOfByte_ctorIdx b
  rw [Nat.min_eq_right h] at hc
  generalize opCodeOfByte b = op at hc ⊢
  cases op <;> first | rfl | exact absurd hc (by decide)

private theorem stepHotOp_sub8_add8 {pp : Prog} {pcNext : USize} {word : UInt64}
    {hi mem : ByteArray} {ctl : CallCtl} {hhi hmem hok} {out : HotOut}
    (h : stepHotOp pp pcNext word hi mem ctl hhi hmem hok = out) :
    stepHotOp pp (pcNext - 8 + 8) word hi mem ctl hhi hmem hok = out := by
  simpa [usize_sub8_add8] using h

private theorem interpCallOfWp_eq_k {pp : Prog} {pcNext : USize} {hi mem : ByteArray}
    {ctl : CallCtl} {Q : ByteArray → List UInt64 → Prop}
    (h : Wp pp ⟨pcNext - 8, hi, mem, ctl⟩ Q)
    (hhot : stepHotOp pp pcNext
      (pp.words.ugetUInt64LE (pcNext - 8) h.stepOk.fetchBound)
      hi mem ctl h.stepOk.hiSize h.stepOk.memFit h.stepOk.opOk =
      .doCall)
    (k : (pp' : Prog) → (w' : ByteArray) → (pcByte' : USize) → (hi' mem' : ByteArray) →
      (ctl' : CallCtl) → pp' = pp → w' = pp'.words →
      StepRes pp ⟨pcNext - 8, hi, mem, ctl⟩ (.cont pcByte' hi' mem' ctl') →
      ByteArray × List UInt64) :
    ∃ pc' hi' mem' ctl', ∃ hst : StepRes pp ⟨pcNext - 8, hi, mem, ctl⟩ (.cont pc' hi' mem' ctl'),
      interpCallOfWp pp pp.words pcNext hi mem ctl rfl h hhot k =
        k pp pp.words pc' hi' mem' ctl' rfl rfl hst := by
  unfold interpCallOfWp
  dsimp only [withWordEq]
  split
  · next pc' hi' mem' ctl' hst =>
    refine ⟨pc', hi', mem', ctl', ⟨h.stepOk, ?_⟩, rfl⟩
    dsimp only
    rw [stepHotOp_sub8_add8 hhot]
    refine ⟨?_, by simpa only [usize_sub8_add8] using hst.symm⟩
    have hb34 := stepHotOp_ctl_byte.1 hhot
    simpa [OpOk, hb34, -ByteArray.ugetUInt64LE_eq_getUInt64LE] using h.stepOk.opOk
  · next hst => exact False.elim (stepCallCore_not_done hst)

private theorem interpRetOfWp_cases {pp : Prog} {pcNext : USize} {hi mem : ByteArray}
    {ctl : CallCtl} {Q : ByteArray → List UInt64 → Prop}
    (h : Wp pp ⟨pcNext - 8, hi, mem, ctl⟩ Q)
    (hhot : stepHotOp pp pcNext
      (pp.words.ugetUInt64LE (pcNext - 8) h.stepOk.fetchBound)
      hi mem ctl h.stepOk.hiSize h.stepOk.memFit h.stepOk.opOk =
      .doRet)
    (k : (pp' : Prog) → (w' : ByteArray) → (pcByte' : USize) → (hi' mem' : ByteArray) →
      (ctl' : CallCtl) → pp' = pp → w' = pp'.words →
      StepRes pp ⟨pcNext - 8, hi, mem, ctl⟩ (.cont pcByte' hi' mem' ctl') →
      ByteArray × List UInt64) :
    (∃ mem' rets, StepRes pp ⟨pcNext - 8, hi, mem, ctl⟩ (.done mem' rets) ∧
      interpRetOfWp pp pp.words pcNext hi mem ctl rfl h hhot k = (mem', rets)) ∨
    (∃ pc' hi' mem' ctl', ∃ hst : StepRes pp ⟨pcNext - 8, hi, mem, ctl⟩ (.cont pc' hi' mem' ctl'),
      interpRetOfWp pp pp.words pcNext hi mem ctl rfl h hhot k =
        k pp pp.words pc' hi' mem' ctl' rfl rfl hst) := by
  unfold interpRetOfWp
  dsimp only [withWordEq]
  split
  · next mem' rets hst =>
    left
    exact ⟨mem', rets,
      ⟨h.stepOk, by dsimp only; rw [stepHotOp_sub8_add8 hhot]; exact hst.symm⟩, rfl⟩
  · next pc' hi' mem' ctl' hst =>
    right
    exact ⟨pc', hi', mem', ctl',
      ⟨h.stepOk, by dsimp only; rw [stepHotOp_sub8_add8 hhot]; exact hst.symm⟩, rfl⟩

private theorem interpOfWpLoop_step {pp : Prog} {pcByte : USize}
    {hi mem : ByteArray} {ctl : CallCtl} {Q : ByteArray → List UInt64 → Prop}
    (h : Wp pp ⟨pcByte, hi, mem, ctl⟩ Q) {out : StepOut}
    (ho : StepRes pp ⟨pcByte, hi, mem, ctl⟩ out) :
    Packed.interpOfWpLoop pp pp.words pcByte hi mem ctl rfl h =
      match h' : out with
      | .done mem' rets => (mem', rets)
      | .cont pc' hi' mem' ctl' =>
        Packed.interpOfWpLoop pp pp.words pc' hi' mem' ctl' rfl (h.next (h' ▸ ho)) := by
  have hpc : pcByte = pcByte + 8 - 8 := (usize_add8_sub8 pcByte).symm
  let kLoop : (pp' : Prog) → (w' : ByteArray) → (pcByte' : USize) → (hi' mem' : ByteArray) →
      (ctl' : CallCtl) → pp' = pp → w' = pp'.words →
      StepRes pp ⟨pcByte + 8 - 8, hi, mem, ctl⟩ (.cont pcByte' hi' mem' ctl') →
      ByteArray × List UInt64 :=
    fun pp' w' pcByte' hi' mem' ctl' hpp' hw' hstep =>
      Packed.interpOfWpLoop pp' w' pcByte' hi' mem' ctl' hw'
        (hpp' ▸ h.next (hpc.symm ▸ hstep))
  rw [Packed.interpOfWpLoop]
  dsimp only
  split
  · next _ _ _ _ hres => cases ho.det ⟨h.stepOk, by dsimp only; rw [hres]⟩; rfl
  · next hres =>
    obtain ⟨_, _, _, _, hst, heq⟩ := interpCallOfWp_eq_k (hpc ▸ h)
      (stepHotOp_eq_of_pc rfl hpc h.stepOk (hpc ▸ h).stepOk hres) kLoop
    rw [heq]; cases ho.det (hpc.symm ▸ hst); rfl
  · next hres =>
    rcases interpRetOfWp_cases (hpc ▸ h)
      (stepHotOp_eq_of_pc rfl hpc h.stepOk (hpc ▸ h).stepOk hres) kLoop with
      ⟨_, _, hsd, heq⟩ | ⟨_, _, _, _, hst, heq⟩
    · rw [heq]; cases ho.det (hpc.symm ▸ hsd); rfl
    · rw [heq]; cases ho.det (hpc.symm ▸ hst); rfl

private theorem interpOfWp_det {pp : Prog} {Q₁ Q₂ : ByteArray → List UInt64 → Prop}
    {c : State} (h₁ : Wp pp c Q₁) (h₂ : Wp pp c Q₂) :
    interpOfWp pp c h₁ = interpOfWp pp c h₂ ∧
      Q₁ (interpOfWp pp c h₂).1 (interpOfWp pp c h₂).2 := by
  induction h₁ with
  | @done c hd =>
    obtain ⟨_, _, hdone, hq⟩ := hd
    rcases c with ⟨_, _, _, _⟩
    dsimp only [interpOfWp]
    rw [interpOfWpLoop_step (.done ⟨_, _, hdone, hq⟩) hdone, interpOfWpLoop_step h₂ hdone]
    exact ⟨rfl, hq⟩
  | @step c _ hs hnext ih =>
    obtain ⟨_, _, _, _, hcont, hmid⟩ := hs
    rcases c with ⟨_, _, _, _⟩
    dsimp only [interpOfWp]
    rw [interpOfWpLoop_step (.step ⟨_, _, _, _, hcont, hmid⟩ hnext) hcont,
      interpOfWpLoop_step h₂ hcont]
    exact ih _ hmid (h₂.next hcont)

theorem interpOfWp_sound (pp : Prog) (c : State) {Q : ByteArray → List UInt64 → Prop}
    (h : Wp pp c Q) : Q (interpOfWp pp c h).1 (interpOfWp pp c h).2 :=
  (interpOfWp_det h h).2

theorem interpOfWp_irrel {pp : Prog} {c : State} {Q₁ Q₂ : ByteArray → List UInt64 → Prop}
    (h₁ : Wp pp c Q₁) (h₂ : Wp pp c Q₂) :
    interpOfWp pp c h₁ = interpOfWp pp c h₂ :=
  (interpOfWp_det h₁ h₂).1

end Lean.Kernel.LAsm.ByteInterp.Packed
