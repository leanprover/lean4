/-
Copyright (c) 2026 University of Cambridge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luisa Cicolini, Siddharth Bhat, Henrik Böving
-/
module

prelude
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Basic
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Const
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Sub
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Append
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Eq
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.ZeroExtend
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Extract
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Cpop
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.ParPreSum

import Init.Data.BitVec.Bootstrap
import Init.Omega

/-!
This module contains the verification of the bitblaster for `BitVec.cpop`, implemented in
`Impl.Operations.Cpop`.
-/

namespace Std.Tactic.BVDecide

open Std.Internal.Sat
open Std.Internal.Sat.AIG

variable [Hashable α] [DecidableEq α]

namespace BVExpr

namespace bitblast

theorem denote_blastExtractAndExtendBit (aig : AIG α) (xc : AIG.RefVec aig w)
    (x : BitVec w) (start : Nat) (hx : ∀ (idx : Nat) (hidx : idx < w), ⟦aig, xc.get idx hidx, assign⟧ = x.getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < w),
      ⟦
        (blastExtractAndExtendBit aig ⟨start, xc⟩).aig,
        (blastExtractAndExtendBit aig ⟨start, xc⟩).vec.get idx hidx,
        assign
      ⟧ = (BitVec.extractAndExtendBit start w x).getLsbD idx := by
  intros idx hidx
  generalize hext : blastExtractAndExtendBit aig ⟨start, xc⟩ = res
  unfold blastExtractAndExtendBit at hext
  dsimp only [Lean.Elab.WF.paramLet] at hext
  rw [← hext]
  simp only [denote_blastZeroExtend, Nat.lt_one_iff, denote_blastExtract,
    BitVec.getLsbD_extractAndExtendBit]
  split
  · split
    · simp [hx, show idx = 0 by omega, show 0 < w by omega]
    · simp [show 0 < w by omega, show w ≤ start by omega]
  · simp [show ¬ idx = 0 by omega]

theorem blastExtractAndExtendBit_denote_mem_prefix (aig : AIG α) (curr : Nat)
    (xc : RefVec aig w) (hstart : start < aig.decls.size) :
    ⟦
      (blastExtractAndExtendBit aig ⟨curr, xc⟩).aig,
      ⟨start, inv, by apply Nat.lt_of_lt_of_le; exact hstart;
                      apply AIG.LawfulVecOperator.le_size (f := blastExtractAndExtendBit)⟩,
      assign
    ⟧ = ⟦aig, ⟨start, inv, hstart⟩, assign⟧ := by
  apply denote.eq_of_isPrefix (entry := ⟨aig, start, inv, hstart⟩)
  apply IsPrefix.of
  · intros
    apply AIG.LawfulVecOperator.decl_eq (f := blastExtractAndExtendBit)
  · intros
    apply AIG.LawfulVecOperator.le_size (f := blastExtractAndExtendBit)

theorem denote_append_blastExtractAndExtendBit (assign : α → Bool) (aig : AIG α)
    (currIdx w : Nat) (x : BitVec w) (xc : AIG.RefVec aig w) (acc : AIG.RefVec aig (w * currIdx))
    (hidx : idx < w * currIdx + w)
    (hacc : ∀ (idx : Nat) (hidx : idx < w * currIdx),
                ⟦aig, acc.get idx hidx, assign⟧ = (BitVec.extractAndExtend w x).getLsbD idx)
              (hx : ∀ (idx : Nat) (hidx : idx < w), ⟦aig, xc.get idx hidx, assign⟧ = x.getLsbD idx) :
    ⟦
      (blastExtractAndExtendBit aig ⟨currIdx, xc⟩).aig,
      ((acc.cast (by apply AIG.LawfulVecOperator.le_size (f := blastExtractAndExtendBit))).append
        (blastExtractAndExtendBit aig ⟨currIdx, xc⟩).vec).get idx hidx,
      assign
    ⟧ = (BitVec.extractAndExtend w x).getLsbD idx := by
  rw [RefVec.get_append]
  split
  · rw [blastExtractAndExtendBit_denote_mem_prefix (xc := xc)]
    apply hacc
    simp only [RefVec.get_cast, Ref.cast_eq]
    apply acc.hrefs (i := idx)
  · rw [BitVec.getLsbD_extractAndExtend (by omega)]
    have h := Nat.div_eq_of_lt_le (k := currIdx) (m := idx) (n := w)
      (by rw [Nat.mul_comm]; omega)
      (by rw [Nat.add_mul, Nat.mul_comm currIdx w]; omega)
    have h' := Nat.mod_eq_sub_mul_div (k := w) (x := idx)
    rw [h] at h'
    simp only [← h', ← Nat.div_eq_sub_mod_div (m := idx) (n := w), h]
    apply denote_blastExtractAndExtendBit (hx := hx)

theorem denote_blastExtractAndExtend.go (assign : α → Bool) (aig : AIG α) (currIdx w : Nat) (xc : AIG.RefVec aig w)
    (x : BitVec w) (acc : AIG.RefVec aig (w * currIdx)) (hlt : currIdx ≤ w)
    (hacc : ∀ (idx : Nat) (hidx : idx < w * currIdx),
                ⟦aig, acc.get idx hidx, assign⟧ = (BitVec.extractAndExtend w x).getLsbD idx)
    (hx : ∀ (idx : Nat) (hidx : idx < w), ⟦aig, xc.get idx hidx, assign⟧ = x.getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < w * w),
      ⟦
        (blastExtractAndExtend.go (outWidth := w * w) currIdx xc acc (by omega) (by rfl)).aig,
        (blastExtractAndExtend.go (outWidth := w * w) currIdx xc acc (by omega) (by rfl)).vec.get idx hidx,
        assign
      ⟧ = (BitVec.extractAndExtend w x).getLsbD idx := by
  intros idx hidx
  generalize hgen : blastExtractAndExtend.go (outWidth := w * w) currIdx xc acc (by omega) (by rfl) = gen
  unfold blastExtractAndExtend.go at hgen
  split at hgen
  · case _ hlt =>
    rw [← hgen]
    rw [denote_blastExtractAndExtend.go]
    · intros
      apply denote_append_blastExtractAndExtendBit (hx := hx) (hacc := hacc)
    · intros i hi
      rw [blastExtractAndExtendBit_denote_mem_prefix (xc := xc)]
      apply hx
      simp [(xc.get i hi).hgate]
  · have hcurr : currIdx = w := by omega
    subst hcurr
    rw [← hgen, ← hacc idx hidx]
termination_by w - currIdx

theorem denote_blastExtractAndExtend (assign : α → Bool) (aig : AIG α) (w : Nat) (xc : AIG.RefVec aig w)
    (x : BitVec w)
    (hx : ∀ (idx : Nat) (hidx : idx < w), ⟦aig, xc.get idx hidx, assign⟧ = x.getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < w * w),
      ⟦
        (blastExtractAndExtend (outWidth := w * w) aig ⟨xc, by rfl⟩).aig,
        (blastExtractAndExtend (outWidth := w * w) aig ⟨xc, by rfl⟩).vec.get idx hidx,
        assign
      ⟧ = (BitVec.extractAndExtend w x).getLsbD idx := by
  unfold blastExtractAndExtend
  apply denote_blastExtractAndExtend.go
  · simp
  · exact hx

@[simp]
public theorem denote_blastCpop (aig : AIG α) (xc : AIG.RefVec aig w) (x : BitVec w)
    (assign : α → Bool)
    (hx : ∀ (idx : Nat) (hidx : idx < w), ⟦aig, xc.get idx hidx, assign⟧ = x.getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < w),
      ⟦
        (blastCpop aig xc).aig,
        (blastCpop aig xc).vec.get idx hidx,
        assign
      ⟧ = (BitVec.cpop x).getLsbD idx := by
  intro idx hidx
  rw [BitVec.cpop_eq_hAdd_extractAndExtend]
  exact denote_blastParPreSum _ w ⟨w, (blastExtractAndExtend aig (outWidth := w * w) ⟨xc, rfl⟩).vec⟩
    (BitVec.extractAndExtend w x) assign (denote_blastExtractAndExtend assign aig w xc x hx) idx hidx

end bitblast
end BVExpr

end Std.Tactic.BVDecide
