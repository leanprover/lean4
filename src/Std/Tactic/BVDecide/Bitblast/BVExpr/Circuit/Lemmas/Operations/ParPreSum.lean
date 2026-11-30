/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luisa Cicolini, Siddharth Bhat, Henrik Böving
-/
module

prelude
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Basic
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.ParPreSum
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Add
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Append
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.ZeroExtend
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Extract

import Init.Data.BitVec.Bootstrap
import Init.Omega

@[expose] public section

/-!
This module contains the verification of the bitblaster for `BitVec.parPreSum`, implemented in
`Impl.Operations.ParPreSum`.
-/

namespace Std.Tactic.BVDecide

open Std.Internal.Sat
open Std.Internal.Sat.AIG

variable [Hashable α] [DecidableEq α]

namespace BVExpr

namespace bitblast

theorem denote_blastParPreSumLayer.go (aig : AIG α) (iterNum : Nat)
    (oldLayer : AIG.RefVec aig (len * w)) (newLayer : AIG.RefVec aig (iterNum * w))
    (oldLayerBv : BitVec (len * w)) (hold' : 2 * (iterNum - 1) < len)
    (hold : ∀ (idx : Nat) (hidx : idx < len * w),
            ⟦aig, oldLayer.get idx hidx, assign⟧ = oldLayerBv.getLsbD idx)
    (hnew : ∀ (idx : Nat) (hidx : idx < iterNum * w),
            ⟦aig, newLayer.get idx hidx, assign⟧ =
        (BitVec.parPreSumLayer (oldLayer := oldLayerBv) 0#(0 * w) (by simp; omega)).getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < (len + 1) / 2 * w),
      ⟦
        (blastParPreSumLayer.go iterNum oldLayer newLayer hold' (by rfl)).aig,
        (blastParPreSumLayer.go iterNum oldLayer newLayer hold' (by rfl)).vec.get idx hidx,
        assign
      ⟧ = (BitVec.parPreSumLayer oldLayerBv 0#(0 * w) (by omega)).getLsbD idx := by
  intros idx hidx
  generalize hgen : blastParPreSumLayer.go (outWidth := (len + 1) / 2 * w) iterNum oldLayer newLayer
    hold' (by rfl) = res
  unfold blastParPreSumLayer.go at hgen
  split at hgen
  · rw [← hgen]
    simp only
    apply denote_blastParPreSumLayer.go (hold' := by omega)
    · intros idx hidx
      rw [AIG.LawfulVecOperator.denote_mem_prefix (f := blastAppend),
        AIG.LawfulVecOperator.denote_mem_prefix (f := blastAdd),
        AIG.LawfulVecOperator.denote_mem_prefix (f := blastExtract),
        AIG.LawfulVecOperator.denote_mem_prefix (f := blastExtract)]
      simp only [RefVec.cast_cast, RefVec.get_cast, Ref.cast_eq, hold]
      · exact (oldLayer.get idx hidx).hgate
      all_goals
        simp only [RefVec.cast_cast, RefVec.get_cast, Ref.cast_eq]
        apply LawfulVecOperator.lt_size_of_lt_aig_size
        apply Ref.hgate
    · intros idx hidx
      simp only [RefVec.cast_cast, denote_blastAppend, RefVec.get_cast, Ref.cast_eq]
      split
      · rw [AIG.LawfulVecOperator.denote_mem_prefix (f := blastAdd),
          AIG.LawfulVecOperator.denote_mem_prefix (f := blastExtract),
          AIG.LawfulVecOperator.denote_mem_prefix (f := blastExtract)]
        simp only [hnew]
        · exact (newLayer.get idx (by omega)).hgate
        all_goals
          apply LawfulVecOperator.lt_size_of_lt_aig_size
          apply Ref.hgate
      · have hiter : idx / w = iterNum := Nat.div_eq_of_lt_le (by omega) hidx
        subst hiter
        rw [BitVec.getLsbD_parPreSumLayer (oldLayer := oldLayerBv) (by intros; omega) (by omega),
          ← Nat.div_eq_sub_mod_div (m := idx) (n := w)]
        simp only [show idx - idx / w * w = idx % w by exact Eq.symm Nat.mod_eq_sub_div_mul]
        apply denote_blastAdd
        · intros idx' hidx'
          simp only [RefVec.get_cast, Ref.cast_eq, hidx', BitVec.getLsbD_eq_getElem,
            BitVec.getElem_extractLsb']
          rw [AIG.LawfulVecOperator.denote_mem_prefix (f := blastExtract), denote_blastExtract]
          · split
            · simp [hold]
            · case _ hnot =>
              simp only [Nat.not_lt] at hnot
              exact Eq.symm (BitVec.getLsbD_of_ge oldLayerBv (2 * (idx / w) * w + idx') hnot)
          · simp [Ref.hgate]
        · intros idx'' hidx''
          simp only [denote_blastExtract, RefVec.get_cast, Ref.cast_eq, BitVec.getLsbD_extractLsb']
          split
          · rw [AIG.LawfulVecOperator.denote_mem_prefix (f := blastExtract)]
            · simp [hold, hidx'']
            · apply Ref.hgate
          · case _ hnot =>
            simp only [hidx'', decide_true, Bool.true_and, Bool.false_eq]
            simp only [Nat.not_lt] at hnot
            apply BitVec.getLsbD_of_ge oldLayerBv (ge := hnot)
  · have h : iterNum = (len + 1) / 2 := by omega
    subst h
    rw [← hgen, hnew]
termination_by len - iterNum * 2

theorem denote_blastParPreSumLayer (aig : AIG α)
    (oldLayer : AIG.RefVec aig (len * w))
    (oldLayerBv : BitVec (len * w)) (hold' : 2 * (iterNum - 1) < len)
    (hold : ∀ (idx : Nat) (hidx : idx < len * w),
            ⟦aig, oldLayer.get idx hidx, assign⟧ = oldLayerBv.getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < (len + 1) / 2 * w),
      ⟦
        (blastParPreSumLayer (outWidth := (len + 1) / 2 * w) aig ⟨oldLayer, by rfl, by omega⟩).aig,
        (blastParPreSumLayer (outWidth := (len + 1) / 2 * w) aig ⟨oldLayer, by rfl, by omega⟩).vec.get idx hidx,
        assign
      ⟧ = (BitVec.parPreSumLayer oldLayerBv 0#(0 * w) (by omega)).getLsbD idx := by
  unfold blastParPreSumLayer
  dsimp only
  intros
  apply denote_blastParPreSumLayer.go
  · exact hold
  · simp

theorem denote_blastParPreSumTree.go (aig : AIG α) (len : Nat)
    (l : AIG.RefVec aig (len * w)) (h : 0 < len) (bv : BitVec (len * w))
    (hpar : ∀ (idx : Nat) (hidx : idx < len * w), ⟦aig, l.get idx hidx, assign⟧ = bv.getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < w),
      ⟦
        (blastParPreSumTree.go l h).aig,
        (blastParPreSumTree.go l h).vec.get idx hidx,
        assign
      ⟧ = (BitVec.parPreSumTree bv).getLsbD idx := by
  intros idx hidx
  generalize hgen : blastParPreSumTree.go l h = res
  unfold blastParPreSumTree.go at hgen
  split at hgen
  · rw [← hgen]
    unfold BitVec.parPreSumTree
    simp only [Lean.Elab.WF.paramLet, show ¬len = 0 by omega, reduceDIte, show ¬len = 1 by omega]
    apply denote_blastParPreSumTree.go
    apply denote_blastParPreSumLayer (iterNum := 0)
    · simp only [Nat.zero_le, Nat.sub_eq_zero_of_le, Nat.mul_zero]
      omega
    · simp [hpar]
  · have : len = 1 := by omega
    subst this
    rw [← hgen, BitVec.parPreSumTree]
    simp only [Lean.Elab.WF.paramLet, Nat.succ_ne_self, reduceDIte, BitVec.getLsbD_cast]
    rw [← hpar]
    · congr
      · simp
      · apply eqRec_heq
      · apply proof_irrel_heq
    · omega
termination_by len

theorem denote_blastParPreSumTree (aig : AIG α) (len : Nat)
    (l : AIG.RefVec aig (len * w)) (h : 0 < len) (bv : BitVec (len * w))
    (hpar : ∀ (idx : Nat) (hidx : idx < len * w), ⟦aig, l.get idx hidx, assign⟧ = bv.getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < w),
      ⟦
        (blastParPreSumTree aig ⟨l, h⟩).aig,
        (blastParPreSumTree aig ⟨l, h⟩).vec.get idx hidx,
        assign
      ⟧ = (BitVec.parPreSumTree bv).getLsbD idx := by
  unfold blastParPreSumTree
  apply denote_blastParPreSumTree.go
  simp [hpar]

private theorem get_eqRec {aig : AIG α} (v : AIG.RefVec aig n) (h : n = m) (idx : Nat)
    (hidx : idx < m) : (h ▸ v).get idx hidx = v.get idx (h ▸ hidx) := by
  subst h
  rfl

@[simp]
theorem denote_blastParPreSum (aig : AIG α) (l : Nat) (xc : ParPreSumTarget aig l)
    (x : BitVec xc.w) (assign : α → Bool)
    (hx : ∀ (idx : Nat) (hidx : idx < xc.w), ⟦aig, xc.inner.get idx hidx, assign⟧ = x.getLsbD idx) :
    ∀ (idx : Nat) (hidx : idx < l),
      ⟦
        (blastParPreSum aig xc).aig,
        (blastParPreSum aig xc).vec.get idx hidx,
        assign
      ⟧ = (BitVec.parPreSum l x).getLsbD idx := by
  intro idx hidx
  generalize hgen : blastParPreSum aig xc = res
  unfold blastParPreSum at hgen
  dsimp only at hgen
  split at hgen
  · omega
  · split at hgen
    · rw [← hgen, denote_blastZeroExtend]
      simp only [BitVec.parPreSum, show ¬l = 0 by omega, show xc.w ≤ l by omega, reduceDIte,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hidx, decide_true, Bool.true_and]
      split
      · rw [hx]
      · rw [BitVec.getLsbD_of_ge]
        omega
    · rw [BitVec.parPreSum_eq_parPreSumRec (hl := by omega) (hlt := by omega)]
      unfold BitVec.parPreSumRec
      split at hgen
      · rw [← hgen, dite_eq_left (by assumption)]
        apply denote_blastParPreSumTree
        intro idx hidx
        rw [get_eqRec, denote_blastZeroExtend]
        simp only [BitVec.getLsbD_cast, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
        split
        · simp [hx, show idx < xc.w + (l - xc.w % l) by omega]
        · rw [BitVec.getLsbD_of_ge x idx (by omega), Bool.and_false]
      · rw [← hgen, dite_eq_right (by assumption)]
        apply denote_blastParPreSumTree
        intro idx hidx
        rw [get_eqRec, hx, BitVec.getLsbD_cast]

end bitblast
end BVExpr

end Std.Tactic.BVDecide
