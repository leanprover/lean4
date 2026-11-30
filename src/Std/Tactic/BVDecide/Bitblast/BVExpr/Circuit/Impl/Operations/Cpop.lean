/-
Copyright (c) 2026 University of Cambridge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luisa Cicolini, Siddharth Bhat, Henrik Böving
-/
module

prelude
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Const
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Sub
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Extract
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Append
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.ZeroExtend
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.ParPreSum
public import Std.Internal.Sat.AIG.If

import Init.Omega

@[expose] public section

/-!
This module contains the implementation of a bitblaster for `BitVec.cpop`.
-/

namespace Std.Tactic.BVDecide

open Std.Internal.Sat

variable [Hashable α] [DecidableEq α]

namespace BVExpr
namespace bitblast

structure ExtractAndExtendBitTarget (aig : AIG α) (w : Nat) where
  start : Nat
  x : AIG.RefVec aig w

/-- Extract a single bit in position `start` in `target` and extend it to have width `w`-/
def blastExtractAndExtendBit (aig : AIG α) (target : ExtractAndExtendBitTarget aig w) :
    AIG.RefVecEntry α w :=
  -- extract 1 bit starting from start
  let ⟨start, x⟩ := target
  let res := blastExtract aig ⟨x, start⟩
  let aig := res.aig
  let extract := res.vec
  -- zero-extend the extracted portion to have
  let res := blastZeroExtend aig (newWidth := w) ⟨1, extract⟩
  let aig := res.aig
  let extend := res.vec
  ⟨aig, extend⟩

instance : AIG.LawfulVecOperator α ExtractAndExtendBitTarget blastExtractAndExtendBit where
  le_size := by
    intros
    simp only [blastExtractAndExtendBit]
    apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := blastZeroExtend)
    apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := blastExtract)
    omega
  decl_eq := by
    intros
    simp only [blastExtractAndExtendBit]
    rw [AIG.LawfulVecOperator.decl_eq (f := blastZeroExtend),
      AIG.LawfulVecOperator.decl_eq (f := blastExtract)]
    apply AIG.LawfulVecOperator.lt_size_of_lt_aig_size
    omega

structure blastExtractAndExtendTarget (aig : AIG α) (outWidth : Nat) where
  {w : Nat}
  x : AIG.RefVec aig w
  h : outWidth = w * w

/-- Extract one bit at a time from the initial vector, zero-extend it to width `w`,
  and append it the result to `acc`, which eventually will have size `outWidth = w * w`-/
def blastExtractAndExtend (aig : AIG α) (target : blastExtractAndExtendTarget aig outWidth) :
    AIG.RefVecEntry α outWidth :=
  let ⟨x, h⟩ := target
  let initAcc := blastConst (aig := aig) (w := 0) (val := 0)
  go 0 x initAcc (by omega) h
where
  go {aig : AIG α} {w : Nat} (idx : Nat) (x : AIG.RefVec aig w) (acc : AIG.RefVec aig (w * idx))
      (h : idx ≤ w) (h' : outWidth = w * w) :=
    if hidx : idx < w then
      let res := blastExtractAndExtendBit aig ⟨idx, x⟩
      have := AIG.LawfulVecOperator.le_size (f := blastExtractAndExtendBit) ..
      let aig := res.aig
      let bv := res.vec
      let acc := acc.cast this
      let x := x.cast this
      let acc := acc.append bv
      have hcast : w * (idx + 1) = w * idx + w := by simp [Nat.mul_add]
      have acc := hcast ▸ acc
      go (idx + 1) (x := x) (acc := acc) (by omega) h'
    else
      have hcast : w * idx = outWidth := by
        simp only [show idx = w by omega, h']
      ⟨aig, hcast ▸ acc⟩
termination_by w - idx

theorem blastExtractAndExtend.go_le_size (aig : AIG α) (idx : Nat) (x : AIG.RefVec aig w)
    (acc : AIG.RefVec aig (w * idx)) (h : idx ≤ w) (h' : outWidth = w * w) :
    aig.decls.size ≤ (go idx x acc h h').aig.decls.size := by
  unfold go
  dsimp only
  split
  · apply Nat.le_trans ?_ (by apply blastExtractAndExtend.go_le_size)
    apply AIG.LawfulVecOperator.le_size (f := blastExtractAndExtendBit)
  · simp
termination_by w - idx

theorem blastExtractAndExtend.go_decl_eq (aig : AIG α) (idx' : Nat) (x : AIG.RefVec aig w)
    (acc : AIG.RefVec aig (w * idx')) (h : idx' ≤ w) (h' : outWidth = w * w) :
    ∀ (idx : Nat) (h1) (h2),
      (go idx' x acc h h').aig.decls[idx]'h2 = aig.decls[idx]'h1 := by
  generalize hres : go idx' x acc h h' = res
  unfold go at hres
  dsimp only at hres
  split at hres
  · rw [← hres]
    intros
    rw [blastExtractAndExtend.go_decl_eq, AIG.LawfulVecOperator.decl_eq (f := blastExtractAndExtendBit)]
    apply AIG.LawfulVecOperator.lt_size_of_lt_aig_size (f := blastZeroExtend)
    apply AIG.LawfulVecOperator.lt_size_of_lt_aig_size (f := blastExtract)
    omega
  · simp [← hres]
termination_by w - idx'

instance : AIG.LawfulVecOperator α blastExtractAndExtendTarget blastExtractAndExtend where
  le_size := by
    intros
    unfold blastExtractAndExtend
    dsimp only
    apply blastExtractAndExtend.go_le_size
  decl_eq := by
    intros
    unfold blastExtractAndExtend
    apply blastExtractAndExtend.go_decl_eq

/-- Extend all the bits in the input `x` to have width `w`, then add the resulting `w` words with
  the parallel-prefix-sum circuit. -/
def blastCpop (aig : AIG α) (x : AIG.RefVec aig w) : AIG.RefVecEntry α w :=
  let res := blastExtractAndExtend aig (outWidth := w * w) ⟨x, by rfl⟩
  blastParPreSum res.aig ⟨w, res.vec⟩

instance : AIG.LawfulVecOperator α AIG.RefVec blastCpop where
  le_size := by
    intros
    simp only [blastCpop]
    apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := blastParPreSum)
    apply AIG.LawfulVecOperator.le_size (f := blastExtractAndExtend)
  decl_eq := by
    intros
    simp only [blastCpop]
    rw [AIG.LawfulVecOperator.decl_eq (f := blastParPreSum),
      AIG.LawfulVecOperator.decl_eq (f := blastExtractAndExtend)]
    apply AIG.LawfulVecOperator.lt_size_of_lt_aig_size
    omega

end bitblast
end BVExpr

end Std.Tactic.BVDecide
