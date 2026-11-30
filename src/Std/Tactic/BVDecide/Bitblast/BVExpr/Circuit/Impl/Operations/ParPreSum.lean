/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luisa Cicolini
-/
module

prelude
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Const
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Add
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Extract
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Append
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.ZeroExtend

import Init.Omega

@[expose] public section

/-!
This module contains the implementation of a bitblaster for `BitVec.hAdd`.
-/

namespace Std.Tactic.BVDecide

open Std.Internal.Sat

variable [Hashable α] [DecidableEq α]

namespace BVExpr
namespace bitblast

structure ParPreSumLayerTarget (aig : AIG α) (outWidth : Nat) where
  {w len : Nat}
  oldLayer : AIG.RefVec aig (len * w)
  h : outWidth = (len + 1) / 2 * w
  hlen : 0 < len

/-- Given a vector of references `oldLayer`, add the `iterNum`-th couple of elements and
  append the result of the addition to `newLayer` -/
def blastParPreSumLayer (aig : AIG α) (target : ParPreSumLayerTarget aig outWidth) :
    AIG.RefVecEntry α outWidth :=
  let ⟨oldLayer, h, hlen⟩ := target
  let initAcc := blastConst aig (w := 0 * _) (val := 0)
  go 0 oldLayer initAcc
    (by simp only [Nat.zero_le, Nat.sub_eq_zero_of_le, Nat.mul_zero, hlen]) h
where
  go {aig : AIG α} {w len : Nat} (iterNum : Nat)
    (oldLayer : AIG.RefVec aig (len * w)) (newLayer : AIG.RefVec aig (iterNum * w))
    (hold : 2 * (iterNum - 1) < len) (hout : outWidth = (len + 1) / 2 * w) :=
  if  hlen : 0 < len - (iterNum * 2) then
    -- lhs
    let res := blastExtract aig ⟨oldLayer, 2 * iterNum * w⟩
    let aig := res.aig
    let op1 : aig.RefVec w := res.vec
    have := AIG.LawfulVecOperator.le_size (f := blastExtract) ..
    let oldLayer := oldLayer.cast this
    let newLayer := newLayer.cast this
    -- rhs
    let res := blastExtract aig ⟨oldLayer, (2 * iterNum + 1) * w⟩
    let aig := res.aig
    let op2 : aig.RefVec w := res.vec
    have := AIG.LawfulVecOperator.le_size (f := blastExtract) ..
    let oldLayer := oldLayer.cast this
    let newLayer := newLayer.cast this
    let op1 := op1.cast this
    -- add
    let res := blastAdd aig ⟨op1, op2⟩
    let aig := res.aig
    let add := res.vec
    have := AIG.LawfulVecOperator.le_size (f := blastAdd) ..
    let oldLayer := oldLayer.cast this
    let newLayer := newLayer.cast this
    let res := blastAppend (aig := aig) ⟨add, newLayer, by simp [Nat.add_mul]⟩
    let aig := res.aig
    let newLayer := res.vec
    have := AIG.LawfulVecOperator.le_size (f := blastAppend) ..
    let oldLayer := oldLayer.cast this
    go (iterNum + 1) oldLayer newLayer (by omega) hout
  else
    have hcast : iterNum * w = outWidth := by
      simp [show iterNum = (len + 1)/ 2 by omega, hout]
    ⟨aig, hcast ▸ newLayer⟩
termination_by len - iterNum * 2

theorem blastParPreSumLayer.go_le_size (aig : AIG α) (iterNum: Nat) (oldLayer : AIG.RefVec aig (len * w))
    (newLayer : AIG.RefVec aig (iterNum * w)) (hold : 2 * (iterNum - 1) < len) (hout : outWidth = (len + 1) / 2 * w) :
    aig.decls.size ≤ (go iterNum oldLayer newLayer hold hout).aig.decls.size := by
  unfold go
  dsimp only
  split
  · simp only [AIG.RefVec.cast_cast]
    <;> (refine Nat.le_trans ?_ (by apply blastParPreSumLayer.go_le_size); apply AIG.LawfulVecOperator.le_size)
  · simp
termination_by len - iterNum * 2

theorem blastParPreSumLayer.go_decl_eq (aig : AIG α) (iterNum: Nat) (oldLayer : AIG.RefVec aig (len * w))
    (newLayer : AIG.RefVec aig (iterNum * w)) (hold : 2 * (iterNum - 1) < len) (hout : outWidth = (len + 1) / 2 * w) :
    ∀ (idx : Nat) h1 h2,
      (go iterNum oldLayer newLayer hold hout).aig.decls[idx]'h1 = aig.decls[idx]'h2 := by
  generalize hres : go iterNum oldLayer newLayer hold hout = res
  unfold go at hres
  dsimp only at hres
  split at hres
  · simp only [AIG.RefVec.cast_cast] at hres
    rw [← hres]
    intros
    rw [blastParPreSumLayer.go_decl_eq]
    · apply AIG.LawfulVecOperator.decl_eq (f := blastAdd)
    · apply AIG.LawfulVecOperator.lt_size_of_lt_aig_size (f := blastAdd)
      assumption
  · simp [← hres]
termination_by len - iterNum * 2

instance : AIG.LawfulVecOperator α ParPreSumLayerTarget blastParPreSumLayer where
  le_size := by
    intros
    unfold blastParPreSumLayer
    dsimp only
    apply blastParPreSumLayer.go_le_size
  decl_eq := by
    intros
    unfold blastParPreSumLayer
    dsimp only
    apply blastParPreSumLayer.go_decl_eq

structure ParPreSumTreeTarget (aig : AIG α) (w : Nat) where
  {len : Nat}
  x : AIG.RefVec aig (len * w)
  h : 0 < len

/--
  Construct a parallel-prefix-sum circuit, invoking `blastParPreSumLayer` for
  each layer, until a single addition node is left.
-/
def blastParPreSumTree (aig : AIG α) (target : ParPreSumTreeTarget aig w) :
    AIG.RefVecEntry α w :=
  let ⟨x, h⟩ := target
  go x h
where
  go {aig : AIG α} {len : Nat} (x : AIG.RefVec aig (len * w)) (h : 0 < len) :=
    if hlt : 1 < len  then
      let res := blastParPreSumLayer aig ⟨x, by simp, h⟩ (outWidth := (len + 1) / 2 * w)
      go res.vec (by omega)
    else
      have hcast : len * w = w := by simp [show len = 1 by omega]
      ⟨aig, hcast ▸ x⟩
  termination_by len

theorem blastParPreSumTree.go_le_size (aig : AIG α) (oldLayer : AIG.RefVec aig (len * w))
    (h : 0 < len) :
    aig.decls.size ≤ (go oldLayer h).aig.decls.size := by
  unfold go
  dsimp only
  split
  · apply Nat.le_trans _ (by apply blastParPreSumTree.go_le_size)
    apply blastParPreSumLayer.go_le_size
  · simp
termination_by len

theorem blastParPreSumTree.go_decl_eq (aig : AIG α) (oldLayer : AIG.RefVec aig (len * w))
      (h : 0 < len) :
    ∀ (idx : Nat) h1 h2,
      (go oldLayer h).aig.decls[idx]'h1 = aig.decls[idx]'h2 := by
  generalize hres : go oldLayer h = res
  unfold go at hres
  dsimp only at hres
  split at hres
  · rw [← hres]
    intros i h1 h2
    rw [blastParPreSumTree.go_decl_eq]
    · apply blastParPreSumLayer.go_decl_eq
    · apply Nat.lt_of_lt_of_le h2
      apply blastParPreSumLayer.go_le_size
  · simp [← hres]
termination_by len

instance : AIG.LawfulVecOperator α ParPreSumTreeTarget blastParPreSumTree where
  le_size := by
    intros
    unfold blastParPreSumTree
    apply blastParPreSumTree.go_le_size
  decl_eq := by
    intros
    unfold blastParPreSumTree
    apply blastParPreSumTree.go_decl_eq

structure ParPreSumTarget (aig : AIG α) (len : Nat) where
  {w : Nat}
  len : Nat
  inner : AIG.RefVec aig w

/-- Zero-extend the input to the closest multiple of `l`, then add its `l`-long words with the
  parallel-prefix-sum circuit. -/
def blastParPreSum (aig : AIG α) (target : ParPreSumTarget aig l) : AIG.RefVecEntry α l :=
  let x := target.inner
  if hl : l = 0 then
    ⟨aig, blastConst aig (w := l) 0⟩
  else if hle : target.w ≤ l then
    blastZeroExtend aig ⟨target.w, x⟩
  else if hmod : 0 < target.w % l then
    let diff := l - (target.w % l)
    let len := (target.w + diff) / l
    have hcast : target.w + diff = len * l := by
      have := Nat.mod_lt target.w (show 0 < l by omega)
      have := Nat.div_add_mod target.w l
      simp only [len]
      rw [show target.w + diff = (target.w / l + 1) * l by rw [Nat.add_mul, Nat.mul_comm]; omega,
        Nat.mul_div_cancel _ (by omega)]
    let res := blastZeroExtend aig (newWidth := target.w + diff) ⟨target.w, x⟩
    have hlen : 0 < len := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, Nat.zero_mul] at hcast
      omega
    have vec : AIG.RefVec res.aig (len * l) := hcast ▸ res.vec
    blastParPreSumTree res.aig ⟨vec, hlen⟩
  else
    let len := target.w / l
    have hcast : target.w = len * l := by
      have := Nat.div_add_mod target.w l
      simp only [len]
      rw [Nat.mul_comm]
      omega
    have hlen : 0 < len := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, Nat.zero_mul] at hcast
      omega
    have vec : AIG.RefVec aig (len * l) := hcast ▸ x
    blastParPreSumTree aig ⟨vec, hlen⟩

instance : AIG.LawfulVecOperator α ParPreSumTarget blastParPreSum where
  le_size := by
    intros
    unfold blastParPreSum
    dsimp only
    split
    · simp
    · split
      · apply AIG.LawfulVecOperator.le_size (f := blastZeroExtend)
      · split
        · apply AIG.LawfulVecOperator.le_size_of_le_aig_size (f := blastParPreSumTree)
          apply AIG.LawfulVecOperator.le_size (f := blastZeroExtend)
        · apply AIG.LawfulVecOperator.le_size (f := blastParPreSumTree)
  decl_eq := by
    intros
    unfold blastParPreSum
    dsimp only
    split
    · simp
    · split
      · apply AIG.LawfulVecOperator.decl_eq (f := blastZeroExtend)
      · split
        · rw [AIG.LawfulVecOperator.decl_eq (f := blastParPreSumTree),
            AIG.LawfulVecOperator.decl_eq (f := blastZeroExtend)]
          apply AIG.LawfulVecOperator.lt_size_of_lt_aig_size (f := blastZeroExtend)
          assumption
        · apply AIG.LawfulVecOperator.decl_eq (f := blastParPreSumTree)

end bitblast
end BVExpr

end Std.Tactic.BVDecide
