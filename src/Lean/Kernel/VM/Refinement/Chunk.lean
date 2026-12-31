/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Arrays

/-! Reading a packed list prefix does not require the tail to be a list. -/

namespace Lean.Kernel.VM.Refinement.Chunk
open Lean

def slice (xs : Array Value) (i : Nat) (tail : Value) :=
  if i < xs.size then Value.chunk xs i tail else tail

theorem view (xs : Array Value) (i : Nat) (tail : Value) (h : i < xs.size) :
    (slice xs i tail).consView =
      .ctor ``List.cons 1 #[xs[i], slice xs (i+1) tail] := by
  simp only [slice, h, ↓reduceIte, Value.consView]
  by_cases eq : i+1 = xs.size
  · simp [eq]
  · simp [eq,show i+1 < xs.size by omega]

theorem drop (xs : Array Value) (i k : Nat) (tail : Value) :
    dropList (slice xs i tail) k =
      if i+k < xs.size then .chunk xs (i+k) tail else dropList tail (k-(xs.size-i)) := by
  by_cases h : i < xs.size
  · cases k with
    | zero => simp [dropList, slice, h]
    | succ k =>
      rw [slice, ite_eq_left h, dropList]
      simp only [Nat.add_succ, h, ↓reduceIte]
      split
      · rfl
      split
      · rw [show k+1-(xs.size-i) = 0 by omega, dropList]
      · rfl
  · simp [slice,h,show ¬i+k < xs.size by omega, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

theorem read (xs : Array Value) (i k : Nat) (tail : Value) (h : i+k < xs.size) :
    (dropList (slice xs i tail) k).consView =
      .ctor ``List.cons 1 #[xs[i+k], slice xs (i+k+1) tail] := by
  rw [drop, ite_eq_left h]
  simpa only [slice, h, ↓reduceIte] using view xs (i+k) tail h

end Lean.Kernel.VM.Refinement.Chunk
