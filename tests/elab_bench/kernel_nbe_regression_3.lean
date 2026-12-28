module

import Lean.Elab.Term

/-! Run with `LEAN_KERNEL_NBE=off lean -j1 kernel_nbe_regression_3.lean`, then with `on`.
Each pair checks the same row heads. Only the first spelling exposes an array operation
in the body of the head definition. Increase the row width to grow the unused tails. -/

set_option Elab.async false

def rows : Array (List String) := by_elab
  return Lean.toExpr <| Array.replicate 64 (List.replicate 384 "x")

def check (p : String → Bool) (xs : Array (List String)) :=
  xs.toList.all fun row => row.head?.any p

def named (p : String → Bool) := check p rows

-- Warm up the first decision before timing the pairs.
example : check (fun _ => true) #[["x"]] = true := by decide +kernel

-- Check that each row has a head.
#time example : check (fun _ => true) rows = true := by decide +kernel
#time example : named (fun _ => true) = true := by decide +kernel

-- Also inspect the head string.
#time example : check (fun s => s.length == 1) rows = true := by decide +kernel
#time example : named (fun s => s.length == 1) = true := by decide +kernel
