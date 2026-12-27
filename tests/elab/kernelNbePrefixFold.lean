module
import Lean
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.PrefixFold

/-! Check hits, misses and fallback for a fold over a fixed list of prefixes. -/

open Lean Kernel.Nbe

def keys : List (List Char) := [['a'], ['β'], ['a','b'], ['δ','1','2'], ['a']]

def longest (s : List Char) : Nat :=
  keys.foldl (fun m p => max m (if p.isPrefixOf s then p.length else 0)) 0

def nonzero (s : List Char) : Nat :=
  keys.foldl (fun m p => max m (if p.isPrefixOf s then p.length else 1)) 0

def withEmpty (s : List Char) : Nat :=
  ([] :: keys).foldl (fun m p => max m (if p.isPrefixOf s then p.length + 1 else 0)) 0

def checkPrefixFold (s : List Char) (k : Nat) : Bool :=
  longest s == k && nonzero s == max 1 k && withEmpty s == k + 1

run_meta do
  let env := (← getEnv).toKernelEnv
  let ctx : Machine.Context := ⟨env, 134217728⟩
  unless (Machine.PrefixFold.compile? ctx ``longest 0).isSome do
    throwError "expected a prefix table"
  for name in [``withEmpty, ``nonzero] do
    if (Machine.PrefixFold.compile? ctx name 0).isSome then
      throwError "unexpected prefix table for {name}"
  for (s,k) in [("",0), ("ab",2), ("abc",2), ("a",1), ("β",1), ("δ1",0), ("δ12",3), ("γ",0)] do
    let e := mkApp2 (mkConst ``checkPrefixFold) (toExpr s.toList) (mkRawNatLit k)
    unless evalBool env e == .true && Machine.evalBool env e == .true do
      throwError "wrong result for {s}"

example : longest ['a','b'] = 2 := by decide +kernel
example : longest ['δ','1','2','a'] = 3 := by decide +kernel

-- A mismatch resets the accumulator. Skipping it would give the wrong answer.
def reset (s : List Char) : Nat :=
  keys.foldl (fun m p => if p.isPrefixOf s then max m p.length else 0) 0

example : reset ['β'] = 0 := by decide +kernel
example : reset ['a','b'] = 1 := by decide +kernel
