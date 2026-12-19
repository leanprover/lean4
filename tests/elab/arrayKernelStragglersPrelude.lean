prelude
import Init.Data.Array.Basic

/-!
Compiled uses of the `Array` operations whose reference bodies go through `List`, in a module that
imports only `Init.Data.Array.Basic`. Their `@[csimp]` lemmas must be registered there, or these
definitions fail with `dependsOnNoncomputable`.
-/

def t1 (xs : Array Nat) := xs.findIdx? (· == 3)
def t2 (xs : Array Nat) := xs.findFinIdx? (· == 3)
def t3 (xs : Array Nat) := xs.finIdxOf? 3
def t4 (xs : Array Nat) := xs.idxOf? 3
def t5 (xs : Array Nat) := xs.idxOf 3
def t6 (xs ys : Array Nat) := xs.isPrefixOf ys
def t7 (xs : Array Nat) : Option Nat := xs.firstM (fun x => if x == 3 then some x else none)
def t8 (xs : Array Nat) := xs.findSomeRev? (fun x => if x == 3 then some x else none)
def t9 (xs : Array Nat) := xs.findRev? (· == 3)
def t10 (xs : Array Nat) := xs.takeWhile (· == 3)
def t11 (xs : Array Nat) := xs.popWhile (· == 3)
def t12 (xs ys : Array Nat) := Array.zipWithAll (fun _ _ => 0) xs ys
def t13 (xs : Array Nat) := xs.partition (· == 3)
def t14 (xs : Array (Nat × Nat)) := xs.unzip
def t15 (xs : Array Nat) := xs.eraseReps
def t16 (xs : Array Nat) : Option (Option Nat) := xs.findSomeRevM? (fun x => some (if x == 3 then some x else none))
def t17 (xs : Array Nat) : Option (Option Nat) := xs.findRevM? (fun x => some (x == 3))
