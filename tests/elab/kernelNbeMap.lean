module
import Lean
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Basic

/-! Mapping the first projection over materialized pairs and taking list prefixes. -/

open Lean Kernel.Nbe

def label (n : Nat) : List Char → List (Char × Nat)
  | [] => []
  | c :: cs => (c,n) :: label (if c = ':' then n+1 else n) cs

def chars (xs : List (Char × Nat)) := xs.map (·.1)
def readLabel (xs : List Char) (n : Nat) :=
  let ys := label 0 xs
  chars ys == xs && (chars ys).take n == xs.take n &&
    ys.map (·.2) == [0,0,1,1] && ys.map (fun x => (x.1,x.2)) == ys

run_meta do
  let env := (← getEnv).toKernelEnv
  for n in [0,1,2,4,5,10000] do
    let e := mkApp2 (mkConst ``readLabel) (toExpr ['x',':','α','y']) (mkRawNatLit n)
    unless evalBool env e == .true && Machine.evalBool env e == .true do throwError "incorrect prefix"

example : chars [('a',3), ('b',4)] = ['a','b'] := by decide +kernel
example : (List.range 5).take 3 = [0,1,2] := by decide +kernel

def usualAppend (xs : List Nat) := (xs ++ [10,11]).reverse
def unusualAppend (xs : List Nat) :=
  let _ : Append (List Nat) := ⟨fun x y => y.append x⟩
  xs ++ [10,11]

example : usualAppend [2,3] = [11,10,3,2] := by decide +kernel
example : unusualAppend [2,3] = [10,11,2,3] := by decide +kernel
example : List.reverseAux [1,2,3] [5,4] = [3,2,1,5,4] := by decide +kernel
example : (List.range 105).reverse.reverse = List.range 105 := by decide +kernel

def diff (xs ys : List Char) := (xs != ys) && !(xs == ys)

def modEq : Bool :=
  let _ : BEq Char := ⟨fun a b => a.toNat % 2 == b.toNat % 2⟩
  (['a','b'] == ['c','d']) && (['a'] != ['b']) && !(['c'] != ['a'])

example : diff ['a','b'] ['a','c'] := by decide +kernel
example : ¬ diff ['a'] ['a'] := by decide +kernel
example : modEq := by decide +kernel

def keepLong (n : Nat) (xs : List (List Nat)) := xs.filter (fun ys => ys.length + n > 3)
def nested (n : Nat) (xs : List Nat) := xs.filterMap fun k =>
  if n < k then some (fun m => k + n + m) else none

example : keepLong 2 [[1], [1,2], [], [3,4]] = [[1,2], [3,4]] := by decide +kernel
example : (nested 3 [2,3,4,5]).map (· 7) = [14,15] := by decide +kernel

def matching (s : List Char) (xs : List (List Char)) :=
  xs.filterMap fun p => if p.isPrefixOf s then some (p,s) else none

example : matching ['a','b'] [['x'], ['a'], ['y'], ['a','b']] =
    [(['a'],['a','b']), (['a','b'],['a','b'])] := by decide +kernel
example : matching ['a'] (List.replicate 90 ['b']) = [] := by decide +kernel
