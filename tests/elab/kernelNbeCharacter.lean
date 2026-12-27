module
import Lean
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Symbolic

/-!
Test symbolic comparisons through nested eliminators, character projections,
and prefix checks with standard and user-defined equality.
-/

open Lean Kernel.Nbe

def validChar (n : Nat) : Bool :=
  let c := Char.ofNat n
  let d := Char.ofNat (n + 1)
  let valid := n < 55296 || (57344 ≤ n && n < 1114112)
  c.toNat == (if valid then n else 0) &&
    (c == d) == decide (c = d) && [c].isPrefixOf [c,d] &&
    ![c,d].isPrefixOf [c] && [c,d].isPrefixOf [c,d,c] && ([] : List Char).isPrefixOf []

def unusual : Bool :=
  let _ : BEq Char := ⟨fun x y => x.toNat > y.toNat⟩
  ['z'].isPrefixOf ['a'] && !['a'].isPrefixOf ['z'] && !['x'].isPrefixOf ['x']

def compareChars : Bool :=
  let xs := List.replicate 70 'α'
  let ys := xs ++ ['𝒜']
  xs.contains 'α' && !xs.contains '𝒜' && ys.contains '𝒜' && !(xs == ys) &&
    (ys == List.replicate 70 'α' ++ ['𝒜']) && !(ys == xs ++ ['β'])

def reverseChars : Bool :=
  let _ : BEq Char := ⟨fun x y => x.toNat > y.toNat⟩
  (['z'] == ['a']) && !(['a'] == ['z']) && !['a'].contains 'a'

def bounds (x : UInt8) (k : Nat) :=
  max k 2 == (if k ≤ 2 then 2 else k) && (decide (x < 128) == decide (x.toNat < 128))

def unusualMax : Bool :=
  let _ : Max Nat := ⟨Nat.min⟩
  max 1 4 == 1 && max 9 2 == 2

def maxLength (xs : List (List Char)) (s : List Char) :=
  xs.foldl (fun m p => max m (if p.isPrefixOf s then p.length else 0)) 0

def prefixLengths : Bool :=
  let ps := [[], ['α'], ['α','a'], ['α','b','c']]
  let _ : BEq Char := ⟨fun _ _ => false⟩
  maxLength ps [] == 0 && maxLength ps ['α','x'] == 1 &&
    maxLength ps ['α','a'] == 2 && maxLength ps ['α','b','c','d'] == 3 &&
    max 1 (if ['a'].isPrefixOf ['a','b'] then 4 else 2) == 2

def byteLt (a b : UInt8) : Bool := if a < b then true else false

def isLetter (c : Char) : Bool :=
  (97 ≤ c.toNat && c.toNat ≤ 122) || (65 ≤ c.toNat && c.toNat ≤ 90) || c.toNat == 95

def isExtendedLetter (c : Char) : Bool :=
  isLetter c || (48 ≤ c.toNat && c.toNat ≤ 57) || c == '$' || c == '?' || 128 ≤ c.toNat

def checkNext (_ : Option Char) (x : Char) := isExtendedLetter x

def dependsOnNext (prev : Option Char) (x : Char) := prev == some x

def selectLetter (c : Char) : Bool :=
  let t := isLetter c
  (if t then !(!t) else !t) && decide (t = true) == t

run_meta do
  let env := (← getEnv).toKernelEnv
  let check (e : Expr) := do
    unless evalBool env e 100000 == .true && Machine.evalBool env e 100000 == .true do
      throwError "expected true for {e}"
  check (mkConst ``unusual)
  check (mkConst ``compareChars)
  check (mkConst ``reverseChars)
  check (mkConst ``unusualMax)
  check (mkConst ``prefixLengths)
  let ctx : Machine.Context := ⟨env, 134217728⟩
  unless (Machine.Character.compile? ctx ``isLetter 0).isSome do
    throwError "expected a character predicate"
  unless (Machine.Character.compile? ctx ``isExtendedLetter 0).isSome do
    throwError "expected a compound character predicate"
  unless (Machine.Character.compile? ctx ``checkNext 0).isSome do
    throwError "expected a character predicate ignoring the first argument"
  check (mkApp2 (mkConst ``checkNext) (toExpr (some 'x')) (toExpr '7'))
  check (mkApp2 (mkConst ``dependsOnNext) (toExpr (some 'x')) (toExpr 'x'))
  check (mkApp (mkConst ``Bool.not) (mkApp2 (mkConst ``dependsOnNext) (toExpr (some 'y')) (toExpr 'x')))
  for c in ['a', '9', '!', '?', '$', 'α', '𝒜'] do
    let e := mkApp (mkConst ``isExtendedLetter) (toExpr c)
    let r : LBool := if isExtendedLetter c then .true else .false
    unless evalBool env e == r && Machine.evalBool env e == r do
      throwError "incorrect character comparison {c}"
  unless (Machine.Character.compile? ctx ``UInt8.decLt 0).isSome do
    throwError "expected a byte comparison"
  for i in [0, 1, 127, 128, 255, 256, 257, 2^128 + 7] do
    for j in [0, 1, 128, 256, 511] do
      let byte := fun n => mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``UInt8)
        (mkRawNatLit n) (mkApp (mkConst ``UInt8.instOfNat) (mkRawNatLit n))
      let e := mkApp2 (mkConst ``byteLt) (byte i) (byte j)
      let result : LBool := if i % 256 < j % 256 then .true else .false
      unless evalBool env e == result && Machine.evalBool env e == result do
        throwError "incorrect byte comparison {i} {j}"
  for c in ['a', 'Z', '_', '0', 'µ', 'α', '𝒜'] do
    check (mkApp (mkConst ``selectLetter) (toExpr c))
  for n in [0, 9, 127, 128, 255, 256, 55295, 55296, 57343, 57344, 1114111, 1114112, 2^72] do
    check (mkApp (mkConst ``validChar) (mkRawNatLit n))
    check (mkApp2 (mkConst ``bounds) (toExpr n.toUInt8) (mkRawNatLit n))
  let p := Derive.Pattern.app (.const ``Char.ofNat 0) (.hole 0)
  unless Derive.run env 134217728 [] p matches some (.test ``Nat.ble [_,_]) do
    throwError "expected the comparison in the first validity check"
