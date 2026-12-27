module
import Lean
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Compiler
import all Lean.Kernel.Nbe.Machine

/-!
Test unsigned byte ordering and lexicographic traversal of packed byte lists.
Include nonstandard comparators, ordinary lists, mixed representations and UTF-8 prefixes.
-/

open Lean Lean.Kernel.Nbe
open Lean.Kernel.Nbe.Machine hiding evalBool

def bytes (s : String) := s.toByteArray.data.toList
def cmp (a b : String) := compare (bytes a) (bytes b)
def byteLt := compare (UInt8.ofNat 256) (255 : UInt8) == .lt
def byteEq := compare (UInt8.ofNat 511) (UInt8.ofNat 255) == .eq
def byteGt := compare (128 : UInt8) (127 : UInt8) == .gt
def customByte := @Ord.compare UInt8 ⟨fun x y => compare y x⟩ 0 255 == .lt
def empty := cmp "" "" == .eq && cmp "" "a" == .lt && cmp "a" "" == .gt
def isPrefix := cmp "αβ" "αβγ" == .lt && cmp "abc" "ab" == .gt
def differing := cmp "node_19" "node_2" == .lt && cmp "λ" "κ" == .gt
def equalBytes := cmp "abc\x00é" "abc\x00é" == .eq
def rawBytes := compare b"\x00\xFF".data.toList b"\x00\x7F".data.toList == .gt
def customLex := List.compareLex (fun _ _ => Ordering.gt) (bytes "a") (bytes "b") == .gt
def reversed := @List.compareLex UInt8 (@Ord.compare UInt8 ⟨fun x y => compare y x⟩)
  (bytes "a") (bytes "b") == .lt
def mixed := compare (bytes "abc") ([97,98,99] : List UInt8) == .eq
def offset := compare (bytes "abc").tail (bytes "bc") == .eq
def plain := compare ([1,2,255] : List UInt8) [1,2,0] == .gt
def lazyTail := compare (0 :: List.replicate (Nat.pow 3 4294967296) 0) (bytes "0") == .lt
def cmpLT (a b : String) := cmp a b == .lt
def long : Bool := by_elab
  let s := String.ofList (List.replicate 512 'a')
  return mkApp2 (mkConst ``cmpLT) (toExpr (s ++ "x")) (toExpr (s ++ "y"))

run_meta do
  let env ← getEnv
  let ctx : Context := ⟨env.toKernelEnv, 134217728⟩
  let .order _ false checkByte _ _ := Fast.compile ctx ``Ord.compare 1
    | throwError "expected ordering specialization"
  let .byteLex checkLex _ := Fast.compile ctx ``List.compareLex 1
    | throwError "expected lexicographic specialization"
  unless checkByte.get && checkLex.get do throwError "could not verify standard byte ordering"
  let missing := {ctx with env := (← mkEmptyEnvironment).toKernelEnv}
  if Order.checkByte missing || ByteLex.check missing then throwError "accepted missing definitions"
  if ByteLex.check {ctx with maxBytes := 63} then throwError "ignored numeral limit"
  let .stuck := (Fast.compile ctx ``List.compareLex 0).run [] | throwError "wrong universe count"
  for (decl, answer) in [(``byteLt, true), (``byteEq, true), (``byteGt, true), (``customByte, false),
      (``empty, true), (``isPrefix, true), (``differing, true), (``equalBytes, true),
      (``rawBytes, true), (``customLex, true), (``reversed, false), (``mixed, true), (``offset, true),
      (``plain, true), (``lazyTail, true)] do
    let e := mkConst decl
    let actual ← ofExceptKernelException (Kernel.whnf env {} e)
    unless actual == toExpr answer do throwError "unexpected kernel result for {decl}"
    let expected := if answer then LBool.true else .false
    for slots in [0, 1, 8192] do
      let r := evalBool ctx.env e 50000 (cacheSize := slots)
      unless r == expected && r == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
        throwError "incorrect reduction of {decl} with {slots} slots"
  let e := mkConst ``long
  for slots in [0, 1, 8192] do
    let r := evalBool ctx.env e 1000 (cacheSize := slots)
    unless r == .true && r == Machine.evalBool ctx.env e 1000 ctx.maxBytes slots do
      throwError "expected packed comparison to skip the common prefix"
  let b := "a".toUTF8
  let .stuck := ByteLex.scan 0 b 0 b 0 | throwError "ignored fuel exhaustion"
  let .delay .. := ByteLex.scan 257 b 0 b 0 | throwError "missing interruption point"

example : byteLt && byteEq && byteGt && empty && isPrefix && differing && equalBytes && rawBytes := by
  decide +kernel
