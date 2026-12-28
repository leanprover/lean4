module
import Lean
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Graph
import all Lean.Kernel.Nbe.PArray
import all Lean.Kernel.Nbe.ArrayOps
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Spec

/-!
Test persistent array updates, lazy elements, and array reduction under both
decision tactics. Check the graph evaluator directly so fallback cannot hide a miss.
-/

open Lean Kernel.Nbe

run_meta do
  let mut a := Lean.Kernel.Nbe.PArray.empty (α := Nat)
  for i in [:1057] do
    a := a.push i
  let b := ((a.set 31 13).set 32 41).set 1024 99
  let c := (b.pop.pop.push 100).set 9999 1
  unless a.size == 1057 && b.size == 1057 && c.size == 1056 do
    throwError "bad size"
  for i in [:1058] do
    let x := if i < 1057 then some i else none
    let y := match i with
      | 31 => some 13
      | 32 => some 41
      | 1024 => some 99
      | _ => x
    let z := if i == 1055 then some 100 else if i > 1055 then none else y
    unless a.get? i == x && b.get? i == y && c.get? i == z do
      throwError "bad entry at {i}"
  for _ in [:1058] do a := a.pop
  unless a.size == 0 && (a.push 42).get? 0 == some 42 do
    throwError "pop on an empty array"

run_meta do
  for n in [0, 1, 31, 32, 33, 63, 64, 1055, 1056, 1057] do
    let a := Lean.Kernel.Nbe.PArray.replicate n 7
    let b := ((a.set 32 42).push 11).pop.push 13
    for i in [:n+2] do
      let expected := if i < n then some 7 else none
      let changed := if i == n then some 13 else if i == 32 && i < n then some 42 else expected
      unless a.get? i == expected && b.get? i == changed do
        throwError "replicate {n} at {i}"

opaque hidden : Nat
opaque unknownTail : List Nat

def rowHeads (xs : Array (List Nat)) := xs.toList.all (·.head?.isSome)
def lazyRows : Array (List Nat) := ⟨[7 :: unknownTail]⟩
def viewOnly := decide (rowHeads lazyRows = true)
def inlineView := decide ((id lazyRows).toList.all (·.head?.isSome) = true)
def viewLength := decide (lazyRows.toList.length = 1)
def viewIndex := decide ((lazyRows.toList.get ⟨0, by decide⟩).head?.isSome = true)

run_meta do
  let env := (← getEnv).toKernelEnv
  for name in [``viewOnly, ``inlineView, ``viewLength, ``viewIndex] do
    let some (.defnInfo d) := env.find? name | throwError "missing definition"
    for e in [d.value, mkConst name] do
      unless (← evalDecisionWith env e 134217728 (fun _ => pure true)) == .true do
        throwError "failed to evaluate {name}"

def lazyRead : Bool :=
  let a := (⟨13 :: unknownTail⟩ : Array Nat)
  a[0] == 13

def lazyWrite : Bool :=
  let a := (⟨hidden :: 21 :: unknownTail⟩ : Array Nat)
  let b := a.set 0 42
  b[0] == 42 && b[1] == 21 && a[1] == 21

def lazyPrefix : Array Nat := ⟨7 :: 3 :: 11 :: unknownTail⟩
def later := lazyPrefix.set 2 hidden
def longer := lazyPrefix.push hidden
def shorter := lazyPrefix.pop

def prefixEdits := later[0] == 7 && longer[0] == 7 && shorter[0] == 7

def shared : Bool :=
  let a := #[7, hidden, 3, 5]
  let b := a.set 1 11
  let c := a.set 1 23
  let d := (b.push hidden).pop.swap 0 3
  a[0] == 7 && b[1] == 11 && c[1] == 23 && d[0] == 5 && d[3] == 7 &&
    d[1] == 11 && d.size == 4 && (#[] : Array Nat).pop.size == 0

def changed : Bool :=
  let a := #[true, false]
  let b := a.set 0 false
  b[0] == a[0]

def useArray (a : Array Nat) : Bool :=
  let b := a.set! 32 105
  let c := (b.push 99).swapIfInBounds 0 34
  c.size == 35 && c[0]! == 99 && c[32]! == 105 && c[34]! == 0 &&
    b[0]! == 0 && a[32]! == 32 && (c.pop)[33]! == 33

def acrossLeaf := useArray (List.range 34).toArray

def bounds : Bool :=
  let a := (#[1, 2, 3].setIfInBounds 3 42).swapIfInBounds 3 1
  a[1]? == some 2 && a[3]? == none && a[0]! == 1 && a.size == 3

def defaults : Bool :=
  let a := Array.replicate 3 17
  let b := Array.replicate 0 hidden
  letI : Inhabited Nat := ⟨29⟩
  a.getD 2 hidden == 17 && a.getD 3 42 == 42 && a[2]! == 17 && a[3]! == 29 &&
    b.size == 0 && b.getD 0 42 == 42 && (Array.emptyWithCapacity hidden : Array Nat).size == 0 &&
    (Array.empty : Array Nat).getD 0 7 == 7 && (Array.mkEmpty hidden : Array Nat).size == 0

def slices : Bool :=
  let a := #[hidden, 11, 12, 13, hidden]
  let b := a.extract 1 4
  b.size == 3 && b[0]! == 11 && b[2]! == 13 && (a.extract 2 99).size == 3 &&
    (a.extract 4 2).size == 0 && (a.extract 3 3).size == 0 && (a.extract 8).size == 0 &&
    ((b.set! 1 99).extract 1)[0]! == 99 && b[1]! == 12

def lowLevel : Bool :=
  let a := Array.mk [7, 11, 13]
  let b := a.uset (USize.ofNat32 1 (by decide)) 42 (by decide)
  let c := a.propagateMark b.markLinear
  c.uget (USize.ofNat32 1 (by decide)) (by decide) == 42 &&
    a.getInternal 1 (by decide) == 11 && c.toList.length == 3

def inaccessible := (#[hidden])[0] == 0

def large : Bool :=
  let a := Array.replicate 1000000000 hidden
  let b := a.set! 999999999 42
  b.size == 1000000000 && b[999999999]! == 42 && a.getD 1000000000 11 == 11

def longSlice : Bool :=
  let a := (Array.replicate 4097 hidden).set! 4096 42
  let b := a.extract 1 4097
  b.size == 4096 && b[4095]! == 42

-- The kernel cannot use the host word size to compute the modulus.
def wordSize := #[1, 2, 3].usize.toNat == 3

run_meta do
  let env := (← getEnv).toKernelEnv
  let ctx : Machine.Context := ⟨env, 134217728⟩
  for (name, expected) in [(``lazyRead, true), (``lazyWrite, true), (``prefixEdits, true), (``shared, true),
      (``changed, false), (``acrossLeaf, true), (``bounds, true), (``defaults, true),
      (``slices, true), (``lowLevel, true)] do
    let (v, s) := Graph.beginEval ctx (mkConst name) 1000000 .none
    let r := Graph.observe v
    unless r == (if expected then .true else .false) do
      throwError "unexpected graph result for {name}"
    unless Spec.evalBool env (mkConst name) 8192 134217728 == r do
      throwError "disagreement with the specification on {name}"
    unless s.memo.any (fun slot => slot matches .view ..) do
      throwError "expected a cached array for {name}"
    if name == ``lazyWrite then
      unless s.memo.any (fun slot => match slot with
        | .view _ v => v.data.size == 2 && v.rest.isSome
        | _ => false) do throwError "expected an unevaluated tail"
    if name == ``prefixEdits then
      for key in [``later, ``longer, ``shorter] do
        unless s.memo.any (fun slot => match slot with
          | .view (.ref (.decl k _) ..) v => k == key && v.data.size == 1 && v.rest.isSome
          | _ => false) do throwError "expected cached prefix of {key}"
    if name == ``acrossLeaf then
      for op in [ArrayOps.Op.set, .push, .pop] do
        unless s.decls.any (fun d => match d with
          | .arrayRule k true _ => k == op
          | _ => false) do throwError "missing update rule"
  unless Graph.evalBool env (mkConst ``large) 10000 == .true do
    throwError "expected shared subtrees in a replicated array"
  unless Graph.observe (Graph.beginEval ctx (mkConst ``longSlice) 200000 .none Graph.Arrays.depth).1 == .true do
    throwError "failed to extract a long slice"
  unless Graph.evalBool env (mkConst ``wordSize) 10000 == .undef &&
      Spec.evalBool env (mkConst ``wordSize) 8192 134217728 == .undef do
    throwError "computed a platform-dependent size"
  for (op, name) in [(ArrayOps.Op.set, ``List.set), (.push, ``List.concat), (.pop, ``List.dropLast),
      (.replicate, ``List.replicate)] do
    let missing := fun n => if n == name then none else env.find? n
    if ArrayOps.check { ctx with env := .custom missing 1024 1024 } op then
      throwError "accepted a rule without {name}"
  unless Graph.evalBool env (mkConst ``inaccessible) 1000000 == .undef do
    throwError "evaluated an opaque element"
  unless Graph.evalBool env (mkConst ``shared) 1 == .undef do
    throwError "ignored fuel limit"
  for name in [``large, ``longSlice] do
    let e := mkConst name
    unless (← evalDecisionWith env e 134217728 (fun _ => pure true)) == .true do
      throwError "failed to evaluate {name} through an alias"

example : lazyWrite = true := by decide +kernel
example : shared = true := by decide
example : changed = false := by decide +kernel
example : acrossLeaf = true := by decide +kernel
example : defaults = true := by decide
example : slices = true := by decide +kernel
example : lowLevel = true := by decide +kernel

namespace Mixed

-- The two array reads must return to the pending string and Boolean operations.
def check (a : Array Nat) (s : String) (i : Nat) : Bool :=
  let b := a.set! i 7
  b.size == 1000000000 && s.length == 6 && b.getD i 0 == 7 && a.getD i 0 == 3

def wrapped (f : Array Nat → String → Nat → Bool) (s : String) :=
  f (id (Array.replicate 1000000000 3)) s 999999999

def yes := wrapped check "abcdef"
def no := wrapped check "abc"

run_meta do
  let env := (← getEnv).toKernelEnv
  for (name, expected) in [(``yes, LBool.true), (``no, .false)] do
    let some e := (← getConstInfo name).value? | throwError "expected definition"
    for input in [e, mkConst name] do
      unless evalBool env input 20000 == expected do
        throwError "failed to combine string and array reductions for {name}"
      unless (← evalBoolWith env input 134217728 (fun _ => pure true)) == expected do
        throwError "unexpected result with resource checks for {name}"

end Mixed

namespace SharedView

-- The intervening string operation runs on the machine. The subsequent
-- reads must reuse the view built for the size check.
def check (a : Array Nat) (s : String) : Bool :=
  a.size == 256 && s.length == 6 &&
    a.getD 240 0 == 247 && a.getD 127 0 == 134 && a.getD 201 0 == 208

def test := check ((List.range 266).toArray.extract 7 263) "abcdef"

run_meta do
  let env := (← getEnv).toKernelEnv
  unless evalBool env (mkConst ``test) 12000 == .true do
    throwError "failed to reuse the extracted array"

end SharedView

namespace ListView

-- Replication is cheap even when the array is obtained by exposing the
-- backing list. Wrapping that list in a definition must preserve sharing.
def data := List.replicate 1000000000 3
def direct := (List.replicate 1000000000 3).toArray.size == 1000000000
def wrapped := data.toArray.size == 1000000000

run_meta do
  let env := (← getEnv).toKernelEnv
  for name in [``direct, ``wrapped] do
    unless evalBool env (mkConst name) 10000 == .true do
      throwError "failed on replicated list for {name}"

end ListView
