module
import Lean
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

opaque hidden : Nat
opaque unknownTail : List Nat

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

def inaccessible := (#[hidden])[0] == 0

run_meta do
  let env := (← getEnv).toKernelEnv
  let ctx : Machine.Context := ⟨env, 134217728⟩
  for (name, expected) in [(``lazyRead, true), (``lazyWrite, true), (``prefixEdits, true), (``shared, true),
      (``changed, false), (``acrossLeaf, true), (``bounds, true)] do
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
  for (op, name) in [(ArrayOps.Op.set, ``List.set), (.push, ``List.concat), (.pop, ``List.dropLast)] do
    let missing := fun n => if n == name then none else env.find? n
    if ArrayOps.check { ctx with env := .custom missing 1024 1024 } op then
      throwError "accepted a rule without {name}"
  unless Graph.evalBool env (mkConst ``inaccessible) 1000000 == .undef do
    throwError "evaluated an opaque element"
  unless Graph.evalBool env (mkConst ``shared) 1 == .undef do
    throwError "ignored fuel limit"

example : lazyWrite = true := by decide +kernel
example : shared = true := by decide
example : changed = false := by decide +kernel
example : acrossLeaf = true := by decide +kernel
