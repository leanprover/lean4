module

meta import all Lean.Kernel.VM.Core.Environment
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Int
meta import all Lean.Kernel.VM.Core.List
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Signed
meta import all Lean.Kernel.VM.Core.Bool
meta import all Lean.Kernel.VM.Core.Bytes
meta import all Lean.Kernel.VM.Core.Fixed
meta import all Lean.Kernel.VM.Core.Literal
meta import Lean.Elab.Command

/-! Check all declaration assumptions in the imported and empty environments. -/

namespace Lean.Kernel.VM.Core
open Lean

meta def accepts {p : Prop} (x : Thunk (Decidable p)) := x.get matches .isTrue _

meta def cached (env : Kernel.Environment) (expected : Bool) : Bool :=
  let lib : Library env := { nums := none, dec := none }
  [accepts lib.packed, accepts lib.ints.get.negOfNat, accepts lib.andRule, accepts lib.orRule,
   accepts lib.eqBool, accepts lib.decEqBool, accepts lib.strings.eq, accepts lib.strings.decEq].all (· == expected)

run_cmd do
  let env := (← getEnv).toKernelEnv
  unless (numerals env).isSome do throwError "unexpected natural numeral declarations"
  unless (decisions env).isSome do throwError "unexpected natural decision declarations"
  for b in [false, true] do
    unless (boolLayout env b).isSome do throwError "unexpected Boolean layout for {b}"
  let empty := (← mkEmptyEnvironment).toKernelEnv
  for (ctx,expected) in [(env,true),(empty,false)] do
    let lib : Library ctx := { nums := none, dec := none }
    let a := mkConst ``Nat
    let xs := mkApp (mkConst ``List.nil [.zero]) a
    let n := mkRawNatLit 2
    if !expected then
      let drop := mkApp3 (mkConst ``List.drop [.zero]) a n xs
      let dropOK := lowerDrop lib.lists (fun _ _ _ => some .erased) (fun _ _ _ => some .erased)
        [] drop .empty
      unless dropOK.isSome do throwError "expected ordinary compilation for drop"

    for e in [mkApp2 (mkConst ``List.length [.zero]) a xs,
              mkApp3 (mkConst ``List.append [.zero]) a xs xs,
              mkApp3 (mkConst ``List.take [.zero]) a n xs,
              mkApp3 (mkConst ``List.replicate [.zero]) a n n] do
      unless (selectList lib.lists (fun _ _ _ => none) e).isSome == expected do
        logError m!"unexpected specialization for {e} (expected {expected})"

    unless [lib.signed.get.toInt.get.isSome, lib.ints.get.decLt.get.isSome, lib.ints.get.decLe.get.isSome,
        lib.signed.get.slt.get.isSome, lib.signed.get.sle.get.isSome].all (· == expected) do
      throwError "expected comparison checks to use the current environment"
    for key in [``UInt8.add, ``Int16.sub, ``UInt32.shiftLeft, ``UInt64.shiftRight, ``Int64.decEq] do
      unless (FixedChecks.get lib.fixed key).isSome == expected do
        throwError "expected the {key} check to use the current environment"
    let some u32 := FixedChecks.family lib.fixed ``UInt32 | throwError "missing UInt32 table"
    unless u32.ofNat.get.isSome == expected do
      throwError "expected the conversion check to use the current environment"
  let partialLib : Library env := {
    nums := none, dec := none
    fixed := Thunk.mk fun _ => {
      u32 := Thunk.mk fun _ => {
        table := Thunk.mk fun _ => {add := Thunk.mk fun _ => none} } } }
  unless (FixedChecks.get partialLib.fixed ``UInt32.add).isNone &&
      (FixedChecks.get partialLib.fixed ``Int32.add).isSome &&
      (FixedChecks.get partialLib.fixed ``UInt32.sub).isSome &&
      (FixedChecks.get partialLib.fixed ``UInt64.add).isSome do
    throwError "fixed-width checks must distinguish the operation, signedness and width"
  let blocked : Library env := {
    nums := none, dec := none, ints := Thunk.mk fun _ => {baseOrder := Thunk.mk fun _ => none} }
  unless blocked.ints.get.decLt.get.isNone && blocked.signed.get.slt.get.isNone &&
      blocked.ints.get.decLe.get.isNone && blocked.signed.get.sle.get.isNone do
    throwError "expected both comparisons to require the common order check"
  let restricted : Library env := {
    nums := none, dec := none, ints := Thunk.mk fun _ => {lt := Thunk.mk fun _ => none} }
  unless restricted.ints.get.decLt.get.isNone && restricted.signed.get.slt.get.isNone &&
      restricted.ints.get.decLe.get.isSome && restricted.signed.get.sle.get.isSome do
    throwError "integer and signed-word comparisons did not share the checked order rule"
  let noAdd : Library env := {
    nums := none, dec := none
    ints := Thunk.mk fun _ => {addition := Thunk.mk fun _ => none} }
  unless noAdd.ints.get.add.get.isNone && noAdd.ints.get.sub.get.isNone &&
      noAdd.ints.get.decLe.get.isNone && noAdd.signed.get.slt.get.isNone &&
      noAdd.ints.get.mul.get.isSome do
    throwError "expected subtraction and order to share the integer addition check"
  unless cached env true && cached empty false && cached env true do
    throwError "expected declaration checks to use the current environment"
  if (numerals empty).isSome || (decisions empty).isSome ||
      (boolLayout empty false).isSome || (boolLayout empty true).isSome then
    throwError "the empty environment satisfied a core declaration check"

end Lean.Kernel.VM.Core
