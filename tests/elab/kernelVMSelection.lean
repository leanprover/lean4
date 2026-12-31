module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Environment
meta import all Lean.Kernel.VM.Core.Int
meta import all Lean.Kernel.VM.Core.Fin
meta import all Lean.Kernel.VM.Core.BitVec
meta import all Lean.Kernel.VM.Core.Signed
meta import all Lean.Kernel.VM.Core.Bitwise
meta import all Lean.Kernel.VM.Core.Fixed
meta import all Lean.Kernel.VM.Core.ListGet
meta import all Lean.Kernel.VM.Core.Bytes
meta import all Lean.Kernel.VM.Run

/-! Check primitive selection and rejection of unsupported children in nested calls. -/

namespace Lean.Kernel.VM.Core
open Lean

opaque missing : BitVec 8
opaque missingArray : Array Nat
opaque missingList : List Nat

opaque missingBool : Bool

run_cmd do
  let env := (← getEnv).toKernelEnv
  let missing := mkConst ``missingBool
  let t := mkConst ``Bool.true
  let f := mkConst ``Bool.false
  for (op, x, expected) in [(``Bool.and, f, LBool.false), (``Bool.or, t, .true),
      (``Bool.and, t, .undef), (``Bool.or, f, .undef)] do
    let e := mkApp2 (mkConst op) x missing
    let actual := evaluate env e
    unless actual == expected do logError m!"expected {expected}, got {actual} for {e}"

def pick (test yes no : Bool) := if test then yes else no

run_cmd do
  let env := (← getEnv).toKernelEnv
  let pick := mkConst ``pick
  let partialHead := mkLambda .anonymous .default (mkConst ``Bool) (mkApp pick (mkBVar 0))
  let t := mkConst ``Bool.true
  let f := mkConst ``Bool.false
  for head in [pick,partialHead] do
    unless evaluate env (mkApp3 head t f t) == .false &&
        evaluate env (mkApp3 head f f t) == .true do
      throwError "incorrect operand order for {head}"

run_cmd do
  for n in [``Fin.Internal.ofNat, ``OfNat.ofNat, ``Min.min, ``Max.max, ``UInt8.add,
      ``Int64.sub, ``List.drop, ``Array.pop, ``Except.bind, ``Quot.lift, ``instDecidableEqString,
      ``instDecidableEqBitVec, ``instDecidableEqFin, ``Bool.rec, ``dite, ``ite, ``cond] do
    if routeOf n == .other then throwError "missed {n}"
  for n in [`User.UInt8.add, `User.List.drop, `User.dite, `User.Bool.rec, `User.instDecidableEqString, `unknown] do
    unless routeOf n == .other do throwError "routed user declaration {n}"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let raw := mkRawNatLit
  let empty := mkApp2 (mkConst ``BitVec.ofNat) (raw 0) (raw 0)
  let append (x : Expr) := mkApp4 (mkConst ``BitVec.append) (raw 8) (raw 0) x empty
  let arg := mkConst ``missing
  let e := (List.range 32).foldl (fun x _ => append x) arg
  let lib := { nums := numerals env, dec := decisions env : Library env }
  let some emit := selectPrimitive (env := env) lib (fun _ _ _ => none) e
    | throwError "expected a recognized word operation"
  unless (emit [] .empty).isNone do throwError "accepted a failed operand"
  unless (lower lib 256 [] e .empty).isNone do throwError "accepted an opaque element"
  let partialApp := mkApp (mkConst ``BitVec.append) (raw 8)
  unless (selectPrimitive (env := env) lib (fun _ _ _ => none) partialApp).isNone do
    throwError "accepted an unsaturated append"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib := { nums := numerals env, dec := decisions env : Library env }
  let nat := mkConst ``Nat
  let pop (x : Expr) := mkApp2 (mkConst ``Array.pop [0]) nat x
  let drop (x : Expr) := mkApp3 (mkConst ``List.drop [0]) nat (mkRawNatLit 1) x
  let wrap (f : Expr → Expr) (x : Name) := (List.range 32).foldl (fun x _ => f x) (mkConst x)
  unless (lower lib 256 [] (wrap pop ``missingArray) .empty).isNone do
    throwError "accepted an opaque array"
  unless (lower lib 256 [] (wrap drop ``missingList) .empty).isNone do
    throwError "accepted an opaque list"

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let next : Lower env := fun _ _ _ => none
  let mut covered : Nat := 0
  for (n, ci) in (← getEnv).constants do
    if (builtin? n).isSome || n == ``instDecidableEqString then
      let mut e := mkConst n (ci.levelParams.map fun _ => .zero)
      for _ in [:5] do
        let expected := selectInt next e <|> selectFin next e <|> selectBitVec lib.word.get next e <|>
          selectSigned next e <|> selectBitwise next e lib.bits.get <|> selectFixed next e <|>
          selectListGet next e <|> selectBytes next e
        if expected.isSome then
          covered := covered + 1
          unless (selectPrimitive lib next e n).isSome do
            logError m!"missed {n} with {e.getAppNumArgs} operands"
        e := mkApp e (mkRawNatLit 0)
  unless covered > 100 do logError m!"only checked {covered} primitive shapes"

-- A second use in the same decision should only look up the rule.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let next : Lower env := fun _ _ _ => none
  for key in [``Fin.decLt, ``Fin.decLe, ``instDecidableEqFin, ``instDecidableEqBitVec, ``BitVec.decEq,
      ``Fin.succ, ``Int.decLe, ``BitVec.getLsbD, ``BitVec.getMsb, ``BitVec.toInt, ``BitVec.ofInt,
      ``Fin.add, ``Fin.sub, ``Fin.mul, ``BitVec.add, ``BitVec.sub, ``BitVec.mul,
      ``BitVec.and, ``BitVec.or, ``BitVec.xor, ``BitVec.udiv, ``BitVec.umod, ``BitVec.ult, ``BitVec.ule,
      ``BitVec.not, ``BitVec.shiftLeft, ``BitVec.ushiftRight, ``BitVec.cons,
      ``BitVec.setWidth, ``BitVec.zeroExtend, ``BitVec.truncate,
      ``BitVec.slt, ``BitVec.sle, ``BitVec.sdiv, ``BitVec.srem, ``BitVec.sshiftRight, ``BitVec.signExtend] do
    let lib : Library env := {nums := numerals env, dec := decisions env}
    let cmp := match key with
      | ``Fin.succ | ``Int.decLe | ``BitVec.toInt | ``BitVec.ofInt | ``BitVec.not => mkConst key
      | _ => mkApp (mkConst key) (mkRawNatLit 32)
    let app (i : Nat) := mkApp2 cmp (mkBVar i) (mkBVar 0)
    let start ← IO.getNumHeartbeats
    unless (selectPrimitive lib next (app 0)).isSome do throwError "expected {key}"
    let first ← IO.getNumHeartbeats
    let calls := if key == ``Fin.succ then 4 else 8
    for i in [1:calls+1] do
      unless (selectPrimitive lib next (app i)).isSome do throwError "missed {key}"
    let last ← IO.getNumHeartbeats
    if last - first ≥ 2 * (first - start) then
      throwError "rechecked {key} {first-start} / {last-first}"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let raw := mkRawNatLit
  let literal (x : Nat) :=
    let inst := mkApp3 (mkConst ``Fin.instOfNat) (raw 9) (mkBVar 0) (raw x)
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkApp (mkConst ``Fin) (raw 9)) (raw x) inst
  for key in [``OfNat.ofNat, ``Fin.ofNat, ``Fin.Internal.ofNat] do
    let lib : Library env := {nums := numerals env, dec := decisions env}
    let app (i : Nat) := if key == ``OfNat.ofNat then literal i
      else mkApp3 (mkConst key) (raw 9) (mkBVar 0) (raw i)
    let next : Lower env := fun _ _ _ => none
    for i in [0,8,9,10,19] do
      let some result := lowerWrapped next lib.nums [] (app i) .empty
        | throwError "expected numeral for {key}"
      let .lit (.natVal n) := result.code | throwError "expected a literal for {key}"
      unless n == i%9 do throwError "wrong residue for {key}: {n}"

end Lean.Kernel.VM.Core
