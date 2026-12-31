module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.Core.Prefix
meta import all Lean.Kernel.VM.Core.Projection

/-! Compact list segments preserve element order, modular conversion and the shared tail. -/

namespace Lean.Kernel.VM.Core.PrefixTests
open Lean Elab Command Meta

def prepend (a b c : BitVec 8) (tail : List (BitVec 8)) := a :: b :: c :: tail
def suffix := [7#8]
def table := prepend 1#8 2#8 259#8 (prepend 4#8 5#8 6#8 suffix)
def reversed (a b c : BitVec 8) (tail : List (BitVec 8)) := c :: b :: a :: tail

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨_,info⟩ := definition? env ``prepend 0 | throwError "expected a safe prefix"
  let some plan := Prefix.helper info | throwError "could not use the checked declaration"
  unless plan.name == ``prepend && plan.arity == 4 && plan.levels == 0 do
    throwError "incorrect prefix signature"
  let f := mkConst ``prepend
  let input := mkApp4 f (mkBVar 2) (mkBVar 1) (mkBVar 0) (mkConst ``suffix)
  let some ⟨args,_⟩ := Prefix.arguments ``prepend 0 input #[]
    | throwError "expected the four arguments of prepend"
  unless args == #[mkConst ``suffix,mkBVar 0,mkBVar 1,mkBVar 2] do
    throwError "prefix slots do not match binder order"
  if (Prefix.arguments ``prepend 1 input #[]).isSome ||
     (Prefix.arguments ``reversed 0 input #[]).isSome then
    throwError "used a prefix proof for a different declaration or universe arity"

run_cmd do
  let args := (List.range 512).toArray.map mkRawNatLit
  let head := mkConst ``prepend
  let endArg := mkConst ``suffix
  let some ⟨vs,_⟩ := Prefix.arguments ``prepend 0 (mkAppN head args) #[endArg]
    | throwError "could not collect a long application spine"
  unless vs == #[endArg] ++ args.reverse do
    throwError "misplaced arguments from a partial application"

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(table.length = 7), LBool.true),
      (← `(table.getD 2 0#8 = 3#8), .true),
      (← `((prepend 1#8 1#8 1#8 table).getD 5 0#8 = 3#8), .true),
      (← `(table.getD 3 0#8 = 3#8), .false),
      (← `(table.getD 6 0#8 = 7#8), .true),
      (← `(table.getD 7 11#8 = 11#8), .true)] do
    let x ← Term.elabTermAndSynthesize prop (some (mkSort .zero))
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some r := compile env e 1024 | throwError "failed to compile {e}"
    unless evaluate env e == expected do logError m!"unexpected result for {e}"
    unless r.val.decls.any (fun d => match d.op with
      | .prim (.chunk xs) .. => xs.size == 6
      | _ => false) do logError m!"missing packed prefix for {e}"
  for (prop, expected) in [
      (← `(((0#8 :: 9#8 :: table).getD 2 0#8) = 1#8), LBool.true),
      (← `(((0#8 :: 9#8 :: table).getD 1 0#8) = 1#8), .false),
      (← `((let t := [4#8]; (0#8 :: 257#8 :: t).getD 1 0#8) = 1#8), .true),
      (← `((let t := [4#8]; (0#8 :: 257#8 :: t).getD 2 0#8) = 1#8), .false),
      (← `(((1#8 :: 2#8 :: BitVec.ofNat 8 (3+6) :: table).getD 2 0#8) = 9#8), .true),
      (← `(((1#8 :: 2#8 :: BitVec.ofNat 8 (3+6) :: table).getD 3 0#8) = 1#8), .true)] do
    let x ← Term.elabTermAndSynthesize prop (some (mkSort .zero))
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some r := compile env e 1024 | throwError "failed to compile {e}"
    unless evaluate env e == expected do logError m!"unexpected result for {e}"
    unless r.val.decls.any (fun d => match d.op with
      | .prim (.chunk xs) .. => xs.size == 2
      | _ => false) do logError m!"missing direct word prefix for {e}"
  let word := mkApp (mkConst ``BitVec) (mkRawNatLit 8)
  let cell := mkApp (mkConst ``List.cons [.zero]) word
  let bytes := (List.range 128).foldr (fun i xs =>
    mkApp2 cell (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 8) (mkRawNatLit (256+i))) xs)
    (mkApp (mkConst ``List.nil [.zero]) word)
  for (op, expected) in [
      (← `(fun xs : List (BitVec 8) => decide (xs.getD 0 11#8 = 0#8)), LBool.true),
      (← `(fun xs : List (BitVec 8) => decide (xs.getD 127 11#8 = 1#8)), .false),
      (← `(fun xs : List (BitVec 8) => decide (xs.getD 128 11#8 = 11#8)), .true),
      (← `(fun xs : List (BitVec 8) => decide (xs.length = 128)), .true)] do
    let f ← instantiateMVars (← Term.elabTermAndSynthesize op none)
    let e := (mkApp f bytes).headBeta
    let some r := compile env e 1024 | throwError "failed to compile {op}"
    unless evaluate env e == expected do logError m!"unexpected result for {op}"
    unless r.val.decls.any (fun d => match d.op with
      | .prim (.chunk xs) .. => xs.size == 128
      | _ => false) do logError m!"expected a packed word list for {op}"
  for (prop, expected) in [
      (← `(((0#8 :: (BitVec.ofNat 8 (3+6)) :: table).getD 2 0#8) = 1#8), LBool.true),
      (← `(((0#8 :: (BitVec.ofNat 8 (3+6)) :: table).getD 1 0#8) = 1#8), .false)] do
    let x ← Term.elabTermAndSynthesize prop (some (mkSort .zero))
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some r := compile env e 1024 | throwError "failed to compile {e}"
    unless evaluate env e == expected do logError m!"unexpected result for {e}"
    unless r.val.decls.any (fun d => match d.op with
      | .prim (.binary _) .. => d.name == ``List.cons
      | _ => false) do logError m!"missing packed cons for {e}"
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide ((reversed 1#8 2#8 3#8 []).getD 0 0#8 = 3#8))) none)
  unless evaluate env e == .true do throwError "changed field order"

end Lean.Kernel.VM.Core.PrefixTests
