module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.Arrays

/-! Compile list primitives on literal, empty, computed and nested lists. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

-- The compiler proves Chunk.Layout before emitting a list operation.
-- Raw calls still reject a wrong tag or arity before reading a tail.
run_cmd do
  let nil := Value.ctor ``List.nil 0 #[]
  let cons := Value.ctor ``List.cons 1 #[.nat 7, nil]
  for bad in #[Value.ctor ``List.cons 0 #[.nat 4, nil], .ctor ``List.nil 2 #[],
      .ctor ``List.cons 1 #[], .ctor ``List.cons 1 #[.nat 5], .ctor ``List.cons 1 #[.nat 5, nil, nil],
      .ctor ``List.nil 0 #[.erased], .stuck `missing] do
    unless (listLength bad matches .stuck _) && (dropList bad 1 matches .stuck _) do
      throwError "expected malformed list to block"
  let mixed := Value.chunk #[.nat 2, .nat 3, .nat 4] 1 cons
  unless (listLength mixed matches .nat 3) &&
      (dropList mixed 2 matches .ctor ``List.cons 1 #[.nat 7, _]) &&
      (dropList mixed 3 matches .ctor ``List.nil 0 #[]) do
    throwError "wrong list operation across a chunk boundary"

-- A rejected list operand must fail once, even inside another traversal.
opaque unknownSource : List Nat

run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let nil := mkApp (mkConst ``List.nil [.zero]) nat
  let x := mkBVar 0
  let k := mkBVar 1
  let prop := mkApp2 (mkConst ``Nat.LE) k x
  let dec := mkApp2 (mkConst ``Nat.decLe) k x
  let pred := mkApp2 (mkConst ``Decidable.decide) prop dec
  let choose := mkApp5 (mkConst ``ite [.succ .zero]) (mkApp (mkConst ``Option [.zero]) nat)
    prop dec (mkApp2 (mkConst ``Option.some [.zero]) nat x) (mkApp (mkConst ``Option.none [.zero]) nat)
  let lam := fun b => mkLambda `x .default nat b
  let rev := mkApp3 (mkConst ``List.reverseAux [.zero]) nat
  for nest in [fun xs => rev xs nil, rev nil,
      mkApp3 (mkConst ``List.filter [.zero]) nat (lam pred),
      mkApp4 (mkConst ``List.filterMap [.zero,.zero]) nat nat (lam choose)] do
    let xs := (List.range 15).foldl (fun x _ => nest x) (mkConst ``unknownSource)
    let len := mkApp2 (mkConst ``List.length [.zero]) nat xs
    let e := mkLet `k nat (mkRawNatLit 2) (mkApp2 (mkConst ``Nat.beq) len (mkRawNatLit 0))
    let start ← IO.getNumHeartbeats
    unless evaluate env e == .undef do throwError "accepted an opaque list"
    let work := (← IO.getNumHeartbeats) - start
    if work > 100000 then logError m!"repeated compilation under list traversal ({work} heartbeats)"

run_cmd liftTermElabM do
  for prop in [
      (← `(let fs := [Nat.succ, fun x => x+3]
           ((List.reverseAux fs fs).map (fun f => f 1)) = [4,2,2,4])),
      (← `(let k := 2; (([] : List Nat).any fun x => k ≤ x) = false)),
      (← `(let k := 2; (([] : List Nat).filter fun x => k ≤ x).length = 0)),
      (← `(let k := 2; (([] : List Nat).filterMap fun x => if k ≤ x then some x else none).length = 0))] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let res := evaluate env e
    unless res == .true do logError m!"got {res} for {e}"

opaque dormantMap : Bool → Nat

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(((([] : List Bool).drop 0).map dormantMap).length = 0), LBool.true),
      (← `(((([] : List Bool).drop 3).map dormantMap).length = 0), LBool.true),
      (← `(((([] : List Bool).take 0).map dormantMap).length = 0), .true),
      (← `(((([] : List Bool).take 4).reverse.map dormantMap).length = 0), .true),
      (← `(([] : List Nat).length = 0), LBool.true),
      (← `((([] : List Bool).map dormantMap).length = 0), .true),
      (← `((([] : List Bool).map dormantMap ++ [4,5]).length = 2), .true),
      (← `(([true].map Bool.not).length = 0), .false),
      (← `([1, 2, 3].length = 2), .false),
      (← `((([1, 2].append [3]) ++ [4] ++ [5, 6]).length = 6), .true),
      (← `((([true] ++ [false]).append [false, true]).length = 3), .false),
      (← `((([1, 2, 3].drop 1).take 1 ++ ([4, 5].take 2).drop 1).length = 2), .true),
      (← `(([[[1], []], [[2, 3]]].flatten.flatten).length = 2), .false),
      (← `((([1, 2].map (· + 1)).map (· + 2)).length = 2), .true),
      (← `((List.replicate 4 true).length = 4), .true),
      (← `((List.replicate 0 42).length = 1), .false),
      (← `((List.replicate 4 7).toArray[2]! = 7), .true),
      (← `((let n := 2; (List.replicate (n+1) n).length) = 3), .true),
      (← `(((List.replicate 3 [1, 2]).toArray.getD 0 []).length = 2), .true),
      (← `(((List.replicate 2 #[10, 11]).toArray.getD 0 #[]).size = 2), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless p.val.decls.any (fun d => d.name == ``List.length || d.name == ``List.replicate) do
      throwError "missing list primitive for {e}"
    let answer := evaluate env e
    unless answer == expected do
      logError "got {answer} for {e}, expected {expected}"

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(((List.reverseAux [1, 2] [3]).reverse.getD 2 0) = 2), LBool.true),
      (← `(((List.reverseAux [1, 2] [3]).reverse.getD 1 0) = 2), .false),
      (← `([1, 2, 3].reverse.getD 0 0 = 3), LBool.true),
      (← `((List.reverseAux [1, 2, 3] [5, 6]).getD 3 0 = 5), .true),
      (← `((List.reverseAux ([] : List Nat) [4, 6]).length = 0), .false),
      (← `(((List.range 128).reverse.drop 64).getD 6 0 = 57), .true),
      (← `((List.reverseAux (List.range 3) [9, 8]).getD 4 0 = 9), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless p.val.decls.any (fun d => d.name == ``List.reverseAux && d.op matches .prim ..) do
      throwError "missing reverse primitive for {e}"
    unless evaluate env e == expected do
      throwError "incorrect reversal for {e}"

end Lean.Kernel.VM.Core
