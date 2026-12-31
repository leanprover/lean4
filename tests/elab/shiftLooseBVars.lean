module
import Lean

/-! Verify lift and lower around binder boundaries, preserving shared nodes and the largest valid index. -/

open Lean

run_meta do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let last := 2^20 - 2
  for d in [0, 1, 2, 11, 2^19] do
    for start in [0, 1, 17, 2^20, 2^64] do
      for depth in [0, 1, 6] do
        let wrap := fun body => Nat.iterate (mkLambda `x .default nat) depth body
        for idx in [0, 1, depth, start + depth - 1, start + depth, start + depth + 1, last - d] do
          if idx + d > last then continue
          let x := mkBVar idx
          let original := wrap (mkApp2 add x x)
          let lifted := original.liftLooseBVars start d
          let newIdx := if idx < start + depth then idx else idx + d
          let y := mkBVar newIdx
          unless lifted == wrap (mkApp2 add y y) do
            throwError "wrong lift {idx} {d} {start} {depth}"
          let unwrapped := Nat.iterate Expr.bindingBody! depth lifted
          unless unsafe ptrEq unwrapped.appFn!.appArg! unwrapped.appArg! do
            throwError "shared variable copied by lift"
          let lowered := lifted.lowerLooseBVars (start + d) d
          unless lowered == original do throwError "wrong lower {idx} {d} {start} {depth}"
          let unwrapped := Nat.iterate Expr.bindingBody! depth lowered
          unless unsafe ptrEq unwrapped.appFn!.appArg! unwrapped.appArg! do
            throwError "shared variable copied by lower"
