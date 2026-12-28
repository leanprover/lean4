module
import Lean

/-! Check lazy delta reduction when one or both application heads have definitions. -/

open Lean

def leftId.{u} (α : Sort u) (x : α) := x
def rightId.{u} (α : Sort u) (x : α) := x
def both (x _y : Nat) := leftId Nat x
def plain := 17
opaque hidden : Nat := 17

run_meta do
  let env ← getEnv
  let lhs := mkConst ``leftId [1]
  let rhs := mkConst ``rightId [1]
  let t := mkRawNatLit 17
  let s := mkRawNatLit 29
  let nat := mkConst ``Nat
  let id17 := mkApp2 lhs nat t
  let id29 := mkApp2 lhs nat s
  let eq (a b : Expr) (expected : Bool) := do
    unless (← ofExceptKernelException (Kernel.isDefEq env {} a b)) == expected do
      throwError "unexpected equality result for {a} and {b}"
  eq lhs rhs true
  eq id17 (mkApp2 rhs nat t) true
  eq id17 id29 false
  eq id17 t true
  eq t id17 true
  eq (mkApp2 (mkConst ``both) t s) id17 true
  eq (mkConst ``plain) t true
  eq (mkConst ``hidden) t false
  for e in [id17, mkApp2 (mkConst ``both) t s, mkConst ``plain] do
    let value ← ofExceptKernelException (Kernel.whnf env {} e)
    unless value == t do throwError "unexpected reduction of {e}"
  for ls in [[], [Level.zero, Level.one]] do
    let e := mkConst ``leftId ls
    if (Kernel.check env {} e).isOk then throwError "accepted wrong universe arity"
    unless (← ofExceptKernelException (Kernel.whnf env {} e)) == e do
      throwError "unfolded a constant with the wrong universe arity"
