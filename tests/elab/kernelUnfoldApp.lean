module
import Lean

/-!
Check that the kernel unfolds applications of definitions correctly: the arguments are substituted
for the right binders, the universe levels are instantiated, and the reduction can be interrupted.
-/

open Lean Meta

/-- Checks `lhs = rhs := Eq.refl lhs` at type `α : Sort u` with the kernel. -/
def kernelRfl (env : Kernel.Environment) (u : Level) (α lhs rhs : Expr)
    (levelParams : List Name := []) (maxHeartbeats : USize := 0)
    (safety := DefinitionSafety.safe) : Except Kernel.Exception Kernel.Environment :=
  let type := mkApp3 (mkConst ``Eq [u]) α lhs rhs
  let value := mkApp2 (mkConst ``Eq.refl [u]) α lhs
  if safety == .safe then
    env.addDeclCore maxHeartbeats 0 (.thmDecl { name := `kernelUnfoldAppTest, levelParams, type, value }) none
  else
    env.addDeclCore maxHeartbeats 0 (.defnDecl {
      name := `kernelUnfoldAppTest, levelParams, type, value, hints := .opaque, safety }) none

def sub2 (a b : Nat) : Nat := a - b
def combine4 (a b c d : Nat) : Nat := ((a * 10 + b) * 10 + c) * 10 + d
def partial2 (a b : Nat) : Nat → Nat → Nat := combine4 a b
def notLambda : Nat → Nat → Nat := Nat.sub
def withLet : Nat → Nat := let c := 1; fun n => n - c
def box (n : Nat) : Nat × Nat := (n, 0)
def domOnly.{u} (α : Sort u) (_ : α) (n : Nat) : Nat := n
def polyUnit.{u} : PUnit.{u+1} := PUnit.unit
def bodyLevels.{u} (α : Type u) (a : α) : PUnit.{u+1} × α := (PUnit.unit, a)
def swapLevels.{u, v} (α : Type u) (β : Type v) (a : α) (b : β) : β × α := (b, a)
unsafe def loop (n : Nat) : Nat := loop n

run_meta do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let lit := mkRawNatLit
  let one := Level.one
  let two := mkLevelSucc one
  -- `unbox n := (box n).1` using a raw projection so `whnf_core` with `cheap_proj := true` leaves
  -- the unfolded body stuck while `cheap_proj := false` reduces it.
  let env ← ofExceptKernelException <| env.addDeclCore 0 0 (.defnDecl {
    name := `unbox, levelParams := [], type := mkForall `n .default nat nat
    value := mkLambda `n .default nat (.proj ``Prod 0 (mkApp (mkConst ``box) (mkBVar 0)))
    hints := .regular 2, safety := .safe }) none
  let env ← ofExceptKernelException <| env.addDeclCore 0 0 (.defnDecl {
    name := `unusedLevel, levelParams := [`u], type := nat, value := lit 5
    hints := .regular 1, safety := .safe }) none
  let accept (lhs rhs : Expr) : MetaM Unit := do
    discard <| ofExceptKernelException (kernelRfl env one nat lhs rhs)
  let reject (lhs rhs : Expr) : MetaM Unit := do
    let .error (.declTypeMismatch ..) := kernelRfl env one nat lhs rhs
      | throwError "the kernel accepted{indentExpr lhs}\n=\n{indentExpr rhs}"
  -- The arguments are substituted for the right binders.
  accept (mkApp2 (mkConst ``sub2) (lit 5) (lit 3)) (lit 2)
  accept (mkApp2 (mkConst ``sub2) (lit 3) (lit 5)) (lit 0)
  reject (mkApp2 (mkConst ``sub2) (lit 3) (lit 5)) (lit 2)
  -- More arguments than lambdas, and a value that is not a lambda.
  let appPartial := mkApp4 (mkConst ``partial2) (lit 1) (lit 2) (lit 3) (lit 4)
  accept appPartial (lit 1234)
  reject appPartial (lit 3412)
  reject appPartial (lit 1243)
  reject appPartial (lit 2134)
  accept (mkApp2 (mkConst ``notLambda) (lit 5) (lit 3)) (lit 2)
  reject (mkApp2 (mkConst ``notLambda) (lit 3) (lit 5)) (lit 2)
  accept (mkApp (mkConst ``withLet) (lit 5)) (lit 4)
  reject (mkApp (mkConst ``withLet) (lit 5)) (lit 5)
  -- A `cheap_proj` unfolding must not cache the stuck projection for later `whnf` calls.
  let natNat := mkApp2 (mkConst ``Prod [0, 0]) nat nat
  let mkNatNat := mkApp2 (mkConst ``Prod.mk [0, 0]) nat nat
  let unbox5 := mkApp (mkConst `unbox) (lit 5)
  let cheapThenFull := mkApp2 mkNatNat unbox5 (mkApp2 (mkConst ``Nat.add) (lit 1) unbox5)
  discard <| ofExceptKernelException (kernelRfl env one natNat cheapThenFull (mkApp2 mkNatNat (lit 5) (lit 6)))
  let .error (.declTypeMismatch ..) := kernelRfl env one natNat cheapThenFull (mkApp2 mkNatNat (lit 5) (lit 5))
    | throwError "the kernel accepted a wrong projection result"
  -- Fewer arguments than lambdas.
  let natToNat := mkForall `b .default nat nat
  let sub5 := mkLambda `b .default nat (mkApp2 (mkConst ``Nat.sub) (lit 5) (mkBVar 0))
  let subFrom5 := mkLambda `a .default nat (mkApp2 (mkConst ``Nat.sub) (mkBVar 0) (lit 5))
  discard <| ofExceptKernelException (kernelRfl env one natToNat (mkApp (mkConst ``sub2) (lit 5)) sub5)
  let .error (.declTypeMismatch ..) := kernelRfl env one natToNat (mkApp (mkConst ``sub2) (lit 5)) subFrom5
    | throwError "the kernel substituted the argument for the wrong binder"
  -- Universe level parameters that occur only in the binder domains.
  accept (mkApp3 (mkConst ``domOnly [1]) nat (lit 7) (lit 3)) (lit 3)
  accept (mkApp3 (mkConst ``domOnly [0]) (mkConst ``True) (mkConst ``True.intro) (lit 3)) (lit 3)
  reject (mkApp3 (mkConst ``domOnly [1]) nat (lit 7) (lit 3)) (lit 7)
  -- Bare constants (0 arguments), with used and unused universe level parameters.
  let punit1 := mkConst ``PUnit [1]
  let unit1 := mkConst ``PUnit.unit [1]
  discard <| ofExceptKernelException (kernelRfl env one punit1 (mkConst ``polyUnit [0]) unit1)
  accept (mkConst `unusedLevel [1]) (lit 5)
  reject (mkConst `unusedLevel [1]) (lit 4)
  -- Universe level parameters in the body: repeated and distinct instantiations in one declaration.
  let prodTy := mkApp2 (mkConst ``Prod [0, 0]) punit1 nat
  let pair0 := fun n => mkApp4 (mkConst ``Prod.mk [0, 0]) punit1 nat unit1 (lit n)
  let type := mkSort 1
  let punit2 := mkConst ``PUnit [2]
  let unit2 := mkConst ``PUnit.unit [2]
  let prodTyHi := mkApp2 (mkConst ``Prod [1, 1]) punit2 type
  let prodTy00 := mkApp2 (mkConst ``Prod [0, 0]) prodTy prodTy
  let multiTy := mkApp2 (mkConst ``Prod [0, 1]) prodTy00 prodTyHi
  let multiLhs := mkApp4 (mkConst ``Prod.mk [0, 1]) prodTy00 prodTyHi
    (mkApp4 (mkConst ``Prod.mk [0, 0]) prodTy prodTy
      (mkApp2 (mkConst ``bodyLevels [0]) nat (lit 3))
      (mkApp2 (mkConst ``bodyLevels [0]) nat (lit 4)))
    (mkApp2 (mkConst ``bodyLevels [1]) type nat)
  let multiRhs := mkApp4 (mkConst ``Prod.mk [0, 1]) prodTy00 prodTyHi
    (mkApp4 (mkConst ``Prod.mk [0, 0]) prodTy prodTy (pair0 3) (pair0 4))
    (mkApp4 (mkConst ``Prod.mk [1, 1]) punit2 type unit2 nat)
  discard <| ofExceptKernelException (kernelRfl env two multiTy multiLhs multiRhs)

  -- Full and partial applications of the same polymorphic constant in one declaration must not
  -- collide in `m_unfold` (different numbers of consumed lambdas `m`).
  let funTy := mkForall `a .default nat prodTy
  let arityTy := mkApp2 (mkConst ``Prod [0, 0]) prodTy funTy
  let arityLhs := mkApp4 (mkConst ``Prod.mk [0, 0]) prodTy funTy
    (mkApp2 (mkConst ``bodyLevels [0]) nat (lit 3))
    (mkApp (mkConst ``bodyLevels [0]) nat)
  let arityRhs := mkApp4 (mkConst ``Prod.mk [0, 0]) prodTy funTy
    (pair0 3)
    (mkLambda `a .default nat (mkApp4 (mkConst ``Prod.mk [0, 0]) punit1 nat unit1 (mkBVar 0)))
  discard <| ofExceptKernelException (kernelRfl env one arityTy arityLhs arityRhs)

  -- An argument containing a universe level parameter with the same name as the definition's.
  let prop := mkSort 0
  let uParam := mkLevelParam `u
  let propArg := mkForall `_ .default (mkSort uParam) (mkConst ``True)
  let propArg0 := mkForall `_ .default prop (mkConst ``True)
  let propProdTy := mkApp2 (mkConst ``Prod [0, 0]) punit1 prop
  let propLhs := mkApp2 (mkConst ``bodyLevels [0]) prop propArg
  let propRhs := mkApp4 (mkConst ``Prod.mk [0, 0]) punit1 prop unit1 propArg
  let propBad := mkApp4 (mkConst ``Prod.mk [0, 0]) punit1 prop unit1 propArg0
  discard <| ofExceptKernelException (kernelRfl env one propProdTy propLhs propRhs (levelParams := [`u]))
  let .error (.declTypeMismatch ..) := kernelRfl env one propProdTy propLhs propBad (levelParams := [`u])
    | throwError "the kernel captured a universe level parameter from an argument"

  -- Multiple universe level parameters are not interchangeable.
  let swapped := mkApp4 (mkConst ``swapLevels [1, 0]) type nat nat (lit 3)
  let prodTy2 := mkApp2 (mkConst ``Prod [0, 1]) nat type
  let pair2 := mkApp4 (mkConst ``Prod.mk [0, 1]) nat type (lit 3) nat
  discard <| ofExceptKernelException (kernelRfl env two prodTy2 swapped pair2)
  let pair3 := mkApp4 (mkConst ``Prod.mk [0, 1]) nat type (lit 4) nat
  let .error (.declTypeMismatch ..) := kernelRfl env two prodTy2 swapped pair3
    | throwError "the kernel accepted two different pairs"
  -- Unfolding `loop 0` gives `loop 0` again. The reduction must reach the heartbeat limit.
  let loop0 := mkApp (mkConst ``loop) (lit 0)
  let .error .deterministicTimeout :=
      kernelRfl env one nat (mkApp2 (mkConst ``Nat.add) loop0 (lit 0)) loop0 (maxHeartbeats := 10000) (safety := .unsafe)
    | throwError "the kernel did not reach the heartbeat limit"
