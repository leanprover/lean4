module
import Lean

/-! Check that kernel caches distinguish live binders, their types and their local definitions. -/

open Lean

axiom fromFin : Fin 54795 → Nat

run_meta do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let x := mkBVar 0
  let y := mkBVar 1
  let eq := mkApp (mkConst ``Eq [1]) nat
  let refl := mkApp (mkConst ``Eq.refl [1]) nat
  let check (type value : Expr) := env.addDeclCore 0 0 (.defnDecl {
    name := `testSharing, levelParams := [], type, value, hints := .opaque, safety := .safe }) none
  -- Equal domains cannot identify two simultaneously live variables.
  let pi2 := fun e => mkForall `x .default nat (mkForall `y .default nat e)
  let lam2 := fun e => mkLambda `a .default nat (mkLambda `b .default nat e)
  let proof := lam2 (mkApp refl y)
  discard <| ofExceptKernelException (check (pi2 (mkApp2 eq y y)) proof)
  let .error (.declTypeMismatch ..) := check (pi2 (mkApp2 eq y x)) proof
    | throwError "confused the two Nat binders"
  -- The literals collide in the expression hash. Only the first application is well typed.
  let fin := fun n => mkApp (mkConst ``Fin) (mkRawNatLit n)
  let fn := fun d => mkForall `x .default d nat
  let val := fun d => mkLambda `x .default d (mkApp (mkConst ``fromFin) x)
  let siblings := mkLet `f (fn (fin 54795)) (val (fin 54795)) (val (fin 229944))
  let .error (.appTypeMismatch ..) := check (fn (fin 229944)) siblings
    | throwError "reused an application checked at a different domain"
  -- An error under a reused binder must refer to the current local declaration.
  let bad := mkLambda `current .implicit nat (mkApp (mkConst ``Bool.not) x)
  let .error (.appTypeMismatch _ lctx app ..) := check (fn nat) bad
    | throwError "expected an application type mismatch"
  let localDecl := lctx.getFVar! app.appArg!
  unless localDecl.userName == `current && localDecl.binderInfo == .implicit do
    throwError "reported the binder from the declaration type"
  -- An unrelated binder can intervene, but the type of h still depends on the chosen Nat.
  let inner := mkLambda `h .default (mkApp2 eq y y) x
  let underBool := mkLambda `n .default nat (mkLambda `b .default (mkConst ``Bool) inner)
  let result := mkForall `h .default (mkApp2 eq y y) (mkApp2 eq (mkBVar 2) (mkBVar 2))
  let ty := mkForall `n .default nat (mkForall `b .default (mkConst ``Bool) result)
  discard <| ofExceptKernelException (check ty underBool)
  -- The second body cannot use the value or transparency of the first local definition.
  let assertion := mkApp (mkLambda `h .default (mkApp2 eq x zero) zero) (mkApp refl zero)
  let block := fun v nondep => mkLet `x nat v assertion nondep
  for bad in [block (mkRawNatLit 1) false, block zero true] do
    let .error (.appTypeMismatch ..) := check nat (mkLet `ok nat (block zero false) bad)
      | throwError "reused a result across incompatible local definitions"

run_meta do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let bool := mkConst ``Bool
  let mkDef (safety : DefinitionSafety) (name : Name) (domain : Expr) : DefinitionVal :=
    { name, levelParams := [], hints := .opaque, safety,
      type := mkForall `x .default domain nat
      value := mkLambda `x .default domain (mkApp (mkConst ``Nat.succ) (mkBVar 0)) }
  for safety in [DefinitionSafety.partial, .unsafe] do
    let first := mkDef safety `f nat
    let second := mkDef safety `g nat
    discard <| ofExceptKernelException (env.addDeclCore 0 0 (.mutualDefnDecl [first, second]) none)
    let bad := mkDef safety `g bool
    let .error (.appTypeMismatch ..) := env.addDeclCore 0 0 (.mutualDefnDecl [first, bad]) none
      | throwError "reused a checked body at a different domain in a mutual block"
