module
import Lean

/-! Test kernel checking of dependent application spines, including errors at intermediate arguments. -/

open Lean

axiom dep (α β : Type) (x : α) (y : β) (h : x = x) : α

def Tail (α : Type) (x : α) := (y : α) → x = y → α
axiom delayed (α : Type) (x : α) : Tail α x

run_meta do
  let env ← getEnv
  let check (e expected : Expr) := do
    let actual ← ofExceptKernelException (Kernel.check env {} e)
    unless actual == expected do
      throwError "unexpected type for {e}, got {actual}, expected {expected}"
  let nat := mkConst ``Nat
  let bool := mkConst ``Bool
  let zero := mkRawNatLit 0
  let one := mkRawNatLit 1
  let t := mkConst ``Bool.true
  let eq := mkApp (mkConst ``Eq [1]) nat
  let refl := mkApp2 (mkConst ``Eq.refl [1]) nat zero
  let eq00 := mkApp2 eq zero zero
  let f := mkApp3 (mkConst ``dep) nat bool zero
  let last := mkForall `h .default eq00 nat
  check f (mkForall `y .default bool last)
  check (mkApp2 f t refl) nat
  let eager := mkApp2 (mkConst ``eagerReduce [0]) eq00 refl
  check (mkApp2 f t eager) nat
  -- Both branches use the same partially applied function.
  check (mkApp2 eq (mkApp2 f t refl) (mkApp2 f (mkConst ``Bool.false) refl)) (mkSort 0)
  -- The unused fourth argument still needs checking. Report just the failing prefix.
  match Kernel.check env {} (mkApp5 (mkConst ``dep) nat bool zero one refl) with
  | .error (.appTypeMismatch _ _ app ft atype) =>
    unless app == mkApp f one && ft == mkForall `y .default bool last && atype == nat do
      throwError "wrong application mismatch at {app} with types {ft} and {atype}"
  | _ => throwError "expected a mismatch at the fourth argument"
  let g := mkApp2 (mkConst ``delayed) nat zero
  check g (mkApp2 (mkConst ``Tail) nat zero)
  check (mkApp g zero) last
  check (mkApp4 (mkConst ``delayed) nat zero zero refl) nat
  match Kernel.check env {} (mkApp4 (mkConst ``delayed) nat zero one refl) with
  | .error (.appTypeMismatch _ _ app ft atype) =>
    unless app == mkApp2 g one refl && ft == mkForall `h .default (mkApp2 eq zero one) nat &&
        atype == eq00 do
      throwError "wrong mismatch after reduction at {app} with types {ft} and {atype}"
  | _ => throwError "expected a mismatch after reducing the function type"
  match Kernel.check env {} (mkApp4 g zero refl one zero) with
  | .error (.funExpected _ _ app) =>
    unless app == mkApp3 g zero refl one do throwError "wrong prefix {app}"
  | _ => throwError "expected an error at the first extra argument"
  -- Substitution itself can expose the next two binders.
  let add := mkConst ``Nat.add
  let addType ← ofExceptKernelException (Kernel.check env {} add)
  check (mkApp4 (mkConst ``id [1]) addType add zero one) nat

opaque indexed (n : Nat) (h : n = n) (m : Nat) : Nat
axiom selfEq (n : Nat) : n = n

run_meta do
  let env ← getEnv
  let zero := mkRawNatLit 0
  let one := mkRawNatLit 1
  let z := mkApp2 (mkConst ``Nat.add) zero zero
  let f := mkApp3 (mkConst ``indexed)
  let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) zero
  let h' := mkApp (mkConst ``selfEq) z
  let check (a b : Expr) (expected : Bool) := do
    let actual ← ofExceptKernelException (Kernel.isDefEq env {} a b)
    unless actual == expected do
      throwError "unexpected kernel comparison result for {a} and {b}"
  check (f zero h zero) (f z h' zero) true
  check (f zero h zero) (f z h' one) false
  check (f zero h zero) (f one (mkApp (mkConst ``selfEq) one) zero) false
  check h (mkApp (mkConst ``selfEq) one) false

def parity (_ : Nat) (m : Nat) := m % 2
def countDown (n : Nat) : Nat := Nat.rec 0 (fun _ r => r) n

run_elab do
  let type ← Elab.Term.elabTermAndSynthesize (← `(parity (countDown 10000) 0 = parity 0 2)) none
  let value ← Meta.mkEqRefl type.appArg!
  let decl := Declaration.thmDecl { name := `discardedArgument, levelParams := [], type, value }
  discard <| ofExceptKernelException ((← getEnv).toKernelEnv.addDeclCore 10000 0 decl none)

-- A long flat application should not consume one kernel recursion level per argument.
run_meta do
  let nat := mkConst ``Nat
  let mut f := mkBVar 0
  for _ in [:256] do
    f := mkLambda `x .default nat f
  let value := mkAppN f (Array.replicate 256 (mkRawNatLit 0))
  let decl := Declaration.defnDecl {
    name := `flatApp, levelParams := [], type := nat, value, hints := .opaque, safety := .safe }
  discard <| ofExceptKernelException ((← getEnv).toKernelEnv.addDeclCore 0 4 decl none)
