import Lean

/-!
The kernel checks a `have` (a `letE` with `nondep := true`) like the beta-redex
`(fun x : type => body) val`: the body does not see the value.
-/

open Lean Elab Command

/-- `let/have x : Nat := 0; (fun h : x = 0 => h) (Eq.refl 0)`, which needs `x ≡ 0`. -/
def needsValue (nondep : Bool) : Expr :=
  let x := mkBVar 0
  let eqx := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) x (mkNatLit 0)
  let refl0 := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 0)
  .letE `x (mkConst ``Nat) (mkNatLit 0) (mkApp (.lam `h eqx (mkBVar 0) .default) refl0) nondep

def eq00 : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 0)

def addThm (n : Name) (value : Expr) : CommandElabM Unit := liftCoreM do
  addDecl <| .thmDecl { name := n, levelParams := [], type := eq00, value }

run_cmd addThm `viaLet (needsValue false)

/--
error: (kernel) application type mismatch
  (fun h => h) (Eq.refl 0)
argument has type
  0 = 0
but function has type
  x = 0 → x = 0
-/
#guard_msgs in
run_cmd addThm `viaHave (needsValue true)

/-- `have x : Nat := 0; Eq.refl x`, with inferred type `have x : Nat := 0; x = x`. -/
def wellFormedHave : Expr :=
  .letE `x (mkConst ``Nat) (mkNatLit 0) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkBVar 0)) true

run_cmd addThm `haveOk wellFormedHave

/-- info: true -/
#guard_msgs in
#eval return (← getEnv).contains `haveOk

-- The inferred type keeps the `have`, as a `have`.
/--
info: have x := 0;
x = x
---
info: nondep: true
-/
#guard_msgs in
run_meta do
  let .ok ty := Kernel.check (← getEnv) {} wellFormedHave | throwError "check failed"
  let .letE (nondep := nondep) .. := ty | throwError "not a let: {ty}"
  logInfo ty
  logInfo m!"nondep: {nondep}"
