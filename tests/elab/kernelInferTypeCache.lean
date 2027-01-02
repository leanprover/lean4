module
import Lean

/-!
Test kernel type cache lookups on separately instantiated sums (#17621), colliding
expressions, and terms that have only been inferred.
-/

open Lean Meta

private def eraseNat (_ : Nat) : Nat := 0

private def costs (n : Nat) : MetaM (Nat × Nat) := do
  let env ← getEnv
  let nat := mkConst ``Nat
  let sum (x : Expr) := Id.run do
    let term := mkApp (mkConst ``eraseNat) x
    let mut e := mkRawNatLit 0
    for _ in [:n] do
      e := mkApp2 (mkConst ``Nat.add) e term
    return e
  -- Checking the proof against the expected type opens the binder again,
  -- so inference sees fresh copies of the checked prefixes.
  let lhs := sum (mkBVar 0)
  let rhs := sum (mkRawNatLit 0)
  let fn := mkLambda `a .default nat
  let eq := mkApp3 (mkConst ``Eq [1]) nat lhs rhs
  let refl := mkApp2 (mkConst ``Eq.refl [1]) nat lhs
  let e := mkLet `h (mkForall `a .default nat eq) (fn refl) (mkRawNatLit 0)
  let start ← IO.getNumHeartbeats
  discard <| ofExceptKernelException (Kernel.check env {} e)
  let checked := (← IO.getNumHeartbeats) - start
  -- Comparing the same function to two different functions opens its binder
  -- twice with only the inference cache populated.
  let arrow := mkForall `a .default nat nat
  let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) arrow arrow
  let left := pair (fn lhs) (fn lhs)
  let right := pair (fn rhs) (fn (sum (mkRawNatLit 1)))
  let start ← IO.getNumHeartbeats
  unless ← ofExceptKernelException (Kernel.isDefEq env {} left right) do
    throwError "expected definitionally equal pairs"
  return (checked, (← IO.getNumHeartbeats) - start)

run_meta do
  -- Measure growth once both sums exceed the cache comparison budget.
  let (check₁, infer₁) ← costs 2048
  let (check₂, infer₂) ← costs 4096
  unless check₂ ≤ 3 * check₁ do
    throwError "doubling the sum used {check₂} heartbeats after {check₁} during checking"
  unless infer₂ ≤ 3 * infer₁ do
    throwError "doubling the sum used {infer₂} heartbeats after {infer₁} during inference"

run_meta do
  let env ← getEnv
  let nat := mkConst ``Nat
  let eq := mkApp (mkConst ``Eq [1]) nat
  let refl := mkApp2 (mkConst ``Eq.refl [1]) nat
  -- The colliding literals differ either immediately or beyond the comparison budget.
  for depth in [0, 2048] do
    let wrap := Nat.iterate (mkApp (mkConst ``Nat.succ)) depth
    let x := wrap (mkRawNatLit 54795)
    let y := wrap (mkRawNatLit 229944)
    unless hash (refl x) == hash (refl y) do
      throwError "expected a hash collision"
    if ← ofExceptKernelException (Kernel.isDefEq env {} (refl x) (refl y)) then
      throwError "confused proofs of different propositions"
    -- Grow the table between looking up the colliding proofs.
    let fill := Nat.iterate (mkApp (mkConst ``Nat.succ)) 512 (mkRawNatLit 0)
    let bind (body : Expr) :=
      mkLet `h (mkApp2 eq x x) (refl x) (mkLet `z nat fill body)
    let ty ← ofExceptKernelException (Kernel.check env {} (bind (refl y)))
    unless ty == mkApp2 eq y y do
      throwError "reused the type of a different proof"
    let bad := bind (mkLet `h' (mkApp2 eq x x) (refl y) (mkRawNatLit 0))
    let .error (.letTypeMismatch ..) := Kernel.check env {} bad
      | throwError "accepted a proof of the wrong equality"

private opaque f : Nat → Nat → Nat
private opaque h : (Nat → Nat) → Nat → Nat

private def checkCost (e : Expr) : MetaM Nat := do
  let start ← IO.getNumHeartbeats
  discard <| ofExceptKernelException (Kernel.check (← getEnv) {} e)
  return (← IO.getNumHeartbeats) - start

/-- `h (fun x => f 0 body) (h (fun x => f 1 body) …)` with `n` functions. -/
private def copies (n : Nat) (body : Expr) : Expr := Id.run do
  let mut e := mkRawNatLit 0
  for i in [:n] do
    let fn := mkLambda `x .default (mkConst ``Nat) (mkApp2 (mkConst ``f) (mkRawNatLit i) body)
    e := mkApp2 (mkConst ``h) fn e
  return e

/-- `f x (f x (… body))` with `n` calls of `f`, where `x` is bound variable 0. -/
private def chain (n : Nat) (body : Expr) : Expr :=
  Nat.iterate (mkApp2 (mkConst ``f) (mkBVar 0)) n body

run_meta do
  -- Opening each binder gives a fresh copy of the same body. Only the larger body exceeds the
  -- comparison budget. Its copies must still share one check.
  let small ← checkCost (copies 100 (chain 256 (mkBVar 0)))
  let large ← checkCost (copies 100 (chain 2048 (mkBVar 0)))
  unless large ≤ 16 * small do
    throwError "checking copies used {large} heartbeats after {small}"

run_meta do
  -- Each level of `body` opens the previous level twice with a new variable, so checking it
  -- takes exponential time without structural comparisons. The kernel reaches `body` below a
  -- chain that exceeds the comparison budget.
  let cost (depth : Nat) := do
    let nat := mkConst ``Nat
    let mut body := mkApp2 (mkConst ``f) (mkBVar 0) (mkBVar 1)
    for _ in [:depth] do
      let opened (i : Nat) :=
        let fn := mkLambda `x .default nat (mkApp2 (mkConst ``f) (mkRawNatLit i) body)
        mkApp2 (mkConst ``h) fn (mkBVar 1)
      body := mkApp2 (mkConst ``f) (opened 0) (opened 1)
    checkCost (mkLambda `y .default nat (copies 2 (chain 1700 body)))
  let small ← cost 8
  let large ← cost 16
  unless large ≤ 4 * small do
    throwError "doubling the depth used {large} heartbeats after {small}"

private def ignoreNat (α : Type) (_ : Nat) : Type := α

run_meta do
  -- The type of `c x` is large, so inferring it again for each copy is expensive. The copies
  -- must share it even though the enclosing term exceeds the comparison budget.
  let nat := mkConst ``Nat
  let cost (depth : Nat) := do
    let mut leaves := (Array.range (2 ^ depth)).map fun i =>
      mkApp2 (mkConst ``f) (mkBVar 0) (mkRawNatLit i)
    for _ in [:depth] do
      leaves := (Array.range (leaves.size / 2)).map fun i =>
        mkApp2 (mkConst ``f) leaves[2 * i]! leaves[2 * i + 1]!
    let type := mkForall `x .default nat (mkApp2 (mkConst ``ignoreNat) nat leaves[0]!)
    withLocalDeclD `c type fun c => do
      let big := mkApp2 (mkConst ``f) (chain 400 (mkRawNatLit 0)) (chain 400 (mkRawNatLit 1))
      let e := copies 100 (mkApp2 (mkConst ``f) (mkApp c (mkBVar 0)) big)
      let start ← IO.getNumHeartbeats
      discard <| ofExceptKernelException (Kernel.check (← getEnv) (← getLCtx) e)
      return (← IO.getNumHeartbeats) - start
  let small ← cost 2
  let large ← cost 12
  unless large ≤ 4 * small do
    throwError "enlarging the type used {large} heartbeats after {small}"

run_meta do
  -- The kernel looks up two copies of a large term, first one copy and then the other. Only the
  -- first lookup of the second copy compares the copies.
  let mut terms := #[]
  for i in [:2] do
    terms := terms.push ((chain 2048 (mkRawNatLit 0)).instantiate1 (mkRawNatLit (7 + i / 2)))
  let cost (n : Nat) := do
    let mut e := mkRawNatLit 0
    for i in [:n] do
      let copy := terms[if i + 1 == n then 0 else 1]!
      e := mkApp2 (mkConst ``f) (mkApp2 (mkConst ``f) (mkRawNatLit i) copy) e
    checkCost e
  let small ← cost 10
  let large ← cost 160
  unless large ≤ 4 * small do
    throwError "repeating a copy used {large} heartbeats after {small}"

private def constNat (_ : Nat) : Type := Nat

run_meta do
  -- The supplied context makes the kernel infer the type of this malformed
  -- application while comparing it to Nat, before checking the let body.
  let bad := mkApp (mkConst ``constNat) (mkConst ``Bool.true)
  withLocalDeclD `x bad fun x => do
    let term := mkLet `y (mkConst ``Nat) x bad
    let .error (.appTypeMismatch _ _ app ..) := Kernel.check (← getEnv) (← getLCtx) term
      | throwError "used an inferred type to skip checking"
    unless app == bad do throwError "unexpected application mismatch"
