import Lean

/-!
Test the types the kernel infers for projections. The type of a field can mention the universe
parameters, the parameters of the structure and the previous fields. The universe parameters must be
instantiated simultaneously, and must not affect the arguments substituted for the parameters.
-/

open Lean Meta

structure S.{u, v} (α : Type u) (β : α → Type v) where
  a : α
  n : Nat
  b : β a
  c : PProd.{u + 1, v + 1} α (β a)
  h : a = a
  p : PUnit.{v + 1}

structure Fn (α : Type) where
  f : α → α
  g : (x : α) → f x = f x

run_meta do
  -- The universe levels are the parameters of `S` in the opposite order.
  let u := mkLevelParam `u
  let v := mkLevelParam `v
  withLocalDeclD `α (mkSort (.succ v)) fun α =>
  withLocalDeclD `β (mkForall `a .default α (mkSort (.succ u))) fun β => do
    let type := mkApp2 (mkConst ``S [v, u]) α β
    let check (idx : Nat) (expected : Expr → Expr) : MetaM Unit :=
      withLocalDeclD `s type fun s => do
        let e ← mkLambdaFVars #[α, β, s] (mkProj ``S idx s)
        let expected ← mkForallFVars #[α, β, s] (expected s)
        let actual ← ofExceptKernelException <| Kernel.check (← getEnv) {} e
        unless actual == expected do
          throwError "unexpected type for field {idx}{indentExpr actual}\nexpected{indentExpr expected}"
    let a s := mkProj ``S 0 s
    check 0 fun _ => α
    check 1 fun _ => mkConst ``Nat
    check 2 fun s => .app β (a s)
    check 3 fun s => mkApp2 (mkConst ``PProd [.succ v, .succ u]) α (.app β (a s))
    check 4 fun s => mkApp3 (mkConst ``Eq [.succ v]) α (a s) (a s)
    check 5 fun _ => mkConst ``PUnit [.succ u]
    withLocalDeclD `s type fun s => do
      let e ← mkLambdaFVars #[α, β, s] (mkProj ``S 6 s)
      if let .ok _ := Kernel.check (← getEnv) {} e then
        throwError "projection index out of bounds"
  -- The parameters mention the universe parameters that are also in the type of `S`.
  let unit (l : Level) := mkConst ``PUnit [.succ l]
  let α := unit v
  let type := mkApp2 (mkConst ``S [v, u]) α (.lam `a α (unit u) .default)
  let check (idx : Nat) (expected : Expr → Expr) : MetaM Unit :=
    withLocalDeclD `s type fun s => do
      let e ← mkLambdaFVars #[s] (mkProj ``S idx s)
      let expected ← mkForallFVars #[s] (expected s)
      let actual ← ofExceptKernelException <| Kernel.check (← getEnv) {} e
      unless actual == expected do
        throwError "unexpected type for field {idx}{indentExpr actual}\nexpected{indentExpr expected}"
  check 0 fun _ => α
  check 2 fun s => .beta (.lam `a α (unit u) .default) #[mkProj ``S 0 s]
  check 4 fun s => mkApp3 (mkConst ``Eq [.succ v]) α (mkProj ``S 0 s) (mkProj ``S 0 s)
  let nat := mkConst ``Nat
  withLocalDeclD `s (.app (mkConst ``Fn) nat) fun s => do
    let e ← mkLambdaFVars #[s] (mkProj ``Fn 1 s)
    let fx := .app (mkProj ``Fn 0 s) (.bvar 0)
    let expected ← mkForallFVars #[s] <|
      mkForall `x .default nat (mkApp3 (mkConst ``Eq [1]) nat fx fx)
    let actual ← ofExceptKernelException <| Kernel.check (← getEnv) {} e
    unless actual == expected do
      throwError "unexpected type{indentExpr actual}\nexpected{indentExpr expected}"
