import Lean

/-!
Exercises the caches of the kernel type checker beyond their initial size. The first theorem unfolds many
different constants with universe levels, and the terms are large enough for the tables to grow.
The results must be correct before and after the tables grow.
-/

open Lean Meta

def idN.{u} {α : Sort u} (_n : Nat) (a : α) : α := a

/-- `idN 0 (idN 1 (... (idN n e)))` -/
def wrap (n : Nat) (e : Expr) : MetaM Expr :=
  n.foldRevM (init := e) fun i _ e => mkAppM ``idN #[mkNatLit i, e]

run_meta do
  let env ← getEnv
  for n in [1, 31, 32, 33, 300] do
    let a ← wrap n (mkNatLit 7)
    let b ← wrap (n + 1) (mkNatLit 7)
    let c ← wrap n (mkNatLit 8)
    for (x, y, expected) in [(a, b, true), (b, a, true), (a, c, false), (c, a, false), (b, c, false)] do
      let r ← ofExceptKernelException <| Kernel.isDefEq env {} x y
      unless r == expected do
        throwError "unexpected result for {n}: {r}"
    let r ← ofExceptKernelException <| Kernel.whnf env {} a
    unless r == mkNatLit 7 || r == mkRawNatLit 7 do
      throwError "unexpected normal form {r}"
