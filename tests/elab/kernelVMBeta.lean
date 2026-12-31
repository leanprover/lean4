module

meta import Lean
meta import all Lean.Kernel.VM.Core.Beta
meta import all Lean.Kernel.VM.Refinement.Substitution

/-! Test simultaneous substitution, including open operands and residual arguments. -/

namespace Lean.Kernel.VM.Core
open Lean

run_cmd do
  let lam (b : Expr) := Expr.lam `x (mkConst ``Nat) b .default
  let v := Expr.bvar
  let app := Expr.app
  let num := mkRawNatLit
  let e := app (lam (v 0)) (num 2)
  unless Refinement.Inline.scan 0 0 e == 0 && Refinement.Inline.scan 0 4 e == 0 &&
      Refinement.Inline.scan 0 5 e == 1 && Refinement.Inline.scan 0 5 (lam (v 1)) == 0 do
    throwError "incorrect budget or depth for the closed expression check"
  let check (closed : Bool) (f : Expr) (xs : List Expr) (want : Expr) := do
    let got := if closed then (instantiate f xs).map Expansion.expr else (beta f xs).map Expansion.expr
    unless got == some want do throwError "expected {want}, got {got}"
  check true (lam (lam (v 1))) [v 2] (lam (v 3))
  check true (lam (lam (app (v 1) (v 0)))) [v 1, v 0] (app (v 1) (v 0))
  check true (lam (lam (v 1))) [lam (v 0), num 1, num 2] (num 2)
  check false (lam (lam (app (v 2) (v 0)))) [v 2, v 3] (app (v 0) (v 3))
  check false (lam (lam (v 0))) [num 3, mkConst ``Nat.succ, v 1] (app (mkConst ``Nat.succ) (v 1))
  unless (instantiate (lam (v 1)) [num 0]).isNone do throwError "accepted an open definition"
  check true (lam (v 0)) [lam (v 1), v 1] (v 0)
  check false (lam (lam (v 2))) [v 0] (lam (v 1))
  let succ := mkConst ``Nat.succ
  let closed := app succ (num 3)
  unless Refinement.Inline.scan 0 1 closed == 0 && Refinement.Inline.scan 0 3 closed == 0 &&
      Refinement.Inline.scan 0 4 closed == 1 && Refinement.Inline.scan 0 4 (app succ (v 0)) == 0 do
    throwError "incorrect budget for constant-headed applications"
  let spine := (List.range 4096).foldl (fun f _ => app f (v 0)) succ
  let nested := (List.range 4096).foldl (fun x _ => app succ x) (v 0)
  unless Refinement.Inline.scan 0 8195 (lam spine) == 1 &&
      Refinement.Inline.scan 0 8194 (lam spine) == 0 &&
      Refinement.Inline.scan 0 8195 (lam nested) == 1 &&
      Refinement.Inline.scan 0 8194 (lam nested) == 0 &&
      Refinement.Inline.scan 0 8200 (lam (app spine (v 1))) == 0 &&
      Refinement.Inline.scan 0 8200 (lam (app (v 1) spine)) == 0 do
    throwError "incorrect budget or variable check on an application spine"
  check true (lam (lam (v 1))) [succ] (lam succ)
  check true (lam (lam (v 1))) [num 4] (lam (num 4))
  check true (lam (app succ (v 0))) [num 12] (app succ (num 12))
  check true (lam (lam (app (app (v 1) (v 0)) (v 1)))) [v 2] (lam (app (app (v 3) (v 0)) (v 3)))
  let typed := Expr.lam `x (app succ (v 0)) (v 0) .default
  check true (lam typed) [num 3] (.lam `x (app succ (num 3)) (v 0) .default)
  let segment := lam (app succ (v 0))
  check true (lam (app (v 0) segment)) [v 1] (app (v 1) segment)
  let shared (i : Nat) := (List.range 12).foldl (fun x _ => app x x) (v i)
  let x := shared 1
  check true (lam (lam (app x (lam x)))) [v 2, v 4] (app (shared 2) (lam (shared 5)))
  let arity := 256
  let args := (List.range arity).map num
  let split := site (mkAppN (v 1) args.toArray) [v 0]
  unless split.fn == v 1 && split.args == args ++ [v 0] do
    throwError "incorrect application spine"
  let body := (List.range arity).foldl (fun body _ => lam body) (app (v (arity-1)) (v 0))
  check true body ((List.range arity).map num) (app (num 0) (num (arity-1)))

end Lean.Kernel.VM.Core
