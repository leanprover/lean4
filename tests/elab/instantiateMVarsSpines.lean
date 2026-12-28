module
import Lean

/-! Check that instantiation shares closed application prefixes, including below open arguments. -/

open Lean Meta

run_meta do
  let nat := mkConst ``Nat
  let mut headTerm := mkConst `f
  for n in [:4096] do
    headTerm := mkApp headTerm (mkNatLit n)
  let x ← mkFreshExprMVar nat
  let y ← mkFreshExprMVar nat
  let term := mkApp3 headTerm x (mkNatLit 2) y
  unless (unsafe ptrEq term (← instantiateMVars term)) do
    throwError "rebuilt unassigned expression"
  y.mvarId!.assign (mkNatLit 7)
  let last ← instantiateMVars term
  unless (unsafe ptrEq last.appFn! term.appFn!) && last.appArg! == mkNatLit 7 do
    throwError "changed prefix before the last argument"
  x.mvarId!.assign (mkNatLit 5)
  let both ← instantiateMVars term
  unless (unsafe ptrEq both.appFn!.appFn!.appFn! headTerm) &&
      both.appFn!.appFn!.appArg! == mkNatLit 5 && both.appArg! == mkNatLit 7 do
    throwError "incorrect application spine"
  let u ← mkFreshLevelMVar
  let a := mkApp (mkSort u) (mkNatLit 4)
  assignLevelMVar u.mvarId! .zero
  unless (← instantiateMVars a) == mkApp (mkSort .zero) (mkNatLit 4) do
    throwError "missed universe assignment"
  let h ← mkFreshExprMVar (← mkArrow nat nat)
  h.mvarId!.assign (mkLambda `x .default nat (mkBVar 0))
  unless (← instantiateMVars (mkApp h (mkNatLit 8))) == mkNatLit 8 do
    throwError "missed beta reduction"
  let v ← mkFreshLevelMVar
  let arg ← mkFreshExprMVar nat
  let mut fn := mkConst `g [v]
  for n in [:256] do
    fn := mkApp fn (mkNatLit n)
  let openTerm := mkApp fn arg
  let unchanged ← instantiateMVars openTerm
  unless (unsafe ptrEq openTerm unchanged) do throwError "rebuilt a universe-only prefix"
  assignLevelMVar v.mvarId! (.succ .zero)
  arg.mvarId!.assign (mkNatLit 9)
  let reduced ← instantiateMVars openTerm
  unless reduced.getAppFn == mkConst `g [.succ .zero] && reduced.appArg! == mkNatLit 9 &&
      reduced.getAppNumArgs == 257 && !reduced.hasMVar do
    throwError "missed an assignment under a universe-only prefix"
