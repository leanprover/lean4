module
meta import Lean.Meta.ExprDefEq

/-!
Check the quick metavariable assignment test on shallow expressions, deeply nested applications
and shared subterms. A negative result asks the full assignment check to handle the expression.
Also check that a metavariable cannot occur in the type of its own assignment (#4405).
-/

open Lean Meta

#eval show IO Unit from do
  let nat := mkConst `Nat
  let x := mkFVar ⟨`x⟩
  let y := mkFVar ⟨`y⟩
  let z := mkFVar ⟨`z⟩
  let h := mkFVar ⟨`h⟩
  let m := mkMVar ⟨`allowed⟩
  let ctx := ({} : LocalContext).mkLocalDecl ⟨`x⟩ `x nat
  let locals := (ctx.mkLocalDecl ⟨`y⟩ `y nat).mkLetDecl ⟨`z⟩ `z nat (mkNatLit 0)
  let locals := (locals.mkLetDecl ⟨`h⟩ `h nat (mkNatLit 0) (nondep := true)).mkLocalDecl ⟨`w⟩ `w nat
  let mut mctx : MetavarContext := {}
  for n in #[`allowed, `assigned, `other, `delay, `self] do
    mctx := mctx.addExprMVarDecl ⟨n⟩ n (if n == `other then locals else ctx) #[] nat
  mctx := { mctx with
    eAssignment := mctx.eAssignment.insert ⟨`assigned⟩ nat
    dAssignment := mctx.dAssignment.insert ⟨`delay⟩ ⟨#[], ⟨`assigned⟩⟩ }
  let some decl := mctx.findDecl? ⟨`self⟩ | throw (IO.userError "missing declaration")
  let check := fun hasLocals => CheckAssignmentQuick.check hasLocals mctx locals decl ⟨`self⟩ #[y, z, h]
  let cases := #[(nat, true), (x, true), (y, true), (z, false), (h, true), (m, true),
    (mkApp m (mkApp x y), true), (mkApp x (mkFVar ⟨`w⟩), false), (mkMVar ⟨`self⟩, false),
    (mkMVar ⟨`other⟩, false), (mkMVar ⟨`assigned⟩, false), (mkMVar ⟨`missing⟩, false),
    (mkMVar ⟨`delay⟩, false)]
  for (t, ok) in cases do
    for e in #[t, mkApp t nat, mkApp nat t, mkProj `Prod 0 t, mkMData {} t,
        mkLambda `a .default t x, mkLambda `a .default nat t, mkForall `a .default t x,
        mkForall `a .default nat t, mkLet `a t x y, mkLet `a nat t y, mkLet `a nat x t,
        (3 : Nat).iterate (mkApp x) t, (4 : Nat).iterate (mkApp x) t,
        (32 : Nat).iterate (fun a => mkApp a a) t, (128 : Nat).iterate (mkApp x) t] do
      unless check false e == ok && check true e == (ok && !e.hasExprMVar) do
        throw (IO.userError s!"unexpected assignment result for {t}")

  let mut term := x
  for i in [:96] do
    let arg := mkApp (.const (.num `a i) []) m
    term := mkLet `v y (mkApp arg arg) (mkLambda `x .default h term)
  unless check false term && !check true term do throw (IO.userError "shared variables")
  for bad in #[z, mkMVar ⟨`self⟩, mkMVar ⟨`missing⟩] do
    for e in #[mkForall `a .default term bad, mkLet `a bad term term,
        mkLet `a term bad term, mkLet `a term term (mkMData {} (mkProj `Prod 1 bad))] do
      if check false e then throw (IO.userError "accepted an invalid leaf")

run_meta do
  let a ← mkFreshExprMVar (mkConst ``Nat)
  let b ← mkFreshExprMVar (mkApp (mkConst ``Fin) a)
  let val := mkProj ``Fin 0 b
  for v in #[val, (12 : Nat).iterate (mkApp (mkConst ``Nat.succ)) val] do
    unless (← checkAssignment a.mvarId! #[] v).isNone do
      throwError "accepted a cyclic assignment"
  let c ← mkFreshExprMVar (mkConst ``Nat)
  unless (← checkAssignment a.mvarId! #[] c).isSome do
    throwError "rejected an independent metavariable"
