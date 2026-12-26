module
import Lean

/-!
Check the quick metavariable assignment test on shallow expressions, deeply nested applications
and shared subterms. A negative result asks the full assignment check to handle the expression.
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
        (32 : Nat).iterate (fun a => mkApp a a) t, (128 : Nat).iterate (mkApp x) t] do
      unless check false e == ok && check true e == (ok && !e.hasExprMVar) do
        throw (IO.userError s!"unexpected assignment result for {t}")
