module
import Lean.Expr

/-!
Check that an application head and its fields survive the original expression when they escape.
Include the case where the head is the expression itself.
-/
open Lean

@[noinline] def hasName (e : @& Expr) (n : @& Name) : Bool :=
  match e.getAppFn with
  | .const c _ => c == n
  | _ => false

@[noinline] def keepHead (e : @& Expr) : Expr :=
  e.getAppFn

@[noinline] def takeName (e : @& Expr) : Name :=
  match e.getAppFn with
  | .const c _ => c
  | _ => .anonymous

@[noinline] def keepBoth (e : Expr) : Expr × Expr :=
  (e.getAppFn, e)

@[noinline] def readTagged (e : @& Expr) : Expr × Name :=
  let h := e.consumeMData.getAppFn
  (h, h.constName!)

@[noinline] def getNames (xs : Array Expr) : Array Name := Id.run do
  let mut ns := #[]
  for e in xs do
    if e.getAppFn.isConst then
      ns := ns.push (takeName e)
  return ns

@[noinline] def mkTestExpr (i : Nat) : Expr := Id.run do
  let mut e := mkConst (.num `dyn i)
  for k in [:i % 13] do
    e := mkApp e (mkBVar k)
  return e

public def main : IO Unit := do
  let mut es := #[]
  for i in [:512] do
    let n := Name.num `dyn i
    unless hasName (mkTestExpr i) n && takeName (mkTestExpr i) == n do
      throw (IO.userError "wrong head name")
    let (f, e) := keepBoth (mkTestExpr i)
    unless f == mkConst n && f == e.getAppFn && keepHead (mkTestExpr i) == f do
      throw (IO.userError "wrong head")
    let (g, k) := readTagged (.mdata {} (.mdata {} (mkTestExpr i)))
    unless g == f && k == n do
      throw (IO.userError "wrong head under metadata")
    es := es.push (mkTestExpr i)
  let ns := getNames (es.push (mkApp (mkBVar 0) (mkBVar 1)))
  unless ns == (Array.range 512).map (Name.num `dyn) do
    throw (IO.userError "wrong names")
