module
meta import Lean.Expr

/-!
Check that `Expr.hasAnyFVar` and `Expr.hasAnyMVar` respect sharing on unsuccessful searches
and find variables in every expression position.
-/

open Lean

private meta def shared (e : Expr) : Expr := Id.run do
  let mut e := e
  for _ in [:16] do
    e := mkApp2 (mkConst ``Nat.add) e e
  return e

private meta def checkShared (e : Expr) : IO Unit := do
  unless e.containsFVar ⟨`x⟩ && e.containsMVar ⟨`m⟩ do
    throw <| IO.userError "missing variable"
  -- Allocate in each predicate so that visiting the leaf 2^16 times exceeds the budget.
  let start ← IO.getNumHeartbeats
  if e.hasAnyFVar (fun x => x.name.appendAfter "!" == `missing) then
    throw <| IO.userError "unexpected free variable"
  if e.hasAnyMVar (fun m => m.name.appendAfter "!" == `missing) then
    throw <| IO.userError "unexpected metavariable"
  if (← IO.getNumHeartbeats) - start > 10000 then
    throw <| IO.userError "repeated traversal of shared subterms"

#eval checkShared (shared (mkApp (mkFVar ⟨`x⟩) (mkMVar ⟨`m⟩)))

#eval show IO Unit from do
  let v := mkApp (mkFVar ⟨`x⟩) (mkMVar ⟨`m⟩)
  let c := mkSort (.mvar ⟨`u⟩)
  if c.hasAnyMVar (fun _ => true) then
    throw <| IO.userError "unexpected universe metavariable"
  let app := mkApp v c
  unless v.occurs app && (app.findExt? fun e => if e == v then .found else .visit).isNone do
    throw <| IO.userError "only find? should visit partial applications"
  for v in [v, shared v] do
    for e in [mkApp v c, mkApp c v, mkLambda `a .default v c, mkLambda `a .default c v,
              mkForall `a .default v c, mkForall `a .default c v,
              mkLet `a v c c, mkLet `a c v c, mkLet `a c c v, mkMData {} v, mkProj `S 0 v] do
      unless e.containsFVar ⟨`x⟩ && e.containsMVar ⟨`m⟩ do
        throw <| IO.userError "missing variable"
    let e := mkApp v (mkApp (mkFVar ⟨`y⟩) (mkMVar ⟨`n⟩))
    unless e.containsFVar ⟨`y⟩ && e.containsMVar ⟨`n⟩ do
      throw <| IO.userError "missing second variable"
    unless e.hasAnyFVar (fun x => x == ⟨`x⟩ || panic! "searched past x") &&
        e.hasAnyMVar (fun m => m == ⟨`m⟩ || panic! "searched past m") do
      throw <| IO.userError "missing first variable"
