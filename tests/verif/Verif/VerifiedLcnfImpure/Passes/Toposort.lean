/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

public import Verif.VerifiedLcnfImpure.Base.PassManager
public import Lean.Compiler.InitAttr
import all Lean.Compiler.LCNF.Basic

/-!
This module "topologically sorts" an SCC of decls (an SCC of decls in the pipeline may in fact
contain more than one SCC at the moment). This is relevant because EmitC relies on the invariant
that the constants (and in particular also the closed terms) occur in a reverse topologically sorted
order for emitting them.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

structure TopoCtx (pu : Purity) where
  declsMap : Std.HashMap Name (Decl pu)

structure TopoState (pu : Purity) where
  seen : Std.HashSet Name
  order : Array (Decl pu)

abbrev ToposortM pu := ReaderT (TopoCtx pu) <| StateT (TopoState pu) CompilerM

def toposort (decls : Array (Decl pu)) (fuel : Nat := decls.size) : CompilerM (Array (Decl pu)) := do
  let declsMap := .ofArray <| decls.map fun d => (d.name, d)
  let (_, s) ← go decls fuel |>.run { declsMap } |>.run {
    seen := .emptyWithCapacity decls.size,
    order := .emptyWithCapacity decls.size
  }
  return s.order
where
  go (decls : Array (Decl pu)) (fuel : Nat) : ToposortM pu Unit := do
    decls.forM (process · fuel)

  process (decl : Decl pu) (fuel : Nat) : ToposortM pu Unit := do
    if (← get).seen.contains decl.name then
      return ()

    let fuel + 1 := fuel | throwError "`toposort` ran out of fuel"
    let env ← getEnv
    modify fun s => { s with seen := s.seen.insert decl.name }
    decl.value.forCodeM (·.forM (visitConsts · fuel))
    if let some initializer := getBuiltinInitFnNameFor? env decl.name <|> getInitFnNameFor? env decl.name then
      visitConst initializer fuel
    modify fun s => { s with order := s.order.push decl }
  termination_by (fuel, 0)

  visitConsts (code : Code pu) (fuel : Nat) : ToposortM pu Unit := do
    match code with
    | .letValues _ declName .. => visitConst declName fuel
    | .let decl _ =>
      match decl.value with
      | .const declName .. | .fap declName .. | .pap declName .. =>
        visitConst declName fuel
      | _ => return ()
    | _ => return ()
  termination_by (fuel, 2)

  visitConst (declName : Name) (fuel : Nat) : ToposortM pu Unit := do
    if let some d := (← read).declsMap[declName]? then
      process d fuel
  termination_by (fuel, 1)

public def toposortDecls (decls : Array (Decl pu)) : CompilerM (Array (Decl pu)) := do
  toposort decls

public def toposortPass : Pass where
  phase := .impure
  name := `toposort
  run := toposortDecls

end Lean.Compiler.LCNF
