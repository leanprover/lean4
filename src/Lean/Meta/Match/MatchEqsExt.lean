/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.Match.Basic
public import Lean.Meta.Match.MatcherInfo
import Lean.Meta.Eqns

public section

namespace Lean.Meta.Match

structure MatchEqns where
  eqnNames             : Array Name
deriving Inhabited, Repr

def MatchEqns.size (e : MatchEqns) : Nat :=
  e.eqnNames.size

structure MatchEqnsExtState where
  map : PHashMap Name MatchEqns := {}
  eqns : PHashSet Name := {}
  /-- The parameter structure of the alternatives of each splitter, see `AltParamInfo`. -/
  splitterAltInfos : PHashMap Name (Array AltParamInfo) := {}
  deriving Inhabited

/- We generate the equations and splitter on demand, and do not save them on .olean files. -/
builtin_initialize matchEqnsExt : EnvExtension MatchEqnsExtState ←
  -- Using `local` allows us to use the extension in `realizeConst` without specifying `replay?`.
  -- The resulting state can still be accessed on the generated declarations using `.asyncEnv`;
  -- see below.
  registerEnvExtension (pure {}) (asyncMode := .local) (logWrites := true)

def registerMatchEqns (matchDeclName : Name) (matchEqns : MatchEqns) : CoreM Unit := do
  -- unlogged: as for `registerEqnThms`
  modifyEnv fun env => matchEqnsExt.modifyState (log := .unlogged) env fun { map, eqns, splitterAltInfos } => {
    splitterAltInfos
    eqns := matchEqns.eqnNames.foldl (init := eqns) fun eqns eqn => eqns.insert eqn
    -- Write-once, as for `MapDeclarationExtension.insert`. Re-registration with the same equations
    -- is idempotent.
    map :=
      have : Inhabited _ := ⟨map⟩
      match map.find? matchDeclName with
      | some prev =>
        if prev.eqnNames != matchEqns.eqnNames then
          panic! s!"match equations for `{matchDeclName}` are already registered"
        else
          map
      | none => map.insert matchDeclName matchEqns
  }

def registerSplitter (splitterName : Name) (altInfos : Array AltParamInfo) : CoreM Unit :=
  -- unlogged: as for `registerMatchEqns`
  modifyEnv fun env => matchEqnsExt.modifyState (log := .unlogged) env fun s =>
    { s with splitterAltInfos := s.splitterAltInfos.insert splitterName altInfos }

/-
Forward definition of `getEquationsForImpl`.
We want to use `getEquationsFor` in the simplifier,
getEquationsFor` depends on `mkEquationsFor` which uses the simplifier.
-/
@[extern "lean_get_match_equations_for"]
opaque getEquationsFor (matchDeclName : Name) : MetaM MatchEqns

/-
Forward definition of `genMatchCongrEqnImpl`.
-/
@[extern "lean_get_congr_match_equation_for"]
opaque genMatchCongrEqn (matchDeclName : Name) (altIdx : Nat) : MetaM Name

/-
Forward definition of `genMatchCongrEqnsImpl`.
-/
@[extern "lean_get_congr_match_equations_for"]
opaque genMatchCongrEqns (matchDeclName : Name) : MetaM (Array Name)

/-
Forward definition of `getSplitterForImpl`.
-/
@[extern "lean_get_match_splitter_for"]
opaque getSplitterFor (matchDeclName : Name) (prop : Bool) : MetaM Name

/-- A splitter constant, see `getSplitter`. -/
structure Splitter where
  name      : Name
  levels    : List Level
  uElimPos? : Option Nat
  /-- The parameter structure of the alternatives of the splitter, see `AltParamInfo`. -/
  altInfos  : Array AltParamInfo

/--
Returns the splitter to use instead of the matcher `matchDeclName` with universe levels `us`,
where the elimination universe (if any) is already set to the universe of the motive. This is
the splitter theorem if it eliminates into `Prop`, and the splitter definition (`psplitter`)
otherwise. The parameters, motive and discriminants of the splitter are those of the matcher.
-/
def getSplitter (matchDeclName : Name) (us : List Level) : MetaM Splitter := do
  let some info ← getMatcherInfo? matchDeclName
    | throwError "`{matchDeclName}` is not a matcher function"
  let (prop, levels, uElimPos?) ← match info.uElimPos? with
    | none => pure (true, us, none)
    | some pos =>
      if (← instantiateLevelMVars us[pos]!).normalize.isZero then
        pure (true, us.eraseIdx pos, none)
      else
        pure (false, us, some pos)
  let name ← getSplitterFor matchDeclName prop
  let some altInfos := (matchEqnsExt.getState (asyncMode := .async .asyncEnv) (asyncDecl := name)
      (← getEnv)).splitterAltInfos.find? name
    | throwError "failed to retrieve the splitter of `{matchDeclName}` after realization"
  return { name, levels, uElimPos?, altInfos }

/--
Returns `true` if `declName` is the name of a `match` equational theorem.
-/
def isMatchEqnTheorem (env : Environment) (declName : Name) : Bool := Id.run do
  -- avoid blocking on async decls whose names look nothing like matchers
  let .str _ s := declName.eraseMacroScopes | return false
  if !isEqnLikeSuffix s then
    return false
  (matchEqnsExt.getState (asyncMode := .async .asyncEnv) (asyncDecl := declName) env).eqns.contains declName

end Lean.Meta.Match
