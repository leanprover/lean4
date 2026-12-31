/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import Lean.CoreM
public import Lean.EnvExtension
import Lean.OriginalConstKind

/-!
# Access to private inductive types and constructors

Importing modules see a public inductive type with a private constructor as an axiom, and do not see
private inductive types, see `Declaration.isAbstractInductive`. The code generator still needs to know its representation, as it
inlines code across modules. This module persists the necessary information in an environment
extension that must be used by the code generator only.
-/

public section

namespace Lean.Compiler.LCNF

/--
The constant infos of inductive types for which `isAbstractInductive` holds, and of their constructors. The
types of constructors are LCNF types.
-/
private builtin_initialize abstractInductiveExt : MapDeclarationExtension ConstantInfo ←
  mkMapDeclarationExtension (asyncMode := .sync)
    (exportEntriesFn := fun _ s => .uniform s.toArray)

/-- Persists `info`, the inductive type or constructor `info.name`; see `abstractInductiveExt`. -/
def setAbstractInductiveInfo (info : ConstantInfo) : CoreM Unit := do
  unless (abstractInductiveExt.find? (← getEnv) info.name).isSome do
    modifyEnv (abstractInductiveExt.insert · info.name info)

/-- Returns the persisted info of the inductive type or constructor `declName`; see `abstractInductiveExt`. -/
def getAbstractInductiveInfo? (env : Environment) (declName : Name) : Option ConstantInfo :=
  abstractInductiveExt.find? env declName

/--
Names of the current module that may be missing from the constants of importing modules, but for which
the code generator accesses environment extensions there: the ones that have an entry in
`abstractInductiveExt`, and the `casesOn` of the types, which computed fields override.
-/
def getLocalAbstractInductiveNames (env : Environment) : Array Name :=
  abstractInductiveExt.getState env |>.toArray.flatMap fun
    | (n, .inductInfo _) => #[n, mkCasesOnName n]
    | (n, _) => #[n]

/--
Variant of `Environment.find?` for the code generator that also finds inductive types and
constructors whose definition is private to another module. The type of such constructors is an LCNF
type.
-/
def findConstInfo? (env : Environment) (declName : Name) : Option ConstantInfo :=
  match env.find? declName with
  | none => getAbstractInductiveInfo? env declName
  | some info@(.axiomInfo _) => getAbstractInductiveInfo? env declName |>.getD info
  | some info => some info

/-- Variant of `getConstInfo` for the code generator; see `findConstInfo?`. -/
def getConstInfoForCodegen (declName : Name) : CoreM ConstantInfo := do
  match findConstInfo? (← getEnv) declName with
  | some info => return info
  | none => getConstInfo declName

/--
Creates an extension for information on declarations that, unlike by default, also exports the
entries of private inductive types and constructors.
-/
def mkConstInfoExtension [Inhabited α] (name : Name := by exact decl_name%) :
    IO (MapDeclarationExtension α) :=
  mkMapDeclarationExtension name (asyncMode := .sync) (exportEntriesFn := fun env s =>
    let all := s.toArray.filter (env.contains ·.1)
    let publicEnv := env.setExporting true
    let exported := all.filter fun (n, _) =>
      publicEnv.contains n || (getAbstractInductiveInfo? env n).isSome
    { exported, server := exported, «private» := all })

end Lean.Compiler.LCNF
