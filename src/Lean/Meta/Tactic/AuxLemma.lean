/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.AddDecl
public import Lean.DefEqAttrib

public section

namespace Lean.Meta

structure AuxLemmaKey where
  type : Expr
  -- When an aux lemma is created in a private context and thus has a private name, we must not
  -- reuse it in an exported context.
  isPrivate : Bool
  -- Whether the theorem should be tagged with `[defeq]` (needs to happen before caching)
  defeq : Bool
deriving BEq, Hashable

structure AuxLemmas where
  lemmas : PHashMap AuxLemmaKey (Name × List Name) := {}
  deriving Inhabited

builtin_initialize auxLemmasExt : EnvExtension AuxLemmas ←
  registerEnvExtension (pure {}) (asyncMode := .local)  -- a mere cache, keep local

/--
  Helper method for creating auxiliary lemmas in the environment.

  It uses a cache that maps `type` to declaration name. The cache is not stored in `.olean` files.
  It is useful to make sure the same auxiliary lemma is not created over and over again in the same
  environment branch. For expensive auxiliary lemmas that should be deduplicated even across
  different environment branches, consider using `realizeConst` instead.
  Supply a separate `cacheExt` when proofs of the same type must be checked independently.

  This method is useful for tactics (e.g., `simp`) that may perform preprocessing steps to lemmas provided by
  users. For example, `simp` preprocessor may convert a lemma into multiple ones.
-/
def mkAuxLemma (levelParams : List Name) (type : Expr) (value : Expr) (kind? : Option Name := none)
    (cache := true) (inferRfl := false) (forceExpose := false) (defeq := false)
    (cacheExt : EnvExtension AuxLemmas := auxLemmasExt) : MetaM Name := do
  let env ← getEnv
  let s := cacheExt.getState env
  let key := { type, isPrivate := !env.isExporting, defeq }
  -- Bypass the cache for native computation so that each use is checked by `checkTrustEvalAsAxioms`
  -- and none is reused where `trustEvalAsAxioms` is not set.
  let usesNative := value.hasNativeComputationAxiom && Id.run do
    let refs := nativeComputationRefExt.getState env
    return value.find? (fun | .const n _ => refs.contains n | _ => false) |>.isSome
  let mkNewAuxLemma := do
    let auxName ← mkAuxDeclName (kind := kind?.getD `_proof)
    let decl :=
      if env.hasUnsafe type || env.hasUnsafe value then
        -- `result` contains unsafe code, thus we cannot use a theorem.
        Declaration.defnDecl {
          name        := auxName
          hints       := ReducibilityHints.opaque
          safety      := DefinitionSafety.unsafe
          levelParams, type, value
        }
      else
        Declaration.thmDecl {
          name := auxName
          levelParams, type, value
        }
    addDecl (forceExpose := forceExpose) decl
    if defeq then defeqAttr.setTag auxName
    if inferRfl then
      inferDefEqAttr auxName
    unless usesNative do
      modifyEnv fun env => cacheExt.modifyState env fun ⟨lemmas⟩ => ⟨lemmas.insert key (auxName, levelParams)⟩
    return auxName
  if cache && !usesNative then
    if let some (name, levelParams') := s.lemmas.find? key then
      if levelParams == levelParams' then
        return name
    -- private contexts may reuse public matchers
    if key.isPrivate then
      if let some (name, levelParams') := s.lemmas.find? { key with isPrivate := false } then
        if levelParams == levelParams' then
          return name
  mkNewAuxLemma

end Lean.Meta
