/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public import Verif.VerifiedLcnfImpure.Base.Internalize

/-!
`Lean.Compiler.LCNF.AuxDeclCache`, with the environment extension `auxDeclCacheExt` kept in the
state of the replacement `CompilerM` (`CompilerM.State.auxDeclCache`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

def auxDeclCacheExt : CacheExtension AuxDeclCacheKey Name where
  getState s := s.auxDeclCache
  setState s auxDeclCache := { s with auxDeclCache }

inductive CacheAuxDeclResult where
  | new
  | alreadyCached (declName : Name)

def cacheAuxDecl (decl : Decl pu) : CompilerM CacheAuxDeclResult := do
  let key := { decl with name := .anonymous }
  let key ← normalizeFVarIds key
  let key := ⟨pu, key⟩
  match (← auxDeclCacheExt.find? key) with
  | some declName =>
    return .alreadyCached declName
  | none =>
    auxDeclCacheExt.insert key decl.name
    return .new

end Lean.Compiler.LCNF
