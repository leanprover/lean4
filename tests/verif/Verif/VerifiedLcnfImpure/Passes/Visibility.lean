/-
Copyright (c) 2025 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

public import Verif.VerifiedLcnfImpure.Base.PassManager
public import Verif.VerifiedLcnfImpure.Base.PhaseExt
public import Lean.CoreM
import all Lean.Compiler.LCNF.Basic

@[expose] public section

namespace Lean.Compiler.LCNF

unsafe def liftCoreMImpl {α : Type} (x : CoreM α) : CompilerM α := fun _ s =>
  match unsafeEIO (x.run { fileName := "", fileMap := default } { env := s.env }) with
  | .ok (a, cs) => .ok (a, { s with env := cs.env })
  | .error e => .error e

@[implemented_by liftCoreMImpl]
opaque liftCoreM {α : Type} (x : CoreM α) : CompilerM α := throw default

partial def collectUsedDecls (code : Code pu) (s : NameSet := {}) : NameSet :=
  match code with
  | .letValues _ f _ k _ => collectUsedDecls k (s.insert f)
  | .let decl k => collectUsedDecls k <| collectLetValue decl.value s
  | .jp decl k | .fun decl k _ => collectUsedDecls decl.value <| collectUsedDecls k s
  | .cases c =>
    c.alts.foldl (init := s) fun s alt =>
      match alt with
      | .default k | .alt _ _ k _ | .ctorAlt _ k _ => collectUsedDecls k s
  | _ => s
where
  collectLetValue (e : LetValue pu) (s : NameSet) : NameSet :=
    match e with
    | .const declName .. | .fap declName .. | .pap declName .. => s.insert declName
    | _ => s

section

local instance : MonadLift CoreM CompilerM := ⟨liftCoreM⟩

def shouldExportBody (decl : Decl pu) : CompilerM Bool := do
  -- Export body if template-like...
  decl.isTemplateLike <||>
  -- ...or it is below the (local) opportunistic inlining threshold and its `Expr` is exported
  -- anyway, unlikely leading to more rebuilds
  decl.value.isCodeAndM fun code => do
    return (
      ((← getEnv).setExporting true |>.findAsync? decl.name |>.any (·.kind == .defn)) &&
      code.sizeLe (compiler.small.get (← getOptions)))

end

/--
Marks the given declaration as to be exported and recursively infers the correct visibility of its
body and referenced declarations based on that.
-/
partial def markDeclPublicRec (phase : Phase) (decl : Decl pu) : CompilerM Unit := do
  modifyEnv (setDeclPublic · decl.name)
  if (← shouldExportBody decl) then
    unless isDeclTransparent (← getEnv) phase decl.name do
      trace[Compiler.inferVisibility] m!"Marking {decl.name} as transparent because it is opaque and its body looks relevant"
      modifyEnv (setDeclTransparent · phase decl.name)
    decl.value.forCodeM fun code =>
      for ref in collectUsedDecls code do
        if let some refDecl ← getLocalDeclAt? ref phase then
          if !isDeclPublic (← getEnv) ref then
            trace[Compiler.inferVisibility] m!"Marking {ref} as opaque because it is used by transparent {decl.name}"
            markDeclPublicRec phase refDecl

def inferVisibility (phase : Phase) : Pass where
  occurrence := 0
  phase
  name := `inferVisibility
  run decls := do
    if (← getEnv).header.isModule then
      for decl in decls do
        if (← getEnv).setExporting true |>.contains decl.name then
          trace[Compiler.inferVisibility] m!"Marking {decl.name} as opaque because it is a public def"
          let s ← get
          markDeclPublicRec phase decl
          modify fun s' => { s with env := s'.env }
    return decls

end Lean.Compiler.LCNF
