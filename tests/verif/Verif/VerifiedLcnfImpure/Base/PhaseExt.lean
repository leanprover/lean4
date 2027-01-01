module

public import Verif.VerifiedLcnfImpure.Base.CompilerM
public import Lean.Compiler.LCNF.PublicDeclsExt

/-!
`Lean.Compiler.LCNF.PhaseExt`: the impure declaration store, kept in the state of the replacement
`CompilerM` instead of an environment extension, and the environment extensions of the declaration
visibility and order, as copies registered by this module.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

initialize baseTransparentDeclsExt : EnvExtension (List Name × NameSet) ← mkOrderedDeclSetExt
initialize monoTransparentDeclsExt : EnvExtension (List Name × NameSet) ← mkOrderedDeclSetExt
initialize impureTransparentDeclsExt : EnvExtension (List Name × NameSet) ← mkOrderedDeclSetExt

def getTransparencyExt : Phase → EnvExtension (List Name × NameSet)
  | .base => baseTransparentDeclsExt
  | .mono => monoTransparentDeclsExt
  | .impure => impureTransparentDeclsExt

def isDeclTransparent (env : Environment) (phase : Phase) (declName : Name) : Bool := Id.run do
  if !env.header.isModule then
    return true
  let (_, map) := getTransparencyExt phase |>.getState env
  map.contains declName

def setDeclTransparent (env : Environment) (phase : Phase) (declName : Name) : Environment :=
  if isDeclTransparent env phase declName then
    env
  else
    getTransparencyExt phase |>.modifyState env fun s =>
      (declName :: s.1, s.2.insert declName)

def getLocalImpureDecl? (declName : Name) : CompilerM (Option (Decl .impure)) := do
  return (← get).impureDecls[declName]?

def getImpureSignature? (declName : Name) : CompilerM (Option (Signature .impure)) := do
  return (← get).impureSigs[declName]?

def getResultLayout? (declName : Name) : CompilerM (Option ResultLayout) := do
  return (← get).resultLayouts[declName]?

def Decl.saveImpure (decl : Decl .impure) : CompilerM Unit :=
  modify fun s => { s with
    impureDecls := s.impureDecls.insert decl.name decl
    impureSigs := s.impureSigs.insert decl.name decl.toSignature }

def getLocalDeclAt? (declName : Name) (phase : Phase) : CompilerM (Option (Decl phase.toPurity)) :=
  match phase with
  | .base => return none
  | .mono => return none
  | .impure => getLocalImpureDecl? declName

initialize declOrderExt : EnvExtension (List Name × NameSet) ← mkOrderedDeclSetExt

def recordFinalImpureDecl (env : Environment) (name : Name) : Environment :=
  declOrderExt.modifyState env fun s =>
    (name :: s.1, s.2.insert name)

end Lean.Compiler.LCNF
