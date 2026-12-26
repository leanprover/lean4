/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Elab.Command
import Lean.Elab.DeclNameGen

public section

namespace Lean.Elab.Deriving
open Meta Command

meta def implicitBinderF := Parser.Term.implicitBinder
meta def instBinderF     := Parser.Term.instBinder
meta def explicitBinderF := Parser.Term.explicitBinder

/-- Make fresh, hygienic names for every parameter and index of an inductive declaration.

For example, `inductive Foo {α : Type} : Nat → Type` will give something like ``#[`α✝, `a✝]``. -/
def mkInductArgNames (indVal : InductiveVal) : TermElabM (Array Name) := do
  forallTelescopeReducing indVal.type fun xs _ => do
    let mut argNames := #[]
    for x in xs do
      let localDecl ← x.fvarId!.getDecl
      let paramName ← mkFreshUserName localDecl.userName.eraseMacroScopes
      argNames := argNames.push paramName
    pure argNames

/-- Return the inductive declaration's type applied to the arguments in `argNames`. -/
def mkInductiveApp (indVal : InductiveVal) (argNames : Array Name) : TermElabM Term :=
  let f    := mkCIdent indVal.name
  let args := argNames.map mkIdent
  `(@$f $args*)

open TSyntax.Compat in
/-- Return implicit binder syntaxes for the given `argNames`. The output matches `implicitBinder*`.

For example, ``#[`foo,`bar]`` gives `` `({foo} {bar})``. -/
def mkImplicitBinders (argNames : Array Name) : TermElabM (Array (TSyntax ``Parser.Term.implicitBinder)) :=
  argNames.mapM fun argName =>
    `(implicitBinderF| { $(mkIdent argName) })

/-- Return instance binder syntaxes binding `className α` for every generic parameter `α`
of the inductive `indVal` for which such a binding is type-correct. `argNames` is expected
to provide names for the parameters (see `mkInductArgNames`). The output matches `instBinder*`.

For example, given `inductive Foo {α : Type} (n : Nat) : (β : Type) → Type`, where `β` is an index,
invoking ``mkInstImplicitBinders `BarClass foo #[`α, `n, `β]`` gives `` `([BarClass α])``. -/
def mkInstImplicitBinders (className : Name) (indVal : InductiveVal) (argNames : Array Name) : TermElabM (Array Syntax) :=
  forallBoundedTelescope indVal.type indVal.numParams fun xs _ => do
    let mut binders := #[]
    for h : i in *...xs.size do
      try
        let x := xs[i]
        let c ← mkAppM className #[x]
        if (← isTypeCorrect c) then
          let argName := argNames[i]!
          let binder : Syntax ← `(instBinderF| [ $(mkCIdent className):ident $(mkIdent argName):ident ])
          binders := binders.push binder
      catch _ =>
        pure ()
    return binders

/--
Removes any `[expose]` section attributes when running `cont` if `typeName` has private ctors.
-/
def withoutExposeFromCtors (typeName : Name) (cont : CommandElabM α) : CommandElabM α := do
  -- TODO: some duplication with `mkContext` but it is in `TermElabM`; should it be?
  let indVal ← getConstInfoInduct typeName
  let mut typeInfos := #[]
  for typeName in indVal.all do
    typeInfos := typeInfos.push (← getConstInfoInduct typeName)
  if typeInfos.any (·.ctors.any isPrivateName) then
    if !isPrivateName typeName then
      -- The topmost scope should be the one from the `deriving` command itself
      if (← getScope).attrs.any (· matches `(Parser.Term.attrInstance| expose)) then
        throwError "cannot use `deriving ... @[expose]` with `{.ofConstName typeName}` as it has one or more private constructors"
    withScope (fun sc => { sc with
        attrs := sc.attrs.filter (!· matches `(Parser.Term.attrInstance| expose)) }) cont
  else cont

/-- Runs `cont` under `withoutExposeFromCtors` for each of `typeNames`. -/
def withoutExposeFromCtorsAll (typeNames : Array Name) (cont : CommandElabM α) : CommandElabM α :=
  typeNames.foldr withoutExposeFromCtors cont

structure Context where
  /--
  The instance name for the type passed to `mkContext`, which also prefixes `auxFunNames`.
  `mkInstanceCmds` names each instance after its own type instead.
  -/
  instName    : Name
  typeInfos   : Array InductiveVal
  auxFunNames : Array Name
  usePartial  : Bool

/--
Anticipates the default instance name for a derived instance.
-/
def mkInstName (className indName : Name) : TermElabM Name := do
  let indVal ← getConstInfoInduct indName
  let argNames     ← mkInductArgNames indVal
  let binders      ← mkImplicitBinders argNames
  let indType      ← mkInductiveApp indVal argNames
  let type         ← `($(mkCIdent className) $indType)
  NameGen.mkBaseNameWithSuffix' "inst" (binders.map (·.raw)) type

def mkContext (className : Name) (fnPrefix : String) (typeName : Name) (supportsRec := true ): TermElabM Context := do
  let indVal ← getConstInfoInduct typeName
  let mut typeInfos := #[]
  for typeName in indVal.all do
    typeInfos := typeInfos.push (← getConstInfoInduct typeName)
  let instName ← mkInstName className typeName
  let mut auxFunNames := #[]
  if indVal.all.length = 1 then
    auxFunNames := auxFunNames.push (instName ++ .mkSimple fnPrefix)
  else
    for i in [:indVal.all.length] do
      auxFunNames := auxFunNames.push (instName ++ .mkSimple s!"{fnPrefix}_{i+1}")
  trace[Elab.Deriving] "instName: {instName} auxFunNames: {auxFunNames}"
  let usePartial := indVal.isNested || typeInfos.size > 1 || (indVal.isRec && !supportsRec)
  return {
    instName    := instName
    typeInfos   := typeInfos
    auxFunNames := auxFunNames
    usePartial  := usePartial
  }

def mkLocalInstanceLetDecls (ctx : Context) (className : Name) (argNames : Array Name) : TermElabM (Array (TSyntax ``Parser.Term.letDecl)) := do
  let mut letDecls := #[]
  for h : i in *...ctx.typeInfos.size do
    let indVal       := ctx.typeInfos[i]
    let auxFunName   := ctx.auxFunNames[i]!
    let currArgNames ← mkInductArgNames indVal
    let numParams    := indVal.numParams
    let currIndices  := currArgNames[numParams...*]
    let binders      ← mkImplicitBinders currIndices
    let argNamesNew  := argNames[*...numParams] ++ currIndices
    let indType      ← mkInductiveApp indVal argNamesNew
    let type         ← `($(mkCIdent className) $indType)
    let val          ← `(⟨$(mkIdent auxFunName)⟩)
    let instName     ← mkFreshUserName `localinst
    let letDecl      ← `(Parser.Term.letDecl| $(mkIdent instName):ident $binders:implicitBinder* : $type := $val)
    letDecls := letDecls.push letDecl
  return letDecls

def mkLet (letDecls : Array (TSyntax ``Parser.Term.letDecl)) (body : Term) : TermElabM Term :=
  letDecls.foldrM (init := body) fun letDecl body =>
    `(let $letDecl:letDecl; $body)

open TSyntax.Compat in
/--
Makes the instances of `className` for `typeNames` from the auxiliary functions in `ctx`.

`methodSpecs` adds `@[method_specs]` to them, unless the auxiliary functions are `partial`.
-/
def mkInstanceCmds (ctx : Context) (className : Name) (typeNames : Array Name) (useAnonCtor := true)
    (methodSpecs := false) : TermElabM (Array Command) := do
  let attrs? ← if methodSpecs && !ctx.usePartial then
      some <$> `(Parser.Term.attributes| @[method_specs])
    else
      pure none
  let mut instances := #[]
  for i in *...ctx.typeInfos.size do
    let indVal       := ctx.typeInfos[i]!
    if typeNames.contains indVal.name then
      let auxFunName   := ctx.auxFunNames[i]!
      let argNames     ← mkInductArgNames indVal
      let binders      ← mkImplicitBinders argNames
      let binders      := binders ++ (← mkInstImplicitBinders className indVal argNames)
      let indType      ← mkInductiveApp indVal argNames
      let type         ← `($(mkCIdent className) $indType)
      let mut val      := mkIdent auxFunName
      if useAnonCtor then
        val ← `(⟨$val⟩)
      let instName     ← mkInstName className indVal.name
      let instCmd ← `($[$attrs?:attributes]? instance $(mkIdent instName):ident $binders:implicitBinder* : $type := $val)
      instances := instances.push instCmd
  return instances

/-- Groups inductive type names by mutual block, keeping the given order. -/
def groupByMutualBlock (declNames : Array Name) : CoreM (Array (Array Name)) := do
  let mut blocks : Array (Array Name) := #[]
  let mut idxOfBlock : NameMap Nat := {}
  for declName in declNames do
    let head := (← getConstInfoInduct declName).all.head!
    if let some i := idxOfBlock.find? head then
      blocks := blocks.modify i (·.push declName)
    else
      idxOfBlock := idxOfBlock.insert head blocks.size
      blocks := blocks.push #[declName]
  return blocks

def mkDiscr (varName : Name) : TermElabM (TSyntax ``Parser.Term.matchDiscr) :=
 `(Parser.Term.matchDiscr| $(mkIdent varName):term)

structure Header where
  binders     : Array (TSyntax ``Parser.Term.bracketedBinder)
  argNames    : Array Name
  targetNames : Array Name
  targetType  : Term

open TSyntax.Compat in
def mkHeader (className : Name) (arity : Nat) (indVal : InductiveVal) : TermElabM Header := do
  let argNames      ← mkInductArgNames indVal
  let binders       ← mkImplicitBinders argNames
  let targetType    ← mkInductiveApp indVal argNames
  let mut targetNames := #[]
  for _ in *...arity do
    targetNames := targetNames.push (← mkFreshUserName `x)
  let binders      := binders ++ (← mkInstImplicitBinders className indVal argNames)
  let binders      := binders ++ (← targetNames.mapM fun targetName => `(explicitBinderF| ($(mkIdent targetName) : $targetType)))
  return {
    binders     := binders
    argNames    := argNames
    targetNames := targetNames
    targetType  := targetType
  }

def mkDiscrs (header : Header) (indVal : InductiveVal) : TermElabM (Array (TSyntax ``Parser.Term.matchDiscr)) := do
  let mut discrs := #[]
  -- add indices
  for argName in header.argNames[indVal.numParams...*] do
    discrs := discrs.push (← mkDiscr argName)
  return discrs ++ (← header.targetNames.mapM mkDiscr)

end Lean.Elab.Deriving
