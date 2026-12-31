/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Joachim Breitner
-/

module

prelude
public import Lean.Meta.Basic
import Lean.AddDecl
import Lean.Meta.CompletionName
import Lean.Linter.Deprecated
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.LCNF.Util
import Lean.Runtime

open Lean Meta

namespace Lean

register_builtin_option genCtorIdx : Bool := {
  defValue := true
  descr    := "generate the `CtorIdx` functions for inductive datatypes"
}

public def mkCtorIdxName (indName : Name) : Name :=
  Name.mkStr indName "ctorIdx"

def mkCtorIdxImplName (indName : Name) : Name :=
  Name.mkStr (mkCtorIdxName indName) "_impl"

public def isCtorIdxCore? (env : Environment) (declName : Name) : Option InductiveVal := do
  let .str indName "ctorIdx" := declName | none
  let indInfo ← isInductiveCore? env indName
  return indInfo

public def isCtorIdx? (declName : Name) : MetaM (Option InductiveVal) := do
  return isCtorIdxCore? (← getEnv) declName

def mkCtorIdxImpl (indName : Name) (numCtors : Nat) (levelParams : List Name) (declType : Expr) :
    MetaM Name := do
  let implName := mkCtorIdxImplName indName
  -- The index of a constructor is its object tag unless it is at least `maxCtorTag`.
  let getIdx := if numCtors > maxCtorTag then ``getObjCtorIdxNat else ``getObjTagNat

  let value ← forallTelescope declType fun args _ => do
    let discr := args[args.size - 1]!
    let indType ← inferType discr
    let body := mkApp2 (mkConst getIdx [← getLevel indType]) indType discr
    mkLambdaFVars args body

  let decl := .defnDecl {
    name := implName
    levelParams := levelParams
    type := declType
    value := value
    hints := .opaque
    safety := .unsafe
  }

  addDecl decl

  modifyEnv fun env => addToCompletionBlackList env implName
  modifyEnv fun env => addProtected env implName
  if isMarkedMeta (← getEnv) indName then
    modifyEnv (markMeta · implName)

  setInlineAttribute implName .alwaysInline
  compileDecl decl

  return implName

/--
For an inductive type `T` with more than one function builds a function `T.ctorIdx : T → Nat` that
returns the constructor index of the given value.
Does nothing if `T` does not eliminate into `Type` or if `T` is unsafe.
Assumes `T.casesOn` to be defined already.
-/
public def mkCtorIdx (indName : Name) : MetaM Unit :=
  withExporting (isExporting := ! isPrivateName indName) do
  prependError m!"failed to construct `T.ctorIdx` for `{.ofConstName indName}`:" do
    unless genCtorIdx.get (← getOptions) do return
    let declName := mkCtorIdxName indName
    if (← hasConst declName) then return
    let ConstantInfo.inductInfo info ← getConstInfo indName | unreachable!
    if (← isPropFormerType info.type) then return
    let casesOnName := mkCasesOnName indName
    let casesOnInfo ← getConstInfo casesOnName
    unless casesOnInfo.levelParams.length > info.levelParams.length do return

    let us := info.levelParams.map mkLevelParam
    forallBoundedTelescope info.type (info.numParams + info.numIndices) fun xs _ => do
    withImplicitBinderInfos xs do
      let params : Array Expr := xs[:info.numParams]
      let indices : Array Expr := xs[info.numParams:]
      let indType := mkAppN (mkConst indName us) xs
      let natType  := mkConst ``Nat
      let declType ← mkArrow indType natType
      let declType ← mkForallFVars xs declType
      let declValue ← withLocalDeclD `x indType fun x => do
        let value ← if info.numCtors = 1 then
          pure (mkRawNatLit 0)
        else
          let motive ← mkLambdaFVars (indices.push x) natType
          let mut value := mkConst casesOnName (Level.one::us)
          value := mkAppN value params
          value := mkApp value motive
          value := mkAppN value indices
          value := mkApp value x
          for c in info.ctors do
            let cInfo ← getConstInfoCtor c
            let cType ← instantiateForall cInfo.type params
            let alt ← forallBoundedTelescope cType cInfo.numFields fun ys _ =>
              mkLambdaFVars ys <| mkRawNatLit cInfo.cidx
            value := mkApp value alt
          pure value
        mkLambdaFVars (xs.push x) value
      let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) declValue + 1)
      let decl := .defnDecl (← mkDefinitionValInferringUnsafe
        (name        := declName)
        (levelParams := info.levelParams)
        (type        := declType)
        (value       := declValue)
        (hints       := hints)
      )
      addDecl decl
      modifyEnv fun env => addToCompletionBlackList env declName
      modifyEnv fun env => addProtected env declName
      if isMarkedMeta (← getEnv) indName then
        modifyEnv (markMeta · declName)
      if info.numCtors = 1 then
        setInlineAttribute declName .macroInline
      else if !Compiler.LCNF.isRuntimeBuiltinType indName then
        /-
        This branch is not just an optimization, calling getObjTagNat on:
        - a single ctor inductive is wrong if it is an inductive with trivial structure that gets
          uwnrapped later
        - built-in types like `Nat` and `Int` is wrong as they don't have a normal tag
        -/
        let implName ← mkCtorIdxImpl indName info.numCtors info.levelParams declType
        setImplementedBy declName implName
      compileDecl decl
      enableRealizationsForConst declName

/--
Given an expression `e` whose type is an inductive type, returns the constructor index of `e` as an
expression of type `Nat`. If the inductive type has at most one constructor, returns `nat_lit 0`
instead of an application of `ctorIdx`.
-/
public def Meta.mkCtorIdxApp (e : Expr) : MetaM Expr := do
  let ty ← whnfD (← inferType e)
  ty.withApp fun fn args => do
    let fail := throwError m!"Expected the type of the input of {.ofConstName decl_name%} \
      to be an inductive application but found{indentExpr ty}"
    let .const nm us := fn | fail
    let some indInfo ← isInductive? nm | fail
    if indInfo.ctors matches [_] | [] then
      return mkRawNatLit 0
    unless (← getEnv).contains (mkCtorIdxName nm) do
      throwError "Error in {.ofConstName decl_name%}, could not find {mkCtorIdxName nm}"
    return mkAppN (.const (mkCtorIdxName nm) us) args |>.app e

end Lean
