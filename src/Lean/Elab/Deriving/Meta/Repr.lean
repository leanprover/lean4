/-
Copyright (c) 2026 Robin Arnez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Arnez
-/
module

prelude
public import Lean.Elab.Deriving.Meta.Util

public section

namespace Lean.Meta.Deriving

open Lean Elab Command

def deriveRepr : DerivingHandler :=
  mkInductiveDerivingHandler ``Repr do
    -- don't expose Repr instances
    withoutExporting do
      deriveTransformationInstPerConstructor fun ival cval fields ctorApp => do
        withLocalDeclD `prec Nat.mkType fun prec => do
          mkLambdaFVars #[prec] <| ← do
            if isStructure (← getEnv) ival.name then
              forStruct ival fields
            else
              forInduct cval ctorApp prec
where
  forStruct (ival : InductiveVal) (fields : Array Expr) : DerivingM Expr := do
    let fieldNames := getStructureFields (← getEnv) ival.name
    assert! fields.size = fieldNames.size
    let mut fields? := none
    for fieldName in fieldNames, field in fields do
      let fieldNameExpr := text (toString fieldName)
      let mut fieldFormat := nil
      if ← isTypeFormer field <||> isProof field then
        -- fieldFormat := q($fieldName ++ " := _")
        fieldFormat := append fieldNameExpr colonEqUnderscore
      else
        let type ← inferType field
        let some u ← getDecLevel? type
          | throwError "Level {← getLevel type} of type{indentExpr type}\
              \ncan't be decremented"
        let inst ← synthInstanceDeriving (.app (.const ``Repr [u]) type)
        -- we have to use `reprPrec` directly to allow termination
        -- this is a limitation of the current framework
        -- but make sure this corresponds to the definition of `repr`
        have : @repr = fun (α : Type) [Repr α] a => reprPrec a 0 := rfl
        let fieldRepr := mkApp4 (.const ``reprPrec [u]) type inst field (toExpr 0)
        let indent := (toString fieldName).chars.length + " := ".lengthAssumingAscii
        let behavior := .const ``Std.Format.FlattenBehavior.allOrNone []
        -- fieldFormat := q($fieldName ++ " := " ++ .group (.nest $indent $fieldRepr))
        fieldFormat :=
          append (append fieldNameExpr colonEq)
            (mkApp2 group (mkApp2 nest (toExpr (indent : Int)) fieldRepr) behavior)
      if let some fields := fields? then
        -- fields? := q(fields ++ "," ++ .line ++ fieldFormat)
        fields? := append (append (append fields comma) line) fieldFormat
      else
        fields? := fieldFormat
    if let some fields := fields? then
      return mkApp3 bracket (toExpr "{ ") fields (toExpr " }")
    return text "{}"

  forInduct (cval : ConstructorVal) (ctorApp : Expr) (prec : Expr) : DerivingM Expr := do
    let mut format := text (toString cval.name)
    let mut hasExplicitArgs := false
    let mut ctorType := cval.type
    for field in ctorApp.getAppArgs do
      let .forallE _ _ b bi := ctorType
        | throwError "Unexpected constructor type{indentExpr ctorType}"
      ctorType := b
      unless bi.isExplicit do
        continue
      if ← isTypeFormer field <||> isProof field then
        format := append format (append line underscore)
      else
        let type ← inferType field
        let some u ← getDecLevel? type
          | throwError "Level {← getLevel type} for type{indentExpr type}\
              \ncan't be decremented"
        let inst ← synthInstanceDeriving (.app (.const ``Repr [u]) type)
        -- we have to use `reprPrec` directly to allow termination
        -- this is a limitation of the current framework
        -- but make sure this corresponds to the definition of `reprArg`
        have : @reprArg = fun (α : Type) [Repr α] a => reprPrec a max_prec := rfl
        let fieldRepr := mkApp4 (.const ``reprPrec [u]) type inst field (toExpr max_prec)
        format := append format (append line fieldRepr)
      hasExplicitArgs := true
    unless hasExplicitArgs do
      -- an application with no explicit fields: print without parentheses
      return format
    let behavior := .const ``Std.Format.FlattenBehavior.allOrNone []
    -- let indent : Q(Int) := q(if $prec >= max_prec then 1 else 2)
    let le := mkApp4 (.const ``LE.le [0]) Nat.mkType Nat.mkInstLE (toExpr max_prec) prec
    let decLe := mkApp2 (.const ``Nat.decLe []) (toExpr max_prec) prec
    let indent :=
      mkApp5 (.const ``ite [1]) (.const ``Int []) le decLe (toExpr (1 : Int)) (toExpr (2 : Int))
    -- return q(Repr.addAppParen (.group (.nest $indent $format)) $prec)
    return mkApp2 addAppParen (mkApp2 group (mkApp2 nest indent format) behavior) prec

  -- you can tell this would be easier with something like Qq...
  formatType : Expr := .const ``Std.Format []
  appendInst : Expr :=
    mkApp2 (.const ``instHAppendOfAppend [0]) formatType (.const ``Std.Format.instAppend [])
  append : Expr → Expr → Expr :=
    mkApp6 (.const ``HAppend.hAppend [0, 0, 0]) formatType formatType formatType appendInst
  text (s : String) : Expr := .app (.const ``Std.Format.text []) (toExpr s)
  line : Expr := .const ``Std.Format.line []
  nil : Expr := .const ``Std.Format.nil []
  group : Expr := .const ``Std.Format.group []
  nest : Expr := .const ``Std.Format.nest []
  bracket : Expr := .const ``Std.Format.bracket []
  addAppParen : Expr := .const ``Repr.addAppParen []
  comma := text ","
  colonEq := text " := "
  colonEqUnderscore := text " := _"
  underscore := text "_"

builtin_initialize registerDerivingHandler ``Repr deriveRepr

end Lean.Meta.Deriving
