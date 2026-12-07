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
    deriveTransformationInstPerConstructor fun ival cval fields _ctorApp => do
      withLocalDeclD `prec Nat.mkType fun prec => do
        mkLambdaFVars #[prec] <| ← do
          if isStructure (← getEnv) ival.name then
            forStruct ival fields
          else
            forInduct cval fields prec
where
  forStruct (ival : InductiveVal) (fields : Array Expr) : DerivingM Expr := do
    let fieldNames := getStructureFields (← getEnv) ival.name
    assert! fields.size = fieldNames.size
    let mut fields? := none
    for fieldName in fieldNames, field in fields do
      let fieldName := text (toExpr (toString fieldName))
      let mut fieldFormat := nil
      if ← isTypeFormer field <||> isProof field then
        -- fieldFormat := q($fieldName ++ " := _")
        fieldFormat := append fieldName colonEqUnderscore
      else
        let type ← inferType field
        let some u ← getDecLevel? type
          | throwError "Level {← getLevel type} of type{indentExpr type}\ncan't be decremented"
        let inst ← synthInstanceDeriving (.app (.const ``Repr [u]) type)
        -- we have to use `reprPrec` directly to allow termination
        -- this is a limitation of the current framework
        let fieldRepr := mkApp4 (.const ``reprPrec [u]) type inst field (toExpr 0)
        let indent := (toString fieldName).chars.length + " := ".lengthAssumingAscii
        let behavior := .const ``Std.Format.FlattenBehavior.allOrNone []
        -- fieldFormat := q($fieldName ++ " := " ++ .group (.nest $indent $fieldRepr))
        fieldFormat := append (append fieldName colonEq)
          (mkApp2 group (mkApp2 nest (toExpr (indent : Int)) fieldRepr) behavior)
      if let some fields := fields? then
        -- fields? := q(fields ++ "," ++ .line ++ fieldFormat)
        fields? := append (append (append fields comma) line) fieldFormat
      else
        fields? := fieldFormat
    if let some fields := fields? then
      return mkApp3 bracket (toExpr "{ ") fields (toExpr " }")
    return text (toExpr "{}")

  forInduct (cval : ConstructorVal) (fields : Array Expr) (prec : Expr) : DerivingM Expr := do
    let mut format := text <| toExpr (toString cval.name)
    let mut nexplicitParams := 0
    let mut ctorType := cval.type
    for i in *...cval.numParams do
      pure ()
    for field in fields do
      if (← field.fvarId!.getBinderInfo).isExplicit then
        pure ()
    return format

  append : Expr → Expr → Expr := mkApp2 (.const ``Std.Format.append [])
  text (e : Expr) : Expr := .app (.const ``Std.Format.text []) e
  line : Expr := .const ``Std.Format.line []
  nil : Expr := .const ``Std.Format.nil []
  group : Expr := .const ``Std.Format.group []
  nest : Expr := .const ``Std.Format.nest []
  bracket : Expr := .const ``Std.Format.bracket []
  addAppParen : Expr := .const ``Repr.addAppParen []
  comma := text (toExpr ",")
  colonEq := text (toExpr " := ")
  colonEqUnderscore := text (toExpr " := _")

builtin_initialize
  registerDerivingHandler ``Repr deriveRepr

#exit
def mkBodyForInduct (header : Header) (indVal : InductiveVal) (auxFunName : Name) : TermElabM Term := do
  let discrs ← mkDiscrs header indVal
  let alts ← mkAlts
  `(match $[$discrs],* with $alts:matchAlt*)
where
  mkAlts : TermElabM (Array (TSyntax ``matchAlt)) := do
    let mut alts := #[]
    for ctorName in indVal.ctors do
      let ctorInfo ← getConstInfoCtor ctorName
      let alt ← forallTelescopeReducing ctorInfo.type fun xs _ => do
        let mut patterns := #[]
        -- add `_` pattern for indices
        for _ in *...indVal.numIndices do
          patterns := patterns.push (← `(_))
        let mut ctorArgs := #[]
        let mut rhs : Term := Syntax.mkStrLit (toString ctorInfo.name)
        rhs ← `(Format.text $rhs)
        for h : i in *...xs.size do
          -- Note: some inductive parameters are explicit if they were promoted from indices,
          -- so we process all constructor arguments in the same loop.
          let x := xs[i]
          let a ← mkIdent <$> if i < indVal.numParams then pure header.argNames[i]! else mkFreshUserName `a
          if i < indVal.numParams then
            -- add `_` for inductive parameters, they are inaccessible
            ctorArgs := ctorArgs.push (← `(_))
          else
            ctorArgs := ctorArgs.push a
          if (← x.fvarId!.getBinderInfo).isExplicit then
            if (← inferType x).isAppOf indVal.name then
              rhs ← `($rhs ++ Format.line ++ $(mkIdent auxFunName):ident $a:ident max_prec)
            else if (← isType x <||> isProof x) then
              rhs ← `($rhs ++ Format.line ++ "_")
            else
              rhs ← `($rhs ++ Format.line ++ reprArg $a)
        patterns := patterns.push (← `(@$(mkIdent ctorName):ident $ctorArgs:term*))
        `(matchAltExpr| | $[$patterns:term],* => Repr.addAppParen (Format.group (Format.nest (if prec >= max_prec then 1 else 2) ($rhs:term))) prec)
      alts := alts.push alt
    return alts

end Lean.Meta.Deriving
