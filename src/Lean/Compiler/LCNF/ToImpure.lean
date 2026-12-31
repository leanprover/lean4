/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving, Cameron Zwarich
-/
module

prelude
import Lean.Compiler.LCNF.ToImpureType
public import Lean.Compiler.LCNF.PassManager
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.IR.UnboxResult
import Lean.Compiler.ExportAttr
import Lean.Compiler.ImplementedByAttr
import Init.Data.Format.Macro

namespace Lean.Compiler.LCNF

open ImpureType

/--
Marks an extern definition to be guaranteed to always return tagged values.
This information is used to optimize reference counting in the compiler.
-/
@[builtin_doc]
builtin_initialize taggedReturnAttr : TagAttribute ←
  registerTagAttribute `tagged_return "mark extern definition to always return tagged values"

structure BuilderState where
  /--
  We keep around a substitution here because we run a second trivial structure elimination when
  converting to impure. This elimination is aware of the fact that `ST.Internal.Void` is irrelevant
  while the first one in isn't because we are still pure. However, impure does not allow us to have
  bindings of the form `let x := y` which might occur when for example projecting out of a trivial
  structure where previously a binding would've been `let x := proj y i` and now becomes
  `let x := y`. For this reason we carry around these kinds of bindings in this substitution and
  apply it whenever we access an fvar in the conversion.
  -/
  subst : LCNF.FVarSubst .pure := {}
  /--
  For each join point, tracks which parameters are computationally relevant (i.e. not void or erased).
  -/
  jpParamMask : Std.HashMap FVarId (Array Bool) := {}

abbrev ToImpureM := StateRefT BuilderState CompilerM

instance : MonadFVarSubst ToImpureM .pure true where
  getSubst := return (← get).subst

instance : MonadFVarSubstState ToImpureM .pure where
  modifySubst f := modify fun s => { s with subst := f s.subst }

def Param.toImpure (p : Param .pure) : ToImpureM (Param .impure) := do
  let type ← toImpureType p.type
  if type.isVoid || type.isErased then
    addSubst p.fvarId .erased

  let p := { p with type }
  modifyLCtx fun lctx => lctx.addParam p
  return p

/-- Declares the first `depth` spill objects of the constructor object `base`. -/
def lowerSpillObjs (base : FVarId) (depth : Nat) : CompilerM (Array (LetDecl .impure)) := do
  let mut decls := #[]
  let mut curr := base
  for _ in 0...depth do
    let decl ← mkLetDecl (← mkFreshBinderName `_spill) ImpureType.object (.oproj spillLinkIdx curr)
    decls := decls.push decl
    curr := decl.fvarId
  return decls

/--
Moves the arguments that do not fit into a constructor object of `ctorName` into spill objects.
Returns their declarations, innermost first, and the arguments of the constructor object.
-/
def mkSpillObjs (ctorName : Name) (objArgs : Array (Arg .impure)) :
    CompilerM (Array (LetDecl .impure) × Array (Arg .impure)) := do
  let mut decls := #[]
  let mut args := objArgs
  for d in (List.range (numSpillObjs objArgs.size)).reverse do
    let start := (d + 1) * spillLinkIdx
    let spillArgs := args.extract start args.size
    let decl ← mkLetDecl (← mkFreshBinderName `_spill) ImpureType.object
      (.ctor (spillCtorInfo ctorName spillArgs.size) spillArgs)
    decls := decls.push decl
    args := (args.extract 0 start).push (.fvar decl.fvarId)
  return (decls, args)

/--
Prepends the constructor index to the object arguments of a constructor that stores it in a field
(`CtorLayout.extCidx?`). Returns its declaration, if any, and the new arguments.
-/
def mkExtCidx (extCidx? : Option Nat) (objArgs : Array (Arg .impure)) :
    CompilerM (Array (LetDecl .impure) × Array (Arg .impure)) := do
  let some cidx := extCidx? | return (#[], objArgs)
  let decl ← mkLetDecl (← mkFreshBinderName `_cidx) ImpureType.tagged (.lit (.nat cidx))
  return (#[decl], #[.fvar decl.fvarId] ++ objArgs)

/--
Lowers a `cases` on `discr` of the inductive type `indName` that has alternatives for constructors
storing their index in a field (`CtorLayout.extCidx?`), which `alts` pairs them with. These
constructors share one object tag, so the default alternative of the `cases` on the object tag
matches on that field.

For example, if `T.c1` has its own object tag and `T.c300` and `T.c301` store their index in a
field,
```
cases x : obj
| T.c1 => a
| T.c300 => b
| T.c301 => c
```
is lowered to
```
cases x : obj
| T.c1 => a
| _ =>
  let _cidx := oproj[0] x;
  cases _cidx : obj
  | T.c300.cidx => b
  | T.c301.cidx => c
```
A default alternative becomes a join point, as it then also has to be reached from the `cases` on
the field and from explicit alternatives for all other constructors with their own object tag:
```
cases x : obj
| T.c1 => a
| T.c300 => b
| _ => d
```
is lowered to
```
jp _jp : obj := d;
cases x : obj
| T.c1 => a
| T.c0 => goto _jp
| T.c2 => goto _jp
...
| _ =>
  let _cidx := oproj[0] x;
  cases _cidx : obj
  | T.c300.cidx => b
  | _ => goto _jp
```
-/
def lowerExtCases (indName : Name) (typeName : Name) (resultType : Expr) (discr : FVarId)
    (alts : Array (Alt .impure × Option Nat)) : CompilerM (Code .impure) := do
  let mut tagAlts := #[]
  let mut cidxAlts := #[]
  let mut default? := none
  for (alt, extCidx?) in alts do
    match alt, extCidx? with
    | .ctorAlt info k, some cidx =>
      -- Later passes take the constructor info of an alternative as the shape of the discriminant,
      -- which here is the scalar field and not `discr`. The shape of `discr` is thus unknown for
      -- these constructors and its memory is not reused.
      cidxAlts := cidxAlts.push (.ctorAlt (extCidxCtorInfo info.name cidx) k)
    | .default k, _ => default? := some k
    | alt, _ => tagAlts := tagAlts.push alt
  let cidxDecl ← mkLetDecl (← mkFreshBinderName `_cidx) ImpureType.tagged (.oproj 0 discr)
  let mkCases (tagAlts cidxAlts : Array (Alt .impure)) : Code .impure :=
    let cidxCases := .cases ⟨ImpureType.tagged.constName!, resultType, cidxDecl.fvarId, cidxAlts⟩
    .cases ⟨typeName, resultType, discr, tagAlts.push (.default (.let cidxDecl cidxCases))⟩
  let some default := default? | return mkCases tagAlts cidxAlts
  -- The default alternative on the object tag is taken, so all other constructors the original
  -- default alternative covers need their own alternative.
  let jpDecl ← mkFunDecl (← mkFreshBinderName `_jp) resultType #[] default
  let jmp := .jmp jpDecl.fvarId #[]
  let covered : NameSet := tagAlts.foldl (init := {}) fun
    | covered, .ctorAlt info .. => covered.insert info.name
    | covered, _ => covered
  let .inductInfo indVal ← getConstInfo indName | unreachable!
  for ctorName in indVal.ctors do
    let layout ← getCtorLayout ctorName
    if layout.extCidx?.isNone && !covered.contains ctorName then
      tagAlts := tagAlts.push (.ctorAlt layout.ctorInfo jmp)
  return .jp jpDecl (mkCases tagAlts (cidxAlts.push (.default jmp)))

def attachLetDecls (decls : Array (LetDecl .impure)) (code : Code .impure) : Code .impure :=
  decls.foldr (init := code) fun decl code => .let decl code

/-- `spills` are the declarations from `lowerSpillObjs` reaching at least `field.spillDepth`. -/
def lowerProj (base : FVarId) (spills : Array (LetDecl .impure)) (ctorInfo : CtorInfo)
    (field : CtorFieldInfo) : LetValue .impure × Expr :=
  match field with
  | .object i irType => ⟨.oproj i base, irType⟩
  | .spilled depth i irType => ⟨.oproj i spills[depth - 1]!.fvarId, irType⟩
  | .usize i => ⟨.uproj i base, ImpureType.usize⟩
  | .scalar _ offset irType => ⟨.sproj (ctorInfo.size + ctorInfo.usize) offset base, irType⟩
  | .erased => ⟨.erased, ImpureType.erased⟩
  | .void => ⟨.erased, ImpureType.void⟩

def Arg.toImpure (arg : Arg .pure) : ToImpureM (Arg .impure) := do
  let arg ← normArg arg
  match arg with
  | .fvar fvarId => return .fvar fvarId
  | .erased | .type .. => return .erased

def resultTypeForArity (type : Lean.Expr) (arity : Nat) : Expr :=
  if arity == 0 then
    type
  else
    match type with
    | .forallE _ _ b _ => resultTypeForArity b (arity - 1)
    | .const ``lcErased _ => mkConst ``lcErased
    | _ => panic! "invalid arity"

public def lowerResultType (type : Expr) (arity : Nat) : CoreM Expr :=
  toImpureType (resultTypeForArity type arity)

/-
For simplicity, we require all constructors to store the same positive number of object fields
and no other fields after erasure. This suffices for `Except` and `EST.Out`, where each constructor
stores one object. In the future, we will extend `ResultLayout` with per-constructor layouts
to support different numbers of object fields as well as scalar and `USize` fields.
-/
def getResultLayoutForType? (type : Expr) : CoreM (Option ResultLayout) := do
  let some name := type.getAppFn.constName? | return none
  let env ← getEnv
  unless IR.UnboxResult.hasUnboxAttr env name do return none
  let some (.inductInfo ind) := env.find? name | return none
  let ctors := ind.ctors.toArray
  if ctors.size < 2 || ctors.size > 256 then return none
  -- Computed fields override the constructors and eliminator with a different runtime layout.
  if (getImplementedBy? env (mkCasesOnName name)).isSome then return none
  let some first := ctors[0]? | return none
  let numObjs := (← getCtorLayout first).ctorInfo.size
  if numObjs == 0 then return none
  for ctor in ctors do
    if (getImplementedBy? env ctor).isSome || isExtern env ctor then return none
    let info := (← getCtorLayout ctor).ctorInfo
    if info.size != numObjs || info.usize != 0 || info.ssize != 0 then return none
  return some { ctors, numObjs }

def litValueImpureType (v : LCNF.LitValue) : Expr :=
  match v with
  | .nat n =>
    if Nat.isPossibleRef n then ImpureType.tobject else ImpureType.tagged
  | .str .. | .byteArray .. => ImpureType.object
  | .uint8 .. => ImpureType.uint8
  | .uint16 .. => ImpureType.uint16
  | .uint32 .. => ImpureType.uint32
  | .uint64 .. => ImpureType.uint64
  | .usize .. => ImpureType.usize
  | .float .. => ImpureType.float
  | .float32 .. => ImpureType.float32

mutual

partial def lowerLet (decl : LetDecl .pure) (k : Code .pure) : ToImpureM (Code .impure) := do
  let value ← normLetValue decl.value
  match value with
  | .lit litValue =>
    let type := litValueImpureType litValue
    let decl := ⟨decl.fvarId, decl.binderName, type, .lit litValue⟩
    continueLet decl
  | .proj typeName i fvarId =>
    if let some info ← hasTrivialImpureStructure? typeName then
      if info.fieldIdx == i then
        addSubst decl.fvarId (.fvar fvarId)
      else
        addSubst decl.fvarId .erased
      k.toImpure
    else
      match (← normFVar fvarId) with
      | .fvar fvarId =>
        let some (.inductInfo { ctors := [ctorName], .. }) := (← Lean.getEnv).find? typeName
          | panic! "projection of non-structure type"
        let ⟨ctorInfo, fields, _⟩ ← getCtorLayout ctorName
        let spills ← lowerSpillObjs fvarId fields[i]!.spillDepth
        let ⟨result, type⟩ := lowerProj fvarId spills ctorInfo fields[i]!
        match result with
        | .erased => continueErased decl.fvarId
        | _ => return attachLetDecls spills (← continueLet ⟨decl.fvarId, decl.binderName, type, result⟩)
      | .erased =>
        addSubst decl.fvarId .erased
        k.toImpure
  | .const name _ args =>
    let irArgs ← args.mapM (·.toImpure)
    if let some sig ← getImpureSignature? name then
      return (← mkApplication name sig.params.size irArgs)
    if let some decl ← getMonoDecl? name then
      return (← mkApplication name decl.params.size irArgs)

    let env ← Lean.getEnv
    match env.find? name with
    | some (.ctorInfo ctorVal) =>
      if let some info ← hasTrivialImpureStructure? ctorVal.induct then
        let arg := args[info.numParams + info.fieldIdx]!
        LCNF.addSubst decl.fvarId arg
        k.toImpure
      else
        let type ← nameToImpureType ctorVal.induct
        if type.isScalar then
          let decl := ⟨decl.fvarId, decl.binderName, type, .lit (.impureTypeScalarNumLit type ctorVal.cidx)⟩
          let res ← continueLet decl
          return res

        let ⟨ctorInfo, fields, extCidx?⟩ ← getCtorLayout name
        let irArgs := irArgs.extract (start := ctorVal.numParams)
        if irArgs.size != fields.size then
          -- An overapplied constructor arises from compiler
          -- transformations on unreachable code
          return .unreach (ImpureType.tobject) -- TODO: need a more precise type for this

        let objArgs : Array (Arg .impure) ← do
          let mut result : Array (Arg .impure) := #[]
          for h : i in *...fields.size do
            match fields[i] with
            | .object .. | .spilled .. =>
              result := result.push irArgs[i]!
            | .usize .. | .scalar .. | .erased | .void => pure ()
          pure result
        let (cidxDecl, objArgs) ← mkExtCidx extCidx? objArgs
        let (spills, objArgs) ← mkSpillObjs name objArgs
        let rec lowerNonObjectFields : ToImpureM (Code .impure) :=
          let rec loop (i : Nat) : ToImpureM (Code .impure) := do
            match irArgs[i]? with
            | some (.fvar fvarId) =>
              match fields[i]! with
              | .usize usizeIdx =>
                let k ← loop (i + 1)
                return .uset decl.fvarId usizeIdx fvarId k
              | .scalar _ offset argType =>
                let k ← loop (i + 1)
                return .sset decl.fvarId (ctorInfo.size + ctorInfo.usize) offset fvarId argType k
              | .object .. | .spilled .. | .erased | .void => loop (i + 1)
            | some .erased => loop (i + 1)
            | none => k.toImpure
          loop 0
        let decl := ⟨decl.fvarId, decl.binderName, ctorInfo.type, .ctor ctorInfo objArgs⟩
        modifyLCtx fun lctx => lctx.addLetDecl decl
        return attachLetDecls (cidxDecl ++ spills) (.let decl (← lowerNonObjectFields))
    | some (.defnInfo ..) | some (.opaqueInfo ..) => mkFap name irArgs
    | some (.axiomInfo ..) | .some (.quotInfo ..) | .some (.inductInfo ..) | .some (.thmInfo ..) =>
      -- Should have been caught by `ToLCNF`
      throwError f!"ToImpure: unexpected use of noncomputable declaration `{name}`; please report this issue"
    | some (.recInfo ..) =>
      throwError f!"code generator does not support recursor `{name}` yet, consider using 'match ... with' and/or structural recursion"
    | none => panic! "reference to unbound name"
  | .fvar fvarId irArgs =>
    let irArgs ← irArgs.mapM (·.toImpure)
    let type := (← toImpureType decl.type).boxed
    let decl := ⟨decl.fvarId, decl.binderName, type, .fvar fvarId irArgs⟩
    continueLet decl
  | .erased =>
    continueErased decl.fvarId
where
  continueLet (decl : LetDecl .impure) : ToImpureM (Code .impure) := do
    modifyLCtx fun lctx => lctx.addLetDecl decl
    let k ← k.toImpure
    return .let decl k

  continueErased (fvarId : FVarId) : ToImpureM (Code .impure) := do
    addSubst fvarId .erased
    k.toImpure

  mkFap (name : Name) (args : Array (Arg .impure)) : ToImpureM (Code .impure) := do
    continueLet ⟨decl.fvarId, decl.binderName, ← toImpureType decl.type, .fap name args⟩

  mkPap (name : Name) (args : Array (Arg .impure)) : ToImpureM (Code .impure) := do
    continueLet ⟨decl.fvarId, decl.binderName, ImpureType.object, .pap name args⟩

  mkOverApplication (name : Name) (numParams : Nat) (args : Array (Arg .impure)) :
      ToImpureM (Code .impure) := do
    let type := (← toImpureType decl.type).boxed
    let firstArgs := args.extract 0 numParams
    let restArgs := args.extract numParams args.size
    let auxDecl ← mkLetDecl (.str decl.binderName "overap") ImpureType.object (.fap name firstArgs)
    let resDecl := ⟨decl.fvarId, decl.binderName, type, .fvar auxDecl.fvarId restArgs⟩
    modifyLCtx fun lctx => lctx.addLetDecl resDecl
    return .let auxDecl (.let resDecl (← k.toImpure))

  mkApplication (name : Name) (numParams : Nat) (args : Array (Arg .impure)) :
      ToImpureM (Code .impure) := do
    let numArgs := args.size
    if numArgs < numParams then
      mkPap name args
    else if numArgs == numParams then
      mkFap name args
    else
      mkOverApplication name numParams args

partial def Code.toImpure (c : Code .pure) : ToImpureM (Code .impure) := do
  match c with
  | .let decl k => lowerLet decl k
  | .jp decl k =>
    let params ← decl.params.mapM (·.toImpure)
    let keepMask := params.map fun p => !(p.type.isVoid || p.type.isErased)
    modify fun s => { s with jpParamMask := s.jpParamMask.insert decl.fvarId keepMask }
    let filteredParams := (params.zip keepMask).foldl (init := #[]) fun acc (p, keep) =>
      if keep then acc.push p else acc
    let value ← decl.value.toImpure
    let k ← k.toImpure
    let type ← lowerResultType decl.type params.size
    let decl := ⟨decl.fvarId, decl.binderName, filteredParams, type, value⟩
    modifyLCtx fun lctx => lctx.addFunDecl decl
    return .jp decl k
  | .jmp fvarId args =>
    let keepMask := (← get).jpParamMask[fvarId]!
    let filteredArgs ← (args.zip keepMask).foldlM (init := #[]) fun acc (a, keep) => do
      if keep then return acc.push (← a.toImpure) else return acc
    return .jmp fvarId filteredArgs
  | .cases c =>
    if let some info ← hasTrivialImpureStructure? c.typeName then
      assert! c.alts.size == 1
      let .alt ctorName ps k := c.alts[0]! | unreachable!
      assert! ctorName == info.ctorName
      assert! info.fieldIdx < ps.size
      for idx in 0...ps.size do
        let p := ps[idx]!
        if idx == info.fieldIdx then
          addSubst p.fvarId (.fvar c.discr)
        else
          addSubst p.fvarId .erased
      k.toImpure
    else
      -- `casesOn` for inductive predicates should have already been expanded.
      withNormFVarResult (← normFVar c.discr) fun discr => do
        let resultType ← toImpureType c.resultType
        let alts ← c.alts.mapM (·.toImpure discr)
        let typeName := (← nameToImpureType c.typeName).getAppFn.constName!
        if alts.all (·.2.isNone) then
          return .cases ⟨typeName, resultType, discr, alts.map (·.1)⟩
        else
          lowerExtCases c.typeName typeName resultType discr alts
  | .return fvarId =>
    withNormFVarResult (← normFVar fvarId) fun fvarId => do
      return .return fvarId
  | .unreach type => return .unreach (← toImpureType type)
  | .fun .. => panic! "all local functions should be λ-lifted"

/-- Also returns `CtorLayout.extCidx?` of the constructor. -/
partial def Alt.toImpure (discr : FVarId) (alt : Alt .pure) :
    ToImpureM (Alt .impure × Option Nat) := do
  match alt with
  | .alt ctorName params k =>
    let ⟨ctorInfo, fields, extCidx?⟩ ← getCtorLayout ctorName
    let spills ← lowerSpillObjs discr (fields.foldl (max · ·.spillDepth) 0)
    let lowerParams (params : Array (LCNF.Param .pure)) (fields : Array CtorFieldInfo) :
        ToImpureM (Code .impure) := do
      let rec loop (i : Nat) : ToImpureM (Code .impure) := do
        match params[i]?, fields[i]? with
        | some param, some field =>
          let ⟨result, type⟩ := lowerProj discr spills ctorInfo field
          match result with
          | .erased =>
            addSubst param.fvarId .erased
            loop (i + 1)
          | _ =>
            let decl := ⟨param.fvarId, param.binderName, type, result⟩
            modifyLCtx fun lctx => lctx.addLetDecl decl
            return .let decl (← loop (i + 1))
        | none, none => k.toImpure
        | _, _ => panic! "mismatched fields and params"
      loop 0
    let body ← lowerParams params fields
    return (.ctorAlt ctorInfo (attachLetDecls spills body), extCidx?)
  | .default k => return (.default (← k.toImpure), none)

end

def Decl.toImpure (decl : Decl .pure) : CompilerM (Decl .impure) := do
  go |>.run' {}
where
  go : ToImpureM (Decl .impure) := do
    let decl ← lowerDecl
    decl.saveImpure
    return decl

  lowerDecl : ToImpureM (Decl .impure) := do
    let params ← decl.params.mapM (·.toImpure)
    let result := resultTypeForArity decl.type decl.params.size
    let mut resultType ← toImpureType result
    let taggedReturn := taggedReturnAttr.hasTag (← getEnv) decl.name
    match decl.value with
    | .code code =>
      if taggedReturn then
        throwError m!"Error while compiling function '{decl.name}': @[tagged_return] is only valid for extern declarations"
      if !params.isEmpty && (← getConfig).unboxResults && !isExport (← getEnv) decl.name then
        if let some layout ← getResultLayoutForType? result then
          modifyEnv fun env => resultLayoutExt.addEntry env (decl.name, layout)
      let value ← code.toImpure
      return { decl with type := resultType, params, value := .code value }
    | .extern externAttrData =>
      if taggedReturn then
        if resultType.isScalar then
          throwError m!"@[tagged_return] on function '{decl.name}' with scalar return type {resultType}"
        else
          resultType := ImpureType.tagged

      return { decl with type := resultType, params, value := .extern externAttrData }

public def toImpure : Pass where
  name     := `toImpure
  run      := (·.mapM (·.toImpure))
  phase    := .mono
  phaseOut := .impure
  shouldAlwaysRunCheck := true

builtin_initialize
  registerTraceClass `Compiler.toImpure (inherited := true)

end Lean.Compiler.LCNF
