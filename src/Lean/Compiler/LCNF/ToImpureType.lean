/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Zwarich, Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Irrelevant
import Lean.Compiler.LCNF.MonoTypes
import Lean.Runtime
import Init.Data.Format.Macro

namespace Lean.Compiler.LCNF

def impureTypeForEnum (numCtors : Nat) : Expr :=
  if numCtors == 1 then
    ImpureType.tagged
  else if numCtors < Nat.pow 2 8 then
    ImpureType.uint8
  else if numCtors < Nat.pow 2 16 then
    ImpureType.uint16
  else if numCtors < Nat.pow 2 32 then
    ImpureType.uint32
  else
    ImpureType.tagged

/--
Maps each inductive type to its IR (impure) type representation. Populated eagerly in the type's
defining module by `setImpureType` (driven from `compileDecls`); consumers read it via
`nameToImpureType`. Persisted across modules because computing an inductive's impure type walks each
constructor's field types, which can reference constants from non-transitively (privately) imported
modules.
-/
builtin_initialize impureTypeExt : MapDeclarationExtension Expr ←
  mkMapDeclarationExtension (asyncMode := .sync)

builtin_initialize impureTrivialStructureInfoExt :
    MapDeclarationExtension (Option TrivialStructureInfo) ←
  mkMapDeclarationExtension (asyncMode := .sync)

/--
The idea of this function is the same as in `ToMono`, however the notion of "irrelevancy" has
changed because we now have the `void` type which can only be erased in impure context and thus at
earliest at the conversion from mono to impure.
-/
def impureIrrelevantType (type : Expr) : MetaM Bool := do
  let isVoidType type := do
    let type ← Meta.whnfD type
    return type matches .proj ``Subtype 0 (.app (.const ``ST.Internal.Void.nonemptyType []) _)
  Meta.isProp type <||> Meta.isTypeFormerType type <||> isVoidType type

/-- Eagerly computes and persists the impure trivial-structure info of `declName`; see `compileDecls`. -/
public def setHasTrivialImpureStructure? (declName : Name) : CoreM Unit :=
  Irrelevant.setHasTrivialStructure? impureTrivialStructureInfoExt impureIrrelevantType declName

/--
Returns the cached constructor and field information when impure lowering can represent
`declName` by its single relevant field. This decision is made before instantiating the parameters.

For example, `ST.Out σ α` has two fields in the mono phase. Impure lowering discards the state
token, leaving only `val : α`. Thus `ST.Out` has `ctorName := ST.Out.mk`, `numParams := 2`
and `fieldIdx := 0`, where field indices exclude the parameters `σ` and `α`.
-/
public def hasTrivialImpureStructure? (declName : Name) : CoreM (Option TrivialStructureInfo) :=
  Irrelevant.hasTrivialStructure? impureTrivialStructureInfoExt declName

/--
IR representations that are fixed independently of the environment: builtin scalar types and the
compiler's pseudo-constants (`lcErased`/`lcVoid`, which are not inductives). These never need to be
persisted in `impureTypeExt`.
-/
def builtinImpureType? : Name → Option Expr
  | ``UInt8 => some ImpureType.uint8
  | ``UInt16 => some ImpureType.uint16
  | ``UInt32 => some ImpureType.uint32
  | ``UInt64 => some ImpureType.uint64
  | ``USize => some ImpureType.usize
  | ``Float => some ImpureType.float
  | ``Float32 => some ImpureType.float32
  | ``lcErased => some ImpureType.erased
  -- `Int` is specified as an inductive type with two constructors that have relevant arguments,
  -- but it has the same runtime representation as `Nat` and thus needs to be special-cased here.
  | ``Int => some ImpureType.tobject
  | ``lcVoid => some ImpureType.void
  | _ => none

/--
Returns the head of a mono type after recursively replacing each trivial structure with the
instantiated type of its single relevant field. Arrow types are returned unchanged.

For example, `ST.Out lcAny (List Nat)` yields `List`, and `ST.Out lcAny (ST.Out lcAny lcVoid)`
yields `lcVoid`. The mono type of `ST.Out σ (PLift True)` is `ST.Out lcAny lcErased`, so its
head after unwrapping is `lcErased`.

`ctorHasRelevantField` needs to see through the same wrappers as `setCtorLayout`. Otherwise,
a constructor whose fields all disappear can be mistaken for a heap object. We stop at the
head because `toImpureType` would look up the representation of a mutually recursive inductive
while `compileInductives` is still computing it.
-/
partial def getImpureTypeHead (type : Expr) : CoreM Expr := do
  if let .mdata _ b := type then
    getImpureTypeHead b
  else
    let head := type.getAppFn
    let .const name _ := head | return head
    let some info ← hasTrivialImpureStructure? name | return head
    let ctorType ← getOtherDeclBaseType info.ctorName []
    let ctorType ← instantiateForall ctorType type.getAppArgs[*...info.numParams]
    getImpureTypeHead (← toMonoType (getParamTypes ctorType)[info.fieldIdx]!)

/--
Returns the mono type of a field given its free variable from the constructor telescope.
Both `ctorHasRelevantField` and `setCtorLayout` start from this type, which may still contain
state tokens (`lcVoid`) and wrappers such as `ST.Out` that disappear during impure lowering.
-/
def getMonoFieldType (field : Expr) : MetaM Expr := do
  toMonoType (← toLCNFType (← field.fvarId!.getType))

/--
Returns `true` if the constructor has a field that is not erased at runtime.
-/
public def ctorHasRelevantField (ctorInfo : ConstructorVal) : CoreM Bool :=
  Meta.MetaM.run' <| Meta.forallTelescopeReducing ctorInfo.type fun params _ => do
    for field in params[ctorInfo.numParams...(ctorInfo.numParams + ctorInfo.numFields)] do
      let head ← getImpureTypeHead (← getMonoFieldType field)
      if !head.isErased && !head.isVoid then return true
    return false

/--
Computes the IR (impure) type of `name` from scratch by inspecting its constructors. For inductives
this walks the constructor field types, so it must run in the defining module, where those types
(including private ones) are accessible.
-/
def computeImpureType (name : Name) : CoreM Expr := do
  if let some type := builtinImpureType? name then return type
  let env ← Lean.getEnv
  let some (.inductInfo inductiveVal) := env.find? name | return ImpureType.tobject
  let ctorNames := inductiveVal.ctors
  let numCtors := ctorNames.length
  let mut numScalarCtors := 0
  for ctorName in ctorNames do
    let some (.ctorInfo ctorInfo) := env.find? ctorName | unreachable!
    if !(← ctorHasRelevantField ctorInfo) then
      numScalarCtors := numScalarCtors + 1
  if numScalarCtors == numCtors then
    return impureTypeForEnum numCtors
  else if numScalarCtors == 0 then
    return ImpureType.object
  else
    return ImpureType.tobject

/-- Eagerly computes and persists the IR type of inductive `name`; see `compileDecls`. -/
public def setImpureType (name : Name) : CoreM Unit := do
  if (builtinImpureType? name).isSome then return
  unless (impureTypeExt.find? (← getEnv) name).isSome do
    modifyEnv (impureTypeExt.insert · name (← computeImpureType name))

/--
Returns the IR (impure) type representation of `name`. Requires `compileDecls` to have been run for
inductive type `name`.
-/
public def nameToImpureType (name : Name) : CoreM Expr := do
  if let some type := builtinImpureType? name then return type
  let some (.inductInfo _) := (← getEnv).find? name | return ImpureType.tobject
  let some type := impureTypeExt.find? (← getEnv) name
    | throwError "`{name}` was not compiled; `compileDecls` must run on inductive types first"
  return type

def isAnyProducingType (type : Expr) : Bool :=
  match type with
  | .const ``lcAny _ => true
  | .forallE _ _ b _ => isAnyProducingType b
  | _ => false

public def toImpureType (type : Expr) : CoreM Expr := do
  match ← getImpureTypeHead type with
  | .const name _ => nameToImpureType name
  | .forallE _ _ b _ =>
    -- Type formers are erased, but can be used polymorphically as
    -- an arrow type producing `lcAny`. The runtime representation of
    -- erased values is a tagged scalar, so this means that any such
    -- polymorphic type must be represented as `.tobject`.
    if isAnyProducingType b then
      return ImpureType.tobject
    else
      return ImpureType.object
  | _ => unreachable!

public inductive CtorFieldInfo where
  | erased
  | object (i : Nat) (type : Expr)
  | usize  (i : Nat)
  | scalar (sz : Nat) (offset : Nat) (type : Expr)
  | void
  /--
  An object field that does not fit into the constructor object. It is stored at index `i` of the
  spill object reached by following the field at `spillLinkIdx` `depth` times.
  -/
  | spilled (depth : Nat) (i : Nat) (type : Expr)
  deriving Inhabited

namespace CtorFieldInfo

def format : CtorFieldInfo → Format
  | erased => "◾"
  | void => "void"
  | object i type => f!"obj@{i}:{type}"
  | usize i    => f!"usize@{i}"
  | scalar sz offset type => f!"scalar#{sz}@{offset}:{type}"
  | spilled depth i type => f!"obj@{depth}.{i}:{type}"

/-- The number of spill objects to follow to reach the field. -/
public def spillDepth : CtorFieldInfo → Nat
  | spilled depth .. => depth
  | _ => 0

instance : ToFormat CtorFieldInfo := ⟨format⟩

end CtorFieldInfo

/--
The index of the object field holding the next spill object. A constructor with too many object
fields for one constructor object keeps the first `spillLinkIdx` of them and stores the others in a
chain of spill objects, each of which holds the next `spillLinkIdx` of them.
-/
public def spillLinkIdx : Nat :=
  maxCtorNumObjs - 1

/-- The number of spill objects of a constructor with `numObjs` object fields. -/
public def numSpillObjs (numObjs : Nat) : Nat :=
  if numObjs ≤ maxCtorNumObjs then 0 else (numObjs - 1) / spillLinkIdx

/-- The constructor information of a spill object of constructor `ctorName` with `size` fields. -/
public def spillCtorInfo (ctorName : Name) (size : Nat) : CtorInfo :=
  { name := ctorName ++ `spill, cidx := 0, size, usize := 0, ssize := 0 }

/--
The constructor information of the alternative for constructor `ctorName` in a `cases` on the field
holding the constructor index `cidx` (`CtorLayout.extCidx?`).
-/
public def extCidxCtorInfo (ctorName : Name) (cidx : Nat) : CtorInfo :=
  { name := ctorName ++ `cidx, cidx, size := 0, usize := 0, ssize := 0 }

public structure CtorLayout where
  ctorInfo : CtorInfo
  fieldInfo : Array CtorFieldInfo
  /--
  The constructor index if it is stored as a boxed scalar in object field 0 instead of the object
  tag, which is `maxCtorTag` then. This is the case for all constructors with index at least
  `maxCtorTag` of inductive types that are not represented by unboxed scalars, including such
  constructors without relevant fields. Thus the object tag `maxCtorTag` always identifies these
  constructors, and no value of such a type is the scalar `maxCtorTag`.
  -/
  extCidx? : Option Nat := none
  deriving Inhabited

builtin_initialize ctorLayoutExt : MapDeclarationExtension CtorLayout ←
  mkMapDeclarationExtension (asyncMode := .sync)

/-- Eagerly computes and persists the layout of constructor `ctorName`; see `compileDecls`. -/
public def setCtorLayout (ctorName : Name) : CoreM Unit := do
  unless (ctorLayoutExt.find? (← getEnv) ctorName).isSome do
    let layout ← fillCache
    checkCtorLayout layout
    modifyEnv (ctorLayoutExt.insert · ctorName layout)
where
  checkCtorLayout (layout : CtorLayout) : CoreM Unit := do
    layout.ctorInfo.checkValid
  fillCache : CoreM CtorLayout := do
    let .some (.ctorInfo ctorInfo) := (← getEnv).find? ctorName | unreachable!
    let extTag := ctorInfo.cidx ≥ maxCtorTag &&
      (← nameToImpureType ctorInfo.induct) matches ImpureType.object | ImpureType.tobject
    Meta.MetaM.run' <| Meta.forallTelescopeReducing ctorInfo.type fun params _ => do
      let mut fields : Array CtorFieldInfo := .emptyWithCapacity ctorInfo.numFields
      let mut nextIdx := if extTag then 1 else 0
      let mut has1BScalar := false
      let mut has2BScalar := false
      let mut has4BScalar := false
      let mut has8BScalar := false
      for field in params[ctorInfo.numParams...(ctorInfo.numParams + ctorInfo.numFields)] do
        let irFieldType ← toImpureType (← getMonoFieldType field)
        let ctorField ← match irFieldType with
        | ImpureType.object | ImpureType.tagged | ImpureType.tobject => do
          let i := nextIdx
          nextIdx := nextIdx + 1
          pure <| .object i irFieldType
        | ImpureType.usize => pure <| .usize 0
        | ImpureType.erased => .pure <| .erased
        | ImpureType.void => .pure <| .void
        | ImpureType.uint8 =>
          has1BScalar := true
          .pure <| .scalar 1 0 ImpureType.uint8
        | ImpureType.uint16 =>
          has2BScalar := true
          .pure <| .scalar 2 0 ImpureType.uint16
        | ImpureType.uint32 =>
          has4BScalar := true
          .pure <| .scalar 4 0 ImpureType.uint32
        | ImpureType.uint64 =>
          has8BScalar := true
          .pure <| .scalar 8 0 ImpureType.uint64
        | ImpureType.float32 =>
          has4BScalar := true
          .pure <| .scalar 4 0 ImpureType.float32
        | ImpureType.float =>
          has8BScalar := true
          .pure <| .scalar 8 0 ImpureType.float
        | _ => unreachable!
        fields := fields.push ctorField
      if numSpillObjs nextIdx > 0 then
        fields := fields.map fun
          | .object i type =>
            let depth := i / spillLinkIdx
            if depth == 0 then .object i type else .spilled depth (i % spillLinkIdx) type
          | field => field
        nextIdx := spillLinkIdx + 1
      let numObjs := nextIdx
      ⟨fields, nextIdx⟩ := Id.run <| StateT.run (s := nextIdx) <| fields.mapM fun field => do
        match field with
        | .usize _ => do
          let i ← modifyGet fun nextIdx => (nextIdx, nextIdx + 1)
          return .usize i
        | .object .. | .spilled .. | .scalar .. | .erased | .void => return field
      let numUSize := nextIdx - numObjs
      let adjustScalarsForSize (fields : Array CtorFieldInfo) (size : Nat) (nextOffset : Nat)
          : Array CtorFieldInfo × Nat :=
        Id.run <| StateT.run (s := nextOffset) <| fields.mapM fun field => do
          match field with
          | .scalar sz _ type => do
            if sz == size then
              let offset ← modifyGet fun nextOffset => (nextOffset, nextOffset + sz)
              return .scalar sz offset type
            else
              return field
          | .object .. | .spilled .. | .usize _ | .erased | .void => return field
      let mut nextOffset := 0
      if has8BScalar then
        ⟨fields, nextOffset⟩ := adjustScalarsForSize fields 8 nextOffset
      if has4BScalar then
        ⟨fields, nextOffset⟩ := adjustScalarsForSize fields 4 nextOffset
      if has2BScalar then
        ⟨fields, nextOffset⟩ := adjustScalarsForSize fields 2 nextOffset
      if has1BScalar then
        ⟨fields, nextOffset⟩ := adjustScalarsForSize fields 1 nextOffset
      return {
        ctorInfo := {
          name := ctorName
          cidx := if extTag then maxCtorTag else ctorInfo.cidx
          size := numObjs
          usize := numUSize
          ssize := nextOffset
        }
        fieldInfo := fields
        extCidx? := if extTag then some ctorInfo.cidx else none
      }

/--
Returns the runtime layout of constructor `ctorName`. Requires `compileDecls` to have been run for
its inductive type.
-/
public def getCtorLayout (ctorName : Name) : CoreM CtorLayout := do
  let some info := ctorLayoutExt.find? (← getEnv) ctorName
    | throwError "`{ctorName}` was not compiled; `compileDecls` must run on inductive types first"
  return info

/--
Eagerly computes and persists all cross-module compiler caches for the inductive types `typeNames`
(and their constructors) in their defining module; run from `compileDecls`.
-/
public def compileInductives (typeNames : Array Name) : CoreM Unit := do
  let inductiveNames ← typeNames.filterM fun n => return (← getEnv).find? n matches some (.inductInfo _)
  -- The readers are strict, so we fill in dependency phases across the whole (possibly mutual)
  -- block: each phase only reads caches filled by an earlier phase or an imported module.
  for typeName in inductiveNames do
    setHasTrivialStructure? typeName
    setHasTrivialImpureStructure? typeName
  for typeName in inductiveNames do  -- reads the trivial-structure info above
    setOtherDeclMonoType typeName
    setImpureType typeName
  for typeName in inductiveNames do  -- reads the type-level info above
    let .inductInfo iv ← getConstInfo typeName | unreachable!
    let isPred ← Meta.MetaM.run' <| Meta.isPropFormerType iv.type
    for ctorName in iv.ctors do
      setOtherDeclMonoType ctorName
      unless isPred do
        setCtorLayout ctorName

end Lean.Compiler.LCNF
