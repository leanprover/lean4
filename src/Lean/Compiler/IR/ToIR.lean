/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Zwarich
-/
module

prelude
public import Lean.Compiler.IR.CompilerM
public import Lean.Compiler.IR.ToIRType
public import Lean.Compiler.LCNF.PhaseExt

public section

namespace Lean.IR

open Lean.Compiler (LCNF.Alt LCNF.Arg LCNF.Code LCNF.Decl LCNF.DeclValue LCNF.LCtx LCNF.LetDecl
  LCNF.LetValue LCNF.LitValue LCNF.Param LCNF.FVarSubst LCNF.MonadFVarSubst
  LCNF.MonadFVarSubstState LCNF.addSubst LCNF.normLetValue LCNF.normFVar LCNF.getType LCNF.CtorInfo)

namespace ToIR

structure BuilderState where
  resultLayout? : Option Compiler.LCNF.ResultLayout := none
  vars : Std.HashMap FVarId Arg := {}
  joinPoints : Std.HashMap FVarId JoinPointId := {}
  nextVarId : Nat := 1
  nextJpId : Nat := 1

abbrev M := StateRefT BuilderState CoreM

def M.run (x : M α) : CoreM α := do
  x.run' {}

def getFVarValue (fvarId : FVarId) : M Arg := do
  return (← get).vars.get! fvarId

def getJoinPointValue (fvarId : FVarId) : M JoinPointId := do
  return (← get).joinPoints.get! fvarId

def freshVar : M VarId :=
  modifyGet fun s => (⟨s.nextVarId⟩, { s with nextVarId := s.nextVarId + 1 })

def freshJP : M JoinPointId :=
  modifyGet fun s => (⟨s.nextJpId⟩, { s with nextJpId := s.nextJpId + 1 })

def bindVar (fvarId : FVarId) : M VarId := do
  let varId ← freshVar
  modify fun s => { s with vars := s.vars.insertIfNew fvarId (.var varId) }
  return varId

def bindJoinPoint (fvarId : FVarId) : M JoinPointId := do
  let joinPointId ← freshJP
  modify fun s => { s with joinPoints := s.joinPoints.insertIfNew fvarId joinPointId }
  return joinPointId

def bindErased (fvarId : FVarId) : M Unit := do
  modify fun s => { s with vars := s.vars.insertIfNew fvarId .erased }

def addDecl (d : Decl) : M Unit :=
  Lean.modifyEnv fun env => declMapExt.addEntry env d

/-- Returns the name of the module that declares `fn`, which is the current one if not imported. -/
def getDeclModule (fn : Name) : M Name := do
  let env ← getEnv
  return match env.getModuleIdxFor? fn with
    | some idx => env.header.moduleNames[idx]!
    | none => env.mainModule

def lowerLitValue (v : LCNF.LitValue) : LitVal × IRType :=
  match v with
  | .nat n =>
    let type := if n < UInt32.size then .tagged else .tobject
    ⟨.num n, type⟩
  | .str s => ⟨.str s, .object⟩
  | .byteArray v => ⟨.byteArray v, .object⟩
  | .uint8 v => ⟨.num (UInt8.toNat v), .uint8⟩
  | .uint16 v => ⟨.num (UInt16.toNat v), .uint16⟩
  | .uint32 v => ⟨.num (UInt32.toNat v), .uint32⟩
  | .uint64 v => ⟨.num (UInt64.toNat v), .uint64⟩
  | .usize v => ⟨.num (UInt64.toNat v), .usize⟩
  | .float v => ⟨.float v, .float⟩
  | .float32 v => ⟨.float32 v, .float32⟩

def lowerArg (a : LCNF.Arg .impure) : M Arg := do
  match a with
  | .fvar fvarId => getFVarValue fvarId
  | .erased => return .erased

def lowerParam (p : LCNF.Param .impure) : M Param := do
  let x ← bindVar p.fvarId
  let ty := toIRType p.type
  return { x, borrow := p.borrow && !ty.isScalar, ty }

@[inline]
def lowerCtorInfo (i : LCNF.CtorInfo) : CtorInfo :=
  ⟨i.name, i.cidx, i.size, i.usize, i.ssize⟩

/-- The interpreter and LLVM use the boxed entry point. Rebuild the constructor from
the object fields and the final scalar tag. -/
def lowerReturnValues (args : Array (LCNF.Arg .impure)) (knownTag? : Option Nat := none) : M FnBody := do
  let some layout := (← get).resultLayout? | unreachable!
  let fields ← args.pop.mapM lowerArg
  let box (info : CtorInfo) : M FnBody := do
    let x ← freshVar
    return .vdecl x .object (.ctor info fields) (.ret (.var x))
  if let some cidx := knownTag? then
    return ← box ⟨layout.ctors[cidx]!, cidx, layout.numObjs, 0, 0⟩
  let .var tag ← lowerArg args.back! | unreachable!
  let alts ← layout.ctors.mapIdxM fun cidx name => do
    let info := { name, cidx, size := layout.numObjs, usize := 0, ssize := 0 : CtorInfo }
    return Alt.ctor { info with size := 0 } (← box info)
  return .case ``UInt8 tag .uint8 alts

mutual
partial def lowerCode (c : LCNF.Code .impure) : M FnBody := do
  match c with
  | .let decl k =>
    -- Recover a constructor return without emitting a switch on a literal.
    if let .returnValues args := k then
      if let .lit (.uint8 tag) := decl.value then
        if args.back! == .fvar decl.fvarId then
          return ← lowerReturnValues args (some tag.toNat)
    lowerLet decl k
  | .returnValues args => lowerReturnValues args
  | .letValues results fn args k =>
    let call := Expr.fap fn (← args.mapM lowerArg) (← getDeclModule fn)
    let r ← freshVar
    if k.isReturnOfValues results then
      return .vdecl r .object call (.ret (.var r))
    let some layout ← Compiler.LCNF.getResultLayout? fn | unreachable!
    let ps ← results.mapM lowerParam
    let jp ← freshJP
    let alts ← layout.ctors.mapIdxM fun cidx name => do
      let tag ← freshVar
      let info := { name, cidx, size := layout.numObjs, usize := 0, ssize := 0 : CtorInfo }
      return Alt.ctor info (.vdecl tag .uint8 (.lit (.num cidx)) (.jmp jp #[.var tag]))
    -- Transfer ownership of the projected fields before dropping the wrapper.
    let mut body := FnBody.dec r 1 false false (← lowerCode k)
    for i in 0...layout.numObjs do
      let x := ps[i]!.x
      body := .vdecl x .tobject (.proj i r) (.inc x 1 true false body)
    return .vdecl r .object call (.jdecl jp #[ps.back!] body (.case `obj r .object alts))
  | .jp decl k =>
    let joinPoint ← bindJoinPoint decl.fvarId
    let params ← decl.params.mapM lowerParam
    let body ← lowerCode decl.value
    return .jdecl joinPoint params body (← lowerCode k)
  | .jmp fvarId args =>
    let joinPointId ← getJoinPointValue fvarId
    return .jmp joinPointId (← args.mapM lowerArg)
  | .cases cases =>
    let .var varId := (← getFVarValue cases.discr) | unreachable!
    return .case cases.typeName
                 varId
                 (nameToIRType cases.typeName)
                 (← cases.alts.mapM (lowerAlt))
  | .return fvarId =>
    let ret ← getFVarValue fvarId
    return .ret ret
  | .unreach .. => return .unreachable
  | .oset fvarId i y k _ =>
    let y ← lowerArg y
    let .var fvarId ← getFVarValue fvarId | unreachable!
    return .set fvarId i y (← lowerCode k)
  | .sset fvarId i offset y type k _ =>
    let .var y ← getFVarValue y | unreachable!
    let .var fvarId ← getFVarValue fvarId | unreachable!
    return .sset fvarId i offset y (toIRType type) (← lowerCode k)
  | .uset fvarId i y k _ =>
    let .var y ← getFVarValue y | unreachable!
    let .var fvarId ← getFVarValue fvarId | unreachable!
    return .uset fvarId i y (← lowerCode k)
  | .setTag fvarId cidx k _ =>
    let .var var ← getFVarValue fvarId | unreachable!
    return .setTag var cidx (← lowerCode k)
  | .inc fvarId n check persistent k _ =>
    let .var var ← getFVarValue fvarId | unreachable!
    return .inc var n check persistent (← lowerCode k)
  | .dec fvarId n check persistent _ k _ =>
    let .var var ← getFVarValue fvarId | unreachable!
    return .dec var n check persistent (← lowerCode k)
  | .del fvarId k _ =>
    let .var var ← getFVarValue fvarId | unreachable!
    return .del var (← lowerCode k)
  | .fun .. => panic! "all local functions should be λ-lifted"

partial def lowerLet (decl : LCNF.LetDecl .impure) (k : LCNF.Code .impure) : M FnBody := do
  let type := toIRType decl.type
  let continueLet (e : Expr) : M FnBody := do
    let letVar ← bindVar decl.fvarId
    return .vdecl letVar type e (← lowerCode k)
  match decl.value with
  | .lit litValue =>
    let ⟨litValue, _⟩ := lowerLitValue litValue
    continueLet (.lit litValue)
  | .oproj i var _ =>
    withGetFVarValue var fun var =>
      continueLet (.proj i var)
  | .uproj i var _ =>
    withGetFVarValue var fun var =>
      continueLet (.uproj i var)
  | .sproj i offset var _ =>
    withGetFVarValue var fun var =>
      continueLet (.sproj i offset var)
  | .ctor info args _ => continueLet (.ctor (lowerCtorInfo info) (← args.mapM lowerArg))
  | .fap fn args => continueLet (.fap fn (← args.mapM lowerArg) (← getDeclModule fn))
  | .pap fn args => continueLet (.pap fn (← args.mapM lowerArg) (← getDeclModule fn))
  | .fvar fvarId args =>
    withGetFVarValue fvarId fun id => do
      let irArgs ← args.mapM lowerArg
      continueLet (.ap id irArgs)
  | .reset n var _ =>
    withGetFVarValue var fun var => do
      continueLet (.reset n var)
  | .reuse var i updateHeader args _ =>
    withGetFVarValue var fun var => do
      let irArgs ← args.mapM lowerArg
      continueLet (.reuse var (lowerCtorInfo i) updateHeader irArgs)
  | .box ty var =>
    withGetFVarValue var fun var => do
      continueLet (.box (toIRType ty) var)
  | .unbox var =>
    withGetFVarValue var fun var => do
      continueLet (.unbox var)
  | .isShared var =>
    withGetFVarValue var fun var => do
      continueLet (.isShared var)
  | .erased => mkErased ()
where
  mkErased (_ : Unit) : M FnBody := do
    bindErased decl.fvarId
    lowerCode k

  withGetFVarValue (fvarId : FVarId) (f : VarId → M FnBody) : M FnBody := do
    match (← getFVarValue fvarId) with
    | .var id => f id
    | .erased => mkErased ()

partial def lowerAlt (a : LCNF.Alt .impure) : M Alt := do
  match a with
  | .ctorAlt info k => return .ctor (lowerCtorInfo info) (← lowerCode k)
  | .default code => return .default (← lowerCode code)
end

def lowerDecl (d : LCNF.Decl .impure) : M (Option Decl) := do
  let params ← d.params.mapM lowerParam
  let resultType := toIRType d.type
  match d.value with
  | .code code =>
    let resultLayout? ← Compiler.LCNF.getResultLayout? d.name
    modify fun s => { s with resultLayout? }
    let body ← lowerCode code
    let maxJp := (← get).nextJpId - 1
    let maxVar := (← get).nextVarId - 1
    pure <| some <| .fdecl d.name params resultType body { maxJp , maxVar }
  | .extern externAttrData =>
    if externAttrData.entries.isEmpty then
      -- TODO: This matches the behavior of the old compiler, but we should
      -- find a better way to handle this.
      addDecl (mkDummyExternDecl d.name params resultType)
      pure <| none
    else
      pure <| some <| .extern d.name params resultType externAttrData

end ToIR

def toIR (decls: Array (LCNF.Decl .impure)) : CoreM (Array Decl) := do
  let mut irDecls := #[]
  for decl in decls do
    if let some irDecl ← ToIR.lowerDecl decl |>.run then
      irDecls := irDecls.push irDecl
  return irDecls

end Lean.IR
