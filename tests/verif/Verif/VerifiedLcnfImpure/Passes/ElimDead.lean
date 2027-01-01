/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public import Verif.VerifiedLcnfImpure.Base.PassManager
import all Lean.Compiler.LCNF.Basic

/-!
This module implements a pass that does a syntactic use-def check for all let/fun/jp bindings and
removes them if they are unused. Note that in impure mode not all unused let bindings can be removed safely
so we opt for a safe subset.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

-- This is sometimes used non-linearly, so use a tree set instead of a hash set.
public abbrev UsedLocalDecls := FVarIdSet

/--
Collect set of (let) free variables in a LCNF value.
This code exploits the LCNF property that local declarations do not occur in types.
-/
def collectLocalDeclsArg (s : UsedLocalDecls) (arg : Arg pu) : UsedLocalDecls :=
  match arg with
  | .fvar fvarId => s.insert fvarId
  -- Locally declared variables do not occur in types.
  | .type _ _ | .erased => s

def collectLocalDeclsArgs (s : UsedLocalDecls) (args : Array (Arg pu)) : UsedLocalDecls :=
  args.foldl (init := s) collectLocalDeclsArg

def collectLocalDeclsLetValue (s : UsedLocalDecls) (e : LetValue pu) : UsedLocalDecls :=
  match e with
  | .erased  | .lit .. => s
  | .proj _ _ fvarId _ | .reset _ fvarId _ | .sproj _ _ fvarId _ | .uproj _ fvarId _
  | .oproj _ fvarId _ | .box _ fvarId _ | .unbox fvarId _ | .isShared fvarId _ => s.insert fvarId
  | .const _ _ args _ => collectLocalDeclsArgs s args
  | .fvar fvarId args | .reuse fvarId _ _ args _   => collectLocalDeclsArgs (s.insert fvarId) args
  | .fap _ args _ | .pap _ args _ | .ctor _ args _ => collectLocalDeclsArgs s args

abbrev M := StateT UsedLocalDecls CompilerM

abbrev collectArgM (arg : Arg pu) : M Unit :=
  modify (collectLocalDeclsArg · arg)

abbrev collectLetValueM (e : LetValue pu) : M Unit :=
  modify (collectLocalDeclsLetValue · e)

abbrev collectFVarM (fvarId : FVarId) : M Unit :=
  modify (·.insert fvarId)

def LetValue.safeToElim (val : LetValue pu) : Bool :=
  match pu with
  | .pure => true
  | .impure =>
    match val with
    | .ctor .. | .reset .. | .reuse .. | .oproj .. | .uproj .. | .sproj .. | .lit .. | .pap ..
    | .box .. | .unbox .. | .erased .. | .isShared .. => true
    -- 0-ary full applications are considered constants
    | .fap _ args => args.isEmpty
    | .fvar .. => false

mutual

def visitFunDecl (funDecl : FunDecl pu) : M (FunDecl pu) := do
  let value ← funDecl.value.elimDead
  funDecl.updateValue value
termination_by sizeOf funDecl

def Code.elimDead (code : Code pu) : M (Code pu) := do
  match code with
  | .let decl k =>
    let k ← k.elimDead
    if (← get).contains decl.fvarId || !decl.value.safeToElim then
      /- Remark: we don't need to collect `decl.type` because LCNF local declarations do not occur in types. -/
      collectLetValueM decl.value
      return code.updateCont! k
    else
      eraseLetDecl decl
      return k
  | .fun decl k _ | .jp decl k =>
    let k ← k.elimDead
    if (← get).contains decl.fvarId then
      let decl ← visitFunDecl decl
      return code.updateFun! decl k
    else
      eraseFunDecl decl
      return k
  | .cases c =>
    let alts ← c.alts.mapMonoM fun alt => return alt.updateCode (← alt.getCode.elimDead)
    collectFVarM c.discr
    return code.updateAlts! alts
  | .letValues _ _ args k _ =>
    let k ← k.elimDead
    args.forM collectArgM
    return code.updateCont! k
  | .returnValues args _ => args.forM collectArgM; return code
  | .return fvarId => collectFVarM fvarId; return code
  | .jmp fvarId args => collectFVarM fvarId; args.forM collectArgM; return code
  | .unreach .. => return code
  | .oset fvarId _ y k _ =>
    let k ← k.elimDead
    if (← get).contains fvarId then
      collectArgM y
      return code.updateCont! k
    else
      return k
  | .uset fvarId _ y k _ | .sset fvarId _ _ y _ k _ =>
    let k ← k.elimDead
    if (← get).contains fvarId then
      collectFVarM y
      return code.updateCont! k
    else
      return k
  | .inc (fvarId := fvarId) (k := k) .. | .dec (fvarId := fvarId) (k := k) ..
  | .setTag (fvarId := fvarId) (k := k) .. | .del (fvarId := fvarId) (k := k) .. =>
    let k ← k.elimDead
    collectFVarM fvarId
    return code.updateCont! k
termination_by sizeOf code

end

public def Decl.elimDeadVars (decl : Decl pu) : CompilerM (Decl pu) := do
  return { decl with value := (← decl.value.mapCodeM fun code => code.elimDead.run' {}) }

public def elimDeadVars (phase : Phase)  (occurrence : Nat) : Pass :=
  Pass.mkPerDeclaration `elimDeadVars phase Decl.elimDeadVars occurrence

end Lean.Compiler.LCNF
