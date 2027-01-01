/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Basic
public import Lean.Compiler.LCNF.ConfigOptions
import all Lean.Compiler.LCNF.Basic

/-! Pure data models of the LCNF compiler state used by the semantics. -/

@[expose] public section

namespace Lean.Compiler.LCNF

structure LCtxModel where
  paramsPure : Std.HashMap FVarId (Param .pure) := {}
  paramsImpure : Std.HashMap FVarId (Param .impure) := {}
  letDeclsPure : Std.HashMap FVarId (LetDecl .pure) := {}
  letDeclsImpure : Std.HashMap FVarId (LetDecl .impure) := {}
  funDeclsPure : Std.HashMap FVarId (FunDecl .pure) := {}
  funDeclsImpure : Std.HashMap FVarId (FunDecl .impure) := {}
deriving Inhabited

@[inline]
def LCtxModel.params (lctx : LCtxModel) (pu : Purity) : Std.HashMap FVarId (Param pu) :=
  match pu with
  | .pure => lctx.paramsPure
  | .impure => lctx.paramsImpure

@[inline]
def LCtxModel.letDecls (lctx : LCtxModel) (pu : Purity) : Std.HashMap FVarId (LetDecl pu) :=
  match pu with
  | .pure => lctx.letDeclsPure
  | .impure => lctx.letDeclsImpure

@[inline]
def LCtxModel.funDecls (lctx : LCtxModel) (pu : Purity) : Std.HashMap FVarId (FunDecl pu) :=
  match pu with
  | .pure => lctx.funDeclsPure
  | .impure => lctx.funDeclsImpure

inductive PhaseModel where
  | base
  | mono
  | impure
deriving Inhabited, DecidableEq

@[reducible]
def PhaseModel.toPurity : PhaseModel → Purity
  | .base | .mono => .pure
  | .impure => .impure

structure AuxDeclCacheKeyModel where
  pu : Purity
  decl : Decl pu
deriving BEq

structure CompilerM.StateModel where
  lctx : LCtxModel := {}
  nextIdx : Nat := 1
  ngen : NameGenerator := {}
  env : Environment
  impureSigs : Std.HashMap Name (Signature .impure) := {}
  impureDecls : Std.HashMap Name (Decl .impure) := {}
  resultLayouts : Std.HashMap Name ResultLayout := {}
  auxDeclCache : List (AuxDeclCacheKeyModel × Name) := []

structure CompilerM.ContextModel where
  phase : PhaseModel
  config : ConfigOptions
deriving Inhabited

end Lean.Compiler.LCNF
