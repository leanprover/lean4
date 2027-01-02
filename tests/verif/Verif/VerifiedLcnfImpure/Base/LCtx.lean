/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public import Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Basic
public import Verif.VerifiedLcnfImpure.Base.Termination
public import Lean.Compiler.LCNF.Semantics.Base

@[expose] public section

namespace Lean.Compiler.LCNF

abbrev LCtx := LCtxModel

def LCtxModel.addParam (lctx : LCtxModel) (param : Param pu) : LCtxModel :=
  match pu with
  | .pure => { lctx with paramsPure := lctx.paramsPure.insert param.fvarId param }
  | .impure => { lctx with paramsImpure := lctx.paramsImpure.insert param.fvarId param }

def LCtxModel.addLetDecl (lctx : LCtxModel) (letDecl : LetDecl pu) : LCtxModel :=
  match pu with
  | .pure => { lctx with letDeclsPure := lctx.letDeclsPure.insert letDecl.fvarId letDecl }
  | .impure => { lctx with letDeclsImpure := lctx.letDeclsImpure.insert letDecl.fvarId letDecl }

def LCtxModel.addFunDecl (lctx : LCtxModel) (funDecl : FunDecl pu) : LCtxModel :=
  match pu with
  | .pure => { lctx with funDeclsPure := lctx.funDeclsPure.insert funDecl.fvarId funDecl }
  | .impure => { lctx with funDeclsImpure := lctx.funDeclsImpure.insert funDecl.fvarId funDecl }

def LCtxModel.eraseParam (lctx : LCtxModel) (param : Param pu) : LCtxModel :=
  match pu with
  | .pure => { lctx with paramsPure := lctx.paramsPure.erase param.fvarId }
  | .impure => { lctx with paramsImpure := lctx.paramsImpure.erase param.fvarId }

def LCtxModel.eraseParams (lctx : LCtxModel) (ps : Array (Param pu)) : LCtxModel :=
  match pu with
  | .pure => { lctx with paramsPure := ps.foldl (init := lctx.paramsPure) fun params p => params.erase p.fvarId }
  | .impure => { lctx with paramsImpure := ps.foldl (init := lctx.paramsImpure) fun params p => params.erase p.fvarId }

def LCtxModel.eraseLetDecl (lctx : LCtxModel) (decl : LetDecl pu) : LCtxModel :=
  match pu with
  | .pure => { lctx with letDeclsPure := lctx.letDeclsPure.erase decl.fvarId }
  | .impure => { lctx with letDeclsImpure := lctx.letDeclsImpure.erase decl.fvarId }

mutual
  def LCtxModel.eraseFunDecl (lctx : LCtxModel) (decl : FunDecl pu) (recursive := true) : LCtxModel :=
    let lctx :=
      match pu with
      | .pure => { lctx with funDeclsPure := lctx.funDeclsPure.erase decl.fvarId }
      | .impure => { lctx with funDeclsImpure := lctx.funDeclsImpure.erase decl.fvarId }
    if recursive then
      eraseCode decl.value <| eraseParams lctx decl.params
    else
      lctx
  termination_by sizeOf decl

  def LCtxModel.eraseAlts (alts : Array (Alt pu)) (lctx : LCtxModel) : LCtxModel :=
    alts.foldl (init := lctx) fun lctx alt =>
      match _h : alt with
      | .default k => eraseCode k lctx
      | .alt _ ps k _ => eraseCode k <| eraseParams lctx ps
      | .ctorAlt _ k _ => eraseCode k lctx
  termination_by sizeOf alts

  def LCtxModel.eraseCode (code : Code pu) (lctx : LCtxModel) : LCtxModel :=
    match code with
    | .letValues ps _ _ k _ => eraseCode k (lctx.eraseParams ps)
    | .returnValues .. => lctx
    | .let decl k => eraseCode k <| lctx.eraseLetDecl decl
    | .jp decl k | .fun decl k _ => eraseCode k <| eraseFunDecl lctx decl
    | .cases c => eraseAlts c.alts lctx
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .inc (k := k) ..
    | .dec (k := k) .. | .del (k := k) .. | .setTag (k := k) .. =>
      eraseCode k lctx
    | .return .. | .jmp .. | .unreach .. => lctx
  termination_by sizeOf code
end

/--
Convert a LCNF local context into a regular Lean local context.
-/
def LCtxModel.toLocalContext (lctx : LCtxModel) (pu : Purity) : LocalContext := Id.run do
  let mut result := {}
  for (_, param) in lctx.params pu do
    result := result.addDecl (.cdecl 0 param.fvarId param.binderName param.type .default .default)
  for (_, decl) in lctx.letDecls pu do
    result := result.addDecl (.ldecl 0 decl.fvarId decl.binderName decl.type decl.value.toExpr true .default)
  for (_, decl) in lctx.funDecls pu do
    result := result.addDecl (.cdecl 0 decl.fvarId decl.binderName decl.type .default .default)
  return result

end Lean.Compiler.LCNF
