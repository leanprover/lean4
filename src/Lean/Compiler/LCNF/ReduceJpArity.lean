/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.LCNF.InferType

public section

namespace Lean.Compiler.LCNF
/-!
Join point arity reduction.
-/
namespace ReduceJpArity

/--
The state records the free variables used by the code emitted so far. Free variables are unique and
a join point parameter is only in scope inside the join point's body, so after the body has been
reduced the parameter is used iff it is in the state. This avoids traversing the (possibly deeply
nested) body once per join point.
-/
abbrev ReduceM := ReaderT (FVarIdMap (Array Bool)) <| StateRefT FVarIdHashSet CompilerM

private def markUsedExpr (e : Expr) : ReduceM Unit :=
  modify (collectUsedAtExpr · e)

private def markUsedParams (ps : Array (Param .pure)) : ReduceM Unit :=
  ps.forM (markUsedExpr ·.type)

partial def reduce (code : Code .pure) : ReduceM (Code .pure) := do
  match code with
  | .let decl k =>
    modify (CodeDecl.collectUsed (.let decl) ·)
    return code.updateLet! decl (← reduce k)
  | .fun decl k =>
    let value ← reduce decl.value
    let decl ← decl.update' decl.type value
    markUsedExpr decl.type
    markUsedParams decl.params
    return code.updateFun! decl (← reduce k)
  | .jp decl k =>
    let value ← reduce decl.value
    let mut mask := #[]
    let mut paramsNew := #[]
    for param in decl.params.reverse do
      if (← get).contains param.fvarId then
        markUsedExpr param.type
        mask := mask.push true
        paramsNew := paramsNew.push param
      else
        eraseParam param
        mask := mask.push false
    mask := mask.reverse
    paramsNew := paramsNew.reverse
    if paramsNew.size != decl.params.size then
      let type ← mkForallParams paramsNew (← value.inferType)
      let decl ← decl.update type paramsNew value
      markUsedExpr decl.type
      let k ← withReader (·.insert decl.fvarId mask) (reduce k)
      return .jp decl k
    else
      let decl ← decl.update' decl.type value
      markUsedExpr decl.type
      return code.updateFun! decl (← reduce k)
  | .cases c =>
    modify (·.insert c.discr)
    markUsedExpr c.resultType
    let alts ← c.alts.mapMonoM fun alt => do
      markUsedParams alt.getParams
      return alt.updateCode (← reduce alt.getCode)
    return code.updateAlts! alts
  | .return .. | .unreach .. =>
    modify (code.collectUsed ·)
    return code
  | .jmp fvarId args =>
    if let some mask := (← read).get? fvarId then
      let mut argsNew := #[]
      for keep in mask, arg in args do
        if keep then
          argsNew := argsNew.push arg
      let code := Code.jmp fvarId argsNew
      modify (code.collectUsed ·)
      return code
    else
      modify (code.collectUsed ·)
      return code

end ReduceJpArity

open ReduceJpArity

/--
Try to reduce arity of join points
-/
def Decl.reduceJpArity (decl : Decl .pure) : CompilerM (Decl .pure) := do
  let value ← decl.value.mapCodeM reduce |>.run {} |>.run' {}
  return { decl with value }

-- TODO: This can be made Purity generic
def reduceJpArity (phase := Phase.base) : Pass :=
  phase.withPurityCheck .pure fun h =>
    .mkPerDeclaration `reduceJpArity phase (h ▸ Decl.reduceJpArity)

builtin_initialize
  registerTraceClass `Compiler.reduceJpArity (inherited := true)

end Lean.Compiler.LCNF
