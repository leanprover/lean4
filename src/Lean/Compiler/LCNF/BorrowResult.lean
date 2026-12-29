/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Lean.Compiler.LCNF.Internalize
import Lean.Compiler.LCNF.PhaseExt
public import Lean.Compiler.LCNF.CompilerM
import Lean.EnvExtension

namespace Lean.Compiler.LCNF

open ImpureType

builtin_initialize borrowedResults : TagDeclarationExtension ←
  mkTagDeclarationExtension (asyncMode := .sync)

def workerName (name : Name) : Name :=
  (name.str "_borrowed").num 0

/-- Only use entry points certified by the compiler. A matching name alone is insufficient. -/
public def borrowedResult? (env : Environment) (name : Name) : Option Name := do
  let some _ := findExtEntry? env borrowedResults name
    (fun names n => guard (containsSortedName names n))
    (fun s n => guard (s.2.get.contains n)) | none
  -- Inlining can expose a private callee without exporting its worker.
  let worker := workerName name
  guard (getSigCore? env impureSigExt worker).isSome
  return worker

/--
A unary projection loop can return a reference into its argument without taking ownership.
Every variable in this fragment is the borrowed argument or a projection from it. A recursive
call must be in tail position so the same invariant holds on the next iteration.
-/
partial def borrowBody? (name : Name) (code : Code .impure) : Option (Code .impure) := do
  match code with
  | .let d k =>
    match d.value with
    | .oproj .. => return code.updateCont! (← borrowBody? name k)
    | .fap f args =>
      guard (f == name && k.isReturnOf d.fvarId)
      return .let { d with value := .fap (workerName f) args } k
    | _ => none
  | .cases c =>
    let alts ← c.alts.mapM fun alt => do
      return alt.updateCode (← borrowBody? name alt.getCode)
    return code.updateAlts! alts
  | .return .. | .unreach .. => return code
  | _ => none

/--
The worker runs the pre-RC body. Its arguments, intermediates and result are all borrowed.
Keep the ordinary entry point for callers that require ownership and for partial applications.
-/
public def mkBorrowedResult? (decl : Decl .impure) : CompilerM (Option (Decl .impure)) := do
  unless decl.recursive do return none
  let #[p] := decl.params | return none
  unless p.borrow && p.type.isPossibleRef && decl.type.isPossibleRef do return none
  let .code code@(.cases ..) := decl.value | return none
  let some body := borrowBody? decl.name code | return none
  let env ← getEnv
  let name := workerName decl.name
  unless env.contains decl.name && !env.contains name do return none
  let worker ← ({ decl with name, value := .code body }).internalize
  worker.saveImpure
  modifyEnv fun env =>
    let env := borrowedResults.addEntry env decl.name
    if (env.setExporting true).contains decl.name then setDeclPublic env name else env
  return some worker

end Lean.Compiler.LCNF
