/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.LCNF.PassManager
import Lean.Compiler.LCNF.FVarUtil

namespace Lean.Compiler.LCNF

/-!
Delay a partial application until the only call that takes it as an argument.
For example, a closure passed to `runST` inside a join point can otherwise be allocated
even on paths that never jump there. Moving it before borrow inference lets those paths
use its captures without sharing them with the closure.
-/

namespace SinkClosures

structure Candidate where
  decl : LetDecl .impure
  depth : Nat
  used : Bool := false

abbrev Candidates := Std.HashMap FVarId Candidate

partial def maySink (code : Code .impure) (hasClosure := false) : Bool :=
  match code with
  | .let decl k =>
    maySink k (hasClosure || decl.value matches .pap ..)
  | .jp decl k => hasClosure || maySink decl.value false || maySink k false
  | .cases c => hasClosure || c.alts.any fun alt => maySink alt.getCode false
  | _ => false

def visit (depth : Nat) (isArg : Bool) (f : FVarId) : StateM Candidates Unit := do
  let some c := (← get)[f]? | return
  if isArg && !c.used && c.depth < depth then
    modify (·.insert f { c with used := true })
  else
    modify (·.erase f)

partial def scan (code : Code .impure) (depth : Nat) : StateM Candidates Unit := do
  match code with
  | .let decl k =>
    unless (← get).isEmpty do
      decl.value.forFVarM (visit depth (decl.value matches .fap ..))
    if let .pap _ args := decl.value then
      unless args.isEmpty do
        modify (·.insert decl.fvarId { decl, depth })
    scan k depth
  | .jp decl k =>
    scan decl.value (depth + 1)
    scan k depth
  | .cases c =>
    visit depth false c.discr
    for alt in c.alts do
      scan alt.getCode (depth + 1)
  | _ =>
    unless (← get).isEmpty do
      code.forFVarM (visit depth false)

partial def move (cs : Candidates) (code : Code .impure) : CompilerM (Code .impure) := do
  match code with
  | .let decl k =>
    let k ← move cs k
    if decl.value matches .pap .. then
      if let some c := cs[decl.fvarId]? then
        if c.used then return k
    let mut result := code.updateCont! k
    if let .fap _ args := decl.value then
      for arg in args do
        if let .fvar f := arg then
          if let some c := cs[f]? then
            result := .let c.decl result
    return result
  | .jp decl k =>
    let decl ← decl.updateValue (← move cs decl.value)
    return code.updateFun! decl (← move cs k)
  | .cases c =>
    let alts ← c.alts.mapMonoM (·.mapCodeM (move cs))
    return code.updateCases! c.resultType c.discr alts
  | _ => return code

def run (decl : Decl .impure) : CompilerM (Decl .impure) := do
  let .code code := decl.value | return decl
  unless maySink code do return decl
  let (_, cs) := (scan code 0).run {}
  unless cs.any (fun _ c => c.used) do return decl
  return { decl with value := .code (← move cs code) }

end SinkClosures

public def sinkClosures : Pass :=
  Pass.mkPerDeclaration `sinkClosures .impure SinkClosures.run

builtin_initialize
  registerTraceClass `Compiler.sinkClosures (inherited := true)

end Lean.Compiler.LCNF
