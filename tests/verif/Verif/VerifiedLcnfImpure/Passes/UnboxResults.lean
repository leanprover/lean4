/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public import Verif.VerifiedLcnfImpure.Base.PassManager
public import Verif.VerifiedLcnfImpure.Base.PhaseExt
public import Verif.VerifiedLcnfImpure.Base.FVarUtil
import all Lean.Compiler.LCNF.Basic

@[expose] public section

/-!
# Multiple return values

`ToImpure` records native result layouts for all mutually recursive functions before this
pass rewrites their calls. Ordinary `fap` and `return` instructions remain valid for functions
with multiple results. `EmitC` boxes the result of an ordinary call and unboxes the object
at an ordinary return. This pass eliminates these conversions where possible.

For a direct call `let r := f args` where `f` returns multiple values, we initially consider
`r` a candidate for splitting. A single escaping use requires a box at the call site.

| Use of `r`                                 | Remains a candidate? |
|--------------------------------------------|----------------------|
| `oproj[i] r` with a valid index            | Yes                  |
| `cases r` with compatible constructors     | Yes                  |
| `return r` with an identical result layout | Yes                  |
| `let x := g r`                             | No                   |
| `let xs := List.cons r xs`                 | No                   |
| `jmp j r`                                  | No                   |
| Captured by a closure                      | No                   |

Splitting results before reuse insertion avoids treating the eliminated constructor as a
source of reusable memory.
-/

namespace Lean.Compiler.LCNF
namespace UnboxResults

open ImpureType

abbrev Candidates := Std.HashMap FVarId ResultLayout

/-- Visit definitions before their uses. A single escaping use disqualifies a call. -/
def candidates (code : Code .impure) (result? : Option ResultLayout) : CompilerM Candidates := do
  let (_, s) ← code.forM visit |>.run ({} : Candidates)
  return s
where
  escape (x : FVarId) : StateT Candidates CompilerM Unit :=
    modify (·.erase x)

  visit (c : Code .impure) : StateT Candidates CompilerM Unit := do
    match c with
    | .let decl _ =>
      match decl.value with
      | .oproj i x =>
        if let some layout := (← get)[x]? then
          if i >= layout.numObjs then escape x
      | v =>
        v.forFVarM escape
        if let .fap f args := v then
          if !args.isEmpty && decl.type.isObj then
            if let some layout ← getResultLayout? f then
              modify (·.insert decl.fvarId layout)
    | .cases cs =>
      if let some layout := (← get)[cs.discr]? then
        for alt in cs.alts do
          if let .ctorAlt i _ := alt then
            if layout.ctors[i.cidx]? != some i.name then escape cs.discr
    | .return x =>
      if (← get)[x]? != result? then escape x
    | .jmp _ args => args.forM (Arg.forFVarM escape)
    | .uset x _ y _ | .sset x _ _ y _ _ => escape x; escape y
    | .jp .. | .unreach .. => pure ()
    | _ => unreachable!

structure State where
  results : Std.HashMap FVarId (Array (Param .impure)) := {}
  subst : FVarSubst .impure := {}

abbrev M := StateT State CompilerM

def transform (code : Code .impure) (result? : Option ResultLayout) :
    CompilerM (Code .impure) := do
  let calls ← candidates code result?
  if calls.isEmpty && result?.isNone then return code
  let (code, s) ← go calls code |>.run {}
  if s.subst.isEmpty then return code
  replaceFVars code s.subst true
where
  go (calls : Candidates) (c : Code .impure) : M (Code .impure) := do
    match c with
    | .let decl k =>
      match decl.value with
      | .ctor i args =>
        if let some layout := result? then
          if k.isReturnOf decl.fvarId && layout.ctors[i.cidx]? == some i.name then
            let tag ← mkLetDecl (← mkFreshBinderName `tag) ImpureType.uint8 (.lit (.uint8 i.cidx.toUInt8))
            eraseLetDecl decl
            return .let tag (.returnValues (args.push (.fvar tag.fvarId)))
      | .fap f args =>
        if let some layout := calls[decl.fvarId]? then
          let ps ← layout.types.mapM fun ty => mkAuxParam (pu := .impure) ty
          modify fun s => { s with results := s.results.insert decl.fvarId ps }
          eraseLetDecl decl
          return .letValues ps f args (← go calls k)
      | .oproj i x =>
        if let some ps := (← get).results[x]? then
          modify fun s => { s with subst := s.subst.insert decl.fvarId ps[i]!.toArg }
          eraseLetDecl decl
          return ← go calls k
      | _ => pure ()
      return c.updateCont! (← go calls k)
    | .return x =>
      if let some ps := (← get).results[x]? then
        return .returnValues (ps.map Param.toArg)
      return c
    | .cases cs =>
      let alts ← cs.alts.mapMonoM (·.mapCodeM (go calls))
      if let some ps := (← get).results[cs.discr]? then
        -- The discriminant is now a scalar. Never reset it or derive borrows from it.
        let alts := alts.map fun
          | .ctorAlt i k => .ctorAlt { i with size := 0 } k
          | .default k => .default k
        return .cases ⟨``UInt8, cs.resultType, ps.back!.fvarId, alts⟩
      return c.updateAlts! alts
    | .jp decl k =>
      let decl ← decl.updateValue (← go calls decl.value)
      return c.updateFun! decl (← go calls k)
    | .uset (k := k) .. | .sset (k := k) .. => return c.updateCont! (← go calls k)
    | .jmp .. | .unreach .. => return c
    | _ => unreachable!
  termination_by sizeOf c

end UnboxResults

public def unboxResults : Pass :=
  .mkPerDeclaration `unboxResults .impure fun decl => do
    unless (← getConfig).unboxResults do return decl
    let layout? ← getResultLayout? decl.name
    let value ← decl.value.mapCodeM (UnboxResults.transform · layout?)
    return { decl with value }

end Lean.Compiler.LCNF
