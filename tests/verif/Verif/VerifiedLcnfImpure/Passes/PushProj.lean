/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

public import Verif.VerifiedLcnfImpure.Base.PassManager
public import Verif.VerifiedLcnfImpure.Base.Internalize
import all Lean.Compiler.LCNF.Basic

@[expose] public section

namespace Lean.Compiler.LCNF

/-!
This pass pushes projections into directly neighboring nested case statements.

Suppose we have an LCNF pure input that looks as follows:
```
cases a with
| alt1 p1 p2 =>
  cases b with
  | alt2 p3 p4 =>
    ...
  | alt3 p5 p6 =>
    ...
| ...
```
ToImpure will convert this into:
```
cases a with
| alt1 p1 p2 =>
  let p1 := proj[0] a;
  let p2 := proj[1] a;
  cases b with
  | alt2 p3 p4 =>
    let p3 := proj[0] b;
    let p4 := proj[1] b;
    ...
  | alt3 p5 p6 =>
    let p5 := proj[0] b;
    let p6 := proj[1] b;
    ...
| ...
```
Let's assume `p1` is used in both `alt2` and `alt3` and `p2` is used only in `alt3` then this pass
will convert the code into:
```
cases a with
| alt1 p1 p2 =>
  cases b with
  | alt2 p3 p4 =>
    let p1 := proj[0] a;
    let p3 := proj[0] b;
    let p4 := proj[1] b;
    ...
  | alt3 p5 p6 =>
    let p1 := proj[0] a;
    let p2 := proj[1] a;
    let p5 := proj[0] b;
    let p6 := proj[1] b;
    ...
| ...
```
This helps to avoid loading memory that is not actually required in all branches.

Note that unlike `floatLetIn`, this pass is willing to duplicate projections that are being pushed
around.


TODO: we suspect it might also help with reuse analysis, check this. This pass was ported from IR to
LCNF.
-/

mutual

def Cases.pushProjs (c : Cases .impure) (decls : Array (CodeDecl .impure)) (sinkPaps : Bool)
    (fuel : Nat) : CompilerM (Code .impure) := do
  let altsUsed := c.alts.map (·.getCode.collectUsed)
  let ctxUsed := ({} : FVarIdHashSet) |>.insert c.discr
  let firstPap := if sinkPaps then decls.findIdx (fun
    | .let d => (d.value matches .pap ..)
    | _ => false) else decls.size
  let (bs, alts) ← go decls c.alts altsUsed #[] ctxUsed firstPap true
  let fuel + 1 := fuel | throwError "`pushProj` ran out of fuel"
  let alts ← alts.mapMonoM (·.mapCodeM (Code.pushProj · sinkPaps fuel))
  let c := c.updateAlts alts
  return attachCodeDecls bs (.cases c)
termination_by (fuel, sizeOf c, 0)
where
  /-
  Here:
  - `decls` are the declarations that are still under consideration for being pushed into `alts`
  - `alts` are the alternatives of the current case arms,
  - `altsUsed` contains the used fvars per arm, both these sets and `alts` will be updated as we push
    things into them
  - `ctx` is the set of declarations that we decided not to push into any alt already
  - `ctxUsed` fulfills the same purpose as `altsUsed` for `ctx`
  -/
  go (decls : Array (CodeDecl .impure)) (alts : Array (Alt .impure)) (altsUsed : Array FVarIdHashSet)
      (ctx : Array (CodeDecl .impure)) (ctxUsed : FVarIdHashSet) (firstPap : Nat) (adjacent : Bool) :
      CompilerM (Array (CodeDecl .impure) × Array (Alt .impure)) :=
    if decls.isEmpty then
      return (ctx.reverse, alts)
    else
      let b := decls.back!
      let bs := decls.pop
      let skip := fun adjacent => go bs alts altsUsed (ctx.push b) (b.collectUsed ctxUsed) firstPap adjacent
      let stop := fun (_ : Unit) => do
        if bs.size <= firstPap then return (bs.push b ++ ctx.reverse, alts)
        skip false
      let push (fvar : FVarId) : CompilerM (Array (CodeDecl .impure) × Array (Alt .impure)) := do
        if !ctxUsed.contains fvar then
          let alts ← alts.mapIdxM fun i alt => alt.mapCodeM fun k => do
            if altsUsed[i]!.contains fvar then
              return attachCodeDecls #[b] k
            else
              return k
          let altsUsed := altsUsed.map fun used =>
            if used.contains fvar then
              b.collectUsed used
            else
              used
          go bs alts altsUsed ctx ctxUsed firstPap adjacent
        else
          skip adjacent
      match b with
      | .let decl =>
        match decl.value with
        | .uproj .. | .oproj .. | .sproj .. => if adjacent then push decl.fvarId else stop ()
        | .pap .. =>
          -- Capturing existing values does not read them. Delay the allocation
          -- across calls, before reset/reuse and RC fix the lifetimes of captures.
          if sinkPaps && altsUsed.countP (·.contains decl.fvarId) == 1 then push decl.fvarId
          else stop ()
        | _ => stop ()
      | _ => stop ()
  termination_by decls.size

def Code.pushProj (code : Code .impure) (sinkPaps : Bool) (fuel : Nat := code.casesDepth) :
    CompilerM (Code .impure) := do
  go code #[] fuel
termination_by (fuel, sizeOf code, 1)
where
  go (c : Code .impure) (decls : Array (CodeDecl .impure)) (fuel : Nat) : CompilerM (Code .impure) := do
    match c with
    | .letValues ps f args k => go k (decls.push (.letValues ps f args)) fuel
    | .let decl k => go k (decls.push (.let decl)) fuel
    | .jp decl k =>
      let decl ← decl.updateValue (← decl.value.pushProj sinkPaps fuel)
      go k (decls.push (.jp decl)) fuel
    | .oset fvarId i y k _ =>
      go k (decls.push (.oset fvarId i y)) fuel
    | .uset fvarId i y k _ =>
      go k (decls.push (.uset fvarId i y)) fuel
    | .sset fvarId i offset y ty k _ =>
      go k (decls.push (.sset fvarId i offset y ty)) fuel
    | .inc fvarId n check persistent k _ =>
      go k (decls.push (.inc fvarId n check persistent)) fuel
    | .dec fvarId n check persistent objs? k _ =>
      go k (decls.push (.dec fvarId n check persistent objs?)) fuel
    | .del fvarId k _ =>
      go k (decls.push (.del fvarId)) fuel
    | .setTag fvarId cidx k _ =>
      go k (decls.push (.setTag fvarId cidx)) fuel
    | .cases c => c.pushProjs decls sinkPaps fuel
    | .jmp .. | .returnValues .. | .return .. | .unreach .. =>
      return attachCodeDecls decls c
  termination_by (fuel, sizeOf c, 0)

end

def Decl.pushProj (sinkPaps : Bool) (decl : Decl .impure) : CompilerM (Decl .impure) := do
  let value ← decl.value.mapCodeM (·.pushProj sinkPaps)
  let decl := { decl with value }
  decl.internalize

public def pushProj (occurrence : Nat) : Pass :=
  Pass.mkPerDeclaration `pushProj .impure (Decl.pushProj (occurrence == 0)) occurrence

end Lean.Compiler.LCNF
