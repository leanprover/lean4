module

public import Verif.VerifiedLcnfImpure.Passes.PushProj
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Internalize
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
import all Lean.Compiler.LCNF.Basic

/-!
Specification of `pushProj`. The pass first pushes projections into `cases` alternatives, which is a
pure function of the code (`PushProjSpec.Decl.pushProj`), and then internalizes the result, which
renames every parameter and binder to a fresh variable taken from the name generator. So the output
is related to the input by `PushProjSpec.Rel`: it is a consistent renaming of the pure result, with
pairwise distinct new variables. The pure result binds the same variable in every alternative that a
projection is pushed into, so it is not hygienic itself; internalization restores unique binders.

The pure functions keep the declarations pushed into each alternative separately (`pushed`) and
recurse into the original alternatives with these declarations as the initial context, instead of
recursing into the alternatives with the declarations attached as the pass does. This makes them
structurally recursive.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec

/--
`Cases.pushProjs.go`, with the declarations pushed into alternative `i` collected in `pushed[i]`
(outermost first) instead of being attached to its code.
-/
def pushProjsGo (sinkPaps : Bool)
    (decls : Array (CodeDecl .impure)) (pushed : Array (Array (CodeDecl .impure)))
    (altsUsed : Array FVarIdHashSet) (ctx : Array (CodeDecl .impure)) (ctxUsed : FVarIdHashSet)
    (firstPap : Nat) (adjacent : Bool)
    : Array (CodeDecl .impure) × Array (Array (CodeDecl .impure)) :=
  if decls.isEmpty then
    (ctx.reverse, pushed)
  else
    let b := decls.back!
    let bs := decls.pop
    let skip (adjacent : Bool) :=
      pushProjsGo sinkPaps bs pushed altsUsed (ctx.push b) (b.collectUsed ctxUsed) firstPap adjacent
    let stop :=
      if bs.size <= firstPap then
        (bs.push b ++ ctx.reverse, pushed)
      else
        skip false
    let push (fvar : FVarId) :=
      if ! ctxUsed.contains fvar then
        let pushed :=
          pushed.mapIdx fun i ds => if altsUsed[i]!.contains fvar then #[b] ++ ds else ds
        let altsUsed :=
          altsUsed.map fun used => if used.contains fvar then b.collectUsed used else used
        pushProjsGo sinkPaps bs pushed altsUsed ctx ctxUsed firstPap adjacent
      else
        skip adjacent
    match b with
    | .let decl =>
      match decl.value with
      | .uproj .. | .oproj .. | .sproj .. => if adjacent then push decl.fvarId else stop
      | .pap .. =>
        if sinkPaps && altsUsed.countP (·.contains decl.fvarId) == 1 then push decl.fvarId
        else stop
      | _ => stop
    | _ => stop
termination_by decls.size

mutual

/-- `Code.pushProj.go`: `decls` are the declarations preceding `c` that are not yet attached. -/
def Code.pushProjGo (sinkPaps : Bool) (c : Code .impure) (decls : Array (CodeDecl .impure))
    : Code .impure :=
  match c with
  | .letValues ps f args k _ => Code.pushProjGo sinkPaps k (decls.push (.letValues ps f args))
  | .let decl k => Code.pushProjGo sinkPaps k (decls.push (.let decl))
  | .jp decl k =>
    Code.pushProjGo sinkPaps k
      (decls.push (.jp
        ⟨decl.fvarId, decl.binderName, decl.params, decl.type,
          Code.pushProjGo sinkPaps decl.value #[]⟩))
  | .oset fvarId i y k _ =>
    Code.pushProjGo sinkPaps k (decls.push (.oset fvarId i y))
  | .uset fvarId i y k _ =>
    Code.pushProjGo sinkPaps k (decls.push (.uset fvarId i y))
  | .sset fvarId i offset y ty k _ =>
    Code.pushProjGo sinkPaps k (decls.push (.sset fvarId i offset y ty))
  | .inc fvarId n check persistent k _ =>
    Code.pushProjGo sinkPaps k (decls.push (.inc fvarId n check persistent))
  | .dec fvarId n check persistent objs? k _ =>
    Code.pushProjGo sinkPaps k (decls.push (.dec fvarId n check persistent objs?))
  | .del fvarId k _ => Code.pushProjGo sinkPaps k (decls.push (.del fvarId))
  | .setTag fvarId cidx k _ => Code.pushProjGo sinkPaps k (decls.push (.setTag fvarId cidx))
  | .cases c => Cases.pushProjs sinkPaps c decls
  | .jmp .. | .returnValues .. | .return .. | .unreach .. => attachCodeDecls decls c
termination_by sizeOf c

def firstPapIdx (sinkPaps : Bool) (decls : Array (CodeDecl .impure)) : Nat :=
  if sinkPaps then decls.findIdx (fun
    | .let d => (d.value matches .pap ..)
    | _ => false) else decls.size

/-- `Cases.pushProjs`: the alternative `i` continues with `pushed[i]` as its initial context. -/
def Cases.pushProjs (sinkPaps : Bool) (c : Cases .impure) (decls : Array (CodeDecl .impure))
    : Code .impure :=
  let altsUsed := c.alts.map (·.getCode.collectUsed)
  let ctxUsed := ({} : FVarIdHashSet) |>.insert c.discr
  let r := pushProjsGo sinkPaps decls (c.alts.map fun _ => #[]) altsUsed #[] ctxUsed
    (firstPapIdx sinkPaps decls) true
  attachCodeDecls r.1 <| .cases <| c.updateAlts <|
    c.alts.attach.mapIdx fun i ⟨alt, _⟩ =>
      alt.updateCode (Code.pushProjGo sinkPaps alt.getCode r.2[i]!)
termination_by sizeOf c
decreasing_by exact Nat.lt_trans (Alt.sizeOf_getCode_lt alt) (Cases.sizeOf_lt_of_mem ‹_›)

end

def Code.pushProj (sinkPaps : Bool) (code : Code .impure) : Code .impure :=
  Code.pushProjGo sinkPaps code #[]

/-- The declaration after pushing projections, before internalization. -/
def Decl.pushProj (sinkPaps : Bool) (decl : Decl .impure) : Decl .impure := {
  decl with
  value := decl.value.mapCode (Code.pushProj sinkPaps)
}

/--
The relation between an input declaration of `Decl.pushProj` and its output: the output is a
consistent renaming of the pure result, with pairwise distinct new variables.
-/
def Rel (sinkPaps : Bool) (decl decl' : Decl .impure) : Prop :=
  InternalizeSpec.Decl.Renames (Decl.pushProj sinkPaps decl) decl'

end Lean.Compiler.LCNF.PushProjSpec
