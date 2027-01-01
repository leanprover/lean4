module

public import Verif.VerifiedLcnfImpure.Passes.SimpCase
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.GrindAttr

/-!
Pure specifications of the monadic functions of `simpCase`. The `CompilerM` effects of the pass only
erase dropped code from the local context, so the code it produces is a pure function of its input.
`Proofs/Infra/Passes/SimpCase/Pass.lean` shows that the pass computes these functions, and
`Proofs/Infra/Passes/SimpCase/Sem.lean` shows that they refine the Impure-level semantics.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.SimpCaseSpec

def addDefaultAlt (alts : Array (Alt .impure)) : Array (Alt .impure) :=
  if alts.size <= 1 || alts.any (· matches .default ..) then
    alts
  else
    let (max, noccs) := getMaxOccs alts
    if noccs == 1 then
      alts
    else
      (alts.filter (! Code.alphaEqv ·.getCode max.getCode)).push (.default max.getCode)

def simplifyCases (c : Cases .impure) : Code .impure :=
  let alts := addDefaultAlt (filterUnreachable c.alts)
  if alts.size == 0 then
    .unreach c.resultType
  else if h : alts.size = 1 then
    alts[0].getCode
  else
    .cases <| c.updateAlts alts

def Code.simpCase (code : Code .impure) : Code .impure :=
  match code with
  | .cases c =>
    simplifyCases (c.updateAlts (c.alts.attach.map fun ⟨alt, _⟩ =>
      alt.updateCode (Code.simpCase alt.getCode)))
  | .jp decl k =>
    .jp ⟨decl.fvarId, decl.binderName, decl.params, decl.type, Code.simpCase decl.value⟩
      (Code.simpCase k)
  | .returnValues .. | .return .. | .jmp .. | .unreach .. =>
    code
  | .letValues _ _ _ k _
  | .let _ k
  | .uset (k := k) ..
  | .sset (k := k) ..
  | .inc (k := k) ..
  | .dec (k := k) ..
  | .setTag (k := k) ..
  | .del (k := k) ..
  | .oset (k := k) .. =>
    Code.updateCont! code (Code.simpCase k)
  | .fun .. => code
termination_by sizeOf code

/-! ## The graph of `Code.simpCase` -/

mutual

/--
`Code.SC c c'` holds iff `Code.simpCase c = c'`: one rule per case of the pass. A `cases` simplifies
its alternatives first.
-/
inductive Code.SC : Code .impure → Code .impure → Prop
  | cases {tn rt d alts alts'}
    : Alts.SC alts alts' → Code.SC (.cases ⟨tn, rt, d, ⟨alts⟩⟩) (simplifyCases ⟨tn, rt, d, ⟨alts'⟩⟩)
  | jp {j bn ps ty b b' k k'}
    : Code.SC b b' → Code.SC k k' → Code.SC (.jp ⟨j, bn, ps, ty, b⟩ k) (.jp ⟨j, bn, ps, ty, b'⟩ k')
  | let_ {decl k k'} : Code.SC k k' → Code.SC (.let decl k) (.let decl k')
  | letValues {ps f as k k' h} : Code.SC k k' → Code.SC (.letValues ps f as k h) (.letValues ps f as k' h)
  | oset {x i y k k' h} : Code.SC k k' → Code.SC (.oset x i y k h) (.oset x i y k' h)
  | uset {x i y k k' h} : Code.SC k k' → Code.SC (.uset x i y k h) (.uset x i y k' h)
  | sset {x i o y ty k k' h} : Code.SC k k' → Code.SC (.sset x i o y ty k h) (.sset x i o y ty k' h)
  | setTag {x i k k' h} : Code.SC k k' → Code.SC (.setTag x i k h) (.setTag x i k' h)
  | inc {x n c p k k' h} : Code.SC k k' → Code.SC (.inc x n c p k h) (.inc x n c p k' h)
  | dec {x n c p o k k' h} : Code.SC k k' → Code.SC (.dec x n c p o k h) (.dec x n c p o k' h)
  | del {x k k' h} : Code.SC k k' → Code.SC (.del x k h) (.del x k' h)
  | ret {x} : Code.SC (.return x) (.return x)
  | returnValues {as h} : Code.SC (.returnValues as h) (.returnValues as h)
  | jmp {j as} : Code.SC (.jmp j as) (.jmp j as)
  | unreach {ty} : Code.SC (.unreach ty) (.unreach ty)

/-- `Code.SC` on the code of each alternative. -/
inductive Alts.SC : List (Alt .impure) → List (Alt .impure) → Prop
  | nil : Alts.SC [] []
  | ctor {info k k' h as as'}
    : Code.SC k k' → Alts.SC as as' → Alts.SC (.ctorAlt info k h :: as) (.ctorAlt info k' h :: as')
  | default {k k' as as'}
    : Code.SC k k' → Alts.SC as as' → Alts.SC (.default k :: as) (.default k' :: as')

end

def Decl.simpCase (decl : Decl .impure) : Decl .impure := {
  decl with
  value := decl.value.mapCode Code.simpCase
}

end Lean.Compiler.LCNF.SimpCaseSpec
