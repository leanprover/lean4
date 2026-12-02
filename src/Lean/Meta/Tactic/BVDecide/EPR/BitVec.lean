/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module
prelude
public import Lean.Meta.Tactic.BVDecide.EPR.Basic
public import Std.Tactic.BVDecide.Syntax
import Std.Tactic.BVDecide.EPR.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Lean.Meta.Sym.Simp.Rewrite
import Lean.Meta.Sym.AbstractS
import Lean.Meta.AppBuilder
import Lean.Util.ForEachExpr
import Init.Data.Range.Polymorphic.Iterators

/-!
This module performs the translation from a regular `EprProblem` to an BitVec encoded
`EprBvProblem`.
-/

namespace Lean.Meta.Tactic.BVDecide.EPR

/--
The `BitVec` encoding of a term of a sort.
-/
structure EncodedTerm where
  /--
  The sort the term belongs to.
  -/
  sort : SortId
  /--
  The `BitVec` expression that encodes the term.
  -/
  bv : Expr
  /--
  A proof that `bv` decodes to the term: `toSort bv = term`.
  -/
  decodeProof : Expr
  /--
  A proof that `bv` is in the image of the encoding: `InImage bv`.
  -/
  imageProof : Expr
  deriving Inhabited

structure TranslateCtx where
  /--
  Information about the predicates used in the problem.
  -/
  predInfo : Std.HashMap Expr BvPredInfo
  /--
  Information about the sorts used in the problem.
  -/
  sortInfo : Std.HashMap SortId BvSortInfo
  /--
  A map from sort elements to their sort. Note that this does not include quantified variables.
  -/
  sortMap : Std.HashMap Expr SortId
  /--
  The encodings of the terms that stand for the quantified variables of the current fact.
  -/
  varMap : Std.HashMap Expr EncodedTerm := {}

namespace TranslateCtx

/--
The encoding of `e` if it is an element of a sort or stands for a quantified variable.
-/
def encode? (ctx : TranslateCtx) (e : Expr) : Option EncodedTerm := do
  if let some encoding := ctx.varMap[e]? then
    return encoding
  let sort ← ctx.sortMap[e]?
  let sortInfo := ctx.sortInfo[sort]!
  let memProof ← sortInfo.elemListMemProofs[e]?
  return {
    sort
    bv := sortInfo.appToBv e
    decodeProof := sortInfo.mkDecodeProof e memProof
    imageProof := sortInfo.mkImageProof e memProof
  }

end TranslateCtx

def translateAtom (ctx : TranslateCtx) : Sym.Simp.Simproc := fun e => do
  match_expr e with
  | Std.Tactic.BVDecide.Bool.ofProp _p => return .rfl (done := true)
  | Eq α lhs rhs =>
    if α.isProp then
      let resExpr ← Sym.share <| mkIff lhs rhs
      let resProof := mkApp3 (mkConst ``propext) e resExpr (mkApp2 (mkConst ``eq_iff_iff) lhs rhs)
      return .step resExpr resProof
    else
      let some lhsEnc := ctx.encode? lhs | return .rfl
      let some rhsEnc := ctx.encode? rhs | return .rfl
      let sortInfo := ctx.sortInfo[lhsEnc.sort]!
      let resExpr ← Sym.share <|
        mkApp3 (mkConst ``Eq [1]) sortInfo.bvType lhsEnc.bv rhsEnc.bv
      let resProof :=
        mkAppN (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.eq_eq_of_toSortAux_eq [sortInfo.level]) #[
          α,
          toExpr sortInfo.width,
          sortInfo.elemList,
          sortInfo.elemListLt,
          sortInfo.default,
          lhs,
          rhs,
          lhsEnc.bv,
          rhsEnc.bv,
          lhsEnc.decodeProof,
          rhsEnc.decodeProof,
          lhsEnc.imageProof,
          rhsEnc.imageProof
        ]
      return .step resExpr resProof (done := true)
  | Std.Tactic.BVDecide.EPR.BitVec.toBvAux _ _ _ _ =>
    -- fast path so we avoid visiting the membership list.
    return .rfl (done := true)
  | _ =>
    if e.isFVar then
      unless (← e.fvarId!.getType).isProp do return .rfl
      let resExpr ← Sym.share <|
        mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
          (mkApp (mkConst ``Std.Tactic.BVDecide.Bool.ofProp) e) (toExpr true)
      let resProof := mkApp (mkConst ``Std.Tactic.BVDecide.Bool.eq_ofProp_eq_true) e
      return .step resExpr resProof (done := true)
    else
      e.withApp fun pred args => do
        let some predInfo := ctx.predInfo[pred]? | return .rfl
        if args.size != predInfo.argumentSorts.size then return .rfl
        let mut resExpr := predInfo.bvPred
        let mut resProof := predInfo.eqThm
        for arg in args do
          let some argEnc := ctx.encode? arg | return .rfl
          resExpr := mkApp resExpr argEnc.bv
          resProof := mkApp3 resProof arg argEnc.bv argEnc.decodeProof
        if predInfo.encoding == .prop then
          resExpr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) resExpr (toExpr true)
        return .step (← Sym.share resExpr) resProof (done := true)

structure TranslateState where
  simpCache : Sym.Simp.Cache := {}
  /--
  The elements of each sort that occur in the facts translated so far.
  -/
  introduced : Std.HashMap SortId IntroducedElements := {}

abbrev TranslateExprM := ReaderT TranslateCtx StateRefT TranslateState Sym.SymM

namespace TranslateExprM

def run (ctx : TranslateCtx) (x : TranslateExprM α) : Sym.SymM α := do
  StateRefT'.run' (ReaderT.run x ctx) {}

@[inline]
def withVarMap (varMap : Std.HashMap Expr EncodedTerm) (x : TranslateExprM α) : TranslateExprM α :=
  withReader (fun ctx => { ctx with varMap }) do
    x

@[inline]
def getSortInfo (sort : SortId) : TranslateExprM BvSortInfo := do
  return (← read).sortInfo[sort]!

def translateProp (type value : Expr) : TranslateExprM (Expr × Expr) := do
  /-
  Re-using this cache across multiple quantifiers is sound as long as FVarId's created by
  telescopes remain unique. This is because the only thing affected by the quantifier dependent part
  of the context we pass into `translateAtom` is the rewriting of free variables.
  -/
  let methods := { pre := translateAtom (← read) }
  let simpState := { persistentCache := ← takeSimpCache }
  let (res, s) ← Sym.Simp.SimpM.run (methods := methods) (s := simpState) do
    Sym.Simp.simp type
  modify fun st => { st with simpCache := s.persistentCache }
  match res with
  | .rfl .. => return (type, value)
  | .step type' proof .. => return (type', mkApp4 (mkConst ``Eq.mp [0]) type type' proof value)
where
  takeSimpCache : TranslateExprM Sym.Simp.Cache := do
    modifyGet fun s => (s.simpCache, { s with simpCache := {} })

def introduce (sort : SortId) (element : Expr) : TranslateExprM Unit := do
  let sortInfo ← getSortInfo sort
  let some memProof := sortInfo.elemListMemProofs[element]?
    | throwError m!"Failed to find a membership proof for {element}, this is a bug."
  let elem := {
    bv := ← Sym.share <| sortInfo.appToBv element
    imageProof := sortInfo.mkImageProof element memProof
    display := element
  }
  modify fun s =>
    { s with introduced := s.introduced.alter sort fun elems => some ((elems.getD {}).insert elem) }

/--
Introduce the elements of sorts that occur in `e`.
-/
def introduceOccurring (e : Expr) : TranslateExprM Unit := do
  let sortMap := (← read).sortMap
  e.forEach' fun e => do
    let some sort := sortMap[e]? | return true
    introduce sort e
    return false

end TranslateExprM

def translateGround (hyp : Normalize.Hyp) : TranslateExprM Normalize.Hyp := do
  TranslateExprM.introduceOccurring hyp.type
  let (type, value) ← TranslateExprM.translateProp hyp.type hyp.value
  return { hyp with type, value }

/--
Translate a fact `∀ (x₁ : α₁) ... (xₙ : αₙ), body x₁ ... xₙ` into
```
∀ (v₁ : BitVec w₁) ... (vₙ : BitVec wₙ), InImage .. v₁ → ... → InImage .. vₙ → body' v₁ ... vₙ
```
-/
def translateQuantified (hyp : QuantifiedFact) : TranslateExprM BvQuantifiedFact := do
  TranslateExprM.introduceOccurring hyp.hyp.type
  forallBoundedTelescope hyp.hyp.type hyp.boundSorts.size fun xs body => do
    assert! xs.size == hyp.boundSorts.size
    let infos ← hyp.boundSorts.mapM TranslateExprM.getSortInfo
    let mut bvDecls := #[]
    for x in xs, info in infos do
      bvDecls := bvDecls.push (← x.fvarId!.getUserName, ← Sym.share info.bvType)
    withLocalDeclsDND bvDecls fun vs => do
      let imgDecls ← vs.zipWithM (bs := infos) fun v info =>
        return (Name.anonymous, ← Sym.share (info.mkInImage v))
      withLocalDeclsDND imgDecls fun imgs => do
        let mut terms := Array.emptyWithCapacity vs.size
        let mut varMap := {}
        for v in vs, img in imgs, info in infos, sort in hyp.boundSorts do
          let term ← Sym.share (info.appToSort v)
          let decodeProof := mkApp2 (mkConst ``Eq.refl [.succ info.level]) info.type term
          terms := terms.push term
          varMap := varMap.insert term { sort, bv := v, decodeProof, imageProof := img }
        let body ← Sym.shareCommon (body.replaceFVars xs terms)
        let (body, bodyProof) ← TranslateExprM.withVarMap varMap do
          TranslateExprM.translateProp body (mkAppN hyp.hyp.value terms)
        let resExpr ← Sym.mkForallFVarsS (vs ++ imgs) body
        let resProof ← mkLambdaFVars (vs ++ imgs) bodyProof
        return { hyp with hyp.type := resExpr, hyp.value := resProof }

def translatePreds (preds : Std.HashMap Expr PredInfo) (sortInfos : Std.HashMap SortId BvSortInfo) :
    Sym.SymM (Std.HashMap Expr BvPredInfo) := do
  let mut newInfos := {}
  for (pred, predInfo) in preds do
    if predInfo.argumentSorts.size > Std.Tactic.BVDecide.EPR.BitVec.maxToBvPredArity then
      throwError m!"EPR predicates with more than {Std.Tactic.BVDecide.EPR.BitVec.maxToBvPredArity} arguments are not supported yet: {pred}"
    if predInfo.argumentSorts.isEmpty then
      throwError m!"EPR predicates should not have arity 0"
    let (bvPredBase, eqBase) :=
      match predInfo.encoding with
      | .prop => Std.Tactic.BVDecide.EPR.BitVec.toBvPredPropDecls[predInfo.argumentSorts.size - 1]!
      | .bool => Std.Tactic.BVDecide.EPR.BitVec.toBvPredBoolDecls[predInfo.argumentSorts.size - 1]!
    let levels := predInfo.argumentSorts.map (sortInfos[·]!.level) |>.toList
    let mut bvPred := mkConst bvPredBase levels
    let mut eqThm := mkConst eqBase levels
    for sort in predInfo.argumentSorts do
      let sortInfo := sortInfos[sort]!
      bvPred := mkApp4 bvPred sortInfo.type (toExpr sortInfo.width) sortInfo.elemList sortInfo.default
      eqThm := mkApp4 eqThm sortInfo.type (toExpr sortInfo.width) sortInfo.elemList sortInfo.default
    bvPred ← Sym.share <| mkApp bvPred pred
    eqThm := mkApp eqThm pred
    newInfos := newInfos.insert pred { predInfo with bvPred, eqThm }
  return newInfos

def translateSorts (sorts : Std.HashMap SortId SortInfo)
    (symBreak : Elab.Tactic.BVDecide.EprSymBreak) :
    Sym.SymM (Std.HashMap SortId BvSortInfo × Array Normalize.Hyp) := do
  let mut bvSortInfo := Std.HashMap.emptyWithCapacity sorts.size
  let mut facts := #[]
  for (sortId, sortInfo) in sorts do
    let width := sortInfo.card.log2 + 1
    let elemList ← Sym.share <| ← mkListLit sortInfo.type sortInfo.elements.toList
    let elemListLength ← mkAppM ``List.length #[elemList]
    let elemListLt ← mkDecideProof (← mkLt elemListLength (toExpr (2^width)))
    let elemListLength ← mkDecideProof (← mkEq elemListLength sortInfo.cardExpr)
    let toBv ← Sym.share <| mkApp3 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toBvAux [sortInfo.level]) sortInfo.type (toExpr width) elemList
    let toSort ← Sym.share <| mkApp4 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toSortAux [sortInfo.level]) sortInfo.type (toExpr width) elemList sortInfo.default
    let inImage ← Sym.share <| mkApp3 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.InImage [sortInfo.level]) sortInfo.type (toExpr width) elemList
    let bvLit (n : Nat) : Expr := toExpr (BitVec.ofNat width n)
    let mkFact (type value : Expr) : Normalize.Hyp :=
      { name := .anonymous, type, value, source := .epr }
    let mut elemListMemProofs := {}
    for idx in 0...sortInfo.card do
      let element := sortInfo.elements[idx]!
      let idxLt ← mkDecideProof (← mkLt (toExpr idx) sortInfo.cardExpr)
      let getElemEq ← mkAppM ``eagerReduce #[← mkEqRefl element]
      let memProof :=
        mkApp6 (mkConst ``List.mem_of_getElem [sortInfo.level])
          sortInfo.type
          elemList
          (toExpr idx)
          idxLt
          element
          getElemEq
      elemListMemProofs := elemListMemProofs.insert element memProof
      if symBreak matches .off then
        let type ← Sym.share <| ← mkLt (mkApp toBv element) (bvLit sortInfo.elements.size)
        let proof :=
          mkApp6 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toBvAux_lt_ofNat_length_of_mem [sortInfo.level])
            sortInfo.type
            (toExpr width)
            elemList
            elemListLt
            element
            memProof
        facts := facts.push <| mkFact type proof
      if symBreak matches .simple | .full then
        let type ← Sym.share <| ← mkLE (mkApp toBv element) (bvLit idx)
        let proof :=
          mkApp8 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toBvAux_le_ofNat_of_getElem_eq [sortInfo.level])
            sortInfo.type
            (toExpr width)
            elemList
            elemListLt
            element
            (toExpr idx)
            idxLt
            getElemEq
        facts := facts.push <| mkFact type proof
      if symBreak matches .full && idx != 0 then
        let thm :=
          mkApp8 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toBvAux_ne_of_toBvAux_lt [sortInfo.level])
            sortInfo.type
            (toExpr width)
            elemList
            elemListLt
            element
            (toExpr idx)
            idxLt
            getElemEq
        let premise ← mkLt (mkApp toBv element) (bvLit idx)
        for k in (idx + 1)...sortInfo.card do
          let later := sortInfo.elements[k]!
          let conclusion := mkNot (mkApp3 (mkConst ``Eq [1]) (toTypeExpr (BitVec width)) (mkApp toBv later) (bvLit idx))
          let type ← Sym.share <| ← mkArrow premise conclusion
          facts := facts.push <| mkFact type (mkApp thm later)
    let sortInfo :=
      { sortInfo with width, toBv, elemList, elemListLt, elemListLength, elemListMemProofs, toSort, inImage }
    bvSortInfo := bvSortInfo.insert sortId sortInfo
  return (bvSortInfo, facts)

public def epr2BitVec (problem : EprProblem) (g : MVarId)
    (symBreak : Elab.Tactic.BVDecide.EprSymBreak) : Sym.SymM EprBvProblem := g.withContext do
  let (sortInfo, additionalFacts) ← translateSorts problem.sortInfo symBreak
  let predInfo ← translatePreds problem.predInfo sortInfo
  TranslateExprM.run { predInfo, sortInfo, sortMap := problem.sortMap } do
    let groundFacts ← problem.groundFacts.mapM translateGround
    let quantifiedFacts ← problem.quantifiedFacts.mapM translateQuantified
    -- The quantifier check needs at least one element of every sort.
    for (sort, info) in sortInfo do
      unless (← get).introduced.contains sort do
        TranslateExprM.introduce sort info.default
    return {
      sortInfo := sortInfo,
      sortMap := problem.sortMap
      predInfo := predInfo
      groundFacts := groundFacts ++ additionalFacts
      quantifiedFacts := quantifiedFacts
      introduced := (← get).introduced
    }

end Lean.Meta.Tactic.BVDecide.EPR
