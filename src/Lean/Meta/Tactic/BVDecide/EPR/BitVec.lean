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
import Init.Data.Range.Polymorphic.Iterators

/-!
This module performs the translation from a regular `EprProblem` to an BitVec encoded
`EprBvProblem`.
-/

namespace Lean.Meta.Tactic.BVDecide.EPR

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
  Information about the functions used in the problem.
  -/
  funInfo : Std.HashMap Expr FunInfo
  /--
  A map from sort elements to their sort. Note that this does not include quantified variables.
  -/
  sortMap : Std.HashMap Expr SortId
  /--
  The encodings of the terms that stand for the quantified variables of the current fact.
  -/
  varMap : Std.HashMap Expr EncodedTerm := {}

namespace TranslateCtx

partial def encode? (ctx : TranslateCtx) (e : Expr) : Option EncodedTerm := do
  if let some encoding := ctx.varMap[e]? then
    return encoding
  let sort ← ctx.sortMap[e]? <|> ctx.funInfo[e.getAppFn]?.map (·.resultSort)
  ctx.sortInfo[sort]!.encode? ctx.encode? e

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
      assert! lhsEnc.sort == rhsEnc.sort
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
        for arg in args, sort in predInfo.argumentSorts do
          let some argEnc := ctx.encode? arg | return .rfl
          assert! argEnc.sort == sort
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
  /--
  Additional constraints generated during translation.
  -/
  constraints : Array Normalize.Hyp := #[]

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

def introduceConst (sort : SortId) (element : Expr) : TranslateExprM Unit := do
  let sortInfo ← getSortInfo sort
  let memProof := sortInfo.mkMemProof element
  let elem := {
    bv := ← Sym.share <| sortInfo.appToBv element
    imageProof := sortInfo.mkImageProof element memProof
    display := element
  }
  -- We don't add a constraint as this is handled by symmetry breaking.
  modify fun s =>
    { s with introduced := s.introduced.alter sort fun elems => some ((elems.getD {}).insert elem) }

structure IntroState where
  visited : Std.HashSet Expr := {}
  nonGroundApps : Array Expr := #[]

abbrev IntroM := StateRefT IntroState TranslateExprM

/--
Introduce the elements of sorts and the ground applications of functions between sorts that occur in
`e`. Non ground applications are returned instead.
-/
partial def introduceOccurring (e : Expr) (vars : Std.HashSet Expr) :
    TranslateExprM (Array Expr) := do
  let (_, { nonGroundApps, .. }) ← go e |>.run {}
  return nonGroundApps
where
  go (e : Expr) : IntroM Unit := do
    if (← get).visited.contains e then return
    modify fun s => { s with visited := s.visited.insert e }
    if let some sort := (← read).sortMap[e]? then
      introduceConst sort e
    else
      match e with
      | .app .. =>
        e.withApp fun f args => do
          go f
          args.forM go
          if (← read).funInfo[f]?.any (·.argumentSorts.size == args.size) then
            if e.hasAnyFVar fun fvarId => vars.contains (mkFVar fvarId) then
              modify fun s => { s with nonGroundApps := s.nonGroundApps.push e }
            else
              introduceFunApp e
      | .forallE _ d b _ | .lam _ d b _ => go d; go b
      | .letE _ t v b _ => go t; go v; go b
      | .mdata _ b | .proj _ _ b => go b
      | _ => return

  introduceFunApp (app : Expr) : TranslateExprM Unit := do
    let some encoding := (← read).encode? app | return
    let sortInfo ← getSortInfo encoding.sort
    let bv ← Sym.shareCommon encoding.bv
    let elem := { bv, imageProof := encoding.imageProof, display := app }
    if (← get).introduced[encoding.sort]?.any (·.contains elem) then return
    let constr := {
      name := .anonymous
      type := ← Sym.shareCommon (sortInfo.mkGuard bv)
      value := sortInfo.mkGuardProof bv encoding.imageProof
      source := .epr
    }
    modify fun s =>
      { s with
          introduced := s.introduced.alter encoding.sort fun elems => some ((elems.getD {}).insert elem)
          constraints := s.constraints.push constr
      }

end TranslateExprM

def translateGround (hyp : Normalize.Hyp) : TranslateExprM Normalize.Hyp := do
  discard <| TranslateExprM.introduceOccurring hyp.type {}
  let (type, value) ← TranslateExprM.translateProp hyp.type hyp.value
  return { hyp with type, value }

/--
Translate a fact `∀ (x₁ : α₁) ... (xₙ : αₙ), body x₁ ... xₙ` into
```
∀ (v₁ : BitVec w₁) ... (vₙ : BitVec wₙ), InImage .. v₁ → ... → InImage .. vₙ → body' v₁ ... vₙ
```
-/
def translateQuantified (hyp : QuantifiedFact) : TranslateExprM BvQuantifiedFact := do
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
        let nonGroundApps ← TranslateExprM.introduceOccurring body (.ofArray xs)
        let body ← Sym.shareCommon (body.replaceFVars xs terms)
        TranslateExprM.withVarMap varMap do
          let (body, bodyProof) ← TranslateExprM.translateProp body (mkAppN hyp.hyp.value terms)
          let resExpr ← Sym.mkForallFVarsS (vs ++ imgs) body
          let resProof ← mkLambdaFVars (vs ++ imgs) bodyProof
          let mut introductionTemplates := #[]
          for app in nonGroundApps do
            let some encoding := (← read).encode? (app.replaceFVars xs terms) | continue
            introductionTemplates := introductionTemplates.push {
              sort := encoding.sort
              bv := ← Sym.shareCommon <| ← mkLambdaFVars vs encoding.bv
              imageProof := ← mkLambdaFVars (vs ++ imgs) encoding.imageProof
            }
          return { hyp with hyp.type := resExpr, hyp.value := resProof, introductionTemplates }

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

def stratifiedOrder (sorts : Std.HashMap SortId SortInfo) (funInfo : Std.HashMap Expr FunInfo) :
    Array SortId := Id.run do
  let mut deps : Std.HashMap SortId (Std.HashSet SortId) := {}
  for (_, info) in funInfo do
    deps := deps.alter info.resultSort fun
      | none => some <| .ofArray info.argumentSorts
      | some ds => some <| ds.insertMany info.argumentSorts
  let mut order := #[]
  let mut visited : Std.HashSet SortId := {}
  let mut todo : Array SortId := #[]
  for (sort, _) in sorts do
    todo := todo.push sort
    while h : 0 < todo.size do
      let nextSort := todo.back
      if visited.contains nextSort then
        todo := todo.pop
        continue
      let mut hasDep := false
      for dep in deps.getD nextSort {} do
        if !visited.contains dep then
          todo := todo.push dep
          hasDep := true
      if !hasDep then
        order := order.push nextSort
        visited := visited.insert nextSort
        todo := todo.pop
  return order

def natRefl (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (toExpr n)

def SegmentDescr.ofConstants (sort : SortId) (info : SortInfo) : Sym.SymM SegmentDescr := do
  let list ← Sym.share <| ← mkListLit info.type info.elements.toList
  let lengthProof ← mkDecideProof (← mkEq (← mkAppM ``List.length #[list]) info.cardExpr)
  let mut positions : Std.HashMap Expr (Nat × Expr) := Std.HashMap.emptyWithCapacity info.card
  for h : idx in 0...info.elements.size do
    let element := info.elements[idx]
    let value ← mkAppM ``Option.some #[element]
    positions := positions.insert element (idx, ← mkAppM ``eagerReduce #[← mkEqRefl value])
  let mkIdx? (e : Expr) : Option (Nat × Expr) := positions[e]?
  let mkMem (e : Expr) : Expr :=
    match positions[e]? with
    | some (idx, proof) =>
      mkApp5 (mkConst ``List.mem_of_getElem? [info.level]) info.type list (toExpr idx) e proof
    | none => panic! s!"{e} is not a constant of the EPR sort {info.type}"
  let encodeTemplate (univ : BvUniverse) (liftMem : Expr → Expr → Expr) :
      Sym.SymM ((Expr → Option EncodedTerm) → Expr → Option EncodedTerm) :=
    pure fun _ e => do
      guard <| positions.contains e
      let memProof := liftMem e (mkMem e)
      return {
        sort
        bv := univ.appToBv e
        decodeProof := univ.mkDecodeProof e memProof
        imageProof := univ.mkImageProof e memProof
      }
  return {
    list,
    length := info.card,
    lengthProof,
    heads := info.elements.map (·.getAppFn),
    mkMem,
    mkIdx?,
    encodeTemplate
  }

/--
For a function `f` between sorts with arguments in `argInfos` build
- the list that enumerates the applications of `f` to the universes of its argument sorts
- a proof of its length and that length
- a proof that the applications of `f` to members of these universes are members of the list:
  `fun x₁ (h₁ : x₁ ∈ elems₁) ... xₙ (hₙ : xₙ ∈ elemsₙ) => (_ : f x₁ ... xₙ ∈ list)`.
-/
def mkFunImage (f : Expr) (argInfos : Array BvSortInfo) (result : SortInfo) :
    Sym.SymM (Expr × Expr × Nat × Expr) := do
  let xDecls := argInfos.map fun info => (`x, info.type)
  withLocalDeclsDND xDecls fun xs => do
    let hDecls := xs.zipWith (bs := argInfos) fun x info =>
      (`h, mkListMem info.level info.type info.elemList x)
    withLocalDeclsDND hDecls fun hs => do
      let term := mkAppN f xs
      let last := argInfos.size - 1
      let info := argInfos[last]!
      let levels := [info.level, result.level]
      -- Eta reduced, as the normalizer would otherwise do so inside of atoms.
      let g := (← mkLambdaFVars #[xs[last]!] term).eta
      let mut list := mkApp4 (mkConst ``List.map levels) info.type result.type g info.elemList
      let mut lengthProof :=
        mkAppN (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.length_map_eq levels)
          #[info.type, result.type, g, info.elemList, toExpr info.size, info.elemListLength]
      let mut size := info.size
      let mut mem :=
        mkAppN (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.mem_map_of_mem' levels)
          #[info.type, result.type, g, info.elemList, xs[last]!, hs[last]!]
      for i in (List.range last).reverse do
        let info := argInfos[i]!
        let levels := [info.level, result.level]
        let x := xs[i]!
        let g ← mkLambdaFVars #[x] list
        let innerSize := size
        size := info.size * innerSize
        list := mkApp4 (mkConst ``List.flatMap levels) info.type result.type g info.elemList
        lengthProof :=
          mkAppN (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.length_flatMap_eq levels)
            #[info.type, result.type, g, info.elemList, toExpr info.size, toExpr innerSize,
              toExpr size, info.elemListLength, ← mkLambdaFVars #[x] lengthProof, natRefl size]
        mem :=
          mkAppN (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.mem_flatMap_of_mem' levels)
            #[info.type, result.type, g, info.elemList, x, term, hs[i]!, mem]
      let mut binders := Array.emptyWithCapacity (2 * xs.size)
      for x in xs, h in hs do
        binders := binders.push x |>.push h
      return (← Sym.shareCommon list, lengthProof, size, ← mkLambdaFVars binders mem)

/--
The segment of the universe of `result` that consists of the applications of the function `f` to the
universes of its argument sorts, which have to be encoded in `finished`.
-/
def SegmentDescr.ofFun (f : Expr) (funInfo : FunInfo) (finished : Std.HashMap SortId BvSortInfo)
    (result : SortInfo) :
    Sym.SymM SegmentDescr := do
  let arity := funInfo.argumentSorts.size
  if arity > Std.Tactic.BVDecide.EPR.BitVec.maxToBvFunArity then
    throwError m!"EPR functions with more than {Std.Tactic.BVDecide.EPR.BitVec.maxToBvFunArity} arguments are not supported yet: {f}"
  let argInfos := funInfo.argumentSorts.map (finished[·]!)
  let (list, lengthProof, length, memListClosure) ← mkFunImage f argInfos result
  let mkMem (e : Expr) : Expr := Id.run do
    let mut args := #[]
    for arg in e.getAppArgs, info in argInfos do
      args := args.push arg |>.push (info.mkMemProof arg)
    return memListClosure.beta args
  let encodeTemplate (univ : BvUniverse) (liftMem : Expr → Expr → Expr) :
      Sym.SymM ((Expr → Option EncodedTerm) → Expr → Option EncodedTerm) := do
    let (bvFunBase, decodeBase, imageBase) :=
      Std.Tactic.BVDecide.EPR.BitVec.toBvFunDecls[arity - 1]!
    let levels := argInfos.map (·.level) |>.push univ.level |>.toList
    let mut bvFun := mkConst bvFunBase levels
    let mut decodeThm := mkConst decodeBase levels
    let mut imageThm := mkConst imageBase levels
    for sortInfo in argInfos do
      bvFun := mkApp4 bvFun sortInfo.type (toExpr sortInfo.width) sortInfo.elemList sortInfo.default
      decodeThm := mkApp5 decodeThm sortInfo.type (toExpr sortInfo.width) sortInfo.elemList sortInfo.elemListLt sortInfo.default
      imageThm := mkApp5 imageThm sortInfo.type (toExpr sortInfo.width) sortInfo.elemList sortInfo.elemListLt sortInfo.default
    bvFun ← Sym.share <| mkApp4 bvFun univ.type (toExpr univ.width) univ.elemList f
    -- An application to members of the universes is a member of the universe of the result sort.
    let closure ← lambdaBoundedTelescope memListClosure (2 * arity) fun binders proof => do
      let xs := Array.ofFn (n := arity) fun i => binders[2 * i.val]!
      mkLambdaFVars binders (liftMem (mkAppN f xs) proof)
    decodeThm :=
      mkApp7 decodeThm univ.type (toExpr univ.width) univ.elemList univ.elemListLt univ.default f
        closure
    imageThm := mkApp5 imageThm univ.type (toExpr univ.width) univ.elemList f closure
    return fun encodeArg e => do
      let args := e.getAppArgs
      guard <| args.size == arity
      let argEncs ← args.mapM encodeArg
      let mut decodeProof := decodeThm
      for arg in args, argEnc in argEncs, sort in funInfo.argumentSorts do
        guard <| argEnc.sort == sort
        decodeProof := mkApp4 decodeProof arg argEnc.bv argEnc.decodeProof argEnc.imageProof
      let bvs := argEncs.map (·.bv)
      return {
        sort := funInfo.resultSort
        bv := mkAppN bvFun bvs
        decodeProof
        imageProof := mkAppN imageThm (bvs ++ argEncs.map (·.imageProof))
      }
  return { list, length, lengthProof, heads := #[f], mkMem, encodeTemplate }

/--
This function compiles an array of segment descriptors into a full BitVec sort information.

This amounts to concatenating all of their lists into a big element list and lifting the necessary
segment specific proofs to the full list.
-/
def mkUniverse (info : SortInfo) (descrs : Array SegmentDescr) : Sym.SymM BvSortInfo := do
  let some first := descrs[0]?
    | throwError m!"The EPR sort {info.type} has no segments, this is a bug."
  let thm (name : Name) (args : Array Expr) : Expr :=
    mkAppN (mkConst name [info.level]) (#[info.type] ++ args)
  -- the full list of elements as a concatenation of segment lists
  let mut elemList := first.list
  -- the length of the full element list
  let mut size := first.length
  -- a proof that `size` is the length of `elemList`.
  let mut elemListLength := first.lengthProof
  /-
  Per segment a proof of `x ∈ elemList` from `h : x ∈ segment.list`.
  We initially construct these as open terms where
  - `.bvar 0 = h`
  - `.bvar 1 = x`
  As this makes several operations much easier to express. Further down they will be closed by
  adding a lambda.
  -/
  let mut memLifts := #[.bvar 0]
  -- Per segment the index `idx` and the proof of `elemList[idx]? = some x` from `i`, `x` and a proof
  -- of `segment.list[i]? = some x`.
  let mut idxLifts : Array (Nat → Expr → Expr → Nat × Expr) := #[fun i _ proof => (i, proof)]
  for h : j in 1...descrs.size do
    let descr := descrs[j]
    let nextElemList ← Sym.share <| thm ``List.append #[elemList, descr.list]

    -- We append the new segment on the right so all proofs have to be "shifted" by one to the left
    memLifts := memLifts.map fun lift => thm ``Std.Tactic.BVDecide.EPR.BitVec.mem_append_left' #[elemList, descr.list, .bvar 1, lift]
    memLifts := memLifts.push <| thm ``Std.Tactic.BVDecide.EPR.BitVec.mem_append_right' #[elemList, descr.list, .bvar 1, .bvar 0]
    idxLifts := idxLifts.map fun liftIdx i x proof =>
      let (idx, proof) := liftIdx i x proof
      (idx, thm ``Std.Tactic.BVDecide.EPR.BitVec.getElem?_append_left' #[elemList, descr.list, toExpr idx, x, proof])
    idxLifts := idxLifts.push fun i x proof =>
      let idx := size + i
      (idx, thm ``Std.Tactic.BVDecide.EPR.BitVec.getElem?_append_right' #[elemList, descr.list, toExpr size, toExpr i, toExpr idx, x, elemListLength, natRefl idx, proof])
    let nextLength := size + descr.length
    elemListLength := thm ``Std.Tactic.BVDecide.EPR.BitVec.length_append_eq #[elemList, descr.list, toExpr size, toExpr descr.length, toExpr nextLength, elemListLength, descr.lengthProof, natRefl nextLength]
    elemList := nextElemList
    size := nextLength

  let width := size.log2 + 1
  let elemListLt := thm ``Std.Tactic.BVDecide.EPR.BitVec.length_lt_of_length_eq
    #[
      elemList,
      toExpr size,
      toExpr width,
      elemListLength,
      ← mkDecideProof (← mkLt (toExpr size) (toExpr (2 ^ width)))
    ]
  let toBv ← Sym.share <| mkApp3 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toBvAux [info.level]) info.type (toExpr width) elemList
  let toSort ← Sym.share <| mkApp4 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toSortAux [info.level]) info.type (toExpr width) elemList info.default
  let inImage ← Sym.share <| mkApp3 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.InImage [info.level]) info.type (toExpr width) elemList

  let univ : BvUniverse := {
    type := info.type,
    level := info.level,
    default := info.default,
    width,
    toBv,
    toSort,
    size,
    elemList,
    elemListLt,
    inImage,
    elemListLength
  }
  let mut segments : Array Segment := Array.emptyWithCapacity descrs.size
  let mut segmentIdx := {}
  for descr in descrs, liftMemProof in memLifts, liftIdxProof in idxLifts do
    let htype := mkListMem info.level info.type descr.list (.bvar 0)
    let liftMemProof := mkLambda `x .default info.type <| mkLambda `h .default htype liftMemProof
    for head in descr.heads do
      segmentIdx := segmentIdx.insert head segments.size
    let encode ← descr.encodeTemplate univ fun x mem => liftMemProof.beta #[x, mem]
    segments := segments.push { descr with liftMemProof, liftIdxProof, encode }
  return { univ with segments, segmentIdx }

def translateSorts (sorts : Std.HashMap SortId SortInfo) (funs : Std.HashMap Expr FunInfo) :
    Sym.SymM (Std.HashMap SortId BvSortInfo) := do
  let mut funsInto : Std.HashMap SortId (Array (Expr × FunInfo)) := {}
  for (f, info) in funs do
    funsInto := funsInto.alter info.resultSort fun prev => some ((prev.getD #[]).push (f, info))
  let mut bvSortInfo := Std.HashMap.emptyWithCapacity sorts.size
  for sortId in stratifiedOrder sorts funs do
    let sortInfo := sorts[sortId]!
    let mut descrs := #[]
    descrs := descrs.push <| ← SegmentDescr.ofConstants sortId sortInfo
    for (f, info) in (funsInto.getD sortId #[]).qsort (·.1.lt ·.1) do
      descrs := descrs.push (← SegmentDescr.ofFun f info bvSortInfo sortInfo)
    bvSortInfo := bvSortInfo.insert sortId (← mkUniverse sortInfo descrs)
  return bvSortInfo

/--
Introduce symmetry breaking facts for the constants of each sort. We limit ourselves to this for now
as we expect the amount of function applications required to be rather small based on existing
benchmarks.
-/
def mkSymBreakFacts (sorts : Std.HashMap SortId SortInfo)
  (bvSortInfo : Std.HashMap SortId BvSortInfo) (symBreak : Elab.Tactic.BVDecide.EprSymBreak) :
    Sym.SymM (Array Normalize.Hyp) := do
  let mut facts := #[]
  for (sortId, { elements, .. }) in sorts do
    let sortInfo := bvSortInfo[sortId]!
    let { width, toBv, elemList, elemListLt, elemListLength, size, .. } := sortInfo
    let bvLit (n : Nat) : Expr := toExpr (BitVec.ofNat width n)
    let mkFact (type value : Expr) : Normalize.Hyp := { name := .anonymous, type, value, source := .epr }
    for h : j in 0...elements.size do
      let element := elements[j]
      let some (idx, idxProof) := sortInfo.mkIdxProof? element
        | throwError m!"Failed to find the index of {element}, this is a bug."
      if symBreak matches .off then
        let type ← Sym.share <| ← mkLt (mkApp toBv element) (bvLit size)
        let proof :=
          mkApp8 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toBvAux_lt_ofNat_length_of_mem [sortInfo.level])
            sortInfo.type
            (toExpr width)
            elemList
            (toExpr size)
            elemListLt
            elemListLength
            element
            (sortInfo.mkMemProof element)
        facts := facts.push <| mkFact type proof
      if symBreak matches .simple | .full then
        let type ← Sym.share <| ← mkLE (mkApp toBv element) (bvLit idx)
        let proof :=
          mkApp7 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toBvAux_le_ofNat_of_getElem?_eq_some [sortInfo.level])
            sortInfo.type
            (toExpr width)
            elemList
            elemListLt
            element
            (toExpr idx)
            idxProof
        facts := facts.push <| mkFact type proof
      -- TODO: this may need to be changed with constants spread across multiple segments.
      if symBreak matches .full && idx != 0 then
        let thm :=
          mkApp7 (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toBvAux_ne_of_toBvAux_lt [sortInfo.level])
            sortInfo.type
            (toExpr width)
            elemList
            elemListLt
            element
            (toExpr idx)
            idxProof
        let premise ← mkLt (mkApp toBv element) (bvLit idx)
        for k in (j + 1)...elements.size do
          let later := elements[k]!
          let conclusion := mkNot (mkApp3 (mkConst ``Eq [1]) (toTypeExpr (BitVec width)) (mkApp toBv later) (bvLit idx))
          let type ← Sym.share <| ← mkArrow premise conclusion
          facts := facts.push <| mkFact type (mkApp thm later)
  return facts

public def epr2BitVec (problem : EprProblem) (g : MVarId)
    (symBreak : Elab.Tactic.BVDecide.EprSymBreak) : Sym.SymM EprBvProblem := g.withContext do
  let sortInfo ← translateSorts problem.sortInfo problem.funInfo
  let symBreakFacts ← mkSymBreakFacts problem.sortInfo sortInfo symBreak
  let predInfo ← translatePreds problem.predInfo sortInfo
  TranslateExprM.run { predInfo, sortInfo, funInfo := problem.funInfo, sortMap := problem.sortMap } do
    let groundFacts ← problem.groundFacts.mapM translateGround
    let quantifiedFacts ← problem.quantifiedFacts.mapM translateQuantified
    -- The quantifier check needs at least one element of every sort.
    for (sort, info) in sortInfo do
      unless (← get).introduced.contains sort do
        TranslateExprM.introduceConst sort info.default
    return {
      sortInfo := sortInfo,
      sortMap := problem.sortMap
      predInfo := predInfo
      funInfo := problem.funInfo
      groundFacts := groundFacts ++ symBreakFacts ++ (← get).constraints
      quantifiedFacts := quantifiedFacts
      introduced := (← get).introduced
    }

end Lean.Meta.Tactic.BVDecide.EPR
