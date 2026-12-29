/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.Basic
public import Lean.Elab.RawTerm.Subst
import Init.While
import Init.Data.Range.Polymorphic.Iterators
import Lean.Meta.Constructions.SparseCasesOn

/-!
The shape of the `casesOn` (or sparse `casesOn`) application that a raw `case` compiles to: the
types that the parser gives to the motive's binders, the alternatives' fields and the catch-all's
hypothesis, all read off the declared types by substitution. The parser builds `case` with them,
and the printer recognizes the applications that print as `case` (`caseView?`) with them, so that
these parse back to the same term.
-/

public section

namespace Lean.Elab.RawTerm
open Meta

/-- The binders of a motive of `I.casesOn` for the parameters `params`: the indices, named as in
the type of `I`, and the major premise `x`, with types that form a telescope. -/
def motiveBinders (ind : InductiveVal) (us : List Level) (params : Array Expr) :
    StateM LiftCache (Option (Array (Name × Expr))) := do
  let mut t := ind.type.instantiateLevelParams ind.levelParams us
  for _ in params do
    let .forallE _ _ body _ := t | return none
    t := body
  t ← instantiateRevMemo t params
  let ni := ind.numIndices
  let mut bs := #[]
  for _ in 0...ni do
    let .forallE n dom body _ := t | return none
    bs := bs.push (n, dom)
    t := body
  let majorTy := mkAppN (.const ind.name us)
    ((← params.mapM (liftMemo · ni)) ++ (Array.range ni).reverse.map Expr.bvar)
  return some (bs.push (`x, majorTy))

/-- The domains of the `n` `∀`s that follow the leading `headArgs.size` ones of `ty`, instantiated
with `headArgs`: for `casesOn`, the types of the alternatives. They are instantiated one by one,
so that nothing is substituted into the rest of the type. -/
def minorDomains (ty : Expr) (headArgs : Array Expr) (n : Nat) :
    StateM LiftCache (Option (Array Expr)) := do
  let mut b := ty
  for _ in headArgs do
    let .forallE _ _ body _ := b | return none
    b := body
  let mut doms := #[]
  for j in 0...n do
    let .forallE _ dom body _ := b | return none
    -- `dom` is under the `j` previous binders, which it does not mention
    doms := doms.push (← instantiateRevMemo (dom.lowerLooseBVars j j) headArgs)
    b := body
  return some doms

/-- The type of the catch-all's hypothesis of a sparse `casesOn` of type `ty` with `k`
alternatives, applied to `headArgs`. -/
def catchAllHypType (ty : Expr) (headArgs : Array Expr) (k : Nat) :
    StateM LiftCache (Option Expr) := do
  let some doms ← minorDomains ty headArgs (k + 1) | return none
  let .forallE _ hTy _ _ := doms.back! | return none
  return some hTy

/-- The types that the parser gives to the parts of a `casesOn` application. -/
structure CaseTypes where
  /-- whether the motive binds the indices and the major premise with the types of `motiveBinders` -/
  motiveHasComputedTypes : Bool
  /-- the types of all of `casesOn`'s alternatives (`minorDomains`) -/
  minorTys : Array Expr
  /-- for a sparse `casesOn`, the type of its catch-all's hypothesis (`catchAllHypType`) -/
  catchAllHypTy? : Option Expr := none

/-- A `casesOn` or sparse `casesOn` application that is printed as `case`. -/
structure CaseView where
  ind : InductiveVal
  /-- the motive's universe, if the inductive has large elimination -/
  motiveLvl? : Option Level
  /-- the type of the major premise -/
  majorTy : Expr
  major : Expr
  motiveFn : Expr
  /-- whether the motive is printed as `returns R`: it binds the indices and the major premise with
  the types that the parser computes, and its body `R` does not depend on them -/
  nondep : Bool
  /-- the constructors of the alternatives, in order -/
  ctors : Array Name
  minors : Array Expr
  /-- the catch-all of a sparse `casesOn` -/
  else? : Option Expr
  extra : Array Expr

/-- `e` as a `case`, if parsing that gives `e` back: the motive and the alternatives must bind
the indices, the major premise and the fields with exactly the types the parser computes for
them (`motiveBinders`, `minorDomains`, `catchAllHypType`), and a sparse
`casesOn` must be the one that `mkSparseCasesOn` returns for its constructors. -/
def caseView? (e : Expr) : MetaM (Option CaseView) := do
  let .const c lvls := e.getAppFn | return none
  let env ← getEnv
  let (indName, ctors?) ← if isCasesOnRecursor env c then
      let .str indName _ := c | return none
      pure (indName, none)
    else if isSparseCasesOn env c then
      let some info := getSparseCasesOnInfoCore env c | return none
      unless (← findSparseCasesOn? info.indName info.insterestingCtors) == some c do return none
      pure (info.indName, some info.insterestingCtors)
    else return none
  let some (.inductInfo ind) := env.find? indName | return none
  let np := ind.numParams
  let ni := ind.numIndices
  let ctors := ctors?.getD ind.ctors.toArray
  let nalts := ctors.size + (if ctors?.isSome then 1 else 0)
  let args := e.getAppArgs
  if args.size < np + ni + 2 + nalts || e.hasLooseBVars then return none
  let casesInfo ← getConstInfo (mkCasesOnName indName)
  let (motiveLvl?, us) := if casesInfo.levelParams.length == ind.levelParams.length + 1 then
      (lvls.head?, lvls.tail) else (none, lvls)
  unless us.length == ind.levelParams.length && casesInfo.levelParams.length == lvls.length do
    return none
  let params := args.extract 0 np
  let motive := args[np]!
  let idxs := args.extract (np + 1) (np + 1 + ni)
  let major := args[np + 1 + ni]!
  let headArgs := args.extract 0 (np + ni + 2)
  let minors := args.extract (np + ni + 2) (np + ni + 2 + ctors.size)
  let else? := if ctors?.isSome then some args[np + ni + 2 + ctors.size]! else none
  let sparseTy? ← ctors?.mapM fun _ => do
    let ci ← getConstInfo c
    pure (ci.type.instantiateLevelParams ci.levelParams lvls)
  let some tys := Id.run <|
      (go ind us params headArgs casesInfo lvls motive sparseTy? ctors.size).run' {}
    | return none
  let mut body := motive
  if tys.motiveHasComputedTypes then for _ in 0...(ni + 1) do body := body.bindingBody!
  for minor in minors, ctor in ctors do
    let ctorVal ← getConstInfoCtor ctor
    unless ← fieldsMatch minor tys.minorTys[ctorVal.cidx]! ctorVal.numFields do return none
  if let (some el, some hTy) := (else?, tys.catchAllHypTy?) then
    let .lam _ dom _ _ := el | return none
    unless dom == hTy do return none
  return some {
    ind, major, ctors, minors, else?
    motiveLvl? := motiveLvl?
    majorTy := mkAppN (.const indName us) (params ++ idxs)
    motiveFn := motive
    nondep := tys.motiveHasComputedTypes && !body.hasLooseBVars
    extra := args.extract (np + ni + 2 + nalts) }
where
  -- whether the motive binds the parser's binder types; the parser's minor premise types (of
  -- `casesOn`) and, for a sparse `casesOn` of type `sparseTy?` with `k` alternatives, the type of
  -- its catch-all's hypothesis
  go (ind : InductiveVal) (us : List Level) (params headArgs : Array Expr) (casesInfo : ConstantInfo)
      (lvls : List Level) (motive : Expr) (sparseTy? : Option Expr) (k : Nat) :
      StateM LiftCache (Option CaseTypes) := do
    let some bs ← motiveBinders ind us params | return none
    let mut m := motive
    let mut motiveHasComputedTypes := true
    for (_, ty) in bs do
      let .lam _ mdom mbody _ := m | motiveHasComputedTypes := false; break
      unless mdom == ty do motiveHasComputedTypes := false; break
      m := mbody
    let some minorTys ← minorDomains
      (casesInfo.type.instantiateLevelParams casesInfo.levelParams lvls) headArgs ind.ctors.length
      | return none
    let some sparseTy := sparseTy? | return some { motiveHasComputedTypes, minorTys }
    let some hTy ← catchAllHypType sparseTy headArgs k | return none
    return some { motiveHasComputedTypes, minorTys, catchAllHypTy? := some hTy }
  -- whether `minor` binds `n` fields with the domains of `ty`
  fieldsMatch (minor ty : Expr) (n : Nat) : MetaM Bool := do
    let mut m := minor
    let mut t := ty
    for _ in 0...n do
      let .lam _ mdom mbody _ := m | return false
      let .forallE _ dom body _ := t | return false
      unless mdom == dom do return false
      m := mbody; t := body
    return true

end Lean.Elab.RawTerm
