/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module
prelude
public import Lean.Meta.Sym.SymM
public import Lean.Meta.Tactic.BVDecide.Normalize.Hyp
import Std.Tactic.BVDecide.EPR.BitVec

/-!
This module defines many-sorted EPR problems and their BitVec encoding.
-/

namespace Lean.Meta.Tactic.BVDecide.EPR

/--
Identifies a sort in a many-sorted EPR problem.
-/
public structure SortId where
  idx : Nat
  deriving Inhabited, Repr, Hashable, DecidableEq

/--
Information about a particular sort in a many-sorted EPR problem.
-/
public structure SortInfo where
  /--
  The Lean level type of the elements in this sort.
  -/
  type : Expr
  /--
  The Level `u` of `type : Type u`.
  -/
  level : Level
  /--
  The elements of the sort as expressions. Every element is expected to have syntactically the same
  Lean type.

  We would usually expect these to be free variables from the goal but this is not guaranteed.
  -/
  elements : Array Expr
  deriving Inhabited

/--
Cardinality of the sort, i.e. the amount of elements it carries.
-/
@[inline]
public def SortInfo.card (info : SortInfo) : Nat := info.elements.size

/--
An expression representing the `Nat` cardinality value of the sort.
-/
@[inline]
public def SortInfo.cardExpr (info : SortInfo) : Expr := toExpr info.card

/--
The default element of the sort.
-/
@[inline]
public def SortInfo.default (info : SortInfo) : Expr := info.elements[0]!

public inductive PredEncoding where
  | prop
  | bool
  deriving Inhabited, Hashable, DecidableEq

/--
Information about a particular predicate in a many-sorted EPR problem.
-/
public structure PredInfo where
  /--
  For each of the predicate's arguments the sort it belongs to.
  -/
  argumentSorts : Array SortId
  /--
  Whether the predicate goes to `Prop` or `Bool`.
  -/
  encoding : PredEncoding
  deriving Inhabited

/--
A quantified fact in a many-sorted EPR problem.
-/
public structure QuantifiedFact where
  /--
  The fact itself, we expect that it has `boundSorts.size` leading universal quantifiers, followed
  by an unquantified body.
  -/
  hyp : Normalize.Hyp
  /--
  For each of the leading quantifiers the sort it belongs to.
  -/
  boundSorts : Array SortId
  deriving Inhabited

/--
A many-sorted EPR problem.
-/
public structure EprProblem where
  /--
  Information about the sorts participating in the problem.
  -/
  sortInfo : Std.HashMap SortId SortInfo := {}
  /--
  A map from sort element expressions to their associated sort.
  -/
  sortMap : Std.HashMap Expr SortId := {}
  /--
  Information about the predicates participating in the problem.
  -/
  predInfo : Std.HashMap Expr PredInfo := {}
  /--
  The ground facts participating in the problem.
  -/
  groundFacts : Array Normalize.Hyp := {}
  /--
  The quantified facts participating in the problem. Expected to start with some amount of leading
  `∀` followed by a quantifier free body.
  -/
  quantifiedFacts : Array QuantifiedFact := {}
  deriving Inhabited

/--
Information about a BitVec encoded sort in a many-sorted EPR problem.
-/
public structure BvSortInfo extends SortInfo where
  /--
  The chosen width for this sort.
  -/
  width : Nat
  /--
  A function of type `α → BitVec width`.
  -/
  toBv : Expr
  /--
  A function of type `BitVec width → α`.
  -/
  toSort : Expr
  /--
  A reified list of all elements.
  -/
  elemList : Expr
  /--
  A proof that elemList.length < 2^width
  -/
  elemListLt : Expr
  /--
  A predicate of type `BitVec width → Prop` that holds if `BitVec width` is the value of an encoded
  sort member.
  -/
  inImage : Expr
  /--
  A proof that `elemList.length = card`.
  -/
  elemListLength : Expr
  /--
  A map from elements to membership proofs in elemList.
  -/
  elemListMemProofs : Std.HashMap Expr Expr
  deriving Inhabited

/--
The BitVec type associated with the sort described by `info`.
-/
@[inline]
public def BvSortInfo.bvType (info : BvSortInfo) : Expr := toTypeExpr (BitVec info.width)

/--
Apply the sorts BitVec injection to `e`.
-/
@[inline]
public def BvSortInfo.appToBv (info : BvSortInfo) (e : Expr) : Expr := mkApp info.toBv e

/--
Apply the sorts left inverse of its BitVec injection to the `BitVec` expression `bv`.
-/
@[inline]
public def BvSortInfo.appToSort (info : BvSortInfo) (bv : Expr) : Expr := mkApp info.toSort bv

/--
The bound `bv.ult card = true` of a `BitVec` expression `bv` that ranges over the encodings of the
elements of the sort.
-/
public def BvSortInfo.mkGuard (info : BvSortInfo) (bv : Expr) : Expr :=
  let card := toExpr (BitVec.ofNat info.width info.card)
  let ult := mkApp3 (mkConst ``BitVec.ult) (toExpr info.width) bv card
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) ult (toExpr true)

/--
Apply `inImage` to `bv`
-/
@[inline]
public def BvSortInfo.mkInImage (info : BvSortInfo) (bv : Expr) : Expr := mkApp info.inImage bv

/--
A proof of `info.mkGuard bv` from a proof of `info.mkInImage bv`.
-/
public def BvSortInfo.mkGuardProof (info : BvSortInfo) (bv imageProof : Expr) : Expr :=
  mkApp8
    (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.ult_of_inImage [info.level])
    info.type (toExpr info.width) info.elemList info.elemListLt info.cardExpr info.elemListLength
    bv imageProof

/--
A proof of `info.mkInImage (info.appToBv e)` from a proof of `e ∈ elemList`.
-/
public def BvSortInfo.mkImageProof (info : BvSortInfo) (e memProof : Expr) : Expr :=
  mkApp5
    (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.inImage_toBvAux [info.level])
    info.type (toExpr info.width) info.elemList e memProof

/--
A proof of `info.appToSort (info.appToBv e) = e` from a proof of `e ∈ elemList`.
-/
public def BvSortInfo.mkDecodeProof (info : BvSortInfo) (e memProof : Expr) : Expr :=
  mkApp7
    (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.toSortAux_toBvAux_eq_of_mem [info.level])
    info.type (toExpr info.width) info.elemList info.elemListLt info.default e memProof

/--
An element of a sort that has already been introduced into a `BitVec` encoded problem.
-/
public structure IntroducedElement where
  /--
  The `BitVec` encoding of the element. MBQI identifies the element by this expression.
  -/
  bv : Expr
  /--
  A proof that `bv` is the encoding of an element of the sort, as stated by `BvSortInfo.mkInImage`.
  -/
  imageProof : Expr
  /--
  The element itself, used to refer to it in traces.
  -/
  display : Expr
  deriving Inhabited

/--
The elements of a sort that have been introduced into a `BitVec` encoded problem so far.
We distinguish between elements that are hypothetically members of a sort and ones that actually
occur in the problem so far (i.e. have been introduced).

Counter models for quantifiers during MBQI need to only check for the ones that have been
introduced so far. This is acceptable because the ones that have not been mentioned so far
and are thus unconstrained and may always take arbitrary values.

E.g. a function `f : α → β` means that for all `x : α` `f x` is a member of `β` but that does not
mean the quantifier check needs to account for all variants of `f x`, even in the non inst-set check.
In the check constrained by the inst sets these would be ignored anyway.
-/
public structure IntroducedElements where
  /--
  The elements in the order they were introduced.
  -/
  elems : Array IntroducedElement := #[]
  /--
  The position in `elems` by `IntroducedElement.bv`.
  -/
  index : Std.HashMap Expr Nat := {}
  deriving Inhabited

namespace IntroducedElements

public def insert (elems : IntroducedElements) (elem : IntroducedElement) : IntroducedElements :=
  if elems.index.contains elem.bv then
    elems
  else
    { elems := elems.elems.push elem, index := elems.index.insert elem.bv elems.elems.size }

public def get? (elems : IntroducedElements) (bv : Expr) : Option IntroducedElement := do
  return elems.elems[← elems.index[bv]?]!

end IntroducedElements

/--
Whether `bv` is the `BitVec` encoding of an introduced element of `sort`.
-/
public def isIntroduced (introduced : Std.HashMap SortId IntroducedElements) (sort : SortId)
    (bv : Expr) : Bool :=
  introduced[sort]?.any (·.index.contains bv)

/--
The expression to print for the `BitVec` encoding `bv` of an element of `sort` in traces.
-/
public def displayIntroduced (introduced : Std.HashMap SortId IntroducedElements) (sort : SortId)
    (bv : Expr) : Expr :=
  match introduced[sort]?.bind (·.get? bv) with
  | some elem => elem.display
  | none => bv

public structure BvPredInfo extends PredInfo where
  bvPred : Expr
  eqThm : Expr
  deriving Inhabited

/--
For every quantified EPR hypothesis we may produce one or more instantiation templates. These are
necessary to inform us about elements that might've newly been introduced after making an instance.
Instead of re-iterating over the whole body to identify them we run these partially pre-evaluated
templates to figure out (a potentially slight overapproximation of) the set of newly introduced sort
members.

The set might be an overapproximation as further simplification may drop elements again, we accept
this as we expect it to occur rarely.
-/
public structure IntroductionTemplate where
  /--
  The sort of the element.
  -/
  sort : SortId
  /--
  The `BitVec` encoding of the element as a function from the quantified variables of the hypothesis
  to a `BitVec` value.
  -/
  bv : Expr
  /--
  The `IntroducedElement.imageProof` as a function from the quantified variables of the hypothesis
  and proofs of their `InImage` guards.
  -/
  imageProof : Expr
  deriving Inhabited

/--
The element that an instance of the fact with `args` introduces.
-/
public def IntroductionTemplate.instantiate (template : IntroductionTemplate)
    (args : Array IntroducedElement) : IntroducedElement :=
  let bv := template.bv.beta (args.map (·.bv))
  let imageProof := template.imageProof.beta (args.map (·.bv) ++ args.map (·.imageProof))
  { bv, imageProof, display := bv }

/--
A `BitVec` encoded quantified fact in a many-sorted EPR problem.
-/
public structure BvQuantifiedFact extends QuantifiedFact where
  /--
  The introduction that will be filled out upon every instantiation of this quantifier.
  -/
  introductionTemplates : Array IntroductionTemplate := #[]
  deriving Inhabited

namespace BvQuantifiedFact

public def instantiateBody (fact : BvQuantifiedFact) (args : Array Expr) : Expr :=
  let type := fact.hyp.type.getForallBodyMaxDepth fact.boundSorts.size |>.instantiateRev args
  let body := type.getForallBodyMaxDepth fact.boundSorts.size
  assert! !body.hasLooseBVars
  body

end BvQuantifiedFact

/--
A BitVec encoded many-sorted EPR problem.
-/
public structure EprBvProblem where
  /--
  Information about the sorts participating in the problem as well as their BitVec encoding.
  -/
  sortInfo : Std.HashMap SortId BvSortInfo := {}
  /--
  A map from sort element expressions to their associated sort.
  -/
  sortMap : Std.HashMap Expr SortId := {}
  /--
  Information about the predicates participating in the problem, as well as their BitVec encoding.
  -/
  predInfo : Std.HashMap Expr BvPredInfo := {}
  /--
  The ground facts participating in the problem. All encoded as `BitVec` facts.
  -/
  groundFacts : Array Normalize.Hyp := {}
  /--
  The quantified facts participating in the problem. All encoded as `BitVec` facts.
  -/
  quantifiedFacts : Array BvQuantifiedFact := {}
  /--
  The elements of each sort that are introduced from the start: the ones that occur in the facts,
  or the default element of the sort if there is none.
  -/
  introduced : Std.HashMap SortId IntroducedElements := {}
  deriving Inhabited

end Lean.Meta.Tactic.BVDecide.EPR
