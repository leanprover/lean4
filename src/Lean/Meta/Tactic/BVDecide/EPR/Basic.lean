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
Information about a particular function between sorts in a many-sorted EPR problem.
-/
public structure FunInfo where
  /--
  For each of the function's arguments the sort it belongs to.
  -/
  argumentSorts : Array SortId
  /--
  The sort of the function's result.
  -/
  resultSort : SortId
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
  Information about the functions participating in the problem.
  -/
  funInfo : Std.HashMap Expr FunInfo := {}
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
The `BitVec` encoding of a term of a sort.
-/
public structure EncodedTerm where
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

public structure BvUniverse where
  /--
  The Lean level type of the elements in this sort.
  -/
  type : Expr
  /--
  The Level `u` of `type : Type u`.
  -/
  level : Level
  /--
  The default element of the sort.
  -/
  default : Expr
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
  The overall size of the sort.
  -/
  size : Nat
  /--
  All elements of the sort as a concatenation of the lists of `segments`.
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
  A proof that `elemList.length = size`.
  -/
  elemListLength : Expr
  deriving Inhabited

/--
A description of a segment of the elements of a sort.
This can be "compiled" to a full `Segment` (see there for further details).
-/
public structure SegmentDescr where
  /--
  The list of sort elements in this segment.
  -/
  list : Expr
  /--
  The length of `list`.
  -/
  length : Nat
  /--
  A proof that `List.length list = toExpr length`
  -/
  lengthProof : Expr
  /--
  The head symbols of this `SegmentDescr` used `BvSortInfo`'s segment index.
  -/
  heads : Array Expr
  /--
  Given an expression `e` that is guaranteed to be a part of this segment returns a proof that
  `e ∈ segment.list`, otherwise panics.
  -/
  mkMem : Expr → Expr
  /--
  Given an expression `e` that is guaranteed to be part of this segment may return the index of
  this element and a proof that `segment.list[idx]? = some e`. This feature is not supported by all
  segments. If it is supported the segment may be used for symmetry breaking.
  -/
  mkIdx? : Expr → Option (Nat × Expr) := fun _ => none
  /--
  This is the template for the encoding function from members of this sort to their BitVec encoding.
  It is parametrized over the universe and `liftMem` because we need to first compute the entire
  universe before being able to compute the encoding. During compilation to `Segment` this is turned
  into `Segment.encode`.
  -/
  encodeTemplate : BvUniverse → (liftMem : Expr → Expr → Expr) →
    Sym.SymM ((encodeArg : Expr → Option EncodedTerm) → Expr → Option EncodedTerm)
  deriving Inhabited

/--
We split the elements of a sort up into multiple `Segment`s depending on the way they are generated.
For example, a problem might have two sorts `α` and `β` with elements a₁, a₂ and b₁, b₂ respectively.
Additionally there might exists a function `f : α → β`. The sort `β` would then be represented by
two segments:
1. A segment carrying the constant `b₁`, `b₂`.
2. A segment that carries the memebers `f a₁` and `f a₂` by mapping `f` over the fully assembled
   sort membership list of `α`.

This approach allows us to accomodate different kinds of elements within a sort as well as deriving
elements of one sort from another sort easily.
-/
public structure Segment extends SegmentDescr where
  /--
  A proof that `∀ x, x ∈ segment.list → x ∈ bvSortInfo.elemList`.
  -/
  liftMemProof : Expr
  /--
  Given `i`, `x` and a proof of `segment.list[i]? = some x` produces `i'` and `elemList[i'] = some x`.
  Where `i'` may be shifted to account for the position of the segment in the list.
  -/
  liftIdxProof : Nat → Expr → Expr → Nat × Expr
  /--
  Try to encode an element of this segment to its `BitVec` encoding.
  `encodeArg` can be used to recursively encode other subterms that might occur as arguments within
  the target term.
  -/
  encode : (encodeArg : Expr → Option EncodedTerm) → Expr → Option EncodedTerm
  deriving Inhabited

/--
Get a proof that `x ∈ bvSortInfo.elemList` given `mem : x ∈ segment.list`.
-/
public def Segment.liftMem (segment : Segment) (x mem : Expr) : Expr :=
  segment.liftMemProof.beta #[x, mem]

/--
Information about a BitVec encoded sort in a many-sorted EPR problem.
-/
public structure BvSortInfo extends BvUniverse where
  /--
  The different segments that the universe of the sort consists of.
  -/
  segments : Array Segment
  /--
  For each head symbol registered by a segment the index of that segment.
  -/
  segmentIdx : Std.HashMap Expr Nat
  deriving Inhabited

/--
The BitVec type associated with the sort described by `info`.
-/
@[inline]
public def BvUniverse.bvType (info : BvUniverse) : Expr := toTypeExpr (BitVec info.width)

/--
Apply the sorts BitVec injection to `e`.
-/
@[inline]
public def BvUniverse.appToBv (info : BvUniverse) (e : Expr) : Expr := mkApp info.toBv e

/--
Apply the sorts left inverse of its BitVec injection to the `BitVec` expression `bv`.
-/
@[inline]
public def BvUniverse.appToSort (info : BvUniverse) (bv : Expr) : Expr := mkApp info.toSort bv

/--
The bound `bv.ult size = true` of a `BitVec` expression `bv` that ranges over the encodings of the
elements of the sort.
-/
public def BvUniverse.mkGuard (info : BvUniverse) (bv : Expr) : Expr :=
  let size := toExpr (BitVec.ofNat info.width info.size)
  let ult := mkApp3 (mkConst ``BitVec.ult) (toExpr info.width) bv size
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) ult (toExpr true)

/--
Apply `inImage` to `bv`
-/
@[inline]
public def BvUniverse.mkInImage (info : BvUniverse) (bv : Expr) : Expr := mkApp info.inImage bv

public def mkListMem (level : Level) (type list e : Expr) : Expr :=
  let listType := mkApp (mkConst ``List [level]) type
  mkApp5 (mkConst (bootstrapRelationName ``Membership.mem) [level, level]) type listType (mkApp (mkConst ``List.instMembership [level]) type) list e

/--
A proof of `info.mkGuard bv` from a proof of `info.mkInImage bv`.
-/
public def BvUniverse.mkGuardProof (info : BvUniverse) (bv imageProof : Expr) : Expr :=
  mkApp8
    (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.ult_of_inImage [info.level])
    info.type (toExpr info.width) info.elemList info.elemListLt (toExpr info.size) info.elemListLength
    bv imageProof

/--
Given an expression `e` try to find the segment in `info` that it belongs to.
-/
public def BvSortInfo.segmentOf? (info : BvSortInfo) (e : Expr) : Option Segment := do
  info.segments[← info.segmentIdx[e.getAppFn]?]?

/--
Given an expression `e` prove that `e ∈ info.elemList`. This may panic if `e` is not a member.
-/
public def BvSortInfo.mkMemProof (info : BvSortInfo) (e : Expr) : Expr :=
  match info.segmentOf? e with
  | some segment => segment.liftMem e (segment.mkMem e)
  | none => panic! s!"{e} is not in a segment of the EPR sort {info.type}"

/--
Given an expression `e` try to find `some (idx, h)` where `h : info.elemList[idx]? = some e`.
This may return `none` if the segment that `e` is a part of does not support index proofs.
This may panic if `e` is not a member of `elemList`.
-/
public def BvSortInfo.mkIdxProof? (info : BvSortInfo) (e : Expr) : Option (Nat × Expr) := do
  let segment ← info.segmentOf? e
  let (idx, proof) ← segment.mkIdx? e
  return segment.liftIdxProof idx e proof

/--
Try to encode an element of this sort into its BitVec representation.
`encodeArg` is used to recursively encode other subterms that might occur as arguments within `e`.
-/
public def BvSortInfo.encode? (info : BvSortInfo) (encodeArg : Expr → Option EncodedTerm)
    (e : Expr) : Option EncodedTerm := do
  (← info.segmentOf? e).encode encodeArg e

/--
A proof of `info.mkInImage (info.appToBv e)` from a proof of `e ∈ elemList`.
-/
public def BvUniverse.mkImageProof (info : BvUniverse) (e memProof : Expr) : Expr :=
  mkApp5
    (mkConst ``Std.Tactic.BVDecide.EPR.BitVec.inImage_toBvAux [info.level])
    info.type (toExpr info.width) info.elemList e memProof

/--
A proof of `info.appToSort (info.appToBv e) = e` from a proof of `e ∈ elemList`.
-/
public def BvUniverse.mkDecodeProof (info : BvUniverse) (e memProof : Expr) : Expr :=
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
  A proof that `bv` is the encoding of an element of the sort, as stated by `BvUniverse.mkInImage`.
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

public def contains (elems : IntroducedElements) (elem : IntroducedElement) : Bool :=
  elems.index.contains elem.bv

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
    (args : Array IntroducedElement) : Sym.SymM IntroducedElement := do
  let bv ← Sym.shareCommon <| template.bv.beta (args.map (·.bv))
  let imageProof := template.imageProof.beta (args.map (·.bv) ++ args.map (·.imageProof))
  return { bv, imageProof, display := bv }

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
  Information about the functions participating in the problem.
  -/
  funInfo : Std.HashMap Expr FunInfo := {}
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
