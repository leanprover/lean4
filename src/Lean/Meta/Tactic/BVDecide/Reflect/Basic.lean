/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Std.Data.HashMap
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
import Lean.Data.RArray
public import Lean.Meta.Sym.SymM
public import Lean.Meta.Tactic.BVDecide.Normalize.Basic

public section

/-!
This module contains the implementation of the reflection monad, used by all other components of this
directory.
-/

namespace Lean.Meta.Tactic.BVDecide

open Std.Tactic.BVDecide

instance : ToExpr BVBinOp where
  toExpr x :=
    match x with
    | .and => mkConst ``BVBinOp.and
    | .or => mkConst ``BVBinOp.or
    | .xor => mkConst ``BVBinOp.xor
    | .add => mkConst ``BVBinOp.add
    | .mul => mkConst ``BVBinOp.mul
    | .udiv => mkConst ``BVBinOp.udiv
    | .umod => mkConst ``BVBinOp.umod
  toTypeExpr := mkConst ``BVBinOp

instance : ToExpr BVUnOp where
  toExpr x :=
    match x with
    | .not => mkConst ``BVUnOp.not
    | .rotateLeft n => mkApp (mkConst ``BVUnOp.rotateLeft) (toExpr n)
    | .rotateRight n => mkApp (mkConst ``BVUnOp.rotateRight) (toExpr n)
    | .arithShiftRightConst n => mkApp (mkConst ``BVUnOp.arithShiftRightConst) (toExpr n)
    | .reverse => mkConst ``BVUnOp.reverse
    | .clz => mkConst ``BVUnOp.clz
    | .cpop => mkConst ``BVUnOp.cpop
  toTypeExpr := mkConst ``BVUnOp

instance : ToExpr (BVExpr w) where
  toExpr x := go x
  toTypeExpr := mkApp (mkConst ``BVExpr) (toExpr w)
where
  go {w : Nat} : BVExpr w → Expr
    | .var idx => mkApp2 (mkConst ``BVExpr.var) (toExpr w) (toExpr idx)
    | .const val => mkApp2 (mkConst ``BVExpr.const) (toExpr w) (toExpr val)
    | .bin lhs op rhs => mkApp4 (mkConst ``BVExpr.bin) (toExpr w) (go lhs) (toExpr op) (go rhs)
    | .un op operand => mkApp3 (mkConst ``BVExpr.un) (toExpr w) (toExpr op) (go operand)
    | .append (w := w) (l := l) (r := r) lhs rhs _ =>
      let wExpr := toExpr w
      let proof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) wExpr
      mkApp6 (mkConst ``BVExpr.append) (toExpr l) (toExpr r) wExpr (go lhs) (go rhs) proof
    | .replicate (w' := newWidth) (w := oldWidth) w inner _ =>
      let newWExpr := toExpr newWidth
      let proof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) newWExpr
      mkApp5 (mkConst ``BVExpr.replicate) (toExpr oldWidth) newWExpr (toExpr w) (go inner) proof
    | .extract (w := oldWidth) hi lo expr =>
      mkApp4 (mkConst ``BVExpr.extract) (toExpr oldWidth) (toExpr hi) (toExpr lo) (go expr)
    | .shiftLeft (m := m) (n := n) lhs rhs =>
      mkApp4 (mkConst ``BVExpr.shiftLeft) (toExpr m) (toExpr n) (go lhs) (go rhs)
    | .shiftRight (m := m) (n := n) lhs rhs =>
      mkApp4 (mkConst ``BVExpr.shiftRight) (toExpr m) (toExpr n) (go lhs) (go rhs)
    | .arithShiftRight (m := m) (n := n) lhs rhs =>
      mkApp4 (mkConst ``BVExpr.arithShiftRight) (toExpr m) (toExpr n) (go lhs) (go rhs)
    | .parPreSum (w := w) l expr =>
      mkApp3 (mkConst ``BVExpr.parPreSum) (toExpr w) (toExpr l) (go expr)

instance : ToExpr BVBinPred where
  toExpr x :=
    match x with
    | .eq => mkConst ``BVBinPred.eq
    | .ult => mkConst ``BVBinPred.ult
  toTypeExpr := mkConst ``BVBinPred

instance : ToExpr Gate where
  toExpr x :=
    match x with
    | .and => mkConst ``Gate.and
    | .xor => mkConst ``Gate.xor
    | .beq => mkConst ``Gate.beq
    | .or => mkConst ``Gate.or
  toTypeExpr := mkConst ``Gate

instance : ToExpr BVPred where
  toExpr x := go x
  toTypeExpr := mkConst ``BVPred
where
  go : BVPred → Expr
  | .bin (w := w) lhs op rhs =>
    mkApp4 (mkConst ``BVPred.bin) (toExpr w) (toExpr lhs) (toExpr op) (toExpr rhs)
  | .getLsbD (w := w) expr idx =>
    mkApp3 (mkConst ``BVPred.getLsbD) (toExpr w) (toExpr expr) (toExpr idx)


instance : ToExpr BVLogicalExpr where
  toExpr x := go x
  toTypeExpr := mkConst ``BVLogicalExpr
where
  go : BVLogicalExpr → Expr
    | .literal lit => mkApp (mkConst ``BVLogicalExpr.literal) (toExpr lit)
    | .const b => mkApp (mkConst ``BVLogicalExpr.const) (toExpr b)
    | .not x => mkApp (mkConst ``BVLogicalExpr.not) (go x)
    | .gate g x y => mkApp3 (mkConst ``BVLogicalExpr.gate) (toExpr g) (go x) (go y)
    | .ite d l r => mkApp3 (mkConst ``BVLogicalExpr.ite) (go d) (go l) (go r)


open Lean.Meta

/--
A `BitVec` atom.
-/
structure Atom where
  /--
  The width of the `BitVec` that is being abstracted.
  -/
  width : Nat
  /--
  A unique numeric identifier for the atom.
  -/
  atomNumber : Nat
  /--
  Whether the atom is synthetic. The effect of this is that values for this atom are not considered
  for the counter example derivation. This is for example useful when we introduce an atom over
  an expression, together with additional lemmas that fully describe the behavior of the atom.
  -/
  synthetic : Bool

structure Context where
  hypotheses : Array Normalize.Hyp
  config : Elab.Tactic.BVDecide.BVDecideConfig

def mkBoolAtomWrapper (e : Expr) : Sym.SymM Expr :=
  Sym.share <| mkApp (mkConst ``BitVec.ofBool) e

/--
An atom interpreted by the UF theory.
-/
structure FunAtom where
  /--
  The function expression associated with the atom.
  -/
  funExpr : Expr
  /--
  If true then the actual atom is `BitVec.ofBool funExpr`.
  -/
  isBoolAtom : Bool

def FunAtom.atomExpr (funAtom : FunAtom) : Sym.SymM Expr :=
  if funAtom.isBoolAtom then mkBoolAtomWrapper funAtom.funExpr else pure funAtom.funExpr

/--
The state associated with the theory of uninterpreted functions (UF).
-/
structure FunState where
  /--
  The list of function atoms collected so far.
  -/
  atoms : Array FunAtom := #[]
  /--
  The list of congruence masks per function atom.
  -/
  masks : Array (Array Bool) := #[]
  /--
  The function atoms with their congruence-relevant arguments abstracted as lambda binders.
  -/
  patterns : Array Expr := {}

/--
The state associated with the EPR theory.
-/
structure EprState where
  problem : EPR.EprBvProblem := {}

/--
Theory solver state.
-/
structure TheoryState where
  /--
  State associated with the theory of uninterpreted functions (UF).
  -/
  funState : FunState := {}
  /--
  State associated with the EPR solver.
  -/
  eprState : EprState := {}

/--
The state of the reflection monad
-/
structure State where
  /--
  The atoms encountered so far. Saved as a map from `BitVec` expressions to a (width, atomNumber)
  pair.
  -/
  atoms : Std.HashMap Sym.ExprPtr Atom := {}
  /--
  A cache for `atomsAssignmentExpr`. If it is `none` the cache is currently invalidated as new atoms
  have been added since it was last updated, if it is `some` it must be consistent with the atoms
  contained in `atoms`.
  -/
  atomsAssignmentExprCache : Option Expr := none
  /--
  The equivalent of `atomsAssignmentExprCache` but computed as a efficiently computable hashmap.
  -/
  atomsAssignmentMapCache : Option (Std.HashMap Nat (Nat × Expr × Bool)) := none
  /--
  Cached calls to `evalsAtAtoms` of various reflection structures. Whenever `atoms` is modified
  this cache is invalidated as `evalsAtAtoms` relies on `atoms`.
  -/
  evalsAtCache : Std.HashMap Sym.ExprPtr (Option Expr) := {}
  /--
  State for theory solvers.
  -/
  theoryState : TheoryState := {}

/--
The reflection monad, used to track `BitVec` variables that we see as we traverse the context.
-/
abbrev ReifyM := ReaderT Context StateRefT State Grind.GrindM

/--
A reified version of an `Expr` representing a `BVExpr`.
-/
structure ReifiedBVExpr where
  width : Nat
  /--
  The reified expression.
  -/
  bvExpr : BVExpr width
  /--
  The expression that was reflected, used for caching of `evalsAtAtoms`.
  -/
  originalExpr : Expr
  /--
  A proof that `bvExpr.eval atomsAssignment = originalExpr`, none if it holds by `rfl`.
  -/
  evalsAtAtoms' : ReifyM (Option Expr)
  /--
  A cache for `toExpr bvExpr`.
  -/
  expr : Expr

def ReifiedBVExpr.evalsAtAtoms (reified : ReifiedBVExpr) : ReifyM (Option Expr) := do
  let key := { expr := reified.originalExpr }
  match (← get).evalsAtCache[key]? with
  | some hit => return hit
  | none =>
    let proof? ← reified.evalsAtAtoms'
    modify fun s => { s with evalsAtCache :=  s.evalsAtCache.insert key proof? }
    return proof?

/--
A reified version of an `Expr` representing a `BVPred`.
-/
structure ReifiedBVPred where
  /--
  The reified expression.
  -/
  bvPred : BVPred
  /--
  The expression that was reflected, usef for caching of `evalsAtAtoms`.
  -/
  originalExpr : Expr
  /--
  A proof that `bvPred.eval atomsAssignment = originalExpr`, none if it holds by `rfl`.
  -/
  evalsAtAtoms' : ReifyM (Option Expr)
  /--
  A cache for `toExpr bvPred`
  -/
  expr : Expr

def ReifiedBVPred.evalsAtAtoms (reified : ReifiedBVPred) : ReifyM (Option Expr) := do
  let key := { expr := reified.originalExpr }
  match (← get).evalsAtCache[key]? with
  | some hit => return hit
  | none =>
    let proof? ← reified.evalsAtAtoms'
    modify fun s => { s with evalsAtCache :=  s.evalsAtCache.insert key proof? }
    return proof?

/--
A reified version of an `Expr` representing a `BVLogicalExpr`.
-/
structure ReifiedBVLogical where
  /--
  The reified expression.
  -/
  bvExpr : BVLogicalExpr
  /--
  The expression that was reflected, usef for caching of `evalsAtAtoms`.
  -/
  originalExpr : Expr
  /--
  A proof that `bvExpr.eval atomsAssignment = originalExpr`, none if it holds by `rfl`.
  -/
  evalsAtAtoms' : ReifyM (Option Expr)
  /--
  A cache for `toExpr bvExpr`
  -/
  expr : Expr

def ReifiedBVLogical.evalsAtAtoms (reified : ReifiedBVLogical) : ReifyM (Option Expr) := do
  let key := { expr := reified.originalExpr }
  match (← get).evalsAtCache[key]? with
  | some hit => return hit
  | none =>
    let proof? ← reified.evalsAtAtoms'
    modify fun s => { s with evalsAtCache :=  s.evalsAtCache.insert key proof? }
    return proof?

/--
A reified version of an `Expr` representing a `BVLogicalExpr` that we know to be true.
-/
structure SatAtBVLogical where
  /--
  The reified expression.
  -/
  bvExpr : BVLogicalExpr
  /--
  A proof that `bvExpr.eval atomsAssignment = true`.
  -/
  satAtAtoms : ReifyM Expr
  /--
  A cache for `toExpr bvExpr`
  -/
  expr : Expr


namespace ReifyM

/--
Run a reflection computation as a `SymM` one.
-/
def run (m : ReifyM α) (hypotheses : Array Normalize.Hyp) (cfg : Elab.Tactic.BVDecide.BVDecideConfig) (epr : EPR.EprBvProblem) : Grind.GrindM α := do
  let hypotheses ← hypotheses.mapM fun hyp => return { hyp with type := ← Sym.shareCommon hyp.type }
  ReaderT.run m { hypotheses, config := cfg } |>.run' { theoryState := { eprState := { problem := epr } }}

/--
Retrieve the atoms as pairs of their width and expression.
-/
def atoms : ReifyM (Array (Nat × Expr)) := do
  let sortedAtoms := (← getThe State).atoms.toArray.qsort (·.2.atomNumber < ·.2.atomNumber)
  return sortedAtoms.map (fun (expr, {width, ..}) => (width, expr.expr))

def atomsAssignmentMap : ReifyM (Std.HashMap Nat (Nat × Expr × Bool)) := do
  match (← getThe State).atomsAssignmentMapCache with
  | some cache => return cache
  | none => updateAtomsAssignment
where
  updateAtomsAssignment : ReifyM (Std.HashMap Nat (Nat × Expr × Bool)) := do
    let atomsPairs := (← getThe State).atoms.toList.map fun (expr, {width, atomNumber, synthetic}) =>
      (atomNumber, (width, expr.expr, synthetic))
    let atomsAssignment := Std.HashMap.ofList atomsPairs
    modify fun s => { s with atomsAssignmentMapCache := some atomsAssignment }
    return atomsAssignment

/--
Retrieve a `BitVec.Assignment` representing the atoms we found so far.
-/
def atomsAssignmentExpr : ReifyM Expr := do
  match (← getThe State).atomsAssignmentExprCache with
  | some cache => return cache
  | none => updateAtomsAssignment
where
  updateAtomsAssignment : ReifyM Expr := do
    let as ← atoms
    if h : 0 < as.size then
      let ras := Lean.RArray.ofArray as h
      let packedType := mkConst ``BVExpr.PackedBitVec
      let pack := fun (width, expr) => mkApp2 (mkConst ``BVExpr.PackedBitVec.mk) (toExpr width) expr
      let newAtomsAssignment ← Sym.shareCommon <| ← ras.toExpr packedType pack
      modify fun s => { s with atomsAssignmentExprCache := some newAtomsAssignment }
      return newAtomsAssignment
    else
      throwError "updateAtomsAssignment should only be called when there is an atom"

def isAtom (e : Expr) : ReifyM Bool := do
  return (← getThe State).atoms.contains { expr := e }

def getAtomNumber (e : Expr) : ReifyM (Option Nat) := do
  let key : Sym.ExprPtr := { expr := e }
  return (← getThe State).atoms[key]?.map (·.atomNumber)

/--
Look up an expression in the atoms, recording it if it has not previously appeared.
-/
def lookup (e : Expr) (width : Nat) (synthetic : Bool) : ReifyM Nat := do
  let key := { expr := e }
  match (← getThe State).atoms[key]? with
  | some atom =>
    if width != atom.width then
      panic! "The same atom occurs with different widths, this is a bug"
    return atom.atomNumber
  | none =>
    trace[Meta.Tactic.bv] "New atom of width {width}, synthetic? {synthetic}: {e}"
    let ident ← modifyGetThe State fun s =>
      let newAtom := { width, synthetic, atomNumber := s.atoms.size }
      let newAtomNumber := s.atoms.size
      let s := {
        s with
          atoms := s.atoms.insert key newAtom,
          -- must clear the caches as they depend on `atoms`.
          atomsAssignmentExprCache := none
          atomsAssignmentMapCache := none
          evalsAtCache := {}
      }
      (newAtomNumber, s)
    return ident

@[inline]
def modifyTheoryState (f : TheoryState → TheoryState) : ReifyM Unit := do
  modify fun s => { s with theoryState := f s.theoryState }

@[specialize]
def simplifyBinaryProof' (mkFRefl : Expr → Expr) (fst : Expr) (fproof : Option Expr)
    (mkSRefl : Expr → Expr) (snd : Expr) (sproof : Option Expr) : Option (Expr × Expr) := do
  match fproof, sproof with
  | some fproof, some sproof => some (fproof, sproof)
  | some fproof, none => some (fproof, mkSRefl snd)
  | none, some sproof => some (mkFRefl fst, sproof)
  | none, none => none

@[specialize]
def simplifyBinaryProof (mkRefl : Expr → Expr) (fst : Expr) (fproof : Option Expr) (snd : Expr)
    (sproof : Option Expr) : Option (Expr × Expr) := do
  simplifyBinaryProof' mkRefl fst fproof mkRefl snd sproof

@[specialize]
def simplifyTernaryProof (mkRefl : Expr → Expr) (fst : Expr) (fproof : Option Expr) (snd : Expr)
    (sproof : Option Expr) (thd : Expr) (tproof : Option Expr) : Option (Expr × Expr × Expr) := do
  match fproof, simplifyBinaryProof mkRefl snd sproof thd tproof with
  | some fproof, some stproof => some (fproof, stproof)
  | some fproof, none => some (fproof, mkRefl snd, mkRefl thd)
  | none, some stproof => some (mkRefl fst, stproof)
  | none, none => none

@[inline]
def getHyps : ReifyM (Array Normalize.Hyp) := return (← read).hypotheses

end ReifyM

/--
The state of the lemma reflection monad.
-/
structure LemmaState where
  /--
  The list of top level lemmas that got created on the fly during reflection.
  -/
  lemmas : Array SatAtBVLogical := #[]
  /--
  Cache for reification of `BVExpr`.
  -/
  bvExprCache : Std.HashMap Sym.ExprPtr (Option ReifiedBVExpr) := {}
  /--
  Cache for reification of `BVPred`.
  -/
  bvPredCache : Std.HashMap Sym.ExprPtr (Option ReifiedBVPred) := {}
  /--
  Cache for reification of `BVLogicalExpr`.
  -/
  bvLogicalCache : Std.HashMap Sym.ExprPtr (Option ReifiedBVLogical) := {}

/--
The lemma reflection monad. It extends the usual reflection monad `ReifyM` by adding the ability to
add additional top level lemmas on the fly.
-/
abbrev LemmaM := StateRefT LemmaState ReifyM

namespace LemmaM

def run (m : LemmaM α) (state : LemmaState := {}) : ReifyM (α × Array SatAtBVLogical) := do
  let (res, state) ← StateRefT'.run m state
  return (res, state.lemmas)

/--
Add another top level lemma.
-/
def addLemma (lemma : SatAtBVLogical) : LemmaM Unit := do
  modify fun s => { s with lemmas := s.lemmas.push lemma }

/--
Drop all of the lemmas recorded so far.
-/
def resetLemmas : LemmaM Unit := do
  modify fun s => { s with lemmas := #[] }

def getLemmas : LemmaM (Array SatAtBVLogical) :=
  return (← get).lemmas

@[specialize]
def withBVExprCache (e : Expr) (f : Expr → LemmaM (Option ReifiedBVExpr)) :
    LemmaM (Option ReifiedBVExpr) := do
  let key := { expr := e }
  match (← get).bvExprCache[key]? with
  | some hit => return hit
  | none =>
    let res ← f e
    modify fun s => { s with bvExprCache := s.bvExprCache.insert key res }
    return res

@[specialize]
def withBVPredCache (e : Expr) (f : Expr → LemmaM (Option ReifiedBVPred)) :
    LemmaM (Option ReifiedBVPred) := do
  let key := { expr := e }
  match (← get).bvPredCache[key]? with
  | some hit => return hit
  | none =>
    let res ← f e
    modify fun s => { s with bvPredCache := s.bvPredCache.insert key res }
    return res

@[specialize]
def withBVLogicalCache (e : Expr) (f : Expr → LemmaM (Option ReifiedBVLogical)) :
    LemmaM (Option ReifiedBVLogical) := do
  let key := { expr := e }
  match (← get).bvLogicalCache[key]? with
  | some hit => return hit
  | none =>
    let res ← f e
    modify fun s => { s with bvLogicalCache := s.bvLogicalCache.insert key res }
    return res

end LemmaM

end Lean.Meta.Tactic.BVDecide
