/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init
public import Lean.Kernel.VM.Spec
import all Init.ShareCommon
public import Lean.Kernel.VM.Basic
public import Lean.Kernel.VM.SourceTerm
public import Std.Data.TreeMap.Basic

/-! Source layouts carried by branches until the VM first requests them. -/

@[expose] public section
namespace Lean.Kernel.VM.Core
open Lean

-- Static declarations do not capture source expressions or local variables.
-- A primitive name determines the implementation via builtin?.
inductive Static where
  | builtin (n : Name)
  | typedBinary (n : Name)
  | ctor (n : Name) (arity tag params : Nat)
  | unknown (n : Name)
  deriving DecidableEq

end Lean.Kernel.VM.Core

namespace Lean.Kernel.VM.Refinement
open Lean

namespace Wrapper
structure Layer where
  ind : Name
  ctor : Name
  deriving DecidableEq

end Wrapper

/-- A constructor row lists the types of its fields. A payload index selects a
nonrecursive field. A missing index denotes a recursive child. -/
abbrev FamilyRows := List (Name × List (Option Nat))

def familyRowsHash (rows : FamilyRows) : UInt64 :=
  rows.foldl (fun h (n, slots) =>
    slots.foldl (fun acc s => mixHash acc (match s with | none => 1 | some k => k.toUInt64 + 2))
      (mixHash h n.hash)) 11

-- Cache the hash at construction. A layout can be a DAG with the same
-- child in several fields. Rehashing the children would unfold this DAG.
mutual
inductive ScalarType where
  | nat
  | natCase (positive : Bool)
  | bool
  | array (elem : ScalarType)
  | wrap (layer : Wrapper.Layer) (elem : ScalarType)
  | erased
  /-- A retained type argument. Its contents cannot be inspected as data. -/
  | type
  /-- The head and all operands can participate in endpoint comparison. -/
  | carrier
  /-- A cold callback cannot return a usable value in this execution. -/
  | bottom
  | int
  | record (ctor : Name) (tag : Nat) (types : FieldTypes)
  | tree (node tip : Name) (payload : FieldTypes)
  | family (rows : FamilyRows) (payload : FieldTypes)
  | emptyList (elem : ScalarType)
  | list (elem : ScalarType)
  | chunk (elem : ScalarType)
  | methods (args : FieldTypes) (out : MethodResult)
  | option (elem : ScalarType)
  | quot (elem : ScalarType)
  | quotFn (args : FieldTypes) (out : MethodResult)
  | bytes
  | string
  | utf8
  | enum (ind : Name)
  | choice (a b : ScalarType)
with
  @[computed_field, inline] layoutHash : ScalarType → UInt64
    | .nat => 0
    | .natCase p => mixHash 1 (hash p)
    | .bool => 2
    | .array a => mixHash 3 a.layoutHash
    | .wrap w a => mixHash w.ctor.hash a.layoutHash
    | .erased => 5
    | .type => 6
    | .carrier => 7
    | .bottom => 8
    | .int => 9
    | .record n _ fs => mixHash n.hash fs.layoutHash
    | .tree n _ fs => mixHash n.hash fs.layoutHash
    | .family rows fs => mixHash 12 (mixHash (familyRowsHash rows) fs.layoutHash)
    | .emptyList a => mixHash 13 a.layoutHash
    | .list a => mixHash 14 a.layoutHash
    | .chunk a => mixHash 15 a.layoutHash
    | .methods args out => mixHash args.layoutHash out.layoutHash
    | .option a => mixHash 17 a.layoutHash
    | .quot a => mixHash 18 a.layoutHash
    | .quotFn args out => mixHash 24 (mixHash args.layoutHash out.layoutHash)
    | .bytes => 19
    | .string => 20
    | .utf8 => 21
    | .enum n => n.hash
    | .choice a b => mixHash a.layoutHash b.layoutHash

inductive FieldTypes where
  | nil
  | cons (ty : ScalarType) (tail : FieldTypes)
  | saturated (args : FieldTypes) (ret : ScalarType) (tail : FieldTypes)
  | method (args : FieldTypes) (out : MethodResult) (tail : FieldTypes)
with
  @[computed_field, inline] layoutHash : FieldTypes → UInt64
    | .nil => 0
    | .cons a ts => mixHash a.layoutHash ts.layoutHash
    | .saturated args ret ts => mixHash args.layoutHash (mixHash ret.layoutHash ts.layoutHash)
    | .method args out ts => mixHash args.layoutHash (mixHash out.layoutHash ts.layoutHash)

/-- A caller can supply a whole group or split it into smaller applications. -/
inductive MethodResult where
  | data (ty : ScalarType)
  | more (args : FieldTypes) (out : MethodResult)
with
  @[computed_field, inline] layoutHash : MethodResult → UInt64
    | .data a => a.layoutHash
    | .more args out => mixHash args.layoutHash out.layoutHash
end

set_option maxHeartbeats 1500000 in
mutual
def ScalarType.compareShared (a b : @& ScalarType) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => by
    cases a <;> cases b <;> simp <;> try exact inferInstance
    all_goals repeat' first
      | exact inferInstance
      | refine @instDecidableAnd _ _ ?_ ?_
      | exact ScalarType.compareShared _ _
      | exact FieldTypes.compareShared _ _
      | exact MethodResult.compareShared _ _
termination_by structural a

def FieldTypes.compareShared (a b : @& FieldTypes) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => by
    cases a <;> cases b <;> simp <;> try exact inferInstance
    all_goals repeat' first
      | exact inferInstance
      | refine @instDecidableAnd _ _ ?_ ?_
      | exact ScalarType.compareShared _ _
      | exact FieldTypes.compareShared _ _
      | exact MethodResult.compareShared _ _
termination_by structural a

def MethodResult.compareShared (a b : @& MethodResult) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => by
    cases a <;> cases b <;> simp <;> try exact inferInstance
    all_goals repeat' first
      | exact inferInstance
      | refine @instDecidableAnd _ _ ?_ ?_
      | exact ScalarType.compareShared _ _
      | exact FieldTypes.compareShared _ _
      | exact MethodResult.compareShared _ _
termination_by structural a

end

-- Two branches can construct independent copies of a shared layout. Try
-- structural comparison first. When the work budget runs out, share subtrees
-- across both inputs so pointer equality can stop at the first shared node.
@[inline] def compareLayout {α : Type} (eq : DecidableEq α) (a b : @& α) : Decidable (a = b) :=
  let p := ShareCommon.shareCommon (a,b)
  letI := eq p.1 p.2
  have h : p = (a,b) := by rfl
  decidable_of_iff (p.1 = p.2) (by rw [h])

/-- All fields share one budget. Zero requests a restart with common subtrees
shared. One means unequal. On success, `n + 2` encodes `n` remaining visits.
`Squash` lets us skip pointer-equal nodes without exposing the remaining
budget outside the equality decision. -/
abbrev LayoutCheck (p : Prop) := Squash {n : Nat // n ≠ 0 → (n ≠ 1 ↔ p)}

@[inline] def LayoutCheck.done (fuel : Nat) (p : Prop) [Decidable p] : LayoutCheck p :=
  if h : p then .mk ⟨fuel + 2, by simp [h]⟩ else .mk ⟨1, by simp [h]⟩

@[inline] def LayoutCheck.and {p q : Prop} (x : LayoutCheck p)
    (next : Nat → LayoutCheck q) : LayoutCheck (p ∧ q) :=
  x.lift fun x =>
    if h : x.val ≤ 1 then
      .mk ⟨x.val, fun nz => by
        have ne : ¬ p := fun hp => (x.property nz).mpr hp (by omega)
        simp [ne, show x.val = 1 by omega]⟩
    else
      have hp := (x.property (by omega)).mp (by omega)
      (next (x.val - 2)).lift fun y => .mk ⟨y.val, fun nz => by simp [y.property nz, hp]⟩

-- The address test only selects a comparison. Even on a match, `eq`
-- must establish equality. Its first step is `withPtrEqDecEq`.
@[inline] def LayoutCheck.visit {α : Type} (eq : DecidableEq α) (a b : @& α)
    (budget : Nat) (next : Nat → LayoutCheck (a = b)) : LayoutCheck (a = b) :=
  withPtrAddr a (fun x => withPtrAddr b (fun y =>
    if x == y then @LayoutCheck.done budget (a = b) (eq a b)
    else if budget == 0 then .mk ⟨0, by simp⟩
    else next (budget - 1)) (fun _ _ => Subsingleton.elim ..))
    (fun _ _ => Subsingleton.elim ..)

set_option maxHeartbeats 1500000 in
mutual
def ScalarType.checkLayout (budget : Nat) (a b : @& ScalarType) : LayoutCheck (a = b) :=
  LayoutCheck.visit ScalarType.compareShared a b budget fun fuel => by
    cases a <;> cases b <;> simp <;> try exact LayoutCheck.done fuel _
    all_goals repeat' first
      | exact LayoutCheck.done fuel _
      | refine LayoutCheck.and ?_ (fun fuel => ?_)
      | exact ScalarType.checkLayout fuel _ _
      | exact FieldTypes.checkLayout fuel _ _
      | exact MethodResult.checkLayout fuel _ _
termination_by structural a

def FieldTypes.checkLayout (budget : Nat) (a b : @& FieldTypes) : LayoutCheck (a = b) :=
  LayoutCheck.visit FieldTypes.compareShared a b budget fun fuel => by
    cases a <;> cases b <;> simp <;> try exact LayoutCheck.done fuel _
    all_goals repeat' first
      | exact LayoutCheck.done fuel _
      | refine LayoutCheck.and ?_ (fun fuel => ?_)
      | exact ScalarType.checkLayout fuel _ _
      | exact FieldTypes.checkLayout fuel _ _
      | exact MethodResult.checkLayout fuel _ _
termination_by structural a

def MethodResult.checkLayout (budget : Nat) (a b : @& MethodResult) : LayoutCheck (a = b) :=
  LayoutCheck.visit MethodResult.compareShared a b budget fun fuel => by
    cases a <;> cases b <;> simp <;> try exact LayoutCheck.done fuel _
    all_goals repeat' first
      | exact LayoutCheck.done fuel _
      | refine LayoutCheck.and ?_ (fun fuel => ?_)
      | exact ScalarType.checkLayout fuel _ _
      | exact FieldTypes.checkLayout fuel _ _
      | exact MethodResult.checkLayout fuel _ _
termination_by structural a

end

@[inline] def LayoutCheck.finish {α : Type} (eq : DecidableEq α) (a b : @& α)
    (check : LayoutCheck (a = b)) : Decidable (a = b) :=
  check.lift fun check =>
    if h : check.val = 0 then compareLayout eq a b
    else decidable_of_iff (check.val ≠ 1) (check.property h)

def layoutBudget := 8192

def ScalarType.eqDec (a b : @& ScalarType) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if h : a.layoutHash ≠ b.layoutHash then isFalse (fun e => h (e ▸ rfl)) else
    LayoutCheck.finish ScalarType.compareShared a b (ScalarType.checkLayout layoutBudget a b)

def FieldTypes.eqDec (a b : @& FieldTypes) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if h : a.layoutHash ≠ b.layoutHash then isFalse (fun e => h (e ▸ rfl)) else
    LayoutCheck.finish FieldTypes.compareShared a b (FieldTypes.checkLayout layoutBudget a b)

def MethodResult.eqDec (a b : @& MethodResult) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if h : a.layoutHash ≠ b.layoutHash then isFalse (fun e => h (e ▸ rfl)) else
    LayoutCheck.finish MethodResult.compareShared a b (MethodResult.checkLayout layoutBudget a b)

instance : DecidableEq ScalarType := ScalarType.eqDec
instance : DecidableEq FieldTypes := FieldTypes.eqDec
instance : DecidableEq MethodResult := MethodResult.eqDec

structure GroupTarget where
  id : Nat
  path : List Nat
  acc : FieldTypes
  ty : ScalarType
  deriving DecidableEq

inductive Children where
  | group (targets : List GroupTarget)
  | one (ty : ScalarType)
  | two (left right : ScalarType) (other : Nat)
  | pair (left right : ScalarType)
  | chain (ty : ScalarType) (indices : Array Nat)
  deriving DecidableEq

-- Layout of the nested pairs in a course-of-values history. A projection
-- after reaching `result` accesses the returned value itself.
inductive BelowShape where
  | unknown
  | result
  | pair (left right : BelowShape)
  deriving DecidableEq

def BelowShape.children : Nat → BelowShape
  | 0 => .unknown
  | 1 => .pair .result .unknown
  | n+2 => .pair (.pair .result .unknown) (children (n+1))

-- A uniform family repeats the same shape below each child. Otherwise
-- a later match on that child can refine its unknown shape.
def BelowShape.follow (shape root : BelowShape) (path : List Bool) : BelowShape :=
  let rec go : BelowShape → List Bool → BelowShape
    | .pair a b, side :: bs =>
      let child := if side then b else a
      go (if child matches .unknown then root else child) bs
    | s, _ => s
  go shape path

def BelowShape.firstIsResult : BelowShape → Bool
  | .unknown | .pair .result _ => true
  | _ => false

/-- History variables are erased. A recursive use projects the first component
of the source history and jumps to the specialized body with new arguments. -/
inductive InputSlot (α : Type) where
  | ignored
  | value (ty : ScalarType)
  | child (out : MethodResult)
  | children (out : MethodResult)
  | siblings (left right : MethodResult)
  | projected (ind : Name) (i : Nat) (out : MethodResult)
  | typeHint (ty : MethodResult)
  | knownType (t : α)
  | knownNat (n : Nat)
  | maker (n : Name) (tag count : Nat)
  | saturated (args : FieldTypes) (ret : ScalarType)
  -- Bits for syntactically unused arguments. Part of the compilation key only.
  | method (args : FieldTypes) (out : MethodResult) (unused : Nat := 0)
  | recursive (id : Nat) (moves : Array (Nat × Nat)) (ty : ScalarType)
  | history (id dst src : Nat) (acc : FieldTypes) (children : Children)
  | delayed (out : MethodResult) (index : Nat)
  | below (out : MethodResult) (offset : Nat)
  | treeBelow (out : MethodResult) (shape root : BelowShape) (pre : List Bool)
  | treeDelayed (out : MethodResult) (path : List Bool)
  deriving DecidableEq

-- Entries of a single switch share the same descriptor. The block index
-- selects the fields and minor premise only when an arm is loaded.
structure BlockInput where
  slots : Nat → List (InputSlot SourceTerm)
  result : ScalarType
  prepare : Nat → Expr → Option Expr

structure CompiledCall where
  name : Name
  arity : Nat
  slots : List (InputSlot SourceTerm)
  id : Nat
  result : MethodResult
  source : Expr
  layout : UInt64
  rank : Nat

abbrev CompiledCalls := Std.TreeMap UInt64 (List CompiledCall)

structure SavedMethod where
  ind : Name
  index : Nat
  receiver : Expr
  field : Expr

abbrev SavedMethods := Std.TreeMap UInt64 SavedMethod

structure SavedKey where
  name : Name
  ty : ScalarType
  read : Value → Value

abbrev SavedKeys := Std.TreeMap UInt64 SavedKey

structure CallIndex where
  calls : CompiledCalls := {}
  methods : SavedMethods := {}
  fixed : Std.TreeMap UInt64 (Lean.Kernel.VM.Core.Static × Nat) := {}
  keys : SavedKeys := {}

-- Charge the full cost again when a shared layout occurs under another type.
structure SavedLayout where
  key : Expr
  result : Option MethodResult
  depth : Nat
  nodes : Nat
  rows : Nat
  enums : Std.HashMap Name ScalarType
  packing : List (ScalarType × Bool)
  parameter : Option MethodResult

abbrev LayoutCache := Std.TreeMap UInt64 SavedLayout

end Lean.Kernel.VM.Refinement
