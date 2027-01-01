/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Heap.Value
public import Lean.Compiler.LCNF.Semantics.Impure.Value

/-!
Representation of Impure-level values at the Heap level. This is the value level connection of the Impure
and Heap semantics.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- `v` is a valid pointer that points to an object with data `d`. -/
def Heap.State.PointsTo (σ : Heap.State) (v : Heap.Val) (d : Heap.ObjData) : Prop :=
  ∃ a rc, v = .ptr a ∧ σ.heap a = some ⟨rc, d⟩

/--
`v` points to a singleton object that contains `sv`.
This is the boxed representation for "big" boxed scalars.
-/
def BoxedRep (σ : Heap.State) (sv : ScalarVal) (v : Heap.Val) : Prop :=
  ∃ c,
    σ.PointsTo v (.ctor c) ∧ c.tag = 0 ∧ c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = sv.1.bytes
      ∧ c.scalars.read? 0 sv.1 = some sv.2

/--
The boxed representation of a scalar, i.e. how we execute `LetValue.box`,
matching `Heap.State.boxScalar`.
-/
def BoxRep (σ : Heap.State) (sv : ScalarVal) (v : Heap.Val) : Prop :=
  match sv with
  | ⟨.uint8, b⟩ | ⟨.uint16, b⟩ => v = .box b.toNat
  | ⟨.uint32, b⟩ => if System.Platform.numBits = 64 then v = .box b.toNat else BoxedRep σ sv v
  | ⟨.usize, b⟩ => σ.PointsTo v (.ctor ⟨0, [], [some b], .empty 0⟩)
  | _ => BoxedRep σ sv v

/--
Every initialized `usize` slot of the Impure level is initialized with the same value in the heap.
-/
def USizesRefine (ps hs : List (Option USizeVal)) : Prop :=
  ps.length = hs.length ∧ ∀ (i : Nat) u, ps[i]? = some (some u) → hs[i]? = some (some u)

/--
The scalar areas have the same size, and every readable scalar of the Impure level is readable with the
same value in the heap.
-/
def ScalarsRefine (ps hs : ScalarArea) : Prop :=
  ps.size = hs.size ∧ ∀ off t b, ps.read? off t = some b → hs.read? off t = some b

mutual

/--
`ObjRep σ v hv` holds if in a heap `σ` the impure value `v`, interpreted as an object
(i.e. boxed scalars) is represented by the memory graph at `hv`.
-/
def ObjRep (σ : Heap.State) : Impure.Val → Heap.Val → Prop
  | .erased, v => v = .erased
  | .scalar sv, v => BoxRep σ sv v
  | .nat n, v => if n ≤ maxSmallNat then v = .box n else σ.PointsTo v (.bignum n)
  | .int z, v =>
    match smallIntPayload? z with
    | some m => v = .box m
    | none => σ.PointsTo v (.bignum z)
  | .str s, v =>
    σ.PointsTo v (.str s)
  | .barr bs, v =>
    σ.PointsTo v (.sarr bs)
  | .arr xs, v =>
    ∃ ys, σ.PointsTo v (.arr ys) ∧ ObjsRep σ xs ys
  | .ctor ⟨tag, objs, usizes, scalars⟩, v =>
    if objs = [] ∧ usizes = [] ∧ scalars.size = 0 then
      v = .box tag ∧ scalars = .empty 0
    else
      ∃ c,
        σ.PointsTo v (.ctor c) ∧ c.tag = tag ∧ ObjsRep σ objs c.objs ∧ USizesRefine usizes c.usizes
          ∧ ScalarsRefine scalars c.scalars
  | .clo f arity fixed, v =>
    ∃ ys, σ.PointsTo v (.clo f arity ys) ∧ ObjsRep σ fixed ys
  | .token c, v =>
    v = .erased
      ∨ ∃ c',
        σ.PointsTo v (.ctor c') ∧ c'.tag = c.tag ∧ c'.objs.length = c.objs.length
          ∧ c'.usizes.length = c.usizes.length ∧ c'.scalars.size = c.scalars.size

def ObjsRep (σ : Heap.State) : List Impure.Val → List Heap.Val → Prop
  | [], [] => True
  | p :: ps, v :: vs => ObjRep σ p v ∧ ObjsRep σ ps vs
  | _, _ => False

end

/--
The Impure level value `pv` is represented by `v` on the heap `σ`. Scalar values may be represented
in both their boxed or non-boxed variant.
-/
def ValRep (σ : Heap.State) (pv : Impure.Val) (v : Heap.Val) : Prop :=
  (∃ sv, pv = .scalar sv ∧ v = .scalar sv) ∨ ObjRep σ pv v

/--
The Impure-level return value `pr` is represented by the Heap-level return value `r` on the heap
`σ`.
-/
def RetValRep (σ : Heap.State) (pr : Impure.Val) : Heap.RetVal → Prop
  | .single v => ValRep σ pr v
  | .multi vs =>
    ∃ objs tag c,
      (Heap.RetVal.multi vs).UnpackMulti = some (objs, tag) ∧ pr = .ctor c ∧ c.tag = tag
        ∧ c.usizes = [] ∧ c.scalars = .empty 0 ∧ ObjsRep σ c.objs objs

end Lean.Compiler.LCNF.Sem
