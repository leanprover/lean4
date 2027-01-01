/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Generic.Scalar
import all Lean.Compiler.LCNF.Basic
public import Lean.Compiler.LCNF.Semantics.Generic.Runtime
public import Lean.Compiler.LCNF.Semantics.Base
public import Lean.Compiler.LCNF.Semantics.Generic.Holds

/-!
This file contains the basic notion of a pure Lean runtime object, represented as a tree without
a heap. It also provides basic operations for these objects corresponding to LCNF impure
instructions. By convention a lot of these operations may return `none` to indicate that the
caller would have triggered UB this way.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem.Impure

mutual

/--
The notion of values in the pure (Impure-level) part of the semantics. Values here are expressed as
expression trees consisting of the primitives relevant to Lean's runtime and compiler
representation.
-/
inductive Val where
  /--
  The erased value, in practice it is represented as `lean_box(0)` but it could take on any value
  in principle.
  -/
  | erased
  /-- Scalar values consisting of some kind of fixed width integer or floating point value. -/
  | scalar (v : ScalarVal)
  /--
  An unbounded natural number. At this level we do not distinguish between boxed and allocated
  bignums.
  -/
  | nat (n : Nat)
  /--
  An unbounded integer number. At this level we do not distinguish between boxed and allocated
  bignums.
  -/
  | int (z : Int)
  /-- A UTF-8 string. -/
  | str (s : String)
  /-- An array of unboxed bytes. -/
  | barr (bs : List UInt8)
  /-- A regular array, containing arbitrary other kinds of values. -/
  | arr (xs : List Val)
  /-- A regular Lean object constructor. -/
  | ctor (c : Ctor)
  /-- A closure over a function `f` with arity `arity` and `fixed` already supplied arguments. -/
  | clo (f : Name) (arity : Nat) (fixed : List Val)
  /--
  The token that `reset` produces from the constructor object `c`. Most operations on it are UB,
  only a `reuse` of the token looks at the shape and tag of `c`.
  -/
  | token (c : Ctor)
deriving Inhabited

/--
A regular Lean constructor object.

Constructor objects are split into three parts:
- an area of other objects
- an area of usize scalar values (separate because usizes have different sizes on different
  platforms)
- an area of fixed size scalar values
-/
@[ext]
structure Ctor where
  /-- The index of the constructor used to create this object. -/
  tag : Nat
  /-- The object area. -/
  objs : List Val
  /--
  The usize area. The list contains options as only the object area is already initialized when an
  LCNF ctor let value is evaluated. Both scalars and usizes get initialized with separate operations
  later on. Thus, accessing them before initialization is UB.
  -/
  usizes : List (Option USizeVal)
  /-- The scalar area. See the comment on `usizes` for initialization of this area. -/
  scalars : ScalarArea
deriving Inhabited

end

/-- Wrap a `Bool` into its `Impure.Val` representation. -/
def Val.bool (b : Bool) : Val := .scalar (.ofNat .uint8 (if b then 1 else 0))

/--
Get the constructor tag from an `Impure.Val` representing an object:
- for a ctor object its tag
- enum objects are represented as scalars of appropriate size to store the tag
-/
def Val.tag? : Val → Option Nat
  | .ctor c => some c.tag
  | .scalar ⟨_, v⟩ => some v.toNat
  | _ => none

/--
The initial object created by a `LetValue.ctor`. Return `none` if `info` and `objs` do not match.
-/
def Val.mkCtor (info : CtorInfo) (objs : List Val) : Option Val :=
  if objs.length = info.size ∧ (info.isRef → info.cidx ≤ maxCtorTag) then
    some (.ctor ⟨info.cidx, objs, List.replicate info.usize none, .empty info.ssize⟩)
  else
    none

/--
The semantics of `returnValues`. At the Impure level we pretend that there is no difference between
stack-allocated and heap-allocated return values so its equivalent to a kind of call to
`Val.mkCtor`.
-/
def Val.mkUnboxedRetCtor (args : List Val) : Option Val := do
  if h : 1 < args.length then
    let .scalar ⟨.uint8, cidx⟩ := args.getLast (by intro heq; simp [heq] at h)
      | none
    if cidx ≤ maxCtorTag then
      let info := {
        name := .anonymous
        cidx := cidx.toNat
        size := args.length - 1
        usize := 0
        ssize := 0
      }
      return ← Val.mkCtor info args.dropLast
  none

open Classical in
/-- The semantics for `letValues` unpack mechanism of the return value. -/
noncomputable def Val.unpackUnboxedRet (arg : Val) : Option (List Val) := do
  let .ctor c := arg
    | none
  if c.tag ≤ maxCtorTag ∧ c.objs ≠ [] ∧ c.usizes = [] ∧ c.scalars = .empty 0 then
    return c.objs ++ [.scalar ⟨.uint8, BitVec.ofNat _ c.tag⟩]
  else
    none

/-- Whether a value `v` is compatible with an unboxed result `layout`. -/
def Val.HasResultLayout (v : Val) (layout : ResultLayout) : Prop :=
  Option.Holds do
    let .ctor c := v
      | none
    c.tag ≤ maxCtorTag ∧ c.objs ≠ [] ∧ c.objs.length = layout.numObjs ∧ c.usizes = []
      ∧ c.scalars = .empty 0

/-- The equivalent of `LetValue.oproj`. -/
def Val.getObj? (v : Val) (i : Nat) : Option Val :=
  match v with
  | .ctor c => c.objs[i]?
  | _ => none

/-- The equivalent of `LetValue.uproj`. -/
def Val.getUSize? (v : Val) (i : Nat) : Option Val :=
  match v with
  | .ctor c =>
    if c.objs.length ≤ i then
      match c.usizes[i - c.objs.length]? with
      | some (some u) => some (.scalar ⟨.usize, u⟩)
      | _ => none
    else
      none
  | _ => none

/-- The equivalent of `LetValue.sproj`. -/
def Val.getScalar? (v : Val) (n off : Nat) (t : ScalarTy) : Option Val :=
  match v with
  | .ctor c =>
    if n = c.objs.length + c.usizes.length then
      (c.scalars.read? off t).map fun b => .scalar ⟨t, b⟩
    else
      none
  | _ => none

/-- The equivalent of `Code.oset`. -/
def Val.setObj? (v : Val) (i : Nat) (y : Val) : Option Val :=
  match v with
  | .ctor c => if i < c.objs.length then some (.ctor { c with objs := c.objs.set i y }) else none
  | _ => none

/-- The equivalent of `Code.uset`. -/
def Val.setUSize? (v : Val) (i : Nat) (y : Val) : Option Val :=
  match v, y with
  | .ctor c, .scalar ⟨.usize, u⟩ =>
    if c.objs.length ≤ i ∧ i - c.objs.length < c.usizes.length then
      some (.ctor { c with usizes := c.usizes.set (i - c.objs.length) (some u) })
    else
      none
  | _, _ => none

/-- The equivalent of `Code.sset`. -/
def Val.setScalar? (v : Val) (n off : Nat) (t : ScalarTy) (y : Val) : Option Val :=
  match v, y with
  | .ctor c, .scalar sv =>
    if n = c.objs.length + c.usizes.length ∧ off + t.bytes ≤ c.scalars.size ∧ sv.1 = t then
      some (.ctor { c with scalars := c.scalars.write off sv })
    else
      none
  | _, _ => none

/-- The equivalent of `Code.setTag`. -/
def Val.setTag? (v : Val) (cidx : Nat) : Option Val :=
  match v with
  | .ctor c => some (.ctor { c with tag := cidx })
  | _ => none

/-- The injection of LCNF literals into `Impure.Val`. -/
def Val.ofLit : LitValue → Val
  | .nat n => .nat n
  | .str s => .str s
  | .uint8 v => .scalar ⟨.uint8, v.toBitVec⟩
  | .uint16 v => .scalar ⟨.uint16, v.toBitVec⟩
  | .uint32 v => .scalar ⟨.uint32, v.toBitVec⟩
  | .uint64 v => .scalar ⟨.uint64, v.toBitVec⟩
  | .usize v => .scalar (.ofNat .usize v.toNat)
  | .float v => .scalar ⟨.float, v.toBitVec⟩
  | .float32 v => .scalar ⟨.float32, v.toBitVec⟩
  | .byteArray v => .barr v.data.toList

end Lean.Compiler.LCNF.Sem.Impure
