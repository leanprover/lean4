/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Generic.Scalar
public import Lean.Compiler.LCNF.Semantics.Generic.Runtime
public import Lean.Compiler.LCNF.Semantics.Generic.Holds

/-!
This module describes the basic values and operations in the heap level semantics.
It is closely connected to the data structures in `lean.h` and operates on an object granularity.

Like in other components we frequently indicate UB by returning `none`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- Heap addresses are simply numbers. We currently model infinite heaps only. -/
abbrev Addr := Nat

namespace Heap

/-- Values that can be stored in stack variables during execution. -/
inductive Val where
  /-- Unboxed scalar values like integers or floats. -/
  | scalar (v : ScalarVal)
  /-- `lean_box(n)` -/
  | box (n : Nat)
  /-- Pointers to allocated values on the heap. -/
  | ptr (a : Addr)
deriving Inhabited

/-- `lean_box(0)`, the representation of erased values. -/
def Val.erased : Val := .box 0

/-- Whether the value is a `lean_object *`. -/
def Val.isObj : Val → Bool
  | .scalar _ => false
  | _ => true

/-- Converting a boolean to its `Val` representation. -/
def Val.bool (b : Bool) : Val := .scalar (.ofNat .uint8 (if b then 1 else 0))

/-- The data associated with a `lean_ctor_object`. -/
structure Ctor where
  tag : Nat
  objs : List Val
  usizes : List (Option USizeVal)
  scalars : ScalarArea
deriving Inhabited

/-- The various kinds of specialized `lean_object` data structures. -/
inductive ObjData where
  /-- `lean_ctor_object`. -/
  | ctor (c : Ctor)
  /-- `lean_closure_object`. -/
  | clo (f : Name) (arity : Nat) (fixed : List Val)
  /-- `lean_array_object`. -/
  | arr (xs : List Val)
  /-- `lean_sarray_object`. -/
  | sarr (bs : List UInt8)
  /-- `lean_string_object`. -/
  | str (s : String)
  /-- A heap allocated bignum. -/
  | bignum (z : Int)
-- TODO: more lean objects
deriving Inhabited

/-- A heap allocated `lean_object`. -/
structure Obj where
  /--
  The reference count of the object.
  TODO: model reference counting with all the tricks implemented in the runtime.
  -/
  rc : Nat
  /-- The data component of a Lean object. -/
  data : ObjData
deriving Inhabited

/-- The references an object holds, which `lean_dec_ref` releases when it frees the object. -/
def ObjData.children : ObjData → List Val
  | .ctor c => c.objs
  | .clo _ _ fixed => fixed
  | .arr xs => xs
  | _ => []

/-- `lean_ptr_tag`. -/
def ObjData.tag? : ObjData → Option Nat
  | .ctor c => some c.tag
  | .clo .. => some 245
  | .arr _ => some 246
  | .sarr _ => some 248
  | .str _ => some 249
  | .bignum _ => none

/-- The heap level semantics of `LetValue.ctor`. -/
def Ctor.ofInfo (info : CtorInfo) (objs : List Val) : Ctor := {
  tag := info.cidx
  objs
  usizes := List.replicate info.usize none
  scalars := .empty info.ssize
}

/-- The heap level semantics of `LetValue.uproj`. -/
def Ctor.getUSize? (c : Ctor) (i : Nat) : Option USizeVal :=
  if c.objs.length ≤ i then
    match c.usizes[i - c.objs.length]? with
    | some (some u) => some u
    | _ => none
  else
    none

/-- The heap level semantics of `LetValue.sproj`. -/
def Ctor.getScalar? (c : Ctor) (n off : Nat) (t : ScalarTy) : Option Val :=
  if n = c.objs.length + c.usizes.length then
    (c.scalars.read? off t).map fun b => .scalar ⟨t, b⟩
  else
    none

/-- The heap level semantics of `Code.oset`. -/
def Ctor.setObj? (c : Ctor) (i : Nat) (y : Val) : Option Ctor :=
  if i < c.objs.length ∧ y.isObj then some { c with objs := c.objs.set i y } else none

/-- The heap level semantics of `Code.uset`. -/
def Ctor.setUSize? (c : Ctor) (i : Nat) (y : Val) : Option Ctor :=
  match y with
  | .scalar ⟨.usize, u⟩ =>
    if c.objs.length ≤ i ∧ i - c.objs.length < c.usizes.length then
      some { c with usizes := c.usizes.set (i - c.objs.length) (some u) }
    else
      none
  | _ => none

/-- The heap level semantics of `Code.sset`. -/
def Ctor.setScalar? (c : Ctor) (n off : Nat) (t : ScalarTy) (y : Val) : Option Ctor :=
  match y with
  | .scalar sv =>
    if n = c.objs.length + c.usizes.length ∧ off + t.bytes ≤ c.scalars.size ∧ sv.1 = t then
      some { c with scalars := c.scalars.write off sv }
    else
      none
  | _ => none

/-- The heap level semantics of `Code.setTag`. -/
def Ctor.setTag? (c : Ctor) (cidx : Nat) : Option Ctor :=
  if cidx ≤ maxCtorTag then some { c with tag := cidx } else none

/-- The core state structure for the Heap level semantics. -/
structure State where
  /-- An infinite heap modeled on object-level granularity. -/
  heap : Addr → Option Obj
  /-- Pre-initialized values of globals. -/
  globals : Name → Option Val

namespace State

/-- Overwrite an address on the heap. -/
def set (σ : State) (a : Addr) (o : Obj) : State := {
  σ with
  heap := fun b => if b = a then some o else σ.heap b
}

/-- Free an address on the heap. -/
def free (σ : State) (a : Addr) : State := {
  σ with
  heap := fun b => if b = a then none else σ.heap b
}

/--
Nondeterministically allocate a free address on the heap, storing `d` in it and passing the address
and updated heap on to `K`. Running out of addresses is UB.
-/
def alloc (σ : State) (d : ObjData) (K : Val → State → Prop) : Prop :=
  (∃ a, σ.heap a = none) ∧ ∀ a, σ.heap a = none → K (.ptr a) (σ.set a ⟨1, d⟩)

/-- Try to get the `Ctor` behind a value, if it is one. -/
def ctorOf? (σ : State) : Val → Option Ctor
  | .ptr a =>
    match σ.heap a with
    | some ⟨_, .ctor c⟩ => some c
    | _ => none
  | _ => none

/-- Try to mutate the `Ctor` behind `v` using `f`, if there is one. -/
def modifyCtor? (σ : State) (v : Val) (f : Ctor → Option Ctor) : Option State :=
  match v with
  | .ptr a =>
    match σ.heap a with
    | some ⟨rc, .ctor c⟩ => (f c).map fun c' => σ.set a ⟨rc, .ctor c'⟩
    | _ => none
  | _ => none

/-- `lean_obj_tag`. -/
def tag? (σ : State) : Val → Option Nat
  | .scalar ⟨_, v⟩ => some v.toNat
  | .box n => some n
  | .ptr a => (σ.heap a).bind (·.data.tag?)

/-- `lean_inc` of each `Val`. -/
def incAll? (σ : State) : List Val → Option State
  | [] => some σ
  | .box _ :: vs => σ.incAll? vs
  | .ptr a :: vs =>
    match σ.heap a with
    | some ⟨0, _⟩ => σ.incAll? vs -- don't inc persistent values
    | some ⟨rc + 1, d⟩ => (σ.set a ⟨rc + 2, d⟩).incAll? vs
    | none => none
  | .scalar _ :: _ => none

/-- `Reaches σ v` is the set of addresses (transitively) pointed to by `v`. -/
inductive Reaches (σ : State) : Val → Addr → Prop
  | refl {a o} : σ.heap a = some o → Reaches σ (.ptr a) a
  | child {a o v b} : σ.heap a = some o → v ∈ o.data.children → Reaches σ v b → Reaches σ (.ptr a) b

end State

mutual

/--
The model of `lean_dec_ref`. We do not necessarily model the precise release order of
`lean_dec_ref_cold` here and instead just some specific order as this operation happens in one shot
(TODO this leaves out extern objects). Because our heap is potentially infinite this is modeled
as a functional relation instead of a recursive function. That is, every `DecRef σ a` only admits
one `σ'` s.t. `DecRef σ a σ'`
-/
inductive DecRef : Heap.State → Addr → Heap.State → Prop
  | persistent {σ a d} : σ.heap a = some ⟨0, d⟩ → DecRef σ a σ
  | shared {σ a rc d} : σ.heap a = some ⟨rc + 2, d⟩ → DecRef σ a (σ.set a ⟨rc + 1, d⟩)
  | free {σ σ' a d} : σ.heap a = some ⟨1, d⟩ → DecAll (σ.free a) d.children σ' → DecRef σ a σ'

/--
`DecAll σ vs` runs `DecRef` for each `Val` in `vs`. Like `DecRef` it is a functional relation that
admits only one `σ'` s.t. `DecAll σ vs σ'`
-/
inductive DecAll : Heap.State → List Heap.Val → Heap.State → Prop
  | nil {σ} : DecAll σ [] σ
  | box {σ σ' n vs} : DecAll σ vs σ' → DecAll σ (.box n :: vs) σ'
  | ptr {σ σ₁ σ' a vs} : DecRef σ a σ₁ → DecAll σ₁ vs σ' → DecAll σ (.ptr a :: vs) σ'

end

mutual

theorem DecRef.det (h1 : DecRef σ a σ') (h2 : DecRef σ a σ'') : σ' = σ'' :=
  match h1, h2 with
  | .persistent .., .persistent .. => rfl
  | .shared h1, .shared h2 => by rw [h1] at h2; cases h2; rfl
  | .persistent h1, .shared h2
  | .persistent h1, .free h2 _
  | .shared h1, .persistent h2
  | .shared h1, .free h2 _
  | .free h1 _, .persistent h2
  | .free h1 _, .shared h2 => by
    rw [h1] at h2; cases h2
  | .free (d := d1) h1 ih1, .free (d := d2) h2 ih2 => by
    have : d1 = d2 := by rw [h1] at h2; cases h2; rfl
    rw [this] at ih1
    apply DecAll.det ih1 ih2

theorem DecAll.det (h1 : DecAll σ vs σ') (h2 : DecAll σ vs σ'') : σ' = σ'' :=
  match h1, h2 with
  | .nil .., .nil .. => rfl
  | .box ih1, .box ih2 => DecAll.det ih1 ih2
  | .ptr (σ₁ := σ₁) h1 ih1, .ptr (σ₁ := σ₁') h2 ih2 => by
    have : σ₁ = σ₁' := DecRef.det h1 h2
    rw [this] at ih1
    exact DecAll.det ih1 ih2

end

/--
`n` consecutive `lean_dec_ref` of the object at `a`, passing the final heap onto a continuation `K`.
-/
def DecRefN (a : Addr) : Nat → Heap.State → (Heap.State → Prop) → Prop
  | 0, σ, K => K σ
  | n + 1, σ, K => ∃ σ', DecRef σ a σ' ∧ DecRefN a n σ' K

/-- `lean_ctor_release` of the given fields of the constructor object at `a`, in order. -/
def ReleaseFields (a : Addr) : List Nat → Heap.State → (Heap.State → Prop) → Prop
  | [], σ, K => K σ
  | i :: is, σ, K =>
    Option.Holds do
      let c ← σ.ctorOf? (.ptr a)
      let v ← c.objs[i]?
      return ∃ σ₁,
        DecAll σ [v] σ₁ ∧ Option.Holds do
          let σ₂ ← σ₁.modifyCtor? (.ptr a) (·.setObj? i .erased)
          return ReleaseFields a is σ₂ K

/--
This type models function return values as we want to explicitly represent them at the Heap level
to avoid phantom allocations like at the Impure level.
-/
inductive RetVal where
  /-- A regular single return value. -/
  | single (v : Val)
  /-- A stack allocated struct return value. -/
  | multi (vs : List Val)

/-- Unpack a `RetVal.multi` into its object and tag components. -/
def RetVal.UnpackMulti (v : RetVal) : Option (List Val × Nat) := do
  match v with
  | .single .. => none
  | .multi vs =>
    if h : 1 < vs.length then
      let .scalar ⟨.uint8, cidx⟩ := vs.getLast (by intro heq; simp [heq] at h)
        | none
      let vs := vs.dropLast
      if cidx.toNat ≤ maxCtorTag ∧ vs.all Val.isObj then
        return (vs, cidx.toNat)
    none

/-- Pack a multi return value into a `RetVal`. -/
def RetVal.PackMulti (vs : List Val) : Option RetVal := do
  if h : 1 < vs.length then
    let .scalar ⟨.uint8, cidx⟩ := vs.getLast (by intro heq; simp [heq] at h)
      | none
    if cidx.toNat ≤ maxCtorTag ∧ vs.dropLast.all Val.isObj then
      return .multi vs
  none

def RetVal.IsSingle : RetVal → Prop
  | .single .. => True
  | _ => False

end Heap

end Lean.Compiler.LCNF.Sem
