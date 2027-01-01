/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Impure.Wp
public import Lean.Compiler.LCNF.Semantics.Heap.Wp
public import Lean.Compiler.ExternAttr
import all Lean.Compiler.LCNF.Basic

/-! Information about built-in functions that the compiler assumes signatures or contracts about. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- Impure- and Heap-level contracts for a built-in function. -/
structure BuiltinSpec where
  /-- The Impure-level contract. -/
  impure : Impure.Spec
  /-- The Heap-level contract, potentially different from the one that would be auto-derived. -/
  heap : Heap.Env → Heap.Spec

/--
Metadata and Heap-level contract for the borrowing variant of a built-in function.
Its signature and Impure-level contract agree with the owned variant, while its Heap-level
contract returns a borrowed reference derived from the argument positions in `derived`.
-/
structure BorrowedVariant where
  /-- The name of the borrowing variant. -/
  name : Name
  /-- Argument positions from which the returned reference may be derived. -/
  derived : List Nat
  /-- The Heap-level contract of the borrowing variant. -/
  heap : Heap.Env → Heap.Spec

/-- Signature, contracts, and optional borrowing variant of a compiler-known built-in function. -/
structure Builtin where
  /-- The name of the built-in function. -/
  name : Name
  /-- Expected `(borrow, type)` for each parameter. -/
  params : List (Bool × Expr)
  /-- Expected return type. -/
  ret : Expr
  /--
  Impure- and Heap-level contracts, or `none` if the built-in stays abstract in the ambient
  contract environment.
  -/
  spec? : Option BuiltinSpec := none
  /-- Optional borrowing variant that `explicitRc` may substitute for calls to `name`. -/
  borrowed? : Option BorrowedVariant := none

/-- All names introduced by `b`: its base name and, if present, its borrowing variant. -/
def Builtin.names (b : Builtin) : List Name :=
  match b.borrowed? with
  | some bv => [b.name, bv.name]
  | none => [b.name]

/-- `sig` contains the expected signature for `b`. -/
def Builtin.SigOk (b : Builtin) (sig : Signature .impure) : Prop :=
  sig.type = b.ret ∧ sig.params.toList.map (fun p => (p.borrow, p.type)) = b.params

/--
The Impure-level contract that `b` provides for `f`, if any.
Both `b.name` and its borrowing variant share `b`'s Impure-level contract.
-/
def Builtin.impureSpec? (b : Builtin) (f : Name) : Option Impure.Spec :=
  if b.names.contains f then b.spec?.map (·.impure) else none

/-- The Heap-level contract that `b` provides for `f` in `Δ`, if any. -/
def Builtin.heapSpec? (b : Builtin) (Δ : Heap.Env) (f : Name) : Option Heap.Spec :=
  if b.name == f then
    b.spec?.map (·.heap Δ)
  else
    b.borrowed?.bind fun bv => if bv.name == f then some (bv.heap Δ) else none

def internalPanicName : Name := `internalPanicCore

def internalPanicImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [arg] => Q [{ f := internalPanicName, args := [], result := .erased }] arg
  | _ => False

def internalPanicHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [arg] => Q [{ f := internalPanicName, args := [], result := .erased }] (.single arg) σ
  | _ => False

/-- Array.getInternal Impure-level. -/
def arrayGetNatImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs, .nat idx, .erased] =>
    idx ≤ maxSmallNat
      ∧ if h : idx < xs.length then
          Q [] xs[idx]
        else
          False
  | _ => False

/-- Array.getInternal Heap-level. -/
def arrayGetNatHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .box idx, .erased] =>
    Option.Holds do
      let ⟨rc, .arr ys⟩ ← σ.heap a
        | none
      let v ← ys[idx]?
      let σ ← σ.inc? v 1 true false
      (rc = 1 → Heap.Val.ptr a ∉ ys) ∧ Q [] (.single v) σ
  | _ => False

/-- Array.getInternalBorrowed Heap-level (Impure-level is equivalent to Array.getInternal). -/
def arrayGetNatBorrowedHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .box idx, .erased] =>
    Option.Holds do
      let ⟨_, .arr ys⟩ ← σ.heap a
        | none
      let v ← ys[idx]?
      Q [] (.single v) σ
  | _ => False

/-- Array.get!Internal Impure-level. -/
def arrayGetBangImpure : Impure.Spec := fun args t Q =>
  match args with
  | [.erased, defVal, .arr xs, .nat idx] =>
    if h : idx < xs.length ∧ idx ≤ maxSmallNat then
      Q [] xs[idx]
    else
      internalPanicImpure [defVal] t Q
  | _ => False

/-- Array.get!Internal Heap-level. -/
def arrayGetBangHeap : Heap.Spec := fun args t σ Q =>
  match args with
  | [.erased, defVal, .ptr a, idxVal] =>
    Option.Holds do
      let ⟨_, .arr ys⟩ ← σ.heap a
        | none
      if let .box idx := idxVal then
        if h : idx < ys.length then
          let v := ys[idx]
          let σ ← σ.inc? v 1 true false
          return Q [] (.single v) σ
      let σ ← σ.inc? defVal 1 true false
      internalPanicHeap [defVal] t σ Q
  | _ => False

/-- Array.get!InternalBorrowed Heap-level (Impure-level is the same as get!Internal). -/
def arrayGetBangBorrowedHeap : Heap.Spec := fun args t σ Q =>
  match args with
  | [.erased, defVal, .ptr a, idxVal] =>
    Option.Holds do
      let ⟨_, .arr ys⟩ ← σ.heap a
        | none
      if let .box idx := idxVal then
        if h : idx < ys.length then
          let v := ys[idx]
          return Q [] (.single v) σ
      internalPanicHeap [defVal] t σ Q
  | _ => False

/-- Array.uget Impure-level -/
def arrayUgetImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs, .scalar ⟨.usize, idx⟩, .erased] =>
    if h : idx.toNat < xs.length then
      Q [] xs[idx.toNat]
    else
      False
  | _ => False

/-- Array.uget Heap-level. -/
def arrayUgetHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased] =>
    Option.Holds do
      let ⟨rc, .arr ys⟩ ← σ.heap a
        | none
      let v ← ys[idx.toNat]?
      let σ ← σ.inc? v 1 true false
      (rc = 1 → Heap.Val.ptr a ∉ ys) ∧ Q [] (.single v) σ
  | _ => False

/-- Array.ugetBorrowed Heap-level (same as uget on Impure-level). -/
def arrayUgetBorrowedHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased] =>
    Option.Holds do
      let ⟨_, .arr ys⟩ ← σ.heap a
        | none
      let v ← ys[idx.toNat]?
      Q [] (.single v) σ
  | _ => False

/-- Array.set Impure-level. -/
def arraySetNatImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs, .nat idx, v, .erased] =>
    idx ≤ maxSmallNat ∧ idx < xs.length ∧ Q [] (.arr (xs.set idx v))
  | _ => False

/-- `lean_ensure_exclusive_array`, slightly simplified to the base model without optimizations. -/
def Heap.EnsureExclusiveArray
    (a : Addr) (σ : Heap.State) (K : Addr → List Heap.Val → Heap.State → Prop)
    : Prop :=
  Option.Holds do
    let ⟨rc, .arr ys⟩ ← σ.heap a
      | none
    if rc = 1 then
      Heap.Val.ptr a ∉ ys ∧ K a ys σ
    else
      let σ ← σ.incAll? ys
      σ.alloc (.arr ys) fun a' σ =>
        Option.Holds do
          let .ptr a' := a'
            | none
          ∃ σ', DecRef σ a σ' ∧ K a' ys σ'

/-- `lean_array_uset` style functionality. -/
def Heap.ArraySet (a : Addr) (idx : Nat) (v : Heap.Val) (σ : Heap.State) (Q : Heap.Post) : Prop :=
  Heap.EnsureExclusiveArray a σ fun a' ys σ =>
    Option.Holds do
      let old ← ys[idx]?
      let σ := σ.set a' ⟨1, .arr (ys.set idx v)⟩
      ∃ σ', DecAll σ [old] σ' ∧ Q [] (.single (.ptr a')) σ'

/-- Array.set Heap-level. -/
def arraySetNatHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .box idx, v, .erased] => Heap.ArraySet a idx v σ Q
  | _ => False

/-- Array.uset Impure-level. -/
def arrayUsetImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs, .scalar ⟨.usize, idx⟩, v, .erased] =>
    idx.toNat < xs.length ∧ Q [] (.arr (xs.set idx.toNat v))
  | _ => False

/-- Array.uset Heap-level -/
def arrayUsetHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .scalar ⟨.usize, idx⟩, v, .erased] => Heap.ArraySet a idx.toNat v σ Q
  | _ => False

/-- Array.ensureExclusive Impure-level (a no-op, ownership isn't modeled). -/
def arrayEnsureExclusiveImpure : Impure.Spec := fun args _ Q =>
  match args with
  | [.erased, .arr xs] => Q [] (.arr xs)
  | _ => False

/-- Array.ensureExclusive Heap-level. -/
def arrayEnsureExclusiveHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a] => Heap.EnsureExclusiveArray a σ fun a' _ σ' => Q [] (.single (.ptr a')) σ'
  | _ => False

def Heap.SetExclusiveNoDec (a : Addr) (idx : Nat) (v : Heap.Val) (σ : Heap.State) (Q : Heap.Post)
    : Prop :=
  Option.Holds do
    let ⟨1, .arr ys⟩ ← σ.heap a
      | none
    if idx < ys.length then
      Q [] (.single (.ptr a)) (σ.set a ⟨1, .arr (ys.set idx v)⟩)
    else
      False

/-- Array.setExclusiveNoDec Heap-level. -/
def arraySetExclusiveNoDecHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .box idx, v, .erased] => Heap.SetExclusiveNoDec a idx v σ Q
  | _ => False

/-- Array.usetExclusiveNoDec Heap-level. -/
def arrayUsetExclusiveNoDecHeap : Heap.Spec := fun args _ σ Q =>
  match args with
  | [.erased, .ptr a, .scalar ⟨.usize, idx⟩, v, .erased] => Heap.SetExclusiveNoDec a idx.toNat v σ Q
  | _ => False

/--
An axiomatic definition of ST.Ref.getField in terms of ST.Ref.get as we currently don't explicitly
model ST.Ref.
-/
def stRefGetFieldHeap (Δ : Heap.Env) : Heap.Spec := fun args t σ Q =>
  match args with
  | [.erased, .erased, r, .scalar ⟨.uint32, idx⟩, .erased] =>
    Δ ``ST.Prim.Ref.get [.erased, .erased, r, .erased] t σ fun t' rv σ₁ =>
      ∀ x,
        rv = .single x → x.isObj = true
          → Option.Holds do
            let c ← σ₁.ctorOf? x
            let f ← c.objs[idx.toNat]?
            let σ₂ ← σ₁.inc? f 1 true false
            return ∃ σ₃, Heap.DecAll σ₂ [x] σ₃ ∧ Q t' (.single f) σ₃
  | _ => False

open ImpureType in
/--
All compiler-known built-ins with their expected signatures, optional borrowing variants, and
contracts. Many of these contracts are not simply derived ones on purpose as we rely on specific
behavior sometimes.
-/
def builtins : List Builtin := [
  {
    name := ``Array.getInternal
    params := [(false, erased), (true, object), (true, tobject), (false, erased)]
    ret := tobject
    spec? := some { impure := arrayGetNatImpure, heap := fun _ => arrayGetNatHeap }
    borrowed? :=
      some {
        name := ``Array.getInternalBorrowed
        derived := [1]
        heap := fun _ => arrayGetNatBorrowedHeap
      }
  },
  {
    name := ``Array.get!Internal
    params := [(false, erased), (true, tobject), (true, object), (true, tobject)]
    ret := tobject
    spec? := some { impure := arrayGetBangImpure, heap := fun _ => arrayGetBangHeap }
    borrowed? :=
      some {
        name := ``Array.get!InternalBorrowed
        derived := [1, 2]
        heap := fun _ => arrayGetBangBorrowedHeap
      }
  },
  {
    name := ``Array.uget
    params := [(false, erased), (true, object), (false, usize), (false, erased)]
    ret := tobject
    spec? := some { impure := arrayUgetImpure, heap := fun _ => arrayUgetHeap }
    borrowed? :=
      some { name := ``Array.ugetBorrowed, derived := [1], heap := fun _ => arrayUgetBorrowedHeap }
  },
  {
    name := ``Array.set
    params := [(false, erased), (false, object), (true, tobject), (false, tobject), (false, erased)]
    ret := object
    spec? := some { impure := arraySetNatImpure, heap := fun _ => arraySetNatHeap }
  },
  {
    name := ``Array.uset
    params := [(false, erased), (false, object), (false, usize), (false, tobject), (false, erased)]
    ret := object
    spec? := some { impure := arrayUsetImpure, heap := fun _ => arrayUsetHeap }
  },
  {
    name := ``Array.ensureExclusive
    params := [(false, erased), (false, object)]
    ret := object
    spec? :=
      some { impure := arrayEnsureExclusiveImpure, heap := fun _ => arrayEnsureExclusiveHeap }
  },
  {
    name := ``Array.setExclusiveNoDec
    params := [(false, erased), (false, object), (true, tobject), (false, tobject), (false, erased)]
    ret := object
    spec? := some { impure := fun _ _ _ => False, heap := fun _ => arraySetExclusiveNoDecHeap }
  },
  {
    name := ``Array.usetExclusiveNoDec
    params := [(false, erased), (false, object), (false, usize), (false, tobject), (false, erased)]
    ret := object
    spec? := some { impure := fun _ _ _ => False, heap := fun _ => arrayUsetExclusiveNoDecHeap }
  },
  {
    name := ``ST.Prim.Ref.get
    params := [(false, erased), (false, erased), (true, tobject), (false, void)]
    ret := tobject
  },
  {
    name := `ST.Prim.Ref.getField
    params := [(false, erased), (false, erased), (true, tobject), (false, uint32), (false, void)]
    ret := tobject
    spec? := some { impure := fun _ _ _ => False, heap := stRefGetFieldHeap }
  }
]

/-- All built-in function names, including borrowing variants. -/
def builtinNames : List Name := builtins.flatMap Builtin.names

/-- The functions that `explicitRc` may replace by their borrowing variants. -/
def borrowedVariants : List (Name × Name) :=
  builtins.filterMap fun b => b.borrowed?.map fun bv => (b.name, bv.name)

/--
The argument positions that the result of a function is derived from, for functions that return
a part of an argument without incrementing it.
-/
def borrowedDerived (f : Name) : Option (List Nat) :=
  builtins.findSome? fun b =>
    b.borrowed?.bind fun bv => if bv.name == f then some bv.derived else none

/-- `sigs` contains the expected signatures for all `builtins` and their borrowing variants. -/
def BuiltinSigsAgree (sigs : Std.HashMap Name (Signature .impure)) : Prop :=
  ∀ b ∈ builtins, ∀ f ∈ b.names, ∃ sig, sigs[f]? = some sig ∧ b.SigOk sig

/-- All `builtins` and their borrowing variants are extern functions. -/
def BuiltinsExtern (env : Environment) : Prop := ∀ f ∈ builtinNames, isExtern env f = true

/-- Install the built-in Impure-level contracts into `Δ`. -/
def Impure.Env.withBuiltins (Δ : Impure.Env) : Impure.Env := fun f =>
  (builtins.findSome? (·.impureSpec? f)).getD (Δ f)

/-- Install the built-in Heap-level contracts into `Δ`. -/
def Heap.Env.withBuiltins (Δ : Heap.Env) : Heap.Env := fun f =>
  (builtins.findSome? (·.heapSpec? Δ f)).getD (Δ f)

end Lean.Compiler.LCNF.Sem
