/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init
public import Lean.Kernel.VM.Spec

/-! Code and runtime values for evaluating closed decisions. -/

@[expose] public section
namespace Lean.Kernel.VM
open Lean

inductive RangeMode where
  | fin
  | bitvec
  | nat
  | natAny
  deriving Inhabited, BEq, DecidableEq

def RangeMode.natural (mode : RangeMode) := mode == .nat || mode == .natAny

inductive Code where
  | var (slot : Nat)
  | erased
  | lit (v : Literal)
  | letE (rhs body : Code)
  | lam (arity : Nat) (body : Code) (closed : Bool := false)
  | app (fn : Code) (args : Array Code)
  | call (id : Nat) (args : Array Code)
  | all (mode : RangeMode) (bound fn : Code)
  | fold (reverse : Bool) (count fn init : Code)
  | memo (id : Nat) (body : Code)
  | block (id mask : Nat)
  | jump (id : Nat) (moves : Array (Nat × Nat))
  | proj (s : Name) (idx : Nat) (obj : Code)
  | delay (body : Code)
  | cases (ind : Name) (major : Code) (ctors : Array Name) (alts : Array Code)
  | array (elems : Array Code)
  | list (elems : Array Code)
  | natLet (rhs body : Code)
  deriving Inhabited

inductive Value where
  | nat (n : Nat)
  | int (i : Int)
  | str (s : String)
  | bytes (b : ByteArray)
  | array (xs : Array Value)
  | ctor (name : Name) (tag : Nat) (fields : Array Value)
  | type (head : Option Name) (args : Array Value)
  | fn (arity : Nat) (body : Code) (env : Array Value)
  | pap (id : Nat) (args : Array Value)
  | thunk (id : Nat)
  | erased
  | stuck (why : Name)
  | chunk (xs : Array Value) (start : Nat) (tail : Value)
  deriving Inhabited

-- A prefix can have a computed or stuck tail. Expose one constructor
-- without demanding the tail or copying the remaining elements.
@[inline] def Value.consView (x : Value) : Value :=
  match x with
  | .chunk xs i tail =>
    if h : i < xs.size then
      .ctor ``List.cons 1 #[xs[i], if i+1 == xs.size then tail else .chunk xs (i+1) tail]
    else .stuck ``List
  | v => v

def Value.bool (b : Bool) : Value :=
  if b then .ctor ``Bool.true 1 #[] else .ctor ``Bool.false 0 #[]

def Value.ordering : Ordering → Value
  | .lt => .ctor ``Ordering.lt 0 #[]
  | .eq => .ctor ``Ordering.eq 1 #[]
  | .gt => .ctor ``Ordering.gt 2 #[]

def Value.dec (b : Bool) : Value :=
  if b then .ctor ``Decidable.intro 0 #[.bool true, .erased]
  else .ctor ``Decidable.intro 0 #[.bool false, .erased]

inductive Prim where
  /-- Bit i selects the ith argument in the original telescope, including implicit arguments. -/
  | general (arity mask : Nat) (run : Array Value → Value)
  | unary (run : Value → Value)
  | binary (run : Value → Value → Value)
  | ternary (mask : Nat) (run : Value → Value → Value → Value)
  | read (arity offset : Nat) (run : Value → Value → Value)
  | chunk (xs : Array Value)

def Prim.arity : Prim → Nat
  | .general n .. => n
  | .unary .. => 1
  | .binary .. => 2
  | .ternary .. => 3
  | .read n .. => n
  | .chunk .. => 1

def Prim.mask : Prim → Nat
  | .general _ mask _ => mask
  | .unary .. => 1
  | .binary .. => 3
  | .ternary mask _ => mask
  | .read _ i _ => 3 <<< i
  | .chunk .. => 1

def Prim.run (p : Prim) (a : Array Value) : Value :=
  match p with
  | .general _ _ f => f a
  | .unary f => f a[0]!
  | .binary f => f a[0]! a[1]!
  | .ternary _ f => f a[0]! a[1]! a[2]!
  | .read _ i f => f a[i]! a[i+1]!
  | .chunk xs => .chunk xs 0 a[0]!

end Lean.Kernel.VM
