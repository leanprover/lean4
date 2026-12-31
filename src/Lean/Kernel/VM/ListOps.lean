/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
public import Lean.Kernel.VM.Scalar

/-! List operations shared by array primitives and selector specialization. -/

public section
namespace Lean.Kernel.VM.Selector
open Lean

@[expose] def finish (acc : List Value) (tail : Value) : Value :=
  acc.foldl (fun tail x => .ctor ``List.cons 1 #[x, tail]) tail

-- Copy a prefix onto an arbitrary tail. The second bound limits one instruction.
@[expose, specialize] def copy (f : Value → Value) (tail : Value) :
    Nat → Nat → Value → List Value → Value
  | 0, _, _, acc => finish acc tail
  | _+1, 0, _, _ => .stuck ``List.map
  | n+1, fuel+1, v, acc => match v.consView with
    | .ctor ``List.cons 1 xs => copy f tail n fuel xs[1]! (f xs[0]! :: acc)
    | .ctor ``List.nil 0 _ => finish acc tail
    | .stuck why => finish acc (.stuck why)
    | _ => finish acc (.stuck ``List.map)

def append (xs ys : Value) : Value := copy id ys 1048577 1048576 xs []

def take (n : Nat) (xs : Value) : Value := copy id (.ctor ``List.nil 0 #[]) n 1048576 xs []

end Lean.Kernel.VM.Selector

namespace Lean.Kernel.VM.Find
open Lean

@[expose] def answer : Option Value → Value
  | none => .ctor ``Option.none 0 #[]
  | some x => .ctor ``Option.some 1 #[x]

@[expose, specialize] def scan (key : Value → Value) (needle : Value) : Nat → (@& Value) → Value
  | 0, _ => .stuck ``List.find?
  | fuel+1, v => match v.consView with
    | .ctor ``List.nil 0 _ => answer none
    | .ctor ``List.cons 1 xs =>
      let x := xs[0]!
      match key x, needle with
      | .nat a, .nat b => if a == b then answer (some x) else scan key needle fuel xs[1]!
      | .stuck n, _ | _, .stuck n => .stuck n
      | _, _ => .stuck ``Nat.beq
    | .stuck n => .stuck n
    | _ => .stuck ``List.find?

-- A cons cell can be inspected in place. Consecutive cells often share a
-- declaration name, so compare with the first checked name in the list.
@[expose, specialize] def scanFrom (key : Value → Value) (needle : @& Value)
    (cons : @& Name) (fuel : Nat) (v : @& Value) : Value :=
  match fuel, v with
  | k+1, .ctor name 1 xs =>
    if name != cons then scan key needle fuel v else
    let x := xs[0]!
    match key x, needle with
    | .nat n, .nat m => if n == m then answer (some x) else scanFrom key needle cons k xs[1]!
    | .stuck why, _ | _, .stuck why => .stuck why
    | _, _ => .stuck ``Nat.beq
  | _, _ => scan key needle fuel v

@[expose, always_inline] def scanImpl (key : Value → Value) (needle : @& Value)
    (fuel : Nat) (v : @& Value) : Value :=
  match v with
  | .ctor name 1 _ =>
    if name == ``List.cons then scanFrom key needle name fuel v else scan key needle fuel v
  | _ => scan key needle fuel v

theorem scanFrom_eq (key : Value → Value) (needle : Value) (fuel : Nat) (v : Value) :
    scan key needle fuel v = scanFrom key needle ``List.cons fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [scanFrom.eq_def]
    split
    · rename_i kx name xs he
      cases Nat.succ.inj he
      split
      · rfl
      · rename_i hn
        have h : name = ``List.cons := by simpa using hn
        subst name
        rw [scan]
        simp only [Value.consView, ih]
    · rfl

-- scanFrom uses scan for unpacked tails and a different constructor.
set_option linter.csimpNoncomputable false in
@[csimp] theorem scan_eq : scan = scanImpl := by
  funext key needle fuel v
  unfold scanImpl
  split
  · split
    · rename_i h
      rw [eq_of_beq h]
      exact scanFrom_eq ..
    · rfl
  · rfl

@[inline, expose] def pairKey (key : Value → Value) : Value → Value
  | .ctor ``Prod.mk 0 fields => key fields[0]!
  | .stuck why => .stuck why
  | _ => .stuck ``Prod.mk

@[expose] def scanPairs (key : Value → Value) (needle : Value) (fuel : Nat) (list : Value) : Value :=
  let r := scan (pairKey key) needle fuel list
  match r with
  | .ctor ``Option.some 1 result =>
    match result[0]! with
    | .ctor ``Prod.mk 0 fields => answer (some fields[1]!)
    | _ => .stuck ``Prod.mk
  | _ => r

@[expose] def advance : Value → Value
  | .nat n => if Scalar.bounded (n+1) then .nat (n+1) else .stuck ``Nat.add
  | .stuck n => .stuck n
  | _ => .stuck ``Nat.add

-- An unavailable accumulator matters only on a successful search.
@[expose, specialize] def scanIndex (key : Value → Value) (needle : Value) :
    Nat → (@& Value) → Value → Value
  | 0, _, _ => .stuck ``List.findIdx?
  | fuel+1, v, acc => match v.consView with
    | .ctor ``List.nil 0 _ => answer none
    | .ctor ``List.cons 1 xs => match key xs[0]!, needle with
      | .nat a, .nat b =>
        if a == b then answer (some acc)
        else scanIndex key needle fuel xs[1]! (advance acc)
      | .stuck n, _ | _, .stuck n => .stuck n
      | _, _ => .stuck ``Nat.beq
    | .stuck n => .stuck n
    | _ => .stuck ``List.findIdx?

inductive Result where
  | item | payload | index

@[inline, expose] def Result.withKeys (mode : Result) (read needle : Value → Value) : Prim :=
  match mode with
  | .item => .general 2 3 fun xs => scan read (needle xs[0]!) 1048576 xs[1]!
  | .payload => .general 2 3 fun xs => scanPairs read (needle xs[0]!) 1048576 xs[1]!
  | .index => .general 3 7 fun xs => scanIndex read (needle xs[0]!) 1048576 xs[1]! xs[2]!

@[expose] def Result.prim (mode : Result) := mode.withKeys id id

end Lean.Kernel.VM.Find

namespace Lean.Kernel.VM.Traversal
open Lean

inductive Operation where
  | map | any | filter | filterMap
  deriving BEq

abbrev Binary := Value → Value → Value

@[expose] def any (f : Binary) (cap : Value) : Nat → Value → Value
  | 0, _ => .stuck ``List.any
  | fuel+1, v => match v.consView with
    | .ctor ``List.nil 0 _ => .bool false
    | .ctor ``List.cons 1 xs => match f cap xs[0]! with
      | .ctor ``Bool.false .. => any f cap fuel xs[1]!
      | .ctor ``Bool.true .. => .bool true
      | _ => .stuck ``Bool
    | _ => .stuck ``List.any

@[expose] def collect (f : Binary) (cap : Value) : Nat → Value → List Value → Value
  | 0, _, _ => .stuck ``List.filterMap
  | fuel+1, v, acc => match v.consView with
    | .ctor ``List.nil 0 _ => Selector.finish acc (.ctor ``List.nil 0 #[])
    | .ctor ``List.cons 1 xs =>
      match f cap xs[0]! with
      | .ctor ``Option.none .. => collect f cap fuel xs[1]! acc
      | .ctor ``Option.some _ ys => collect f cap fuel xs[1]! (ys[0]! :: acc)
      | _ => Selector.finish acc (.stuck ``List.filterMap)
    | _ => Selector.finish acc (.stuck ``List.filterMap)

-- Reuse filterMap's traversal. The retained value is the input element.
@[expose] def keep (f : Binary) (cap x : Value) : Value :=
  match f cap x with
  | .ctor ``Bool.false .. => .ctor ``Option.none 0 #[]
  | .ctor ``Bool.true .. => .ctor ``Option.some 1 #[x]
  | _ => .stuck ``List.filter

def prim (op : Operation) (f : Binary) : Prim :=
  let g : Binary := match op with
    | .any => fun a x => any f a 1048576 x
    | .map => fun a x => Selector.copy (f a) (.ctor ``List.nil 0 #[]) 1048577 1048576 x []
    | .filter => fun a x => collect (keep f) a 1048576 x []
    | .filterMap => fun a x => collect f a 1048576 x []
  -- Force a suspended capture once, as for any strict primitive.
  -- A stuck result is harmless if the traversal ignores the capture.
  .general 2 3 fun xs => g xs[0]! xs[1]!

-- Specializing a closure forces the captured argument. A suspended
-- recursive result must instead retain its ordinary call-by-need semantics.
def ready : Prim := .general 1 1 fun xs => .bool (!(xs[0]! matches .thunk ..))

end Lean.Kernel.VM.Traversal
