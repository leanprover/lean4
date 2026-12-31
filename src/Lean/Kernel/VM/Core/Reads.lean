/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Fix
import all Std.Data.TreeMap.Basic

/-!
Count uses of a recursive hypothesis along one execution path. Stop at
two. We use this information to decide when to share a recursive result.
-/

namespace Lean.Kernel.VM.Core.History
open Lean
open FixedPoint (cached)

variable {env : Decls}

-- A deferred block can read a slot repeatedly, but it need not read
-- it at all. A function read once can still be called repeatedly.
inductive Reads where
  | visible
  | possible
  | calls (arity : Nat)
  | callback (arity : Nat)
  | direct
  deriving BEq

def Reads.unknown : Reads → Nat
  | .possible | .calls _ | .callback _ => 2
  | .visible | .direct => 0

-- Alternatives can share their entire bodies. Charge visits across all
-- arms, jumps and callback inspections in one scan.
structure Work where
  left : Nat := 2048
  jumps : Std.TreeMap Nat Nat := {}

abbrev ReadM := StateM Work

def arguments {α : Type} (start : Nat) (xs : Array α) (visit : α → ReadM Nat) : ReadM Nat := do
  let mut n := start
  for x in xs do
    if n ≥ 2 then return 2
    n := n + (← visit x)
  return min 2 n

structure Scan where
  slot : Nat
  mode : Reads
  jump : Nat → ReadM Nat := fun _ => pure 2
  once : (id size slot arity : Nat) → ReadM Bool := fun _ _ _ _ => pure false

-- The history takes a projection index and returns the recursive function.
-- A callback takes its arguments directly.
def Scan.saturated (s : Scan) (fn : Code) (n : Nat) : Bool :=
  match s.mode, fn with
  | .calls arity, .app (.var i) args =>
    i == s.slot && n ≥ arity && args.size == 1 && (args[0]! matches .lit _)
  | .callback arity, .var i => i == s.slot && n ≥ arity
  | _, _ => false

def Scan.count (s : Scan) (code : Code) : ReadM Nat := do
  let left+1 := (← get).left | return if s.mode == .direct then 0 else 2
  modify fun w => { w with left }
  match code with
  | .var k =>
    if k != s.slot then pure 0
    else if s.mode matches .calls _ | .callback _ then pure 2
    else pure 1
  | .erased | .lit .. => pure 0
  | .block .. => pure s.mode.unknown
  | .jump i moves => if moves.isEmpty then s.jump i else pure s.mode.unknown
  | .letE x y | .natLet x y | .all _ x y => do
    let n ← s.count x
    if n ≥ 2 then return 2
    return min 2 (n + (← s.count y))
  | .lam _ x closed => do
    if closed || s.mode == .direct then return 0
    return min 2 (2 * (← s.count x))
  | .delay x => if s.mode == .direct then pure 0 else s.count x
  | .memo _ x | .proj _ _ x => s.count x
  | .fold _ x y z => do
    let n ← s.count x
    if s.mode == .direct then return n
    if n ≥ 2 || (← s.count y) > 0 then return 2
    return min 2 (n + (← s.count z))
  | .call id xs => do
    let mut n := 0
    for a in xs.attach, i in [:xs.size] do
      if n ≥ 2 then return 2
      match _h : a.val with
      | .lam arity body false =>
        if s.mode matches .calls _ then
          if ← s.once id xs.size i arity then
            n := n + (← s.count body)
            continue
      | _ => pure ()
      n := n + (← s.count a.val)
    return min 2 n
  | .array xs | .list xs =>
    arguments 0 xs.attach fun a => s.count a.val
  | .app x xs => do
    let n ← if s.saturated x xs.size then pure 1 else s.count x
    arguments n xs.attach fun a => s.count a.val
  | .cases _ x _ xs => do
    let n ← s.count x
    if s.mode == .direct then return n
    let mut m := 0
    for a in xs.attach do
      m := max m (← s.count a.val)
      if n + m ≥ 2 then return 2
    return n + m
termination_by sizeOf code
decreasing_by
  all_goals first | decreasing_tactic | skip
  all_goals
    have hlt := Array.sizeOf_lt_of_mem a.property
    try rw [_h] at hlt; simp at hlt
    simp_wf
    omega

-- Inspect one callee. A callback that escapes or is only partially
-- applied may run more than once.
def singleUse (lookup : Nat → Option Decl) (id size slot arity : Nat) : ReadM Bool := do
  let some d := lookup id | return false
  let .body body := d.op | return false
  unless d.arity == size do return false
  let scan : Scan := { slot, mode := .callback arity }
  return (← scan.count body) ≤ 1

-- Shared open expressions jump into a memoized body without moving slots.
-- Earlier declarations may themselves name shared expressions.
def through (lookup : Nat → Option Decl) (j : Nat) (mode : Reads) (limit i : Nat) : ReadM Nat := do
  if i < limit then
    if let some n := (← get).jumps[i]? then return n
    let some d := lookup i | return mode.unknown
    let .body (.memo k b) := d.op | return mode.unknown
    if k != i || j ≥ d.arity then return mode.unknown
    let scan : Scan := ⟨j,mode,through lookup j mode i,singleUse lookup⟩
    let n ← scan.count b
    modify fun w => { w with jumps := w.jumps.insert i n }
    return n
  else return mode.unknown
termination_by limit

def reads (ds : DeclBuffer env) (j : Nat) (body : Code) (mode := Reads.visible) : Nat :=
  let added := Thunk.mk fun _ => ds.rev.reverse.toArray
  let lookup i := if i < ds.base.size then ds.base[i]? else added.get[i - ds.base.size]?
  let scan : Scan := ⟨j,mode,through lookup j mode ds.size,singleUse lookup⟩
  (scan.count body).run' {}

-- A deferred branch can hide uses of the recursive hypothesis.
-- Count up to two calls on one path. A partial application or capture
-- can be called repeatedly even if it occurs only once.
def countCalls (arity : Nat) (e : Expr) (args := 0) :
    StateM (Std.HashMap (Expr × Nat) Nat) Nat := do
  unless e.hasLooseBVars do return 0
  match e with
  | .app f x => cached (e,args) fun _ => do
    if let .app test t := f then
      if (test.isAppOfArity ``ite 3 || test.isAppOfArity ``cond 2) && !test.hasLooseBVar 0 then
        return max (← countCalls arity t args) (← countCalls arity x args)
    let n ← countCalls arity f (min arity (args+1))
    if n ≥ 2 then return 2
    return min 2 (n + (← countCalls arity x))
  | .proj ``PProd 0 (.bvar 0) => return if args ≥ arity then 1 else 2
  | _ => return if e.hasLooseBVar 0 then 2 else 0

def repeated (ds : DeclBuffer env) (slot arity : Nat) (code : Code) (e : Expr) : Bool :=
  reads ds slot code (.calls arity) > 1 && Id.run ((countCalls arity e).run' {}) > 1

end Lean.Kernel.VM.Core.History
