/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Graph
import all Lean.Kernel.Nbe.Symbolic

/-!
Compiled reductions for the closure machine. Each instruction consumes the
arguments of a single constant. On a miss, the machine uses the ordinary
rule for that constant with the original arguments and continuation.
-/

namespace Lean.Kernel.Nbe.Machine

abbrev Memo := Graph.Bank Graph.Slot

structure Reply where
  value : Option Value
  cost : Nat
  watch : Watch
  memo : Memo

def Reply.resume (r : Reply) (slow : Unit → Action) : Action :=
  match r.value with
  | some v => .done v
  | none => slow ()

end Lean.Kernel.Nbe.Machine

namespace Lean.Kernel.Nbe.Graph

open Machine

-- Capture only live bindings. A missing binding is safe until demanded.
def captureLocals (f : Closure → Cell) (locals : Array Closure) (mask : UInt64) : Args :=
  if mask == 0 then [] else
  (List.range (min locals.size 64)).map fun i =>
    if mask == -1 || mask.toNat.testBit i then
      match local? locals i with
      | some c => f c
      | none => .dead
    else .dead

-- Split the budget to bound the expansion of shared environments.
def capture (budget : Nat) (c : Closure) : Cell :=
  match budget with
  | 0 => .dead
  | n+1 =>
    match c with
    | .mk e xs | .thunk _ e xs =>
      let code := compile e
      delay code (captureLocals (capture (n / max 1 xs.size)) xs code.free)
    | .nat x | .known x => .known x.val
    | _ => .dead
termination_by budget
decreasing_by all_goals exact Nat.lt_succ_of_le (Nat.div_le_self ..)

-- Only the decision bit is needed. The proof field remains inaccessible.
def decision (go : Eval ctx) (v : V) : M ctx V := do
  let .ctor ``Decidable.intro [x,_] := v | return .bad
  match ← force go x with
  | .ctor ``Bool.true [] => return .ctor ``Decidable.intro [.fact .bit,.dead]
  | .ctor ``Bool.false [] => return .ctor ``Decidable.intro [.fact .negative,.dead]
  | _ => return .bad

-- Export only values whose fields the machine can represent directly.
def result? : V → Option Value
  | .num n => some (.nat (.lit n))
  | .ctor s [] => some (.ctor s [])
  | .ctor ``Decidable.intro [.fact .bit,.dead] =>
    some (.ctor ``Decidable.intro [.record ``Bool.true [], .erased])
  | .ctor ``Decidable.intro [.fact .negative,.dead] =>
    some (.ctor ``Decidable.intro [.record ``Bool.false [], .erased])
  | _ => none

def reply (steps : Nat) (p : V × S ctx) (memo : Memo) : Reply :=
  ⟨result? p.1, steps - p.2.fuel, p.2.watch, memo⟩

def resumeState (ctx : Context) (steps : Nat) (check : Watch) (memo : Memo) : S ctx :=
  if memo.pages.isEmpty then initial ctx steps check
  else ⟨Bank.empty (min 16384 steps) .empty, memo, steps, check, 0, false⟩

def invoke (ctx : Context) (op : Reduction) (memo : Memo) (fuel : Nat) (check : Watch) : Reply :=
  let steps := min fuel 32000000
  match op with
  | .call name u args =>
    let go := eval ctx Arrays.depth
    let m := go (.decl name u) [] (args.map (capture 256))
    let m := if name == ``Nat.decidableForallFin then m >>= decision go else m
    let p := m (resumeState ctx steps check memo)
    reply steps p p.2.memo
  | .loop prop inst =>
    -- Fused loops may use symbolic strings local to this invocation.
    let e := mkApp2 (mkConst ``Decidable.decide) prop inst
    reply steps (runLoops ctx e steps check Arrays.depth (pure .bad)) memo

-- The fused loop plans inspect the syntax of the predicate. They can only
-- use a closure's source directly if the substitution has no effect.
def ground (e : Expr) (depth : Nat) : Bool :=
  match e with
  | .bvar i => i < depth
  | .app f x => ground f depth && ground x depth
  | .lam _ _ b _ => ground b (depth+1)
  | .forallE _ a b _ | .letE _ _ a b _ => ground a depth && ground b (depth+1)
  | .proj _ _ x | .mdata _ x => ground x depth
  | _ => true

def source? : Closure → Option Expr
  | .mk e _ | .thunk _ e _ =>
    if e.approxDepth < 255 && Derive.measure e 8192 != 0 && ground e 0 then some e else none
  | _ => none

def loopInstance : Closure → Bool
  | .mk e _ | .thunk _ e _ =>
    match e.getAppFn with
    | .const ``Nat.decidableForallFin _ | .const ``forall_prop_decidable _ | .const ``instDecidableEqBool _ => true
    | _ => false
  | _ => false

def batchCandidate : Expr → Bool
  | .app (.app (.const ``instDecidableEqBool []) a) (.const ``Bool.true []) => a.isAppOf ``List.all
  | _ => false

def loop? (ctx : Context) (args : Machine.Args) : Option Reduction := do
  let [prop,inst] := args | none
  guard (loopInstance inst)
  let d ← source? inst
  guard (Walk.candidate ctx d || d.isAppOf ``Nat.decidableForallFin || batchCandidate d)
  let p ← source? prop
  return .loop p d

def operation? (ctx : Context) (name : Name) (u : Nat) :
    Option ((Machine.Args → Action) → Machine.Args → Action) :=
  if name == ``Decidable.decide && u == 0 then
    some fun slow args =>
      match loop? ctx args with
      | some op => .reduce op (fun _ => slow args)
      | none => slow args
  else if (u == 0 && name == ``Nat.decidableForallFin) ||
      u == 1 && (name == ``List.all || name == ``Array.size || name == ``Array.getD ||
      name == ``Array.getInternal || name == ``Array.get!Internal || name == ``Array.uget) then
    some fun slow args =>
      .reduce (.call name u args) (fun _ => slow args)
  else none

end Lean.Kernel.Nbe.Graph
