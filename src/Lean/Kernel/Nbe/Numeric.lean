/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Number

/-!
Compile guarded recursion on a natural with one numeric state variable. A step
may return a number or continue with a new state, optionally incrementing the
recursive result. Match both the entry point and the exact recursive term
produced by the recursor rule. The declaration's name is immaterial.
-/

namespace Lean.Kernel.Nbe.Machine.Numeric
open Derive

inductive Op where
  | div | sub | mul | shiftRight | mod
  deriving DecidableEq

def Op.name : Op → Name
  | .div => ``Nat.div
  | .sub => ``Nat.sub
  | .mul => ``Nat.mul
  | .shiftRight => ``Nat.shiftRight
  | .mod => ``Nat.mod

def Op.apply (x : Number) (d : Nat) : Op → Number
  | .div => x.div d
  | .sub => x.sub d
  | .mul => x.mul (.lit d)
  | .shiftRight => x.shiftRight d
  | .mod => .lit (x.val % d)

inductive Atom where
  | state
  | lit (n : Nat)
  | inc
  | binary (op : Op) (n : Nat)
  deriving DecidableEq

def Atom.apply (x : Number) : Atom → Number
  | .state => x
  | .lit n => .lit n
  | .inc => x.succ
  | .binary op d => op.apply x d

def atom (ctx : Context) (p : Pattern) : Option Atom := do
  let eval := run ctx.env ctx.maxBytes []
  match ← eval p with
  | .call 4 [] => return .state
  | .num n => return .lit n
  | .op ``Nat.succ [x] | .inc x =>
    guard (decide (eval x = some (.call 4 [])))
    return .inc
  | .op name [x,y] =>
    let op ← [Op.div, .sub, .mul, .shiftRight, .mod].find? (·.name == name)
    guard (decide (eval x = some (.call 4 [])))
    let .num d ← eval y | none
    return .binary op d
  | _ => none

inductive Branch where
  | stop (a : Atom)
  | again (a : Atom) (inc : Bool)
  deriving DecidableEq

structure Program where
  zero : Atom
  eq : Bool
  lhs : Atom
  rhs : Atom
  yes : Branch
  no : Branch
  deriving DecidableEq

def start (name : Name) (unary : Bool) : Pattern :=
  let f := Pattern.const name 0
  .app (if unary then f else .app f (.hole 2)) (.hole 4)

def zeroCase (u : Bool) : Case :=
  [⟨.call (if u then 4 else 2) [], ``Nat.zero, []⟩, ⟨.num 0, ``Nat.zero, []⟩]

def succCase (u : Bool) : Case :=
  [⟨.call (if u then 4 else 2) [], ``Nat.succ, [.hole 7]⟩,
    ⟨.successor, ``Nat.succ, [.hole 7]⟩]

def choice (u : Bool) (guard : Head) (b : Bool) : Case :=
  ⟨guard, if b then ``Bool.true else ``Bool.false, []⟩ :: succCase u

def recursiveCall : Head → Option (Pattern × Bool)
  | .inc t | .op ``Nat.succ [t] => some (t, true)
  | .jump t => some (t, false)
  | _ => none

-- Both proposed continuations are checked below, including their full closed syntax.
def propose (ctx : Context) (p : Pattern) (u : Bool) : Option Pattern := do
  let eval := run ctx.env ctx.maxBytes
  let .test op xs ← eval (succCase u) p | none
  let attempt := fun b => do
    let (.app f _, _) ← recursiveCall (← eval (choice u (.op op xs) b) p) | none
    return f.replace (fun i => if i == 7 then .hole 2 else .stuck)
  attempt true <|> attempt false

def pin (i : Nat) : Pattern := if i == 2 then .hole 2 else .stuck

def advance : Nat → Pattern
  | 2 => .hole 7
  | _ => .stuck

def branch (ctx : Context) (p recFn : Pattern) (c : Case) : Option Branch := do
  let h ← run ctx.env ctx.maxBytes c p
  if let some (.app f arg, inc) := recursiveCall h then
    guard (decide (f = recFn.replace advance))
    guard (arg.bounded 0)
    return .again (← atom ctx arg) inc
  match h with
  | .call 4 [] => return .stop .state
  | .num n => return .stop (.lit n)
  | _ => none

def base : Head → Option Atom
  | .call 4 [] => some .state
  | .num n => some (.lit n)
  | _ => none

def program (ctx : Context) (p recFn : Pattern) (u : Bool) : Option Program := do
  let eval := run ctx.env ctx.maxBytes
  let .test op [a,b] ← eval (succCase u) p | none
  guard (op == ``Nat.ble || op == ``Nat.beq)
  let zero ← base (← eval (zeroCase u) p)
  let guard := Head.op op [a,b]
  return ⟨zero, op == ``Nat.beq, ← atom ctx a, ← atom ctx b,
    ← branch ctx p recFn (choice u guard true), ← branch ctx p recFn (choice u guard false)⟩

structure Plan where
  unary : Bool
  code : Program

def check (ctx : Context) (name : Name) (u : Bool) : Option Plan := do
  let p := start name u
  let f ← propose ctx p u
  guard (f.bounded 0)
  let code ← program ctx p f u
  guard (decide (program ctx (.app (f.replace pin) (.hole 4)) f false = some code))
  return ⟨u, code⟩

def compile? (ctx : Context) (name : Name) (arity : Nat) : Option Plan := do
  guard (arity == 0)
  let some (.defnInfo d) := ctx.env.find? name | none
  let .lam _ _ e _ := d.value | none
  let (body, u) := match e with
    | .lam _ _ body _ => (body, false)
    | _ => (e, true)
  guard (body.isAppOf ``Nat.rec || body.isAppOf ``Nat.brecOn)
  check ctx name u

def finish (ctx : Context) (n : Number) (offset : Nat) : Action :=
  let r := n.val + offset
  if numBytes r ≤ ctx.maxBytes then .done (.nat (.lit r)) else .stuck

-- Count pending successors rather than keeping a stack of continuations.
-- Return to the machine periodically to retain cancellation and heartbeat checks.
def execute (ctx : Context) (code : Program) : Nat → Number → Number → Nat → Action
  | 0, _, _, _ => .stuck
  | steps+1, fuel, x, offset =>
    if fuel.leFrom 1 then
      let a := code.lhs.apply x
      let b := code.rhs.apply x
      if !a.fits ctx.maxBytes || !b.fits ctx.maxBytes then .stuck else
      let test := if code.eq then a.equal b else a.ble b
      match (if test then code.yes else code.no) with
      | .stop atom => finish ctx (atom.apply x) offset
      | .again atom inc =>
        let y := atom.apply x
        if !y.fits ctx.maxBytes then .stuck else
        let off := if inc then offset+1 else offset
        if steps % 16 == 0 then
          .delay (.nat x) fun _ => execute ctx code steps fuel.pred y off
        else execute ctx code steps fuel.pred y off
    else finish ctx (code.zero.apply x) offset
termination_by structural n _ _ _ => n

-- Estimate a run of divisions from the bit lengths. The estimate need not
-- be exact. Checking the last quotient suffices for every earlier guard.
def batchSize (d k fuel x : Nat) : Nat :=
  if k < 2 || k ≥ 2^32 || x.log2 < 128 then 0 else
  let bits := (k^64 - 1).log2 + 1
  min (min fuel 262144) ((x.log2 - (d.log2 + 1)) * 64 / bits)

def divisor? : Program → Option (Nat × Nat × Bool)
  | ⟨_, false, .lit d, .state, .again (.binary .div k) inc, _⟩ => some (d,k,inc)
  | ⟨_, false, .inc, .lit d, _, .again (.binary .div k) inc⟩ => some (d,k,inc)
  | ⟨_, false, .state, .lit d, _, .again (.binary .div k) inc⟩ => some (d+1,k,inc)
  | _ => none

def accelerate (ctx : Context) (code : Program) (fuel x : Number) : Action :=
  let ordinary := fun _ : Unit => execute ctx code 10000000 fuel x 0
  match divisor? code with
  | some (d,k,inc) =>
    let count := batchSize d k fuel.val x.val
    if count < 8 || !x.succ.fits ctx.maxBytes then ordinary () else
    let y := x.val / k^count
    if d ≤ y && count ≤ fuel.val then
      execute ctx code (10000000 - count) (.lit (fuel.val - count)) (.lit y) (if inc then count else 0)
    else ordinary ()
  | _ => ordinary ()

def Plan.run (ctx : Context) (plan : Plan) (fallback : Args → Action) (args : Args) : Action :=
  match plan.unary, args with
  | true, [x] => forceNat ctx x fun n =>
    if n.fits ctx.maxBytes then accelerate ctx plan.code n n else .stuck
  | false, [f,x] =>
    forceNat ctx f fun n => forceNat ctx x fun a =>
      if n.fits ctx.maxBytes then accelerate ctx plan.code n a else .stuck
  | _, _ => fallback args

end Lean.Kernel.Nbe.Machine.Numeric
