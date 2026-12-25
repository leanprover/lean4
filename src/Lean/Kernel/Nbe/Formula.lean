/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Number

/-! Compile straight-line arithmetic on naturals, including calls with opaque operands. -/

namespace Lean.Kernel.Nbe.Machine

namespace Scalar

@[inline] def calculate (ctx : Context) (op : Name) (x y : Number) : Option Number := do
  let v ← match op with
    | ``Nat.land => some (.lit (x.val &&& y.val))
    | ``Nat.xor => some (.lit (x.val ^^^ y.val))
    | ``Nat.lor => some (.lit (x.val ||| y.val))
    | ``Nat.shiftLeft =>
      if y.val ≤ 0xffffffff && !x.shiftTooBig y.val ctx.maxBytes && ctx.allowShift x y.val then
        some (x.shiftLeft y.val)
      else none
    | ``Nat.add => some (x.add y)
    | ``Nat.sub => some (x.sub y.val)
    | ``Nat.mul => some (x.mul y)
    | ``Nat.div => some (x.div y.val)
    | ``Nat.mod => some (.lit (x.mod y.val))
    | ``Nat.shiftRight => some (x.shiftRight y.val)
    | ``Nat.pow =>
      if y.val ≤ 64 && numBytes x.val * y.val ≤ ctx.maxBytes then some (.lit (x.val ^ y.val)) else none
    | _ => none
  guard (v.fits ctx.maxBytes)
  return v

end Scalar

namespace Formula

-- Leaves outside the arithmetic fragment are evaluated by the ordinary
-- machine. A saturated call shares one environment across the whole tree.
inductive Tree where
  | var (i : Nat)
  | lit (n : Nat)
  | leaf (e : Expr)
  | bin (op : Name) (a b : Tree)

def eval (ctx : Context) (ls : Array Closure) (k : Number → Action) : Tree → Action
  | .leaf e => forceNat ctx (close e ls) k
  | .lit n => k (.lit n)
  | .var i =>
    match local? ls i with
    | some x => operand ctx true x k
    | _ => .stuck
  | .bin op x y =>
    eval ctx ls (fun a => eval ctx ls (fun b =>
      match Scalar.calculate ctx op a b with
      | some v => k v
      | none => .stuck) y) x

def isOp (n : Name) := n == ``Nat.add || n == ``Nat.sub || n == ``Nat.mul ||
  n == ``Nat.xor || n == ``Nat.land || n == ``Nat.lor || n == ``Nat.shiftRight ||
  n == ``Nat.mod || n == ``Nat.div || n == ``Nat.shiftLeft

def tree? (ctx : Context) : Nat → Expr → Option Tree
  | 0, _ => none
  | _+1, .bvar i => some (.var i)
  | _+1, .lit (.natVal n)
  | _+1, .app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``instOfNatNat []) (.lit (.natVal n))) =>
    if numBytes n ≤ ctx.maxBytes then some (.lit n) else none
  | k+1, e@(.app (.app (.const op []) x) y) => do
    if !isOp op then return .leaf e
    return .bin op (← tree? ctx k x) (← tree? ctx k y)
  | _, e => some (.leaf e)

structure Plan where
  arity : Nat
  body : Tree

def compile? (ctx : Context) (e : Expr) : Option Plan := do
  let k := Builtin.arity e
  guard (k > 0 && k ≤ 16)
  let some b := skipBinders e k | none
  let .app (.app (.const op []) _) _ := b | none
  guard (isOp op && checkedNatLiteral ctx)
  return ⟨k,← tree? ctx 8 b⟩

def Plan.run (ctx : Context) (plan : Plan) (e : Expr) (args : Args) : Action :=
  if args.length == plan.arity then
    eval ctx args.toArray (fun n => .done (.nat n)) plan.body
  else .eval (.mk e #[]) args

end Formula

end Lean.Kernel.Nbe.Machine
