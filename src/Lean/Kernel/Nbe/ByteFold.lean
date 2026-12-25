/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Number

/-!
Recognize a fold that accumulates digits from a list of bytes. Derive the
starting value, radix and byte conversion from the body of the definition.
Only the tail of a literal byte array has the packed representation.
-/

namespace Lean.Kernel.Nbe.Machine.ByteFold
open Derive

structure Plan where
  input : Expr
  initial : Nat
  radix : Nat

def radix? (ctx : Context) (f : Pattern) : Option Nat := do
  let eval := run ctx.env ctx.maxBytes []
  let acc := f.replace (fun _ => .hole 0)
  let p := Pattern.app (.app acc (.hole 4)) (.app (.const ``UInt8.ofNat 0) (.hole 3))
  let .op ``Nat.add [prod,digit] ← eval p | none
  let .op ``Nat.mul [x,y] ← eval prod | none
  guard (decide (eval x = some (.call 4 [])))
  let .num d ← eval y | none
  guard (ByteData.byte ctx digit)
  return d

def start (name : Name) : Pattern := .app (.const name 0) (.hole 0)

def source (e : Expr) : Pattern :=
  Pattern.subst (.hole 0) 0 (quoteTerm (Spec.read e 1 (fun _ => .stuck)))

def compile? (ctx : Context) (name : Name) (arity : Nat) : Option Plan := do
  guard (arity == 0)
  let some (.defnInfo d) := ctx.env.find? name | none
  let .lam _ _ (.app fn input) _ := d.value | none
  guard (fn.isAppOf ``List.foldl && fits 512 [input])
  let eval := run ctx.env ctx.maxBytes []
  let .apply ``List.foldl 2 [a,b,f,z,xs] ← eval (start name) | none
  guard (decide (xs = source input))
  guard (a.bounded 0 && b.bounded 0 && f.bounded 0 && z.bounded 0)
  let .num initial ← eval z | none
  let radix ← radix? ctx f
  guard (Loop.detect? ctx.env ctx.maxBytes ``List.foldl 2 == some .foldl)
  return ⟨input, initial, radix⟩

def advance (ctx : Context) (radix acc n : Nat) (k : Nat → Action) : Action :=
  let v := acc * radix + n % 256
  if numBytes v ≤ ctx.maxBytes then k v else .stuck

def execute (ctx : Context) (radix : Nat) (b : ByteArray) : Nat → Nat → Nat → Action
  | 0, _, _ => .stuck
  | fuel+1, i, acc =>
    if h : i < b.size then
      advance ctx radix acc b[i].toNat fun a =>
        if fuel % 16 == 0 then
          .delay (.nat (.lit a)) fun _ => execute ctx radix b fuel (i+1) a
        else execute ctx radix b fuel (i+1) a
    else .done (.nat (.lit acc))
termination_by structural n _ _ => n

def Plan.run (ctx : Context) (plan : Plan) (fallback : Args → Action) (args : Args) : Action :=
  match args with
  | [x] => .force (.mk plan.input #[x]) fun
    | .ctor ``List.nil [] => .done (.nat (.lit plan.initial))
    | .ctor ``List.cons [.thunk _ (.app (.const ``UInt8.ofNat []) (.lit (.natVal n))) _, .byteList b i] =>
      advance ctx plan.radix plan.initial n (execute ctx plan.radix b 10000000 i)
    | _ => fallback args
  | _ => fallback args

end Lean.Kernel.Nbe.Machine.ByteFold
