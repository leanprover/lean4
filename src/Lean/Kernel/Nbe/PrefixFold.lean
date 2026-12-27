/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.Symbolic

/-!
For a left fold over a fixed list of keys, check that a mismatch on the
first character preserves the accumulator. Evaluate the original function
on the remaining keys in order.
-/

namespace Lean.Kernel.Nbe.Machine.PrefixFold
open Derive

def input : Case :=
  [⟨.call 0 [],``List.cons,[.hole 2,.hole 3]⟩, ⟨.call 4 [],``List.cons,[.hole 5,.hole 6]⟩]

def miss (a b : Pattern) : Case :=
  ⟨.op ``Nat.beq [a,b],``Bool.false,[]⟩ :: input

def step (f : Pattern) : Pattern := .app (.app f (.hole 1)) (.hole 4)

def observe (ctx : Context) (c : Case) (p : Pattern) : Option Head :=
  (reduce ctx.env ctx.maxBytes c false 512 ⟨1024,[]⟩ p []).map Prod.fst

def check (ctx : Context) (f : Pattern) : Bool := Id.run do
  let eval := observe ctx
  let some (.test ``Nat.ble [.hole 1,r]) := eval [] (step f) | return false
  let some (.test ``Nat.beq [a,b]) := eval input r | return false
  let c := miss a b
  return decide (eval [] a = some (.jump (Character.bits (.hole 5)))) &&
    decide (eval [] b = some (.jump (Character.bits (.hole 2)))) &&
    decide (eval c r = some (.num 0)) &&
    decide (eval (⟨.op ``Nat.ble [.hole 1,r],``Bool.true,[]⟩ :: c) (step f) = some (.num 0)) &&
    decide (eval (⟨.op ``Nat.ble [.hole 1,r],``Bool.false,[]⟩ :: c) (step f) = some (.call 1 []))

-- Reconstruct the function and keys for the cases that cannot be skipped.
-- Their only free variable is the argument of the enclosing definition.
def encode (d : Nat) : Pattern → Option Expr
  | .hole _ => some (.bvar d)
  | .var i => if i < d then some (.bvar i) else none
  | .const s u => some (.const s (List.replicate u .zero))
  | .lit l => some (.lit l)
  | .app f x => return .app (← encode d f) (← encode d x)
  | .lam b => return .lam .anonymous (.sort .zero) (← encode (d+1) b) .default
  | _ => none

structure Plan where
  fn : Expr
  keys : List (Nat × Expr)


def collect (ctx : Context) : Nat → Pattern → Option (List (Nat × Expr))
  | 0,_ => none
  | k+1,xs => do
    let eval := run ctx.env ctx.maxBytes []
    match eval xs with
    | some (.ctor ``List.nil []) => return []
    | some (.ctor ``List.cons [x,t]) =>
      guard (x.bounded 0 && t.bounded 0)
      let some (.ctor ``List.cons [c,r]) := eval x | none
      guard (c.bounded 0 && r.bounded 0)
      let n ← Character.ground ctx (Character.bits c)
      let e ← encode 0 x
      return (n,e) :: (← collect ctx k t)
    | _ => none

def compile? (ctx : Context) (s : Name) (u : Nat) : Option Plan := do
  guard (u == 0)
  let .defnInfo d ← ctx.env.find? s | none
  let .forallE _ (.app (.const ``List _) (.const ``Char _)) (.const ``Nat _) _ := d.type | none
  let eval := run ctx.env ctx.maxBytes []
  let some (.apply ``List.foldl 2 [a,b,f,z,xs]) := eval (.app (.const s 0) (.hole 0)) | none
  guard (a.bounded 0 && b.bounded 0 && f.bounded 0 && z.bounded 0 && xs.bounded 0)
  guard (decide (f.replace (fun _ => .hole 0) = f) && check ctx f)
  guard (decide (eval z = some (.num 0)) && Character.fieldsOK ctx)
  guard (decide (Loop.detect? ctx.env ctx.maxBytes ``List.foldl 2 = some .foldl))
  return ⟨← encode 0 f, ← collect ctx 128 xs⟩

def loop (ctx : Context) (i : Nat) (ls : Array Closure) (fn : Closure) :
    List (Nat × Expr) → Number → Action
  | [],m => .done (.nat m)
  | (n,key)::keys,m =>
    if n == i then
      forceNat ctx (.mk (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) #[fn,.known m,.mk key ls]) (loop ctx i ls fn keys)
    else loop ctx i ls fn keys m

def apply (ctx : Context) (plan : Plan) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [xs] => Character.readList xs fun
    | .ctor ``List.cons [c,_] => Character.read ctx c fun n =>
      loop ctx n.val #[xs] (.mk plan.fn #[xs]) plan.keys (.lit 0)
    | _ => slow args
  | _ => slow args

end Lean.Kernel.Nbe.Machine.PrefixFold
