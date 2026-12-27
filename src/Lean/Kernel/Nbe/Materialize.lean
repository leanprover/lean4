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
import all Lean.Kernel.Nbe.Stream

/-!
When a list already consists of evaluated pairs, mapping a projection can
reuse their fields. Do not force additional elements to apply this shortcut.
-/

namespace Lean.Kernel.Nbe.Machine.Materialize
open Derive

def fst : Pattern := .app (.app (.app (.const ``Prod.fst 2) (.hole 0)) (.hole 1)) (.hole 4)

def check (ctx : Context) : Bool :=
  Character.fieldOK ctx ``Prod.mk ``Prod &&
  decide (run ctx.env ctx.maxBytes [] fst = some (.jump (.proj ``Prod 0 (.hole 4))))

def first : Closure → Bool
  | .mk (.lam _ _ (.app (.app (.app (.const ``Prod.fst [_,_]) _) _) (.bvar 0)) _) _
  | .thunk _ (.lam _ _ (.app (.app (.app (.const ``Prod.fst [_,_]) _) _) (.bvar 0)) _) _ => true
  | _ => false

def project : Closure → Option Closure
  | .record ``Prod.mk [x@(.record ..),_] => some x
  | _ => none

def view (xs : Closure) (initial : Bool) (slow : Unit → Action) (k : Value → Action) : Action :=
  match xs with
  | .nil => k (.ctor ``List.nil [])
  | .cell h t => k (.ctor ``List.cons [h,t])
  | _ => if initial then .force xs k else slow ()

def map (slow : Unit → Action) : Nat → Bool → Closure → Args → Action
  | 0,_,_,_ => .stuck
  | n+1,initial,xs,acc =>
    if n % 64 == 0 then .delay .nil fun _ => map slow n initial xs acc else
    view xs initial slow fun
      | .ctor ``List.nil [] => .eval (Stream.wrap acc .nil) []
      | .ctor ``List.cons [h,t] =>
        if let some y := project h then map slow n false t (y::acc) else slow ()
      | _ => .stuck

def take (slow : Unit → Action) : Nat → Bool → Closure → Args → Action
  | 0,_,_,acc => .eval (Stream.wrap acc .nil) []
  | n+1,initial,xs,acc =>
    view xs initial slow fun
      | .ctor ``List.nil [] => .eval (Stream.wrap acc .nil) []
      | .ctor ``List.cons [h,t] => take slow n false t (h::acc)
      | _ => .stuck


def start (ctx : Context) (op : Loop) (slow : Args → Action) (args : Args) : Action :=
  match op,args with
  | .map,[_,_,f,xs] =>
    if first f && check ctx then map (fun _ => slow args) 10000000 true xs []
    else slow args
  | .take,[_,n,xs] => forceNat ctx n fun k =>
    if k.val ≤ 64 && k.fits ctx.maxBytes then take (fun _ => slow args) k.val true xs []
    else slow args
  | _,_ => slow args

end Lean.Kernel.Nbe.Machine.Materialize
