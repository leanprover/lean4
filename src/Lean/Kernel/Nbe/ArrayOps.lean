/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Symbolic
import all Lean.Kernel.Nbe.Derive
import Init.Data.List.Basic

/-!
Validate the list operations in the fields of `Array.mk`. Check the first
and recursive steps separately since the recursive calls can be projections
from a recursor result.
-/

namespace Lean.Kernel.Nbe.ArrayOps
open Machine Derive

inductive Op where
  | set | push | pop | replicate
  deriving DecidableEq

def head (s : Name) : Pattern := .app (.app (.const s 1) (.hole 0)) (.hole 4)

def start : Op → Pattern
  | .set => .app (.app (head ``List.set) (.hole 2)) (.hole 3)
  | .push => .app (head ``List.concat) (.hole 3)
  | .pop => head ``List.dropLast
  | .replicate => .app (.app (.app (.const ``List.replicate 1) (.hole 0)) (.hole 2)) (.hole 3)

def toList (ctx : Context) : Bool :=
  match ctx.env.find? ``Array.mk with
  | some (.ctorInfo info) => info.induct == ``Array &&
    decide (run ctx.env ctx.maxBytes [] (head ``Array.toList) = some (.jump (.proj ``Array 0 (.hole 4))))
  | _ => false

def advance : Op → Case
  | .set => [Loop.consInput, ⟨.call 2 [], ``Nat.succ, [.hole 7]⟩]
  | .push => [Loop.consInput]
  | .pop => [Loop.consInput, ⟨.call 6 [], ``List.cons, [.hole 1,.hole 7]⟩]
  | .replicate => Loop.succCase

def stop : Op → Case
  | .set => [Loop.consInput, ⟨.call 2 [], ``Nat.zero, []⟩]
  | .push => [Loop.nilInput]
  | .pop => [Loop.consInput, ⟨.call 6 [], ``List.nil, []⟩]
  | .replicate => Loop.zeroCase

def nil : Pattern := .app (.const ``List.nil 1) (.hole 0)

def last : Op → Head
  | .set => .ctor ``List.cons [.hole 3, .hole 6]
  | .push => .ctor ``List.cons [.hole 3, nil]
  | .pop | .replicate => .ctor ``List.nil []

def counted (op : Op) := op == .set || op == .replicate

def rename (op : Op) : Nat → Pattern
  | 0 => .hole 0
  | 3 => .hole 3
  | 6 => if op == .replicate then .stuck else .hole 4
  | 7 => if counted op then .hole 2 else .stuck
  | _ => .stuck

def update (op : Op) : Nat → Pattern
  | 0 => .hole 0
  | 3 => .hole 3
  | 4 => .hole 6
  | 2 => if counted op then .hole 7 else .stuck
  | _ => .stuck

def equations (ctx : Context) (op : Op) (p tail : Pattern) : Bool :=
  let x := if op == .replicate then Pattern.hole 3 else .hole 5
  decide (run ctx.env ctx.maxBytes (advance op) p = some (.ctor ``List.cons [x,tail])) &&
  decide (run ctx.env ctx.maxBytes (stop op) p = some (last op)) &&
  decide (op = .pop → run ctx.env ctx.maxBytes [Loop.nilInput] p = some (.ctor ``List.nil []))

def check (ctx : Context) (op : Op) : Bool :=
  match run ctx.env ctx.maxBytes (advance op) (start op) with
  | some (.ctor ``List.cons [_, t]) =>
    let body := t.replace (rename op)
    let tail := body.replace (update op)
    body.bounded 0 && equations ctx op (start op) tail && equations ctx op body tail &&
      decide (op = .push → run ctx.env ctx.maxBytes [] nil = some (.ctor ``List.nil []))
  | _ => false

end Lean.Kernel.Nbe.ArrayOps
