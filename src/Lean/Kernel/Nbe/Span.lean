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

/-!
Recognize a recursion that counts a prefix of a list. The predicate takes
the previous element (if any) and the current element.
-/

namespace Lean.Kernel.Nbe.Machine.Span
open Derive

def start (s : Name) : Pattern := .app (.app (.app (.const s 0) (.hole 2)) (.hole 3)) (.hole 4)

def someChar (c : Pattern) : Pattern := .app (.app (.const ``Option.some 1) (.const ``Char 0)) c

def branch (v : Bool) : Case :=
  [Loop.consInput, ⟨.call 2 [.hole 3,.hole 5],DecideList.boolName v,[]⟩]

def rename (i : Nat) : Pattern := .hole (if i == 6 then 4 else if i == 2 then 2 else 0)

def body (f : Pattern) : Pattern := .app (f.replace rename) (.hole 3)

def tail (f : Pattern) : Pattern :=
  (body f).replace fun i =>
    if i == 4 then .hole 6 else if i == 3 then someChar (.hole 5) else .hole i

def step (ctx : Context) (p f : Pattern) : Bool :=
  let eval := run ctx.env ctx.maxBytes
  decide (eval [Loop.nilInput] p = some (.num 0)) &&
    decide (eval (branch false) p = some (.num 0)) && decide (eval (branch true) p = some (.inc (tail f)))

def eligible : Expr → Bool
  | .forallE _ (.forallE ..) (.forallE _ (.app (.const ``Option _) _)
      (.forallE _ (.app (.const ``List _) _) (.const ``Nat _) _) _) _ => true
  | _ => false

def check (ctx : Context) (s : Name) (u : Nat) : Bool := Id.run do
  unless u == 0 do return false
  let some (.defnInfo d) := ctx.env.find? s | return false
  unless eligible d.type do return false
  let eval := run ctx.env ctx.maxBytes
  let some (.inc (.app f _)) := eval (branch true) (start s) | return false
  return step ctx (start s) f && step ctx (body f) f &&
    decide (eval [] Loop.literalCons = some Loop.literalFields)

def next : Expr := .app (.app (.const ``Option.some [.zero]) (.const ``Char [])) (.bvar 0)

def test : Expr := .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)

def loop (ctx : Context) (fn : Closure) : Nat → Nat → Closure → Closure → Action
  | 0,_,_,_ => .stuck
  | n+1,acc,prev,xs => Character.readList xs fun
    | .ctor ``List.nil [] => numeral ctx acc
    | .ctor ``List.cons [c,t] =>
      .force (.mk test #[fn,prev,c]) fun
        | .ctor ``Bool.false [] => numeral ctx acc
        | .ctor ``Bool.true [] => loop ctx fn n (acc+1) (.mk next #[c]) t
        | _ => .stuck
    | _ => .stuck

def apply (ctx : Context) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [fn,prev,xs] => loop ctx fn 10000000 0 prev xs
  | _ => slow args

end Lean.Kernel.Nbe.Machine.Span
