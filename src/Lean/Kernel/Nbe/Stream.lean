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
import all Lean.Kernel.Nbe.Span
import all Lean.Kernel.Nbe.PrefixFold

/-!
Derive a loop for a guarded recursion on a list. We check the empty
case and one transition, both on entry and on the recursive call. The
transition tests a byte against a bound or a character against a delimiter.
If it fails, run the original definition on the original arguments.
-/

namespace Lean.Kernel.Nbe.Machine.Stream
open Derive
open Character (ground)

inductive Op where
  | bytes | decode | chars | copy | count | pairs
  deriving DecidableEq, BEq

def Op.test : Op → Bool
  | .bytes | .chars => true
  | _ => false

def Op.byte : Op → Bool
  | .bytes | .decode => true
  | _ => false

structure Plan where
  op : Op
  limit : Nat
  result : Bool

def start (s : Name) (op : Op) : Pattern :=
  if op = .count then .app (.app (.const s 0) (.hole 2)) (.hole 4)
  else .app (.const s 0) (.hole 4)

def rename (op : Op) : Nat → Pattern
  | 6 => .hole 4
  | 7 => if op = .count then .hole 2 else .stuck
  | _ => .stuck

def update : Nat → Pattern
  | 4 => .hole 6
  | 2 => .hole 7
  | i => .hole i

def empty (op : Op) : Case :=
  if op = .count then Loop.nilInput :: Loop.zeroCase else [Loop.nilInput]

def stepCase (op : Op) : Case :=
  match op with
  | .count => Loop.consInput :: Loop.succCase
  | .pairs => [Loop.consInput,⟨.call 5 [],``Prod.mk,[.hole 0,.hole 1]⟩]
  | .bytes | .decode => [⟨.call 4 [],``List.cons,[Character.ByteLiteral.byte 0,.hole 6]⟩]
  | _ => [Loop.consInput]

def field (op : Op) : Pattern := Character.bits (.hole (if op = .pairs then 0 else 5))

def guardCase (op : Op) (l r : Pattern) : Assumption :=
  if op.byte then ⟨.op ``Nat.ble [l,r],``Bool.true,[]⟩
  else ⟨.op ``Nat.beq [l,r],``Bool.false,[]⟩

def outputByte : Pattern :=
  .app (.const ``Char.ofNat 0) (.app (.const ``UInt8.toNat 0) (Character.ByteLiteral.byte 0))

def expected (ctx : Context) (op : Op) (tail : Pattern) (h : Head) : Bool :=
  if op.test then decide (h = .jump tail) else
  match h with
  | .ctor ``List.cons [x,t] =>
    decide (t = tail) &&
    if op = .pairs then
      x.bounded 0 && decide (run ctx.env ctx.maxBytes [] x = some (.ctor ``Prod.mk [.hole 0,.hole 1]))
    else if op = .decode then decide (x = outputByte)
    else decide (x = .hole 5)
  | _ => false

def validLeft (ctx : Context) (op : Op) (p : Pattern) : Bool :=
  if op.byte then
    match run ctx.env ctx.maxBytes [] p with
    | some (.op ``Nat.succ [v]) => ByteData.byte ctx v 2
    | _ => false
  else decide (run ctx.env ctx.maxBytes [] p = some (.jump (field op)))

def checkEmpty (ctx : Context) (plan : Plan) (p : Pattern) : Bool :=
  let v := run ctx.env ctx.maxBytes (empty plan.op) p
  if plan.op.test then decide (v = some (.ctor (DecideList.boolName plan.result) []))
  else decide (v = some (.ctor ``List.nil []) ∨ v = some (.call 4 []))

def step (ctx : Context) (plan : Plan) (p tail : Pattern) : Bool := Id.run do
  let op := plan.op
  let eval := run ctx.env ctx.maxBytes
  let some (.test _ [l,r]) := eval (stepCase op) p | return false
  unless validLeft ctx op l && ground ctx r == some plan.limit do return false
  let some h := eval (guardCase op l r :: stepCase op) p | return false
  return expected ctx op tail h && checkEmpty ctx plan p

def check (ctx : Context) (s : Name) (plan : Plan) (p : Pattern) : Bool :=
  let tail := (p.replace (rename plan.op)).replace update
  (p.replace (rename plan.op)).bounded 0 &&
  step ctx plan (start s plan.op) tail && step ctx plan (p.replace (rename plan.op)) tail &&
  decide (run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields) &&
  Character.fieldsOK ctx && Character.checkOfNat ctx &&
  ByteData.byte ctx (.app (.const ``UInt8.toNat 0) (Character.ByteLiteral.byte 0)) 2

def detect (ctx : Context) (s : Name) (op : Op) : Option (Plan × Pattern) := do
  let p := start s op
  let eval := run ctx.env ctx.maxBytes
  let some (.test _ [l,r]) := eval (stepCase op) p | none
  let limit ← ground ctx r
  let tail ← match eval (guardCase op l r :: stepCase op) p with
    | some (.ctor ``List.cons [_,t]) | some (.jump t) => some t
    | _ => none
  let result := decide (eval (empty op) p = some (.ctor ``Bool.true []))
  return (⟨op,limit,result⟩,tail)

def kind? : Expr → Option Op
  | .forallE _ (.app (.const ``List _) t) b _ =>
    if t.isConstOf ``Char then some (if b.isConstOf ``Bool then .chars else .copy)
    else if t.isConstOf ``UInt8 then some (if b.isConstOf ``Bool then .bytes else .decode)
    else if t.isAppOfArity ``Prod 2 && t.appFn!.appArg!.isConstOf ``Char then some .pairs
    else none
  | .forallE _ (.const ``Nat _) (.forallE _ (.app (.const ``List _) (.const ``Char _)) _ _) _ => some .count
  | _ => none

def compile? (ctx : Context) (s : Name) (u : Nat) : Option Plan := do
  guard (u == 0)
  let .defnInfo d ← ctx.env.find? s | none
  let op ← kind? d.type
  let (plan,p) ← detect ctx s op
  guard (check ctx s plan p)
  return plan


def mkCharacter (n : Nat) : Closure :=
  let f := Closure.record ``Fin.mk [.known (.lit n),Builtin.dead]
  let b := Closure.record ``BitVec.ofFin [f]
  .record ``Char.mk [.record ``UInt32.ofBitVec [b],Builtin.dead]

-- Decoding a byte into a character allocates four nested structures.
def characters : Array Closure := Array.ofFn fun i : Fin 256 => mkCharacter i.val

def character (n : Nat) : Closure :=
  if h : n < 256 then characters[n]'(by simpa [characters] using h) else mkCharacter n

def test (ctx : Context) (plan : Plan) (x : Closure) (slow : Unit → Action)
    (next : Closure → Action) : Action :=
  if plan.op.byte then
    match Character.ByteLiteral.num? x with
    | some n =>
      let v := n % 256
      if v < plan.limit then next (character v) else slow ()
    | none => slow ()
  else if plan.op = .pairs then
    .force x fun
      | .ctor ``Prod.mk [a,b] => Character.read ctx a fun n =>
        if n.val == plan.limit then slow () else next (.record ``Prod.mk [a,b])
      | _ => .stuck
  else Character.read ctx x fun n =>
    if n.val == plan.limit then slow () else next x

def wrap (rev : Args) (xs : Closure) := rev.foldl (fun t x => .cell x t) xs

def last (plan : Plan) : Closure :=
  if plan.op.test then .record (DecideList.boolName plan.result) [] else .nil

def loop (ctx : Context) (plan : Plan) (slow : Unit → Action) :
    Nat → Nat → Closure → Args → Action
  | 0,_,_,_ => .stuck
  | fuel+1,n,xs,acc =>
    if fuel % 64 == 0 then .delay .nil fun _ => loop ctx plan slow fuel n xs acc else
    Character.readList xs fun
      | .ctor ``List.nil [] =>
        if n == 0 then .eval (wrap acc (last plan)) [] else slow ()
      | .ctor ``List.cons [x,t] =>
        if plan.op = .count && n == 0 then slow () else
        test ctx plan x slow fun y =>
          loop ctx plan slow fuel (n-1) t (if plan.op.test then acc else y::acc)
      | _ => .stuck

def apply (ctx : Context) (plan : Plan) (slow : Args → Action) (args : Args) : Action :=
  if plan.op = .count then
    match args with
    | [n,xs] => forceNat ctx n fun k =>
      if numBytes k.val ≤ ctx.maxBytes then loop ctx plan (fun _ => slow args) 10000000 k.val xs []
      else slow args
    | _ => slow args
  else
    match args with
    | [xs] => loop ctx plan (fun _ => slow args) 10000000 0 xs []
    | _ => slow args

namespace Index

def entry (s : Name) : Pattern := .app (.app (.const s 0) (.hole 2)) (.hole 4)

def body (f : Pattern) : Pattern := f.replace (Stream.rename .copy)

def branch (a b : Pattern) (v : Bool) : Case :=
  [⟨.op ``Nat.beq [a,b],DecideList.boolName v,[]⟩]

def step (ctx : Context) (limit : Nat) (p f : Pattern) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes
  let some (.ctor ``List.cons [x,.app g u]) := eval [Loop.consInput] p | return false
  let some (.test ``Nat.beq [a,b]) := eval [] u | return false
  return x.bounded 0 && u.bounded 0 && decide (g = f.replace Stream.update) &&
    decide (eval [] x = some (.ctor ``Prod.mk [.hole 5,.hole 2])) &&
    decide (eval [] a = some (.jump (Character.bits (.hole 5)))) &&
    decide (ground ctx b = some limit) &&
    decide (eval (branch a b true) u = some (.inc (.hole 2))) &&
    decide (eval (branch a b false) u = some (.call 2 [])) &&
    decide (eval [Loop.nilInput] p = some (.ctor ``List.nil []))

def check (ctx : Context) (s : Name) (limit : Nat) (f : Pattern) : Bool :=
  f.bounded 0 && step ctx limit (entry s) f && step ctx limit (.app f (.hole 2)) f &&
  decide (run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields) && Character.fieldsOK ctx

def compile? (ctx : Context) (s : Name) (u : Nat) : Option Nat := do
  guard (u == 0)
  let .defnInfo d ← ctx.env.find? s | none
  guard (kind? d.type == some .count)
  let eval := run ctx.env ctx.maxBytes
  let some (.ctor ``List.cons [_,.app f x]) := eval [Loop.consInput] (entry s) | none
  let some (.test ``Nat.beq [_,b]) := eval [] x | none
  let limit ← ground ctx b
  guard (check ctx s limit (body f))
  return limit

def loop (ctx : Context) (limit : Nat) : Nat → Nat → Closure → Args → Action
  | 0,_,_,_ => .stuck
  | fuel+1,n,xs,acc =>
    if fuel % 64 == 0 then .delay .nil fun _ => loop ctx limit fuel n xs acc else
    Character.readList xs fun
      | .ctor ``List.nil [] => .eval (wrap acc .nil) []
      | .ctor ``List.cons [x,t] => Character.read ctx x fun c =>
        let y := Closure.record ``Prod.mk [x,.known (.lit n)]
        if c.val == limit then
          if numBytes (n+1) ≤ ctx.maxBytes then loop ctx limit fuel (n+1) t (y::acc) else .stuck
        else loop ctx limit fuel n t (y::acc)
      | _ => .stuck

def apply (ctx : Context) (limit : Nat) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [n,xs] => forceNat ctx n fun k => loop ctx limit 10000000 k.val xs []
  | _ => slow args

end Index

def shortcut? (ctx : Context) (s : Name) (u : Nat) : Option Character.Shortcut :=
  match compile? ctx s u with
  | some plan => some (apply ctx plan)
  | none =>
    match PrefixFold.compile? ctx s u with
    | some keys => some (PrefixFold.apply ctx keys)
    | none =>
      if Span.check ctx s u then some (Span.apply ctx)
      else match Index.compile? ctx s u with
      | some limit => some (Index.apply ctx limit)
      | none => Character.compile? ctx s u

end Lean.Kernel.Nbe.Machine.Stream
