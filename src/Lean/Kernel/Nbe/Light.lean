/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Machine

/-!
A short call-by-name evaluation for decisions that might finish before it pays
to compile constants and share arguments. The budget counts machine actions,
including work done forcing arguments. A miss restarts in the full evaluator.
-/

namespace Lean.Kernel.Nbe
open Machine hiding evalBool

namespace Light

inductive Route where
  | whnf | light | full
  deriving BEq

-- Recognize the standard Nat instance too. The numeral alone does not
-- determine which computation an arbitrary OfNat instance performs.
def isSmallNatLit (e : @& Expr) : Bool :=
  match e with
  | .lit (.natVal n) => n < 2^63
  | .const ``Nat.zero [] => true
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat [])) (.lit (.natVal n)))
      (.app (.const ``instOfNatNat []) (.lit (.natVal m))) => n < 2^63 && n == m
  | _ => false

-- Bound the cost of a failed attempt independently of the full evaluator.
def fuel := 256

-- An implication can finish as soon as its premise reduces to false.
-- Leave room for several comparisons, including fixed-width arithmetic.
def budget : Expr → Nat
  | .app _ inst => if inst.isAppOfArity ``forall_prop_decidable 4 then 2048 else fuel
  | _ => fuel

-- Only delegate comparisons to whnf when both operands are already
-- literals. A comparison against a named constant can require full NbE.
def route (e : @& Expr) : Route := Id.run do
  let .app (.app (.const ``Decidable.decide []) _) inst := e | return .full
  if inst.isAppOfArity ``forall_prop_decidable 4 then return .light
  let inst := match inst with
    | .app (.app (.const ``instDecidableNot []) _) d => d
    | i => i
  return match inst with
  | .const ``instDecidableFalse [] => .whnf
  | .app (.app f x) y =>
    if f.isConstOf ``Nat.decLe || f.isConstOf ``Nat.decLt || f.isConstOf ``Nat.decEq ||
        f.isConstOf ``instDecidableEqNat then
      if isSmallNatLit x && isSmallNatLit y then .whnf
      else if x.isAppOfArity ``HPow.hPow 6 || y.isAppOfArity ``HPow.hPow 6 then .full
      else .light
    else if x.isAppOfArity ``OfNat.ofNat 3 && y.isAppOfArity ``OfNat.ofNat 3 then .light
    else .full
  | _ => .full

-- Word conversions use small powers of two for their moduli.
def smallPow : Args → Bool
  | [.mk x _, .mk y _] =>
    match x, y with
    | .app (.app _ (.lit (.natVal 2))) _, .app (.app _ (.lit (.natVal k))) _ =>
      k ≤ 64 && isSmallNatLit x && isSmallNatLit y
    | _, _ => false
  | _ => false

def byte (ctx : Context) (args : Args) (slow : Args → Action) : Action :=
  match args with
  | [.mk (.app (.const ``UInt8.ofNat []) x) ls] =>
    if ByteData.byte ctx (.app (.const ``UInt8.toNat 0) (.app (.const ``UInt8.ofNat 0) (.hole 3))) then
      .force (close x ls) fun
        | .nat n => numeral ctx (n.val % 256)
        | _ => .stuck
    else slow args
  | _ => slow args

-- Traverse a short spine without allocating actions for individual binders.
def enter (ctx : Context) : Nat → Expr → Array Closure → Args → Action
  | 0, e, locals, args => .eval (.mk e locals) args
  | n+1, e, locals, args =>
    match e with
    | .app f x => enter ctx n f locals (close x locals :: args)
    | .lam _ _ b _ =>
      match args with
      | [] => .stuck
      | x :: xs => enter ctx n b (locals.push x) xs
    | .letE _ _ x b _ => enter ctx n b (locals.push (close x locals)) args
    | .mdata _ b => enter ctx n b locals args
    | .const name us =>
      -- Leave transports and potentially large intermediates to the sharing evaluator.
      if name == ``Eq.rec || name == ``Nat.shiftLeft || (name == ``Nat.pow && !smallPow args) then .stuck
      else if name == ``UInt8.toNat && us.isEmpty then
        byte ctx args (ordinaryWith false ctx name us.length)
      else ordinaryWith (name == ``Nat.pow) ctx name us.length args
    | _ => Machine.enter ctx e locals args

def eval (ctx : Context) : Nat → Action → Option (Value × Nat)
  | 0, _ => none
  | fuel+1, a => match a with
    | .done v => some (v, fuel)
    | .eval (.mk e locals) args => eval ctx fuel (enter ctx 16 e locals args)
    | .eval (.nat n) [] => some (.nat n, fuel)
    | .force c k =>
      match eval ctx fuel (.eval c []) with
      | none => none
      | some (v, left) =>
        if _h : left ≤ fuel then eval ctx left (k v) else none
    | _ => none
termination_by fuel _ => fuel

end Light

/-- Try a closed Boolean without sharing, symbolic specialization or compilation. -/
public def evalBoolLight (env : Decls) (e : Expr) (fuel : Nat) (maxBytes := 134217728) : LBool :=
  if !closed e then .undef else
  match Light.eval ⟨env, maxBytes⟩ fuel (.eval (.mk e #[]) []) with
  | some (.ctor ``Bool.true [], _) => .true
  | some (.ctor ``Bool.false [], _) => .false
  | _ => .undef

end Lean.Kernel.Nbe
