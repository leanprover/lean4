/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from leanprover/con-leche. See README.md for the source revision.
-/
module

@[expose] public section

/-! The fragment of the declaration format used by `IsModel`. -/

namespace Lean.Semantics

inductive Level where
  | zero
  | succ (u : Level)
  | max (u v : Level)
  | imax (u v : Level)
  | param (n : Name)

namespace Level

def eval (φ : Name → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval φ l + 1
  | .max l r => Max.max (eval φ l) (eval φ r)
  | .imax l r => if eval φ r = 0 then 0 else Max.max (eval φ l) (eval φ r)
  | .param n => φ n

end Level

inductive Literal where
  | natVal (n : Nat)
  | strVal (s : String)
  | byteArrayVal (b : ByteArray)

inductive Expr where
  | bvar (i : Nat)
  | fvar (idx : Nat) (type : Expr)
  | sort (u : Level)
  | const (n : Name) (us : List Level)
  | app (f a : Expr)
  | lam (type body : Expr)
  | forallE (type body : Expr)
  | letE (type value body : Expr)
  | lit (l : Literal)
  | proj (structName : Name) (idx : Nat) (e : Expr)
  deriving Inhabited

structure ConstantVal where
  name : Name
  levelParams : List Name
  type : Expr

structure RecRule where
  ctor : Name
  nfields : Nat
  rhs : Expr

/-- Only definitions and recursors impose equations in addition to type membership.
`majorIdx` is the position of the major premise. `rulePrefix` counts parameters,
motives and minor premises. -/
inductive ConstantInfo where
  | statement (val : ConstantVal)
  | defnInfo (val : ConstantVal) (value : Expr)
  | recInfo (val : ConstantVal) (majorIdx rulePrefix : Nat) (rules : List RecRule)

def ConstantInfo.toConstantVal : ConstantInfo → ConstantVal
  | .statement cv | .defnInfo cv _ | .recInfo cv .. => cv

def ConstantInfo.name (c : ConstantInfo) : Name := c.toConstantVal.name

end Lean.Semantics
