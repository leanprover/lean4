/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from leanprover/con-leche. See README.md for the source revision.
-/
module

public import Semantics.SetTheory
public import Semantics.Iota

@[expose] public section

/-!
`IsModel V model C` requires each constant in `C` to denote an element of
its declared type at every universe instantiation. A definition must denote
its body. A recursor must satisfy its ι equations.
-/

namespace Lean.Semantics

open SetTheory

universe w

abbrev LevelParam := Name

abbrev BVarIdx := Nat

variable {V : Type w} [SetTheory V]

def push (x : V) (ρ : BVarIdx → V) : BVarIdx → V
  | 0 => x
  | i + 1 => ρ i

/-- Component `i` of a right-nested tuple. Component zero stores the constructor tag. -/
noncomputable def field : Nat → V → V
  | 0, p => sfst p
  | i + 1, p => field i (ssnd p)

def Level.assign : List LevelParam → List Nat → LevelParam → Nat
  | p :: ps, v :: vs, n => if p = n then v else Level.assign ps vs n
  | _, _, _ => 0

noncomputable def natLitVal (model : Name → List Nat → V) : Nat → V
  | 0 => model `Nat.zero []
  | n + 1 => app (model `Nat.succ []) (natLitVal model n)

noncomputable def byteLitVal (model : Name → List Nat → V) (b : ByteArray) : V :=
  app (model `ByteArray.mk []) <|
    app (app (model `Array.mk [0]) (model `UInt8 [])) <|
      b.data.toList.foldr
        (init := app (model `List.nil [0]) (model `UInt8 []))
        fun x acc =>
          app (app (app (model `List.cons [0]) (model `UInt8 []))
            (app (model `UInt8.ofNat []) (natLitVal model x.toNat))) acc

noncomputable def strLitVal (model : Name → List Nat → V) (s : String) : V :=
  app (app (model `String.ofByteArray []) (byteLitVal model s.toUTF8)) pt

/-- Interpret an expression in a constant model. `φ` assigns universe parameters,
`σ` assigns free variables and `ρ` assigns de Bruijn indices. -/
noncomputable def Expr.eval (model : Name → List Nat → V) (φ : LevelParam → Nat) (σ : Nat → V) :
    (BVarIdx → V) → Expr → V
  | ρ, .bvar i => ρ i
  | _, .fvar l _ => σ l
  | _, .sort u => univ (Level.eval φ u)
  | _, .const n us => model n (us.map (Level.eval φ))
  | ρ, .app f a => SetTheory.app (Expr.eval model φ σ ρ f) (Expr.eval model φ σ ρ a)
  | ρ, .lam ty body =>
    lamV (Expr.eval model φ σ ρ ty) fun x => Expr.eval model φ σ (push x ρ) body
  | ρ, .forallE ty body =>
    piV (Expr.eval model φ σ ρ ty) fun x => Expr.eval model φ σ (push x ρ) body
  | ρ, .letE _ v body => Expr.eval model φ σ (push (Expr.eval model φ σ ρ v) ρ) body
  | _, .lit (.natVal n) => natLitVal model n
  | _, .lit (.strVal s) => strLitVal model s
  | _, .lit (.byteArrayVal b) => byteLitVal model b
  | ρ, .proj _ i e => field (i + 1) (Expr.eval model φ σ ρ e)

noncomputable def ρ₀ : BVarIdx → V := fun _ => empty

noncomputable def σ₀ : Nat → V := fun _ => empty

/-- Quantify over the telescope, interpreting each domain under the preceding binders. -/
def ForallBinders (V : Type w) [SetTheory V] (model : Name → List Nat → V) (φ : LevelParam → Nat) :
    List Expr → (BVarIdx → V) → ((BVarIdx → V) → Prop) → Prop
  | [], ρ, P => P ρ
  | d :: ds, ρ, P =>
    ∀ x, x ∈ˢ Expr.eval model φ σ₀ ρ d → ForallBinders V model φ ds (push x ρ) P

/-- Both sides of the extracted ι equation have the same denotation.
This condition is vacuous if the rule has no equation. -/
def RuleHolds (V : Type w) [SetTheory V] (model : Name → List Nat → V)
    (φ : LevelParam → Nat) (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule) : Prop :=
  ∀ eqn, iotaEqOf cv mI rP i rl = some eqn →
    ForallBinders V model φ eqn.binders ρ₀ fun ρ =>
      Expr.eval model φ σ₀ ρ eqn.lhs = Expr.eval model φ σ₀ ρ eqn.rhs

def ModelOf {V : Type w} [SetTheory V] (model : Name → List Nat → V) (c : ConstantInfo) : Prop :=
  ∀ vals : List Nat, vals.length = c.toConstantVal.levelParams.length →
    let φ := Level.assign c.toConstantVal.levelParams vals
    model c.name vals ∈ˢ Expr.eval model φ σ₀ ρ₀ c.toConstantVal.type ∧
    match c with
    | .defnInfo _ value => model c.name vals = Expr.eval model φ σ₀ ρ₀ value
    | .recInfo cv mI rP rules => ∀ i rl, rules[i]? = some rl → RuleHolds V model φ cv mI rP i rl
    | .statement _ => True

def IsModel (V : Type w) [SetTheory V] (model : Name → List Nat → V)
    (C : ConstantInfo → Prop) : Prop :=
  ∀ c, C c → ModelOf model c

end Lean.Semantics
