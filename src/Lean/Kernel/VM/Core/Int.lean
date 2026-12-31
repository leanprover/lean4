/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Variant
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Primitive
import all Lean.Kernel.VM.Core.Environment
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Core.NatToInt
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.IntegerNeg
import all Lean.Kernel.VM.Refinement.IntegerPower
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Order
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.OrderComparison
import all Lean.Kernel.VM.Refinement.IntegerCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar

/-! Emit integer operations after checking their declarations and the operand representations. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

theorem orderValid (env : Decls) (p : Program) (strict : Bool)
    (ok : Integer.Order.validate (context env) strict) :
    Integer.Order.validate (contextAt env p) strict := by
  exact ok

def order (env : Decls) (strict : Bool)
    (test : Option (PLift (Integer.Order.validate (context env) strict = true))) :
    Option (BinaryRule env (Integer.Order.name strict)) :=
  if let some ⟨ok⟩ := test then
    some ⟨_, _, Integer.orderBuiltin strict, .int, .int, Integer.decision, fun link left right =>
      Integer.codeRelation (test := Integer.Order.answer strict) (fun limit => Integer.Order.sound limit (orderValid env _ strict ok))
        link.bound (implements link) left.demand right.demand⟩
  else none

def equality (env : Decls) (n : Name) : Option (BinaryRule env n) :=
  if ok : Integer.checkEq (context env) n then
    some ⟨``Int.decEq, .binary (Integer.compare (· == ·)), rfl, .int, .int, Integer.decision,
      fun link left right => Integer.codeRelation (test := (· == ·))
        (fun _ ct cu ca cb _ _ => Integer.eq_ok (c := contextAt env _) ok ct cu ca cb)
        link.bound (implements link) left.demand right.demand⟩
  else none

def binaryInt (env : Decls) (n : Name) : Option (BinaryRule env n) :=
  match n with
  | ``Int.decEq => equality env ``Int.decEq
  | ``Int.instDecidableEq => equality env ``Int.instDecidableEq
  | ``Int.pow =>
    if ok : Integer.Power.validate (context env) (.const ``Int.pow []) then
      some ⟨``Int.pow, .binary Integer.Power.eval, rfl, .int, .nat, .int, fun link =>
        Integer.Power.code ok link.bound (implements link)⟩
    else none
  | ``Int.subNatNat =>
    if ok : NatToInt.diff.check (context env) [] NatToInt.args then
      some ⟨``Int.subNatNat, .binary NatToInt.sub, rfl, .nat, .nat, .int, fun link left right =>
        Fusion.code (NatToInt.sub_ok ok) link.bound (implements link) left.demand right.demand⟩
    else none
  | n => do
    let ⟨op, prim⟩ ← Integer.Arithmetic.lookup n
    if ok : Integer.Arithmetic.validate (context env) op (.const n []) then
      return ⟨n, op.run, prim, .int, .int, .int, fun link =>
        Integer.Arithmetic.code ok link.bound (implements link)⟩
    else none

def numeralInstance : Kernel.VM.Spec.Term :=
  .lam (.app (.app (.app (.const ``OfNat.mk 1)
    (.const ``Int 0)) (.var 0)) (.app (.const ``Int.ofNat 0) (.var 0)))

abbrev UnaryCheck (env : Decls) (u : Integer.Unary) :=
  Thunk (Decidable (Integer.Unary.check (context env) u = true))

-- Each certificate depends on the environment and operation, never on its operands.
structure IntRules (env : Decls) where
  numeral : Thunk (Option (PLift (Numerals env ∧
      Definition env ``instOfNat 0 numeralInstance))) := Thunk.mk fun _ => do
    let ⟨std⟩ ← numerals env
    let ⟨inst⟩ ← Definition.checkBody env ``instOfNat 0 numeralInstance
    return ⟨std,inst⟩
  ofNat : UnaryCheck env (.make false) := Thunk.mk fun _ => inferInstance
  negSucc : UnaryCheck env (.make true) := Thunk.mk fun _ => inferInstance
  toNat : UnaryCheck env (.get false) := Thunk.mk fun _ => inferInstance
  natAbs : UnaryCheck env (.get true) := Thunk.mk fun _ => inferInstance
  negative : UnaryCheck env .negative := Thunk.mk fun _ => inferInstance
  negOfNat : Thunk (Decidable (NatToInt.checkNegOfNat (context env) = true)) :=
    Thunk.mk fun _ => inferInstance
  addition : Thunk (Option (PLift
      (Integer.Arithmetic.validate (context env) .add (.const ``Int.add []) = true))) :=
    Thunk.mk fun _ => Integer.Arithmetic.addition (context env)
  add : Thunk (Option (BinaryRule env ``Int.add)) := Thunk.mk fun _ => do
    let ⟨ok⟩ ← addition.get
    return ⟨``Int.add, Integer.Arithmetic.Binary.run .add, rfl, .int, .int, .int, fun link =>
      Integer.Arithmetic.code ok link.bound (implements link)⟩
  sub : Thunk (Option (BinaryRule env ``Int.sub)) := Thunk.mk fun _ => do
    let proof ← Integer.Arithmetic.subtraction (context env) addition.get
    return ⟨``Int.sub, .binary Integer.Arithmetic.subtract, rfl, .int, .int, .int, fun link left right =>
      Fusion.code (input := .int) (second := .int) (f := Integer.Arithmetic.subtract) proof.down
        link.bound (implements link) left.demand right.demand⟩
  mul : Thunk (Option (BinaryRule env ``Int.mul)) := Thunk.mk fun _ => binaryInt env ``Int.mul
  ediv : Thunk (Option (BinaryRule env ``Int.ediv)) := Thunk.mk fun _ => binaryInt env ``Int.ediv
  tdiv : Thunk (Option (BinaryRule env ``Int.tdiv)) := Thunk.mk fun _ => binaryInt env ``Int.tdiv
  tmod : Thunk (Option (BinaryRule env ``Int.tmod)) := Thunk.mk fun _ => binaryInt env ``Int.tmod
  emod : Thunk (Option (BinaryRule env ``Int.emod)) := Thunk.mk fun _ => binaryInt env ``Int.emod
  baseOrder : Thunk (Option (PLift (Integer.Order.standard (context env) = true))) :=
    Thunk.mk fun _ => Integer.Order.baseOrder (context env) addition.get
  le : Thunk (Option (PLift (Integer.Order.validate (context env) false = true))) :=
    Thunk.mk fun _ => Integer.Order.certify (context env) false baseOrder.get
  lt : Thunk (Option (PLift (Integer.Order.validate (context env) true = true))) :=
    Thunk.mk fun _ => Integer.Order.certify (context env) true baseOrder.get
  decLe : Thunk (Option (BinaryRule env ``Int.decLe)) := Thunk.mk fun _ => order env false le.get
  decLt : Thunk (Option (BinaryRule env ``Int.decLt)) := Thunk.mk fun _ => order env true lt.get
  decEq : Thunk (Option (BinaryRule env ``Int.decEq)) := Thunk.mk fun _ => binaryInt env ``Int.decEq
  instDecidableEq : Thunk (Option (BinaryRule env ``Int.instDecidableEq)) := Thunk.mk fun _ => binaryInt env ``Int.instDecidableEq
  pow : Thunk (Option (BinaryRule env ``Int.pow)) := Thunk.mk fun _ => binaryInt env ``Int.pow
  subNatNat : Thunk (Option (BinaryRule env ``Int.subNatNat)) := Thunk.mk fun _ => binaryInt env ``Int.subNatNat

def IntRules.get {env : Decls} (rules : IntRules env) :
    (n : Name) → Option (BinaryRule env n)
  | ``Int.add => rules.add.get
  | ``Int.sub => rules.sub.get
  | ``Int.mul => rules.mul.get
  | ``Int.ediv => rules.ediv.get
  | ``Int.tdiv => rules.tdiv.get
  | ``Int.tmod => rules.tmod.get
  | ``Int.emod => rules.emod.get
  | ``Int.decLe => rules.decLe.get
  | ``Int.decLt => rules.decLt.get
  | ``Int.decEq => rules.decEq.get
  | ``Int.instDecidableEq => rules.instDecidableEq.get
  | ``Int.pow => rules.pow.get
  | ``Int.subNatNat => rules.subNatNat.get
  | _ => none

def IntRules.unary {env : Decls} (rules : IntRules env) :
    (u : Integer.Unary) → Decidable (Integer.Unary.check (context env) u = true)
  | .make false => rules.ofNat.get
  | .make true => rules.negSucc.get
  | .get false => rules.toNat.get
  | .get true => rules.natAbs.get
  | .negative => rules.negative.get

def selectInt {env : Decls} (recur : Lower env) (e : @& Expr)
    (rules : IntRules env := {}) : Option (Emitter env e) :=
  match e with
  | .app (.app (.app (.const ``OfNat.ofNat [.zero]) type) index) (.app (.const ``instOfNat []) a) => do
    let ⟨std,inst⟩ ← rules.numeral.get
    return fun Γ ds => do
      let x ← recur Γ (.app (.const ``Int.ofNat []) a) ds
      if num : x.data? = some .int then
        return .scalar x.decls x.code .int x.grows fun p view h =>
          .expand (Integer.intLiteral (c := contextAt env p) type index a std.proj inst std.ctor)
            (x.data num p view h)
      else none
  | .app (.const ``Int.negOfNat []) a => do
    if let .isTrue ok := rules.negOfNat.get then
      return fun Γ ds => do
        let ⟨ds, x, .data .nat, gx, hx⟩ ← recur Γ a ds | none
        return .call ``Int.negOfNat (.unary NatToInt.neg) rfl #[x] .int ds gx fun p view h link =>
          NatToInt.codeNeg ok link.bound (implements link) ⟨(hx p view h).sound⟩
    else none
  | .app (.const n []) a => do
    if let some op := rules.get n then return fun _ ds => capture recur n a op.second ds
    let u ← Integer.unary? n
    if name : n = u.name then
      if let .isTrue ok := rules.unary u then
        return fun Γ ds => do
          let x ← recur.expect u.dom Γ a ds
          if input : x.data? = some u.dom then
            return .call u.name (.unary u.fn) u.builtin #[x.code] u.cod x.decls x.grows fun p view h link => by
              rw [name]
              exact Integer.unary ok link.bound (implements link) (x.data input p view h)
          else none
      else none
    else none
  | .app (.app (.const n []) a) b => do
    let op ← rules.get n
    return fun _ ds => op.emit recur a b ds
  | .const n [] => do
    if let some op := rules.get n then return fun _ ds => primitive recur n op.first ds
    if let some u := Integer.unary? n then return fun _ ds => primitive recur n u.dom ds
    none
  | _ => none

end Lean.Kernel.VM.Core
