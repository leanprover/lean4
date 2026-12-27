module
import Lean

/-! Regression tests for #17244. Looking up equations for a stuck matcher should leave
unrelated types and subsequent diagnostics alone. -/

open Lean Meta Simp

def checkStuck (f : Expr) : MetaM Unit := withLocalDeclD `b (mkConst ``Bool) fun b => do
  let some e ← withDefault <| unfoldDefinition? (mkApp f b) | throwError "expected definition"
  let ctx ← Simp.Context.mkDefault
  let (.continue _, _) ← SimpM.run ctx {} (mkDefaultMethodsCore #[]) (simpMatchCore e.getAppFn.constName! e)
    | throwError "unexpected rewrite"

-- Computing the type of the ignored argument to WHNF would exhaust the recursion limit.
abbrev T (n : Nat) : Type :=
  Bool.rec (motive := fun _ => Type) Bool String
    (Nat.rec (motive := fun _ => Bool) true (fun _ b => Bool.rec (motive := fun _ => Bool) true false b) n)

axiom value : Unit → T (nat_lit 1500)

def ignoreVal {α : Type} : α → Bool → Nat
  | _, true => 1
  | _, false => 2

def ignoreType : Nat → Type → Bool → Nat
  | 0, _, true => 1
  | _, _, _ => 2

run_meta do
  let x := mkApp (mkConst ``value) (mkConst ``Unit.unit)
  checkStuck (mkApp2 (mkConst ``ignoreVal) (← inferType x) x)
  -- The middle pattern is a wildcard, so the type can be ignored.
  checkStuck (mkApp2 (mkConst ``ignoreType) (mkNatLit 0) (← inferType x))

-- Recognizing a numeral must not evaluate the width of its type.
def slow : Nat → Nat
  | 0 => 7
  | n+1 => slow n

def slowValue := (5 : BitVec (slow 10000))

run_meta do
  let x := (← getConstInfo ``slowValue).value!
  checkStuck (mkApp2 (mkConst ``ignoreVal) (← inferType x) x)

def demand : Nat → Bool → Nat
  | 0, _ => 1
  | _, true => 2
  | _, false => 3

-- Reducing the outer addition during lookup can cache a stuck reduction of its operand.
/--
warning: exponent 257 exceeds the threshold 256, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold
---
warning: shift amount 65537 exceeds the threshold 65536, left shift operation was not evaluated, use `set_option shiftLeft.threshold <num>` to set a new threshold
-/
#guard_msgs in
run_meta do
  for (op, n, kind) in [(``Nat.pow, 257, `unsafe.exponentiation),
                        (``Nat.shiftLeft, 65537, `unsafe.shiftLeft)] do
    let x := mkApp2 (mkConst op) (mkRawNatLit 2) (mkRawNatLit n)
    checkStuck (mkApp (mkConst ``demand) (mkApp2 (mkConst ``Nat.add) x (mkRawNatLit 1)))
    guard !(← Core.getMessageLog).loggedKinds.contains kind
    withReducible <| discard <| whnf x

-- Comparing these discriminants to zero must respect sharing.
def repeated : Nat → Nat → Bool → Nat
  | 0, 0, _ => 1
  | _, 0, _ => 2
  | _, _, true => 3
  | _, _, false => 4

run_meta do
  let mut e := mkRawNatLit 1
  for _ in *...25 do
    e := mkApp2 (mkConst ``Nat.add) e e
  checkStuck (mkApp2 (mkConst ``repeated) e e)
  withLocalDeclD `x (mkConst ``Nat) fun x =>
    checkStuck (mkApp (mkConst ``demand) (mkApp2 (mkConst ``Nat.add) x e))

-- At level zero the two constructors are proofs. The matcher is shared across levels.
universe u
inductive ChoiceAt : Sort u where
  | left | right

abbrev chooseProof (x : ChoiceAt.{u}) (p q : True) : True :=
  match x with
  | .left => p
  | .right => q

set_option backward.dsimp.useDefEqAttr false in
run_meta do
  withLocalDeclD `x (mkConst ``ChoiceAt [0]) fun x => do
    let a := mkApp3 (mkConst ``chooseProof [0]) x (mkConst ``True.intro) (mkConst ``True.intro)
    let some e ← withDefault <| unfoldDefinition? a | throwError "expected definition"
    let ctx ← Simp.Context.mkDefault
    let (.visit _, _) ← SimpM.run ctx {} (mkDefaultMethodsCore #[]) (simpMatchCore e.getAppFn.constName! e)
      | throwError "expected a rewrite by proof irrelevance"

-- A numeral's instance can perform arbitrary computation, even in a type.
section
local instance (priority := high) : OfNat Nat 8 := ⟨slow 10000⟩

example (b : Bool) : ignoreVal (5 : BitVec 8) b = ignoreVal (5 : BitVec 8) b := by
  simp only [ignoreVal.eq_def]

def widthInst (b : Bool) : Nat :=
  match (5 : BitVec 8), b with
  | _, false => 1
  | _, true => 2

example : widthInst false = 1 := widthInst.eq_1

end

-- These instances give the same syntax a different meaning.
def customNat : UInt8 := @OfNat.ofNat UInt8 (nat_lit 5) ⟨0⟩
def customNeg : Int := @Neg.neg Int ⟨fun _ => 0⟩ 5
def customSci : Float := @OfScientific.ofScientific Float ⟨fun _ _ _ => 0⟩ 5 true 0

run_meta do
  for name in [``customNat, ``customNeg, ``customSci] do
    guard (getMatchValueKey? (← getConstInfo name).value!).isNone

-- Literal keys must agree with the match compiler, including wraparound and floating-point rounding.
run_cmd Lean.Elab.Command.liftTermElabM do
  let `([$xs,*]) ← `(["abc", 'a', (5 : Nat), (-5 : Int), (3 : Fin 8), (5 : BitVec 8), 5#8,
      (258 : UInt8), (5 : UInt16), (5 : UInt32), (5 : UInt64),
      (-5 : Int8), (-5 : Int16), (-5 : Int32), (-5 : Int64),
      (5 : Float), (-5 : Float32), (-1.5 : Float), (1.5 : Float32),
      (1e1000000000 : Float), (1e-1000000000 : Float)]) | failure
  let es ← xs.getElems.mapM fun x => Lean.Elab.Term.elabTermAndSynthesize x none
  for e in es ++ #[mkRawNatLit 5, toExpr (ByteArray.mk #[1, 2])] do
    let expected ← normMatchValue (← normLitValue e)
    unless getMatchValueKey? e == some expected do
      throwError "expected key {expected} for {e}"
