/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic

/-!
`Fin`, `BitVec` and fixed-width words share the underlying natural number.
Signed words use the same bits. Reconstruct the fields only for explicit projections
and eliminators that were not specialized.
-/

public section
namespace Lean.Kernel.VM
open Lean

def scalarFields? (s : Name) (v : Value) : Option (Name × Array Value) := do
  match s, v with
  | ``Int, .int (.ofNat x) => return (``Int.ofNat, #[.nat x])
  | ``Int, .int (.negSucc x) => return (``Int.negSucc, #[.nat x])
  | ``Fin, .nat _ => return (``Fin.mk, #[v, .erased])
  | ``BitVec, .nat _ => return (``BitVec.ofFin, #[v])
  | ``UInt8, .nat _  => return (``UInt8.ofBitVec, #[v])
  | ``UInt16, .nat _ => return (``UInt16.ofBitVec, #[v])
  | ``UInt32, .nat _ => return (``UInt32.ofBitVec, #[v])
  | ``UInt64, .nat _ => return (``UInt64.ofBitVec, #[v])
  | ``Int8, .nat _  => return (``Int8.ofUInt8, #[v])
  | ``Int16, .nat _ => return (``Int16.ofUInt16, #[v])
  | ``Int32, .nat _ => return (``Int32.ofUInt32, #[v])
  | ``Int64, .nat _ => return (``Int64.ofUInt64, #[v])
  | _, _ => none

namespace Scalar

-- Limit temporary bignums, including those computed while folding constants.
@[expose] def maxBits := 1048576

private def overflow := Value.stuck `scalarLimit

@[expose] noncomputable def bounded (x : Nat) : Bool :=
  x < 2^63 || x.log2 < maxBits

-- Compare limb counts before inspecting the high limb of a large result.
def boundedImpl (x : Nat) : Bool := x < (1 <<< maxBits)

@[csimp] theorem bounded_eq : bounded = boundedImpl := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [bounded, boundedImpl, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul]
  have low : 2^63 ≤ 2^maxBits := Nat.pow_le_pow_right (by decide) (by decide)
  by_cases hx : x = 0
  · subst x
    exact ⟨fun _ => Nat.lt_of_lt_of_le (by decide) low, fun _ => Or.inl (by decide)⟩
  rw [Nat.log2_lt hx]
  exact ⟨fun h => h.elim (fun h => Nat.lt_of_lt_of_le h low) id, Or.inr⟩

private def num (x : Nat) : Value :=
  if bounded x then .nat x else overflow

private def integer (x : Int) : Value :=
  if bounded x.natAbs then .int x else overflow

private def powOK (x n : Nat) : Bool :=
  n ≤ maxBits && (x ≤ 1 || (x.log2 + 1) * n ≤ maxBits)

private def identityArg? : Name → Option (Nat × Nat)
  | ``BitVec.cast => some (4, 3)
  | ``Fin.mk | ``BitVec.ofNatLT => some (3, 1)
  | ``Fin.val | ``Fin.toNat | ``BitVec.ofFin | ``BitVec.toFin | ``BitVec.toNat => some (2, 1)
  | ``Int8.ofUInt8 | ``Int16.ofUInt16 | ``Int32.ofUInt32 | ``Int64.ofUInt64
  | ``Int8.toUInt8 | ``Int16.toUInt16 | ``Int32.toUInt32 | ``Int64.toUInt64 => some (1, 0)
  | .str ``UInt8 op | .str ``UInt16 op | .str ``UInt32 op | .str ``UInt64 op =>
    match op with
    | "ofBitVec" | "toBitVec" | "ofFin" | "toFin" | "toNat" => some (1, 0)
    | "ofNatLT" => some (2, 0)
    | _ => none
  | .str ``Int8 op | .str ``Int16 op | .str ``Int32 op | .str ``Int64 op =>
    if op == "ofBitVec" || op == "toBitVec" then some (1, 0) else none
  | _ => none

@[inline] private def unary (f : Nat → Value) : Prim :=
  (.unary fun a => match a with
    | .nat x => f x
    | _ => .stuck `expectedNat)

@[inline] private def binary (f : Nat → Nat → Value) : Prim :=
  (.binary fun x y => match x, y with
    | .nat x, .nat y => f x y
    | _, _ => .stuck `expectedNat)

@[inline] private def operands (f : Nat → Nat → Value) : Prim :=
  (.ternary 6 fun _ a b => match a, b with
    | .nat x, .nat y => f x y
    | _, _ => .stuck `expectedNat)

@[inline] private def ternary (f : Nat → Nat → Nat → Value) : Prim :=
  (.ternary 7 fun a b c => match a, b, c with
    | .nat w, .nat x, .nat y => f w x y
    | _, _, _ => .stuck `expectedNat)

@[inline] private def intUnary (f : Int → Value) : Prim :=
  (.unary fun a => match a with
    | .int x => f x
    | _ => .stuck `expectedInt)

@[inline] private def intBinary (f : Int → Int → Value) : Prim :=
  (.binary fun x y => match x, y with
    | .int x, .int y => f x y
    | _, _ => .stuck `expectedInt)

noncomputable def quotient (x y : Nat) := x / y

def quotientImpl (x y : Nat) :=
  if y = 2 then x >>> 1 else
  if x < y then 0 else
  if x < 2 ^ 63 then x / y else
  let k := y.log2
  if y = 1 <<< k then x >>> k else x / y

@[csimp] theorem quotient_eq : quotient = quotientImpl := by
  funext x y
  unfold quotient quotientImpl
  split
  · subst y; rw [Nat.shiftRight_eq_div_pow]
  split
  · exact Nat.div_eq_of_lt (by assumption)
  split
  · rfl
  · dsimp
    split
    · rename_i h
      rw [Nat.shiftLeft_eq, Nat.one_mul] at h
      rw [Nat.shiftRight_eq_div_pow, ← h]
    · rfl

noncomputable def remainder (x y : Nat) := x % y

def remainderImpl (x y : Nat) : Nat :=
  if y = 2 then x &&& 1 else
  if x < y then x else x % y

@[csimp] theorem remainder_eq : remainder = remainderImpl := by
  funext x y
  unfold remainder remainderImpl
  split
  · subst y; exact (Nat.and_one_is_mod _).symm
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rfl

-- With modulus zero this computes the full power. Otherwise bound the
-- product of the exponent and modulus bit lengths before entering the runtime.
private def powerOK (b e m : Nat) : Bool :=
  if m = 0 then powOK b e else (e.log2 + 1) * (m.log2 + 1) ≤ maxBits

private def power (b e m : Nat) : Value :=
  if powerOK b e m then .nat (Nat.powMod b e m) else overflow

private def addVal : Value → Value → Value
  | .nat x, .nat y => num (x + y)
  | _, _ => .stuck `expectedNat

private def powVal : Value → Value → Value
  | .nat x, .nat y => if powOK x y then .nat (x ^ y) else overflow
  | _, _ => .stuck `expectedNat

private def nat? : Name → Option Prim
  | ``Nat.zero => some (.general 0 0 fun _ => .nat 0)
  | ``Nat.succ => some <| unary fun x => num (x + 1)
  | ``Nat.pred => some <| unary fun x => .nat (x - 1)
  | ``Nat.add => some (.binary addVal)
  | ``Nat.sub => some <| binary fun x y => .nat (x - y)
  | ``Nat.mul => some <| binary fun x y => num (x * y)
  | ``Nat.div => some <| binary fun x y => .nat (quotient x y)
  | ``Nat.mod => some <| binary fun x y => .nat (remainder x y)
  | ``Nat.log2 => some <| unary fun n => .nat n.log2
  | ``Nat.gcd => some <| binary fun x y => .nat (x.gcd y)
  | ``Nat.powMod => some (ternary power)
  | ``Nat.pow => some (.binary powVal)
  | ``Nat.land => some <| binary fun x y => .nat (x &&& y)
  | ``Nat.lor => some <| binary fun x y => .nat (x ||| y)
  | ``Nat.xor => some <| binary fun x y => .nat (x ^^^ y)
  | ``Nat.shiftLeft => some <| binary fun x y =>
    if y ≤ maxBits then num (x <<< y) else overflow
  | ``Nat.shiftRight => some <| binary fun x y => .nat (x >>> y)
  | ``Nat.testBit => some <| binary fun x y => .bool (x.testBit y)
  | ``Nat.beq => some <| binary fun x y => .bool (x == y)
  | ``Nat.ble => some <| binary fun x y => .bool (x ≤ y)
  | ``Nat.decEq | ``instDecidableEqNat => some <| binary fun x y => .dec (x == y)
  | ``Nat.decLt => some <| binary fun x y => .dec (x < y)
  | ``Nat.decLe => some <| binary fun x y => .dec (x ≤ y)
  | _ => none

private def int? : Name → Option Prim
  | ``Int.ofNat => some <| unary fun x => .int x
  | ``Int.negSucc => some <| unary fun x => integer (.negSucc x)
  | ``Int.negOfNat => some <| unary fun x => .int (-(x : Int))
  | ``Int.subNatNat => some <| binary fun x y => .int (Int.subNatNat x y)
  | ``Int.neg => some <| intUnary fun x => .int (-x)
  | ``Int.natAbs => some <| intUnary fun x => .nat x.natAbs
  | ``Int.toNat => some <| intUnary fun x => .nat x.toNat
  | ``Int.add => some <| intBinary fun x y => integer (x + y)
  | ``Int.sub => some <| intBinary fun x y => integer (x - y)
  | ``Int.mul => some <| intBinary fun x y => integer (x * y)
  | ``Int.ediv => some <| intBinary fun x y => .int (x / y)
  | ``Int.emod => some <| intBinary fun x y => .int (x % y)
  | ``Int.tdiv => some <| intBinary fun x y => .int (x.tdiv y)
  | ``Int.tmod => some <| intBinary fun x y => .int (x.tmod y)
  | ``Int.pow => some (.binary fun x y => match x, y with
    | .int x, .nat n => if powOK x.natAbs n then .int (x ^ n) else overflow
    | _, _ => .stuck `Int.pow)
  | ``Int.decEq => some <| intBinary fun x y => .dec (x == y)
  | ``Int.decLt => some <| intBinary fun x y => .dec (x < y)
  | ``Int.decLe => some <| intBinary fun x y => .dec (x ≤ y)
  | _ => none

-- A zero modulus leaves the unreduced sum or product in Nat. Reject it
-- before arithmetic to preserve the bound on scalar results.
@[inline] private def finite (f : Nat → Nat → Nat → Nat) : Prim :=
  ternary fun n x y => if n = 0 then .stuck `Fin else .nat (f n x y % n)

private def fin? : Name → Option Prim
  | ``Fin.succ => some (.binary fun _ x => match x with
    | .nat x => num (x + 1)
    | _ => .stuck `Fin.succ)
  | ``Fin.ofNat | ``Fin.Internal.ofNat => some (.ternary 5 fun a _ b => match a, b with
    | .nat n, .nat x => .nat (x % n)
    | _, _ => .stuck `Fin.ofNat)
  | ``Fin.add => some <| finite fun _ x y => x + y
  | ``Fin.sub => some <| finite fun n x y => n - y + x
  | ``Fin.mul => some <| finite fun _ x y => x * y
  | ``Fin.div => some <| operands fun x y => .nat (x / y)
  | ``Fin.mod | ``Fin.modn => some <| operands fun x y => .nat (x % y)
  | ``Fin.decLt => some <| operands fun x y => .dec (x < y)
  | ``Fin.decLe => some <| operands fun x y => .dec (x ≤ y)
  | ``instDecidableEqFin => some <| operands fun x y => .dec (x == y)
  | _ => none

private def bits (w x : Nat) : Value :=
  if w ≤ maxBits then .nat (x % (1 <<< w)) else overflow

private def signed (w x : Nat) : Int :=
  let m := 1 <<< w
  if 2*x < m then x else (x : Int) - m

inductive Comparison where
  | unsigned
  | integer
  | signed (width : Nat)

def Comparison.prim : Comparison → Prim
  | .unsigned => binary fun x y => .ordering (compare x y)
  | .integer => intBinary fun x y => .ordering (compare x y)
  | .signed w => binary fun x y => .ordering (compare (Scalar.signed w x) (Scalar.signed w y))

def compare? (inst : Expr) : Option Comparison :=
  match inst with
  | .const ``instOrdNat _ | .app (.const ``instOrdFin _) _ | .app (.const ``instOrdBitVec _) _
  | .const ``UInt8.instOrd _ | .const ``UInt16.instOrd _ | .const ``UInt32.instOrd _
  | .const ``UInt64.instOrd _ => some .unsigned
  | .const ``instOrdInt _ => some .integer
  | .const ``Int8.instOrd _ => some (.signed 8)
  | .const ``Int16.instOrd _ => some (.signed 16)
  | .const ``Int32.instOrd _ => some (.signed 32)
  | .const ``Int64.instOrd _ => some (.signed 64)
  | _ => none

private def fromInt (w : Nat) (x : Int) : Value :=
  if w ≤ maxBits then .nat (BitVec.ofInt w x).toNat else overflow

private def bvUnary (f : Nat → Nat → Value) : Prim :=
  binary fun w x => if w ≤ maxBits then f w x else overflow

private def bvBinary (f : Nat → Nat → Nat → Value) : Prim :=
  ternary fun w x y => if w ≤ maxBits then f w x y else overflow

private def asBool? : Value → Option Bool
  | .ctor ``Bool.true .. => some true
  | .ctor ``Bool.false .. => some false
  | _ => none

-- Use the sign bit and modular negation even when the payload's bound
-- is supplied by an opaque proof.
private def signBit (w x : Nat) : Bool := w != 0 && x.testBit (w-1)

private def negateIf (w : Nat) (neg : Bool) (x : Nat) : Nat :=
  if neg then ((1 <<< w) - x) % (1 <<< w) else x

private def signedDiv (rem : Bool) (w x y : Nat) : Value :=
  let a := signBit w x
  let b := signBit w y
  let u := negateIf w a x
  let v := negateIf w b y
  let q := if rem then u % v else u / v
  .nat (negateIf w (if rem then a else a != b) q)

private def bv? : Name → Option Prim
  | ``BitVec.cons => some (.ternary 7 fun a b c =>
    match a, asBool? b, c with
    | .nat w, some b, .nat x =>
      if w ≥ maxBits then overflow else .nat (if b then (1 <<< w) ||| x else x)
    | _, _, _ => .stuck `BitVec.cons)
  | ``BitVec.ofNat => some (binary bits)
  | ``BitVec.ofInt => some (.binary fun x y => match x, y with
    | .nat w, .int x => fromInt w x
    | _, _ => .stuck `BitVec.ofInt)
  | ``BitVec.toInt => some <| bvUnary fun w x => .int (signed w x)
  | ``BitVec.msb => some <| binary fun w x => .bool (signBit w x)
  | ``BitVec.getLsb | ``BitVec.getLsbD => some <| operands fun x i => .bool (x.testBit i)
  | ``BitVec.getMsb => some <| ternary fun w x i => .bool (x.testBit (w-1-i))
  | ``BitVec.getMsbD =>
    some <| ternary fun w x i => .bool (i < w && x.testBit (w-1-i))
  | ``BitVec.add => some <| bvBinary fun w x y => bits w (x + y)
  | ``BitVec.sub => some <| bvBinary fun w x y => bits w ((1 <<< w) - y + x)
  | ``BitVec.mul => some <| bvBinary fun w x y => bits w (x * y)
  | ``BitVec.neg => some <| bvUnary fun w x => bits w ((1 <<< w) - x)
  | ``BitVec.udiv => some <| operands fun x y => .nat (x / y)
  | ``BitVec.umod => some <| operands fun x y => .nat (x % y)
  | ``BitVec.sdiv => some <| bvBinary (signedDiv false)
  | ``BitVec.srem => some <| bvBinary (signedDiv true)
  | ``BitVec.and => some <| operands fun x y => .nat (x &&& y)
  | ``BitVec.or => some <| operands fun x y => .nat (x ||| y)
  | ``BitVec.xor => some <| operands fun x y => .nat (x ^^^ y)
  | ``BitVec.not => some <| bvUnary fun w x => .nat (((1 <<< w) - 1) ^^^ x)
  | ``BitVec.shiftLeft => some <| bvBinary fun w x i =>
    if i > maxBits then overflow else if i ≥ w then .nat 0 else bits w (x <<< i)
  | ``BitVec.ushiftRight => some <| operands fun x i => .nat (x >>> i)
  | ``BitVec.sshiftRight => some <| bvBinary fun w x i => fromInt w (signed w x >>> i)
  | ``BitVec.decEq | ``instDecidableEqBitVec => some <| operands fun x y => .dec (x == y)
  | ``BitVec.ult => some <| operands fun x y => .bool (x < y)
  | ``BitVec.ule => some <| operands fun x y => .bool (x ≤ y)
  | ``BitVec.slt => some <| bvBinary fun w x y => .bool (signed w x < signed w y)
  | ``BitVec.sle => some <| bvBinary fun w x y => .bool (signed w x ≤ signed w y)
  | ``BitVec.setWidth | ``BitVec.zeroExtend | ``BitVec.truncate =>
    some <| ternary fun w k x => if w ≤ k then .nat x else bits k x
  | ``BitVec.signExtend => some <| bvBinary fun w v x => fromInt v (signed w x)
  | ``BitVec.extractLsb' => some (.general 4 14 fun a => match a[1]!, a[2]!, a[3]! with
    | .nat i, .nat len, .nat x => bits len (x >>> i)
    | _, _, _ => .stuck `BitVec.extractLsb')
  | ``BitVec.append => some (.general 4 14 fun a => match a[1]!, a[2]!, a[3]! with
    | .nat m, .nat x, .nat y => if m ≤ maxBits then num ((x <<< m) ||| y) else overflow
    | _, _, _ => .stuck `BitVec.append)
  | _ => none

-- Word shifts reduce the amount modulo the width. BitVec shifts do not.
private def word? (w : Nat) (isSigned : Bool) (op : String) : Option Prim :=
  let m := 1 <<< w
  let val (x : Nat) : Int := if isSigned then signed w x else x
  -- For signed shifts, smod by the width negates negative inputs first.
  let count (y : Nat) := if isSigned && y ≥ m && signBit w y then 0 else y % w
  match op with
  | "ofInt" => some (intUnary (fromInt w))
  | "ofNat" => some (unary (bits w))
  | "neg" => some <| unary fun x => .nat ((m - x) % m)
  | "add" => some <| binary fun x y => .nat ((x + y) % m)
  | "sub" => some <| binary fun x y => .nat ((m - y + x) % m)
  | "mul" => some <| binary fun x y => .nat ((x * y) % m)
  | "div" => some <| binary fun x y =>
    if isSigned then signedDiv false w x y else .nat (x / y)
  | "mod" => some <| binary fun x y =>
    if isSigned then signedDiv true w x y else .nat (x % y)
  | "decEq" => some <| binary fun x y => .dec (x == y)
  | "decLt" => some <| if isSigned then binary fun x y => .dec (val x < val y)
    else binary fun x y => .dec (x < y)
  | "decLe" => some <| if isSigned then binary fun x y => .dec (val x ≤ val y)
    else binary fun x y => .dec (x ≤ y)
  | "land" => some <| binary fun x y => .nat (x &&& y)
  | "lor" => some <| binary fun x y => .nat (x ||| y)
  | "xor" => some <| binary fun x y => .nat (x ^^^ y)
  | "complement" => some <| unary fun x => .nat ((m - 1) ^^^ x)
  | "shiftLeft" => some <| binary fun x y => .nat ((x <<< count y) % m)
  | "shiftRight" => some <| binary fun x y =>
    if isSigned then fromInt w (val x >>> count y) else .nat (x >>> (y % w))
  | _ => match isSigned, op with
    | false, "modn" => some <| binary fun x y => .nat (x % y)
    | true, "toInt" => some <| unary fun x => .int (val x)
    | true, "toNatClampNeg" => some <| unary fun x => .nat (val x).toNat
    | true, "abs" => some <| unary fun x => .nat (negateIf w (signBit w x) x)
    | _, _ => none

end Scalar
open Scalar

def scalar? (n : Name) : Option Prim :=
  if let some (arity, i) := identityArg? n then
    some (.general arity (1 <<< i) fun a => a[i]!)
  else match n with
  | ``Bool.not => some (.unary fun a => match asBool? a with
    | some b => .bool (!b)
    | none => .stuck n)
  | ``Bool.decEq | ``instDecidableEqBool | ``Bool.beq => some (.binary fun x y =>
    match asBool? x, asBool? y with
    | some a, some b => if n == ``Bool.beq then .bool (a == b) else .dec (a == b)
    | _, _ => .stuck n)
  | ``instDecidableEqNat | .str ``Nat _ => nat? n
  | .str ``Int _ => int? n
  | ``instDecidableEqFin | ``Fin.Internal.ofNat | .str ``Fin _ => fin? n
  | ``instDecidableEqBitVec | .str ``BitVec _ => bv? n
  | .str ``UInt8 op => word? 8 false op
  | .str ``UInt16 op => word? 16 false op
  | .str ``UInt32 op => word? 32 false op
  | .str ``UInt64 op => word? 64 false op
  | .str ``Int8 op => word? 8 true op
  | .str ``Int16 op => word? 16 true op
  | .str ``Int32 op => word? 32 true op
  | .str ``Int64 op => word? 64 true op
  | _ => none

end Lean.Kernel.VM
