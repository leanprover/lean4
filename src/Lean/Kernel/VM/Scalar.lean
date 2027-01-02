/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
public import Lean.Kernel.VM.Spec
import Init.ByCases
import Init.Data.Int.Bitwise.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Log2
import Init.Omega

/-!
# Pure runtime evaluation of scalar, `Int`, `Fin`, `BitVec`, and fixed-width word primitives

Every evaluator enforces the same `maxBytes`, `maxExponent`, and `maxShift` guards as `Spec.eval`
and matches Lean's `Init` kernel definitions on arbitrary untyped `Nat` / `Int` / `WordKind`
payloads (returning `Value.stuck` on ill-typed runtime tags and `none` when resource or
elaborator thresholds are exceeded).
-/

namespace Lean.Kernel.VM.Scalar

@[expose] public section

def minScalarBytes : Nat := 512

@[inline] def stuckReason (v : Value) : Name :=
  match v with
  | .stuck r => r
  | .erased => `erased
  | _ => `typeMismatch

@[inline] def natOk (limit : Nat) (n : Nat) : Bool :=
  Spec.numBytes n ≤ limit

@[inline] def checkNat? (limit : Nat) (n : Nat) : Option Nat :=
  if natOk limit n then some n else none

@[inline] def checkNatVal (limit : Nat) (n : Nat) : Option Value :=
  if natOk limit n then some (.nat n) else none

@[inline] def checkWordVal (limit : Nat) (k : WordKind) (n : Nat) : Option Value :=
  if natOk limit n then some (.word k n) else none

@[inline] def intOk (limit : Nat) (i : Int) : Bool :=
  match i with
  | .ofNat n => natOk limit n
  | .negSucc n => natOk limit n && natOk limit (n + 1)

@[inline] def checkIntVal (limit : Nat) (i : Int) : Option Value :=
  if intOk limit i then some (.int i) else none

@[inline] def mkDecOrBool (asBool : Bool) (b : Bool) : Value :=
  if asBool then
    Value.ofBool b
  else
    .ctor ``Decidable.intro 0 #[Value.ofBool b, .erased]

@[inline] def thresholdOk (opt : Option Nat) (b : Nat) : Bool :=
  match opt with
  | some m => b ≤ m
  | none => true

def evalPowNat (limit : Nat) (maxExp? : Option Nat) (a b : Nat) : Option Nat :=
  if !thresholdOk maxExp? b || b > 0xffffffff || (a > 1 && Spec.numBytes a * b > limit) then
    none
  else
    let r := if a == 2 && b ≤ 64 then 1 <<< b else a ^ b
    checkNat? limit r

theorem one_shiftLeft_eq_pow2 (w : Nat) : (1 <<< w) = 2 ^ w := by
  simp [Nat.shiftLeft_eq]

theorem evalPowNat_val {limit : Nat} {maxExp? : Option Nat} {a b r : Nat}
    (h : evalPowNat limit maxExp? a b = some r) :
    r = a ^ b ∧ b ≤ 0xffffffff ∧ ¬(a > 1 ∧ Spec.numBytes a * b > limit) ∧
      Spec.numBytes r ≤ limit := by
  unfold evalPowNat at h
  split at h
  · contradiction
  · next hguard =>
    dsimp only at h
    have hval : (if (a == 2 && decide (b ≤ 64)) = true then 1 <<< b else a ^ b) = a ^ b := by
      by_cases hc : (a == 2 && decide (b ≤ 64)) = true
      · simp only [hc, ite_true]
        have ha : a = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
        rw [ha, one_shiftLeft_eq_pow2]
      · simp only [hc, Bool.false_eq_true, ite_false]
    rw [hval] at h
    unfold checkNat? natOk at h
    split at h <;> simp at h
    next hnb =>
      subst h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hguard
      refine ⟨rfl, by omega, ?_, by simpa [decide_eq_true_eq] using hnb⟩
      intro ⟨hgt, hmul⟩
      exact hguard.2 hgt hmul

def evalShiftLeftNat (limit : Nat) (maxShift? : Option Nat) (a b : Nat) : Option Nat :=
  if !thresholdOk maxShift? b || b > 0xffffffff || Spec.numBytes a + b / 8 + 1 > limit then
    none
  else
    checkNat? limit (a <<< b)

theorem evalShiftLeftNat_val {limit : Nat} {maxShift? : Option Nat} {a b r : Nat}
    (h : evalShiftLeftNat limit maxShift? a b = some r) :
    r = a <<< b ∧ b ≤ 0xffffffff ∧ Spec.numBytes a + b / 8 + 1 ≤ limit ∧
      Spec.numBytes r ≤ limit := by
  unfold evalShiftLeftNat at h
  split at h
  · contradiction
  · next hguard =>
    unfold checkNat? natOk at h
    split at h <;> simp at h
    next hnb =>
      subst h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
      exact ⟨rfl, by omega, by omega, by simpa [decide_eq_true_eq] using hnb⟩

/-! ## `Int` evaluation helpers -/

def evalIntUnary (limit : Nat) (op : IntUnaryKind) (a : Int) : Option Value :=
  if !intOk limit a then
    none
  else
    match op with
    | .neg => checkIntVal limit (-a)
    | .natAbs => checkNatVal limit a.natAbs
    | .toNat => checkNatVal limit a.toNat
    | .decNonneg asBool => some (mkDecOrBool asBool (decide (0 ≤ a)))

def evalIntBin (limit : Nat) (op : IntBinKind) (a b : Int) : Option Value :=
  if !intOk limit a || !intOk limit b then
    none
  else
    let r :=
      match op with
      | .add => a + b
      | .sub => a - b
      | .mul => a * b
      | .ediv => Int.ediv a b
      | .emod => Int.emod a b
    let midOk :=
      match op with
      | .add | .sub => natOk limit (a.natAbs + b.natAbs + 1)
      | .mul =>
        natOk limit (a.natAbs * b.natAbs) &&
          natOk limit (a.natAbs + 1) && natOk limit (b.natAbs + 1)
      | .ediv | .emod =>
        natOk limit (a.natAbs + 1) && natOk limit (b.natAbs + 1) &&
          natOk limit (a.natAbs + b.natAbs + 1)
    if midOk then checkIntVal limit r else none

def evalIntCmp (limit : Nat) (rel : CmpRel) (asBool : Bool) (a b : Int) : Option Value :=
  if !intOk limit a || !intOk limit b then
    none
  else
    match rel with
    | .eq => some (mkDecOrBool asBool (a == b))
    | .le =>
      if natOk limit (a.natAbs + b.natAbs + 1) && intOk limit (b - a) then
        some (mkDecOrBool asBool (decide (a ≤ b)))
      else
        none
    | .lt =>
      if natOk limit (a.natAbs + b.natAbs + 2) && intOk limit (a + 1) && intOk limit (b - (a + 1)) then
        some (mkDecOrBool asBool (decide (a < b)))
      else
        none

/-! ## `Fin`, `BitVec`, and fixed-width evaluation helpers -/

def evalFinBin (limit : Nat) (maxShift? : Option Nat) (op : FinBinKind)
    (n a b : Nat) : Option Value :=
  if !natOk limit n || !natOk limit a || !natOk limit b then
    none
  else
    match op with
    | .add => do
      let s ← checkNat? limit (a + b)
      checkWordVal limit .fin (s % n)
    | .sub => do
      let d ← checkNat? limit (n - b)
      let s ← checkNat? limit (d + a)
      checkWordVal limit .fin (s % n)
    | .mul => do
      let m ← checkNat? limit (a * b)
      checkWordVal limit .fin (m % n)
    | .land => do
      let x ← checkNat? limit (a &&& b)
      checkWordVal limit .fin (x % n)
    | .lor => do
      let x ← checkNat? limit (a ||| b)
      checkWordVal limit .fin (x % n)
    | .xor => do
      let x ← checkNat? limit (a ^^^ b)
      checkWordVal limit .fin (x % n)
    | .shiftLeft => do
      let s ← evalShiftLeftNat limit maxShift? a b
      checkWordVal limit .fin (s % n)
    | .shiftRight => do
      let x ← checkNat? limit (a >>> b)
      checkWordVal limit .fin (x % n)

def bvOfNatCore (limit : Nat) (maxExp? : Option Nat) (w i : Nat) : Option Nat := do
  let _ ← checkNat? limit w
  let _ ← checkNat? limit i
  let p ← evalPowNat limit maxExp? 2 w
  checkNat? limit (i % p)

def bvNegCore (limit : Nat) (maxExp? : Option Nat) (w a : Nat) : Option Nat := do
  let _ ← checkNat? limit w
  let _ ← checkNat? limit a
  let p ← evalPowNat limit maxExp? 2 w
  let d ← checkNat? limit (p - a)
  checkNat? limit (d % p)

def bvAddCore (limit : Nat) (maxExp? : Option Nat) (w a b : Nat) : Option Nat := do
  let _ ← checkNat? limit a
  let _ ← checkNat? limit b
  let s ← checkNat? limit (a + b)
  bvOfNatCore limit maxExp? w s

def bvSubCore (limit : Nat) (maxExp? : Option Nat) (w a b : Nat) : Option Nat := do
  let _ ← checkNat? limit w
  let _ ← checkNat? limit a
  let _ ← checkNat? limit b
  let p ← evalPowNat limit maxExp? 2 w
  let d ← checkNat? limit (p - b)
  let s ← checkNat? limit (d + a)
  checkNat? limit (s % p)

def bvCmpCore (limit : Nat) (maxExp? : Option Nat)
    (rel : CmpRel) (asBool : Bool) (w a b : Nat) : Option Value := do
  if !natOk limit w || !natOk limit a || !natOk limit b then
    none
  else
    match rel with
    | .eq =>
      let _ ← evalPowNat limit maxExp? 2 w
      some (mkDecOrBool asBool (a == b))
    | .lt =>
      let _ ← checkNat? limit (a + 1)
      some (mkDecOrBool asBool (decide (a < b)))
    | .le =>
      some (mkDecOrBool asBool (decide (a ≤ b)))

def evalFixedUnary (limit : Nat) (maxExp? : Option Nat)
    (k : FixedKind) (op : FixedUnaryKind) (a : Nat) : Option Value := do
  let w := k.bits
  let wk := k.toWordKind
  if !natOk limit a then
    none
  else
    match op with
    | .neg => return .word wk (← bvNegCore limit maxExp? w a)
    | .complement => do
      let p ← evalPowNat limit maxExp? 2 w
      let ones ← checkNat? limit (p - 1)
      checkWordVal limit wk (ones ^^^ a)

def evalFixedBin (limit : Nat) (maxExp? maxShift? : Option Nat)
    (k : FixedKind) (op : FixedBinKind) (a b : Nat) : Option Value := do
  let w := k.bits
  let wk := k.toWordKind
  if !natOk limit a || !natOk limit b then
    none
  else
    match op with
    | .add => return .word wk (← bvAddCore limit maxExp? w a b)
    | .sub => return .word wk (← bvSubCore limit maxExp? w a b)
    | .mul => do
      let m ← checkNat? limit (a * b)
      return .word wk (← bvOfNatCore limit maxExp? w m)
    | .div =>
      if k.isSigned then none else checkWordVal limit wk (a / b)
    | .mod =>
      if k.isSigned then none else checkWordVal limit wk (a % b)
    | .land => checkWordVal limit wk (a &&& b)
    | .lor => checkWordVal limit wk (a ||| b)
    | .xor => checkWordVal limit wk (a ^^^ b)
    | .shiftLeft =>
      if k.isSigned then
        none
      else
        let _ ← bvOfNatCore limit maxExp? w w
        let sh ← checkNat? limit (b % w)
        let shifted ← evalShiftLeftNat limit maxShift? a sh
        return .word wk (← bvOfNatCore limit maxExp? w shifted)
    | .shiftRight =>
      if k.isSigned then
        none
      else
        let _ ← bvOfNatCore limit maxExp? w w
        let sh ← checkNat? limit (b % w)
        checkWordVal limit wk (a >>> sh)

def evalFixedCast (limit : Nat) (maxExp? : Option Nat)
    (src dst : FixedKind) (a : Nat) : Option Value := do
  if !natOk limit a || src.isSigned || dst.isSigned || src == dst then
    none
  else if src.bits ≤ dst.bits then
    let _ ← evalPowNat limit maxExp? 2 dst.bits
    checkWordVal limit dst.toWordKind a
  else
    return .word dst.toWordKind (← bvOfNatCore limit maxExp? dst.bits a)

/-! ## Top-level `evalScalarOp` dispatcher -/

def evalScalarOp (limit : Nat) (maxExp? maxShift? : Option Nat)
    (op : ScalarOp) (args : Array Value) : Option Value :=
  if limit < minScalarBytes then
    none
  else
    match op with
    | .natLog2 =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .nat n => if natOk limit n then checkNatVal limit n.log2 else none
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .intNegOfNat =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .nat 0 => checkIntVal limit (.ofNat 0)
        | .nat (m + 1) => if natOk limit (m + 1) then checkIntVal limit (.negSucc m) else none
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .intSubNatNat =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .nat m, .nat n =>
          if natOk limit m && natOk limit n then checkIntVal limit (Int.subNatNat m n) else none
        | .nat _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .intUnary uop =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .int a => evalIntUnary limit uop a
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .intBin bop =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .int a, .int b => evalIntBin limit bop a b
        | .int _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .intCmp rel asBool =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .int a, .int b => evalIntCmp limit rel asBool a b
        | .int _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .finOfNat =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .nat n, .nat a =>
          if natOk limit n && natOk limit a then checkWordVal limit .fin (a % n) else none
        | .nat _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .finToNat =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word .fin a => some (.nat a)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .finSucc =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word .fin a => if natOk limit a then checkWordVal limit .fin (a + 1) else none
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .finBin bop =>
      if h : args.size == 3 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1, args[2]'h2 with
        | .nat n, .word .fin a, .word .fin b => evalFinBin limit maxShift? bop n a b
        | .nat _, .word .fin _, v => some (.stuck (stuckReason v))
        | .nat _, v, _ => some (.stuck (stuckReason v))
        | v, _, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .finDirectBin bop =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .word .fin a, .word .fin b =>
          if natOk limit a && natOk limit b then
            match bop with
            | .div => checkWordVal limit .fin (a / b)
            | .mod => checkWordVal limit .fin (a % b)
          else none
        | .word .fin _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .finModn =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .word .fin a, .nat m =>
          if natOk limit a && natOk limit m then checkWordVal limit .fin (a % m) else none
        | .word .fin _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .finCmp rel asBool =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .word .fin a, .word .fin b =>
          if natOk limit a && natOk limit b && natOk limit (a + 1) then
            let ok := match rel with | .eq => a == b | .lt => decide (a < b) | .le => decide (a ≤ b)
            some (mkDecOrBool asBool ok)
          else none
        | .word .fin _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvOfNat =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .nat w, .nat i => return .word .bitvec (← bvOfNatCore limit maxExp? w i)
        | .nat _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvOfNatLT =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .nat i => some (.word .bitvec i)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvToNat =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word .bitvec a => some (.nat a)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvToFin =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word .bitvec a => some (.word .fin a)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvUnary uop =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .nat w, .word .bitvec a =>
          if !natOk limit w || !natOk limit a then
            none
          else
            match uop with
            | .neg => return .word .bitvec (← bvNegCore limit maxExp? w a)
            | .not => do
              let p ← evalPowNat limit maxExp? 2 w
              let ones ← checkNat? limit (p - 1)
              checkWordVal limit .bitvec (ones ^^^ a)
        | .nat _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvBin bop =>
      if h : args.size == 3 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1, args[2]'h2 with
        | .nat w, .word .bitvec a, .word .bitvec b =>
          if !natOk limit w || !natOk limit a || !natOk limit b then
            none
          else
            match bop with
            | .add => return .word .bitvec (← bvAddCore limit maxExp? w a b)
            | .sub => return .word .bitvec (← bvSubCore limit maxExp? w a b)
            | .mul => do
              let m ← checkNat? limit (a * b)
              return .word .bitvec (← bvOfNatCore limit maxExp? w m)
        | .nat _, .word .bitvec _, v => some (.stuck (stuckReason v))
        | .nat _, v, _ => some (.stuck (stuckReason v))
        | v, _, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvDirectBin bop =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .word .bitvec a, .word .bitvec b =>
          if !natOk limit a || !natOk limit b then
            none
          else
            match bop with
            | .udiv => checkWordVal limit .bitvec (a / b)
            | .umod => checkWordVal limit .bitvec (a % b)
            | .and => checkWordVal limit .bitvec (a &&& b)
            | .or => checkWordVal limit .bitvec (a ||| b)
            | .xor => checkWordVal limit .bitvec (a ^^^ b)
        | .word .bitvec _, v => some (.stuck (stuckReason v))
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvShift sop =>
      if h : args.size == 3 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
        match sop with
        | .shl =>
          match args[0]'h0, args[1]'h1, args[2]'h2 with
          | .nat w, .word .bitvec a, .nat s => do
            if !natOk limit w || !natOk limit a || !natOk limit s then none
            else
              let sh ← evalShiftLeftNat limit maxShift? a s
              return .word .bitvec (← bvOfNatCore limit maxExp? w sh)
          | .nat _, .word .bitvec _, v => some (.stuck (stuckReason v))
          | .nat _, v, _ => some (.stuck (stuckReason v))
          | v, _, _ => some (.stuck (stuckReason v))
        | .ushr =>
          match args[0]'h0, args[1]'h1, args[2]'h2 with
          | .nat _, .word .bitvec a, .nat s =>
            if natOk limit a && natOk limit s then checkWordVal limit .bitvec (a >>> s) else none
          | .nat _, .word .bitvec _, v => some (.stuck (stuckReason v))
          | .nat _, v, _ => some (.stuck (stuckReason v))
          | v, _, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvAppend =>
      if h : args.size == 3 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1, args[2]'h2 with
        | .nat m, .word .bitvec a, .word .bitvec b => do
          if !natOk limit m || !natOk limit a || !natOk limit b then none
          else
            let sh ← evalShiftLeftNat limit maxShift? a m
            checkWordVal limit .bitvec (sh ||| b)
        | .nat _, .word .bitvec _, v => some (.stuck (stuckReason v))
        | .nat _, v, _ => some (.stuck (stuckReason v))
        | v, _, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvExtractLsb' =>
      if h : args.size == 3 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1, args[2]'h2 with
        | .nat start, .nat len, .word .bitvec a => do
          if !natOk limit start || !natOk limit len || !natOk limit a then none
          else
            let sh ← checkNat? limit (a >>> start)
            return .word .bitvec (← bvOfNatCore limit maxExp? len sh)
        | .nat _, .nat _, v => some (.stuck (stuckReason v))
        | .nat _, v, _ => some (.stuck (stuckReason v))
        | v, _, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .bvCmp rel asBool =>
      if h : args.size == 3 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1, args[2]'h2 with
        | .nat w, .word .bitvec a, .word .bitvec b =>
          bvCmpCore limit maxExp? rel asBool w a b
        | .nat _, .word .bitvec _, v => some (.stuck (stuckReason v))
        | .nat _, v, _ => some (.stuck (stuckReason v))
        | v, _, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedOfNat k =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .nat n => return .word k.toWordKind (← bvOfNatCore limit maxExp? k.bits n)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedOfNatLT k =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .nat n => some (.word k.toWordKind n)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedToNat k =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word wk a =>
          if wk == k.toWordKind then some (.nat a) else some (.stuck `typeMismatch)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedToBv k =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word wk a =>
          if wk == k.toWordKind then some (.word .bitvec a) else some (.stuck `typeMismatch)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedOfBv k =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word .bitvec a => some (.word k.toWordKind a)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedCast src dst =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word wk a =>
          if wk == src.toWordKind then
            evalFixedCast limit maxExp? src dst a
          else some (.stuck `typeMismatch)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedUnary k uop =>
      if h : args.size == 1 then
        match args[0]'(by have := beq_iff_eq.mp h; omega) with
        | .word wk a =>
          if wk == k.toWordKind then
            evalFixedUnary limit maxExp? k uop a
          else some (.stuck `typeMismatch)
        | v => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedBin k bop =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .word wk₁ a, .word wk₂ b =>
          if wk₁ == k.toWordKind && wk₂ == k.toWordKind then
            evalFixedBin limit maxExp? maxShift? k bop a b
          else some (.stuck `typeMismatch)
        | .word wk₁ _, v =>
          if wk₁ == k.toWordKind then some (.stuck (stuckReason v)) else some (.stuck `typeMismatch)
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)
    | .fixedCmp k rel asBool =>
      if h : args.size == 2 then
        have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
        have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
        match args[0]'h0, args[1]'h1 with
        | .word wk₁ a, .word wk₂ b =>
          if wk₁ == k.toWordKind && wk₂ == k.toWordKind && (!k.isSigned || rel == .eq) then
            bvCmpCore limit maxExp? rel asBool k.bits a b
          else if wk₁ == k.toWordKind && wk₂ == k.toWordKind then
            none
          else some (.stuck `typeMismatch)
        | .word wk₁ _, v =>
          if wk₁ == k.toWordKind then some (.stuck (stuckReason v)) else some (.stuck `typeMismatch)
        | v, _ => some (.stuck (stuckReason v))
      else some (.stuck `scalarArity)

end

end Lean.Kernel.VM.Scalar
