module

public meta import Lean
import Lean.Kernel.VM

/-!
Comprehensive tests for native scalar acceleration in `Lean.Kernel.VM`:
- `Nat.log2` on edge cases and large powers of two under tight step budgets.
- Unboxed `Int` arithmetic, `ediv`/`emod`, `tdiv`/`tmod`, `fdiv`/`fmod`, `pow`, shifts, and comparisons.
- `Fin` modular arithmetic, bitwise operations, shifts, and comparisons.
- Arbitrary-width `BitVec` (`0`, `4`, `17`, `32`, `256`) arithmetic, signed/unsigned division,
  shifts, `append`, `extractLsb'`, `setWidth`/`zeroExtend`/`truncate`, `signExtend`, and relations.
- Fixed-width `UInt8..64` and `Int8..64` arithmetic, two's-complement edge cases, signed shifts,
  cross-width conversions, and tight step-budget verification on a 1,000-step `UInt32` loop.
- Elaborator `maxExponent` and `maxShift` threshold enforcement via `Decls.custom`.
-/

open Lean Lean.Kernel
open Lean.Kernel.VM hiding PArray

-- 1. `Nat.log2` edge cases and large bignums.
def natLog2Check : Bool :=
  Nat.log2 0 == 0 &&
  Nat.log2 1 == 0 &&
  Nat.log2 2 == 1 &&
  Nat.log2 3 == 1 &&
  Nat.log2 7 == 2 &&
  Nat.log2 8 == 3 &&
  Nat.log2 (2 ^ 100 - 1) == 99 &&
  Nat.log2 (2 ^ 100) == 100 &&
  Nat.log2 (2 ^ 8000) == 8000

-- 2. `Int` arithmetic, division modes, powers, bitwise shifts, and comparisons.
def intOpsCheck : Bool :=
  let a : Int := -12
  let b : Int := 7
  let c : Int := -7
  (a + b == -5) &&
  (a - c == -5) &&
  (a * c == 84) &&
  (-a == 12) &&
  (Int.ediv 12 7 == 1) && (Int.emod 12 7 == 5) &&
  (Int.ediv 12 (-7) == -1) && (Int.emod 12 (-7) == 5) &&
  (Int.ediv (-12) 7 == -2) && (Int.emod (-12) 7 == 2) &&
  (Int.ediv (-12) (-7) == 2) && (Int.emod (-12) (-7) == 2) &&
  (Int.ediv 7 0 == 0) && (Int.emod (-7) 0 == -7) &&
  (Int.tdiv (-12) 7 == -1) && (Int.tmod (-12) 7 == -5) &&
  (Int.tdiv 12 (-7) == -1) && (Int.tmod 12 (-7) == 5) &&
  (Int.tdiv (-12) (-7) == 1) && (Int.tmod (-12) (-7) == -5) &&
  (Int.fdiv 12 (-7) == -2) && (Int.fmod 12 (-7) == -2) &&
  (Int.fdiv (-12) 7 == -2) && (Int.fmod (-12) 7 == 2) &&
  (Int.fdiv (-12) (-7) == 1) && (Int.fmod (-12) (-7) == -5) &&
  ((-3 : Int) ^ 5 == -243) && ((-3 : Int) ^ 4 == 81) &&
  (a.natAbs == 12) && (a.toNat == 0) && ((15 : Int).toNat == 15) &&
  (a.sign == -1) && ((0 : Int).sign == 0) && (b.sign == 1) &&
  (((-7 : Int) >>> 1) == -4) && (((-1 : Int) <<< 3) == -8) &&
  (a < b) && (a ≤ c) && !(b ≤ a) && (a != b) &&
  (if a < 0 then true else false)

-- `Int.not` is non-`@[expose]` in `Init.Data.Int.Bitwise.Basic`, so under `module`
-- the VM must soundly return `.undef` rather than unfolding an unexposed body.
def opaqueIntNotCheck : Bool :=
  ~~~(1 : Int) == -2

def intLoop : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => intLoop n ((acc * 3 - 7) / 2 + Int.ofNat n)

def intLoopCheck : Bool :=
  intLoop 400 (-5) == 21351062471575663764557462503853603385481092927289852660375454894565304297

-- 3. `Fin` modular arithmetic, bitwise ops, shifts, and comparisons.
def finOpsCheck : Bool :=
  let x : Fin 11 := Fin.ofNat 11 25   -- 3
  let y : Fin 11 := Fin.ofNat 11 5    -- 5
  (x.val == 3) && (x.toNat == 3) &&
  ((x + y).val == 8) &&
  ((x - y).val == 9) &&
  ((x * y).val == 4) &&
  ((y / x).val == 1) &&
  ((y % x).val == 2) &&
  ((y.modn 4).val == 1) &&
  (x.succ.val == 4) &&
  (x < y) && (x ≤ y) && !(y < x) && (x != y) &&
  (let a : Fin 16 := 10; let b : Fin 16 := 6
   (a &&& b).val == 2 && (a ||| b).val == 14 && (a ^^^ b).val == 12 &&
   (a <<< (2 : Fin 16)).val == 8 && (a >>> (1 : Fin 16)).val == 5)

-- 4. Arbitrary-width `BitVec` (`0`, `4`, `17`, `32`, `256`).
def bitVecOpsCheck : Bool :=
  let z0 : BitVec 0 := 0#0
  let a4 : BitVec 4 := 13#4   -- -3 signed
  let b4 : BitVec 4 := 3#4
  let w17 : BitVec 17 := BitVec.ofInt 17 (-12345)
  let bigA : BitVec 256 := (1#256 <<< 200) + 0xdeadbeef#256
  let bigB : BitVec 256 := (1#256 <<< 200) - 1#256
  (z0 + z0 == 0#0) &&
  (a4 + b4 == 0#4) && (b4 - a4 == 6#4) && (-b4 == 13#4) &&
  (a4 * b4 == 7#4) && (a4 / b4 == 4#4) && (a4 % b4 == 1#4) &&
  (BitVec.sdiv (-7#4) 2#4 == -3#4) &&
  (BitVec.sdiv (-8#4) (-1#4) == -8#4) &&
  (BitVec.srem (-7#4) 2#4 == -1#4) &&
  (BitVec.smod (-7#4) 3#4 == 2#4) &&
  ((a4 &&& b4) == 1#4) && ((a4 ||| b4) == 15#4) && ((a4 ^^^ b4) == 14#4) && (~~~b4 == 12#4) &&
  ((b4 <<< 2) == 12#4) && ((a4 >>> 1) == 6#4) &&
  (a4.sshiftRight 1 == 14#4) && (a4.sshiftRight' 1#4 == 14#4) &&
  ((0xAB#8 ++ 0xCD#8) == 0xABCD#16) &&
  ((0xABCD#16).extractLsb' 4 8 == 0xBC#8) &&
  ((a4.zeroExtend 8) == 0x0D#8) && ((a4.signExtend 8) == 0xFD#8) &&
  ((0xABCD#16).truncate 8 == 0xCD#8) &&
  (b4.ult a4) && (b4.ule a4) && (a4.slt b4) && (a4.sle a4) &&
  (b4 < a4) && (b4 ≤ a4) &&
  (w17.toInt == -12345) &&
  ((bigA - bigB) == 0xdeadbef0#256)

-- 5. All 8 fixed-width word types (`UInt8..64`, `Int8..64`) + cross-width conversions.
def fixedWidthCheck : Bool :=
  let u8a : UInt8 := 250
  let u8b : UInt8 := 10
  let u16 : UInt16 := 60000
  let u32 : UInt32 := 0x80000005
  let u64 : UInt64 := 0xfffffffffffffff0
  let i8a : Int8 := 127
  let i8b : Int8 := -128
  let i16 : Int16 := -10
  let i32 : Int32 := -100000
  let i64 : Int64 := -9000000000000000000
  (u8a + u8b == 4) && (u8b - u8a == 16) && (u8a * 2 == 244) &&
  (u8a / u8b == 25) && (u8a % u8b == 0) && (~~~(0xf0 : UInt8) == 0x0f) &&
  (((1 : UInt8) <<< 9) == 2) && (((0x80 : UInt8) >>> 3) == 0x10) &&
  (u8b < u8a) && (u8b ≤ u8a) &&
  (u16 + 10000 == 4464) && (u16.toUInt8 == 96) && (u8a.toUInt16 == 250) &&
  ((u32 >>> 1) == 0x40000002) && (u32.toUInt8 == 5) && (u8a.toUInt32 == 250) &&
  (u64 + 32 == 16) && (u64.toUInt32 == 0xfffffff0) && (u32.toUInt64 == 0x80000005) &&
  (i8a + 1 == i8b) && (i8b - 1 == i8a) && (i8b / -1 == i8b) &&
  ((-7 : Int8) / 2 == -3) && ((-7 : Int8) % 2 == -1) &&
  (((-8 : Int8) >>> 2) == -2) && (((1 : Int8) <<< 3) == 8) &&
  (i8b < i8a) && (i8b ≤ 0) && (i8b.toInt == -128) && (Int8.ofInt (-129) == 127) &&
  (i16 / 3 == -3) && (i16 % 3 == -1) && (i8b.toInt16 == -128) && (i16.toInt8 == -10) &&
  (i32 * 3 == -300000) && ((i32 >>> 4) == -6250) && (i16.toInt32 == -10) && (i32.toInt16 == 31072) &&
  (i64 / -3 == 3000000000000000000) && (i32.toInt64 == -100000) &&
  (compare u8b u8a == .lt) && (compare i8b i8a == .lt)

-- Hot `UInt32` loop: must complete in a few thousand VM steps rather than ~280,000.
def u32Lcg : Nat → UInt32 → UInt32
  | 0, acc => acc
  | n + 1, acc =>
    let next := acc * 1664525 + 1013904223
    u32Lcg n ((next ^^^ (next >>> 13)) + UInt32.ofNat n)

def u32BenchCheck : Bool :=
  u32Lcg 1000 1 == 380564831

-- Threshold checks via `Decls.custom`.
def u8SmallExp : Bool := (200 : UInt8) + 100 == 44
def u32NeedsExp32 : Bool := (200 : UInt32) + 100 == 300
def bvShift20 : Bool := ((1#8) <<< 20) == 0#8
def intPow20 : Bool := ((3 : Int) ^ 20) == 3486784401

meta def evalConstFuel (env : Kernel.Environment) (cache : Cache) (declName : Name)
    (fuel : Nat := 16777216) : MetaM (Cache × Run.RunResult) := do
  let (res, c') := evaluate env cache (mkConst declName) (fuel := fuel)
  if res.answer != .true then
    throwError "expected .true for {declName}, got {res.answer} (reason={res.reason}, steps={res.stepsUsed})"
  return (c', res)

#eval show MetaM Unit from do
  let env ← getEnv
  let kenv := env.toKernelEnv
  let c₀ : Cache := {}
  -- Tight step-budget assertions proving native 1-step execution:
  let (c₁, rLog) ← evalConstFuel kenv c₀ ``natLog2Check (fuel := 256)
  unless rLog.stepsUsed ≤ 128 do
    throwError "natLog2Check took too many steps: {rLog.stepsUsed}"
  let (c₂, rIntOps) ← evalConstFuel kenv c₁ ``intOpsCheck (fuel := 1024)
  unless rIntOps.stepsUsed ≤ 600 do
    throwError "intOpsCheck took too many steps: {rIntOps.stepsUsed}"
  let (c₃, rIntLoop) ← evalConstFuel kenv c₂ ``intLoopCheck (fuel := 4000)
  unless rIntLoop.stepsUsed ≤ 3200 do
    throwError "intLoopCheck took too many steps: {rIntLoop.stepsUsed}"
  let (c₄, _) ← evalConstFuel kenv c₃ ``finOpsCheck (fuel := 512)
  let (c₅, _) ← evalConstFuel kenv c₄ ``bitVecOpsCheck (fuel := 1024)
  let (c₆, _) ← evalConstFuel kenv c₅ ``fixedWidthCheck (fuel := 1024)
  let (_, rU32) ← evalConstFuel kenv c₆ ``u32BenchCheck (fuel := 10000)
  unless rU32.stepsUsed ≤ 8000 do
    throwError "u32BenchCheck took too many steps: {rU32.stepsUsed}"
  -- Non-`@[expose]` definition under `module` must return `.undef`:
  let (rOpaque, _) := evaluate kenv c₆ (mkConst ``opaqueIntNotCheck)
  if rOpaque.answer != .undef then
    throwError "opaqueIntNotCheck expected .undef, got {rOpaque.answer}"
  -- Custom `maxExponent` / `maxShift` threshold checks:
  let restricted : Decls := .custom (fun n => kenv.find? n) 16 16
  let (rSmall, _) := evaluate restricted {} (mkConst ``u8SmallExp)
  if rSmall.answer != .true then
    throwError "u8SmallExp expected .true, got {rSmall.answer}"
  let (rExp32, _) := evaluate restricted {} (mkConst ``u32NeedsExp32)
  if rExp32.answer != .undef then
    throwError "u32NeedsExp32 expected .undef, got {rExp32.answer}"
  let (rSh20, _) := evaluate restricted {} (mkConst ``bvShift20)
  if rSh20.answer != .undef then
    throwError "bvShift20 expected .undef, got {rSh20.answer}"
  let (rPow20, _) := evaluate restricted {} (mkConst ``intPow20)
  if rPow20.answer != .undef then
    throwError "intPow20 expected .undef, got {rPow20.answer}"

/-- info: 'Lean.Kernel.VM.evaluate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Kernel.VM.evaluate_sound
