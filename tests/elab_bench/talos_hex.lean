/-
Extracted from cajal-technologies/talos at 33d92eb2ce0c90786dfc58ee9e590e3c74079024.
Adapted on 2026-12-27 for standalone Lean benchmarks.
SPDX-License-Identifier: AGPL-3.0-only
-/
module

public meta import Lean

/-!
The closed byte cases of the Talos HexDecodeStdio.HexMath proofs.
Use the original ten tests per byte, including both directions of the route check.
-/

inductive HexRoute where
  | upper
  | lower
  | decimal
deriving DecidableEq

def HexRoute.valid (route : HexRoute) (byte : UInt8) : Prop :=
  let upper := ((4294967231 + byte.toUInt32) &&& 255) < 6
  let lower := ((4294967199 + byte.toUInt32) &&& 255) < 6
  let decimal := ((4294967248 + byte.toUInt32) &&& 255) < 10
  match route with
  | .upper => upper
  | .lower => ¬ upper ∧ lower
  | .decimal => ¬ upper ∧ ¬ lower ∧ decimal

def HexRoute.nibble (route : HexRoute) (byte : UInt8) : UInt32 :=
  match route with
  | .upper => 4294967241 + byte.toUInt32
  | .lower => 4294967209 + byte.toUInt32
  | .decimal => 4294967248 + byte.toUInt32

def hexValue (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 0x30 ≤ n ∧ n ≤ 0x39 then some (n - 0x30)
  else if 0x61 ≤ n ∧ n ≤ 0x66 then some (n - 0x61 + 10)
  else if 0x41 ≤ n ∧ n ≤ 0x46 then some (n - 0x41 + 10)
  else none

/-! ## Decision proofs -/

set_option maxHeartbeats 8000000

open Lean Elab Command in
run_cmd do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let bytes := if bench then List.range 256 else [47, 48, 65, 97, 255]
  for n in bytes do
    let c ← `(UInt8.ofNat $(quote n))
    elabCommand (← `(example : 48 ≤ ($c).toNat ∧ ($c).toNat ≤ 57 → HexRoute.decimal.valid $c := by
      simp only [HexRoute.valid] <;> decide +kernel))
    elabCommand (← `(example : 97 ≤ ($c).toNat ∧ ($c).toNat ≤ 102 → HexRoute.lower.valid $c := by
      simp only [HexRoute.valid] <;> decide +kernel))
    elabCommand (← `(example : 65 ≤ ($c).toNat ∧ ($c).toNat ≤ 70 → HexRoute.upper.valid $c := by
      simp only [HexRoute.valid] <;> decide +kernel))
    elabCommand (← `(example : 48 ≤ ($c).toNat ∧ ($c).toNat ≤ 57 →
        (HexRoute.decimal.nibble $c).toNat = ($c).toNat - 48 := by
      simp only [HexRoute.nibble] <;> decide +kernel))
    elabCommand (← `(example : 97 ≤ ($c).toNat ∧ ($c).toNat ≤ 102 →
        (HexRoute.lower.nibble $c).toNat = ($c).toNat - 97 + 10 := by
      simp only [HexRoute.nibble] <;> decide +kernel))
    elabCommand (← `(example : 65 ≤ ($c).toNat ∧ ($c).toNat ≤ 70 →
        (HexRoute.upper.nibble $c).toNat = ($c).toNat - 65 + 10 := by
      simp only [HexRoute.nibble] <;> decide +kernel))
    for route in [← `(HexRoute.decimal), ← `(HexRoute.lower), ← `(HexRoute.upper)] do
      elabCommand (← `(example : HexRoute.valid $route $c →
          hexValue $c = some (HexRoute.nibble $route $c).toNat := by
        simp only [HexRoute.valid, HexRoute.nibble, hexValue] <;> decide +kernel))
    elabCommand (← `(example : hexValue $c = none →
        ¬ (((4294967231 + ($c).toUInt32) &&& 255) < 6) ∧
        ¬ (((4294967199 + ($c).toUInt32) &&& 255) < 6) ∧
        ¬ (((4294967248 + ($c).toUInt32) &&& 255) < 10) := by
      simp only [hexValue] <;> decide +kernel))
