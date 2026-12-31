/-!
`decide +kernel` on `Fin 100`; the table is a `List.flatMap` that is recomputed in every case.

From VerifiedLibraries/RustStd/Proofs/Pure/Decimal.lean, `decDigitsLut_odd`.
-/

set_option autoImplicit false

def digitAscii (d : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (0x30 + d)

def decDigitsLut : List (BitVec 8) :=
  (List.range 100).flatMap fun k => [digitAscii (k / 10), digitAscii (k % 10)]

theorem dec_digits_lut : ∀ j : Fin 100,
    decDigitsLut.getD (2 * j.val + 1) 0#8 = digitAscii (j.val % 10) := by
  decide +kernel
