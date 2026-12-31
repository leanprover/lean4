/-!
`decide +kernel` on a goal with two `∀ x : BitVec 8` (65536 cases). No user definitions.

From VerifiedLibraries/RustStd/Proofs/Str/FromUtf8NonAscii.lean, `bv8_ne_const32`.
-/

set_option autoImplicit false

theorem bv8_ne_zext32 : ∀ c d : BitVec 8,
    (BitVec.zeroExtend 32 c != BitVec.zeroExtend 32 d) = (c != d) := by
  decide +kernel
