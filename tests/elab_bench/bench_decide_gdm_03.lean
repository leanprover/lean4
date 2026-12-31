/-!
`decide` on `Fin 16 × Fin 16 × Fin 32` (8192 cases), `BitVec` truncation and masks. No user definitions.

From VerifiedLibraries/Mallocng/Proofs/AllocSlotActivate.lean, `activeByte_trunc32_and31`.
-/

set_option autoImplicit false

theorem active_byte_trunc : ∀ (hi lo : Fin 16) (n : Fin 32),
    let b : BitVec 8 := BitVec.ofNat 8 (16 * hi.val + lo.val)
    decide (b &&& 0x1f#8 = BitVec.ofNat 8 n.val →
      BitVec.zeroExtend 64 (BitVec.truncate 32 (b.zeroExtend 64) &&& 0x1f#32) =
        BitVec.ofNat 64 n.val) = true := by
  decide
