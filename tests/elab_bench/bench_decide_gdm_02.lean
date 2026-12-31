/-!
`decide` on `Fin 32 × Fin 16 × Fin 16` (8192 cases), `BitVec 32` with `sle`. No user definitions.

From VerifiedLibraries/Mallocng/Proofs/AllocSlotActivate.lean, `bump_clamp_v4`.
-/

set_option autoImplicit false

theorem bump_clamp : ∀ (l : Fin 32) (hi lo : Fin 16),
    let c := 16 * hi.val + lo.val
    let w0 := BitVec.ofNat 32 l.val + 1#32
    let w3 := BitVec.ofNat 32 c
    decide (2 ≤ c →
      (if w0.sle w3 = true then w0 else w3) - 1#32 =
        BitVec.ofNat 32 (Nat.min l.val (c - 1))) = true := by
  decide
