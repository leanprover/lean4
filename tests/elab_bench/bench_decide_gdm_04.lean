/-!
`decide` on `Fin 16 × Fin 16 × Fin 32` (8192 cases), bit-field insertion.

From VerifiedLibraries/Mallocng/Proofs/AllocSlotActivate.lean, `insertBits5_mask_eq`.
-/

set_option autoImplicit false

def bvInsertBits {n : Nat} (lo width : Nat) (dst src : BitVec n) : BitVec n :=
  let lowMask : BitVec n := BitVec.ofNat n (2 ^ width - 1)
  let mask : BitVec n := lowMask <<< lo
  (dst &&& ~~~mask) ||| ((src &&& lowMask) <<< lo)

theorem insert_bits5 : ∀ (hi lo : Fin 16) (n : Fin 32),
    let b0 : BitVec 8 := BitVec.ofNat 8 (16 * hi.val + lo.val)
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (bvInsertBits 0 5 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0))
          (BitVec.ofNat 32 n.val))) &&&
      0x1f#8 = BitVec.ofNat 8 (n.val % 32) := by
  decide
