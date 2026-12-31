/-!
`decide` on `Fin 256`; `BitVec 128` shifts and `extractLsb'`, equality of 16-element lists.

From VerifiedLibraries/MuslRust/Proofs/Pure/Mem.lean, `encode_fill_q128`.
-/

set_option autoImplicit false

def leBytes64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

def leBytes128 (v : BitVec 128) : List (BitVec 8) :=
  leBytes64 (v.extractLsb' 0 64) ++ leBytes64 (v.extractLsb' 64 64)

def dupByte64 (b : BitVec 8) : BitVec 64 :=
  let u := b.zeroExtend 64
  u ||| (u <<< 8) ||| (u <<< 16) ||| (u <<< 24) |||
    (u <<< 32) ||| (u <<< 40) ||| (u <<< 48) ||| (u <<< 56)

def dupByte128 (b : BitVec 8) : BitVec 128 :=
  let u := (dupByte64 b).zeroExtend 128
  u ||| (u <<< 64)

theorem fill_q128 : ∀ k : Fin 256,
    leBytes128 (dupByte128 (BitVec.ofFin k)) = List.replicate 16 (BitVec.ofFin k) := by
  decide
