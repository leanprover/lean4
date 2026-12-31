/-!
`decide +kernel` on `Fin 16 × Fin 256` (4096 cases): `BitVec` SWAR counting against `Nat` bit sums, with `Int` comparisons.

From LibsignalBinary/Proofs/HookDischarge/CryptoMlKem/Poly/Cbd.lean, `cbd3Half12Props_blocks`,
which uses `decide +kernel`.
-/

set_option autoImplicit false

def cbd3SwarHalf12 (h : BitVec 12) : BitVec 12 :=
  (h &&& 0x249#12) + ((h >>> 1) &&& 0x249#12) + ((h >>> 2) &&& 0x249#12)

def cbd3CoeffFromHalf12 (h : BitVec 12) (half : Fin 2) : BitVec 16 :=
  let s : BitVec 32 := (cbd3SwarHalf12 h).zeroExtend 32
  let a := (s >>> (6 * half.val)) &&& 7#32
  let b := (s >>> (6 * half.val + 3)) &&& 7#32
  (a - b).truncate 16

def cbd3Half12Props (n : Nat) : Bool :=
  let h : BitVec 12 := BitVec.ofNat 12 n
  let u := h &&& 0x249#12
  let v := (h >>> 1) &&& 0x249#12
  let w := (h >>> 2) &&& 0x249#12
  let noCarry := decide (u.toNat + v.toNat + w.toNat < 4096)
  let c0 := cbd3CoeffFromHalf12 h 0
  let c1 := cbd3CoeffFromHalf12 h 1
  let bit (k : Nat) := (h.toNat >>> k) &&& 1
  let f0 : Nat := ((bit 0 + bit 1 + bit 2) + 3329 - (bit 3 + bit 4 + bit 5)) % 3329
  let f1 : Nat := ((bit 6 + bit 7 + bit 8) + 3329 - (bit 9 + bit 10 + bit 11)) % 3329
  noCarry &&
  decide (-3 ≤ c0.toInt ∧ c0.toInt ≤ 3) &&
  decide (-3 ≤ c1.toInt ∧ c1.toInt ≤ 3) &&
  decide (c0.toInt % 3329 = (f0 : Int) % 3329) &&
  decide (c1.toInt % 3329 = (f1 : Int) % 3329)

theorem cbd3Half12Props_blocks :
    ∀ hi : Fin 16, ∀ lo : Fin 256, cbd3Half12Props (256 * hi.val + lo.val) = true := by
  decide +kernel
