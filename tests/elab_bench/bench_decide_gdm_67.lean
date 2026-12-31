/-!
`decide +kernel` on an equality of `List (BitVec 8)`: the 512 bytes of 32 vectors, read from an array with 256 zeros, are
`List.replicate 512 0`.

From LibsignalBinary/Proofs/Crypto/MlKem/FromSeedSampleNttBase.lean, `poly32Bytes_zeroPoly16`, which uses `decide +kernel`.
-/

set_option autoImplicit false

abbrev Poly16 := Array (BitVec 16)

def leBytes64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

def leBytes128 (v : BitVec 128) : List (BitVec 8) :=
  leBytes64 (v.extractLsb' 0 64) ++ leBytes64 (v.extractLsb' 64 64)

def pack8x16 (f : Fin 8 → BitVec 16) : BitVec 128 :=
  f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

def PolyVec128 (p : Poly16) (vIdx : Fin 32) : BitVec 128 :=
  pack8x16 fun lane => p.getD (8 * vIdx.val + lane.val) 0#16

def poly32Bytes (f : Fin 32 → BitVec 128) : List (BitVec 8) :=
  ((((leBytes128 (f 0) ++ leBytes128 (f 1)) ++ (leBytes128 (f 2) ++ leBytes128 (f 3))) ++
    ((leBytes128 (f 4) ++ leBytes128 (f 5)) ++ (leBytes128 (f 6) ++ leBytes128 (f 7)))) ++
   (((leBytes128 (f 8) ++ leBytes128 (f 9)) ++ (leBytes128 (f 10) ++ leBytes128 (f 11))) ++
    ((leBytes128 (f 12) ++ leBytes128 (f 13)) ++ (leBytes128 (f 14) ++ leBytes128 (f 15))))) ++
  ((((leBytes128 (f 16) ++ leBytes128 (f 17)) ++ (leBytes128 (f 18) ++ leBytes128 (f 19))) ++
    ((leBytes128 (f 20) ++ leBytes128 (f 21)) ++ (leBytes128 (f 22) ++ leBytes128 (f 23)))) ++
   (((leBytes128 (f 24) ++ leBytes128 (f 25)) ++ (leBytes128 (f 26) ++ leBytes128 (f 27))) ++
    ((leBytes128 (f 28) ++ leBytes128 (f 29)) ++ (leBytes128 (f 30) ++ leBytes128 (f 31)))))

def zeroPoly16 : Poly16 := Array.replicate 256 0#16

theorem poly32Bytes_zeroPoly16 :
    poly32Bytes (PolyVec128 zeroPoly16) = List.replicate 512 0#8 := by
  decide +kernel
