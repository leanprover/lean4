/-!
`decide` on `BitVec 8`: `GF(2^8)` multiplication by a `List.foldl` over `UInt8` against a `Nat` version.

From ProofLib/Arm64/FastExec/FastSimdPure.lean, `gfMul13_toNat`.
-/

set_option autoImplicit false

def gfMulStep (st : UInt8 × UInt8 × UInt8) : UInt8 × UInt8 × UInt8 :=
  if (st.2.2 &&& 1 != 0) then
    if (st.2.1 &&& 128 != 0) then (st.1 ^^^ st.2.1, st.2.1 <<< 1 ^^^ 27, st.2.2 >>> 1)
    else (st.1 ^^^ st.2.1, st.2.1 <<< 1, st.2.2 >>> 1)
  else
    if (st.2.1 &&& 128 != 0) then (st.1, st.2.1 <<< 1 ^^^ 27, st.2.2 >>> 1)
    else (st.1, st.2.1 <<< 1, st.2.2 >>> 1)

def gfMulPure (a b : UInt8) : UInt8 :=
  ((List.range' 0 8 1).foldl (fun st _ => gfMulStep st) (0, a, b)).1

@[inline] def fastAesXtime (x : Nat) : Nat :=
  let s := (x <<< 1) &&& 0xff
  if Nat.blt 127 x then s ^^^ 0x1b else s

@[inline] def fastAesMul13 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x4 ^^^ x

theorem gf_mul13 : ∀ (x : BitVec 8),
    (gfMulPure 13 (UInt8.ofBitVec x)).toNat = fastAesMul13 x.toNat := by
  decide
