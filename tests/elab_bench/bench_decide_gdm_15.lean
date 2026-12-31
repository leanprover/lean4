/-!
`decide +kernel` on `Fin 256`; the table `(List.range 256).map f` is recomputed in every case.

From VerifiedLibraries/RustStd/Proofs/Pure/CharEscapePure.lean, `rustWhitespaceMapBytes_bit1_eq`.
-/

set_option autoImplicit false

def rustWhitespaceMapBytes : List (BitVec 8) :=
  (List.range 256).map fun i =>
    if i == 0x85 || i == 0xA0 then 1#8
    else if i ≤ 0x0A || i == 0x28 || i == 0x29 || i == 0x2F || i == 0x5F then 2#8
    else 0#8

def rustWhiteSpaceNonAscii (c : Nat) : Bool :=
  c == 0x85 || c == 0xA0 || c == 0x1680 ||
  (0x2000 ≤ c && c ≤ 0x200A) ||
  c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F || c == 0x3000

theorem whitespace_map : ∀ i : Fin 256,
    (((rustWhitespaceMapBytes.getD i.val 0#8).zeroExtend 32 >>> 1) &&& 1#32) =
      if rustWhiteSpaceNonAscii (0x2000 + i.val) then 1#32 else 0#32 := by
  decide +kernel
