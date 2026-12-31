/-!
`decide` on `BitVec 8`: `GF(2^8)` multiplication by a `Fin.foldl` against XORs of single bits.

From LibsignalBinary/Proofs/HookDischarge/CryptoAes/Fixslice64/Equiv.lean, `coeff_0d`,
which uses `decide`.
-/

set_option autoImplicit false

def xtime (b : BitVec 8) : BitVec 8 :=
  if b.msb then (b <<< 1) ^^^ 0x1b#8 else b <<< 1

def gfMul (a b : BitVec 8) : BitVec 8 :=
  (Fin.foldl 8 (fun (acc, cur) (i : Fin 8) =>
    (if a.getLsbD i.val then acc ^^^ cur else acc, xtime cur)) (0#8, b)).1

def packByteBits (f : Nat → Bool) : BitVec 8 :=
  (if f 0 then 0x01#8 else 0#8) ^^^ (if f 1 then 0x02#8 else 0#8) ^^^
  (if f 2 then 0x04#8 else 0#8) ^^^ (if f 3 then 0x08#8 else 0#8) ^^^
  (if f 4 then 0x10#8 else 0#8) ^^^ (if f 5 then 0x20#8 else 0#8) ^^^
  (if f 6 then 0x40#8 else 0#8) ^^^ (if f 7 then 0x80#8 else 0#8)

def xtimeBits (c : BitVec 8) : BitVec 8 :=
  packByteBits fun
    | 0 => c.getLsbD 7 | 1 => c.getLsbD 0 ^^ c.getLsbD 7 | 2 => c.getLsbD 1
    | 3 => c.getLsbD 2 ^^ c.getLsbD 7 | 4 => c.getLsbD 3 ^^ c.getLsbD 7
    | 5 => c.getLsbD 4 | 6 => c.getLsbD 5 | _ => c.getLsbD 6

def mul4Bits (d : BitVec 8) : BitVec 8 :=
  packByteBits fun
    | 0 => d.getLsbD 6 | 1 => d.getLsbD 6 ^^ d.getLsbD 7 | 2 => d.getLsbD 0 ^^ d.getLsbD 7
    | 3 => d.getLsbD 1 ^^ d.getLsbD 6 | 4 => d.getLsbD 2 ^^ d.getLsbD 6 ^^ d.getLsbD 7
    | 5 => d.getLsbD 3 ^^ d.getLsbD 7 | 6 => d.getLsbD 4 | _ => d.getLsbD 5

theorem coeff_0d :
    ∀ x : BitVec 8, x ^^^ mul4Bits (x ^^^ xtimeBits x) = gfMul 0x0d#8 x := by decide
