/-!
`decide +kernel` on a `Bool` check: `List.all` over `List.range 16`, comparing a `BitVec 128` table lookup, on words read
from a list with 256 byte literals, with powers modulo 3329.

From LibsignalBinary/Proofs/Crypto/MlKem/Ntt1024InvBase.lean, `checkTblLayer2All_true`, which uses `decide +kernel`.
The source reads the bytes of the atom from a binary file with the elaborator `include_bytes%`. Here, they are
in hexadecimal strings, and the macro below builds the same terms.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

structure AtomId where
  unit : String
  idx : Nat

inductive TargetRef where
  | atom (id : AtomId) (secOff : Nat)
  | sym (name : String) (weak : Bool)

inductive RelocKind where
  | call26
  | jump26
  | adrpHi21
  | adrpHi21Nc
  | addLo12
  | ldst8Lo12
  | ldst16Lo12
  | ldst32Lo12
  | ldst64Lo12
  | ldst128Lo12
  | condbr19
  | tstbr14
  | ldPrelLo19
  | adrPrelLo21
  | prel32
  | abs64
  | abs32
  | adrGotPage
  | ld64GotLo12Nc
  | tlsieAdrGottprelPage21
  | tlsieLd64GottprelLo12Nc
  | tlsdescAdrPage21
  | tlsdescLd64Lo12
  | tlsdescAddLo12
  | tlsdescCall
  | tlsleAddTprelHi12
  | tlsleAddTprelLo12
  | tlsleAddTprelLo12Nc
  | tlsleLdst8TprelLo12Nc
  | tlsleLdst16TprelLo12Nc
  | tlsleLdst32TprelLo12Nc
  | tlsleLdst64TprelLo12Nc
  | tlsleLdst128TprelLo12Nc
  | tlsleMovwTprelG1
  | tlsleMovwTprelG1Nc
  | tlsleMovwTprelG0
  | tlsleMovwTprelG0Nc

structure RelocSite where
  offset : Nat
  kind : RelocKind
  target : TargetRef
  addend : Int := 0

inductive DataKind where
  | rodata
  | dataRelRo
  | writableData
  | bss

structure ObjDataAtom where
  id : AtomId
  debugName : String := ""
  kind : DataKind
  align : Nat := 1
  size : Nat
  bytes : List (BitVec 8) := []
  relocs : List RelocSite := []

/-- The bytes of a hexadecimal string. White space is ignored. -/
def hexBytes (s : String) : List Nat :=
  let digit (c : Char) := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List Nat
    | c₁ :: c₂ :: cs => (16 * digit c₁ + digit c₂) :: go cs
    | _ => []
  go (s.toList.filter (! ·.isWhitespace))

/-- `bytes% s` is the list literal `b₀ :: b₁ :: ... :: []` where each byte is `BitVec.ofNat 8 b`. -/
macro "bytes% " s:str : term => do
  (hexBytes s.getString).foldrM (init := ← `(List.nil)) fun b tl =>
    `(List.cons (BitVec.ofNat 8 $(Lean.Syntax.mkNatLit b)) $tl)

def lanon_20fd3809e27370e8d94213001821c248_0AtomId : AtomId := ⟨"libcrux_ml_kem", 288⟩

def lanon_20fd3809e27370e8d94213001821c248_0Atom : ObjDataAtom :=
  { id := lanon_20fd3809e27370e8d94213001821c248_0AtomId
    debugName := ".rodata..Lanon.20fd3809e27370e8d94213001821c248.0"
    kind := .rodata
    align := 2
    size := 256
    bytes := bytes% "
      ecfb0afd99fe13fad5058e051f01ca0055ff6e022906b600c2034efb3efabc053d02d3fa08017f01c3fcb205bef97eff
      57fdf903dc026002faf99b0133ffddf9c7048c02d8fdf703f3fad305e6fef8f90402f8ffc0fe66fdaef976fb7e00bd05
      abfca6fff1fe3e036b0073fa09ff49fc72fec1031cfa2bfdc001d7fba50205fbb1fbae012b024b031dfb67030e066900
      a6014b02b10015ffddfe34fe260675060aff0a0387046dfff7fccb05a6fd5f04caf9840298fc5d01a201490164ffb5ff
      310349045b0262022a05fbfa47fa800141fb78ffc204c9fa96fcdc005dfb85f95ffb06fa02fb1a031afaaafc9afcde01
      94ffccfee403df03be034cfaf2055c06"
    relocs := []  }

abbrev zetaAtom :=
  lanon_20fd3809e27370e8d94213001821c248_0Atom

def word32OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  (xs.getD (off + 3) 0#8) ++ (xs.getD (off + 2) 0#8) ++
  (xs.getD (off + 1) 0#8) ++ (xs.getD off 0#8)

def word64OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 64 :=
  (word32OfBytesLE xs (off + 4)) ++ (word32OfBytesLE xs off)

def lane8 (v : BitVec 128) (i : Fin 16) : BitVec 8 := v.extractLsb' (8 * i.val) 8

def pack8x16 (f : Fin 8 → BitVec 16) : BitVec 128 :=
  f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

def pack16x8 (f : Fin 16 → BitVec 8) : BitVec 128 :=
  f 15 ++ f 14 ++ f 13 ++ f 12 ++ f 11 ++ f 10 ++ f 9 ++ f 8 ++
  f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

def simdTbl16b (vn vm : BitVec 128) : BitVec 128 :=
  pack16x8 fun i => let idx := (lane8 vm i).toNat; if h : idx < 16 then lane8 vn ⟨idx, h⟩ else 0#8

/-! The parts of the `Monoid` hierarchy from Mathlib that `17 ^ k` uses in the source: its `Pow` instance is `NPow.toPow`. -/

universe u

class MulOne (M : Type u) extends One M, Mul M

class MulOneClass (M : Type u) extends One M, Mul M, MulOne M where
  protected one_mul : ∀ a : M, 1 * a = a
  protected mul_one : ∀ a : M, a * 1 = a

class Semigroup (G : Type u) extends Mul G where
  protected mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)

class CommMagma (G : Type u) extends Mul G where
  protected mul_comm : ∀ a b : G, a * b = b * a

class CommSemigroup (G : Type u) extends Semigroup G, CommMagma G where

class NPow (M : Type u) where
  protected npow : Nat → M → M

@[default_instance high]
instance NPow.toPow {M : Type u} [NPow M] : Pow M Nat :=
  ⟨fun x n => NPow.npow n x⟩

class Monoid (M : Type u) extends One M, Mul M, Semigroup M, MulOneClass M, NPow M where
  protected npow_zero (x : M) : x ^ 0 = 1 := by intros; rfl
  protected npow_succ (n : Nat) (x : M) : x ^ (n + 1) = x ^ n * x := by intros; rfl

class CommMonoid (M : Type u) extends Monoid M, CommSemigroup M

instance Nat.instCommMonoid : CommMonoid Nat where
  mul := Nat.mul
  mul_assoc := Nat.mul_assoc
  one := Nat.succ Nat.zero
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_comm := Nat.mul_comm
  npow m n := n ^ m
  npow_zero := Nat.pow_zero
  npow_succ _ _ := rfl

instance Nat.instMonoid : Monoid Nat := by infer_instance

abbrev mlkemQ : Nat := 3329

def bitRev7 (k : Nat) : Nat :=
  ((k &&& 1) <<< 6) |||
  (((k >>> 1) &&& 1) <<< 5) |||
  (((k >>> 2) &&& 1) <<< 4) |||
  (((k >>> 3) &&& 1) <<< 3) |||
  (((k >>> 4) &&& 1) <<< 2) |||
  (((k >>> 5) &&& 1) <<< 1) |||
  ((k >>> 6) &&& 1)

def fipsZetaAt (k : Nat) : Nat :=
  (17 ^ bitRev7 k) % mlkemQ

def montZetaAt (k : Nat) : BitVec 16 :=
  let u := (fipsZetaAt k * 65536) % mlkemQ
  let s : Int := if u ≤ 1664 then (u : Int) else (u : Int) - 3329
  BitVec.ofInt 16 s

def invLayer2MontVec (k : Nat) : BitVec 128 :=
  pack8x16 fun i =>
    if i.val / 2 = 0 then montZetaAt k
    else if i.val / 2 = 1 then montZetaAt (k - 2)
    else if i.val / 2 = 2 then montZetaAt (k - 1)
    else montZetaAt (k - 3)

def checkTblLayer2All : Bool :=
  (List.range 16).all fun iter =>
    decide (simdTbl16b ((word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)).zeroExtend 128)
      0x01000100050405040302030207060706#128 = invLayer2MontVec (127 - 4 * iter))

theorem checkTblLayer2All_true : checkTblLayer2All = true := by decide +kernel
