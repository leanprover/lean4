/-!
`decide +kernel` on a `Bool` check: `List.all` over `List.range 128`, reading 16-bit words with `List.getD` from a list
with 256 byte literals.

From LibsignalBinary/Proofs/Crypto/MlKem/Ntt1024Rodata.lean, `checkZetaSxtAll_true`, which uses `decide +kernel`.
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

def word16OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 16 :=
  (xs.getD (off + 1) 0#8) ++ (xs.getD off 0#8)

def checkZetaSxtAll : Bool :=
  (List.range 128).all fun k =>
    !((word16OfBytesLE zetaAtom.bytes (2 * k)).signExtend 32 == 0xffff8000#32)

theorem checkZetaSxtAll_true : checkZetaSxtAll = true := by decide +kernel
