module
import Init

/-! Test equality of names and bytes and comparisons of string slices in the interpreter. -/

meta section

@[noinline] def compareInputs (a b : Lean.Name) (x y : UInt8) : Bool × Bool :=
  (a == b, decide (x = y))

#guard compareInputs .anonymous .anonymous 0 255 == (true, false)
#guard compareInputs (.num `a (2^64)) (.num `a (2^64 + 1)) 255 255 == (false, true)

open String.Slice.Pattern.Internal in
@[noinline] def sameBytes (a b : String) : Bool :=
  if h₁ : (String.Pos.Raw.mk 1).increaseBy 2 ≤ a.rawEndPos then
    if h₂ : (String.Pos.Raw.mk 2).increaseBy 2 ≤ b.rawEndPos then
      memcmpStr a b ⟨1⟩ ⟨2⟩ 2 h₁ h₂
    else false
  else false

#guard sameBytes "aλ" "bcλ"
#guard !sameBytes "aλ" "bcμ"
#guard sameBytes "a\x00b" "bc\x00b"

@[noinline] def keyAt (xs : Array Lean.Name) (i : Nat) (key : Lean.Name) (b : UInt8) : Bool :=
  if h : i < xs.size then xs[i] == key && decide (i.toUInt8 = b) else false

#eval show IO Unit from do
  let xs := #[Lean.Name.mkSimple "first", .num `second (2^90)]
  for i in [:300] do
    let j := i % 2
    let key := if j == 0 then Lean.Name.mkSimple "first" else .num `second (2^90)
    unless keyAt xs j key j.toUInt8 && !keyAt xs j key (j+1).toUInt8 do
      throw <| IO.userError "bad array lookup"
