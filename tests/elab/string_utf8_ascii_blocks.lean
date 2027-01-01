/-!
Tests `ByteArray.validateUTF8`, `String.fromUTF8?` and the length of the resulting string on mostly
ASCII input. The runtime processes ASCII text eight bytes at a time, so we place every kind of
non-ASCII sequence at every offset of inputs of 0 to 24 bytes, including sequences cut by the end
of the input.
-/

/-- `before` ASCII bytes, then `mid`, then `after` ASCII bytes. -/
def mkInput (before : Nat) (mid : List UInt8) (after : Nat) : ByteArray :=
  let ascii (start n : Nat) : List UInt8 := (List.range n).map fun i => (0x20 + (start + i) % 0x5F).toUInt8
  (ascii 0 before ++ mid ++ ascii before after).toByteArray

/-- The number of characters of valid UTF-8 input: the bytes that are not continuation bytes. -/
def numChars (b : ByteArray) : Nat :=
  b.foldl (fun n c => if c &&& 0xC0 == 0x80 then n else n + 1) 0

/--
Checks one input. `valid` is the expected answer. We also compare with `ByteArray.utf8Decode?`,
which is not implemented by the runtime, and check the cached length of the string against
`numChars` and against the number of characters found by iterating over it.
-/
def checkInput (b : ByteArray) (valid : Bool) : Bool :=
  b.validateUTF8 == valid &&
  b.utf8Decode?.isSome == valid &&
  match String.fromUTF8? b with
  | none => !valid
  | some s => valid && s.length == numChars b && s.length == s.toList.length && s.toUTF8 == b

/-- Checks `mid` at every offset of every input with up to 24 ASCII bytes. -/
def checkAll (mid : List UInt8) (valid : Bool) : Bool :=
  (List.range 25).all fun n => (List.range (n + 1)).all fun before =>
    checkInput (mkInput before mid (n - before)) valid

/-! ASCII only, with every byte value below `0x80` -/

#guard checkAll [] true
#guard (List.range 0x80).all fun c => checkAll [c.toUInt8] true
#guard checkInput ((List.range 0x80).map (·.toUInt8)).toByteArray true

/-! Valid sequences, including the smallest and largest scalar value of each encoding length -/

#guard checkAll [0xC2, 0x80] true
#guard checkAll [0xDF, 0xBF] true
#guard checkAll [0xE0, 0xA0, 0x80] true
#guard checkAll [0xED, 0x9F, 0xBF] true
#guard checkAll [0xEE, 0x80, 0x80] true
#guard checkAll [0xEF, 0xBF, 0xBF] true
#guard checkAll [0xF0, 0x90, 0x80, 0x80] true
#guard checkAll [0xF4, 0x8F, 0xBF, 0xBF] true
#guard checkAll [0xCE, 0xBB, 0xE2, 0x88, 0x83, 0xF0, 0x9F, 0x98, 0x80] true
#guard checkAll [0xCE, 0xBB, 0x61, 0xCE, 0xBB, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0xCE, 0xBB] true

/-! Invalid sequences -/

-- Continuation bytes and bytes that never occur
#guard checkAll [0x80] false
#guard checkAll [0xBF] false
#guard checkAll [0xC0] false
#guard checkAll [0xC1] false
#guard checkAll [0xF5] false
#guard checkAll [0xFF] false
-- Overlong encodings
#guard checkAll [0xC0, 0x80] false
#guard checkAll [0xC1, 0xBF] false
#guard checkAll [0xE0, 0x9F, 0xBF] false
#guard checkAll [0xF0, 0x8F, 0xBF, 0xBF] false
-- Surrogates and values above `0x10FFFF`
#guard checkAll [0xED, 0xA0, 0x80] false
#guard checkAll [0xED, 0xBF, 0xBF] false
#guard checkAll [0xF4, 0x90, 0x80, 0x80] false
-- A valid character followed by an invalid byte
#guard checkAll [0xCE, 0xBB, 0x80] false
#guard checkAll [0xE2, 0x88, 0x83, 0xFF] false

/-!
Truncated sequences. With ASCII bytes after them, the next byte is not a continuation byte. With
none, the input ends inside the sequence.
-/

def truncated : List (List UInt8) :=
  [[0xC2], [0xDF], [0xE0], [0xE0, 0xA0], [0xE2, 0x88], [0xEF, 0xBF], [0xF0], [0xF0, 0x90],
   [0xF0, 0x90, 0x80], [0xF4, 0x8F, 0xBF]]

#guard truncated.all fun mid => checkAll mid false
#guard truncated.all fun mid => (List.range 25).all fun before => checkInput (mkInput before mid 0) false

/-! Long ASCII input with one non-ASCII byte at each offset -/

#guard (List.range 200).all fun before =>
  checkInput (mkInput before [] (199 - before)) true &&
  checkInput (mkInput before [0xCE, 0xBB] (198 - before)) true &&
  checkInput (mkInput before [0x80] (199 - before)) false
