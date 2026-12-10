import LeanExport.Parse

/-!
Tests that the `LeanExport` NDJSON reader rejects malformed lines: trailing bytes after the JSON
object, objects with duplicate or unknown keys (including the `isReflexive` of format 3.1.0) or
missing keys (including the `isUnsafe` of an `opaque`), literals that denote no value (#16877), a
missing header, and an index of a name, level or expression that is not the next one. Also tests
that `natVal` literals of any length read as their value, and the hex encoding of byte array
literals.
-/

def parseBytes (input : ByteArray) : IO Unit := do
  let buf ← IO.mkRef { data := input : IO.FS.Stream.Buffer }
  let env ← LeanExport.parseStream (.ofBuffer buf)
  IO.println s!"ok: {env.constOrder}"

def parse (lines : List String) : IO Unit :=
  parseBytes (String.intercalate "\n" ("{\"meta\":{}}" :: lines) ++ "\n").toUTF8

/-- info: ok: #[] -/
#guard_msgs in
#eval parse [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"il\":1,\"succ\":0}",
  "{\"ie\":0,\"sort\":1}"]

/-- info: ok: #[a] -/
#guard_msgs in
#eval parse [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"il\":1,\"succ\":0}",
  "{\"ie\":0,\"sort\":1}",
  "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"]

-- Trailing bytes after the object

/-- error: line 2: trailing bytes after the record (byte 35) -/
#guard_msgs in
#eval parse ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}} x"]

/-- error: line 2: trailing bytes after the record (byte 34) -/
#guard_msgs in
#eval parse ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}{\"in\":2,\"str\":{\"pre\":0,\"str\":\"b\"}}"]

-- Duplicate object keys

/-- error: line 2: duplicate key (byte 8) -/
#guard_msgs in
#eval parse ["{\"in\":1,\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}"]

/-- error: line 2: duplicate key (byte 23) -/
#guard_msgs in
#eval parse ["{\"in\":1,\"str\":{\"pre\":0,\"pre\":1,\"str\":\"a\"}}"]

-- Keys are compared after unescaping.
/-- error: line 2: duplicate key (byte 23) -/
#guard_msgs in
#eval parse ["{\"in\":1,\"str\":{\"pre\":0,\"\\u0070re\":1,\"str\":\"a\"}}"]

-- Indices must be dense and in order

/-- error: line 2: Name index 0 out of order, expected 1 -/
#guard_msgs in
#eval parse ["{\"in\":0,\"str\":{\"pre\":0,\"str\":\"a\"}}"]

/-- error: line 3: Name index 1 out of order, expected 2 -/
#guard_msgs in
#eval parse [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"b\"}}"]

/-- error: line 2: Level index 0 out of order, expected 1 -/
#guard_msgs in
#eval parse ["{\"il\":0,\"succ\":0}"]

/-- error: line 3: Level index 1 out of order, expected 2 -/
#guard_msgs in
#eval parse [
  "{\"il\":1,\"succ\":0}",
  "{\"il\":1,\"succ\":1}"]

/-- error: line 3: Expr index 0 out of order, expected 1 -/
#guard_msgs in
#eval parse [
  "{\"ie\":0,\"bvar\":0}",
  "{\"ie\":0,\"bvar\":1}"]

/-- error: line 2: Expr index 1 out of order, expected 0 -/
#guard_msgs in
#eval parse ["{\"ie\":1,\"bvar\":0}"]

-- Unknown and missing keys

/-- error: line 2: unknown key (byte 33) -/
#guard_msgs in
#eval parse ["{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\",\"extra\":0}}"]

/-- error: line 5: missing key (byte 44) -/
#guard_msgs in
#eval parse [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"il\":1,\"succ\":0}",
  "{\"ie\":0,\"sort\":1}",
  "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0}}"]

-- `isUnsafe` of an `opaque` is required.

def opaqueLines (isUnsafe : String) : List String := [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
  "{\"il\":1,\"succ\":0}",
  "{\"ie\":0,\"sort\":1}",
  "{\"opaque\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"all\":[1]" ++
    isUnsafe ++ "}}"]

/-- info: ok: #[a] -/
#guard_msgs in
#eval parse (opaqueLines ",\"isUnsafe\":false")

/-- error: line 5: missing key (byte 65) -/
#guard_msgs in
#eval parse (opaqueLines "")

-- An inductive type carries the feature flags of format 3.2.0; `isReflexive` (format 3.1.0) is
-- an unknown key.

def inductiveLines (flags : String) : List String := [
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}",
  "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"rec\"}}",
  "{\"il\":1,\"succ\":0}",
  "{\"ie\":0,\"sort\":1}",
  "{\"inductive\":{\"ctors\":[],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false," ++
    "\"levelParams\":[],\"name\":2,\"numIndices\":0,\"numMinors\":0,\"numMotives\":1," ++
    "\"numParams\":0,\"rules\":[],\"type\":0}],\"types\":[{\"all\":[1],\"ctors\":[]," ++
    "\"isRec\":false," ++ flags ++ "\"isUnsafe\":false,\"levelParams\":[],\"name\":1," ++
    "\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}"]

def flags320 : String :=
  "\"isImpredicative\":false,\"isK\":false,\"hasProjections\":false,\"hasEta\":false," ++
  "\"hasLargeElim\":true,"

/-- info: ok: #[T, T.rec] -/
#guard_msgs in
#eval parse (inductiveLines flags320)

/-- error: line 6: unknown key (byte 222) -/
#guard_msgs in
#eval parse (inductiveLines "\"isReflexive\":false,")

/-- error: line 6: unknown key (byte 222) -/
#guard_msgs in
#eval parse (inductiveLines ("\"isReflexive\":false," ++ flags320))

/-- error: line 6: missing key (byte 390) -/
#guard_msgs in
#eval parse (inductiveLines
  "\"isImpredicative\":false,\"isK\":false,\"hasProjections\":false,\"hasEta\":false,")

-- Literals that denote no value (#16877)

/-- error: line 2: string escapes a surrogate without its pair (byte 17) -/
#guard_msgs in
#eval parse ["{\"ie\":0,\"strVal\":\"\\ud800\"}"]

/-- error: line 2: malformed natVal literal (byte 17) -/
#guard_msgs in
#eval parse ["{\"ie\":0,\"natVal\":\"1_0\"}"]

/-- error: line 2: malformed natVal literal (byte 17) -/
#guard_msgs in
#eval parse ["{\"ie\":0,\"natVal\":\"12345678901234567890_12345678901234567890\"}"]

/-- error: line 2: string is not valid UTF-8 (byte 17) -/
#guard_msgs in
#eval parseBytes ("{\"meta\":{}}\n{\"ie\":0,\"strVal\":\"".toUTF8 ++ ⟨#[0xff]⟩ ++ "\"}\n".toUTF8)

-- A surrogate pair is one character.

/-- info: ok: #[] -/
#guard_msgs in
#eval parse ["{\"ie\":0,\"strVal\":\"\\ud83d\\ude00\"}"]

-- The header

/-- error: line 1: the first line must be the `meta` header -/
#guard_msgs in
#eval parseBytes "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n".toUTF8

/-- error: line 2: the `meta` header may only be the first line -/
#guard_msgs in
#eval parse ["{\"meta\":{}}"]

-- Metadata is read, and its data dropped; the last line need not end in a newline.

/-- info: ok: #[] -/
#guard_msgs in
#eval parseBytes ("{\"meta\":{}}\n{\"ie\":0,\"bvar\":0}\n" ++
  "{\"ie\":1,\"mdata\":{\"data\":{\"borrowed\":\"Lean.DataValue.ofBool true\"},\"expr\":0}}").toUTF8

-- Byte array literals are lowercase hex

/-- info: ok: #[] -/
#guard_msgs in
#eval parse [
  "{\"ie\":0,\"byteArrayVal\":\"00ff7a\"}",
  "{\"ie\":1,\"byteArrayVal\":\"\"}"]

/-- error: line 2: malformed byteArrayVal literal (byte 23) -/
#guard_msgs in
#eval parse ["{\"ie\":0,\"byteArrayVal\":\"00FF\"}"]

/-- error: line 2: malformed byteArrayVal literal (byte 23) -/
#guard_msgs in
#eval parse ["{\"ie\":0,\"byteArrayVal\":\"0\"}"]

-- `natVal` literals of any length, around the 18-digit machine-word limit and well beyond it

def natValOf (digits : String) : IO Nat := do
  let input := String.intercalate "\n" [
    "{\"meta\":{}}",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}",
    "{\"ie\":0,\"natVal\":\"" ++ digits ++ "\"}",
    "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"] ++ "\n"
  let buf ← IO.mkRef { data := input.toUTF8 : IO.FS.Stream.Buffer }
  let env ← LeanExport.parseStream (.ofBuffer buf)
  match env.constMap[`a]!.type with
  | .lit (.natVal n) => return n
  | _ => throw <| IO.userError "not a natVal"

/-- The digits `123456789012…` up to length `k`. -/
def digitPattern (k : Nat) : String :=
  String.ofList ((List.range k).map fun j => Char.ofNat (48 + (j + 1) % 10))

/-- info: [] -/
#guard_msgs in
#eval show IO _ from do
  let mut bad := #[]
  for k in [1, 2, 17, 18, 19, 20, 35, 36, 37, 38, 73, 100, 1000, 10000] do
    let ds := digitPattern k
    unless (← natValOf ds) == ds.toNat! do bad := bad.push (k, "pattern")
    unless (← natValOf ("1" ++ "".pushn '0' (k - 1))) == 10 ^ (k - 1) do bad := bad.push (k, "pow")
    unless (← natValOf ("".pushn '9' k)) == 10 ^ k - 1 do bad := bad.push (k, "nines")
    -- with an escape, the literal is decoded first
    unless (← natValOf ("\\u0031" ++ "".pushn '0' (k - 1))) == 10 ^ (k - 1) do
      bad := bad.push (k, "escaped")
  return bad.toList
