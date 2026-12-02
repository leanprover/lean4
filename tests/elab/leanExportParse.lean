import LeanExport.Parse

/-!
Tests that the `LeanExport` NDJSON reader rejects malformed lines: trailing bytes after the JSON
object, objects with duplicate or unknown keys, literals that denote no value (#16877), a missing
header, and an index of a name, level or expression that is not the next one.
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

-- Literals that denote no value (#16877)

/-- error: line 2: string escapes a surrogate without its pair (byte 17) -/
#guard_msgs in
#eval parse ["{\"ie\":0,\"strVal\":\"\\ud800\"}"]

/-- error: line 2: malformed natVal literal (byte 17) -/
#guard_msgs in
#eval parse ["{\"ie\":0,\"natVal\":\"1_0\"}"]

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
