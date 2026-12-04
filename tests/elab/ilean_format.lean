import Lean.Server.Ilean
import Lean.Server.Test.Basic

/-!
Tests the binary format of module artifacts (`.ilean` files): the round trip of the encoder and the
decoder, the header, and the errors for foreign, truncated, changed and malformed files. Also tests
that `lean -i` writes this format.
-/

open Lean Server Lsp

def loc (sl sc el ec : Nat) (parent? : Option String := none) : RefInfo.Location :=
  .mk ⟨⟨sl, sc⟩, ⟨el, ec⟩⟩ parent?

def mkRefs (l : List (RefIdent × Lsp.RefInfo)) : ModuleRefs :=
  l.foldl (init := {}) fun m (k, v) => Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) m k v

def mkDecls (l : List (String × DeclInfo)) : Decls :=
  l.foldl (init := {}) fun m (k, v) => Std.TreeMap.insert (α := String) (β := DeclInfo) m k v

def sample : Ilean where
  module := `Foo.Bar
  directImports := #[
    { module := "Init", isPrivate := false, isAll := false, isMeta := false },
    { module := "Foo.Baz", isPrivate := true, isAll := true, isMeta := true },
    { module := "Foo.Baz", isPrivate := false, isAll := false, isMeta := true }
  ]
  references :=
    mkRefs [
      (
        .const "Foo.Bar" "Foo.f",
        {
          definition? := some (loc 3 4 3 5)
          usages := #[loc 10 2 10 3 "Foo.g", loc 11 2 11 3 "Foo.g"]
        }
      ),
      (.const "Init.Prelude" "Nat", { definition? := none, usages := #[loc 3 8 3 11 "Foo.f"] }),
      (.fvar "Foo.Bar" "_uniq.12", { definition? := some (loc 5 0 5 1 "Foo.f"), usages := #[] }),
      (
        .const "Foo.Bar" "«weird name».α",
        { definition? := some (loc 4294967296 0 0 0), usages := #[] }
      )
    ]
  decls :=
    mkDecls [(
      "Foo.f",
      {
        rangeStartPosLine := 3
        rangeStartPosCharacter := 0
        rangeEndPosLine := 4
        rangeEndPosCharacter := 9
        selectionRangeStartPosLine := 3
        selectionRangeStartPosCharacter := 4
        selectionRangeEndPosLine := 3
        selectionRangeEndPosCharacter := 5
      }
    )]

def showIlean (i : Ilean) : String := Id.run do
  let mut out := s!"module {i.module}\n"
  for imp in i.directImports do
    out :=
      out ++ s!"import {imp.module} private={imp.isPrivate} all={imp.isAll} meta={imp.isMeta}\n"
  for (ident, info) in i.references do
    let showLoc (l : RefInfo.Location) :=
      s!"{l.startPosLine}:{l.startPosCharacter}-{l.endPosLine}:{l.endPosCharacter} {l.parentDecl?}"
    let ident :=
      match ident with
      | .const m n => s!"const {m} {n}"
      | .fvar m n => s!"fvar {m} {n}"
    out := out ++ s!"{ident}: def {info.definition?.map showLoc}, uses {info.usages.map showLoc}\n"
  for (name, d) in i.decls do
    out :=
      out ++ s!"decl {name} {d.rangeStartPosLine}:{d.rangeStartPosCharacter}-{d.rangeEndPosLine}:\
        {d.rangeEndPosCharacter} \
        {d.selectionRangeStartPosLine}:{d.selectionRangeStartPosCharacter}-\
        {d.selectionRangeEndPosLine}\
        :{d.selectionRangeEndPosCharacter}\n"
  return out

def roundTrip : IO Unit := do
  let b := sample.encode
  let .ok { header, ilean := decoded } := Ilean.decode b
    | throw <| .userError "decode failed"
  IO.println s!"header ok: \
    {header.version == Ilean.formatVersion && header.bodySize + 32 == b.size.toUInt64}"
  IO.print (showIlean decoded)
  IO.println s!"stable: {decoded.encode == b}"

/--
info: header ok: true
module Foo.Bar
import Init private=false all=false meta=false
import Foo.Baz private=true all=true meta=true
import Foo.Baz private=false all=false meta=true
const Foo.Bar Foo.f: def (some (3:4-3:5 none)), uses #[10:2-10:3 (some Foo.g), 11:2-11:3 (some Foo.g)]
const Foo.Bar «weird name».α: def (some (4294967295:0-0:0 none)), uses #[]
const Init.Prelude Nat: def none, uses #[3:8-3:11 (some Foo.f)]
fvar Foo.Bar _uniq.12: def (some (5:0-5:1 (some Foo.f))), uses #[]
decl Foo.f 3:0-4:9 3:4-3:5
stable: true
-/
#guard_msgs in
#eval roundTrip

/--
Pins the bytes of the artifact format: the size and the hash of the encoding of `sample`, and the
content hash in its header. Other numbers mean that the encoder writes other bytes for the same
module data. Then `Ilean.formatVersion` needs a new value, because readers of the old version
would read the new bytes in the wrong way. The format version is a part of the bytes, so a new
version also gives other numbers here.
-/
def pinnedBytes : IO Unit := do
  let b := sample.encode
  let .ok header := Ilean.decodeHeader b
    | throw <| .userError "decodeHeader failed"
  IO.println s!"size {b.size}, hash {hash b}, content hash {header.contentHash}"

/-- info: size 436, hash 12963726438346258017, content hash 5646634914272135402 -/
#guard_msgs in
#eval pinnedBytes

/-- `ok`, or the text of the error of `r`, without the number of the current format version. -/
def showResult (r : Except Ilean.ReadError Ilean.Decoded) : String :=
  match r with
  | .ok _ => "ok"
  | .error e =>
    (toString e).replace s!"(expected {Ilean.formatVersion})" "(expected the current one)"

def setByte (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray := b.set! i v

def errors : IO Unit := do
  let b := sample.encode
  IO.println (showResult (Ilean.decode "{\"module\":\"Foo\"}".toUTF8))
  IO.println (showResult (Ilean.decode (b.extract 0 (b.size - 1))))
  IO.println (showResult (Ilean.decode (b.extract 0 20)))
  -- a start of the magic value and an empty file, as of a writer that has not finished
  IO.println (showResult (Ilean.decode (b.extract 0 5)))
  IO.println (showResult (Ilean.decode ByteArray.empty))
  IO.println (showResult (Ilean.decode (setByte b 8 6)))
  IO.println (showResult (Ilean.decode (setByte b (b.size - 1) (b[b.size - 1]! + 1))))
  -- a well-formed header with a malformed body: the module name refers to a missing string
  let body := ByteArray.mk #[0, 0, 0, 0, 7, 0, 0, 0]
  IO.println (showResult (Ilean.decode (Ilean.encodeHeader body ++ body)))
  -- a count that extends past the end
  let body := ByteArray.mk #[255, 255, 255, 255]
  IO.println (showResult (Ilean.decode (Ilean.encodeHeader body ++ body)))

/--
info: not a binary .ilean file
truncated .ilean file
truncated .ilean file
truncated .ilean file
truncated .ilean file
unsupported .ilean format version 6 (expected the current one)
.ilean content does not match its hash
malformed .ilean file: module name has an invalid string index 7
malformed .ilean file: string table extends past the end of the file
-/
#guard_msgs in
#eval errors

def files : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "Foo.ilean"
    sample.write path
    let .ok header ← Ilean.readHeader path
      | throw <| .userError "readHeader failed"
    let .ok { header := header', ilean := decoded } ← Ilean.read path
      | throw <| .userError "read failed"
    IO.println s!"header: {header == header'}, module: {decoded.module}"
    -- no temporary files stay behind
    IO.println s!"files: {(← dir.readDir).map (·.fileName)}"
    -- `lean -i` writes the binary format
    let src := dir / "Test.lean"
    IO.FS.writeFile src
      "def foo : Nat := 1\
        \ntheorem bar : foo = 1 := rfl\n"
    let out := dir / "Test.ilean"
    let r ←
      IO.Process.output {
        cmd := (← IO.appPath).toString
        args := #["-i", out.toString, src.toString]
      }
    unless r.exitCode == 0 do
      throw <| .userError s!"lean -i failed: {r.stderr}"
    let .ok { ilean, .. } ← Ilean.read out
      | throw <| .userError "reading the output of `lean -i` failed"
    IO.println s!"lean -i: {ilean.decls.toList.map (·.1)}"

in_test_run
/--
info: header: true, module: Foo.Bar
files: #[Foo.ilean]
lean -i: [bar, foo]
-/
#guard_msgs in
#eval files
