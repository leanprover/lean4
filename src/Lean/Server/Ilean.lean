/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Data.Lsp.Internal
public import Lean.Data.Json.FromToJson.Basic
import Std.Data.HashMap.Basic
import Init.Data.ByteArray.Extra
import Init.While

/-!
# Module artifacts (`.ilean` files)

`lean -i` writes one `.ilean` file for each module. It holds the references of the module to
global constants, the ranges of its declarations and its direct imports. The language server copies
this data into its reference index.

## Binary format, version 7

All integers are little-endian, because libraries with `platformIndependent` share artifacts
between platforms. Positions are 32-bit; larger values are clamped.

Header (32 bytes):
- magic (8 bytes): `ileanbin`
- format version (u32): 7
- reserved (u32): 0
- content hash (u64): `ByteArray.hash` of the body
- body size (u64)

Body:
- string table: count (u32), then for each string its size in bytes (u32) and its UTF-8 bytes
- module name: string index (u32)
- imports: count (u32), then for each import its module name (u32) and its flags (u32):
  bit 0 `private`, bit 1 `all`, bit 2 `meta`
- idents: count (u32), then for each ident its kind (u32, 0 for a constant and 1 for a local
  variable), its module name (u32) and its name (u32)
- references: count (u32), then for each reference its ident index (u32), its flags (u32, bit 0 for
  a definition), its range (4 × u32: start line, start character, end line, end character) and its
  parent declaration (u32 string index, or `0xFFFFFFFF` for none)
- declarations: count (u32), then for each declaration its name (u32), its range (4 × u32) and its
  selection range (4 × u32)

The language server reads only the header of a changed artifact to find out whether it already has
the content of the artifact.
-/

namespace Lean.Server
open Lsp

/-- The content of a module artifact. -/
public structure Ilean where
  /-- Name of the module that this data has been collected for. -/
  module : Name
  /-- Direct imports of the module. -/
  directImports : Array Lsp.ImportInfo
  /-- All references of this module. -/
  references : Lsp.ModuleRefs
  /-- All declarations of this module. -/
  decls : Lsp.Decls
deriving FromJson

namespace Ilean

/--
The format version of module artifacts. The previous stage writes the artifacts of core, so after a
change of the version, they have the old version until the next update of stage0. Until then, the
install of the toolchain writes no base file for core (`lean --ilean-index` exits with code 2) and
ships the `.ilean` files instead. The tests that need the artifacts of core do not run in that time
(`skip_unless_core_artifacts_are_current` in `tests/util.sh`).
-/
public def formatVersion : UInt32 := 7

/-- The magic value at the start of each module artifact. -/
public def magic : ByteArray := "ileanbin".toUTF8

/-- The size of the header of a module artifact in bytes. -/
public def headerSize : Nat := 32

/-- The header of a module artifact. -/
public structure Header where
  /-- The format version of the module artifact with this header (`Ilean.formatVersion`). -/
  version : UInt32
  /-- `ByteArray.hash` of the body of the module artifact with this header. -/
  contentHash : UInt64
  /-- The size in bytes of the body of the module artifact with this header. -/
  bodySize : UInt64
deriving Inhabited, BEq, Repr

/-- Reasons why a module artifact cannot be read. -/
public inductive ReadError where
  /--
  A module artifact (`.ilean` file) does not start with `Ilean.magic`, for example because it is a
  JSON artifact.
  -/
  | badMagic
  /--
  A module artifact (`.ilean` file) has the format version `version`, which is not
  `Ilean.formatVersion`.
  -/
  | badVersion (version : UInt32)
  /-- The size of a module artifact (`.ilean` file) differs from the size that its header gives. -/
  | truncated
  /--
  The body of a module artifact (`.ilean` file) does not match the content hash in its header, for
  example because a writer is not done yet.
  -/
  | hashMismatch
  /-- The body of a module artifact (`.ilean` file) is malformed. `msg` says where. -/
  | malformed (msg : String)
deriving Inhabited, BEq, Repr

public instance : ToString ReadError where
  toString
    | .badMagic => "not a binary .ilean file"
    | .badVersion v => s!"unsupported .ilean format version {v} (expected {formatVersion})"
    | .truncated => "truncated .ilean file"
    | .hashMismatch => ".ilean content does not match its hash"
    | .malformed msg => s!"malformed .ilean file: {msg}"

/-! ## Encoding -/

@[inline]
def clampU32 (n : Nat) : UInt32 := if n < 4294967295 then n.toUInt32 else 4294967295

def noString : UInt32 := 0xFFFFFFFF

/-- The state of the encoder of the body of a module artifact: the string table so far. -/
structure Encoder where
  /-- The index in `Encoder.table` of each string of the string table of the encoder. -/
  strings : Std.HashMap String UInt32 := {}
  /-- The strings of the string table of the encoder, in index order. -/
  table : Array String := #[]

/-- A string in the string table of an encoder (`Encoder.intern`). -/
structure InternedString where
  /-- The index of an interned string in the string table of `encoder`. -/
  index : UInt32
  /-- The encoder whose string table contains the interned string. -/
  encoder : Encoder

@[inline]
def Encoder.intern (enc : Encoder) (s : String) : InternedString :=
  match enc.strings[s]? with
  | some index => { index, encoder := enc }
  | none =>
    let index := enc.table.size.toUInt32
    { index, encoder := { strings := enc.strings.insert s index, table := enc.table.push s } }

@[inline]
def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push v.toUInt8 |>.push (v >>> 8).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 24).toUInt8

@[inline]
def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32 (pushU32 b v.toUInt32) (v >>> 32).toUInt32

@[inline]
def pushNat (b : ByteArray) (n : Nat) : ByteArray := pushU32 b (clampU32 n)

@[inline]
def pushRange (b : ByteArray) (r : Lsp.Range) : ByteArray :=
  pushNat (pushNat (pushNat (pushNat b r.start.line) r.start.character) r.end.line) r.end.character

/-- Encodes the body of a module artifact. -/
public def encodeBody (ilean : Ilean) : ByteArray := Id.run do
  let mut enc : Encoder := {}
  let { index := moduleIdx, encoder := enc' } := enc.intern ilean.module.toString
  enc := enc'
  let mut imports := ByteArray.empty
  for i in ilean.directImports do
    let { index := idx, encoder := enc' } := enc.intern i.module
    enc := enc'
    let flags : UInt32 :=
      (if i.isPrivate then 1 else 0) ||| (if i.isAll then 2 else 0) ||| (if i.isMeta then 4 else 0)
    imports := pushU32 (pushU32 imports idx) flags
  let mut idents := ByteArray.empty
  let mut identCount : UInt32 := 0
  let mut refs := ByteArray.empty
  let mut refCount : UInt32 := 0
  for (ident, info) in ilean.references do
    let (kind, m, n) :=
      match ident with
      | .const m n => ((0 : UInt32), m, n)
      | .fvar m n => (1, m, n)
    let { index := mIdx, encoder := enc' } := enc.intern m
    let { index := nIdx, encoder := enc' } := enc'.intern n
    enc := enc'
    idents := pushU32 (pushU32 (pushU32 idents kind) mIdx) nIdx
    let locs :=
      match info.definition? with
      | some d => #[(d, true)] ++ info.usages.map (·, false)
      | none => info.usages.map (·, false)
    for (loc, isDef) in locs do
      let mut parent := noString
      if let some p := loc.parentDecl? then
        let { index := pIdx, encoder := enc' } := enc.intern p
        enc := enc'
        parent := pIdx
      refs := pushU32 (pushU32 refs identCount) (if isDef then 1 else 0)
      refs := pushU32 (pushRange refs loc.range) parent
      refCount := refCount + 1
    identCount := identCount + 1
  let mut decls := ByteArray.empty
  let mut declCount : UInt32 := 0
  for (name, info) in ilean.decls do
    let { index := idx, encoder := enc' } := enc.intern name
    enc := enc'
    decls := pushRange (pushRange (pushU32 decls idx) info.range) info.selectionRange
    declCount := declCount + 1
  let mut out := pushU32 .empty enc.table.size.toUInt32
  for s in enc.table do
    let bytes := s.toUTF8
    out := pushU32 out bytes.size.toUInt32 ++ bytes
  out := pushU32 out moduleIdx
  out := pushU32 out ilean.directImports.size.toUInt32 ++ imports
  out := pushU32 out identCount ++ idents
  out := pushU32 out refCount ++ refs
  out := pushU32 out declCount ++ decls
  return out

/-- Encodes the header for `body`. -/
public def encodeHeader (body : ByteArray) : ByteArray :=
  let b := magic
  let b := pushU32 b formatVersion
  let b := pushU32 b 0
  let b := pushU64 b body.hash
  pushU64 b body.size.toUInt64

/-- Encodes a module artifact. -/
public def encode (ilean : Ilean) : ByteArray :=
  let body := encodeBody ilean
  encodeHeader body ++ body

/-! ## Decoding -/

@[inline]
def readU32 (b : ByteArray) (pos : Nat) : UInt32 :=
  b[pos]!.toUInt32 ||| (b[pos + 1]!.toUInt32 <<< 8) ||| (b[pos + 2]!.toUInt32 <<< 16)
    ||| (b[pos + 3]!.toUInt32 <<< 24)

@[inline]
def readU64 (b : ByteArray) (pos : Nat) : UInt64 :=
  (readU32 b pos).toUInt64 ||| ((readU32 b (pos + 4)).toUInt64 <<< 32)

/-- Decodes the header at the start of `b`. -/
public def decodeHeader (b : ByteArray) : Except ReadError Header := do
  if b.size < headerSize then
    -- A start of the header, also an empty file, is a file that its writer has not finished.
    let prefixSize := min b.size magic.size
    if b.extract 0 prefixSize != magic.extract 0 prefixSize then
      throw .badMagic
    throw .truncated
  if b.extract 0 magic.size != magic then
    throw .badMagic
  let version := readU32 b 8
  if version != formatVersion then
    throw <| .badVersion version
  return { version, contentHash := readU64 b 16, bodySize := readU64 b 24 }

/-- The state of the decoder of a module artifact: its bytes and the read position. -/
structure Decoder where
  /-- The bytes of the module artifact that the decoder reads. -/
  b : ByteArray
  /-- The offset in `Decoder.b` of the next byte that the decoder reads. -/
  pos : Nat

abbrev DecodeM := StateT Decoder (Except ReadError)

@[inline]
def need (n : Nat) (what : String) : DecodeM Unit := do
  let d ← get
  if d.pos + n > d.b.size then
    throw <| .malformed s!"{what} extends past the end of the file"

@[inline]
def u32 (what : String) : DecodeM UInt32 := do
  need 4 what
  let d ← get
  set { d with pos := d.pos + 4 }
  return readU32 d.b d.pos

/-- Reads a count and checks that `count * recordSize` bytes follow it. -/
@[inline]
def count (recordSize : Nat) (what : String) : DecodeM Nat := do
  let n := (← u32 what).toNat
  need (n * recordSize) what
  return n

/-- Decodes the body of a module artifact. -/
public def decodeBody (body : ByteArray) : Except ReadError Ilean := do
  let (ilean, _) ← go.run { b := body, pos := 0 }
  return ilean
where
  go : DecodeM Ilean := do
    let stringCount ← count 4 "string table"
    let mut strings : Array String := Array.mkEmpty stringCount
    for _ in [0:stringCount] do
      let size := (← u32 "string").toNat
      need size "string"
      let d ← get
      let some s := String.fromUTF8? (d.b.extract d.pos (d.pos + size))
        | throw <| .malformed "string is not valid UTF-8"
      set { d with pos := d.pos + size }
      strings := strings.push s
    let module := (← lookupString strings (← u32 "module name") "module name").toName
    let importCount ← count 8 "imports"
    let mut directImports := Array.mkEmpty importCount
    for _ in [0:importCount] do
      let m ← lookupString strings (← u32 "import") "import"
      let flags ← u32 "import"
      directImports :=
        directImports.push {
          module := m
          isPrivate := flags &&& 1 != 0
          isAll := flags &&& 2 != 0
          isMeta := flags &&& 4 != 0
        }
    let identCount ← count 12 "idents"
    let mut idents : Array RefIdent := Array.mkEmpty identCount
    for _ in [0:identCount] do
      let kind ← u32 "ident"
      let m ← lookupString strings (← u32 "ident") "ident"
      let n ← lookupString strings (← u32 "ident") "ident"
      match kind with
      | 0 => idents := idents.push (.const m n)
      | 1 => idents := idents.push (.fvar m n)
      | _ => throw <| .malformed s!"ident has an invalid kind {kind}"
    let refCount ← count 28 "references"
    let mut infos : Array Lsp.RefInfo :=
      Array.replicate identCount { definition? := none, usages := #[] }
    for _ in [0:refCount] do
      let identIdx := (← u32 "reference").toNat
      let flags ← u32 "reference"
      let range ← readRange
      let parentIdx ← u32 "reference"
      let parent? ←
        if parentIdx == noString then
          pure none
        else
          some <$> lookupString strings parentIdx "parent"
      if identIdx ≥ identCount then
        throw <| .malformed s!"reference has an invalid ident index {identIdx}"
      let loc := RefInfo.Location.mk range parent?
      infos :=
        infos.modify identIdx fun info =>
          if flags &&& 1 != 0 then {
            info with
            definition? := some loc
          }
          else {
            info with
            usages := info.usages.push loc
          }
    let mut references : Lsp.ModuleRefs := {}
    for ident in idents, info in infos do
      references := Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) references ident info
    let declCount ← count 36 "declarations"
    let mut decls : Lsp.Decls := {}
    for _ in [0:declCount] do
      let name ← lookupString strings (← u32 "declaration") "declaration"
      let r ← readRange
      let s ← readRange
      decls :=
        Std.TreeMap.insert (α := String) (β := DeclInfo) decls name {
          rangeStartPosLine := r.start.line
          rangeStartPosCharacter := r.start.character
          rangeEndPosLine := r.end.line
          rangeEndPosCharacter := r.end.character
          selectionRangeStartPosLine := s.start.line
          selectionRangeStartPosCharacter := s.start.character
          selectionRangeEndPosLine := s.end.line
          selectionRangeEndPosCharacter := s.end.character
        }
    if (← get).pos != body.size then
      throw <| .malformed "unexpected data after the declarations"
    return { module, directImports, references, decls }
  @[inline] lookupString (strings : Array String) (index : UInt32) (what : String) : DecodeM String := do
    let some string := strings[index.toNat]?
      | throw <| .malformed s!"{what} has an invalid string index {index}"
    return string
  @[inline] readRange : DecodeM Lsp.Range := do
    let sl ← u32 "range"
    let sc ← u32 "range"
    let el ← u32 "range"
    let ec ← u32 "range"
    return ⟨⟨sl.toNat, sc.toNat⟩, ⟨el.toNat, ec.toNat⟩⟩

/-- A decoded module artifact (`Ilean.decode`): its header and its module data. -/
public structure Decoded where
  /-- The header of a decoded module artifact. -/
  header : Header
  /-- The module data of a decoded module artifact, from the body of the artifact. -/
  ilean : Ilean

/--
Decodes a module artifact: checks the header, the size and the content hash, and then decodes
the body.
-/
public def decode (b : ByteArray) : Except ReadError Decoded := do
  let header ← decodeHeader b
  if b.size.toUInt64 != headerSize.toUInt64 + header.bodySize then
    throw .truncated
  let body := b.extract headerSize b.size
  if body.hash != header.contentHash then
    throw .hashMismatch
  return { header, ilean := ← decodeBody body }

/-! ## Files -/

/--
Reads the header of the module artifact at `path`. Returns an error if the header is not valid.
-/
public def readHeader (path : System.FilePath) : IO (Except ReadError Header) := do
  return decodeHeader (← IO.FS.readBinFileShared path headerSize.toUInt64)

/--
Reads and decodes the module artifact at `path`. A writer can replace the file meanwhile, also on
Windows.
-/
public def read (path : System.FilePath) : IO (Except ReadError Decoded) := do
  return decode (← IO.FS.readBinFileShared path)

/--
Writes the module artifact for `ilean` to `path`. Writes a temporary file first and then replaces
`path` with it, so that readers never see a partly written file.
-/
public def write (path : System.FilePath) (ilean : Ilean) : IO Unit := do
  let tmp := path.addExtension s!"tmp.{← IO.Process.getPID}"
  try
    -- The flush reports a failed write, for example on a full disk. Without it, the close of the
    -- handle drops the error, and the rename publishes an empty or cut file.
    IO.FS.withFile tmp .write fun h => do
      h.write (encode ilean)
      h.flush
    IO.FS.replaceFile tmp path
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e

end Ilean

end Lean.Server
