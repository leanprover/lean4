import Std.Path.Filename

/-!
Tests for the foundations of `Std.Path` (`Std.Path.Internal.Bytes`, `Std.Path.Component`,
`Std.Path.Filename`): the drive-letter volume predicate, `Path.Anchor.ofWindows`, building a
`Filename` or `Extension` (whose constructors are private), names that are not valid UTF-8 or WTF-8,
the name operations on a `Filename`, ordering, `Repr` output, and the allocation-free
`Internal.isReservedDeviceName` against an allocating reference definition.
-/

open Std

-- ---------------------------------------------------------------------------
-- Section: drive-letter volumes
-- ---------------------------------------------------------------------------

section DriveVolume

-- A bare drive letter is the only volume that leaves the anchor relative, and byte inspection is
-- all it takes to spot one.
#guard Path.Internal.isDrivePrefix "C:".toByteArray = true
#guard Path.Internal.isDrivePrefix "c:".toByteArray = true
#guard Path.Internal.isDrivePrefix "\\\\server\\share".toByteArray = false
#guard Path.Internal.isDrivePrefix "\\\\?\\C:\\foo".toByteArray = false
-- not a drive letter: wrong length, or not a letter
#guard Path.Internal.isDrivePrefix "C:\\".toByteArray = false
#guard Path.Internal.isDrivePrefix "1:".toByteArray = false

end DriveVolume

-- ---------------------------------------------------------------------------
-- Section: Anchor as the sole carrier of platform flavour
-- ---------------------------------------------------------------------------

section AnchorModel

-- `Anchor.ofWindows` maps the degenerate combination onto `relative`, so it is never built.
#guard Path.Anchor.ofWindows none false == Path.Anchor.relative
#guard Path.Anchor.ofWindows none true == Path.Anchor.windows none true
#guard Path.Anchor.ofWindows (some "C:".toByteArray) false
        == Path.Anchor.windows (some "C:".toByteArray) false

end AnchorModel

-- ---------------------------------------------------------------------------
-- Section: Filename.ofString? / ofString! / Extension.ofString? / ofString!
-- ---------------------------------------------------------------------------

section OfString

-- Filename.ofString?
#guard Path.Filename.ofString? "lean" = some (Path.Filename.ofString! "lean")
#guard Path.Filename.ofString? "" = none
#guard Path.Filename.ofString? "." = none
#guard Path.Filename.ofString? ".." = none
#guard Path.Filename.ofString? "a/b" = none
#guard Path.Filename.ofString? "a\\b" = none
#guard Path.Filename.ofString? "a\x00b" = none

-- Filename.ofString!
#guard Path.Filename.ofString! "lean" = Path.Filename.ofString! "lean"

-- Extension.ofString?
#guard Path.Extension.ofString? "lean" = some (Path.Extension.ofString! "lean")
#guard Path.Extension.ofString? "" = none
#guard Path.Extension.ofString? "a.b" = none
#guard Path.Extension.ofString? "a/b" = none
#guard Path.Extension.ofString? "a\\b" = none
#guard Path.Extension.ofString? "a\x00b" = none

-- Extension.ofString!
#guard Path.Extension.ofString! "lean" = Path.Extension.ofString! "lean"

end OfString

-- ---------------------------------------------------------------------------
-- Section: raw bytes
--
-- A component holds raw bytes, so a name that is not valid UTF-8 — which POSIX
-- permits — is still a valid name. Only the `String`-returning half of the API
-- decodes it, and that decoding is lossy.
-- ---------------------------------------------------------------------------

section RawBytes

-- "a\xffb": a lone 0xff begins no well-formed UTF-8 encoding.
private def illFormed : ByteArray := ⟨#[0x61, 0xff, 0x62]⟩

-- A name that is not valid UTF-8 is still a valid `Filename` and `Extension`.
#guard (Path.Filename.ofBytes? illFormed).isSome
#guard (Path.Extension.ofBytes? illFormed).isSome
#guard Path.Filename.ofBytes? ByteArray.empty = none
#guard Path.Filename.ofBytes? "a/b".toByteArray = none

end RawBytes

-- ---------------------------------------------------------------------------
-- Section: WTF-8 and byte-level edges
--
-- The section above covers a POSIX name that is not valid UTF-8. This one covers
-- what is left: Windows bytes are WTF-8, which encodes an unpaired surrogate that
-- UTF-8 has no encoding for at all, and the name checks, the byte-level order and
-- `Repr` have to hold up on names no `String` can carry.
-- ---------------------------------------------------------------------------

section Wtf8Edges

private def bs (s : String) : ByteArray := s.toByteArray

-- `ED A0 80` encodes U+D800, an unpaired surrogate: a legal Windows path that no
-- UTF-8 decoder accepts and no `String` can hold.
private def surrogate : ByteArray := ⟨#[0xed, 0xa0, 0x80]⟩

-- A lone continuation byte followed by a byte that begins no encoding at all.
private def loose : ByteArray := ⟨#[0x80, 0xfe]⟩

-- `Filename` and `Extension` police separators and the null byte, not encoding.
#guard (Path.Filename.ofBytes? surrogate).isSome
#guard (Path.Filename.ofBytes? (bs "a" ++ ⟨#[0x5c]⟩)).isNone
#guard (Path.Filename.ofBytes? (loose ++ ⟨#[0x00]⟩)).isNone
#guard (Path.Extension.ofBytes? (surrogate ++ ⟨#[0x2e]⟩)).isNone

-- Bytes compare unsigned, so `0x80` sorts above `0x7f` rather than below it, and a
-- proper prefix still sorts ahead of what extends it.
#guard compare (Path.Segment.normal ⟨#[0x80]⟩) (Path.Segment.normal ⟨#[0x7f]⟩) == .gt
#guard compare (Path.Segment.normal ⟨#[0xff]⟩) (Path.Segment.normal ⟨#[0x01]⟩) == .gt
#guard compare (Path.Segment.normal loose) (Path.Segment.normal (loose ++ bs "a")) == .lt

-- A `Repr` that cannot spell the bytes as a string literal falls back to the byte
-- array, so what it prints still rebuilds the value.
#guard (repr (Path.Segment.normal loose)).pretty ==
  "Std.Path.Segment.normal (ByteArray.mk #[128, 254])"
#guard (repr ((Path.Filename.ofBytes? loose).get!)).pretty ==
  "Std.Path.Filename.ofBytes! (ByteArray.mk #[128, 254])"

end Wtf8Edges

-- ---------------------------------------------------------------------------
-- Section: Filename name surgery
-- ---------------------------------------------------------------------------

section FilenameSurgery

open Path (Filename Extension)

private def fn (s : String) : Filename := Filename.ofString! s
private def ext (s : String) : Extension := Extension.ofString! s

#guard (fn "archive.tar.gz").fileStem == fn "archive.tar"
#guard (fn "Main.lean").fileStem == fn "Main"
#guard (fn "Makefile").fileStem == fn "Makefile"
#guard (fn ".gitignore").fileStem == fn ".gitignore"
-- A run of leading dots marks a dotfile and introduces no extension.
#guard (fn "..a").fileStem == fn "..a"

#guard (fn "foo.tar.gz").filePrefix == fn "foo"
#guard (fn ".hidden.tar.gz").filePrefix == fn ".hidden"
#guard (fn ".hidden").filePrefix == fn ".hidden"
#guard (fn ".gitignore").filePrefix == fn ".gitignore"
#guard (fn "a.b").filePrefix == fn "a"
-- A trailing `.` introduces no extension, so the name is its own prefix, as it is its own stem.
#guard (fn "a.").filePrefix == fn "a."
#guard (fn "a..").filePrefix == fn "a.."
#guard (fn "a.b.").filePrefix == fn "a.b."
-- A name with an extension is cut at its first `.` past the leading dots.
#guard (fn "a..b").filePrefix == fn "a"
#guard (fn "a.b..c").filePrefix == fn "a"

private def prefixNames : Array Filename := Id.run do
  let mut out := #[""]
  let mut all := #[]
  for _ in [0:5] do
    out := out.flatMap fun s => #["a", "b", "."].map (s ++ ·)
    all := all ++ out
  return all.filterMap Filename.ofString?

#guard prefixNames.size > 300
-- A name with no extension is its own prefix, and every prefix is a prefix of the stem.
#guard prefixNames.all fun f =>
  (f.extension?.isSome || f.filePrefix == f.fileStem) &&
    f.filePrefix.bytes == f.fileStem.bytes.extract 0 f.filePrefix.bytes.size

#guard (fn "Main.lean").extension? == some (ext "lean")
#guard (fn "archive.tar.gz").extension? == some (ext "gz")
#guard (fn "Makefile").extension? == none
#guard (fn ".gitignore").extension? == none
#guard (fn "a.").extension? == none
#guard (fn "Main.lean").hasExtension
#guard !(fn "Makefile").hasExtension

#guard (fn "archive.tar.gz").withExtension (ext "xz") == fn "archive.tar.xz"
#guard (fn "Makefile").withExtension (ext "txt") == fn "Makefile.txt"
#guard (fn "archive.tar").addExtension (ext "gz") == fn "archive.tar.gz"
#guard (fn "archive.tar.gz").removeExtension == fn "archive.tar"
#guard (fn "a.").removeExtension == fn "a"
-- A name whose extension cannot be removed without leaving `.` or `..` keeps it.
#guard (fn "..a").removeExtension == fn "..a"
#guard (fn "...").removeExtension == fn "..."
#guard (fn "Makefile").removeExtension == fn "Makefile"

#guard (fn "archive.tar.gz").withFileStem (fn "backup") == fn "backup.gz"
#guard (fn "Makefile").withFileStem (fn "GNUmakefile") == fn "GNUmakefile"

#guard (fn ".gitignore").isHidden
#guard !(fn "gitignore").isHidden

end FilenameSurgery

-- ---------------------------------------------------------------------------
-- Section: Ord, LT/LE
-- ---------------------------------------------------------------------------

section Ordering

-- Segments sort by kind, so the two special names come ahead of every ordinary one.
#guard compare Path.Segment.current Path.Segment.parent = .lt
#guard compare Path.Segment.parent (Path.Segment.normal "a".toByteArray) = .lt
#guard compare (Path.Segment.normal "a".toByteArray) (Path.Segment.normal "b".toByteArray) = .lt
-- a proper prefix sorts ahead of what extends it
#guard compare (Path.Segment.normal "a".toByteArray) (Path.Segment.normal "ab".toByteArray) = .lt
-- the ordinary names only a verbatim path produces stay distinct from the special segments
#guard compare Path.Segment.parent (Path.Segment.normal "..".toByteArray) = .lt

-- Anchors sort by kind, and two Windows anchors by volume and then by root.
#guard compare Path.Anchor.relative Path.Anchor.posix = .lt
#guard compare Path.Anchor.posix (Path.Anchor.ofWindows none true) = .lt
#guard compare (Path.Anchor.ofWindows (some "C:".toByteArray) false)
               (Path.Anchor.ofWindows (some "C:".toByteArray) true) = .lt
#guard compare (Path.Anchor.ofWindows (some "C:".toByteArray) true)
               (Path.Anchor.ofWindows (some "D:".toByteArray) true) = .lt

-- File names and extensions order by their bytes.
#guard compare (Path.Filename.ofString! "a") (Path.Filename.ofString! "b") = .lt
#guard Path.Filename.ofString! "a" < Path.Filename.ofString! "ab"
#guard compare (Path.Extension.ofString! "gz") (Path.Extension.ofString! "tar") = .lt

end Ordering

-- ---------------------------------------------------------------------------
-- Section: Repr
-- ---------------------------------------------------------------------------

section Reprs

-- The components repr as the terms that rebuild them.
/-- info: Std.Path.Filename.ofString! "Main.lean" -/
#guard_msgs in #eval Path.Filename.ofString! "Main.lean"

/-- info: Std.Path.Extension.ofString! "lean" -/
#guard_msgs in #eval Path.Extension.ofString! "lean"

/-- info: Std.Path.Segment.current -/
#guard_msgs in #eval Path.Segment.current

/-- info: Std.Path.Segment.normal "src".toByteArray -/
#guard_msgs in #eval Path.Segment.normal "src".toByteArray

/-- info: Std.Path.Anchor.posix -/
#guard_msgs in #eval Path.Anchor.posix

end Reprs

-- ---------------------------------------------------------------------------
-- isReservedDeviceName agrees with an allocating reference definition
-- ---------------------------------------------------------------------------

section ReservedNames

open Path.Internal in
/-- The reserved-name rule written with allocations: the stem, trimmed and upper-cased. -/
private def reservedReference (b : ByteArray) : Bool :=
  let stemFull := b.extract 0 ((b.findIdx? (· == dot)).getD b.size)
  let trimmed := Id.run do
    let mut e := stemFull.size
    while e > 0 && stemFull[e - 1]! == space do e := e - 1
    return stemFull.extract 0 e
  let upper := toUpperBytes trimmed
  if trimmed.size == 3 then
    upper == "CON".toUTF8 || upper == "PRN".toUTF8 || upper == "AUX".toUTF8 || upper == "NUL".toUTF8
  else if trimmed.size == 4 then
    let head := upper.extract 0 3
    (head == "COM".toUTF8 || head == "LPT".toUTF8) && '0'.toUInt8 ≤ trimmed[3]! &&
      trimmed[3]! ≤ '9'.toUInt8
  else if trimmed.size == 5 then
    let head := upper.extract 0 3
    (head == "COM".toUTF8 || head == "LPT".toUTF8) && trimmed[3]! == 0xC2 &&
      (trimmed[4]! == 0xB9 || trimmed[4]! == 0xB2 || trimmed[4]! == 0xB3)
  else
    upper == "CONIN$".toUTF8 || upper == "CONOUT$".toUTF8

private def reservedCandidates : Array String := Id.run do
  let bases := #["con", "CON", "Con", "prn", "aux", "AuX", "nul", "com", "COM", "lpt", "LpT",
    "conin$", "CONOUT$", "conout", "coni", "cn", "co", "c", "", "nulx", "auxx", "a"]
  let middles := #["", "0", "9", "1", "¹", "²", "³", "⁴", "x", "10"]
  let tails := #["", " ", "  ", ".txt", " .txt", ".", "..", ".tar.gz", "x", " x"]
  let mut out := #[]
  for b in bases do
    for m in middles do
      for t in tails do
        out := out.push (b ++ m ++ t)
  return out

#guard reservedCandidates.size == 2200
#guard reservedCandidates.all fun s =>
  Path.Internal.isReservedDeviceName s.toUTF8 == reservedReference s.toUTF8
-- it finds the reserved names
#guard ["CON", "con.txt", "CON .txt", "com1.tar.gz", "LPT¹", "conin$", "CONOUT$.x", "nul  "].all
  fun s => Path.Internal.isReservedDeviceName s.toUTF8
#guard !["CONX", "COM10", "con1", "a", "", ".con", "conin"].any
  fun s => Path.Internal.isReservedDeviceName s.toUTF8

end ReservedNames

-- the constructors are private, so a name cannot skip the check
/-- error: Unknown constant `Std.Path.Filename.mk` -/
#guard_msgs in
#check @Path.Filename.mk

/-- error: Unknown constant `Std.Path.Extension.mk` -/
#guard_msgs in
#check @Path.Extension.mk
