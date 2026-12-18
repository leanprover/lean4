import Std.Path.Build
import Std.Data.HashMap

/-!
Tests for the `Path` type (`Std.Path.Basic`, `Std.Path.Build`): parsing POSIX and Windows syntax,
Windows volumes (UNC, device, verbatim), the anchor and `Anchor.isAbsolute`, `.` as a
non-component, the empty path, raw bytes, ordering, `Repr` output, separator runs, paths built from
file names, and trailing separators.
-/

open Std

private def posix (s : String) : Path := (Path.ofPosixString? s).get!
private def win (s : String) : Path := (Path.ofWindowsString? s).get!
private def Std.Path.isCurrentDir (p : Path) : Bool :=
  p.anchor matches .relative && p.components.isEmpty
private def Std.Path.hasRoot (p : Path) : Bool := p.anchor.hasRoot
private def Std.Path.root? (p : Path) : Option ByteArray := p.anchor.root?
private def Std.Path.isVerbatim (p : Path) : Bool := p.anchor.isVerbatim
-- The segments with every `.` kept, read with the parser the path's syntax uses.
private def Std.Path.segments (p : Path) : Array Path.Segment :=
  match p.flavor with
  | .windows => (Path.Internal.parseWindows p.bytes).2
  | _ => (Path.Internal.parsePosix p.bytes).2

-- ---------------------------------------------------------------------------
-- Section: ofPosixString? / toString round-trips
-- ---------------------------------------------------------------------------

section PosixRoundtrip

-- absolute
#guard (posix "/usr/local/bin").toString = "/usr/local/bin"
-- relative
#guard (posix "a/b/c").toString = "a/b/c"
-- root only
#guard (posix "/").toString = "/"
-- single segment
#guard (posix "foo").toString = "foo"
-- current dir
#guard (posix "./foo").toString = "./foo"
-- parent dir
#guard (posix "../bar").toString = "../bar"
-- dot segment preserved
#guard (posix "a/./b").toString = "a/./b"
-- double-dot preserved
#guard (posix "a/../b").toString = "a/../b"
-- empty string → none
#guard Path.ofPosixString? "" = none
-- null byte → none (invalid on every platform)
#guard Path.ofPosixString? "a\x00b" = none
-- ofPosixString! agrees with ofPosixString? on valid input
#guard Path.ofPosixString! "/usr/local/bin" == posix "/usr/local/bin"

end PosixRoundtrip

-- ---------------------------------------------------------------------------
-- Section: ofWindowsString? / toString round-trips
-- ---------------------------------------------------------------------------

section WindowsRoundtrip

-- absolute drive path
#guard (win "C:\\Users\\foo").toString = "C:\\Users\\foo"
-- root-only drive
#guard (win "C:\\").toString = "C:\\"
-- relative, no drive
#guard (win "a\\b\\c").toString = "a\\b\\c"
-- dot and parent preserved
#guard (win "C:\\a\\.\\..\\b").toString = "C:\\a\\.\\..\\b"
-- empty string → none (parity with ofPosixString?)
#guard Path.ofWindowsString? "" = none
-- null byte → none (parity with ofPosixString?)
#guard Path.ofWindowsString? "a\x00b" = none
-- ofWindowsString! agrees with ofWindowsString? on valid input
#guard Path.ofWindowsString! "C:\\Users\\foo" == win "C:\\Users\\foo"
-- a leading "\\" introduces a volume rather than collapsing to a root (see the Volume section)
#guard (win "\\\\server\\share").toString = "\\\\server\\share"

end WindowsRoundtrip

-- ---------------------------------------------------------------------------
-- Section: Windows volumes (UNC, device, verbatim)
-- ---------------------------------------------------------------------------

section Volume
-- `\\?\` marks a path verbatim.
#guard (win "\\\\?\\a").isVerbatim = true
-- A run of separators leaves an empty name here, unlike in every other shape: Windows hands a
-- verbatim path to the file system without normalizing it. A trailing separator is no name, as
-- everywhere else.
#guard (win "\\\\?\\a\\.\\\\b\\").segments.size = 3
#guard (win "C:\\a\\.\\\\b\\").segments.size = 3
-- the root is only present when written out, so these two stay distinct
#guard (win "\\\\server\\share").root? = none
#guard (win "\\\\server\\share\\").root? = some "\\".toByteArray
#guard (win "\\\\server\\share\\").toString = "\\\\server\\share\\"

end Volume

-- ---------------------------------------------------------------------------
-- Section: hasRoot
-- ---------------------------------------------------------------------------

section HasRoot

-- `hasRoot` holds for a written root and for a volume that supplies one.
#guard (posix "/usr").hasRoot = true
#guard (posix "usr").hasRoot = false
#guard (win "\\foo").hasRoot = true
#guard (win "C:\\foo").hasRoot = true
#guard (win "C:foo").hasRoot = false
#guard (win "\\\\server\\share").hasRoot = true
#guard (win "\\\\?\\C:").hasRoot = true

end HasRoot

-- ---------------------------------------------------------------------------
-- Section: volume case and root?
-- ---------------------------------------------------------------------------

section Anchor
-- Windows treats `c:` and `C:` as one drive, so `sameComponents` folds the letter's case...
#guard (win "c:\\foo").sameComponents (win "C:\\foo")
#guard (win "c:\\foo") != win "C:\\foo"
-- Every part of a Windows volume folds, since Windows resolves them all case-insensitively: a
-- verbatim volume and the `UNC` tag included. The bytes are still kept as written.
#guard (win "\\\\?\\c:\\foo").sameComponents (win "\\\\?\\C:\\foo")
#guard (win "\\\\?\\c:\\foo") != win "\\\\?\\C:\\foo"
#guard (win "\\\\?\\c:\\foo").toString = "\\\\?\\c:\\foo"
#guard (win "\\\\?\\unc\\srv\\shr\\f").sameComponents (win "\\\\?\\UNC\\srv\\shr\\f")
-- ...but a verbatim path is not the plain path naming the same place: Windows reads `.` and `..`
-- below one and not the other.
#guard !((win "\\\\?\\C:\\foo") == win "C:\\foo")
#guard (win "\\foo").root? = some "\\".toByteArray

end Anchor

-- ---------------------------------------------------------------------------
-- Section: Anchor as the sole carrier of platform flavour
-- ---------------------------------------------------------------------------

section AnchorModel

-- A path with no volume and no root belongs to neither platform, so the two syntaxes agree on it.
#guard (win "a\\b").anchor == Path.Anchor.relative
#guard (win "a/b").anchor == Path.Anchor.relative
#guard (posix "a/b").anchor == Path.Anchor.relative

-- An anchor fixes the flavour; the segments below it never do.
#guard (posix "/a/b").anchor == Path.Anchor.posix
#guard (win "C:\\a").anchor == Path.Anchor.windows (some "C:".toByteArray) true
#guard (win "C:a").anchor == Path.Anchor.windows (some "C:".toByteArray) false
#guard (win "\\a").anchor == Path.Anchor.windows none true
#guard (win "\\\\server\\share").anchor
        == Path.Anchor.windows (some "\\\\server\\share".toByteArray) false
#guard (win "\\\\server\\share\\").anchor
        == Path.Anchor.windows (some "\\\\server\\share".toByteArray) true

-- Segments are shared verbatim between flavours.
#guard (posix "/a/./b/..").segments == (win "C:\\a\\.\\b\\..").segments
#guard (posix "/a/b").segments == #[.normal "a".toByteArray, .normal "b".toByteArray]
-- A root carries no segment of its own.
#guard (posix "/").segments == #[]
#guard (win "C:\\").segments == #[]
#guard (win "\\\\server\\share").segments == #[]

-- The anchor alone decides absoluteness, independent of the host platform.
#guard (posix "/a").anchor.isAbsolute
#guard !(win "C:a").anchor.isAbsolute
#guard !(win "\\a").anchor.isAbsolute
#guard (win "\\\\server\\share").anchor.isAbsolute
#guard !Path.Anchor.relative.isAbsolute

end AnchorModel

-- ---------------------------------------------------------------------------
-- Section: `.` is not a component
-- ---------------------------------------------------------------------------

section Components

-- `components` drops every `.` and keeps everything else, `..` included.
#guard (posix "a/./b").components = #[.normal "a".toByteArray, .normal "b".toByteArray]
#guard (posix "./a/././b/.").components = #[.normal "a".toByteArray, .normal "b".toByteArray]
#guard (posix "a/../b").components
  = #[.normal "a".toByteArray, .parent, .normal "b".toByteArray]
#guard (posix ".").components = #[]
#guard (posix "./.").components = #[]
#guard (posix "/").components = #[]
-- inside a verbatim path `.` is an ordinary name, so it is a component like any other
#guard (win "\\\\?\\C:\\a\\.\\b").components
  = #[.normal "a".toByteArray, .normal ".".toByteArray, .normal "b".toByteArray]

-- A `.` is kept in the bytes, so the OS receives it.
#guard (posix "a/.").toString = "a/."

-- `sameComponents` reads the components, so a `.` never separates two paths; `==` and `=` read the
-- bytes, which are what the OS receives.
#guard (posix "a/b/.").sameComponents (posix "a/b")
#guard (posix "/usr/./bin").sameComponents (posix "/usr/bin")
#guard (posix "a/./b") != (posix "a/b")
#guard !(decide ((posix "a/./b") = (posix "a/b")))
-- `..` is a component, so it does separate them
#guard !(posix "a/../b").sameComponents (posix "b")
#guard !(posix "a/..").sameComponents (posix ".")

-- Paths are usable as keys, hashed by their bytes: two spellings of one path are two entries.
#guard (Std.HashMap.emptyWithCapacity.insert (posix "a/./b") 1 |>.insert (posix "a/b") 2).size = 2

end Components

-- ---------------------------------------------------------------------------
-- Section: empty
-- ---------------------------------------------------------------------------

section EmptyPath

-- empty has no anchor and no components
#guard Path.empty.anchor == Path.Anchor.relative
#guard Path.empty.components = #[]
-- the empty path is the working directory, spelled `.`
#guard Path.empty.isCurrentDir
#guard Path.empty.bytes = ".".toUTF8

end EmptyPath

-- ---------------------------------------------------------------------------
-- Section: raw bytes
--
-- A component holds raw bytes, so a name that is not valid UTF-8 — which POSIX
-- permits — survives parsing untouched. Only the `String`-returning
-- half of the API decodes it, and that decoding is lossy.
-- ---------------------------------------------------------------------------

section RawBytes

-- "a\xffb": a lone 0xff begins no well-formed UTF-8 encoding.
private def illFormed : ByteArray := ⟨#[0x61, 0xff, 0x62]⟩
private def raw : Path := (Path.ofPosixBytes? ("/tmp/".toByteArray ++ illFormed)).get!

-- The string parsers are the byte parsers applied to the UTF-8 encoding.
#guard Path.ofPosixString? "/a/b" == Path.ofPosixBytes? "/a/b".toByteArray
#guard Path.ofWindowsString? "C:\\a" == Path.ofWindowsBytes? "C:\\a".toByteArray
#guard Path.ofPosixBytes! "/a/b".toByteArray == posix "/a/b"
#guard Path.ofWindowsBytes! "C:\\a/b".toByteArray == win "C:\\a/b"

-- Empty input and null bytes are rejected in byte form too.
#guard Path.ofPosixBytes? ByteArray.empty == none
#guard Path.ofWindowsBytes? ByteArray.empty == none
#guard Path.ofPosixBytes? ⟨#[0x61, 0x00, 0x62]⟩ == none
#guard Path.ofWindowsBytes? ⟨#[0x61, 0x00, 0x62]⟩ == none

end RawBytes

-- ---------------------------------------------------------------------------
-- Section: WTF-8 and byte-level edges
--
-- The section above covers a POSIX name that is not valid UTF-8. This one covers
-- what is left: Windows bytes are WTF-8, which encodes an unpaired surrogate that
-- UTF-8 has no encoding for at all, and the byte-level order, `==` and `hash`
-- have to hold up on names no `String` can carry.
-- ---------------------------------------------------------------------------

section Wtf8Edges

private def bs (s : String) : ByteArray := s.toByteArray
private def pb (b : ByteArray) : Path := (Path.ofPosixBytes? b).get!

-- `ED A0 80` encodes U+D800, an unpaired surrogate: a legal Windows path that no
-- UTF-8 decoder accepts and no `String` can hold.
private def surrogate : ByteArray := ⟨#[0xed, 0xa0, 0x80]⟩

-- A lone continuation byte followed by a byte that begins no encoding at all.
private def loose : ByteArray := ⟨#[0x80, 0xfe]⟩

-- A surrogate survives both parsers untouched.
#guard (pb (bs "/" ++ surrogate ++ bs "/b")).bytes == bs "/" ++ surrogate ++ bs "/b"
#guard (Path.ofWindowsBytes? (bs "C:\\" ++ surrogate)).get!.bytes == bs "C:\\" ++ surrogate

-- Decoding (`String.fromUTF8Lossy`) replaces a byte that begins no well-formed encoding,
-- with the continuation bytes after it, by one `U+FFFD`: a surrogate gives one.
#guard (pb (bs "a/" ++ surrogate)).toString.length == 3
#guard (pb (bs "a/" ++ loose)).toString.length == 4

-- `==`, `compare`, and `hash` agree on bytes no `String` can hold.
#guard (Path.Segment.normal surrogate) == (Path.Segment.normal surrogate)
#guard hash (Path.Segment.normal surrogate) == hash (Path.Segment.normal surrogate)
#guard !((Path.Segment.normal loose) == (Path.Segment.normal surrogate))
#guard (pb (bs "a/" ++ surrogate)) == (pb (bs "a/" ++ surrogate))

end Wtf8Edges

-- ---------------------------------------------------------------------------
-- Section: Ord, LT/LE
-- ---------------------------------------------------------------------------

section Ordering

-- Paths sort by anchor first, then segment by segment.
#guard compare (posix "a") (posix "/a") = .lt
#guard compare (posix "a/b") (posix "a/c") = .lt
#guard compare (posix "a") (posix "a/b") = .lt
#guard compare (posix "a/b") (posix "a/b") = .eq
#guard compare Path.empty (posix "a") = .lt
-- equal components spelled with different bytes are not `.eq`: the bytes break the tie
#guard (posix "a//b").sameComponents (posix "a/b")
#guard compare (posix "a//b") (posix "a/b") = .lt
#guard compare (posix "a/b") (posix "a//b") = .gt
#guard compare (posix "a/./b/") (posix "a/b") != .eq

-- `compare` folds drive-letter case in the anchor, as `sameComponents` does, and breaks a tie by
-- the bytes, so it is `.eq` only where `=` holds.
#guard (win "c:/a").sameComponents (win "C:/a")
#guard compare (win "c:/a") (win "C:/a") != .eq
#guard compare (win "c:/a") (win "C:/b") = .lt
#guard !(decide ((win "c:/a") = (win "C:/a")))

-- `<` and `≤` follow `compare`, and both are decidable.
#guard posix "a" < posix "b"
#guard posix "a" ≤ posix "a"
#guard !(posix "b" < posix "a")
#guard !(posix "b" ≤ posix "a")

-- Sorting a set of paths is what the order is for.
#guard ((#[posix "b", posix "/a", posix "a/b", posix "a"].qsort (· < ·)).map (·.toString))
  = #["a", "a/b", "b", "/a"]

end Ordering

-- ---------------------------------------------------------------------------
-- Section: Repr
-- ---------------------------------------------------------------------------

section Reprs

-- A path reprs as the call that rebuilds it, in the syntax of the flavour it was parsed with.
/-- info: Std.Path.ofPosixString! "/usr/bin" -/
#guard_msgs in #eval posix "/usr/bin"

/-- info: Std.Path.ofWindowsString! "C:\\Users" -/
#guard_msgs in #eval win "C:\\Users"

/-- info: Std.Path.ofWindowsString! "\\\\server\\share\\a" -/
#guard_msgs in #eval win "\\\\server\\share\\a"

-- Nothing is normalized away first, so the repr reproduces the path as written.
/-- info: Std.Path.ofPosixString! "a/./../b" -/
#guard_msgs in #eval posix "a/./../b"

-- `Path.empty` is the neutral path `.`, and a neutral path naming one entry shows as that name.
/-- info: Std.Path.empty -/
#guard_msgs in #eval Path.empty

/-- info: Std.Path.ofFilename (Std.Path.Filename.ofString! "a") -/
#guard_msgs in #eval (Path.Filename.ofString! "a" : Path)

-- A name Windows reads as something else makes a POSIX path, shown as one.
/-- info: Std.Path.ofPosixString! "aux.c" -/
#guard_msgs in #eval (Path.Filename.ofString! "aux.c" : Path)

/-- info: Std.Path.ofPosixString! "." -/
#guard_msgs in #eval posix "."

-- A path whose bytes no string literal can hold is shown as those bytes.
/-- info: Std.Path.ofPosixBytes! (ByteArray.mk #[47, 255, 254]) -/
#guard_msgs in
#eval (Path.ofPosixBytes? ("/".toByteArray ++ ⟨#[0xff, 0xfe]⟩)).get!

-- A Windows volume is shown in the case it was written in.
/-- info: Std.Path.Anchor.windows (some "c:".toByteArray) true -/
#guard_msgs in #eval (win "c:/a").anchor

end Reprs

-- ---------------------------------------------------------------------------
-- Section: separator runs in an ordinary Windows path
-- ---------------------------------------------------------------------------

section SeparatorRuns
-- Unlike in a verbatim path (see the Volume section), the runs really are separators.
#guard (win "C:\\a\\\\b").segments.size = 2
#guard (win "C:\\a\\").segments.size = 1

end SeparatorRuns

-- ---------------------------------------------------------------------------
-- Section: compare across separators, and the flavour order
-- ---------------------------------------------------------------------------

section CompareAcross

-- `compare` keeps a directory's entries together, and is `.eq` only for equal paths
#guard compare (posix "a/b") (posix "a-b") = .lt
#guard compare (posix "a/./b") (posix "a/b") != .eq
example : Std.LawfulEqOrd Path.Flavor := inferInstance

end CompareAcross

-- ---------------------------------------------------------------------------
-- Section: a file name as a path
-- ---------------------------------------------------------------------------

section FilenameAsPath

-- A file name is a relative path.
#guard ((Path.Filename.ofString! "a.lean" : Path.Filename) : Path) ==
  Path.ofFilename (Path.Filename.ofString! "a.lean")
#guard ((Path.Filename.ofString! "aux.c" : Path.Filename) : Path).flavor == .posix

end FilenameAsPath

-- ---------------------------------------------------------------------------
-- Section: trailing separator
-- ---------------------------------------------------------------------------

section TrailingSeparator

-- A trailing separator belongs to the last name.
#guard (posix "a/b/").hasTrailingSeparator
#guard !(posix "a/b").hasTrailingSeparator
#guard !(posix "/").hasTrailingSeparator
#guard !(win "C:\\").hasTrailingSeparator
#guard !(win "\\\\srv\\shr\\").hasTrailingSeparator
#guard (win "\\\\?\\C:\\a\\").hasTrailingSeparator

end TrailingSeparator

-- ---------------------------------------------------------------------------
-- Section: the POSIX double-slash anchor
--
-- POSIX (IEEE Std 1003.1, §4.13) leaves a path that begins with exactly two slashes to the
-- system, and reads three or more as a single slash.
-- ---------------------------------------------------------------------------

section PosixDoubleSlash

-- Exactly two leading slashes make the double-slash anchor.
#guard (posix "//").anchor == Path.Anchor.posixDoubleSlash
#guard (posix "//srv/x").anchor == Path.Anchor.posixDoubleSlash
-- One slash, or three or more, is the ordinary root.
#guard (posix "/").anchor == Path.Anchor.posix
#guard (posix "/a").anchor == Path.Anchor.posix
#guard (posix "///").anchor == Path.Anchor.posix
#guard (posix "///srv").anchor == Path.Anchor.posix
#guard (posix "////a").anchor == Path.Anchor.posix
-- A double slash after a name is only a separator run.
#guard (posix "a//b").anchor == Path.Anchor.relative

-- The anchor carries no component of its own.
#guard (posix "//srv/x").components = #[.normal "srv".toByteArray, .normal "x".toByteArray]
#guard (posix "//").components = #[]
#guard (posix "///srv/x").components = #[.normal "srv".toByteArray, .normal "x".toByteArray]
#guard (posix "//./a/").components = #[.normal "a".toByteArray]

-- It is a root with no volume, and always absolute.
#guard (posix "//srv").anchor.isAbsolute
#guard (posix "//srv").hasRoot
#guard (posix "//srv").root? = some "//".toByteArray
#guard (posix "//srv").anchor.volume? = none

-- `//a` and `/a` are different paths.
#guard (posix "//a") != posix "/a"
#guard !(posix "//a").sameComponents (posix "/a")
#guard !(posix "/a").sameComponents (posix "//a")
#guard compare (posix "/a") (posix "//a") = .lt
#guard compare (posix "//a") (posix "/a") = .gt
-- Anchors sort `relative < posix < posixDoubleSlash < windows`.
#guard compare Path.Anchor.relative Path.Anchor.posix = .lt
#guard compare Path.Anchor.posix Path.Anchor.posixDoubleSlash = .lt
#guard compare Path.Anchor.posixDoubleSlash Path.Anchor.posix = .gt
#guard compare Path.Anchor.posixDoubleSlash (Path.Anchor.windows none true) = .lt
#guard compare (Path.Anchor.windows none true) Path.Anchor.posixDoubleSlash = .gt
#guard compare (posix "a") (posix "//a") = .lt
#guard compare (posix "//a") (win "C:\\a") = .lt

-- `///a` is `/a` spelled with more slashes: the same components, other bytes.
#guard (posix "///a").sameComponents (posix "/a")
#guard (posix "///a") != posix "/a"

-- The slashes of the anchor are no trailing separator.
#guard !(posix "//").hasTrailingSeparator
#guard !(posix "///").hasTrailingSeparator
#guard (posix "//a/").hasTrailingSeparator

-- Windows reads two leading separators as a UNC volume instead, its separators written as `\`.
#guard (win "//srv/shr").anchor == Path.Anchor.windows (some "\\\\srv\\shr".toByteArray) false

/-- info: Std.Path.ofPosixString! "//srv" -/
#guard_msgs in #eval Path.ofPosixString! "//srv"

/-- info: Std.Path.Anchor.posixDoubleSlash -/
#guard_msgs in #eval (Path.ofPosixString! "//srv").anchor

end PosixDoubleSlash
