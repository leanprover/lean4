import Std.Path.Build

/-!
Tests for the bytes representation of `Path`: there is no constructor that skips reading the
bytes back, what is checked is what is sent, the Win32 and NT spellings of device and verbatim
volumes, a trailing separator on a verbatim path, and the byte-range readers against the
segment-array definitions they stand for.
-/

open Std

private def posix (s : String) : Path := (Path.ofPosixString? s).get!
private def win (s : String) : Path := (Path.ofWindowsString? s).get!
private def Std.Path.isVerbatim (p : Path) : Bool := p.anchor.isVerbatim
-- The segments with every `.` kept, read with the parser the path's syntax uses.
private def Std.Path.segments (p : Path) : Array Path.Segment :=
  match p.flavor with
  | .windows => (Path.Internal.parseWindows p.bytes).2
  | _ => (Path.Internal.parsePosix p.bytes).2

-- ---------------------------------------------------------------------------
-- There is no constructor that skips reading the bytes back
-- ---------------------------------------------------------------------------

section NoUncheckedConstructor

/-- error: Unknown constant `Std.Path.ofParts` -/
#guard_msgs in
#check @Path.ofParts

/-- error: Unknown constant `Std.Path.Internal.ofParts` -/
#guard_msgs in
#check @Path.Internal.ofParts

end NoUncheckedConstructor

-- ---------------------------------------------------------------------------
-- `//?/` and `\\?/` spell a Win32 device volume, normalized like `\\.\`
-- ---------------------------------------------------------------------------

section DevicePrefixSpellings
-- the exact backslash spelling is still verbatim
#guard (win "\\\\?\\C:\\x").isVerbatim
-- any other spelling is a device path, whose `?` server is written back as `.`
#guard !(win "//?/x").isVerbatim
#guard !(win "\\\\?/x").isVerbatim
#guard (win "//?/x").anchor.volume? == some "\\\\.\\x".toByteArray
#guard (win "\\\\?/x").anchor.volume? == some "\\\\.\\x".toByteArray

end DevicePrefixSpellings

-- ---------------------------------------------------------------------------
-- A path is its flavour and its bytes: what is checked is what is sent
-- ---------------------------------------------------------------------------

section BytesRepresentation
-- `==` and `=` compare the bytes and flavour, `sameComponents` what the path spells
#guard (posix "/srv//data/./x/").sameComponents (posix "/srv/data/x")
#guard posix "/srv//data/./x/" != posix "/srv/data/x"
#guard posix "/srv//data/./x/" ≠ posix "/srv/data/x"
#guard (posix "a/b").sameComponents (win "a\\b")
#guard posix "a/b" != win "a\\b"
#guard posix "a" ≠ win "a"

end BytesRepresentation

-- ---------------------------------------------------------------------------
-- A trailing separator on a verbatim path marks a directory; it is not an empty name
-- ---------------------------------------------------------------------------

section VerbatimTrailingSeparator

#guard (win "\\\\?\\C:\\a\\").segments.map toString = #["a"]
-- a repeated separator still leaves an empty name, which Windows receives as one
#guard (win "\\\\?\\C:\\a\\\\b").segments.map toString = #["a", "", "b"]
#guard (win "\\\\?\\C:\\a\\\\").segments.map toString = #["a", ""]
#guard (win "\\\\?\\C:\\\\").segments.map toString = #[""]
-- the root alone has no segments
#guard (win "\\\\?\\C:\\").segments.isEmpty

end VerbatimTrailingSeparator

-- ---------------------------------------------------------------------------
-- A verbatim UNC volume is kept as written: a repeated separator is not collapsed
-- ---------------------------------------------------------------------------

section VerbatimUncSeparatorRuns

#guard (win "\\\\?\\UNC\\srv\\shr").anchor =
  .windows (some "\\\\?\\UNC\\srv\\shr".toByteArray) false
#guard (win "\\\\?\\UNC\\srv\\shr").segments.isEmpty
-- no server right behind `UNC\`: `UNC` is an ordinary volume and the rest are segments
#guard (win "\\\\?\\UNC\\\\srv\\shr").anchor = .windows (some "\\\\?\\UNC".toByteArray) true
#guard (win "\\\\?\\UNC\\\\srv\\shr").segments.map toString = #["", "srv", "shr"]
#guard (win "\\\\?\\UNC\\\\srv\\shr").anchor != (win "\\\\?\\UNC\\srv\\shr").anchor
-- no share right behind `server\`: the volume is the server alone
#guard (win "\\\\?\\UNC\\srv\\\\shr").anchor = .windows (some "\\\\?\\UNC\\srv".toByteArray) true
#guard (win "\\\\?\\UNC\\srv\\\\shr").segments.map toString = #["", "shr"]
#guard (win "\\\\?\\UNC\\srv\\\\shr").anchor != (win "\\\\?\\UNC\\srv\\shr").anchor
#guard (win "\\\\?\\UNC\\srv").anchor = .windows (some "\\\\?\\UNC\\srv".toByteArray) false
#guard (win "\\\\?\\UNC\\srv").segments.isEmpty
#guard (win "\\\\?\\UNC\\").anchor = .windows (some "\\\\?\\UNC".toByteArray) true
#guard (win "\\\\?\\UNC\\").segments.isEmpty
#guard (win "\\\\?\\UNC").anchor = .windows (some "\\\\?\\UNC".toByteArray) false
#guard (win "\\\\?\\UNC").segments.isEmpty
-- the NT spelling and a lowercase tag read the same way, kept as written
#guard (win "\\??\\UNC\\srv\\shr").anchor =
  .windows (some "\\??\\UNC\\srv\\shr".toByteArray) false
#guard (win "\\??\\UNC\\srv\\shr").segments.isEmpty
#guard (win "\\\\?\\unc\\srv\\shr").anchor =
  .windows (some "\\\\?\\unc\\srv\\shr".toByteArray) false
#guard (win "\\\\?\\unc\\srv\\shr").segments.isEmpty
#guard (win "\\\\?\\unc\\srv\\shr").anchor == (win "\\\\?\\UNC\\srv\\shr").anchor

end VerbatimUncSeparatorRuns

-- ---------------------------------------------------------------------------
-- `\??\` is the NT spelling of a verbatim volume
-- ---------------------------------------------------------------------------

section NtPrefix
-- not equal to the `\\?\` or plain spelling of the same place
#guard win "\\??\\C:\\x" != win "\\\\?\\C:\\x"
-- only the exact backslash spelling
#guard !(win "/??/C:/x").isVerbatim
#guard !(win "\\??/C:\\x").isVerbatim
#guard (win "/??/C:/x").segments.map toString = #["??", "C:", "x"]

end NtPrefix

-- ---------------------------------------------------------------------------
-- The byte-range readers agree with the segment-array definitions they stand for
-- ---------------------------------------------------------------------------

section ByteRangeReaders
-- on deep paths too: the shared components are skipped and the first differing name decides
#guard (win "c:\\a\\b\\c\\d\\e").sameComponents (win "C:/a/b/c/d/e/")
#guard compare (win "c:\\a\\b\\c\\d\\e") (win "C:\\a\\b\\c\\d\\f") = .lt
#guard compare (win "c:\\a\\b\\c\\d\\e") (win "C:\\a\\b\\c\\d\\e") = .gt
#guard (win "\\\\SRV\\Shr\\a\\b\\c\\d").sameComponents (win "\\\\srv\\shr\\a\\b\\c\\d")
#guard compare (win "\\\\srv\\shr\\a\\b\\c\\e") (win "\\\\SRV\\Shr\\a\\b\\c\\d") = .gt
#guard !(win "\\\\SRV\\Shr\\a\\b\\c\\d").sameComponents (win "\\\\srv\\shr\\a\\b\\c\\D")
#guard compare (win "\\\\SRV\\Shr\\a\\b\\c\\d") (win "\\\\srv\\shr\\a\\b\\c\\D") = .gt
#guard (win "\\\\?\\c:\\a\\b\\c\\d").sameComponents (win "\\\\?\\C:\\a\\b\\c\\d")
#guard compare (win "\\\\?\\c:\\a\\b\\c\\d") (win "\\\\?\\C:\\a\\b\\c\\e") = .lt
#guard (win "\\\\?\\UNC\\SRV\\shr\\a\\b\\c").sameComponents (win "\\\\?\\unc\\srv\\SHR\\a\\b\\c")

end ByteRangeReaders
