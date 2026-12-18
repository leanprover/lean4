import Std.Path.Filename

/-!
Tests for the rules on single names that keep a path from reaching the wrong file: the name laws
over every short name of `a`, `b`, `.` and space, `Filename.isWindowsPortable`, and lawful `==` on
names and flavours.
-/

open Std

-- ---------------------------------------------------------------------------
-- The name laws, over every name of up to five bytes drawn from `a`, `b`, `.` and space
-- ---------------------------------------------------------------------------

section NameLaws

private def lawNames : Array String := Id.run do
  let mut out := #[""]
  let mut all := #[]
  for _ in [0:5] do
    out := out.flatMap fun s => #["a", "b", ".", " "].map (s ++ ·)
    all := all ++ out
  return all

private def lawFilenames : Array Path.Filename := lawNames.filterMap Path.Filename.ofString?

#guard lawFilenames.size > 1000
-- the stem is the whole name exactly when there is no extension, and the stem and extension put
-- back together are the name
#guard lawFilenames.all fun f =>
  (f.fileStem == f) == f.extension?.isNone &&
    (f.extension?.map f.fileStem.addExtension).getD f.fileStem == f

end NameLaws

-- ---------------------------------------------------------------------------
-- `Filename.isWindowsPortable`: reserved bytes, trailing `.` and space, device names, WTF-8
-- ---------------------------------------------------------------------------

section FilenamePortable

private def portable (s : String) : Bool := (Path.Filename.ofString! s).isWindowsPortable
private def portableBytes (b : List UInt8) : Bool :=
  (Path.Filename.ofBytes! ⟨b.toArray⟩).isWindowsPortable

-- the bytes Windows keeps for itself
#guard !portable "a:b"
#guard !portable "C:"
#guard ["\"", "*", "<", ">", "?", "|"].all fun c => !portable ("a" ++ c ++ "b") && !portable c
#guard !portableBytes [0x61, 0x01, 0x62]
#guard !portableBytes [0x61, 0x1F, 0x62]
-- DEL is not among the control bytes Windows reserves (1 through 31)
#guard portableBytes [0x61, 0x7F, 0x62]

-- Win32 strips a trailing `.` or space, but keeps a leading space and inner dots and spaces
#guard !portable "a."
#guard !portable "a "
#guard !portable "a. "
#guard !portable "a.."
#guard portable " a"
#guard portable "a b"
#guard portable "a.b.c"
#guard portable "a . b"

-- reserved device names, in any case, with an extension, and with spaces before the `.`
#guard !portable "con"
#guard !portable "CON.txt"
#guard !portable "Con .txt"
#guard !portable "nul.tar.gz"
#guard !portable "PRN"
#guard !portable "aux.c"
#guard !portable "COM1"
#guard !portable "com0"
#guard !portable "LPT9"
#guard !portable "COM¹"
#guard !portable "lpt³.x"
#guard !portable "Com²"
#guard !portable "CONIN$"
#guard !portable "conout$.log"
-- near misses are ordinary names
#guard portable "CONX"
#guard portable "COM10"
#guard portable "LPT"
#guard portable "COM⁴"
#guard portable "xCON"
#guard portable " CON"
#guard portable "CON_"
#guard portable "CONIN"
#guard portable "CONOUT$$"

-- names that are not well-formed WTF-8
#guard !portableBytes [0x80]
#guard !portableBytes [0xC0, 0x80]
-- a surrogate pair spelled as two surrogates is the encoding of one supplementary character
#guard !portableBytes [0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80]
-- Windows allows an unpaired surrogate in a name
#guard portableBytes [0xED, 0xA0, 0x80]

-- plain names
#guard portable "a"
#guard portable "a.b"
#guard portable ".gitignore"
#guard portable "ünïcödé.txt"

-- no portable name ends in `.` or a space
#guard lawFilenames.all fun f =>
  !f.isWindowsPortable ||
    (f.bytes.data.back? != some '.'.toUInt8 && f.bytes.data.back? != some ' '.toUInt8)

end FilenamePortable

-- ---------------------------------------------------------------------------
-- Instances: `==` is lawful on names, and a flavour shows its name
-- ---------------------------------------------------------------------------

section Instances

example : LawfulBEq Path.Filename := inferInstance
example : LawfulBEq Path.Extension := inferInstance
example : LawfulBEq Path.Segment := inferInstance
-- `Segment` has one `==`, the one `DecidableEq` gives
example (a b : Path.Segment) : (a == b) = decide (a = b) := rfl
#guard Path.Segment.normal "a".toUTF8 == Path.Segment.normal "a".toUTF8
#guard Path.Segment.normal "a".toUTF8 != Path.Segment.normal "b".toUTF8

#guard toString Path.Flavor.neutral = "neutral"
#guard toString Path.Flavor.posix = "POSIX"
#guard toString Path.Flavor.windows = "Windows"

end Instances
