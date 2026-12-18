import Std.Path
import Lean.Elab.Command

/-!
Tests for `Std.Path.Error`: the `Repr` output and the `toString` message of every constructor, with
paths of each flavour, non-UTF-8 bytes, and nested precedence, and that each printed `Repr` parses
back to the error it was printed from.
-/

open Std

-- ---------------------------------------------------------------------------
-- Section: Repr and toString of every constructor
-- ---------------------------------------------------------------------------

section Constructors

-- invalidBytes, valid UTF-8: a string literal
/-- info: Std.Path.Error.invalidBytes "a\x00b".toByteArray -/
#guard_msgs in #eval Path.Error.invalidBytes "a\x00b".toByteArray
/-- info: invalid path "a\x00b" -/
#guard_msgs in #eval IO.println (Path.Error.invalidBytes "a\x00b".toByteArray)

-- invalidBytes, empty
/-- info: Std.Path.Error.invalidBytes "".toByteArray -/
#guard_msgs in #eval Path.Error.invalidBytes ByteArray.empty
/-- info: invalid path "" -/
#guard_msgs in #eval IO.println (Path.Error.invalidBytes ByteArray.empty)

-- invalidBytes, not UTF-8: Repr falls back to `ByteArray.mk`, toString decodes lossily
/-- info: Std.Path.Error.invalidBytes (ByteArray.mk #[255, 0]) -/
#guard_msgs in #eval Path.Error.invalidBytes (ByteArray.mk #[0xff, 0])
/-- info: invalid path "�\x00" -/
#guard_msgs in #eval IO.println (Path.Error.invalidBytes (ByteArray.mk #[0xff, 0]))

-- noSpelling
/--
info: Std.Path.Error.noSpelling (Std.Path.ofPosixString! "a\\b") (Std.Path.Flavor.windows)
-/
#guard_msgs in #eval Path.Error.noSpelling (Path.ofPosixString! "a\\b") .windows
/-- info: path "a\\b" has no spelling the Windows syntax reads as itself -/
#guard_msgs in #eval IO.println (Path.Error.noSpelling (Path.ofPosixString! "a\\b") .windows)
/-- info: path "a" has no spelling the POSIX syntax reads as itself -/
#guard_msgs in #eval IO.println (Path.Error.noSpelling (Path.ofWindowsString! "a") .posix)
/-- info: path "a" has no spelling the neutral syntax reads as itself -/
#guard_msgs in #eval IO.println (Path.Error.noSpelling (Path.ofWindowsString! "a") .neutral)

-- unknownDriveDirectory: the drive is a byte, shown as a number by Repr and as a letter by toString
/-- info: Std.Path.Error.unknownDriveDirectory (Std.Path.ofWindowsString! "C:foo") 67 -/
#guard_msgs in #eval Path.Error.unknownDriveDirectory (Path.ofWindowsString! "C:foo") 'C'.toUInt8
/-- info: cannot resolve "C:foo": the working directory of drive "C:" is not known -/
#guard_msgs in
#eval IO.println (Path.Error.unknownDriveDirectory (Path.ofWindowsString! "C:foo") 'C'.toUInt8)
-- a drive byte that is not a letter, or not UTF-8 on its own, is decoded lossily
/-- info: cannot resolve "C:foo": the working directory of drive "�:" is not known -/
#guard_msgs in #eval IO.println (Path.Error.unknownDriveDirectory (Path.ofWindowsString! "C:foo") 0xff)

-- notRelative
/-- info: Std.Path.Error.notRelative (Std.Path.ofPosixString! "/etc") -/
#guard_msgs in #eval Path.Error.notRelative (Path.ofPosixString! "/etc")
/-- info: path "/etc" must be relative and carry no drive or root -/
#guard_msgs in #eval IO.println (Path.Error.notRelative (Path.ofPosixString! "/etc"))

-- verbatimParent
/--
info: Std.Path.Error.verbatimParent (Std.Path.ofWindowsString! "\\\\?\\C:\\up") (Std.Path.ofPosixString! "a/../b")
-/
#guard_msgs in
#eval Path.Error.verbatimParent (Path.ofWindowsString! "\\\\?\\C:\\up") (Path.ofPosixString! "a/../b")
/--
info: path "a/../b" holds `..`, which under the verbatim path "\\\\?\\C:\\up" Windows reads as a name
-/
#guard_msgs in
#eval IO.println
  (Path.Error.verbatimParent (Path.ofWindowsString! "\\\\?\\C:\\up") (Path.ofPosixString! "a/../b"))

-- respelled
/--
info: Std.Path.Error.respelled (Std.Path.ofWindowsString! "\\\\server") (Std.Path.ofPosixString! "share")
-/
#guard_msgs in
#eval Path.Error.respelled (Path.ofWindowsString! "\\\\server") (Path.ofPosixString! "share")
/-- info: path "share" joined onto "\\\\server" reads back as other names -/
#guard_msgs in
#eval IO.println
  (Path.Error.respelled (Path.ofWindowsString! "\\\\server") (Path.ofPosixString! "share"))

-- differentAnchors
/--
info: Std.Path.Error.differentAnchors (Std.Path.ofWindowsString! "C:\\a") (Std.Path.ofWindowsString! "D:\\b")
-/
#guard_msgs in
#eval Path.Error.differentAnchors (Path.ofWindowsString! "C:\\a") (Path.ofWindowsString! "D:\\b")
/-- info: no relative path leads from "C:\\a" to "D:\\b": they are anchored differently -/
#guard_msgs in
#eval IO.println
  (Path.Error.differentAnchors (Path.ofWindowsString! "C:\\a") (Path.ofWindowsString! "D:\\b"))

-- unresolvedParent
/--
info: Std.Path.Error.unresolvedParent (Std.Path.ofPosixString! "../x") (Std.Path.ofPosixString! "y")
-/
#guard_msgs in
#eval Path.Error.unresolvedParent (Path.ofPosixString! "../x") (Path.ofPosixString! "y")
/--
info: no relative path leads from "../x" to "y": a `..` in the first outlives the part they share
-/
#guard_msgs in
#eval IO.println (Path.Error.unresolvedParent (Path.ofPosixString! "../x") (Path.ofPosixString! "y"))

-- noRelativeSpelling
/-- info: Std.Path.Error.noRelativeSpelling (Std.Path.ofWindowsString! "\\\\?\\C:\\up\\..") -/
#guard_msgs in #eval Path.Error.noRelativeSpelling (Path.ofWindowsString! "\\\\?\\C:\\up\\..")
/-- info: path "\\\\?\\C:\\up\\.." holds a name no relative path can spell -/
#guard_msgs in
#eval IO.println (Path.Error.noRelativeSpelling (Path.ofWindowsString! "\\\\?\\C:\\up\\.."))

-- notPrefix
/--
info: Std.Path.Error.notPrefix (Std.Path.ofPosixString! "/usr") (Std.Path.ofPosixString! "/etc/passwd")
-/
#guard_msgs in
#eval Path.Error.notPrefix (Path.ofPosixString! "/usr") (Path.ofPosixString! "/etc/passwd")
/-- info: path "/etc/passwd" does not start with "/usr" -/
#guard_msgs in
#eval IO.println (Path.Error.notPrefix (Path.ofPosixString! "/usr") (Path.ofPosixString! "/etc/passwd"))

-- unwritableComponents, on the empty path: `Path.empty` needs no parentheses
/-- info: Std.Path.Error.unwritableComponents Std.Path.empty -/
#guard_msgs in #eval Path.Error.unwritableComponents Path.empty
/-- info: the components do not read back as themselves below the anchor of "." -/
#guard_msgs in #eval IO.println (Path.Error.unwritableComponents Path.empty)

-- notNeutral, on a path whose bytes are not UTF-8
/-- info: Std.Path.Error.notNeutral (Std.Path.ofPosixBytes! (ByteArray.mk #[97, 255])) -/
#guard_msgs in #eval Path.Error.notNeutral (Path.ofPosixBytes! (ByteArray.mk #[0x61, 0xff]))
/-- info: path "a�" has no neutral spelling -/
#guard_msgs in
#eval IO.println (Path.Error.notNeutral (Path.ofPosixBytes! (ByteArray.mk #[0x61, 0xff])))

-- escapes, with a neutral base built from a file name
/--
info: Std.Path.Error.escapes (Std.Path.ofFilename (Std.Path.Filename.ofString! "base")) (Std.Path.ofPosixString! "../up")
-/
#guard_msgs in
#eval Path.Error.escapes (Path.ofFilename (Path.Filename.ofString! "base"))
  (Path.ofPosixString! "../up")
/-- info: path "../up" climbs out of "base" through a `..` -/
#guard_msgs in
#eval IO.println
  (Path.Error.escapes (Path.ofFilename (Path.Filename.ofString! "base")) (Path.ofPosixString! "../up"))

-- the `ToString` instance is `Error.toString`
#guard toString (Path.Error.notRelative (Path.ofPosixString! "/etc")) =
  (Path.Error.notRelative (Path.ofPosixString! "/etc")).toString

-- the default error
/-- info: Std.Path.Error.invalidBytes "".toByteArray -/
#guard_msgs in #eval (default : Path.Error)

end Constructors

-- ---------------------------------------------------------------------------
-- Section: precedence
-- ---------------------------------------------------------------------------

section Precedence

-- an error in argument position is parenthesized
/-- info: some (Std.Path.Error.notRelative (Std.Path.ofPosixString! "/etc")) -/
#guard_msgs in #eval some (Path.Error.notRelative (Path.ofPosixString! "/etc"))
/-- info: some (Std.Path.Error.unwritableComponents Std.Path.empty) -/
#guard_msgs in #eval some (Path.Error.unwritableComponents Path.empty)
/-- info: some (Std.Path.Error.invalidBytes (ByteArray.mk #[255])) -/
#guard_msgs in #eval some (Path.Error.invalidBytes (ByteArray.mk #[0xff]))
-- and not in a list
/-- info: [Std.Path.Error.notRelative Std.Path.empty] -/
#guard_msgs in #eval [Path.Error.notRelative Path.empty]

end Precedence

-- ---------------------------------------------------------------------------
-- Section: Repr round-trips
-- ---------------------------------------------------------------------------

section RoundTrip

-- The printed terms above, pasted back.
#guard Std.Path.Error.invalidBytes "a\x00b".toByteArray = .invalidBytes "a\x00b".toByteArray
#guard Std.Path.Error.invalidBytes (ByteArray.mk #[255, 0]) = .invalidBytes (ByteArray.mk #[0xff, 0])
#guard Std.Path.Error.noSpelling (Std.Path.ofPosixString! "a\\b") (Std.Path.Flavor.windows) =
  .noSpelling (Path.ofPosixString! "a\\b") .windows
#guard Std.Path.Error.unknownDriveDirectory (Std.Path.ofWindowsString! "C:foo") 67 =
  .unknownDriveDirectory (Path.ofWindowsString! "C:foo") 'C'.toUInt8
#guard Std.Path.Error.verbatimParent (Std.Path.ofWindowsString! "\\\\?\\C:\\up")
    (Std.Path.ofPosixString! "a/../b") =
  .verbatimParent (Path.ofWindowsString! "\\\\?\\C:\\up") (Path.ofPosixString! "a/../b")
#guard Std.Path.Error.unwritableComponents Std.Path.empty = .unwritableComponents Path.empty
#guard Std.Path.Error.notNeutral (Std.Path.ofPosixBytes! (ByteArray.mk #[97, 255])) =
  .notNeutral (Path.ofPosixBytes! (ByteArray.mk #[0x61, 0xff]))
#guard Std.Path.Error.escapes (Std.Path.ofFilename (Std.Path.Filename.ofString! "base"))
    (Std.Path.ofPosixString! "../up") =
  .escapes (Path.ofFilename (Path.Filename.ofString! "base")) (Path.ofPosixString! "../up")
#guard some (Std.Path.Error.notRelative (Std.Path.ofPosixString! "/etc")) =
  some (Path.Error.notRelative (Path.ofPosixString! "/etc"))

-- Every constructor, with paths of each flavour and bytes that are not UTF-8: the `Repr` output is
-- parsed and elaborated as a term and must equal the error it was printed from.
def errors : Array Path.Error := #[
  .invalidBytes "a\x00b".toByteArray,
  .invalidBytes ByteArray.empty,
  .invalidBytes (ByteArray.mk #[0xff, 0]),
  .noSpelling (Path.ofPosixString! "a\\b") .windows,
  .noSpelling (Path.ofWindowsString! "a") .posix,
  .noSpelling (Path.ofWindowsString! "a") .neutral,
  .unknownDriveDirectory (Path.ofWindowsString! "C:foo") 'C'.toUInt8,
  .unknownDriveDirectory (Path.ofWindowsString! "C:foo") 0xff,
  .notRelative (Path.ofPosixString! "/etc"),
  .verbatimParent (Path.ofWindowsString! "\\\\?\\C:\\up") (Path.ofPosixString! "a/../b"),
  .respelled (Path.ofWindowsString! "\\\\server") (Path.ofPosixString! "share"),
  .differentAnchors (Path.ofWindowsString! "C:\\a") (Path.ofWindowsString! "D:\\b"),
  .unresolvedParent (Path.ofPosixString! "../x") (Path.ofPosixString! "y"),
  .noRelativeSpelling (Path.ofWindowsString! "\\\\?\\C:\\up\\.."),
  .notPrefix (Path.ofPosixString! "/usr") (Path.ofPosixString! "/etc/passwd"),
  .unwritableComponents Path.empty,
  .notNeutral (Path.ofPosixBytes! (ByteArray.mk #[0x61, 0xff])),
  -- a Windows path holding an unpaired surrogate (WTF-8), which is not UTF-8
  .notNeutral (Path.ofWindowsBytes! (ByteArray.mk #[0x43, 0x3a, 0x5c, 0xed, 0xa0, 0x80])),
  -- a file name Windows reads as something else, so `ofFilename` gives a POSIX path
  .notNeutral (Path.ofFilename (Path.Filename.ofString! "aux.c")),
  .notNeutral (Path.ofFilename (Path.Filename.ofBytes! (ByteArray.mk #[0x61, 0xff]))),
  .escapes (Path.ofFilename (Path.Filename.ofString! "base")) (Path.ofPosixString! "../up")
]

open Lean Elab Command in
#eval show CommandElabM Unit from do
  for h : i in [0:errors.size] do
    let printed := toString (repr errors[i])
    match Parser.runParserCategory (← getEnv) `term printed with
    | .error msg => throwError "{printed} does not parse: {msg}"
    | .ok stx =>
      let term : Term := ⟨stx⟩
      elabCommand (← `(#guard ($term : Path.Error) = errors[$(quote i)]!))

end RoundTrip
