/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Init.System.IO
public import Init.System.Platform
public import Std.Path.Component
public import Std.Path.Internal.Bytes
import Std.Internal.Wtf8
import Init.Data.ToString.Macro

public section

/-!
# Path.Filename

`Path.Filename` and `Path.Extension`, the validated single name and extension a path is built from,
the name surgery on them, and the conventions a `Path.Flavor` names: its separator, its search path
separator, and the extension of an executable.
-/

namespace Std.Path

set_option linter.all true

/--
Where the stem of `name` starts: past the run of leading dots that marks a dotfile, which introduces
no extension, so `..a` is all stem. A name that is nothing but dots is all stem too.
-/
private def stemStart (name : ByteArray) : Nat :=
  (name.findIdx? (· != Internal.dot)).getD name.size

/--
Where the first `.` of `name` past its leading run of dots sits, or the end of the name when there is
none.
-/
private def stemEnd (name : ByteArray) : Nat :=
  (name.findIdx? (· == Internal.dot) (start := stemStart name)).getD name.size

/--
Where the last `.` of `name` past its leading run of dots sits, if it has one. A dot in the leading
run does not count: `.gitignore` and `..a` have none.
-/
private def lastDot? (name : ByteArray) : Option Nat :=
  (Internal.revFindByte? name Internal.dot).filter (· ≥ max 1 (stemStart name))

/--
Where the `.` that introduces the last extension of `name` sits, if it has one: `lastDot?`, unless
that dot ends the name, since `a.` has no extension.
-/
private def extensionDot? (name : ByteArray) : Option Nat :=
  (lastDot? name).filter (· + 1 < name.size)

/--
A valid file name: non-empty, not `.` or `..`, and contains no separator (`/`, `\`) or null byte.

`Filename.ofString?` and `Filename.ofBytes?` check it. There is no length limit: how long a name may
be is the volume's to decide, and the OS reports a name that is too long when it is used.
-/
abbrev ValidFilename (x : ByteArray) : Prop :=
  ¬x.isEmpty ∧ ¬Internal.isDotSegment x ∧ Internal.allBytes x Internal.isFilenameByte

/--
A valid file extension: non-empty and contains no separator (`/`, `\`), dot (`.`), or null byte.
Written without the leading `.`, which the operations that take one add themselves.
-/
abbrev ValidExtension (x : ByteArray) : Prop :=
  ¬x.isEmpty ∧ Internal.allBytes x Internal.isExtensionByte

/--
A single file name, such as `Main.lean`: never empty, `.` or `..`, and holding no separator or null
byte, so it names exactly one entry of a directory.

Build one with `ofString?` or `ofBytes?`, which check those rules.
-/
structure Filename where
  private mk ::

  /--
  The file name, as raw bytes.
  -/
  bytes : ByteArray

  /--
  `bytes` satisfies `ValidFilename`.
  -/
  valid : ValidFilename bytes
deriving DecidableEq

namespace Filename

/--
The file name `_`, which a failed `ofString!` or `ofBytes!` returns. Unlike the null-byte
`default` of `Path`, it is a valid name, which names an entry inside a directory, so a program that
carries on past the panic touches a wrong file rather than escaping the directory.
-/
@[no_expose] instance : Inhabited Filename := ⟨⟨"_".toByteArray, by decide⟩⟩

/--
The hash of the bytes.
-/
instance : Hashable Filename := ⟨(hash ·.bytes)⟩

/--
File names sort by their bytes, with a proper prefix ahead of what extends it.
-/
instance : Ord Filename := ⟨(compare ·.bytes ·.bytes)⟩

instance : LT Filename := ltOfOrd
instance : LE Filename := leOfOrd

/--
`b` as a `Filename`, or `none` if it fails `ValidFilename`.
-/
def ofBytes? (b : ByteArray) : Option Filename :=
  if h : ValidFilename b then some ⟨b, h⟩ else none

/--
`b` as a `Filename`, panicking with an error message if it fails `ValidFilename`. See `ofString!`
for what a panic yields.
-/
def ofBytes! (b : ByteArray) : Filename :=
  match ofBytes? b with
  | some name => name
  | none => panic! s!"invalid file name: {(String.fromUTF8Lossy b).quote}"

/--
The UTF-8 encoding of `s` as a `Filename`, or `none` if it fails `ValidFilename`. This is the one to
use for a name from outside the program.
-/
def ofString? (s : String) : Option Filename :=
  ofBytes? s.toByteArray

/--
The UTF-8 encoding of `s` as a `Filename`, panicking with an error message if it fails
`ValidFilename`.

Only for a name written in the source. A panic yields the file name `_` rather than stopping the
program, so `ofString! "../etc"` names an entry `_`: a wrong file, not an escape.
-/
def ofString! (s : String) : Filename :=
  ofBytes! s.toByteArray

/--
A file name as the term that rebuilds it: `ofString!`, or `ofBytes!` for bytes that are not valid
UTF-8.
-/
instance : Repr Filename where
  reprPrec f prec :=
    match String.fromUTF8? f.bytes with
    | some s => Repr.addAppParen ("Std.Path.Filename.ofString! " ++ repr s) prec
    | none => Repr.addAppParen ("Std.Path.Filename.ofBytes! " ++ Internal.reprBytes f.bytes) prec

/--
The file name decoded as UTF-8, with each ill-formed sequence replaced by `U+FFFD`. Use `bytes` to
get the name back exactly as it was parsed.
-/
protected def toString (f : Filename) : String :=
  String.fromUTF8Lossy f.bytes

/--
A file name as its raw bytes, `bytes`.
-/
instance : Coe Filename ByteArray := ⟨Filename.bytes⟩

/--
The name decoded lossily, as `Filename.toString`.
-/
instance : ToString Filename := ⟨Filename.toString⟩

/--
Whether the file name starts with `.` (a Unix-style hidden file, e.g. `.gitignore`).
-/
def isHidden (f : Filename) : Bool :=
  Internal.startsWithByte f.bytes Internal.dot

end Filename

/--
A validated file extension, without the leading `.`, such as `lean`: never empty, and holding no
separator, `.`, or null byte.

Build one with `ofString?` or `ofBytes?`.
-/
structure Extension where
  private mk ::

  /--
  The extension, without the leading `.`, as raw bytes.
  -/
  bytes : ByteArray

  /--
  `bytes` satisfies `ValidExtension`.
  -/
  valid : ValidExtension bytes
deriving DecidableEq

namespace Extension

/--
The extension `_`, which a failed `ofString!` or `ofBytes!` returns, a valid extension like the
`default` of `Filename`.
-/
@[no_expose] instance : Inhabited Extension := ⟨⟨"_".toByteArray, by decide⟩⟩

/--
The hash of the bytes.
-/
instance : Hashable Extension := ⟨(hash ·.bytes)⟩

/--
Extensions sort by their bytes, with a proper prefix ahead of what extends it.
-/
instance : Ord Extension := ⟨(compare ·.bytes ·.bytes)⟩

instance : LT Extension := ltOfOrd
instance : LE Extension := leOfOrd

/--
`b` as an `Extension`, or `none` if it fails `ValidExtension`.
-/
def ofBytes? (b : ByteArray) : Option Extension :=
  if h : ValidExtension b then some ⟨b, h⟩ else none

/--
`b` as an `Extension`, panicking with an error message if it fails `ValidExtension`.
-/
def ofBytes! (b : ByteArray) : Extension :=
  match ofBytes? b with
  | some ext => ext
  | none => panic! s!"invalid extension: {(String.fromUTF8Lossy b).quote}"

/--
The UTF-8 encoding of `s` as an `Extension`, or `none` if it fails `ValidExtension`.
-/
def ofString? (s : String) : Option Extension :=
  ofBytes? s.toByteArray

/--
The UTF-8 encoding of `s` as an `Extension`, panicking with an error message if it fails
`ValidExtension`.

Only for an extension written in the source. A panic yields the extension `_` rather than stopping
the program.
-/
def ofString! (s : String) : Extension :=
  ofBytes! s.toByteArray

/--
An extension as the term that rebuilds it: `ofString!`, or `ofBytes!` for bytes that are not valid
UTF-8.
-/
instance : Repr Extension where
  reprPrec e prec :=
    match String.fromUTF8? e.bytes with
    | some s => Repr.addAppParen ("Std.Path.Extension.ofString! " ++ repr s) prec
    | none => Repr.addAppParen ("Std.Path.Extension.ofBytes! " ++ Internal.reprBytes e.bytes) prec

/--
The extension decoded as UTF-8, with each ill-formed sequence replaced by `U+FFFD`. Use `bytes` to
get the extension back exactly as it was parsed.
-/
protected def toString (e : Extension) : String :=
  String.fromUTF8Lossy e.bytes

/--
An extension as its raw bytes, `bytes`, without the leading `.`.
-/
instance : Coe Extension ByteArray := ⟨Extension.bytes⟩

/--
The extension decoded lossily, as `Extension.toString`.
-/
instance : ToString Extension := ⟨Extension.toString⟩

end Extension

/-!
The name surgery below works on a `Filename`.
-/

/--
`name` up to the `.` that introduces its last extension, or all of `name` when it has none.
-/
private def stemOf (name : ByteArray) : ByteArray :=
  (extensionDot? name).elim name (name.extract 0 ·)

namespace Filename

/--
The name up to the `.` that introduces its last extension: `archive.tar` for `archive.tar.gz`, and
the whole name when it has no extension.

A run of leading dots marks a dotfile and introduces no extension, so `.gitignore` and `..a` are
their own stems, and so does a trailing `.`, so `a.` and `a.b.` are too.
-/
def fileStem (f : Filename) : Filename :=
  -- Never empty or a dot name: the cut is past the leading dots, and past at least one other byte.
  (ofBytes? (stemOf f.bytes)).getD f

/--
The name up to the `.` that introduces its first extension: `archive` for `archive.tar.gz`, and
`.hidden` for `.hidden.tar.gz`.

A name with no extension is its own prefix, as it is its own stem, so `.gitignore`, `a.` and `a.b.`
are too. A name with an extension is cut at its first `.` past the leading dots, so the prefix is
always a prefix of the stem: `a..b` and `a.b..c` give `a`.
-/
def filePrefix (f : Filename) : Filename :=
  match extensionDot? f.bytes with
  | none => f
  -- The first `.` past the leading dots follows at least one other byte, so the cut is never empty
  -- or a dot name.
  | some _ => (ofBytes? (f.bytes.extract 0 (stemEnd f.bytes))).getD f

/--
The last extension, without the leading `.`.

`none` when the name has none, including the trailing-dot `"a."`, whose extension would be empty,
and the dotfile `".gitignore"`, whose leading `.` introduces no extension.
-/
def extension? (f : Filename) : Option Extension := do
  let dot ← extensionDot? f.bytes
  Extension.ofBytes? (f.bytes.extract (dot + 1) f.bytes.size)

/--
Whether the name has at least one extension.
-/
def hasExtension (f : Filename) : Bool :=
  f.extension?.isSome

/--
Replace the last extension with `ext`, appending it if the name has none.

"Has none" is what `hasExtension` reports, so a name ending in `.` is appended to rather than
truncated: `"backup."` becomes `"backup..gz"`. A name made only of dots has no stem for an extension
to follow: `"..."` becomes `"....gz"`, which a leading run of dots makes a dotfile with no
extension.
-/
def withExtension (f : Filename) (ext : Extension) : Filename :=
  -- A stem is never empty and `ext` holds no separator, `.`, or null byte, so the fallback is
  -- unreachable.
  (ofBytes? (stemOf f.bytes ++ Internal.dotBytes ++ ext.bytes)).getD f

/--
Append `ext` to the name, keeping any extension it already has.
-/
def addExtension (f : Filename) (ext : Extension) : Filename :=
  (ofBytes? (f.bytes ++ Internal.dotBytes ++ ext.bytes)).getD f

/--
Remove the last extension, keeping any earlier ones.

Unchanged when the name carries no `.` past its leading dots. The `.` need not introduce an
`Extension`, so a trailing dot is stripped and `"a."` becomes `"a"`.
-/
def removeExtension (f : Filename) : Filename :=
  match lastDot? f.bytes with
  | none => f
  | some dot => (ofBytes? (f.bytes.extract 0 dot)).getD f

/--
Replace the stem — all of the name before the last extension, or the whole name when it has none —
with `stem`, keeping that extension, so `"archive.tar.gz"` becomes `"backup.gz"`.

`stem` is spliced in as written, so `(f.withFileStem stem).fileStem = stem` holds whenever `f` has
an extension or `stem` has none. A stem made only of dots leaves no room for an extension behind
it, since the dots would read as the leading run of a dotfile: the result is then `stem` alone, and
the extension is dropped, so `"a.txt"` with the stem `"..."` becomes `"..."`.
-/
def withFileStem (f : Filename) (stem : Filename) : Filename :=
  match extensionDot? f.bytes with
  | some dot =>
    if stemStart stem.bytes == stem.bytes.size then stem
    else (ofBytes? (stem.bytes ++ f.bytes.extract dot f.bytes.size)).getD f
  | none => stem

/--
Whether Windows opens this name as the name it says, outside a verbatim path.

`false` for a name Win32 rewrites — one ending in `.` or a space, or a reserved device name such as
`CON`, `NUL`, `COM1` or `LPT¹` — for a name holding a `:`, which NTFS reads as an alternate data
stream, for one holding a byte Windows keeps for itself (`"`, `*`, `<`, `>`, `?`, `|`, a control
byte), and for one that is not well-formed WTF-8.

A device name is reserved up to its first `.`, so `CON.txt` and `NUL.tar.gz` are refused too. Which
of those a given Windows version still treats as the device has changed over time, so this refuses
all of them: the safe answer for a name a program is about to create.
-/
def isWindowsPortable (f : Filename) : Bool :=
  Std.Internal.Wtf8.isWellFormed f.bytes && Internal.isPortableWindowsName f.bytes

end Filename

namespace Flavor

/--
The flavour of the OS this program runs on: `windows` on Windows and `posix` elsewhere.

Read in `IO`, so a metaprogram cannot bake the machine it was compiled on into its output. This is
the one place the library reads the host.
-/
def host : IO Flavor :=
  return if System.Platform.isWindows then .windows else .posix

/--
The separator this syntax writes between names: `\` for Windows, and `/` for POSIX and neutral
paths.
-/
def separator : Flavor → Char
  | .windows => '\\'
  | _ => '/'

/--
The character that separates the entries of a search path such as `PATH` in this syntax: `;` for
Windows and `:` for POSIX. A neutral path belongs to no platform, and `:` is what it gets.
-/
def searchPathSeparator : Flavor → Char
  | .windows => ';'
  | _ => ':'

/--
The extension an executable binary carries in this syntax: `exe` for Windows, and none for the
others, where an executable needs no extension at all.

`Filename.addExtension` takes an `Extension`, so the `none` case is the one to skip, here for a
`name : Filename`:

```lean
let exe := match (← Path.Flavor.host).exeExtension with
  | some ext => name.addExtension ext
  | none => name
```
-/
def exeExtension : Flavor → Option Extension
  | .windows => some ⟨"exe".toByteArray, by decide⟩
  | _ => none

end Flavor

end Std.Path
