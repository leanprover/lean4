/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Init.Data.ByteArray
public import Init.Data.ByteArray.Lex
public import Init.Data.String
public import Init.Data.Ord.Array
public import Init.Data.Ord.UInt
public import Init.Data.Repr
import Init.Omega

-- Exposed so that `Path.ValidFilename` and `Path.ValidExtension`, which are built from the
-- definitions below, stay decidable by `decide` in modules that import `Std.Path`.
@[expose] public section

/-!
# Path bytes

`Std.Path` stores every component as raw bytes rather than as a `String`: a path is an arbitrary
byte string on POSIX and a possibly ill-formed UTF-16 string on Windows, so on neither platform is
it guaranteed to be valid UTF-8, which every `String` is.

The Windows bytes are WTF-8, the extension of UTF-8 that gives an unpaired surrogate — which a
Windows path may legally hold and a `Char` may not — a three-byte encoding of its own. Both
encodings put the high bit on every byte of a multi-byte sequence, so the ASCII bytes the parsers
give meaning to never occur inside a character.

This module holds the byte-level operations the path API needs. Wherever the API hands a component
back as a `String` it decodes with `String.fromUTF8Lossy`.
-/

namespace Std.Path.Internal

set_option linter.all true

/--
The byte `/`.
-/
def slash : UInt8 := 0x2f

/--
The byte `\`.
-/
def backslash : UInt8 := 0x5c

/--
The byte `.`.
-/
def dot : UInt8 := 0x2e

/--
The byte `:`.
-/
def colon : UInt8 := 0x3a

/--
The byte `?`.
-/
def question : UInt8 := 0x3f

/--
The byte ` `.
-/
def space : UInt8 := 0x20

/--
The null byte, which no platform permits in a path.
-/
def nul : UInt8 := 0x00

/--
The bytes of `\\`, which introduce a UNC share or device path.
-/
def uncMarker : ByteArray := ⟨#[backslash, backslash]⟩

/--
The bytes of `\\?\`, which introduce a verbatim path.
-/
def verbatimMarker : ByteArray := ⟨#[backslash, backslash, question, backslash]⟩

/--
Whether `b` starts with a marker that makes Win32 hand the rest to the file system as written:
`\\?\`, or `\??\`, the NT object manager's name for the directory of DOS devices, which Win32
passes through as an NT path. Both are four bytes long.
-/
def startsWithVerbatimMarker (b : ByteArray) : Bool :=
  b.size ≥ 4 && b[0]! == backslash && b[3]! == backslash && b[2]! == question &&
    (b[1]! == backslash || b[1]! == question)

/--
The bytes of `UNC`, which mark a verbatim path as naming a network share.
-/
def uncTag : ByteArray := "UNC".toByteArray

/--
The bytes of `\\.\`, which open the device namespace: what follows names a device rather than a
file, so `\\.\PhysicalDrive0` is raw access to a disk and `\\.\NUL` is the null device.
-/
def deviceMarker : ByteArray := ⟨#[backslash, backslash, dot, backslash]⟩

/--
The bytes of `GLOBALROOT`, the verbatim volume that opens the NT object namespace: `\\?\GLOBALROOT`
reaches `\Device\…` and so escapes the drive letters entirely.
-/
def globalRootTag : ByteArray := "GLOBALROOT".toByteArray

/--
The bytes of `.`, the current-directory segment.
-/
def dotBytes : ByteArray := ⟨#[dot]⟩

/--
The bytes of `..`, the parent-directory segment.
-/
def dotDotBytes : ByteArray := ⟨#[dot, dot]⟩

/--
The bytes of `/`, the POSIX root separator.
-/
def slashBytes : ByteArray := ⟨#[slash]⟩

/--
The bytes of `\`, the Windows root separator.
-/
def backslashBytes : ByteArray := ⟨#[backslash]⟩

/--
Whether `b` is an ASCII letter, the only drive letters Windows accepts.
-/
def isDriveLetter (b : UInt8) : Bool :=
  ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8) || ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8)

/--
Whether `b` is a bare drive-letter volume such as `C:`.

This is the one Windows volume that names no location on its own: `C:foo` is relative to the working
directory of drive `C:`, whereas every other volume (`\\server\share`, `\\.\COM42`, `\\?\x`) is
absolute as it stands.
-/
def isDrivePrefix (b : ByteArray) : Bool :=
  b.size == 2 && isDriveLetter b[0]! && b[1]! == colon

/--
Whether Windows syntax reads `b`, standing first in a path, as starting with a drive volume (`C:`).
-/
def startsWithDrive (b : ByteArray) : Bool :=
  2 ≤ b.size && isDriveLetter b[0]! && b[1]! == colon

/--
`b` with every ASCII letter uppercased.
-/
def toUpperBytes (b : ByteArray) : ByteArray :=
  ⟨b.data.map UInt8.toAsciiUpper⟩

/--
`a` and `b` ordered as `toUpperBytes a` and `toUpperBytes b` are, read in place.
-/
def compareFolded (a b : ByteArray) : Ordering :=
  go 0
where
  go (i : Nat) : Ordering :=
    if h : i < a.size then
      if h' : i < b.size then
        match compare a[i].toAsciiUpper b[i].toAsciiUpper with
        | .eq => go (i + 1)
        | o => o
      else .gt
    else if i < b.size then .lt
    else .eq
  termination_by a.size - i

/--
Whether `b` is a separator in Windows syntax, which accepts both `\` and `/`.
-/
def isWinSep (b : UInt8) : Bool :=
  b == backslash || b == slash

/--
Whether every byte of `b` satisfies `p`.

Written as a scan down the index rather than with `ByteArray.findIdx?` because well-founded
recursion does not reduce in the kernel, and `ValidFilename` has to stay decidable by `decide`.
-/
def allBytes (b : ByteArray) (p : UInt8 → Bool) : Bool :=
  go b.size
where
  go : Nat → Bool
    | 0 => true
    | i + 1 => p b[i]! && go i

/--
Whether `b` is the `.` or `..` segment.
-/
def isDotSegment (b : ByteArray) : Bool :=
  0 < b.size && b.size ≤ 2 && allBytes b (· == dot)

/--
Whether `b` may appear in a file name: not a separator on either platform, and not the null byte,
which no platform permits.
-/
def isFilenameByte (b : UInt8) : Bool :=
  b != slash && b != backslash && b != nul

/--
Whether `b` may appear in a file extension: valid in a file name, and not the `.` that separates one
extension from the next.
-/
def isExtensionByte (b : UInt8) : Bool :=
  isFilenameByte b && b != dot

/--
Whether `b` may appear in a Windows file name.

Windows keeps the ASCII control bytes and seven printable ones for itself: `"`, `*`, `:`, `<`, `>`,
`?`, and `|`. A `:` opens an alternate data stream rather than naming a file, `?` and `*` are the
wildcards the file system APIs expand, and the rest are rejected outright, so a name holding one
reaches a different file or none at all.
-/
def isPortableWindowsByte (b : UInt8) : Bool :=
  isFilenameByte b && space ≤ b &&
    -- `"`, `*`, `:`, `<`, `>`, `?`, `|`
    b != 0x22 && b != 0x2a && b != colon && b != 0x3c && b != 0x3e && b != question && b != 0x7c

/--
Whether the `n` bytes of `b` from `s`, a name's stem with its trailing spaces already dropped, are
one of the device names `isReservedDeviceName` lists. Read in place.
-/
def isReservedStem (b : ByteArray) (s n : Nat) : Bool :=
  let upperIs (i : Nat) (c : Char) : Bool := b[s + i]!.toAsciiUpper == c.toUInt8
  -- Only called once the stem is known to be at least 3 bytes long.
  let starts (c₀ c₁ c₂ : Char) : Bool := upperIs 0 c₀ && upperIs 1 c₁ && upperIs 2 c₂
  if n == 3 then
    starts 'C' 'O' 'N' || starts 'P' 'R' 'N' || starts 'A' 'U' 'X' || starts 'N' 'U' 'L'
  else if n == 4 then
    (starts 'C' 'O' 'M' || starts 'L' 'P' 'T') && '0'.toUInt8 ≤ b[s + 3]! &&
      b[s + 3]! ≤ '9'.toUInt8
  else if n == 5 then
    -- `COM¹`–`COM³` and `LPT¹`–`LPT³`: superscript digits, `C2 B9`, `C2 B2` and `C2 B3` in UTF-8.
    (starts 'C' 'O' 'M' || starts 'L' 'P' 'T') && b[s + 3]! == 0xC2 &&
      (b[s + 4]! == 0xB9 || b[s + 4]! == 0xB2 || b[s + 4]! == 0xB3)
  else if n == 6 then
    starts 'C' 'O' 'N' && upperIs 3 'I' && upperIs 4 'N' && b[s + 5]! == '$'.toUInt8
  else if n == 7 then
    starts 'C' 'O' 'N' && upperIs 3 'O' && upperIs 4 'U' && upperIs 5 'T' &&
      b[s + 6]! == '$'.toUInt8
  else false

/--
`j` moved back over the spaces in front of it in `b`, but not before `s`.
-/
def trimSpacesBack (b : ByteArray) (s j : Nat) : Nat :=
  if s < j ∧ b[j - 1]! == space then trimSpacesBack b s (j - 1) else j
termination_by j

/--
Whether the name `[s, e)` of `b`, whose stem ends at `d` (its first `.`, or `e`), is reserved:
`isReservedDeviceName` given the stem.
-/
def isReservedStemBefore (b : ByteArray) (s d : Nat) : Bool :=
  isReservedStem b s (trimSpacesBack b s d - s)

/--
Whether the name `[s, e)` of `b`, whose stem ends at `d` and whose bytes are already known to be
portable, is one Windows reads as itself: non-empty, not ending in `.` or a space, and not reserved.
-/
def isPortableNameShape (b : ByteArray) (s d e : Nat) : Bool :=
  s < e && b[e - 1]! != dot && b[e - 1]! != space && !isReservedStemBefore b s d

/--
Whether `b` names one of the DOS devices Windows reserves in every directory: `CON`, `PRN`, `AUX`,
`NUL`, `COM0`–`COM9`, `COM¹`–`COM³`, `LPT0`–`LPT9`, `LPT¹`–`LPT³`, `CONIN$`, and `CONOUT$`.

The reservation is on the name up to its first `.`, ignores case, and survives trailing spaces,
which Win32 strips before the lookup: `con`, `CON.txt`, `CON .txt`, and `com1.tar.gz` all reach the
console or a serial port rather than a file of that name.

Reads `b` in place: only a stem of 3 to 7 bytes can be reserved, so every other name is decided by
its length.
-/
def isReservedDeviceName (b : ByteArray) : Bool :=
  isReservedStemBefore b 0 ((b.findIdx? (· == dot)).getD b.size)

/--
Whether `b` is a file name Windows reads back as itself.

Windows strips a trailing `.` or space from a name, reserves the DOS device names in every
directory, and gives seven printable ASCII bytes and the control bytes a meaning of their own. A
name failing any of those is one the OS resolves to something else, or to nothing.

This is about the syntax Win32 applies on its way to the file system, not about `ValidFilename`:
every one of these names is an ordinary POSIX file name, and a verbatim (`\\?\`) path reaches all of
them, which is why `ValidFilename` does not include this check.
-/
def isPortableWindowsName (b : ByteArray) : Bool :=
  allBytes b isPortableWindowsByte &&
    isPortableNameShape b 0 ((b.findIdx? (· == dot)).getD b.size) b.size

/--
Whether `b` begins with the byte `x`.
-/
def startsWithByte (b : ByteArray) (x : UInt8) : Bool :=
  if h : 0 < b.size then b[0] == x else false

/--
Whether `b` begins with `pre`.
-/
def startsWithBytes (b pre : ByteArray) : Bool :=
  pre.size ≤ b.size && go pre.size
where
  go : Nat → Bool
    | 0 => true
    | i + 1 => b[i]! == pre[i]! && go i

/--
Whether `volume` opens a namespace in which what follows names a device rather than a file.

`\\.\` is the device namespace itself, so `\\.\PhysicalDrive0` is raw disk access and `\\.\NUL` is
the null device. `\\?\GLOBALROOT` and `\??\GLOBALROOT` are the verbatim volume that reaches the NT
object namespace, and so leads out of the drive letters altogether. Neither is a location a path
built from names can be expected to land in, and the parser writes the volume out of the caller's
bytes, so a path whose whole text came from outside the program can carry one.
-/
def isDeviceNamespacePrefix (volume : ByteArray) : Bool :=
  startsWithBytes volume deviceMarker || volume == deviceMarker.extract 0 3
    || (startsWithVerbatimMarker volume
        && toUpperBytes (volume.extract verbatimMarker.size volume.size) == globalRootTag)


/--
Whether `b` contains the byte `x` anywhere.
-/
def containsByte (b : ByteArray) (x : UInt8) : Bool :=
  (b.findIdx? (· == x)).isSome

/--
The index of the last occurrence of `x` in `b`.
-/
def revFindByte? (b : ByteArray) (x : UInt8) : Option Nat :=
  go b.size
where
  go : Nat → Option Nat
    | 0 => none
    | i + 1 => if b[i]! == x then some i else go i

/--
Raw bytes as a term that rebuilds them: a string literal encoded back with `toByteArray` when they
are valid UTF-8, and the underlying byte array otherwise.

Windows bytes are WTF-8, so a path holding an unpaired surrogate takes the second form even though
it is a perfectly ordinary path there. The result is parenthesized where it needs to be, so it can
be dropped straight into argument position.
-/
def reprBytes (b : ByteArray) : Std.Format :=
  match String.fromUTF8? b with
  | some s => repr s ++ ".toByteArray"
  | none => "(ByteArray.mk " ++ repr b.data ++ ")"

end Std.Path.Internal
