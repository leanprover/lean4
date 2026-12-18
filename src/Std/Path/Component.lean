/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Init.Data.String
public import Init.Data.Array.Basic
public import Init.Data.Option.Basic
public import Init.Data.BEq
public import Init.Data.Hashable
public import Init.Data.Ord.Basic
public import Init.Data.Repr
public import Init.Data.ToString.Basic
public import Std.Path.Internal.Bytes

public section

/-!
# Path.Flavor, Path.Anchor and Path.Segment

A `Std.Path` is a `Path.Flavor` and the bytes written in it. Reading those bytes in that syntax
gives a `Path.Anchor`, what the path is anchored to, and an array of `Path.Segment`s, each one `.`,
`..`, or ordinary name. The `Path` structure itself is defined in `Std.Path.Basic`.
-/

namespace Std.Path

set_option linter.all true

open Std.Path.Internal

/--
The syntax a path's bytes are written in, which decides how every query reads them.
-/
inductive Flavor where

  /--
  A relative path that POSIX and Windows syntax read the same way: `/` separates, and it has no
  root, no volume, no `\`, and no first name Windows would read as a drive (`C:x`).

  The one flavour whose meaning does not depend on the OS that reads it, so it is the one to store
  in anything another OS may load, such as an `.olean`. POSIX reads it as written, and Windows reads
  each `/` as its separator.
  -/
  | neutral

  /--
  POSIX syntax: `/` is the only separator and a leading one is the root.
  -/
  | posix

  /--
  Windows syntax: `\` and `/` both separate, and a volume may come first: a drive letter, a UNC
  share, a device, or a verbatim path's volume.
  -/
  | windows
deriving Inhabited, DecidableEq, Hashable, Repr, Ord

/--
The name of the syntax, for messages: `neutral`, `POSIX` or `Windows`.
-/
protected def Flavor.toString : Flavor → String
  | .neutral => "neutral"
  | .posix => "POSIX"
  | .windows => "Windows"

instance : ToString Flavor := ⟨Flavor.toString⟩

instance : Std.LawfulEqOrd Flavor where
  compare_self {a} := by cases a <;> decide
  eq_of_compare {a b} := by cases a <;> cases b <;> decide

/--
What a path is anchored to, as its bytes spell it.

`posix`, `posixDoubleSlash` and `windows` can only come from the syntax of the same name, while
`relative`, no anchor at all, is what every syntax reads a plain relative path as. The anchor is
about the bytes, and `Path.Flavor.neutral` is a promise about the syntaxes: every path of that
flavour has a `relative` anchor, but so does a relative POSIX path holding `\`, which Windows reads
as more names.
-/
inductive Anchor where

  /--
  Nothing: the path is relative to the working directory, such as `src/Main.lean`.
  -/
  | relative

  /--
  The POSIX root `/`, written as one slash or as three or more. Always absolute.
  -/
  | posix

  /--
  The POSIX root written as exactly two slashes, as in `//srv/x`. POSIX leaves what such a path
  names to the system (some read `//srv` as a network host), so it is kept apart from `/`: `//a` and
  `/a` are different paths, and neither is under the other. Always absolute.
  -/
  | posixDoubleSlash

  /--
  A Windows anchor: an optional volume and whether a root separator follows it, e.g. `C:\`, `C:`,
  `\`, or `\\server\share`.

  `volume` holds the volume without a trailing separator, spelled as `volume?` describes. Only a
  bare drive letter (`C:`) leaves the anchor relative, so whether `volume` is one is all the
  structure it needs.

  Build this with `Anchor.ofWindows`, which maps the combination with neither a volume nor a root —
  which anchors the path to nothing at all — onto `relative`.
  -/
  | windows (volume : Option ByteArray) (rooted : Bool)
deriving Inhabited, DecidableEq

namespace Anchor

/--
Whether the anchor starts at a root: it writes a root separator, or carries a volume that supplies
one (any volume but a bare drive letter, e.g. `\\server\share`).
-/
def hasRoot : Anchor → Bool
  | .posix | .posixDoubleSlash => true
  | .relative => false
  | .windows volume rooted => rooted || volume.any (!isDrivePrefix ·)

/--
`BEq` is `.eq` of this order, so a Windows volume is folded to one case before comparing and the
anchors of `c:\` and `C:\` compare `.eq`. Like `BEq`, that makes it coarser than the propositional
equality `DecidableEq` decides.

Anchors sort by kind — `relative`, then `posix`, then `posixDoubleSlash`, then `windows` — and two
Windows anchors by volume, then by whether they start at a root.
-/
instance : Ord Anchor where
  compare
    | a₁@(.windows p₁ _), a₂@(.windows p₂ _) =>
        let byVolume : Ordering := match p₁, p₂ with
          | none, none => .eq
          | none, some _ => .lt
          | some _, none => .gt
          | some b₁, some b₂ => compareFolded b₁ b₂
        byVolume.then (compare a₁.hasRoot a₂.hasRoot)
    | a₁, a₂ => compare a₁.ctorIdx a₂.ctorIdx

/--
Two anchors are equal when they name the same location. The case of a Windows volume is folded
throughout — the drive letter, a UNC server and share, a device name, the volume of a verbatim path
— since Windows resolves every one of them case-insensitively, so `c:\foo == C:\foo` and
`\\?\unc\srv\shr == \\?\UNC\srv\shr`.

Two anchors also agree when one writes a root separator and the other has a volume that supplies
one, since they start at the same place: `\\server\share` and `\\server\share\` are equal, while
the drive-relative `C:` and the rooted `C:\` are not.

This is deliberately coarser than the propositional equality `DecidableEq` decides, which stays byte
identity, so `LawfulBEq Anchor` does not hold: the pairs above are still spelled differently. Use
`==` to ask whether two anchors name the same place and `=` to ask whether they are the same bytes.

Note this folds only the volume. A verbatim path is not equal to the plain path naming the same
location — `\\?\C:\x` and `C:\x` carry different volumes — because Windows reads `.` and `..`
below one and not the other, so the two are not interchangeable.
-/
instance : BEq Anchor := ⟨(compare · · == .eq)⟩

instance : LT Anchor := ltOfOrd
instance : LE Anchor := leOfOrd

/--
An anchor as the term that rebuilds it. A Windows volume is shown as it is stored, in the case it
was written in.
-/
instance : Repr Anchor where
  reprPrec a prec :=
    match a with
    | .relative => "Std.Path.Anchor.relative"
    | .posix => "Std.Path.Anchor.posix"
    | .posixDoubleSlash => "Std.Path.Anchor.posixDoubleSlash"
    | .windows volume rooted =>
      let volumeRepr := match volume with
        | none => ("none" : Std.Format)
        | some b => "(some " ++ reprBytes b ++ ")"
      Repr.addAppParen ("Std.Path.Anchor.windows " ++ volumeRepr ++ " " ++ repr rooted) prec

/--
Hashes agree with `BEq`: a Windows volume is folded to one case before hashing and a volume that
supplies a root hashes as rooted, so every pair the two call equal lands in the same bucket.
-/
instance : Hashable Anchor where
  hash
    | .relative => 3
    | .posix => 5
    | .posixDoubleSlash => 11
    | a@(.windows volume _) =>
        mixHash 7 (mixHash (hash a.hasRoot) (hash (volume.map toUpperBytes)))

/--
A Windows anchor with the volume `volume` and a root separator if `rooted`.

A Windows path with neither is anchored to nothing, so it is `relative`: `a\b` and `a/b` read as the
same anchor as the POSIX `a/b`.

The parser stores the volume with its separators written as `\` and its letters in the case they
were written in. The case of a drive letter is folded by `==` rather than at construction — see the
`BEq` instance.
-/
def ofWindows (volume : Option ByteArray) (rooted : Bool) : Anchor :=
  if volume.isNone && !rooted then .relative else .windows volume rooted

/--
The Windows volume this anchor carries, as raw bytes and without a trailing separator, if any: a
drive (`C:`), a share (`\\server\share`), a device (`\\.\COM42`), or the volume of a verbatim path
(`\\?\C:`). Its separators are written as `\`, and a `?` server as `.`, whatever the path spelled;
a verbatim volume, which Windows does not normalize, is kept byte for byte as written.
-/
def volume? : Anchor → Option ByteArray
  | .windows volume _ => volume
  | _ => none

/--
The root separator the anchor writes out (`/`, `//` or `\`), or `none` if it writes none.

An anchor can start at a root without writing a separator, when its volume supplies one (e.g.
`\\server\share`); `hasRoot` accounts for that, this does not.
-/
def root? : Anchor → Option ByteArray
  | .posix => some slashBytes
  | .posixDoubleSlash => some (slashBytes.push slash)
  | .windows _ true => some backslashBytes
  | _ => none

/--
Whether the anchor introduces a verbatim path, i.e. carries the `\\?\` marker or its NT spelling
`\??\`.

Windows hands a verbatim path to the file system exactly as written, so `.` and `..` name
directories called `.` and `..` below it rather than the current and parent directory.

Only the literal backslash spellings mark a path verbatim, which is why the parser writes a `?` UNC
server as `.`: `//?/x` is a device path that Windows normalizes like any other, and canonicalizing
its separators into `\\?\x` would leave a path whose `.` and `..` were read as the current and
parent directory carrying an anchor that says they are ordinary names.
-/
def isVerbatim (a : Anchor) : Bool :=
  a.volume?.any startsWithVerbatimMarker

/--
Whether the anchor names a location that depends on no current directory.

`posix` and `posixDoubleSlash` always do. A Windows anchor needs a volume, plus either a root of its
own or one implied by that volume: `C:\foo` and `\\server\share` are absolute, while `C:foo` is
relative to the working directory of drive `C:` and `\foo` to whichever drive is current.
-/
def isAbsolute : Anchor → Bool
  | .relative => false
  | .posix | .posixDoubleSlash => true
  | .windows volume rooted => volume.any fun b => rooted || !isDrivePrefix b

end Anchor

/--
A single segment of a file system path: one name, or one `.` or `..`.

A segment carries no platform information of its own, so the segments below a `relative` anchor mean
the same thing in either syntax, as long as no name holds a byte one of them reads as a separator.
-/
inductive Segment where

  /--
  The special `.` segment, meaning "current directory".

  Kept by the parser, since the bytes hold it; `Path.components` skips it.
  -/
  | current

  /--
  The special `..` segment, meaning "parent directory".

  Preserved during parsing, and never resolved without the file system: a symbolic link makes
  `a/..` and `.` different directories.
  -/
  | parent

  /--
  An ordinary path segment — a file or directory name with no separators.

  `bytes` is the raw segment (e.g. the bytes of `"src"` or `"Main.lean"`).
  -/
  | normal (bytes : ByteArray)
deriving Inhabited, DecidableEq, Hashable, Ord

namespace Segment

/-!
Segments sort by kind first, so the two special names come ahead of every ordinary one, and
ordinary names sort by their bytes with a proper prefix ahead of what extends it. `.` and `..` are
distinct from the ordinary names spelled the same way, which only a verbatim Windows path produces.
-/

instance : LT Segment := ltOfOrd
instance : LE Segment := leOfOrd

/--
A segment as the term that rebuilds it.
-/
instance : Repr Segment where
  reprPrec s prec :=
    match s with
    | .current => "Std.Path.Segment.current"
    | .parent => "Std.Path.Segment.parent"
    | .normal bytes => Repr.addAppParen ("Std.Path.Segment.normal " ++ reprBytes bytes) prec

/--
Classify the raw bytes of one segment, recognizing the two special names.
-/
def ofBytes (b : ByteArray) : Segment :=
  if isDotSegment b then
    if b.size == 1 then .current else .parent
  else
    .normal b

/--
The segment as raw bytes, as it is written in a path.
-/
def bytes : Segment → ByteArray
  | .current => dotBytes
  | .parent => dotDotBytes
  | .normal bytes => bytes

/--
The segment decoded as UTF-8, with each ill-formed sequence replaced by `U+FFFD`. Use `bytes` to get
the segment back exactly as it was parsed.
-/
protected def toString (s : Segment) : String :=
  String.fromUTF8Lossy s.bytes

instance : ToString Segment := ⟨Segment.toString⟩

end Segment
end Std.Path
