/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Std.Path.Component
import Init.Omega

public section

/-!
# Path.Parser

POSIX and Windows path parsers for `Std.Path`.

Both parsers work on raw bytes. Every character they give meaning to (`/`, `\`, `:`, `?`, `.`) is
ASCII, and no byte below `0x80` appears inside a multi-byte UTF-8 or WTF-8 sequence, so a byte-level
scan splits such input exactly where a character-level one would while still accepting input that is
not valid UTF-8 at all. This holds only for those encodings: the same scan over UTF-16 code units
would read a separator out of the middle of a character.

Segments are sliced out of the input rather than accumulated byte by byte.

Neither parser can fail: any byte string the caller does not reject outright (empty, or containing a
null byte) denotes some path.
-/

namespace Std.Path.Internal

set_option linter.all true

/--
The index of the first byte at or after `i` that satisfies `p`, or `b.size` if there is none.
-/
private def findFrom (b : ByteArray) (p : UInt8 → Bool) (i : Nat) : Nat :=
  (b.findIdx? p (start := i)).getD b.size

/--
Whether `b` holds `pat` starting at index `i`, ignoring the case of ASCII letters.

Case-insensitive because the one caller matches the `UNC` tag of a verbatim path, which Windows
resolves through the object manager and so reads in any case.
-/
private def matchesAt (b pat : ByteArray) (i : Nat) : Bool :=
  i + pat.size ≤ b.size && go pat.size
where
  go : Nat → Bool
    | 0 => true
    | k + 1 => (b[i + k]!).toAsciiUpper == (pat[k]!).toAsciiUpper && go k

/--
The volume of a verbatim path — the literal `\\?\` marker plus the segment behind it, which names
the volume the rest of the path is read against — together with the index just past it, or `none` if
`b` does not carry the marker.

Only `\` ends the volume segment. Inside a verbatim path Windows gives `/` no meaning, so `\\?\a/b`
names one volume called `a/b` rather than an `a` holding a `b`.

`\\?\UNC\server\share` names a network share, and its two segments belong to the volume just as they
do in the non-verbatim `\\server\share`. Each must be a name right behind a single `\`: Windows does
not collapse a repeated `\` in a verbatim path, so there it leaves an empty name, and the volume
stops before it. So `\\?\UNC\server` with no share behind it is a volume of its own, as `\\server`
is, and `\\?\UNC\server\\share` has that volume followed by the segments `""` and `share`; a
`\\?\UNC` with no server behind it is an ordinary volume segment, so `\\?\UNC\\server\share` has
the segments `""`, `server` and `share`.

The `UNC` tag is recognized in any case, since Windows resolves it through the object manager: were
only the uppercase spelling a volume, `\\?\unc\server\share` would put the server and share in
ordinary segments below the root, outside the anchor that `\\?\UNC\server\share` gives them. The
tag is kept in the case it was written in.

The marker itself must be spelled with backslashes, since Windows normalizes `//?/x` like any other
path. `\\?\` with nothing behind it names no volume, so it is not one at all.

The NT spelling `\??\` is read the same way, since Win32 passes a path that starts with it through
unnormalized too. It keeps its own marker, so the path is written back as it came.
-/
private def scanVerbatimVolume (b : ByteArray) : Option (ByteArray × Nat) :=
  if !startsWithVerbatimMarker b then none else
  let n := verbatimMarker.size
  -- The end of the nonempty name right behind a `\` at `i`, if there is one.
  let nameAfter (i : Nat) : Option Nat :=
    if b[i]? == some backslash then
      let e := findFrom b (· == backslash) (i + 1)
      if i + 1 < e then some e else none
    else none
  let server := if matchesAt b uncTag n then nameAfter (n + uncTag.size) else none
  let e := match server with
    | some serverEnd => (nameAfter serverEnd).getD serverEnd
    | none => findFrom b (· == backslash) n
  if e == n then none else some (b.extract 0 e, e)

/--
The volume at the front of a non-verbatim Windows path, with its separators canonicalized to `\`,
together with the index just past it.

Only two shapes are a volume: a UNC share or device path (`\\` followed by up to two segments), and
a drive letter with its colon. A leading segment with neither a `:` nor a `\\` ahead of it is an
ordinary name, so `foo\bar` is anchored to nothing.

A `?` server is a device path: Win32 reads `//?/x` and `\\?/x` like `\\.\x`, normalizing it, and
only the exact `\\?\` spelling (handled by `scanVerbatimVolume`) is verbatim. So it is written back
as `.`, since canonicalizing the separators around a `?` would spell the verbatim marker.
-/
private def scanWindowsVolume (b : ByteArray) : Option ByteArray × Nat :=
  let unc :=
    if 2 ≤ b.size && isWinSep b[0]! && isWinSep b[1]! then
      let serverEnd := findFrom b isWinSep 2
      if 2 < serverEnd then
        let questionServer := serverEnd == 3 && b[2]! == question
        let shareStart := findFrom b (!isWinSep ·) serverEnd
        let shareEnd := findFrom b isWinSep shareStart
        let hasShare := serverEnd < shareStart && shareStart < shareEnd
        let e := if hasShare then shareEnd else serverEnd
        -- Already written as `\\server\share`, it is kept as written.
        if !questionServer && b[0]! == backslash && b[1]! == backslash &&
            (!hasShare || (shareStart == serverEnd + 1 && b[serverEnd]! == backslash)) then
          some (b.extract 0 e, e)
        else
          let server := if questionServer then dotBytes else b.extract 2 serverEnd
          if hasShare then
            some (uncMarker ++ server ++ backslashBytes ++ b.extract shareStart shareEnd, shareEnd)
          else
            some (uncMarker ++ server, serverEnd)
      else none
    else none
  match unc with
  | some (volume, e) => (some volume, e)
  | none =>
    if startsWithDrive b then (some (b.extract 0 2), 2)
    else (none, 0)

/--
How a path's bytes divide: what the path is anchored to, where its segments start, and the rules
they are read by.

Working this out reads only the anchor's bytes, so the queries that need nothing more — the anchor,
whether the path is absolute, its volume — cost nothing in the path's length, and the ones that walk
the segments do it over byte ranges instead of extracting each one.
-/
structure Layout where

  /--
  What the path is anchored to.
  -/
  anchor : Path.Anchor

  /--
  The index past the anchor's volume, where the segments may start.
  -/
  start : Nat

  /--
  Windows syntax, where `\` separates as well as `/`.
  -/
  windows : Bool

  /--
  A verbatim Windows path: only `\` separates, `.` and `..` are ordinary names, and a repeated
  separator leaves an empty name behind.
  -/
  verbatim : Bool

namespace Layout

/--
Whether `l`'s syntax reads `x` as a separator.
-/
@[inline]
def isSep (l : Layout) (x : UInt8) : Bool :=
  if l.verbatim then x == backslash else if l.windows then isWinSep x else x == slash

/-!
The segment cursor. A position "where a segment may start" is `l.start`, or one past the separator
that ended the previous segment. From there `nextSegment` finds where the next segment starts and
`segmentEnd` where it ends, and the segment after it may start one past that end, since the byte
there is a separator or the end of the path.

Outside a verbatim path a run of separators leaves no segment, so leading, repeated, and trailing
separators contribute nothing. In a verbatim path every separator ends a segment, so a repeated one
leaves an empty name behind, while a trailing one still only marks a directory, as in every other
syntax: `\\?\C:\a\` has the one segment `a`.
-/

/--
Where the next segment of `b` starts, looking from `i`, a position where a segment may start: `i`
itself in a verbatim path, and otherwise the first byte that is not a separator, also skipping `.`
segments if `skipDots`. At or past `b.size` if no segment is left.
-/
def nextSegment (l : Layout) (b : ByteArray) (skipDots : Bool) (i : Nat) : Nat :=
  if l.verbatim then i else go i
where
  go (i : Nat) : Nat :=
    if h : i < b.size then
      if l.isSep b[i] then go (i + 1)
      else if skipDots && b[i] == dot && (i + 1 == b.size || l.isSep b[i + 1]!) then go (i + 1)
      else i
    else i
  termination_by b.size - i

theorem le_nextSegment (l : Layout) (b : ByteArray) (d : Bool) (i : Nat) :
    i ≤ l.nextSegment b d i := by
  unfold nextSegment
  split
  · exact Nat.le_refl i
  · fun_induction nextSegment.go <;> omega

/--
Where the segment of `b` starting at `s` ends: at the next separator, or at the end of `b`.
-/
def segmentEnd (l : Layout) (b : ByteArray) (s : Nat) : Nat :=
  if h : s < b.size then
    if l.isSep b[s] then s else l.segmentEnd b (s + 1)
  else s
termination_by b.size - s

theorem le_segmentEnd (l : Layout) (b : ByteArray) (s : Nat) : s ≤ l.segmentEnd b s := by
  fun_induction segmentEnd <;> omega

/--
Fold `f` over the byte range `[s, e)` of every segment of `b`, in order.
-/
@[specialize]
def foldSegments (l : Layout) (b : ByteArray) (init : σ) (f : σ → Nat → Nat → σ) : σ :=
  go l.start init
where
  go (i : Nat) (acc : σ) : σ :=
    let s := l.nextSegment b false i
    if s < b.size then
      let e := l.segmentEnd b s
      go (e + 1) (f acc s e)
    else acc
  termination_by b.size - i
  decreasing_by
    have := l.le_nextSegment b false i
    have := l.le_segmentEnd b (l.nextSegment b false i)
    omega

/--
Whether `f` holds for the byte range `[s, e)` of a segment of `b` from `i` on, a position where a
segment may start, stopping at the first that does. `skipDots` as for `nextSegment`.
-/
@[specialize]
def anySegment (l : Layout) (b : ByteArray) (skipDots : Bool) (i : Nat) (f : Nat → Nat → Bool) :
    Bool :=
  let s := l.nextSegment b skipDots i
  if s < b.size then
    let e := l.segmentEnd b s
    f s e || l.anySegment b skipDots (e + 1) f
  else false
termination_by b.size - i
decreasing_by
  have := l.le_nextSegment b skipDots i
  have := l.le_segmentEnd b (l.nextSegment b skipDots i)
  omega

/--
Whether the segment `[s, e)` of `b` is the special `.` or `..`, which only outside a verbatim path
it is.
-/
@[inline]
def isDotRange (l : Layout) (b : ByteArray) (s e : Nat) : Bool :=
  !l.verbatim && s < e && e ≤ s + 2 && b[s]! == dot && b[e - 1]! == dot

/--
Whether the segment `[s, e)` of `b` is the special `.`, which only outside a verbatim path it is.
-/
@[inline]
def isCurrentRange (l : Layout) (b : ByteArray) (s e : Nat) : Bool :=
  !l.verbatim && e == s + 1 && b[s]! == dot

/--
Whether `b` ends in a separator that follows a component, which marks the last name as a directory.

A separator that is part of the anchor (`/`, `C:\`, `\\server\share\`) is not one, and neither is
one behind nothing but `.` segments (`./`, `/./`), which have no name for it to mark.
-/
def endsWithSeparator (l : Layout) (b : ByteArray) : Bool :=
  l.start < b.size && l.isSep b[b.size - 1]! && l.nextSegment b true l.start < b.size

/--
Where the segment of `b` that ends at `e` starts: just past the separator before it, or at
`l.start`.
-/
def segmentStartBefore (l : Layout) (b : ByteArray) (e : Nat) : Nat :=
  if h : l.start < e then
    if l.isSep b[e - 1]! then e else l.segmentStartBefore b (e - 1)
  else e
termination_by e

/--
Back from `e` over the separators in front of it, but not before `l.start`.
-/
def skipSeparatorsBack (l : Layout) (b : ByteArray) (e : Nat) : Nat :=
  if h : l.start < e then
    if l.isSep b[e - 1]! then l.skipSeparatorsBack b (e - 1) else e
  else e
termination_by e

/--
The byte range of the last component of `b`, i.e. of its last segment that is not `.`, read
backwards from the end; `none` if there is none.
-/
def lastComponent? (l : Layout) (b : ByteArray) : Option (Nat × Nat) :=
  if l.verbatim then
    if l.start < b.size then
      let e := if l.isSep b[b.size - 1]! then b.size - 1 else b.size
      some (l.segmentStartBefore b e, e)
    else none
  else go b.size b.size
where
  go (i e : Nat) : Option (Nat × Nat) :=
    if h : l.start < i then
      if l.isSep b[i - 1]! then
        if i < e && !l.isCurrentRange b i e then some (i, e) else go (i - 1) (i - 1)
      else go (i - 1) e
    else if i < e && !l.isCurrentRange b i e then some (i, e)
    else none
  termination_by i

end Layout

/--
The layout of a POSIX path, in which `/` is the only separator and a leading one is the root.

Exactly two leading slashes are the root `posixDoubleSlash`, which POSIX leaves to the system to
interpret, and its segments start behind them. One slash, or three or more, are the root `posix`.
-/
def posixLayout (b : ByteArray) : Layout :=
  if startsWithByte b slash then
    if 2 ≤ b.size && b[1]! == slash && (b.size == 2 || b[2]! != slash) then
      { anchor := .posixDoubleSlash, start := 2, windows := false, verbatim := false }
    else { anchor := .posix, start := 0, windows := false, verbatim := false }
  else { anchor := .relative, start := 0, windows := false, verbatim := false }

/--
The layout of a Windows path, in which both `\` and `/` separate, an optional volume comes first,
and a separator behind that volume is the root.

A verbatim path is read under different rules, because Windows hands one to the filesystem without
normalizing it: only `\` separates, `.` and `..` are ordinary names rather than the current and
parent directory, and a repeated separator leaves an empty name between the two rather than
collapsing, since the file system receives that empty name. Only the one separator that is the root
is consumed, since the anchor records it.
-/
def windowsLayout (b : ByteArray) : Layout :=
  match scanVerbatimVolume b with
  | some (volume, i) =>
    let rooted := i < b.size && b[i]! == backslash
    { anchor := .ofWindows (some volume) rooted, start := if rooted then i + 1 else i,
      windows := true, verbatim := true }
  | none =>
    let (volume, i) := scanWindowsVolume b
    { anchor := .ofWindows volume (i < b.size && isWinSep b[i]!), start := i, windows := true,
      verbatim := false }

/--
The anchor and segments of the bytes `l` lays out.
-/
def Layout.parse (l : Layout) (b : ByteArray) : Path.Anchor × Array Path.Segment :=
  (l.anchor, l.foldSegments b #[] fun acc s e =>
    let v := b.extract s e
    acc.push (if l.verbatim then .normal v else Path.Segment.ofBytes v))

/--
Parse a POSIX path. See `posixLayout`.
-/
def parsePosix (b : ByteArray) : Path.Anchor × Array Path.Segment :=
  (posixLayout b).parse b

/--
Parse a Windows path. See `windowsLayout`.
-/
def parseWindows (b : ByteArray) : Path.Anchor × Array Path.Segment :=
  (windowsLayout b).parse b

end Std.Path.Internal
