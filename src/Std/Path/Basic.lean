/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Init.Data.String
public import Init.Data.BEq
public import Init.Data.Hashable
public import Init.Data.Ord.Array
public import Init.Data.Repr
public import Std.Path.Component
public import Std.Path.Internal.Bytes
public import Std.Path.Internal.Parser
import Init.Omega
import Init.Data.ToString.Macro

public section

/-!
# Path.Basic

The `Path` structure: how its bytes divide into an anchor and segments, comparison and hashing, and
the constructors that read a path from bytes or a string. See `Std.Path` for the overview.
-/

namespace Std

set_option linter.all true

/--
A file system path: its bytes, and the syntax they are written in.

The bytes are what the OS receives, exactly as they were parsed or built. Every structural question
— the anchor and the components — is answered by reading those same bytes in the syntax `flavor`
names, so a check never reasons about a path other than the one that is sent.
-/
structure Path where
  private mk ::

  /--
  The syntax `bytes` is written in.
  -/
  flavor : Path.Flavor

  /--
  The path as written. Never empty and free of null bytes, except in the `default` path, which holds
  one so that the OS refuses it.
  -/
  bytes : ByteArray
deriving DecidableEq

namespace Path

/--
The value a failed `ofPosixBytes!`, `ofWindowsBytes!`, one of their `String` versions, or
`Option.get!` returns: a path holding a null byte.

The OS refuses a path holding a null byte, so a program that carries on past such a panic fails when
the path reaches the OS instead of acting on the working directory, which is what `Path.empty`
names.
-/
@[no_expose] instance : Inhabited Path := ⟨⟨.posix, ⟨#[Internal.nul]⟩⟩⟩

/--
How the bytes of `p` divide: its anchor, and where and how its segments are separated. Reads only
the anchor's bytes.
-/
private def layout (p : Path) : Internal.Layout :=
  match p.flavor with
  -- A neutral path is one POSIX syntax reads the way Windows syntax does, so either layout will do.
  | .neutral | .posix => Internal.posixLayout p.bytes
  | .windows => Internal.windowsLayout p.bytes

/--
The anchor and segments of `p`, read from its bytes.
-/
private def view (p : Path) : Anchor × Array Segment :=
  p.layout.parse p.bytes

/--
What `p` is anchored to: nothing (`src/Main.lean`), the POSIX root (`/usr`), or a Windows volume
and/or root (`C:\Users`, `C:foo`, `\foo`, `\\server\share`).
-/
def anchor (p : Path) : Anchor :=
  p.layout.anchor

/--
The segments below the anchor, in order and with every `.` kept.
-/
private def segments (p : Path) : Array Segment :=
  p.view.2

/--
`segs` with every `.` dropped.
-/
private def componentsOf (segs : Array Segment) : Array Segment :=
  if segs.any (· matches .current) then segs.filter (· != .current) else segs

/--
The segments of `p` with every `.` dropped, i.e. one entry per component of the path, except
under a verbatim path, where `.` is an ordinary name and a repeated `\` leaves an empty one.

`..` is a component of its own and is left in place: a symbolic link makes `a/..` and `.` different
directories.
-/
def components (p : Path) : Array Segment :=
  componentsOf p.segments

/--
Whether `p` ends in a separator behind its last name, as `a/b/` does: the OS then requires that
name to be a directory, and follows it if it is a symbolic link.

A separator that belongs to the anchor does not count, so `/`, `C:\` and `\\server\share\` answer
`false`.
-/
def hasTrailingSeparator (p : Path) : Bool :=
  p.layout.endsWithSeparator p.bytes

/--
The anchor and components of `p`, which is all `sameComponents` looks at.
-/
private def key (p : Path) : Anchor × Array Segment :=
  let (a, segs) := p.view
  (a, componentsOf segs)

/-!
`==` and `hash` are about the path as it is sent: two paths are equal when they have the same
flavour and the same bytes, which is `=`, so `LawfulBEq Path` holds. `a/./b`, `a/b/` and `a/b` are
three paths, as they are to the OS, which follows a symbolic link `b` for `a/b/` and not for `a/b`.

`sameComponents` asks the coarser question: whether two paths spell the same anchor and components.

`compare` sorts by anchor and then component by component, so a directory's entries stay together,
and breaks a tie by flavour and then bytes, so it answers `.eq` exactly when `==` does.

`sameComponents` and `compare` read the components as byte ranges of the path rather than extracting
them. Two paths whose anchors agree are both verbatim or both not, so a component's bytes decide
which kind of segment it is the same way on both sides.
-/

/--
The first index from `i` on at which `a` and `b` differ, or the end of the shorter.
-/
private def firstDifferenceFrom (a b : ByteArray) (i : Nat) : Nat :=
  if h : i < a.size ∧ i < b.size then
    if a[i] == b[i] then firstDifferenceFrom a b (i + 1) else i
  else i
termination_by a.size - i

/--
Whether `la` and `lb` read their bytes by the same rules and from the same index, so that where the
bytes agree, the two split them into the same segments.
-/
private def sameRules (la lb : Internal.Layout) : Bool :=
  la.windows == lb.windows && la.verbatim == lb.verbatim && la.start == lb.start

/--
Given `sameRules l lb`, `a` and `b` agreeing on the bytes from `l.start` up to `k` and the segment
holding `k` starting at `r`: whether the names there tell `a` and `b` apart at `k`. They do when
both hold an ordinary byte at `k`, so that segment runs past `k` in both, and neither segment starts
with `.`, so neither is a `.` or `..`.
-/
private def namesDifferAt (l : Internal.Layout) (a b : ByteArray) (r k : Nat) : Bool :=
  k < a.size && k < b.size && !l.isSep a[k]! && !l.isSep b[k]! &&
    a[r]! != Internal.dot && b[r]! != Internal.dot

/--
The byte ranges `[s, e)` of `a` and `[s', e')` of `b` compared lexicographically.
-/
private def compareRangeBytes (a : ByteArray) (s e : Nat) (b : ByteArray) (s' e' : Nat) :
    Ordering :=
  go 0
where
  go (i : Nat) : Ordering :=
    if s + i < e then
      if s' + i < e' then
        match compare a[s + i]! b[s' + i]! with
        | .eq => go (i + 1)
        | o => o
      else .gt
    else if s' + i < e' then .lt
    else .eq
  termination_by e - (s + i)

/--
Two components given as byte ranges, ordered as `Segment`s are: outside a verbatim path `..` is
`.parent`, which sorts ahead of every name.
-/
private def compareComponent (l : Internal.Layout) (a : ByteArray) (s e : Nat) (b : ByteArray)
    (s' e' : Nat) : Ordering :=
  match l.isDotRange a s e, l.isDotRange b s' e' with
  | true, true => .eq
  | true, false => .lt
  | false, true => .gt
  | false, false => compareRangeBytes a s e b s' e'

/--
Walks the components of `a` and `b` in step without extracting any. Returns `ended j` if `a` runs
out first, `j` being where the components of `b` past those of `a` start, and otherwise `differ o`
with `o` the order of the first pair of components that differ, `.gt` if `b` runs out first.
-/
@[specialize]
private def walkComponents (la : Internal.Layout) (a : ByteArray) (lb : Internal.Layout)
    (b : ByteArray) (differ : Ordering → α) (ended : Nat → α) : α :=
  if sameRules la lb then
    -- Every segment before the one holding the first differing byte is the same in both.
    let k := firstDifferenceFrom a b la.start
    let r := la.segmentStartBefore a k
    if namesDifferAt la a b r k then differ (compare a[k]! b[k]!) else go r r
  else go la.start lb.start
where
  @[specialize]
  go (i j : Nat) : α :=
    let s := la.nextSegment a true i
    if a.size ≤ s then ended j
    else
      let s' := lb.nextSegment b true j
      if b.size ≤ s' then differ .gt
      else
        let e := la.segmentEnd a s
        let e' := lb.segmentEnd b s'
        match compareComponent la a s e b s' e' with
        | .eq => go (e + 1) (e' + 1)
        | o => differ o
  termination_by a.size - i
  decreasing_by
    have := la.le_nextSegment a true i
    have := la.le_segmentEnd a (la.nextSegment a true i)
    omega

/--
The components of `a` and `b` compared lexicographically as `Segment`s.
-/
private def compareComponents (la : Internal.Layout) (a : ByteArray) (lb : Internal.Layout)
    (b : ByteArray) : Ordering :=
  walkComponents la a lb b id fun j => if b.size ≤ lb.nextSegment b true j then .eq else .lt

/--
Where the components of `b` past those of `a` start, if the components of `a` are a prefix of those
of `b`.
-/
private def componentPrefixEnd? (la : Internal.Layout) (a : ByteArray) (lb : Internal.Layout)
    (b : ByteArray) : Option Nat :=
  walkComponents la a lb b (fun _ => none) some

instance : Hashable Path where
  hash p := mixHash (hash p.flavor) (hash p.bytes)

/--
Whether `p` and `q` spell the same anchor and the same components, whatever their bytes: `.` is
ignored wherever it stands (`a/./b` and `a/b`), so are repeated and trailing separators (`a//b/`)
and the case of a Windows volume (`c:\foo` and `C:\foo`), and the separators and flavour too, so
`a/b` parsed as POSIX and `a\b` parsed as Windows agree. The exception is a verbatim path, where
`.` is an ordinary name and a repeated `\` leaves an empty one, so `\\?\C:\a\.\b` and `\\?\C:\a\\b`
both differ from `\\?\C:\a\b`.

`..` is compared as written, and names byte for byte. This is a question about spelling; `==` asks
whether two paths are the same bytes.
-/
def sameComponents (p q : Path) : Bool :=
  (p.flavor == q.flavor && p.bytes == q.bytes) ||
    let lp := p.layout
    let lq := q.layout
    lp.anchor == lq.anchor && compareComponents lp p.bytes lq q.bytes == .eq

@[no_expose] instance : Ord Path where
  compare p q :=
    if p.flavor == q.flavor && p.bytes == q.bytes then .eq
    else
      let lp := p.layout
      let lq := q.layout
      match compare lp.anchor lq.anchor with
      | .eq =>
        match compareComponents lp p.bytes lq q.bytes with
        | .eq => (compare p.flavor q.flavor).then (compare p.bytes q.bytes)
        | o => o
      | o => o

instance : LT Path := ltOfOrd
instance : LE Path := leOfOrd

/--
`p`'s bytes decoded as UTF-8, with each ill-formed sequence replaced by `U+FFFD`, for display: the
path as it is stored, in its own syntax.

Use `bytes` to keep the path intact.
-/
protected def toString (p : Path) : String :=
  String.fromUTF8Lossy p.bytes

instance : ToString Path := ⟨Path.toString⟩

/--
Whether `b` can be the bytes of a path: non-empty and free of null bytes, which no platform permits
in a path and which would otherwise be silently truncated when handed to the OS.
-/
private def isPathBytes (b : ByteArray) : Bool :=
  !b.isEmpty && !Internal.containsByte b Internal.nul

/--
The POSIX path `b`, or `none` if `b` is empty or holds a null byte. Pure; `/` is the only separator.

The bytes are kept exactly as given, so a repeated or trailing `/` reaches the OS as written.
-/
def ofPosixBytes? (b : ByteArray) : Option Path :=
  if isPathBytes b then some ⟨.posix, b⟩ else none

/--
The POSIX path `b`, panicking with an error message if `b` is empty or holds a null byte. See
`ofPosixBytes?` for the total version, and `ofPosixString!` for what a panic yields.
-/
def ofPosixBytes! (b : ByteArray) : Path :=
  match ofPosixBytes? b with
  | some p => p
  | none => panic! s!"invalid path {(String.fromUTF8Lossy b).quote}"

/--
The UTF-8 encoding of `s` as a POSIX path. See `ofPosixBytes?`.
-/
def ofPosixString? (s : String) : Option Path :=
  ofPosixBytes? s.toByteArray

/--
The UTF-8 encoding of `s` as a POSIX path, panicking with an error message if `s` is empty or
contains a null byte. See `ofPosixString?` for the total version.

For a literal written in the source. A panic yields a path the OS refuses (see
`instance : Inhabited Path`), so the failure surfaces again when the path reaches the OS. Parse
anything from outside the source with `ofPosixString?`.
-/
def ofPosixString! (s : String) : Path :=
  ofPosixBytes! s.toByteArray

/--
The Windows path `b`, or `none` if `b` is empty or holds a null byte. Pure; `\` and `/` both
separate, and an optional volume comes first.

The bytes are kept exactly as given. They are read as follows.

A leading `\\` introduces a volume: a UNC share (`\\server\share`), a device path (`\\.\COM42`), or
a verbatim path (`\\?\C:\foo`, `\\?\UNC\server\share`). A bare `\\` with nothing after it is a plain
root instead. A path is verbatim when it starts with the literal `\\?\`, or with the NT spelling
`\??\` (`\??\C:\foo`), which Win32 also passes through unnormalized. Any other spelling of the
marker is not: Windows reads `//?/x` and `\\?/x` as the device path `\\.\x`, and so does this.

A verbatim path is read under different rules, since Windows hands one to the filesystem without
normalizing it: only `\` separates, so a `/` stays part of a name, and `.` and `..` are ordinary
names.
-/
def ofWindowsBytes? (b : ByteArray) : Option Path :=
  if isPathBytes b then some ⟨.windows, b⟩ else none

/--
The Windows path `b`, panicking with an error message if `b` is empty or holds a null byte. See
`ofWindowsBytes?` for the total version, and `ofWindowsString!` for what a panic yields.
-/
def ofWindowsBytes! (b : ByteArray) : Path :=
  match ofWindowsBytes? b with
  | some p => p
  | none => panic! s!"invalid path {(String.fromUTF8Lossy b).quote}"

/--
The UTF-8 encoding of `s` as a Windows path. See `ofWindowsBytes?`.
-/
def ofWindowsString? (s : String) : Option Path :=
  ofWindowsBytes? s.toByteArray

/--
The UTF-8 encoding of `s` as a Windows path, panicking with an error message if `s` is empty or
contains a null byte. See `ofWindowsString?` for the total version.

For a literal written in the source. A panic yields a path the OS refuses (see
`instance : Inhabited Path`), so the failure surfaces again when the path reaches the OS. Parse
anything from outside the source with `ofWindowsString?`.
-/
def ofWindowsString! (s : String) : Path :=
  ofWindowsBytes! s.toByteArray

/--
A path as the term that rebuilds it: the parse call for its flavour, applied to its bytes. A neutral
path, which is `.` or a single name, is shown as `Path.empty` or `Path.ofFilename`.
-/
instance : Repr Path where
  reprPrec p prec :=
    match p.flavor, String.fromUTF8? p.bytes with
    | .neutral, s? =>
      if p.bytes == Internal.dotBytes then "Std.Path.empty"
      else
        let name : Std.Format := match s? with
          | some s => "Std.Path.Filename.ofString! " ++ repr s
          | none => "Std.Path.Filename.ofBytes! " ++ Internal.reprBytes p.bytes
        Repr.addAppParen ("Std.Path.ofFilename (" ++ name ++ ")") prec
    | .windows, some s => Repr.addAppParen ("Std.Path.ofWindowsString! " ++ repr s) prec
    | .windows, none =>
      Repr.addAppParen ("Std.Path.ofWindowsBytes! " ++ Internal.reprBytes p.bytes) prec
    | _, some s => Repr.addAppParen ("Std.Path.ofPosixString! " ++ repr s) prec
    | _, none => Repr.addAppParen ("Std.Path.ofPosixBytes! " ++ Internal.reprBytes p.bytes) prec

end Std.Path
