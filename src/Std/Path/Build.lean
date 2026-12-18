/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Std.Path.Basic
public import Std.Path.Filename
import all Std.Path.Basic

public section

/-!
# Path.Build

Writing an anchor and segments out as the bytes of a path in a given flavour, and the paths built
directly from structure: `Path.empty` and `Path.ofFilename`.
-/

namespace Std.Path

set_option linter.all true

/-!
## Building a path from structure

A path built from structure is written out from an anchor and segments in a flavour. The bytes
written are the result, so if they read back as something else, the result is what they read back
as: there is no second, structured value for a check to consult.
-/

/--
`b`, or `"."` if `b` is empty.

The empty byte string is not a path. A render is empty only when there is no anchor and nothing to
write after it — no segments, or, in the neutral spelling, only `.` segments — and such a path
names the directory it is read against, which is what `.` says.
-/
private def nonEmptyRender (b : ByteArray) : ByteArray :=
  if b.isEmpty then Internal.dotBytes else b

/--
Append `segments` to `init`, writing `sep` between consecutive segments and ahead of the first one
if `leadingSep`.
-/
private def joinSegments (init : ByteArray) (leadingSep : Bool) (sep : UInt8)
    (segments : Array Segment) : ByteArray :=
  match segments[0]? with
  | none => init
  | some first =>
    let head := (if leadingSep then init.push sep else init) ++ first.bytes
    segments.foldl (init := head) (start := 1) fun acc s => acc.push sep ++ s.bytes

/--
`anchor` and `segments` in POSIX syntax. `anchor` is `.relative`, `.posix` or `.posixDoubleSlash`:
`build` writes every Windows anchor in Windows syntax.
-/
private def renderPosix (anchor : Anchor) (segments : Array Segment) : ByteArray :=
  let init := match anchor with
    | .posix => Internal.slashBytes
    | .posixDoubleSlash => Internal.slashBytes.push Internal.slash
    | _ => .empty
  nonEmptyRender <| joinSegments init false Internal.slash segments

/--
The name `??`, which behind a bare Windows root spells the NT verbatim marker `\??\`.
-/
private def questionPair : ByteArray := ⟨#[Internal.question, Internal.question]⟩

/--
Whether Windows syntax, writing `segments` under `anchor` with a separator behind the last one if
`trailing`, would read their first name as part of a volume: a name that reads as a drive (`C:x`)
under no anchor, or `??` followed by a separator under a bare root, where `\??\` spells the NT
verbatim marker. The renderer writes such a name behind `.\`, which keeps it a name. No other first
name can join a bare root into a volume, since every other one needs a second leading separator.
-/
private def escapesFirstName (anchor : Anchor) (segments : Array Segment) (trailing : Bool) :
    Bool :=
  match anchor with
  | .relative | .windows none false => segments[0]?.any (Internal.startsWithDrive ·.bytes)
  | .posix | .posixDoubleSlash | .windows none true =>
    (1 < segments.size || trailing) &&
      segments[0]? == some (.normal questionPair)
  | _ => false

/--
`segments` as a neutral path, in its one spelling: its components joined by `/`, or `.` when there
are none.
-/
private def renderNeutral (segments : Array Segment) : ByteArray :=
  nonEmptyRender <| joinSegments .empty false Internal.slash (componentsOf segments)

/--
Whether `s` can stand in a neutral path: `.` and `..`, and a name that is valid UTF-8 and that every
OS reads back as itself. That rules out what Windows rewrites, reserves or splits (see
`Filename.isWindowsPortable`), so no neutral name holds `/`, `\` or `:`, and no first name reads as
a drive.
-/
private def isNeutralSegment : Segment → Bool
  | .current | .parent => true
  | .normal b => b.validateUTF8 && Internal.isPortableWindowsName b

/--
`anchor` and `segments` in Windows syntax.

A volume is written without a trailing separator, so `\\server\share` and `\\server\share\` stay
distinct. A first name that would read as part of a volume (`C:x` under no anchor, `??` under a bare
root, when a separator follows it) is written behind `.\`, which keeps it a name: `.\C:x`,
`\.\??\x`, `\.\??\`.
-/
private def renderWindows (anchor : Anchor) (segments : Array Segment) (trailing : Bool) :
    ByteArray :=
  let (init, leadingSep) :=
    match anchor with
    | .windows (some volume) rooted =>
      -- Only a drive letter may be followed directly by a segment (`C:foo`); every other volume is
      -- a location in its own right, so a segment under it needs a separator.
      if rooted then (volume ++ Internal.backslashBytes, false)
      else (volume, !Internal.isDrivePrefix volume)
    | _ =>
      let root := if anchor.hasRoot then Internal.backslashBytes else .empty
      if escapesFirstName anchor segments trailing then (root.push Internal.dot, true)
      else (root, false)
  nonEmptyRender <| joinSegments init leadingSep Internal.backslash segments

/--
The path that writes `anchor` and `segments` in `flavor`, or in the syntax the anchor belongs to if
it belongs to one, with a separator behind the last segment if `trailing`.

A neutral path stays neutral only while it can: a name that is not valid UTF-8, or that Windows
reads as something else, has no neutral spelling, and neither does a trailing separator, so the
result is POSIX, the syntax that reads that name as itself and keeps the separator. A neutral path
is written in its one spelling, so its `.` segments are dropped.
-/
private def build (flavor : Flavor) (anchor : Anchor) (segments : Array Segment)
    (trailing : Bool := false) : Path :=
  let anchor : Anchor := match anchor with
    | .windows none false => .relative
    | a => a
  let trailing := trailing && !segments.isEmpty
  let withTrailing (sep : UInt8) (b : ByteArray) : ByteArray := if trailing then b.push sep else b
  match anchor, flavor with
  | .posix, _ | .posixDoubleSlash, _ | .relative, .posix =>
    ⟨.posix, withTrailing Internal.slash (renderPosix anchor segments)⟩
  | .relative, .neutral =>
    if !trailing && segments.all isNeutralSegment then ⟨.neutral, renderNeutral segments⟩
    else ⟨.posix, withTrailing Internal.slash (renderPosix anchor segments)⟩
  | _, _ => ⟨.windows, withTrailing Internal.backslash (renderWindows anchor segments trailing)⟩

/--
`build flavor anchor segments trailing`, and whether its bytes read back as those segments under
that anchor. No anchor and no segments reads back as the `.` it is written as, a first name written
behind `.\` (see `escapesFirstName`) as that name, and a neutral result as its components.
-/
private def buildChecked (flavor : Flavor) (anchor : Anchor) (segments : Array Segment)
    (trailing : Bool := false) : Path × Bool :=
  let p := build flavor anchor segments trailing
  let (a, segs) := p.view
  let expected := if p.flavor == .neutral then componentsOf segments else segments
  let segs :=
    if escapesFirstName anchor expected trailing && segs[0]? == some .current then segs.extract 1
    else segs
  (p, a == anchor && (segs == expected || expected.isEmpty && segs == #[.current]))

/--
The empty path, the neutral `.`: it names the directory a relative path is read against.
-/
def empty : Path := ⟨.neutral, Internal.dotBytes⟩

/--
The relative path naming `name` in the directory it is read against: neutral when every OS reads
`name` as itself, and POSIX otherwise (`aux.c`, `a:b`, a name that is not valid UTF-8), which still
names that one entry.
-/
def ofFilename (name : Filename) : Path :=
  build .neutral .relative #[.normal name.bytes]

/--
A file name is the relative path naming it, by `ofFilename`.
-/
instance : Coe Filename Path := ⟨ofFilename⟩

end Std.Path
