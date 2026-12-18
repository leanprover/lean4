/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Std.Path.Basic
import Init.Data.ToString.Macro

public section

/-!
# Path.Error

`Path.Error`, the reason a path operation refuses a path, and its description.
-/

namespace Std.Path

set_option linter.all true

/--
Why a path operation refused a path: the reason a function returning `Except Path.Error` gives, as
opposed to a failure the OS reported. Every case is decided from the paths alone.

A case about two paths names first the one the other is read against (`base`), then the path it
judges.
-/
inductive Error where

  /--
  `bytes` are not a path: empty, or holding a null byte.
  -/
  | invalidBytes (bytes : ByteArray)

  /--
  `flavor`'s syntax reads every spelling of `path` as another path.
  -/
  | noSpelling (path : Path) (flavor : Flavor)

  /--
  `path` is relative to the working directory of the drive whose letter is `drive`, which only the
  OS knows.
  -/
  | unknownDriveDirectory (path : Path) (drive : UInt8)

  /--
  `path` carries a root or a volume, so joining it onto a base would replace the base rather than
  extend it.
  -/
  | notRelative (path : Path)

  /--
  `path` holds a `..`, which under the verbatim (`\\?\`) path `base` Windows reads as a name, so
  joining the two would have to resolve it lexically, which is unsound past a symbolic link.
  -/
  | verbatimParent (base path : Path)

  /--
  Joined onto `base`, `path` reads back as other names than its own: a name holding a separator of
  `base`'s syntax, or a first name under a UNC server that becomes its share.
  -/
  | respelled (base path : Path)

  /--
  `base` and `target` are anchored differently, so no relative path leads from one to the other.
  -/
  | differentAnchors (base target : Path)

  /--
  A `..` in `base` outlives the part `target` shares with it, so nothing names the directory it
  ascended out of.
  -/
  | unresolvedParent (base target : Path)

  /--
  A component of `path` has no spelling in a relative path: a name only a verbatim Windows path can
  hold, such as the entry named `..` in `\\?\C:\up\..`.
  -/
  | noRelativeSpelling (path : Path)

  /--
  The components of `path` do not start with those of `base`.
  -/
  | notPrefix (base path : Path)

  /--
  Written below the anchor of `path` in its syntax, the components asked for read back as others.
  -/
  | unwritableComponents (path : Path)

  /--
  `path` has no neutral spelling: it is anchored, or a name in it is not valid UTF-8, holds a `\`
  under POSIX syntax, or is one Windows reads as something else (`aux.c`, `a:b`, `foo.`).
  -/
  | notNeutral (path : Path)

  /--
  Below `base`, a `..` in `path` climbs back out of it, so no path inside `base` names `path`.
  -/
  | escapes (base path : Path)
deriving Inhabited, DecidableEq

namespace Error

/--
An error as the term that rebuilds it.
-/
instance : Repr Error where
  reprPrec e prec :=
    let app (name : String) (args : List Std.Format) : Std.Format :=
      let head : Std.Format := .text ("Std.Path.Error." ++ name)
      Repr.addAppParen (Std.Format.joinSep (head :: args) " ") prec
    match e with
    | .invalidBytes b => app "invalidBytes" [Internal.reprBytes b]
    | .noSpelling p f => app "noSpelling" [reprArg p, reprArg f]
    | .unknownDriveDirectory p d => app "unknownDriveDirectory" [reprArg p, reprArg d]
    | .notRelative p => app "notRelative" [reprArg p]
    | .verbatimParent base p => app "verbatimParent" [reprArg base, reprArg p]
    | .respelled base p => app "respelled" [reprArg base, reprArg p]
    | .differentAnchors base p => app "differentAnchors" [reprArg base, reprArg p]
    | .unresolvedParent base p => app "unresolvedParent" [reprArg base, reprArg p]
    | .noRelativeSpelling p => app "noRelativeSpelling" [reprArg p]
    | .notPrefix base p => app "notPrefix" [reprArg base, reprArg p]
    | .unwritableComponents p => app "unwritableComponents" [reprArg p]
    | .notNeutral p => app "notNeutral" [reprArg p]
    | .escapes base p => app "escapes" [reprArg base, reprArg p]

/--
A description of the error, with every path decoded lossily for display.
-/
protected def toString : Error → String
  | .invalidBytes b => s!"invalid path {(String.fromUTF8Lossy b).quote}"
  | .noSpelling p f =>
    s!"path {p.toString.quote} has no spelling the {f} syntax reads as itself"
  | .unknownDriveDirectory p d =>
    s!"cannot resolve {p.toString.quote}: the working directory of drive \
      {(String.fromUTF8Lossy ⟨#[d, Internal.colon]⟩).quote} is not known"
  | .notRelative p => s!"path {p.toString.quote} must be relative and carry no drive or root"
  | .verbatimParent base p =>
    s!"path {p.toString.quote} holds `..`, which under the verbatim path {base.toString.quote} \
      Windows reads as a name"
  | .respelled base p =>
    s!"path {p.toString.quote} joined onto {base.toString.quote} reads back as other names"
  | .differentAnchors base p =>
    s!"no relative path leads from {base.toString.quote} to {p.toString.quote}: \
      they are anchored differently"
  | .unresolvedParent base p =>
    s!"no relative path leads from {base.toString.quote} to {p.toString.quote}: a `..` in the \
      first outlives the part they share"
  | .noRelativeSpelling p =>
    s!"path {p.toString.quote} holds a name no relative path can spell"
  | .notPrefix base p => s!"path {p.toString.quote} does not start with {base.toString.quote}"
  | .unwritableComponents p =>
    s!"the components do not read back as themselves below the anchor of {p.toString.quote}"
  | .notNeutral p => s!"path {p.toString.quote} has no neutral spelling"
  | .escapes base p =>
    s!"path {p.toString.quote} climbs out of {base.toString.quote} through a `..`"

instance : ToString Error := ⟨Error.toString⟩

end Error

end Std.Path
