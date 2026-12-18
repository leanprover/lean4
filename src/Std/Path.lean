/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Std.Path.Basic
public import Std.Path.Error
public import Std.Path.Build

public section

/-!
# Path

A platform-neutral file system path library for Lean.

A `Path` is a `Path.Flavor` and the bytes of the path written in that syntax: POSIX, Windows, or
neutral, the relative `/`-separated paths every OS reads the same way.

- The **bytes** are what the OS receives, exactly as they were parsed: a repeated or trailing
  separator, a `.`, the case of a drive letter all reach the OS as written. `Path.bytes` returns
  them.

- Every **structural question** reads those bytes in the path's syntax: `Path.anchor` (`.relative`
  for a plain relative path like `src/Main.lean`, `.posix` for `/usr`, `.posixDoubleSlash` for
  `//srv`, whose meaning POSIX leaves to the system, and `.windows` for `C:\Users`, `C:foo`, `\foo`,
  or `\\server\share`) and `Path.components`, the `..` and ordinary names below it. There is no
  parsed copy for a check to consult, so every question is about the path that is sent.

- A `.` **is not a component**. It stays in the bytes, so the OS receives it as written, but
  `Path.components` and, through it, `Path.sameComponents` read straight past it, except under a
  verbatim Windows path (`\\?\C:\a\.\b`), where the file system receives `.` as an ordinary name.
  A `..` is a component and is never resolved without asking the file system, since a symbolic
  link makes `a/..` and `.` different directories.

- Paths **compare, sort, and print**. `==` and `hash` are about the bytes and flavour, the same as
  `=`, so `LawfulBEq Path` holds and `a/./b`, `a/b/` and `a/b` are three keys in a map, as they are
  three paths to the OS. `Path.sameComponents` asks the coarser question, folding the case of a
  Windows volume and, except under a verbatim path, reading past `.` and repeated separators.
  `compare` sorts by components, so a directory's entries stay together, and agrees with `==`.
  `toString` and `s!"{p}"` show the path as written, and `#eval` as the call that rebuilds it —
  `Std.Path.ofPosixString! "/usr/bin"`, or `Std.Path.ofPosixBytes!` for bytes no string literal can
  hold.

- A **file name** is a `Path.Filename`: one non-empty name, holding no `/`, `\` or null byte, that
  is not `.` or `..`. `Path.Extension` is what follows its last `.`. `Path.ofFilename` turns a
  file name into a relative path, and `Path.empty` is the path that names the directory a relative
  path is read against.

## Bytes, not strings

A path is stored as raw bytes. A path is an arbitrary byte string on POSIX and a possibly
ill-formed UTF-16 string on Windows, so on neither platform is it guaranteed to be valid UTF-8, and
a `String` cannot hold every path the OS can hand back.

The byte functions — `Path.ofPosixBytes?`, `Path.ofWindowsBytes?` and `Path.bytes` — carry every
path the OS can name. The `String` versions (`Path.ofPosixString?`, `Path.ofWindowsString?`,
`toString`, `Filename.toString`, …) are conveniences on top: encoding a `String` loses nothing, but
decoding back replaces each ill-formed UTF-8 sequence with `U+FFFD`, so `toString` is for display.
-/
