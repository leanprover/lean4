import Std.Internal.UV.System

/-!
Edge cases of the environment and path queries that cross the libuv FFI: an empty value is distinct
from an unset variable, values containing `=` or non-ASCII text round-trip, values around the
1024-byte stack buffer of `osGetenv` (including a multi-byte character straddling it) and a 1 MB
value come back whole, and names or values with an embedded NUL are rejected instead of being
truncated at the NUL. `osGetenvBytes` returns the value as raw bytes, `readDir` lists names as
raw bytes with their kinds (sorted by bytes on POSIX), `lstatKind` reads a kind without following a
link and raises every failure but a missing name, `readLink` reads a link's target as raw bytes,
and `isExecutableFile` asks for a regular file the process may run.
`cwd` is checked on macOS at and past `PATH_MAX` bytes, where the buffer has to grow.
-/

open Std.Internal.UV

def check (name : String) (cond : Bool) (detail : String := "") : IO Unit :=
  unless cond do
    throw <| IO.userError s!"{name}: {detail}"

def expectInvalidArgument (what : String) (x : IO α) : IO Unit := do
  match ← x.toBaseIO with
  | .error (.invalidArgument ..) => pure ()
  | .error e => throw <| IO.userError s!"{what}: unexpected error {e}"
  | .ok _ => throw <| IO.userError s!"{what}: succeeded"

#eval do
  -- Windows limits a variable to 32767 characters, below the 1 MB value checked here.
  if System.Platform.isWindows then
    return
  System.osSetenv "LEAN_UV_ENV_EMPTY" ""
  check "empty value" ((← System.osGetenv "LEAN_UV_ENV_EMPTY") == some "")
  check "empty value in environ"
    ((← System.osEnviron).any (· == ("LEAN_UV_ENV_EMPTY", "")))
  System.osUnsetenv "LEAN_UV_ENV_EMPTY"
  check "unset" ((← System.osGetenv "LEAN_UV_ENV_EMPTY") == none)

  System.osSetenv "LEAN_UV_ENV_EQ" "a=b=c"
  check "value with =" ((← System.osGetenv "LEAN_UV_ENV_EQ") == some "a=b=c")
  System.osSetenv "LEAN_UV_ENV_UNICODE" "héllo→✓𝔸"
  check "unicode value" ((← System.osGetenv "LEAN_UV_ENV_UNICODE") == some "héllo→✓𝔸")

  for n in [1023, 1024, 1025, 1000000] do
    let v := String.ofList (List.replicate n 'x')
    System.osSetenv "LEAN_UV_ENV_BIG" v
    let r ← System.osGetenv "LEAN_UV_ENV_BIG"
    check s!"value of {n} bytes" (r == some v) s!"{r.map String.length}"
  let straddle := String.ofList (List.replicate 1022 'x') ++ "✓✓"
  System.osSetenv "LEAN_UV_ENV_BIG" straddle
  check "multi-byte value across the buffer size"
    ((← System.osGetenv "LEAN_UV_ENV_BIG") == some straddle)
  System.osUnsetenv "LEAN_UV_ENV_BIG"

  -- Names and values are C strings: a NUL would silently cut them short.
  expectInvalidArgument "setenv NUL in name" <| System.osSetenv "LEAN_UV_ENV\x00X" "v"
  expectInvalidArgument "setenv NUL in value" <| System.osSetenv "LEAN_UV_ENV_NUL" "v\x00w"
  check "NUL value not stored" ((← System.osGetenv "LEAN_UV_ENV_NUL") == none)
  expectInvalidArgument "unsetenv NUL in name" <| System.osUnsetenv "PATH\x00X"
  check "unsetenv with NUL left PATH alone" ((← System.osGetenv "PATH").isSome)
  check "getenv NUL in name" ((← System.osGetenv "PATH\x00X") == none)
  expectInvalidArgument "setenv empty name" <| System.osSetenv "" "v"
  expectInvalidArgument "setenv = in name" <| System.osSetenv "LEAN_UV=X" "v"
  expectInvalidArgument "chdir NUL" <| System.chdir "/\x00tmp".toUTF8
  expectInvalidArgument "readDir NUL" <| System.readDir "/\x00tmp".toUTF8
  expectInvalidArgument "lstatKind NUL" <| System.lstatKind "/\x00tmp".toUTF8
  expectInvalidArgument "readLink NUL" <| System.readLink "/\x00tmp".toUTF8
  expectInvalidArgument "isExecutableFile NUL" <| System.isExecutableFile "/\x00tmp".toUTF8
  expectInvalidArgument "setProcessTitle NUL" <| System.setProcessTitle "a\x00b"

-- The byte-level reads agree with the `String` ones on valid UTF-8, and `osGetenvBytes` tells an
-- empty value from an unset variable the same way.
#eval do
  System.osSetenv "LEAN_UV_ENV_BYTES" "héllo"
  check "getenv bytes" ((← System.osGetenvBytes "LEAN_UV_ENV_BYTES") == some "héllo".toUTF8)
  System.osSetenv "LEAN_UV_ENV_BYTES" ""
  check "getenv bytes empty" ((← System.osGetenvBytes "LEAN_UV_ENV_BYTES") == some ByteArray.empty)
  System.osUnsetenv "LEAN_UV_ENV_BYTES"
  check "getenv bytes unset" ((← System.osGetenvBytes "LEAN_UV_ENV_BYTES") == none)
  check "getenv bytes NUL in name" ((← System.osGetenvBytes "PATH\x00X") == none)
  check "getenv bytes PATH"
    ((← System.osGetenvBytes "PATH") == (← System.osGetenv "PATH").map String.toUTF8)

  let root := s!"{String.fromUTF8! (← System.osTmpdir)}/lean-uv-readdir-{← System.osGetPid}"
  IO.FS.createDirAll root
  try
    for n in ["a", "b c", ".d"] do
      IO.FS.writeFile s!"{root}/{n}" ""
    IO.FS.createDir s!"{root}/sub"
    let listed := (← System.readDir root.toUTF8).map fun (e : ByteArray × UInt8) =>
      (String.fromUTF8! e.1, e.2)
    let entries := listed.qsort (·.1 < ·.1)
    -- `0` means the file system recorded no kind; APFS, ext4 and NTFS all record one.
    check "readDir" (entries == #[(".d", 1), ("a", 1), ("b c", 1), ("sub", 2)]) s!"{entries}"
    -- On POSIX libuv sorts the entries by their bytes.
    unless System.Platform.isWindows do
      check "readDir sorted" (listed == entries) s!"{listed}"
    check "lstatKind file" ((← System.lstatKind s!"{root}/a".toUTF8) == 1)
    check "lstatKind dir" ((← System.lstatKind s!"{root}/sub".toUTF8) == 2)
    check "lstatKind missing" ((← System.lstatKind s!"{root}/missing".toUTF8) == 0)
    check "isExecutableFile dir" !(← System.isExecutableFile s!"{root}/sub".toUTF8)
    check "isExecutableFile missing" !(← System.isExecutableFile s!"{root}/missing".toUTF8)
    -- Windows keeps no execute permission, so any regular file counts there.
    check "isExecutableFile plain file"
      ((← System.isExecutableFile s!"{root}/a".toUTF8) == System.Platform.isWindows)
    match ← (System.readLink s!"{root}/a".toUTF8).toBaseIO with
    | .error (.invalidArgument ..) => pure ()
    | .error e => throw <| IO.userError s!"readLink of a file: unexpected error {e}"
    | .ok t => throw <| IO.userError s!"readLink of a file: read {t}"
    unless System.Platform.isWindows do
      discard <| IO.Process.run
        { cmd := "ln", args := #["-s", "sub/../é", s!"{root}/link"] }
      check "readDir link" ((← System.readDir root.toUTF8).any (· == ("link".toUTF8, 3)))
      check "lstatKind link" ((← System.lstatKind s!"{root}/link".toUTF8) == 3)
      check "readLink" ((← System.readLink s!"{root}/link".toUTF8) == "sub/../é".toUTF8)
      discard <| IO.Process.run { cmd := "chmod", args := #["+x", s!"{root}/a"] }
      check "isExecutableFile" (← System.isExecutableFile s!"{root}/a".toUTF8)
      discard <| IO.Process.run { cmd := "ln", args := #["-s", "a", s!"{root}/toa"] }
      check "isExecutableFile follows a link" (← System.isExecutableFile s!"{root}/toa".toUTF8)
      check "isExecutableFile dangling link" !(← System.isExecutableFile s!"{root}/link".toUTF8)
      -- Only a missing name reads as `0`: a file where a directory should be is an error.
      match ← (System.lstatKind s!"{root}/a/x".toUTF8).toBaseIO with
      | .error (.inappropriateType ..) => pure ()
      | .error e => throw <| IO.userError s!"lstatKind under a file: unexpected error {e}"
      | .ok k => throw <| IO.userError s!"lstatKind under a file: read {k}"
    match ← (System.readDir s!"{root}/missing".toUTF8).toBaseIO with
    | .error (.noFileOrDirectory f ..) =>
      check "readDir error names the path" (f.endsWith "missing") f
    | .error e => throw <| IO.userError s!"readDir missing: unexpected error {e}"
    | .ok _ => throw <| IO.userError "readDir missing: succeeded"
  finally
    IO.FS.removeDirAll root

-- `PATH_MAX` is 1024 on macOS, the size `cwd` starts with. At exactly 1024 bytes libuv reports
-- `ENOBUFS` with the size it needs, and past it `getcwd` reports `ERANGE` with none, so the buffer
-- grows until the path fits.
#eval do
  unless System.Platform.isOSX do
    return
  let base ← String.fromUTF8! <$> System.cwd
  let root := s!"{String.fromUTF8! (← System.osTmpdir)}/lean-uv-cwd-{← System.osGetPid}"
  IO.FS.createDirAll root
  try
    for target in [1023, 1024, 1100, 2500] do
      System.chdir root.toUTF8
      let top := s!"t{target}"
      IO.FS.createDir top
      System.chdir top.toUTF8
      -- The tree is removed one level at a time through relative paths, since its deepest absolute
      -- path is too long to remove.
      let dirs ← IO.mkRef #[top]
      try
        -- The real path, which is longer than `root` when the temporary directory is behind a
        -- symlink, as `/var` is on macOS.
        let mut cur ← String.fromUTF8! <$> System.cwd
        while cur.utf8ByteSize < target do
          -- Each component adds `n + 1` bytes; never leave a remainder of 1, which has no
          -- component.
          let r := target - cur.utf8ByteSize
          let n := if r ≤ 201 then r - 1 else if r == 202 then 198 else 200
          let comp := String.ofList (List.replicate n 'd')
          IO.FS.createDir comp
          dirs.modify (·.push comp)
          System.chdir comp.toUTF8
          cur := cur ++ "/" ++ comp
        let c ← String.fromUTF8! <$> System.cwd
        check s!"cwd of {target} bytes" (c == cur && c.utf8ByteSize == target)
          s!"got {c.utf8ByteSize} bytes"
      finally
        for dir in (← dirs.get).reverse do
          System.chdir "..".toUTF8
          IO.FS.removeDir dir
  finally
    System.chdir base.toUTF8
    IO.FS.removeDirAll root
