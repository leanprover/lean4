/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving, Sofia Rodrigues
-/
module

prelude
public import Init.System.Promise
public import Init.Data.SInt.Basic
public import Std.Net

@[expose] public section

namespace Std
namespace Internal
namespace UV
namespace System

open Std.Net

/--
Represents resource usage statistics for a process or thread.
All time values are in milliseconds.
-/
structure RUsage where
  userTime : UInt64
  systemTime : UInt64
  maxRSS : UInt64
  ixRSS : UInt64
  idRSS : UInt64
  isRSS : UInt64
  minFlt : UInt64
  majFlt : UInt64
  nSwap : UInt64
  inBlock : UInt64
  outBlock : UInt64
  msgSent : UInt64
  msgRecv : UInt64
  signals : UInt64
  voluntaryCS : UInt64
  involuntaryCS : UInt64
deriving Repr, Inhabited

/--
Represents the breakdown of CPU time usage in milliseconds.
-/
structure CPUTimes where
  user : UInt64
  nice : UInt64
  sys : UInt64
  idle : UInt64
  irq : UInt64
deriving Repr, Inhabited

/--
Information about a single CPU core.
-/
structure CPUInfo where
  model : String
  speed : UInt64
  times : CPUTimes
deriving Repr, Inhabited

/--
Information about the current user.
-/
structure PasswdInfo where
  username : String
  uid : Option UInt64
  gid : Option UInt64
  shell : Option String
  homedir : Option String
deriving Repr, Inhabited

/--
Information about the current group,
-/
structure GroupInfo where
  groupname : String
  gid : UInt64
  members : Array String
deriving Repr, Inhabited

/--
Information about the OS.
-/
structure UnameInfo where
  sysname : String
  release : String
  version : String
  machine : String
deriving Repr, Inhabited

/--
Gets the title of the current process.

On Linux and macOS, throws `IO.Error.resourceExhausted` in a process whose `main` is not a compiled
Lean `main`, such as the `lean` executable, since only a compiled `main` sets up the title.
-/
@[extern "lean_uv_get_process_title"]
opaque getProcessTitle : IO String

/--
Sets the title of the current process.

On Linux and macOS the title is stored in the memory of the process's original command line, so a
longer title is cut to fit it, possibly in the middle of a UTF-8 character. There it throws
`IO.Error.resourceExhausted` in a process whose `main` is not a compiled Lean `main`, as
`getProcessTitle` does.
-/
@[extern "lean_uv_set_process_title"]
opaque setProcessTitle : @& String → IO Unit

/--
Gets the system uptime in seconds.
-/
@[extern "lean_uv_uptime"]
opaque uptime : IO UInt64

/--
Gets the process ID of the current process.
-/
@[extern "lean_uv_os_getpid"]
opaque osGetPid : IO UInt64

/--
Gets the parent process ID of the current process.
-/
@[extern "lean_uv_os_getppid"]
opaque osGetPpid : IO UInt64

/--
Gets information about the system's CPUs.
-/
@[extern "lean_uv_cpu_info"]
opaque cpuInfo : IO (Array CPUInfo)

/--
Gets the current working directory, as raw bytes.

Paths are byte strings on POSIX and WTF-8 on Windows, so the result is not guaranteed to be valid
UTF-8; decode it with `String.fromUTF8Lossy` only where losing information is acceptable.
-/
@[extern "lean_uv_cwd"]
opaque cwd : IO ByteArray

/--
Changes the current working directory, taking the path as raw bytes.

Bytes rather than a `String`, so that a directory a `String` cannot spell — arbitrary bytes on POSIX
and an unpaired surrogate on Windows — is reachable. See `cwd` for the same reasoning on the way in.
-/
@[extern "lean_uv_chdir"]
opaque chdir : @& ByteArray → IO Unit

/--
Gets the path to the current user's home directory, as raw bytes.

Paths are byte strings on POSIX and WTF-8 on Windows, so the result is not guaranteed to be valid
UTF-8; decode it with `String.fromUTF8Lossy` only where losing information is acceptable.
-/
@[extern "lean_uv_os_homedir"]
opaque osHomedir : IO ByteArray

/--
Gets the path to the temporary directory, as raw bytes.

Not guaranteed to be valid UTF-8, for the same reason as `osHomedir`.
-/
@[extern "lean_uv_os_tmpdir"]
opaque osTmpdir : IO ByteArray

/--
Gets a subset of the password file entry for the current user.
-/
@[extern "lean_uv_os_get_passwd"]
opaque osGetPasswd : IO PasswdInfo

/--
Gets the group with the given ID, or `none` if there is no such group. Throws
`IO.Error.invalidArgument` for an ID that does not fit the operating system's group ID type, and
`IO.Error.unsupportedOperation` on Windows.
-/
@[extern "lean_uv_os_get_group"]
opaque osGetGroup : @& Nat → IO (Option GroupInfo)

/--
Gets all environment variables.
-/
@[extern "lean_uv_os_environ"]
opaque osEnviron : IO (Array (String × String))

/--
Gets the value of an environment variable.
-/
@[extern "lean_uv_os_getenv"]
opaque osGetenv : @& String → IO (Option String)

/--
Gets the value of an environment variable as raw bytes, or `none` if it is unset.

Lossless where `osGetenv` is not: a value is an arbitrary byte string on POSIX and WTF-8 on Windows,
so it need not be valid UTF-8.
-/
@[extern "lean_uv_os_getenv_bytes"]
opaque osGetenvBytes : @& String → IO (Option ByteArray)

/--
Sets the value of an environment variable.
-/
@[extern "lean_uv_os_setenv"]
opaque osSetenv : @& String → @& String → IO Unit

/--
Unsets an environment variable.
-/
@[extern "lean_uv_os_unsetenv"]
opaque osUnsetenv : @& String → IO Unit

/--
Gets the hostname of the machine.
-/
@[extern "lean_uv_os_gethostname"]
opaque osGetHostname : IO String

/--
Gets the scheduling priority of a process.

Throws `IO.Error.invalidArgument` for a process ID that does not fit the operating system's process
ID type.
-/
@[extern "lean_uv_os_getpriority"]
opaque osGetPriority : UInt64 → IO Int64

/--
Sets the scheduling priority of a process.

Throws `IO.Error.invalidArgument` if the priority is outside the range from -20 (highest) to 19
(lowest), or for a process ID that does not fit the operating system's process ID type.
-/
@[extern "lean_uv_os_setpriority"]
opaque osSetPriority : UInt64 → Int64 → IO Unit

/--
Gets information about the operating system.
-/
@[extern "lean_uv_os_uname"]
opaque osUname : IO UnameInfo

/--
Gets the current high-resolution time in nanoseconds.
-/
@[extern "lean_uv_hrtime"]
opaque hrtime : IO UInt64

/--
Generates cryptographically secure random bytes.

Throws `IO.Error.resourceExhausted` if more than 2^31 - 1 bytes are requested.
-/
@[extern "lean_uv_random"]
opaque random : UInt64 → IO (IO.Promise (Except IO.Error ByteArray))

/--
Retrieves resource usage statistics.
-/
@[extern "lean_uv_getrusage"]
opaque getrusage : IO RUsage

/--
Returns the absolute path of the current executable.
-/
@[extern "lean_uv_exepath"]
opaque exePath : IO String

/--
Returns the amount of free system memory in bytes.
-/
@[extern "lean_uv_get_free_memory"]
opaque freeMemory : IO UInt64

/--
Returns the total system memory in bytes.
-/
@[extern "lean_uv_get_total_memory"]
opaque totalMemory : IO UInt64

/--
Returns the constrained memory limit in bytes.
-/
@[extern "lean_uv_get_constrained_memory"]
opaque constrainedMemory : IO UInt64

/--
Returns the available memory for allocation in bytes.
-/
@[extern "lean_uv_get_available_memory"]
opaque availableMemory : IO UInt64

/--
Resolve the canonical absolute path of `path`, expanding all symlinks. Fails if any component
does not exist on the file system.

Takes and returns raw bytes, since a path need not be valid UTF-8 (see `cwd`). Fails if `path`
contains a null byte.
-/
@[extern "lean_uv_realpath"]
opaque realPath : @& ByteArray → IO ByteArray

/--
The entries of the directory `path`, in the order the OS lists them and leaving out `.` and `..`:
each name as raw bytes, with the kind the directory listing records for it, not following a
symbolic link: `1` a regular file, `2` a directory, `3` a symbolic link, `4` anything else, and `0`
when the file system did not record a kind.

Takes and returns raw bytes, since a name need not be valid UTF-8 (see `cwd`). Fails if `path`
contains a null byte.
-/
@[extern "lean_uv_read_dir"]
opaque readDir : @& ByteArray → IO (Array (ByteArray × UInt8))

/--
The kind of what `path` names, read without following it if it is a symbolic link, coded as for
`readDir`, or `0` if nothing is there. Every failure but a missing name is raised.

Takes raw bytes, since a path need not be valid UTF-8 (see `cwd`). Fails if `path` contains a null
byte.
-/
@[extern "lean_uv_lstat_kind"]
opaque lstatKind : @& ByteArray → IO UInt8

/--
The target of the symbolic link `path`, as stored in the link, without resolving it. Fails if
`path` is not a symbolic link.

Takes and returns raw bytes, since a path need not be valid UTF-8 (see `cwd`). Fails if `path`
contains a null byte.
-/
@[extern "lean_uv_readlink"]
opaque readLink : @& ByteArray → IO ByteArray

/--
Whether `path`, following symbolic links, names a regular file the process may execute. On Windows,
where the OS keeps no such permission, whether it names a regular file. `false` if the OS cannot
report on `path` at all, as for a missing name.

Takes raw bytes, since a path need not be valid UTF-8 (see `cwd`). Fails if `path` contains a null
byte.
-/
@[extern "lean_uv_is_executable_file"]
opaque isExecutableFile : @& ByteArray → IO Bool

end System
end UV
end Internal
end Std

end
