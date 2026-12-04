/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Init.System.IO
import Lean.Server.Storage.Basic
import Init.Data.BitVec.Basic
import Init.Data.ByteArray.Extra
import Init.Data.ToString.Macro
import Init.System.Platform
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.Range
import Init.While

/-!
# Workspace state

Server processes keep state for a workspace on disk, for example an index. A process starts its
session with `WorkspaceSession.start` and ends it with `WorkspaceSession.stop`.

- In a Lake workspace that the process can write and that is not on a network file system, the
  state lives in a shared directory of the workspace, `.lake/<dirName>/`, which all server processes
  on the workspace use. Each process also gets a private directory in it (`private-<id>/`).
- A Lake workspace that cannot hold the state, because it is on a network file system or the
  process cannot write it, gets a shared directory with the same content below a local root
  (`findLocalRoot?`): `workspace-<hash>/`, named by a hash of the real path of the workspace. The
  state there stays from one process to the next. A start removes the directories that no process
  used for a long time.
- Otherwise, each process uses a temporary session directory below the local root
  (`session-<id>/`), with its private directory `private/` in it, and deletes it at exit.

The local root is `lean/<dirName>/` below the first of these directories that is not on a network
file system: the value of the environment variable `LEAN_SERVER_CACHE_DIR`, the cache directory of
the user, and a directory of this user in `/var/tmp`, or `%LOCALAPPDATA%` on Windows. Without a
local root, a process uses a new directory in the temporary directory of the system.

Locks:
- `<dir>.lock` beside each private or session directory `<dir>` (`ownerLockOf`): held by its
  process while it runs.
- `state.lock` in a shared directory or in the local root: held while a process creates its
  private directory, deletes the directories of processes that are gone, deletes the shared files
  of a key (`WorkspaceSession.withStateLock?`), or creates and removes the shared directories of
  workspaces in the local root. Lean cannot create and lock a file in one step, so without it a
  cleanup could delete the directory of a starting process.
- `users-<key>.lock` (shared) in the shared directory: held by each process that uses the shared
  files of `<key>`, for example the files of one toolchain. The owner of the state deletes the files
  of a key that no process uses, with its users lock (`WorkspaceSession.checkIsUnusedKey`,
  `keyOfUsersLock?`).
-/

namespace Lean.Server.Storage
open System

/--
The cache directory of the user, with the rule of Lake's `getSystemCacheHome?`: `XDG_CACHE_HOME`,
or else `.cache` in the home directory. A value of `XDG_CACHE_HOME` that is empty or not absolute
does not count, as the XDG specification says.
-/
def systemCacheHome? : BaseIO (Option FilePath) := do
  if let some cacheHome ← IO.getEnv "XDG_CACHE_HOME" then
    if (FilePath.mk cacheHome).isAbsolute then
      return some (FilePath.mk cacheHome)
  let home? ←
    if System.Platform.isWindows then do
      let some drive ← IO.getEnv "HOMEDRIVE"
        | pure none
      let some path ← IO.getEnv "HOMEPATH"
        | pure none
      pure (some (FilePath.mk (drive ++ path)))
    else
      pure <| (← IO.getEnv "HOME").map FilePath.mk
  return home?.map (· / ".cache")

/-- Creates a new directory with a random name that starts with `pfx` in `parent`. -/
def createUniqueDir (parent : FilePath) (pfx : String) : IO FilePath := do
  for _ in [0:100] do
    let n := (← IO.getRandomBytes 8).toUInt64LE!
    let dir := parent / (pfx ++ n.toBitVec.toHex)
    try
      IO.FS.createDir dir
      return dir
    catch
      | .alreadyExists .. => continue
      | e => throw e
  throw <| .userError s!"cannot create a unique directory in {parent}"

/--
The lock file of the private or session directory `dir`, which the owner of `dir` holds while it
runs. It lies beside `dir`, so that `WorkspaceSession.stop` can delete `dir` while the lock is open,
also on Windows.
-/
public def ownerLockOf (dir : FilePath) : FilePath := FilePath.mk (dir.toString ++ ".lock")

/-- Opens the lock file at `path`, and creates it if it is missing. -/
public def openLockFile (path : FilePath) : IO IO.FS.Handle := IO.FS.Handle.mk path .append

/-- A lock file whose lock this process holds. -/
public structure LockFile where
  /-- The path of a lock file whose lock this process holds. -/
  path : FilePath
  /-- The open handle of the lock file at `LockFile.path`, on which this process holds the lock. -/
  handle : IO.FS.Handle

/-- Opens the lock file at `path`, creates it if it is missing, and takes its lock. -/
def takeLock (path : FilePath) (isExclusive : Bool) : IO LockFile := do
  let handle ← openLockFile path
  handle.lock (exclusive := isExclusive)
  return { path, handle }

/--
Tries to take the exclusive lock of the open lock file `lock` for up to `limitMs` milliseconds.
Returns whether this process holds the lock then. A wait without a limit can hang: another process
can hold the lock for a long time, for example a process that is stopped.
-/
def tryLockFor (lock : IO.FS.Handle) (limitMs : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + limitMs
  repeat
    if ← lock.tryLock then
      return true
    if (← IO.monoMsNow) ≥ deadline then
      break
    IO.sleep 20
  return false

/--
Runs `act` while holding an exclusive lock on the file at `path`. Waits up to `limitMs`
milliseconds for the lock. Returns `none` without a run of `act` if another process holds the lock
for longer.
-/
def withLockFile? {Result : Type} (path : FilePath) (limitMs : Nat) (act : IO Result)
    : IO (Option Result) := do
  let h ← openLockFile path
  if !(← tryLockFor h limitMs) then
    return none
  try
    return some (← act)
  finally
    h.unlock

/--
Whether this process can take an exclusive lock on the file at `path` at once. Creates the file if
it is missing, as `openLockFile` does. A `true` stays valid only while no other process can take the
lock. Thus the callers hold the lock `state.lock` in the directory of `path`, under which
`WorkspaceSession.start` takes all owner and users locks.
-/
def canLock (path : FilePath) : IO Bool := do
  let h ← try openLockFile path catch _ => return false
  if ← h.tryLock then
    h.unlock
    return true
  return false

/--
Deletes the subdirectories of `parent` whose names start with `pfx` and whose lock file
(`ownerLockOf`) no process holds, because their owner is gone, with their lock files. Also deletes
the free lock files whose directory is gone. Skips links, also links to directories. The caller
holds `state.lock` of `parent`.
-/
def cleanupOrphans (parent : FilePath) (pfx : String) : IO Unit := do
  for e in ← parent.readDir do
    if ! e.fileName.startsWith pfx then
      continue
    if let some dirName := e.fileName.dropSuffix? ".lock" then
      -- On Windows, `WorkspaceSession.stop` cannot delete its own open lock file.
      if !(← (parent / dirName.toString).pathExists) then
        if ← e.path.pathExists then
          if ← canLock e.path then
            discard <| (IO.FS.removeFile e.path).toBaseIO
      continue
    -- Not through a link: deleting it would empty the link's target.
    let isDir ← try pure ((← e.path.symlinkMetadata).type == .dir) catch _ => pure false
    if !isDir then
      continue
    let lock := ownerLockOf e.path
    if ← lock.pathExists then
      if !(← canLock lock) then
        continue
    -- On Windows, a directory with open files cannot be deleted. The next cleanup removes it.
    try IO.FS.removeDirAll e.path catch _ => pure ()
    if !(← e.path.pathExists) then
      discard <| (IO.FS.removeFile lock).toBaseIO

/-- The lock that the users of the shared files of `key` in `dir` hold. -/
def usersLockFile (dir : FilePath) (key : String) : FilePath := dir / s!"users-{key}.lock"

/-- The key of the users lock with the file name `fileName`, or `none` for another file. -/
public def keyOfUsersLock? (fileName : String) : Option String := do
  return (← (← fileName.dropPrefix? "users-").dropSuffix? ".lock").toString

/--
Whether `path` is on a network file system. Checks the nearest existing ancestor if `path` does not
exist yet.
-/
public def checkIsOnNetworkFileSystem (path : FilePath) : IO Bool := do
  let mut p := path
  repeat
    if ← p.pathExists then
      return ← IO.FS.isNetworkFileSystem p
    let some parent := p.parent
      | break
    if parent == p then
      break
    p := parent
  return false

/--
The environment variable for a directory in which server processes keep the state of the workspaces
that cannot hold it, before the cache directory of the user. Its use is a machine on which the
home directories are on a network file system: there, it names a directory on a local disk.
-/
def cacheDirVariable : String := "LEAN_SERVER_CACHE_DIR"

/--
Makes `dir` a directory that only this user can use, and returns whether this worked. This is for a
`dir` in a directory in which every user can create files, where another user can own a directory
or a link with the name of `dir`. Only the owner of a directory can change its access rights, so
the change also shows that this user owns `dir`.
-/
public def claimPrivateDir (dir : FilePath) : BaseIO Bool := do
  discard <| (IO.FS.createDir dir).toBaseIO
  -- Not through a link, which another user can point at a directory of this user.
  let .ok metadata ← dir.symlinkMetadata.toBaseIO
    | return false
  if metadata.type != .dir then
    return false
  let all : IO.AccessRight := { read := true, write := true, execution := true }
  return (← (IO.setAccessRights dir { user := all }).toBaseIO).isOk

/--
A directory of this user outside the home directory, for the state of server processes when the
home directory is on a network file system: `%LOCALAPPDATA%\lean` on Windows, and else a
directory in `/var/tmp` that only this user can use, named by a hash of the home directory.
`/var/tmp` is on a local disk on most systems, and the system removes old files there. `none` if
the system has no such place.
-/
def claimFallbackCacheDir? : BaseIO (Option FilePath) := do
  if System.Platform.isWindows then
    let some localAppData ← IO.getEnv "LOCALAPPDATA"
      | return none
    return some (FilePath.mk localAppData / "lean")
  let some home ← IO.getEnv "HOME"
    | return none
  let varTmp : FilePath := "/var/tmp"
  if !(← varTmp.isDir) then
    return none
  let dir := varTmp / s!"lean-{(hash home).toBitVec.toHex}"
  if !(← claimPrivateDir dir) then
    return none
  return some dir

/-- Whether `dir` holds a Lake workspace. -/
def checkIsLakeWorkspace (dir : FilePath) : BaseIO Bool := do
  (dir / "lakefile.lean").pathExists <||> (dir / "lakefile.toml").pathExists

/--
Creates the shared directory `shared` if necessary and opens its `state.lock`. `none` if this
process cannot write the workspace of `shared` (`EACCES` or `EROFS`).
-/
def openStateLock? (shared : FilePath) : IO (Option IO.FS.Handle) := do
  try
    IO.FS.createDirAll shared
    return some (← openLockFile (shared / "state.lock"))
  catch
    | .permissionDenied .. => return none
    | e => throw e

/-- The state directories of one server process for a workspace. -/
public structure WorkspaceSession where
  /--
  The state directory of this workspace session: the shared directory of the workspace, which is
  in the workspace or in the local root, or the session directory of this process for a temporary
  state.
  -/
  stateDir : FilePath
  /--
  The root of the workspace if the state of this workspace session lives in a shared directory of
  the workspace. `none` for a temporary state.
  -/
  workspaceRoot? : Option FilePath
  /-- The private directory of this process, a subdirectory of `WorkspaceSession.stateDir`. -/
  privateDir : FilePath
  /--
  The lock file beside the private directory of this process, or beside its session directory for a
  temporary state (`ownerLockOf`). This process holds its lock, and `WorkspaceSession.stop` deletes
  the file. `none` for a new directory in the temporary directory of the system, which only this
  process uses.
  -/
  ownerLock? : Option LockFile
  /--
  The lock file of the users of the shared files of the key of this process
  (`WorkspaceStateConfig.key`), on which this process holds a shared lock. `none` if the state of
  this workspace session does not live in a workspace.
  -/
  usersLock? : Option LockFile
  /--
  The time in milliseconds for which this process waits for `state.lock` of its shared directory
  (`WorkspaceStateConfig.stateLockLimitMs`).
  -/
  stateLockLimitMs : Nat

/-- Where a process keeps state for a workspace. -/
public structure WorkspaceStateConfig where
  /--
  The name of the shared directory below `.lake` of a workspace in which server processes keep
  state, and of the root of their temporary session directories.
  -/
  dirName : String
  /--
  The key of the shared files that this process uses in the shared directory of a workspace. There,
  this process holds the users lock of this key (`WorkspaceSession.usersLock?`).
  -/
  key : String
  /--
  The local root of this process, in place of the one that `findLocalRoot?` finds: the directory
  for its temporary session directories and for the shared directories of the workspaces that
  cannot hold their state. Tests set this root, so that they do not write into the cache directory.
  -/
  sessionsRoot? : Option FilePath
  /--
  Whether a path is on a network file system, where the state of a workspace cannot live. Only
  tests change it.
  -/
  checkIsOnNetworkFileSystem : FilePath → IO Bool := Storage.checkIsOnNetworkFileSystem
  /--
  The time in seconds after which a process removes the shared directory of a workspace in the
  local root that no process used since. Only tests change it.
  -/
  unusedLimitSeconds : Nat := 30 * 24 * 3600
  /--
  The time in milliseconds for which a process waits for the lock `state.lock` of a shared
  directory or of the root of session directories. Other processes hold this lock only for a
  moment, while they start or clean up. A process that is stopped can hold it for a long time, so a
  process that does not get the lock in this time goes on without the shared state. Only tests
  change it.
  -/
  stateLockLimitMs : Nat := 5000

namespace WorkspaceSession

/--
The local root of a process with the configuration `cfg`: the directory for its temporary session
directories and for the shared directories of the workspaces that cannot hold their state. It is
`lean/<dirName>` below the first of these directories that is not on a network file system: the
value of the environment variable `LEAN_SERVER_CACHE_DIR`, the cache directory of the user, and a
directory of this user outside the home directory (`claimFallbackCacheDir?`). `none` if none of
them is usable.
-/
def findLocalRoot? (cfg : WorkspaceStateConfig) : IO (Option FilePath) := do
  if let some root := cfg.sessionsRoot? then
    return some root
  let mut cacheDirs : Array FilePath := #[]
  if let some dir ← IO.getEnv cacheDirVariable then
    if (FilePath.mk dir).isAbsolute then
      cacheDirs := cacheDirs.push (FilePath.mk dir)
  if let some cache ← systemCacheHome? then
    cacheDirs := cacheDirs.push (cache / "lean")
  for cacheDir in cacheDirs do
    if !(← cfg.checkIsOnNetworkFileSystem cacheDir) then
      return some (cacheDir / cfg.dirName)
  let some fallback ← claimFallbackCacheDir?
    | return none
  if ← cfg.checkIsOnNetworkFileSystem fallback then
    return none
  return some (fallback / cfg.dirName)

/--
The name of the file in the shared directory of a workspace in the local root that holds the path
of the workspace, for a person who looks at the directory. Its modification time is the time of the
last start of a process there, which decides when the directory is removed
(`removeUnusedWorkspaceDirs`).
-/
def workspaceFileName : String := "workspace"

/-- The prefix of the names of the shared directories of workspaces in the local root. -/
def workspaceDirPrefix : String := "workspace-"

/--
Whether no process uses the shared directory `dir` of a workspace in the local root: no process
holds its `state.lock` or one of its users locks. The caller holds `state.lock` of the local root,
under which a process starts to use such a directory.
-/
def checkIsUnusedWorkspaceDir (dir : FilePath) : IO Bool := do
  if !(← canLock (dir / "state.lock")) then
    return false
  for e in ← dir.readDir do
    if (keyOfUsersLock? e.fileName).isSome then
      if !(← canLock e.path) then
        return false
  return true

/--
Removes the shared directories of workspaces in the local root `root` in which no process started
for the time `WorkspaceStateConfig.unusedLimitSeconds` of `cfg`. It keeps `ownDir`, the directory
of this process, whose workspace file this process just wrote, and each directory that a process
uses. It also keeps the directory of a workspace whose path does not exist, until that time is over:
the file system of the workspace can be one that is not mounted. A directory that it cannot check
or remove stays, and a later start tries again. The caller holds `state.lock` of `root`.
-/
def removeUnusedWorkspaceDirs (root ownDir : FilePath) (cfg : WorkspaceStateConfig)
    : BaseIO Unit := do
  -- The time of the file system, as for the other directories.
  let .ok ownMetadata ← (ownDir / workspaceFileName).metadata.toBaseIO
    | return
  let .ok entries ← root.readDir.toBaseIO
    | return
  for e in entries do
    if !e.fileName.startsWith workspaceDirPrefix || e.path == ownDir then
      continue
    -- An error for one directory stops neither the start of this process nor the cleanup of the
    -- other directories.
    discard <| (removeIfUnused e.path ownMetadata.modified.sec cfg).toBaseIO
where
  /--
  Removes the shared directory `dir` of a workspace in the local root if no process needs it. `now`
  is the current time of the file system in seconds.
  -/
  removeIfUnused (dir : FilePath) (now : Int) (cfg : WorkspaceStateConfig) : IO Unit := do
    -- Not through a link: deleting it would empty the link's target.
    if (← dir.symlinkMetadata).type != .dir then
      return
    -- Only the time of the last use counts, and not whether the path of the workspace exists: a
    -- file system that is not mounted at this time looks like a workspace that is gone.
    if let .ok metadata ← (dir / workspaceFileName).metadata.toBaseIO then
      if now - metadata.modified.sec ≤ cfg.unusedLimitSeconds then
        return
    if !(← checkIsUnusedWorkspaceDir dir) then
      return
    -- On Windows, a directory with open files cannot be deleted. A later start removes it.
    IO.FS.removeDirAll dir

/--
Starts the session of a server process in the shared directory `shared` of the workspace
`workspace`: takes its locks and creates its private directory. Returns `none` if the process
cannot write `shared`, or if it does not get `state.lock` of `shared` in
`WorkspaceStateConfig.stateLockLimitMs` of `cfg`.
-/
def startInSharedDir? (shared workspace : FilePath) (cfg : WorkspaceStateConfig)
    : IO (Option WorkspaceSession) := do
  let some lock ← openStateLock? shared
    | return none
  if !(← tryLockFor lock cfg.stateLockLimitMs) then
    return none
  try
    cleanupOrphans shared "private-"
    let usersLock ← takeLock (usersLockFile shared cfg.key) (isExclusive := false)
    let privateDir ← createUniqueDir shared "private-"
    let ownerLock ← takeLock (ownerLockOf privateDir) (isExclusive := true)
    return some {
      stateDir := shared
      workspaceRoot? := some workspace
      privateDir
      ownerLock? := some ownerLock
      usersLock? := some usersLock
      stateLockLimitMs := cfg.stateLockLimitMs
    }
  finally
    lock.unlock

/--
Starts the session of a server process for the workspace `workspace` in the shared directory of
this workspace in the local root `root`, and removes the shared directories there that no process
needs (`removeUnusedWorkspaceDirs`). Returns `none` if the process cannot use `root`, or if it does
not get a `state.lock` in `WorkspaceStateConfig.stateLockLimitMs` of `cfg`.
-/
def startInLocalRoot? (root workspace : FilePath) (cfg : WorkspaceStateConfig)
    : IO (Option WorkspaceSession) := do
  try
    IO.FS.createDirAll root
    let workspacePath ← try IO.FS.realPath workspace catch _ => pure workspace
    let name := workspaceDirPrefix ++ (hash workspacePath.toString).toBitVec.toHex
    let session?? ←
      withLockFile? (root / "state.lock") cfg.stateLockLimitMs do
        let shared := root / name
        IO.FS.createDirAll shared
        -- The write also sets the time of the last use of `shared`.
        IO.FS.writeFile (shared / workspaceFileName) workspacePath.toString
        removeUnusedWorkspaceDirs root shared cfg
        startInSharedDir? shared workspace cfg
    match session?? with
    | some (some session) => return some session
    | some none | none => return none
  catch _ =>
    return none

/--
Starts the temporary session of a server process in a new session directory in the local root
`root`, and removes the session directories of processes that are gone. Returns `none` if the
process cannot use `root`, or if it does not get `state.lock` of `root` in
`WorkspaceStateConfig.stateLockLimitMs` of `cfg`.
-/
def startTemporaryInLocalRoot? (root : FilePath) (cfg : WorkspaceStateConfig)
    : IO (Option WorkspaceSession) := do
  try
    IO.FS.createDirAll root
    withLockFile? (root / "state.lock") cfg.stateLockLimitMs do
      cleanupOrphans root "session-"
      let sessionDir ← createUniqueDir root "session-"
      let ownerLock ← takeLock (ownerLockOf sessionDir) (isExclusive := true)
      let privateDir := sessionDir / "private"
      IO.FS.createDir privateDir
      return {
        stateDir := sessionDir
        workspaceRoot? := none
        privateDir
        ownerLock? := some ownerLock
        usersLock? := none
        stateLockLimitMs := cfg.stateLockLimitMs
        : WorkspaceSession
      }
  catch _ =>
    return none

/--
Starts the session of a server process in `cwd`, and holds its locks until `WorkspaceSession.stop`.
Deletes the private directories of processes that are gone.

Shared state needs reliable locks and shared files, which a network file system does not give. So
the state of a Lake workspace on a network file system, and of one that the process cannot write,
lives in a shared directory of the workspace in the local root (`findLocalRoot?`), where it stays
from one process to the next. Outside a Lake workspace, the process uses a temporary session.

The process waits for a `state.lock` only for `WorkspaceStateConfig.stateLockLimitMs`, so that a
stopped process that holds this lock does not make the start hang. Without the lock, and without a
local root that it can use, the process uses a temporary session, in the last case in a new
directory in the temporary directory of the system.
-/
public def start (cwd : FilePath) (cfg : WorkspaceStateConfig) : IO WorkspaceSession := do
  let root? ← findLocalRoot? cfg
  if ← checkIsLakeWorkspace cwd then
    let shared := cwd / ".lake" / cfg.dirName
    if !(← cfg.checkIsOnNetworkFileSystem shared) then
      if let some session ← startInSharedDir? shared cwd cfg then
        return session
    if let some root := root? then
      if let some session ← startInLocalRoot? root cwd cfg then
        return session
  if let some root := root? then
    if let some session ← startTemporaryInLocalRoot? root cfg then
      return session
  startInOwnDirectory cfg
where
  /--
  A session in a new directory in the temporary directory of the system. Only this process uses
  this directory, so the session needs no locks.
  -/
  startInOwnDirectory (cfg : WorkspaceStateConfig) : IO WorkspaceSession := do
    let sessionDir ← IO.FS.createTempDir
    let privateDir := sessionDir / "private"
    IO.FS.createDir privateDir
    return {
      stateDir := sessionDir
      workspaceRoot? := none
      privateDir
      ownerLock? := none
      usersLock? := none
      stateLockLimitMs := cfg.stateLockLimitMs
    }

/--
Releases the locks of the session `s` and deletes its private directory, and its session directory
for a temporary state, and then its owner lock file (`WorkspaceSession.ownerLock?`).
-/
public def stop (s : WorkspaceSession) : BaseIO Unit := do
  for lock in s.usersLock?.toArray ++ s.ownerLock?.toArray do
    discard <| lock.handle.unlock.toBaseIO
  discard <| (IO.FS.removeDirAll s.privateDir).toBaseIO
  if s.workspaceRoot?.isNone then
    discard <| (IO.FS.removeDirAll s.stateDir).toBaseIO
  -- Other processes use the users lock. On Windows, the open handle keeps the owner lock file, and
  -- a later cleanup deletes it.
  if let some lock := s.ownerLock? then
    discard <| (IO.FS.removeFile lock.path).toBaseIO

/--
Runs `act` while this process holds `state.lock` of the shared directory of the session `s`, so
that no process starts to use a key meanwhile. A process can stop meanwhile: it releases its users
lock without `state.lock`. For a session in a workspace only
(`WorkspaceSession.workspaceRoot?`). Returns `none` without a run of `act` if another process holds
`state.lock` for longer than `WorkspaceSession.stateLockLimitMs`.
-/
public def withStateLock? {Result : Type} (s : WorkspaceSession) (act : IO Result)
    : IO (Option Result) :=
  withLockFile? (s.stateDir / "state.lock") s.stateLockLimitMs act

/--
Whether no process uses the shared files of `key` in the shared directory of the session `s`: none
holds the users lock of `key`. The key of `s` itself is in use. Call it under
`WorkspaceSession.withStateLock?`, which keeps the answer valid.
-/
public def checkIsUnusedKey (s : WorkspaceSession) (key : String) : IO Bool := do
  let users := usersLockFile s.stateDir key
  (not <$> users.pathExists) <||> canLock users

end WorkspaceSession

end Lean.Server.Storage
