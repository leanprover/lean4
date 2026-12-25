import Lean.Server.Storage
import Lean.Server.Test.Basic

/-!
Tests the state directories of server processes: the shared directory of a Lake workspace with
private directories, the cleanup of the directories of processes that are gone, the keys that no
process uses, temporary session directories outside a workspace, the shared directory in the local
root for a workspace that cannot hold its state, with its cleanup, and a start while another
process holds `state.lock`.
-/

open Lean Server Storage Test System

/-- A state named `state` with the key `key`, whose local root is `sessions` in `d`. -/
def cfg (d : TestDir) (key : String) : WorkspaceStateConfig where
  dirName := "state"
  key
  sessionsRoot? := some (d.path / "sessions")

/--
The entries of `dir` (`readDirNames`) without `private-link` and without the lock files of private
and session directories, which stay after a stop on Windows (`ownerLockOf`).
-/
def listDir (dir : FilePath) : IO (Array String) := do
  return (← readDirNames dir).filter fun name =>
    name != "private-link" && name != "private-*.lock" && name != "session-*.lock"

/--
The cleanup of an owner whose shared files are `data-<key>`: deletes the files of unused keys, with
their users locks.
-/
def cleanup (s : WorkspaceSession) : IO Unit :=
  discard <| s.withStateLock? do
    for e in ← s.stateDir.readDir do
      let key? := (e.fileName.dropPrefix? "data-").map (·.toString) <|> keyOfUsersLock? e.fileName
      let some key := key?
        | continue
      if ← s.checkIsUnusedKey key then
        removeFileIfExists e.path

/-- Creates the Lake workspace `ws` in `d` and returns its shared directory. -/
def createWorkspace (d : TestDir) : IO FilePath := do
  let ws := d.path / "ws"
  IO.FS.createDirAll ws
  IO.FS.writeFile (ws / "lakefile.toml") "name = \"ws\"\n"
  return ws / ".lake" / "state"

/--
At its start, a process gets a private directory in the shared directory of the workspace, and it
removes the private directories of processes that are gone, with their lock files. It does not
delete through a link that is named like a private directory.
-/
def startInWorkspace : IO Unit :=
  withTestDir fun d => do
    let shared ← createWorkspace d
    -- The private directories of a process that is gone and of one that never created its lock,
    -- and the lock file of a private directory that is gone.
    IO.FS.createDirAll (shared / "private-dead")
    IO.FS.writeFile (ownerLockOf (shared / "private-dead")) ""
    IO.FS.createDirAll (shared / "private-unlocked")
    IO.FS.writeFile (shared / "private-gone.lock") ""
    let outside := d.path / "outside"
    IO.FS.createDirAll outside
    IO.FS.writeFile (outside / "keep.txt") "x"
    if isSymlinkSupported then
      createSymlink outside (shared / "private-link")
    let s ← WorkspaceSession.start (shared.parent.get!.parent.get!) (cfg d "mine")
    check "shared directory" (s.stateDir == shared && s.workspaceRoot?.isSome)
    check "the private directory is in it" (s.privateDir.parent == some shared)
    check "the target of a link stays" (← (outside / "keep.txt").pathExists)
    check "the lock file lies beside the private directory"
      (← (ownerLockOf s.privateDir).pathExists)
    let hasDeadLock ← (ownerLockOf (shared / "private-dead")).pathExists
    let hasGoneLock ← (shared / "private-gone.lock").pathExists
    check "lock files of orphans removed" (!hasDeadLock && !hasGoneLock)
    IO.println s!"after the start: {← listDir shared}"
    s.stop
    IO.println s!"after the stop: {← listDir shared}"
    if !System.Platform.isWindows then
      check "stop removes the lock file" !(← (ownerLockOf s.privateDir).pathExists)

in_test_run
/--
info: after the start: #[private-*, state.lock, users-mine.lock]
after the stop: #[state.lock, users-mine.lock]
-/
#guard_msgs in
#eval startInWorkspace

/--
A cleanup removes the files of keys that no running process uses, with their users locks. A key
stays while a process with it runs. The start of a second process keeps the private directory of the
first one, which still runs.
-/
def unusedKeys : IO Unit :=
  withTestDir fun d => do
    let shared ← createWorkspace d
    IO.FS.createDirAll shared
    IO.FS.writeFile (shared / "data-unused") ""
    IO.FS.writeFile (shared / "data-used") ""
    -- The users lock of the key "used", as a running process holds it. The handle must stay alive:
    -- dropping it closes the file and releases the lock.
    let used ← IO.FS.Handle.mk (shared / "users-used.lock") .append
    used.lock (exclusive := false)
    let ws := shared.parent.get!.parent.get!
    let s1 ← WorkspaceSession.start ws (cfg d "mine")
    IO.FS.writeFile (shared / "data-mine") ""
    IO.FS.writeFile (s1.privateDir / "data") ""
    cleanup s1
    IO.println s!"while used: {(← listDir shared).filter (·.startsWith "data-")}"
    let s2 ← WorkspaceSession.start ws (cfg d "other")
    check "own private directory" (s2.privateDir != s1.privateDir)
    check "the private directory of the running process stays"
      (← (s1.privateDir / "data").pathExists)
    s1.stop
    s2.stop
    used.unlock
    let s3 ← WorkspaceSession.start ws (cfg d "third")
    cleanup s3
    IO.println s!"after the last users stopped: {← listDir shared}"
    s3.stop

in_test_run
/--
info: while used: #[data-mine, data-used]
after the last users stopped: #[private-*, state.lock, users-third.lock]
-/
#guard_msgs in
#eval unusedKeys

/--
A start does not wait without a limit for `state.lock`, which a stopped process can hold. Without
the lock of the shared directory in the workspace, the process uses the shared directory of the
workspace in the local root. Without the lock of the local root too, it uses a new directory of its
own. Here, the test holds the locks through other handles.
-/
def heldStateLocks : IO Unit :=
  withTestDir fun d => do
    let shared ← createWorkspace d
    IO.FS.createDirAll shared
    let sessions := d.path / "sessions"
    IO.FS.createDirAll sessions
    let quick := { cfg d "x" with stateLockLimitMs := 50 }
    let sharedLock ← openLockFile (shared / "state.lock")
    sharedLock.lock
    let s1 ← WorkspaceSession.start (d.path / "ws") quick
    IO.println s!"without the lock of the workspace: shared directory \
      {s1.workspaceRoot?.isSome}, in the local root {s1.stateDir.parent == some sessions}"
    check "no cleanup without the lock" ((← s1.withStateLock? (pure ())).isSome)
    let sessionsLock ← openLockFile (sessions / "state.lock")
    sessionsLock.lock
    let s2 ← WorkspaceSession.start (d.path / "ws") quick
    IO.println s!"without both locks: shared directory {s2.workspaceRoot?.isSome}, in the local \
      root {s2.stateDir.parent == some sessions}, has an owner lock {s2.ownerLock?.isSome}"
    check "a private directory" (← s2.privateDir.isDir)
    sessionsLock.unlock
    sharedLock.unlock
    s2.stop
    s1.stop
    let s3 ← WorkspaceSession.start (d.path / "ws") quick
    IO.println s!"with the locks free again: in the workspace {s3.stateDir == shared}"
    s3.stop

in_test_run
/--
info: without the lock of the workspace: shared directory true, in the local root true
without both locks: shared directory false, in the local root false, has an owner lock false
with the locks free again: in the workspace true
-/
#guard_msgs in
#eval heldStateLocks

/--
Outside a Lake workspace, the process uses a temporary session directory below the root of
sessions, and it removes the session directories of processes that are gone, but not those of
running processes.
-/
def temporarySession : IO Unit :=
  withTestDir fun d => do
    let sessions := d.path / "sessions"
    IO.FS.createDirAll (sessions / "session-dead")
    IO.FS.writeFile (ownerLockOf (sessions / "session-dead")) ""
    let other := d.path / "other"
    IO.FS.createDirAll other
    let s ← WorkspaceSession.start other (cfg d "x")
    check "temporary session" s.workspaceRoot?.isNone
    check "below the root of sessions" (s.stateDir.parent == some sessions)
    check "private directory in it" (s.privateDir.parent == some s.stateDir)
    check "the lock file lies beside the session directory" (← (ownerLockOf s.stateDir).pathExists)
    check "orphan lock file removed" !(← (ownerLockOf (sessions / "session-dead")).pathExists)
    IO.println s!"after the start: {← listDir sessions}"
    IO.FS.writeFile (s.privateDir / "data") ""
    let s2 ← WorkspaceSession.start other (cfg d "x")
    check "own session directory" (s2.stateDir != s.stateDir)
    check "the session directory of the running process stays"
      (← (s.privateDir / "data").pathExists)
    s2.stop
    s.stop
    IO.println s!"after the stop: {← listDir sessions}"

in_test_run
/--
info: after the start: #[session-*, state.lock]
after the stop: #[state.lock]
-/
#guard_msgs in
#eval temporarySession

/--
A Lake workspace that the process cannot write gets its shared directory in the local root. Root
and Windows ignore the rights that make `.lake` read-only, so the test checks the session only
where the rights hold.
-/
def readOnlyWorkspace : IO Unit :=
  withTestDir fun d => do
    let ws := d.path / "read-only"
    IO.FS.createDirAll (ws / ".lake")
    IO.FS.writeFile (ws / "lakefile.toml") "name = \"read-only\"\n"
    IO.setAccessRights (ws / ".lake") { user := { read := true, execution := true } }
    try
      let isReadOnly := !(← (IO.FS.createDir (ws / ".lake" / "probe")).toBaseIO).isOk
      if isReadOnly then
        let s ← WorkspaceSession.start ws (cfg d "y")
        check "a shared directory in the local root"
          (s.workspaceRoot?.isSome && s.stateDir.parent == some (d.path / "sessions"))
        s.stop
    finally
      IO.setAccessRights (ws / ".lake") {
        user := { read := true, write := true, execution := true }
      }

in_test_run
#guard_msgs in
#eval readOnlyWorkspace

/--
The configuration `cfg d key`, for which all paths below `network` are on a network file system.
-/
def networkCfg (d : TestDir) (key : String) (network : FilePath) : WorkspaceStateConfig := {
  cfg d key with
  checkIsOnNetworkFileSystem := fun path => pure (path.toString.startsWith network.toString)
}

/-- Creates the Lake workspace `name` in the directory `net` of `d` and returns its root. -/
def createNetworkWorkspace (d : TestDir) (name : String) : IO FilePath := do
  let ws := d.path / "net" / name
  IO.FS.createDirAll ws
  IO.FS.writeFile (ws / "lakefile.toml") s!"name = \"{name}\"\n"
  return ws

/--
A Lake workspace on a network file system gets a shared directory in the local root, named by its
path. The directory holds the path of the workspace, and it stays from one process to the next,
with its shared files. Nothing goes into the workspace.
-/
def networkWorkspace : IO Unit :=
  withTestDir fun d => do
    let ws ← createNetworkWorkspace d "a"
    let sessions := d.path / "sessions"
    let s ← WorkspaceSession.start ws (networkCfg d "x" (d.path / "net"))
    check "a shared directory" (s.workspaceRoot? == some ws)
    check "in the local root" (s.stateDir.parent == some sessions)
    check "private directory in it" (s.privateDir.parent == some s.stateDir)
    check "the path of the workspace"
      ((← IO.FS.readFile (s.stateDir / "workspace")) == (← IO.FS.realPath ws).toString)
    IO.FS.writeFile (s.stateDir / "data-x") "kept"
    IO.println s!"in the shared directory: {← listDir s.stateDir}"
    s.stop
    let s2 ← WorkspaceSession.start ws (networkCfg d "x" (d.path / "net"))
    check "the same directory" (s2.stateDir == s.stateDir)
    check "the shared file stays" ((← IO.FS.readFile (s2.stateDir / "data-x")) == "kept")
    s2.stop
    IO.println s!"after the stop: {← listDir s.stateDir}, in the workspace: {← listDir ws}"

in_test_run
/--
info: in the shared directory: #[data-x, private-*, state.lock, users-x.lock, workspace]
after the stop: #[data-x, state.lock, users-x.lock, workspace], in the workspace: #[lakefile.toml]
-/
#guard_msgs in
#eval networkWorkspace

/-- The names of the shared directories of workspaces in the local root of `d`. -/
def countWorkspaceDirs (d : TestDir) : IO Nat := do
  return (← (d.path / "sessions").readDir).filter (·.fileName.startsWith "workspace-") |>.size

/--
A start removes the shared directories in the local root that no process used for longer than the
limit. It keeps a directory that a process uses. It also keeps a directory whose workspace path
does not exist: the file system of the workspace can be one that is not mounted at that time.
-/
def unusedWorkspaceDirs : IO Unit :=
  withTestDir fun d => do
    let net := d.path / "net"
    let a ← createNetworkWorkspace d "a"
    let b ← createNetworkWorkspace d "b"
    let c ← createNetworkWorkspace d "c"
    (← WorkspaceSession.start a (networkCfg d "x" net)).stop
    IO.FS.removeDirAll a
    let sb ← WorkspaceSession.start b (networkCfg d "x" net)
    IO.println s!"after a start while the path of another workspace does not exist: \
      {← countWorkspaceDirs d} directories"
    -- Time stamps of files can have a resolution of one second.
    IO.sleep 1100
    (← WorkspaceSession.start c { networkCfg d "x" net with unusedLimitSeconds := 0 }).stop
    IO.println s!"with a limit of 0 seconds, a second later, while a process uses one directory: \
      {← countWorkspaceDirs d}"
    sb.stop

in_test_run
/--
info: after a start while the path of another workspace does not exist: 2 directories
with a limit of 0 seconds, a second later, while a process uses one directory: 2
-/
#guard_msgs in
#eval unusedWorkspaceDirs

/--
The cleanup of the local root is best effort: a directory there that the process cannot read stays,
and the process still gets the shared directory of its workspace. Root and Windows ignore the
rights that make the directory unreadable, so the test checks the session only where the rights
hold.
-/
def unreadableWorkspaceDir : IO Unit :=
  withTestDir fun d => do
    let ws ← createNetworkWorkspace d "a"
    let unreadable := d.path / "sessions" / "workspace-unreadable"
    IO.FS.createDirAll unreadable
    IO.FS.writeFile (unreadable / "state.lock") ""
    IO.setAccessRights unreadable { user := { write := true, execution := true } }
    try
      let isUnreadable := !(← unreadable.readDir.toBaseIO).isOk
      if isUnreadable then
        let s ← WorkspaceSession.start ws (networkCfg d "x" (d.path / "net"))
        check "a shared directory in the local root"
          (s.workspaceRoot?.isSome && s.stateDir.parent == some (d.path / "sessions"))
        check "the unreadable directory stays" (← unreadable.pathExists)
        s.stop
    finally
      IO.setAccessRights unreadable { user := { read := true, write := true, execution := true } }

in_test_run
#guard_msgs in
#eval unreadableWorkspaceDir

/--
`claimPrivateDir` makes a directory that only this user can use. It refuses a path that is no
directory, and a link, which another user could point at a directory of this user.
-/
def claimedDirs : IO Unit :=
  withTestDir fun d => do
    let dir := d.path / "claimed"
    IO.println s!"new directory: {← claimPrivateDir dir}, again: {← claimPrivateDir dir}, is a \
      directory: {← dir.isDir}"
    IO.FS.writeFile (d.path / "file") ""
    IO.println s!"a file: {← claimPrivateDir (d.path / "file")}"
    if isSymlinkSupported then
      createSymlink dir (d.path / "link")
      check "a link to a directory of this user" !(← claimPrivateDir (d.path / "link"))

in_test_run
/--
info: new directory: true, again: true, is a directory: true
a file: false
-/
#guard_msgs in
#eval claimedDirs
