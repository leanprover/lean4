/-!
Shows how file operations behave on the platform of the test in cases where Windows can differ
from POSIX systems: a replacement under a plain file handle, lock calls on a handle while a lock
call waits on the same handle, the kinds of the errors of `IO.FS.readBinFileShared`, and reads
during replacements. The expected output is the one of Linux, so on another platform the test fails
exactly where the platform differs, and its output shows the difference.

This file is a temporary check for CI on Windows.
-/

open IO FS

/-- The constructor of an `IO.Error`, without its fields, which hold paths of temporary files. -/
def errorKind (e : IO.Error) : String :=
  match e with
  | .alreadyExists .. => "alreadyExists"
  | .otherError .. => "otherError"
  | .resourceBusy .. => "resourceBusy"
  | .resourceVanished .. => "resourceVanished"
  | .unsupportedOperation .. => "unsupportedOperation"
  | .hardwareFault .. => "hardwareFault"
  | .unsatisfiedConstraints .. => "unsatisfiedConstraints"
  | .illegalOperation .. => "illegalOperation"
  | .protocolError .. => "protocolError"
  | .timeExpired .. => "timeExpired"
  | .interrupted .. => "interrupted"
  | .noFileOrDirectory .. => "noFileOrDirectory"
  | .invalidArgument .. => "invalidArgument"
  | .permissionDenied .. => "permissionDenied"
  | .resourceExhausted .. => "resourceExhausted"
  | .inappropriateType .. => "inappropriateType"
  | .noSuchThing .. => "noSuchThing"
  | .unexpectedEof => "unexpectedEof"
  | .userError .. => "userError"

/-- The result of `act` as a text: `ok`, or the kind of its error. -/
def outcome (act : IO Unit) : BaseIO String := do
  match ← act.toBaseIO with
  | .ok () => return "ok"
  | .error e => return s!"error ({errorKind e})"

/--
`IO.FS.replaceFile` while a handle of `IO.FS.Handle.mk` holds the old file. On Windows, such a
handle does not share delete access, so the documentation of `replaceFile` says that it fails.
-/
def replaceUnderPlainHandle : IO Unit :=
  withTempDir fun dir => do
    let dst := dir / "dst.txt"
    let src := dir / "src.txt"
    writeFile dst "old"
    writeFile src "new"
    let h ← Handle.mk dst .read
    IO.println s!"replace under a plain handle: {← outcome (replaceFile src dst)}"
    IO.println s!"the handle reads: {← h.readToEnd}"

/--
info: replace under a plain handle: ok
the handle reads: old
-/
#guard_msgs in
#eval replaceUnderPlainHandle

/-- Waits for `task` for at most `limitMs` milliseconds. Returns whether it finished. -/
def finishesWithin (task : Task α) (limitMs : Nat) : BaseIO Bool := do
  for _ in [0:limitMs / 10] do
    if ← IO.hasFinished task then
      return true
    IO.sleep 10
  IO.hasFinished task

/--
`tryLock` and `unlock` on a handle while a `lock` call of another thread waits on the same handle.
The maintainer of the reference index never does this: it waits for its lock with `tryLock` in a
loop, on the assumption that Windows makes the other calls wait for the pending `lock`.
-/
def lockCallsDuringPendingLock : IO Unit :=
  withTempDir fun dir => do
    let path := dir / "test.lock"
    let holder ← Handle.mk path .append
    holder.lock (exclusive := true)
    let h ← Handle.mk path .append
    let pendingLock ← IO.asTask (prio := .dedicated) (h.lock (exclusive := true))
    IO.sleep 300
    IO.println s!"the lock call waits: {!(← IO.hasFinished pendingLock)}"
    let tryLock ← IO.asTask (prio := .dedicated) h.tryLock
    let tryLockReturns ← finishesWithin tryLock 2000
    IO.println s!"tryLock on the same handle returns at once: {tryLockReturns}"
    let unlock ← IO.asTask (prio := .dedicated) h.unlock
    let unlockReturns ← finishesWithin unlock 2000
    IO.println s!"unlock on the same handle returns at once: {unlockReturns}"
    holder.unlock
    IO.println s!"all calls end after the holder unlocks: \
      {(← finishesWithin pendingLock 10000) && (← finishesWithin tryLock 10000)
        && (← finishesWithin unlock 10000)}"
    IO.println s!"tryLock: {tryLock.get.toOption}"
    discard <| h.unlock.toBaseIO

/--
info: the lock call waits: true
tryLock on the same handle returns at once: true
unlock on the same handle returns at once: true
all calls end after the holder unlocks: true
tryLock: (some false)
-/
#guard_msgs in
#eval lockCallsDuringPendingLock

/-- The kinds of the errors of `IO.FS.readBinFileShared` for paths that are no readable file. -/
def sharedReadErrors : IO Unit :=
  withTempDir fun dir => do
    IO.println s!"missing file: {← outcome (discard <| readBinFileShared (dir / "missing"))}"
    IO.println s!"missing directory: \
      {← outcome (discard <| readBinFileShared (dir / "missing" / "file"))}"
    IO.println s!"directory: {← outcome (discard <| readBinFileShared dir)}"

/--
info: missing file: error (noFileOrDirectory)
missing directory: error (noFileOrDirectory)
directory: error (inappropriateType)
-/
#guard_msgs in
#eval sharedReadErrors

/--
The kinds of the errors of `IO.FS.readBinFileShared` while another thread replaces the file 300
times with `IO.FS.replaceFile`, and the outcome of the replacements.
-/
def readsDuringReplacements : IO Unit :=
  withTempDir fun dir => do
    let path := dir / "artifact.bin"
    let tmp := dir / "artifact.bin.tmp"
    let content := ByteArray.mk (Array.replicate 200000 7)
    writeBinFile path content
    let isStopped ← IO.mkRef false
    let reader ← IO.asTask (prio := .dedicated) do
      let mut kinds : Array String := #[]
      while !(← isStopped.get) do
        if let .error e ← (readBinFileShared path).toBaseIO then
          if !kinds.contains (errorKind e) then
            kinds := kinds.push (errorKind e)
      return kinds.qsort (· < ·)
    let mut replaceErrors : Array String := #[]
    for _ in [0:300] do
      writeBinFile tmp content
      if let .error e ← (replaceFile tmp path).toBaseIO then
        if !replaceErrors.contains (errorKind e) then
          replaceErrors := replaceErrors.push (errorKind e)
    isStopped.set true
    IO.println s!"kinds of read errors: {← IO.ofExcept reader.get}"
    IO.println s!"kinds of replace errors: {replaceErrors}"

/--
info: kinds of read errors: #[]
kinds of replace errors: #[]
-/
#guard_msgs in
#eval readsDuringReplacements
