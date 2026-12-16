import Std.Internal.UV

/-!
Tests `IO.Process.spawn` and the operations on `IO.Process.Child`: spawn failures are reported as
`IO` errors, rejection of strings with NUL bytes, running executable files without a shebang via
`/bin/sh`, command lookup on Windows, binary-safe pipes, exit codes of killed children, the signal
dispositions of the child, `kill` and `wait` after the child has exited, killing `setsid` process
groups, argument passing and quoting, concurrent spawning, `wait` on the event loop thread and
the task of the exit code.
-/

open IO.Process

def check (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

def spawnError (args : SpawnArgs) : IO IO.Error := do
  match ← (spawn args).toBaseIO with
  | .ok child => throw <| IO.userError s!"spawn succeeded, the child exited with {← child.wait}"
  | .error e => return e

def missingCmd := "lean_process_spawn_missing_command"

/-! A command that cannot be executed fails `spawn` rather than the child. -/

/-- info: no such file or directory: lean_process_spawn_missing_command -/
#guard_msgs in
#eval show IO Unit from do
  match ← spawnError { cmd := missingCmd } with
  | .noFileOrDirectory file .. => IO.println s!"no such file or directory: {file}"
  | e => throw e

/-- info: no such file or directory: lean_process_spawn_missing_dir -/
#guard_msgs in
#eval show IO Unit from do
  match ← spawnError { cmd := "sh", args := #["-c", "exit 0"], cwd := "lean_process_spawn_missing_dir" } with
  | .noFileOrDirectory file .. => IO.println s!"no such file or directory: {file}"
  | e => throw e

#eval show IO Unit from do
  if System.Platform.isWindows then return
  IO.FS.withTempDir fun dir => do
    let script := dir / "script.sh"
    IO.FS.writeFile script "#!/bin/sh\nexit 0\n"
    IO.setAccessRights script { user := { read := true, write := true } }
    match ← spawnError { cmd := script.toString } with
    | .permissionDenied (some file) .. => check (file == script.toString) s!"wrong file {file}"
    | e => throw e

/-! Strings containing NUL bytes are rejected rather than truncated. -/

/--
info: "sh\x00x"
"a\x00b"
"x\x00"
"LEAN_SPAWN_TEST\x00X"
"v\x00w"
"LEAN_SPAWN_TEST\x00X"
-/
#guard_msgs in
#eval show IO Unit from do
  let sh : SpawnArgs := { cmd := "sh", args := #["-c", "exit 0"] }
  for args in [{ sh with cmd := "sh\x00x" }, { sh with args := sh.args.push "a\x00b" },
      { sh with cwd := some "x\x00" }, { sh with env := #[("LEAN_SPAWN_TEST\x00X", some "v")] },
      { sh with env := #[("LEAN_SPAWN_TEST_X", some "v\x00w")] },
      { sh with env := #[("LEAN_SPAWN_TEST\x00X", none)] }] do
    match ← spawnError args with
    | .invalidArgument (some s) .. => IO.println (repr s)
    | e => throw e

/-! Executable files without a shebang are run by `/bin/sh`, as `execvp` does. -/

#eval show IO Unit from do
  if System.Platform.isWindows then return
  IO.FS.withTempDir fun dir => do
    let name := "lean_spawn_test_script"
    let writeScript (file : System.FilePath) (code : Nat) : IO Unit := do
      IO.FS.writeFile file s!"printf '%s|' \"$@\"\nexit {code}\n"
      IO.setAccessRights file { user := { read := true, write := true, execution := true } }
    let script := dir / name
    writeScript script 7
    let run (args : SpawnArgs) (code : UInt32) (what : String) : IO Unit := do
      let out ← output { args with args := #["a b", "c"] }
      check (out.exitCode == code && out.stdout == "a b|c|") s!"{what}: {out.exitCode} {repr out.stdout} {out.stderr}"
    run { cmd := script.toString } 7 "absolute path"
    run { cmd := s!"./{name}", cwd := dir } 7 "relative to `cwd`"
    let path := s!"{dir}:{(← IO.getEnv "PATH").getD ""}"
    run { cmd := name, env := #[("PATH", some path)] } 7 "`PATH` lookup"
    -- A relative `PATH` entry is resolved against the child's working directory, which comes first.
    IO.FS.createDir (dir / "sub")
    writeScript (dir / "sub" / name) 8
    run { cmd := name, cwd := dir / "sub", env := #[("PATH", some s!".:{path}")] } 8 "relative `PATH` entry"

/-!
Shell fallback uses the `PATH` candidate that failed with `ENOEXEC`. An earlier executable
can have a missing shebang interpreter, in which case `execvp` skips it with `ENOENT`.
-/

#eval show IO Unit from do
  if System.Platform.isWindows then return
  IO.FS.withTempDir fun dir => do
    let name := "lean_spawn_test_script"
    for sub in ["missing-interpreter", "not-executable", "fallback dir", "later"] do
      IO.FS.createDir (dir / sub)
    let writeScript (sub content : String) (executable := true) : IO Unit := do
      let file := dir / sub / name
      IO.FS.writeFile file content
      IO.setAccessRights file { user := { read := true, write := true, execution := executable } }
    writeScript "missing-interpreter" s!"#!{dir}/missing\nprintf wrong\n"
    writeScript "not-executable" "printf wrong\n" false
    writeScript "fallback dir" "printf '%s|' \"$@\"\nexit 7\n"
    writeScript "later" "printf wrong\n"
    let notDir := dir / "not-a-directory"
    IO.FS.writeFile notDir ""
    let checkRun (args : SpawnArgs) (what : String) : IO Unit := do
      let out ← output { args with args := #["a b", "c"] }
      check (out.exitCode == 7 && out.stdout == "a b|c|")
        s!"{what}: {out.exitCode} {repr out.stdout} {out.stderr}"
    let path := ":".intercalate <|
      ["missing", "not-a-directory", "not-executable", "missing-interpreter", "fallback dir", "later"].map
        fun (sub : String) => (dir / sub).toString
    checkRun { cmd := name, env := #[("PATH", some path)] } "absolute `PATH` entries"
    checkRun { cmd := name, env := #[("PATH", some s!"{"".pushn 'x' 8192}:{path}")] }
      "oversized `PATH` entry"
    checkRun {
      cmd := name, cwd := dir, inheritEnv := false,
      env := #[("PATH", some "missing-interpreter:fallback dir:later")] } "relative `PATH` entries"
    checkRun {
      cmd := name, cwd := dir / "fallback dir",
      env := #[("PATH", some s!"{dir}/missing-interpreter::{dir}/later")] } "empty `PATH` entry"
    let oldPath ← IO.getEnv "PATH"
    try
      Std.Internal.UV.System.osSetenv "PATH" path
      checkRun { cmd := name } "inherited `PATH`"
    finally
      if let some path := oldPath then
        Std.Internal.UV.System.osSetenv "PATH" path
      else
        Std.Internal.UV.System.osUnsetenv "PATH"

/-! On Windows, the system directory is searched before `PATH`, as `CreateProcess` does. -/

#eval show IO Unit from do
  unless System.Platform.isWindows do return
  IO.FS.withTempDir fun dir => do
    -- comes first in the child's `PATH`, but must not be run
    IO.FS.writeFile (dir / "cmd.exe") "not an executable"
    let path := s!"{dir};{(← IO.getEnv "PATH").getD ""}"
    let out ← run { cmd := "cmd", args := #["/c", "echo", "hi"], env := #[("PATH", some path)] }
    check (out == "hi\r\n") s!"`echo hi` printed {repr out}"

/-! Pipes carry bytes unchanged, with no line ending or end-of-file translation on Windows. -/

#eval show IO Unit from do
  let bytes : ByteArray := ⟨#[97, 13, 10, 98, 26, 99, 10, 0, 255, 13]⟩
  let out ← binOutput { cmd := "cat" } (input? := some bytes)
  check (out.exitCode == 0 && out.stdout.data == bytes.data) s!"`cat` returned {out.stdout.data}"

/-! Failed spawns leave the event loop intact. -/

#eval show IO Unit from do
  for _ in [0:200] do
    discard <| spawnError { cmd := missingCmd }
    let timer ← Std.Internal.UV.Timer.mk 0 false
    discard <| timer.next
    timer.stop
    let socket ← Std.Internal.UV.TCP.Socket.new
    socket.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
    socket.listen 1
  check ((← (← spawn { cmd := "sh", args := #["-c", "exit 5"] }).wait) == 5) "spawn after failures"

/-! Exit codes. -/

#eval show IO Unit from do
  let child ← spawn { cmd := "cat", stdin := .piped }
  check ((← child.tryWait) == none) "`cat` exited before its stdin was closed"
  child.kill
  let code ← child.wait
  -- `TerminateProcess` on Windows; 128 + `SIGKILL` elsewhere
  check (code == if System.Platform.isWindows then 1 else 137) s!"the killed child exited with {code}"

#eval show IO Unit from do
  if System.Platform.isWindows then return
  let code ← (← spawn { cmd := "sh", args := #["-c", "kill -TERM $$"] }).wait
  check (code == 143) s!"the child killed by `SIGTERM` exited with {code}"

-- The child does not inherit the signals that its parent ignores, such as the runtime's `SIGPIPE`.
#eval show IO Unit from do
  if System.Platform.isWindows then return
  let code ← (← spawn { cmd := "sh", args := #["-c", "kill -PIPE $$"] }).wait
  check (code == 141) s!"the child that sent itself `SIGPIPE` exited with {code}"

#eval show IO Unit from do
  unless System.Platform.isWindows do return
  let code ← (← spawn { cmd := "cmd.exe", args := #["/c", "exit 1000"] }).wait
  check (code == 1000) s!"`exit 1000` exited with {code}"

/-! `wait`, `tryWait` and `kill` keep working once the child has exited and been reaped. -/

#eval show IO Unit from do
  let child ← spawn { cmd := "sh", args := #["-c", "exit 3"] }
  check ((← child.wait) == 3) "first `wait`"
  check ((← child.wait) == 3) "second `wait`"
  check ((← child.tryWait) == some 3) "`tryWait` after `wait`"
  child.kill
  check ((← child.wait) == 3) "`wait` after `kill`"

-- `kill` before the first `wait`
#eval show IO Unit from do
  let child ← spawn { cmd := "sh", args := #["-c", "exit 3"] }
  for _ in [0:1000] do
    if (← child.tryWait).isSome then break
    IO.sleep 10
  check ((← child.tryWait) == some 3) "the child did not exit"
  child.kill
  check ((← child.wait) == 3) "`wait` after `kill`"

/-! The pid is the child's. -/

#eval show IO Unit from do
  if System.Platform.isWindows then return
  let child ← spawn { cmd := "sh", args := #["-c", "echo $$"], stdout := .piped }
  let out ← child.stdout.readToEnd
  check (out.trimAscii.copy == toString child.pid) s!"the child reports pid {out}, not {child.pid}"
  discard child.wait

/-! `kill` on a `setsid` child kills its process group, also once the leader has exited. -/

/-- Waits for the last process holding the write end of `h`'s pipe to exit. -/
def waitForEof (h : IO.FS.Handle) (what : String) : IO Unit := do
  let t ← IO.asTask h.readToEnd .dedicated
  for _ in [0:100] do
    if ← IO.hasFinished t then
      discard <| IO.ofExcept t.get
      return
    IO.sleep 100
  throw <| IO.userError s!"{what} was not killed"

#eval show IO Unit from do
  if System.Platform.isWindows then return
  let child ← spawn {
    cmd := "sh", args := #["-c", "sleep 30 & echo started; wait"], stdout := .piped, setsid := true }
  check ((← child.stdout.getLine) == "started\n") "`sleep` was not started"
  child.kill
  check ((← child.wait) == 137) "the leader was not killed"
  waitForEof child.stdout "`sleep`"

#eval show IO Unit from do
  if System.Platform.isWindows then return
  -- The leader exits right away, leaving `sleep` and the pipe behind in its process group.
  let child ← spawn { cmd := "sh", args := #["-c", "sleep 30 &"], stdout := .piped, setsid := true }
  check ((← child.wait) == 0) "the leader failed"
  child.kill
  waitForEof child.stdout "the orphaned `sleep`"

-- The process group exists as soon as `spawn` returns.
#eval show IO Unit from do
  if System.Platform.isWindows then return
  for _ in [0:100] do
    let child ← spawn { cmd := "sleep", args := #["30"], setsid := true }
    child.kill
    let code ← child.wait
    check (code == 137) s!"the child killed right after `spawn` exited with {code}"

-- `takeStdin` keeps the process group (#15674).
#eval show IO Unit from do
  if System.Platform.isWindows then return
  let child ← spawn {
    cmd := "sh", args := #["-c", "sleep 30 & echo started; wait"], stdin := .piped, stdout := .piped,
    setsid := true }
  check ((← child.stdout.getLine) == "started\n") "`sleep` was not started"
  let (_, child) ← child.takeStdin
  child.kill
  check ((← child.wait) == 137) "the leader was not killed"
  waitForEof child.stdout "`sleep`"

-- `setsid` is a no-op on Windows
#eval show IO Unit from do
  check ((← (← spawn { cmd := "sh", args := #["-c", "exit 4"], setsid := true }).wait) == 4) "setsid"

/-! Arguments reach the child verbatim. -/

def argsSource : String := "def main (args : List String) : IO Unit := IO.println (repr args.toArray)"

#eval show IO Unit from do
  let mut args := #["plain", "a b", "\"quoted\"", "", "back\\slash\\", "a\\\"b", "tab\there", "x=y"]
  unless System.Platform.isWindows do
    args := args ++ #["ü", "new\nline"]
  IO.FS.withTempDir fun dir => do
    let file := dir / "args.lean"
    IO.FS.writeFile file argsSource
    let out ← output { cmd := (← IO.appPath).toString, args := #["--run", file.toString] ++ args }
    check (out.exitCode == 0) s!"`lean --run` failed:\n{out.stderr}"
    check (out.stdout.trimAsciiEnd.copy == toString (repr args)) s!"the child got {out.stdout}"

-- On Windows, arguments are quoted only where needed (#8547), and the command is not parsed.
#eval show IO Unit from do
  unless System.Platform.isWindows do return
  let out ← run { cmd := "cmd.exe", args := #["/c", "echo", "hi"] }
  check (out == "hi\r\n") s!"`echo hi` printed {repr out}"
  discard <| spawnError { cmd := "cmd.exe\" echo \"hi" }
  discard <| spawnError { cmd := "cmd.exe\\" }

/-! Concurrent spawns from many threads. -/

#eval show IO Unit from do
  let tasks ← (List.range 32).mapM fun i => IO.asTask (prio := .dedicated) do
    if i % 4 == 0 then
      discard <| spawnError { cmd := missingCmd }
    let out ← output { cmd := "cat" } (input? := some s!"line {i}\n")
    check (out.exitCode == 0 && out.stdout == s!"line {i}\n") s!"task {i} got {repr out.stdout}"
  for t in tasks do
    IO.ofExcept t.get

/-!
`wait` fails on the event loop thread rather than blocking it forever: a child's exit is only
detected on that thread.
-/

/--
Runs `act` on the event loop thread, as a synchronous continuation of a timer. Fails if `act` blocks
that thread.
-/
def onLoopThread (act : IO α) : IO (Except IO.Error α) := do
  let caller ← IO.getTID
  for _ in [0:100] do
    let timer ← Std.Internal.UV.Timer.mk 10 false
    let task ← IO.mapTask (sync := true) (t := (← timer.next).result!) fun _ => do
      -- The continuation runs on the calling thread instead if the timer has already fired.
      if (← IO.getTID) == caller then return none
      return some (← act.toBaseIO)
    for _ in [0:1000] do
      if ← IO.hasFinished task then break
      IO.sleep 10
    unless ← IO.hasFinished task do
      throw <| IO.userError "the event loop thread is blocked"
    if let some result ← IO.ofExcept task.get then
      return result
  throw <| IO.userError "the timer always fired before its continuation was added"

/-- info: cannot wait for a child process on the event loop thread -/
#guard_msgs in
#eval show IO Unit from do
  let child ← spawn { cmd := "cat", stdin := .piped }
  match ← onLoopThread child.wait with
  | .ok code => throw <| IO.userError s!"`wait` returned {code}"
  | .error e => IO.println e
  -- Other threads can still wait for the child.
  child.kill
  let code ← child.wait
  check (code == if System.Platform.isWindows then 1 else 137) s!"the killed child exited with {code}"

-- `wait` does not block for a child that is known to have exited.
#eval show IO Unit from do
  let child ← spawn { cmd := "sh", args := #["-c", "exit 3"] }
  check ((← child.wait) == 3) "`wait`"
  match ← onLoopThread child.wait with
  | .ok code => check (code == 3) s!"`wait` on the event loop thread returned {code}"
  | .error e => throw e

/-! `exitCode` is a task that completes once the child has exited. -/

/-- Spawns a child that exits with `code` once `release` writes a line to its standard input. -/
def spawnBlocked (code : UInt32) : IO (Child { stdin := .piped }) :=
  spawn { cmd := "sh", args := #["-c", s!"read line; exit {code}"], stdin := .piped }

def release (stdin : IO.FS.Handle) : IO Unit := do
  stdin.putStrLn ""
  stdin.flush

#eval show IO Unit from do
  let child ← spawnBlocked 7
  let exitCode ← child.exitCode
  check (!(← IO.hasFinished exitCode)) "the exit code of a running child is known"
  check ((← child.tryWait) == none) "`tryWait` for a running child"
  let mapped := exitCode.map (·.toOption.map (· + 1))
  let mappedSync := exitCode.map (sync := true) (·.toOption.map (· + 2))
  let bound ← BaseIO.bindTask exitCode fun code => return .pure (code.toOption.map (· + 3))
  release child.stdin
  check ((← IO.wait exitCode).toOption == some 7) s!"the task completed with {exitCode.get}"
  check (mapped.get == some 8 && mappedSync.get == some 9 && bound.get == some 10) "dependent tasks"
  check ((← child.wait) == 7) "`wait`"
  check ((← child.tryWait) == some 7) "`tryWait`"
  let exitCode ← child.exitCode
  check (← IO.hasFinished exitCode) "the exit code of an exited child is not known"
  check (exitCode.get.toOption == some 7) s!"the later task completed with {exitCode.get}"

-- The first task is requested only once the child has exited.
#eval show IO Unit from do
  let child ← spawn { cmd := "sh", args := #["-c", "exit 3"], stdout := .piped }
  discard child.stdout.readToEnd
  IO.sleep 200
  check ((← IO.wait (← child.exitCode)).toOption == some 3) "the exit code of an exited child"

#eval show IO Unit from do
  let a ← spawnBlocked 10
  let b ← spawnBlocked 11
  let c ← spawnBlocked 12
  let (exitA, exitB, exitC) := (← a.exitCode, ← b.exitCode, ← c.exitCode)
  release b.stdin
  let first ← IO.waitAny [exitA, exitB, exitC]
  check (first.toOption == some 11) s!"the first child to exit has the exit code {first}"
  check (!(← IO.hasFinished exitA) && !(← IO.hasFinished exitC)) "a running child has exited"
  a.kill
  release c.stdin
  let killed := if System.Platform.isWindows then 1 else 137
  check ((← IO.wait exitA).toOption == some killed) s!"the killed child exited with {exitA.get}"
  check ((← IO.wait exitC).toOption == some 12) s!"the last child exited with {exitC.get}"

/-- Drops the child, which closes its standard input, and keeps only the task. -/
def spawnDropped (code : UInt32) : IO (Task (Except IO.Error UInt32)) := do
  (← spawnBlocked code).exitCode

-- The task outlives the `Child`.
#eval show IO Unit from do
  let exitCodes ← (List.range 20).mapM fun i => spawnDropped i.toUInt32
  for exitCode in exitCodes, i in List.range 20 do
    check ((← IO.wait exitCode).toOption == some i.toUInt32) s!"the dropped child {i} exited with {exitCode.get}"

-- Several threads wait for the same child.
#eval show IO Unit from do
  let child ← spawnBlocked 5
  let waiters ← (List.range 16).mapM fun i => IO.asTask (prio := .dedicated) do
    if i % 2 == 0 then child.wait else IO.ofExcept (← IO.wait (← child.exitCode))
  IO.sleep 100
  release child.stdin
  for waiter in waiters do
    let code ← IO.ofExcept waiter.get
    check (code == 5) s!"a waiter got the exit code {code}"

-- Requesting the task does not block the event loop thread, and neither does `tryWait`.
#eval show IO Unit from do
  let child ← spawnBlocked 6
  match ← onLoopThread (do return (← IO.hasFinished (← child.exitCode), ← child.tryWait)) with
  | .ok (false, none) => pure ()
  | .ok (finished, code) => throw <| IO.userError s!"a running child has exited: {finished}, {code}"
  | .error e => throw e
  release child.stdin
  check ((← child.wait) == 6) "`wait`"

/--
Returns a task that depends on the exit of a child with `sync := true` and holds the only reference
to it, so that the event loop thread runs the task and finalizes the child while it handles the exit.
-/
def spawnWithContinuation (code : UInt32) :
    IO (IO.FS.Handle × Task (Except IO.Error (UInt32 × Option UInt32 × UInt32))) := do
  let (stdin, child) ← (← spawnBlocked code).takeStdin
  let task ← IO.mapTask (sync := true) (t := ← child.exitCode) fun code => do
    return (← IO.ofExcept code, ← child.tryWait, ← child.wait)
  return (stdin, task)

#eval show IO Unit from do
  for _ in [0:20] do
    let (stdin, task) ← spawnWithContinuation 4
    release stdin
    let result ← IO.ofExcept (← IO.wait task)
    check (result == (4, some 4, 4)) s!"the continuation got {result}"
