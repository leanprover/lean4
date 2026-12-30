/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lake.Check.Axioms
public import Lake.Check.Compare
public import Lake.Config.InstallPath
public import Lake.Util.Exit
public import Lake.Util.Version
public import Lean.Data.Json.FromToJson
import Lean.Environment
import Lean.PrettyPrinter
import Lean.Replay
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.ToString.Macro
import Init.System.IO
import Init.System.Platform
import Std.Internal.UV.System

/-!
# Judging Lean code against the kernel, and against a challenge

Builds and exports Lean code, then establishes that it is accepted by the kernel and, where there
is a challenge to compare against, that it proves the challenge's statements using no axiom outside
a whitelist. This backs `lake comparator` and `lake check`.

The code being judged is adversarial input: it is built and exported inside a sandbox, `bwrap` on
Linux and Seatbelt on macOS, and no `.olean` produced from it is ever mapped into the process that
reports the verdict. Only the resulting NDJSON export crosses the boundary.
-/

namespace Lake.Check

public inductive SandboxLocation where
  | noSandbox
  /-- The `bwrap` executable at `path`. -/
  | bwrap (path : String)
  /-- The `sandbox-exec` executable at `path`, which applies a Seatbelt profile. -/
  | seatbelt (path : String)

inductive ModuleKind where
  | check
  | solution
  | challenge
  deriving DecidableEq, Repr, Hashable

/--
The judgement for an individual step of the pipeline.
-/
public inductive StepJudgement where
  /--
  The step succeeded.
  -/
  | success
  /--
  Some error happened during the step.
  -/
  | failure
  /--
  The step was skipped, either because a previous step failed, or because it was unnecessary.
  -/
  | skipped
  deriving Lean.ToJson, Lean.FromJson, DecidableEq, Repr

/--
The final judgement for a whole problem.
-/
public inductive Judgement where
  /--
  The problem passed the check.
  -/
  | accepted
  /--
  The problem failed the check.
  -/
  | failure
  deriving Lean.ToJson, Lean.FromJson, DecidableEq, Repr

/--
Output of an individual checking step.
-/
public inductive Output where
  /--
  Some generic string output.
  -/
  | str (string : String)
  /-- Process output, note that the export itself from lean4export is left out for this. -/
  | proc (stdout : String) (stderr : String)
  deriving Lean.ToJson, Lean.FromJson, DecidableEq, Repr

def Output.append : Output → Output → Output
  | .str a, .str b => .str (a ++ b)
  | .proc o e, .proc o' e' => .proc (o ++ o') (e ++ e')
  | .str a, .proc o e => .proc (a ++ o) e
  | .proc o e, .str b => .proc (o ++ b) e

instance : Append Output := ⟨Output.append⟩

/--
The report on an individual checking step.
-/
public structure StepReport where
  /--
  The judgement of the step itself.
  -/
  judgement : StepJudgement
  /--
  Output recorded from the step if any.
  -/
  output : Output
  deriving Lean.ToJson, Lean.FromJson, DecidableEq, Repr

/--
A step of the checking pipelines.
-/
inductive Step where
  /--
  `lake resolve-deps`
  -/
  | resolveDependencies
  /-- `lake build` on the challenge/solution or the module that we check. -/
  | buildModule (kind : ModuleKind)
  /-- `lean4export` on the challenge/solution or the module that we check. -/
  | exportModule (kind : ModuleKind)
  /--
  Comparing statements in comparator or in the compare-capable kernel named `name`.
  -/
  | compareStatements (name : String)
  /--
  Checking absence of illegal axioms in comparator.
  -/
  | checkAxioms
  /--
  Checking the problem with the kernel named `name`.
  -/
  | kernel (name : String)
  deriving BEq, Hashable

structure State where
  /-- Steps recorded so far -/
  steps : Std.HashMap Step StepReport := {}
  /-- What the step running now reports as its output, if not the error it throws. -/
  output? : Option Output := none

/-- The report of `step`, which was skipped if it never ran. -/
def State.get (s : State) (step : Step) : StepReport :=
  s.steps.getD step { judgement := .skipped, output := .str "" }

public structure ExternalKernel where
  command : Array String
  comparer : Bool := false
  deriving Repr

public instance : Lean.FromJson ExternalKernel where
  fromJson? j := do
    if let .arr _ := j then
      return { command := ← Lean.fromJson? j }
    return {
      command := ← j.getObjValAs? (Array String) "command"
      comparer := (← Lean.fromJson? (α := Option Bool) (j.getObjValD "comparer")).getD false
    }

public instance : Lean.ToJson ExternalKernel where
  toJson k :=
    if k.comparer then
      Lean.Json.mkObj [("command", Lean.toJson k.command), ("comparer", true)]
    else
      Lean.toJson k.command

structure Context where
  projectDir : System.FilePath
  challengeModule : Option Lean.Name
  challengeImports : Array Lean.Name
  emitChallenge? : Option System.FilePath
  solutionModule : Lean.Name
  theoremNames : Array Lean.Name
  definitionNames : Array Lean.Name
  legalAxioms : Array Lean.Name
  /-- Bound into the sandbox: an `elan` toolchain lives under the home directory it covers. -/
  leanPrefix : System.FilePath
  /-- The workspace's `LEAN_PATH`. Empty until `safeResolveWorkspace` records it. -/
  leanPath : String
  /--
  The workspace's `PATH`, so the exporter's own `lean` child resolves to this toolchain. Empty
  until `safeResolveWorkspace` records it.
  -/
  binPath : String
  whichSandbox : SandboxLocation
  whichLake : System.FilePath
  whichLean : System.FilePath
  /--
  Bound into the sandbox. Redundant for a Lake co-located with the toolchain, but a Lake installed
  on its own keeps its `.olean`s outside `leanPrefix`, and cannot detect its own configuration
  without them.
  -/
  lakeHome : System.FilePath
  whichLean4Export : System.FilePath
  whichLeanChecker : System.FilePath
  whichEnvBin : System.FilePath
  externalKernels : Std.TreeMap String ExternalKernel
  /-- The checkers `--paranoid` adds, each as a name and a kernel as for `externalKernels`. -/
  bundledKernels : Array (String × ExternalKernel)
  moduleStore : Std.HashMap ModuleKind System.FilePath
  /--
  Whether the run prints a JSON report instead of its progress.
  -/
  json : Bool

abbrev M := ReaderT Context <| StateRefT State IO

public structure SandboxArgs where
  cmd : String
  args : Array String
  envPass : Array String
  envOverride : Array (String × Option String) := #[]
  /-- Paths the run can read even where they lie under the hidden home directories. -/
  readablePaths : Array System.FilePath
  writablePaths : Array System.FilePath
  /-- Paths inside `writablePaths` that stay read-only. -/
  protectedPaths : Array System.FilePath := #[]
  /--
  Paths that get masked with a tmpfs so they exist but do not have the same content as the host
  system. Seatbelt has no tmpfs and denies reading them instead.
  -/
  tmpfsPaths : Array System.FilePath
  /-- Whether the child gets a network at all. -/
  network : Bool := false
  /--
  Different working directory for the sandboxed process to operate in.
  -/
  cwd : Option System.FilePath := none

@[inline]
def getExternalKernels : M (Std.TreeMap String ExternalKernel) := do return (← read).externalKernels

@[inline]
def getTheoremNames : M (Array Lean.Name) := do return (← read).theoremNames

@[inline]
def getDefinitionNames : M (Array Lean.Name) := do return (← read).definitionNames

@[inline]
def getProjectDir : M System.FilePath := do return (← read).projectDir

@[inline]
def getLeanPrefix : M System.FilePath := do return (← read).leanPrefix

@[inline]
def getLakeHome : M System.FilePath := do return (← read).lakeHome

@[inline]
def getChallengeModule : M (Option Lean.Name) := do return (← read).challengeModule

@[inline]
def getSolutionModule : M Lean.Name := do return (← read).solutionModule

@[inline]
def getLegalAxioms : M (Array Lean.Name) := do return (← read).legalAxioms

def progress (msg : String) : M Unit := do
  unless (← read).json do
    IO.println msg

/-- Adds `output` to what the step running now has output so far. -/
def appendOutput (output : Output) : M Unit :=
  modify fun s => { s with output? := some <| s.output?.elim output (· ++ output) }

/-- Passes on the standard error of a child whose standard out the run consumes itself. -/
def passStderr (stderr : String) : M Unit := do
  if (← read).json then
    appendOutput (.proc "" stderr)
  else
    IO.eprint stderr

def recordAll (steps : Array Step) (judgement : StepJudgement) (msg := "") : M Unit :=
  modify fun s =>
    let report := { judgement, output := s.output?.getD (.str msg) }
    { steps := steps.foldl (·.insert · report) s.steps, output? := none }

def record (step : Step) (judgement : StepJudgement) (msg := "") : M Unit :=
  recordAll #[step] judgement msg

/--
Runs `x` as `step`, which fails if `x` throws. Steps do not nest: what `x` outputs goes to the first
step that records, so `x` must not run later steps.
-/
def step (s : Step) (x : M α) : M α := do
  try
    let a ← x
    record s .success
    return a
  catch e =>
    record s .failure e.toString
    throw e

/-- Resolves `exe` to an absolute path via `PATH`, or `none` if it is not there. -/
public def whichExe (exe : String) : IO (Option System.FilePath) := do
  let out ←
    try IO.Process.output { cmd := "which", args := #[exe] }
    catch _ => return none
  if out.exitCode != 0 then
    return none
  let path := out.stdout.trimAscii.toString
  return if path.isEmpty then none else some (path : System.FilePath)

def missingSandboxError (cmd exe : String) : String :=
s!"`lake {cmd}` needs `{exe}` to sandbox the code it checks, and it was not found.

  Install `bubblewrap` from your distribution and put `bwrap` on PATH, or set
  COMPARATOR_BWRAP to its full path. It needs either unprivileged user
  namespaces or a `bwrap` installed setuid root, which is how distributions
  that disable them ship it."

/--
Keeps a `lake` child from sandboxing itself again: the commands here decide how their children are
contained, and a sandbox cannot be nested inside another.
-/
public def noSandboxEnvVar : String := "LAKE_INADVISABLY_NO_SANDBOX"

/-- The environment the sandboxed child runs with; `envOverride` wins over `envPass`. -/
def sandboxEnv (spawnArgs : SandboxArgs) : IO (Array (String × String)) := do
  let mut env := #[(noSandboxEnvVar, "1")]
  for name in spawnArgs.envPass do
    if let some value ← IO.getEnv name then
      env := env.push (name, value)
  for (name, value?) in spawnArgs.envOverride do
    env := env.filter (·.1 != name)
    if let some value := value? then
      env := env.push (name, value)
  return env

/--
Builds the `bwrap` command line.

`/` is bound read-only and the home directories are then covered with a `tmpfs`, so the code being
judged is built against the system it expects while none of the invoking user's files are readable.
Mounts apply in order, so the `readablePaths` mounted after those covers stay visible.
Only the paths in `writablePaths` are writable, and the network is a namespace rather than a filter:
a run either has one or has none at all.
-/
def buildBwrapArgs (spawnArgs : SandboxArgs) (env : Array (String × String))
    (projectDir : System.FilePath) : Array String :=
  let args := #[
    "--ro-bind", "/", "/",
    "--tmpfs", "/home",
    "--tmpfs", "/root",
    "--tmpfs", "/run/user",
    "--tmpfs", "/tmp",
    "--dir", "/tmp/home",
    "--dev", "/dev",
    "--proc", "/proc",
    "--clearenv"
  ]
  let args := spawnArgs.tmpfsPaths.foldl (init := args)
    (fun acc path => acc ++ #["--tmpfs", path.toString])
  let args := spawnArgs.readablePaths.foldl (init := args)
    (fun acc path => acc ++ #["--ro-bind", path.toString, path.toString])
  let args := spawnArgs.writablePaths.foldl (init := args)
    (fun acc path => acc ++ #["--bind", path.toString, path.toString])
  let args := spawnArgs.protectedPaths.foldl (init := args)
    (fun acc path => acc ++ #["--ro-bind", path.toString, path.toString])
  let args := env.foldl (init := args) (fun acc (name, value) => acc ++ #["--setenv", name, value])
  -- Set last, so it wins over an inherited one: the invoking user's `HOME` is no longer there to
  -- point at, and `git` and Lake's caches want somewhere writable. This one goes with the run.
  let args := args ++ #[
    "--setenv", "HOME", "/tmp/home",
    "--unshare-all",
    "--die-with-parent",
    "--cap-drop", "ALL",
    "--new-session"
  ]
  let args := if spawnArgs.network then args ++ #["--share-net"] else args
  let args :=
    if let some cwd := spawnArgs.cwd then
      args ++ #["--chdir", cwd.toString]
    else
      args ++ #["--chdir", projectDir.toString]
  args ++ #["--", spawnArgs.cmd] ++ spawnArgs.args

/-- `sandbox-exec`, which runs a command under a Seatbelt profile. It is part of macOS. -/
public def seatbeltExe : System.FilePath := "/usr/bin/sandbox-exec"

/--
The directories that the Seatbelt profile makes unreadable: the home directories, other volumes and
the temporary directories. They correspond to the `tmpfs` covers of `buildBwrapArgs`.
-/
def seatbeltHiddenPaths : Array System.FilePath :=
  #["/Users", "/Volumes", "/private/var/root", "/private/tmp", "/private/var/folders"]

/-- The proper ancestors of `path`, except for the root directory. -/
partial def properAncestors (path : System.FilePath) : Array System.FilePath :=
  match path.parent with
  | some parent => if parent.parent.isSome then (properAncestors parent).push parent else #[]
  | none => #[]

/--
The fixed part of the Seatbelt profile.

It sets up a basic sandbox that limits the process to:
- spawning child processes
- reading and executing everything except /dev. Certain basic /dev subsystems like /dev/null may
  still be accessed
- other basic system functionalities like common `sysctl`s etc.

Most notably it:
- completely blocks write access except for /dev/null
- doesn't allow network access
-/
def seatbeltBaseProfile : String := r#"(version 1)
; block everything by default
(deny default)
; allow spawning child processes
(allow process-fork)
; allow sending signals within the sandbox
(allow signal (target same-sandbox))
 ; allow requesting process information within the sandbox
(allow process-info* (target same-sandbox))
 ; allow IPC via POSIX semaphores
(allow ipc-posix-sem)
; macOS standard library queries opendirectoryd at startup
(allow mach-lookup (global-name "com.apple.system.opendirectoryd.libinfo"))
; allow access to harmless sysctl parameters, based on what Chromium allows
(allow sysctl-read
  (sysctl-name "hw.activecpu")
  (sysctl-name "hw.busfrequency_compat")
  (sysctl-name "hw.byteorder")
  (sysctl-name "hw.cacheconfig")
  (sysctl-name "hw.cachelinesize_compat")
  (sysctl-name "hw.cpufamily")
  (sysctl-name "hw.cpufrequency")
  (sysctl-name "hw.cpufrequency_compat")
  (sysctl-name "hw.cputype")
  (sysctl-name "hw.l1dcachesize_compat")
  (sysctl-name "hw.l1icachesize_compat")
  (sysctl-name "hw.l2cachesize_compat")
  (sysctl-name "hw.l3cachesize_compat")
  (sysctl-name "hw.logicalcpu")
  (sysctl-name "hw.logicalcpu_max")
  (sysctl-name "hw.machine")
  (sysctl-name "hw.memsize")
  (sysctl-name "hw.model")
  (sysctl-name "hw.ncpu")
  (sysctl-name "hw.nperflevels")
  (sysctl-name "hw.packages")
  (sysctl-name "hw.pagesize")
  (sysctl-name "hw.pagesize_compat")
  (sysctl-name "hw.physicalcpu")
  (sysctl-name "hw.physicalcpu_max")
  (sysctl-name "hw.tbfrequency_compat")
  (sysctl-name "hw.vectorunit")
  (sysctl-name "kern.argmax")
  (sysctl-name "kern.hostname")
  (sysctl-name "kern.maxfiles")
  (sysctl-name "kern.maxfilesperproc")
  (sysctl-name "kern.maxproc")
  (sysctl-name "kern.ngroups")
  (sysctl-name "kern.osproductversion")
  (sysctl-name "kern.osrelease")
  (sysctl-name "kern.ostype")
  (sysctl-name "kern.osvariant_status")
  (sysctl-name "kern.osversion")
  (sysctl-name "kern.secure_kernel")
  (sysctl-name "kern.usrstack64")
  (sysctl-name "kern.version")
  (sysctl-name "sysctl.proc_cputype")
  (sysctl-name "vm.loadavg")
  (sysctl-name-prefix "hw.optional.")
  (sysctl-name-prefix "hw.perflevel")
  (sysctl-name-prefix "kern.proc.pgrp.")
  (sysctl-name-prefix "kern.proc.pid.")
  (sysctl-name-prefix "machdep.cpu."))
; any file may be read, executed or used as a dylib
(allow process-exec* file-read* file-map-executable)
; /dev and children may not be read or used as a dylib
(deny process-exec* file-read* file-map-executable (subpath "/dev"))
; basic /dev subsystems may be read
(allow file-read*
  (literal "/dev/null")
  (literal "/dev/zero")
  (literal "/dev/random")
  (literal "/dev/urandom"))
; allow `stat` on `/dev` (not its subdirs)
(allow file-read-metadata (literal "/dev"))
; allow writing to /dev/null
(allow file-write-data (literal "/dev/null"))
"#

/--
The part of the Seatbelt profile that gives access to the network, including the system services
that resolve names and check certificates.
-/
def seatbeltNetworkProfile : String := r#"(allow network*)
; allow creating kernel control sockets, relevant for Apple's networking library internals
(allow system-socket (require-all (socket-domain AF_SYSTEM) (socket-protocol 2)))
; allow network/routing related sysctls
(allow sysctl-read (sysctl-name-prefix "net.routetable."))
; allow communication with basic network related daemons
(allow mach-lookup
  (global-name "com.apple.SystemConfiguration.DNSConfiguration")
  (global-name "com.apple.SystemConfiguration.configd")
  (global-name "com.apple.trustd.agent")
  (global-name "com.apple.ocspd"))
"#

/--
Builds the `sandbox-exec` command line.

The profile denies everything by default and then allows the same accesses as `buildBwrapArgs`:
all files are readable except for `seatbeltHiddenPaths` and `tmpfsPaths`, on top of which
`readablePaths` are readable again, only `writablePaths` are writable, and the network is all or
nothing. As there is no fresh `/tmp`, `scratchDir` is writable in its place.

Seatbelt matches paths after resolving symbolic links, so all paths have to be canonical. They are
passed as parameters so that they cannot inject rules into the profile.
-/
def buildSeatbeltArgs (spawnArgs : SandboxArgs) (scratchDir : System.FilePath) : Array String :=
  let (profile, params) := mkProfile.run #[]
  #["-p", profile] ++ params ++ #["--", spawnArgs.cmd] ++ spawnArgs.args
where
  param (path : System.FilePath) : StateM (Array String) String :=
    modifyGet fun params =>
      (s!"(param \"P{params.size}\")", params.push s!"-DP{params.size}={path}")

  /-- A rule for `paths`; none if there are no paths, because a rule without a filter is total. -/
  rule (action filter : String) (paths : Array System.FilePath) : StateM (Array String) String := do
    if paths.isEmpty then
      return ""
    let filters ← paths.mapM fun path => return s!"({filter} {← param path})"
    return s!"({action} {" ".intercalate filters.toList})\n"

  mkProfile : StateM (Array String) String := do
    let writable := spawnArgs.writablePaths.push scratchDir
    let readable := spawnArgs.readablePaths ++ writable
    let hidden := seatbeltHiddenPaths ++ spawnArgs.tmpfsPaths
    -- The data volume also shows the hidden directories under its own mount point.
    let hidden := hidden ++ hidden.map fun path => ⟨"/System/Volumes/Data" ++ path.toString⟩
    -- Looking up a path needs the metadata of the directories on the way, hidden or not.
    let traversed := (readable ++ spawnArgs.cwd.toArray).flatMap properAncestors ++ spawnArgs.cwd.toArray
    -- Later rules take precedence over earlier ones.
    let mut profile := seatbeltBaseProfile
    profile := profile ++ (← rule "deny process-exec* file-read* file-map-executable" "subpath" hidden)
    profile := profile ++ (← rule "allow file-read-metadata" "literal" traversed)
    profile := profile ++ (← rule "allow process-exec* file-read* file-map-executable" "subpath" readable)
    profile := profile ++ (← rule "allow file-write*" "subpath" writable)
    profile := profile ++ (← rule "deny file-write*" "subpath" spawnArgs.protectedPaths)
    if spawnArgs.network then
      profile := profile ++ seatbeltNetworkProfile
    return profile

/--
Runs `k` on the invocation that puts `spawnArgs` under `sandbox`, with `envBin` as the `env`
executable. The invocation is only good for the duration of `k`.
-/
public def withSandboxInvocation [Monad m] [MonadLiftT IO m] [MonadFinally m]
    (sandbox : SandboxLocation) (envBin : String) (projectDir : System.FilePath)
    (spawnArgs : SandboxArgs) (k : IO.Process.SpawnArgs → m α) : m α := do
  checkRoot
  match sandbox with
  | .noSandbox =>
    k {
      cmd := spawnArgs.cmd,
      args := spawnArgs.args,
      cwd := spawnArgs.cwd.getD projectDir
      env := spawnArgs.envOverride.push (noSandboxEnvVar, some "1")
    }
  | .bwrap whichSandbox =>
    k {
      cmd := envBin
      args := #["-i", whichSandbox] ++ buildBwrapArgs spawnArgs (← sandboxEnv spawnArgs) projectDir
      cwd := projectDir
    }
  | .seatbelt whichSandbox =>
    let scratchDir ← IO.FS.realPath (← IO.FS.createTempDir)
    let invocation (spawnArgs : SandboxArgs) : IO IO.Process.SpawnArgs := do
      let env := (← sandboxEnv spawnArgs).map fun (name, value) => s!"{name}={value}"
      return {
        cmd := envBin
        args := #["-i"] ++ env ++ #[whichSandbox] ++ buildSeatbeltArgs spawnArgs scratchDir
        cwd := spawnArgs.cwd
      }
    try
      -- The invoking user's `HOME` and temporary directory are hidden, and `git` and Lake's caches
      -- want somewhere writable. These go with the run.
      let home := scratchDir / "home"
      let tmp := scratchDir / "tmp"
      IO.FS.createDir home
      IO.FS.createDir tmp
      let canonical (path : System.FilePath) : IO System.FilePath := do
        if path.isAbsolute && (← path.pathExists) then IO.FS.realPath path else pure path
      k <| ← show IO IO.Process.SpawnArgs from do
        invocation { spawnArgs with
          cmd := (← canonical spawnArgs.cmd).toString
          envOverride := spawnArgs.envOverride ++
            #[("HOME", some home.toString), ("TMPDIR", some tmp.toString)]
          readablePaths := ← spawnArgs.readablePaths.mapM canonical
          writablePaths := ← spawnArgs.writablePaths.mapM canonical
          protectedPaths := ← spawnArgs.protectedPaths.mapM canonical
          tmpfsPaths := ← spawnArgs.tmpfsPaths.mapM canonical
          cwd := some (← canonical (spawnArgs.cwd.getD projectDir))
        }
    finally
      -- Processes of the run can outlive it and swap in links during the removal, so the removal
      -- runs under the same sandbox and cannot delete anything that they could not delete.
      let remove ← invocation {
        cmd := "/bin/rm", args := #["-rf", scratchDir.toString], envPass := #[]
        readablePaths := #[], writablePaths := #[], tmpfsPaths := #[]
      }
      discard <| show IO _ from (IO.Process.output remove).toBaseIO
where
  checkRoot : IO Unit := do
    let info ← Std.Internal.UV.System.osGetPasswd
    if info.uid matches some 0 then
      throw <| .userError "Comparator does not support running as root."

/-- Runs `k` on the invocation that puts `spawnArgs` under the sandbox of this run. -/
def withSandboxSpawnArgs (spawnArgs : SandboxArgs) (k : IO.Process.SpawnArgs → M α) : M α := do
  withSandboxInvocation (← read).whichSandbox (← read).whichEnvBin.toString (← getProjectDir)
    spawnArgs k

open IO.Process in
partial def runSandBoxedWithStdoutTo (handle : IO.FS.Handle) (spawnArgs : SandboxArgs) : M Unit := do
  let (stderr, exitCode) ← withSandboxSpawnArgs spawnArgs (pipedOutput ·)
  passStderr stderr
  if exitCode != 0 then
    throw <| .userError s!"Child exited with {exitCode}"
where
  pipedOutput (args : SpawnArgs) : IO (String × UInt32) := do
    let child ← spawn { args with stdout := .piped, stderr := .piped, stdin := .null }
    let stdout ← IO.asTask (prio := .dedicated) do
      let rec loop : IO Unit := do
        let buf ← child.stdout.read 4096
        if buf.isEmpty then
          handle.flush
          return ()
        else
          handle.write buf
          loop
      loop
    let stderr ← child.stderr.readToEnd
    let exitCode ← child.wait
    discard <| IO.ofExcept stdout.get
    return (stderr, exitCode)

def runSandBoxedWithStdout (spawnArgs : SandboxArgs) : M String := do
  let { stdout, stderr, exitCode } ← withSandboxSpawnArgs spawnArgs (IO.Process.output ·)
  passStderr stderr
  if exitCode != 0 then
    throw <| .userError s!"Child exited with {exitCode}"
  return stdout

/--
Runs `spawnArgs` sandboxed, recording the output either to stdout or into JSON, returning the exit
code.
-/
def runSandBoxedExitCode (spawnArgs : SandboxArgs) : M UInt32 :=
  withSandboxSpawnArgs spawnArgs fun args => do
  if (← read).json then
    let { stdout, stderr, exitCode } ← IO.Process.output args
    appendOutput (.proc stdout stderr)
    return exitCode
  else
    let proc ← IO.Process.spawn args
    proc.wait

def runSandBoxed (spawnArgs : SandboxArgs) : M Unit := do
  let ret ← runSandBoxedExitCode spawnArgs
  if ret != 0 then
    throw <| .userError s!"Child exited with {ret}"

/--
Materializes the project's dependencies into `.lake` and reports the environment the workspace
defines, as `(LEAN_PATH, PATH)`.

Resolution elaborates the project's configuration, which is code, so it must not run outside the
sandbox; this is also the only step permitted to reach the network. `lake env` resolves and reports
in one invocation, so the export step can run the exporter directly against the search path
recorded here.
-/
def safeResolveWorkspace : M (String × String) := step .resolveDependencies do
  progress "Resolving dependencies"
  let projectDir ← getProjectDir
  let dotLakeDir := projectDir / ".lake"

  if !(← System.FilePath.pathExists dotLakeDir) then
    IO.FS.createDir dotLakeDir

  let whichLake := (← read).whichLake
  let out ← runSandBoxedWithStdout {
    cmd := whichLake.toString,
    args := #["env"],
    envPass := #["PATH", "LEAN_ABORT_ON_PANIC"]
    envOverride := #[("LEAN_ABORT_ON_PANIC", some "1")]
    readablePaths := #[projectDir, ← getLeanPrefix, ← getLakeHome]
    writablePaths := #[dotLakeDir]
    tmpfsPaths := #[]
    -- Fetching git dependencies is the one thing here that has to reach out.
    network := true
  }

  let mut leanPath := ""
  let mut binPath := ""
  for line in out.split '\n' |>.toStringList do
    if let some rest := line.dropPrefix? "LEAN_PATH=" then
      leanPath := rest.toString
    else if let some rest := line.dropPrefix? "PATH=" then
      binPath := rest.toString
  if leanPath.isEmpty || binPath.isEmpty then
    throw <| .userError "`lake env` did not report the project's search path"
  return (leanPath, binPath)

/--
Materializes the project's dependencies into `.lake`.

Resolution elaborates the project's configuration, which is code, so it runs in the sandbox; it is
also the only step permitted to reach the network. Nothing has to come back: the process that
exports loads the workspace itself and so already knows the search path.
-/
def safeResolveDeps : M Unit := step .resolveDependencies do
  progress "Resolving dependencies"
  let projectDir ← getProjectDir
  let dotLakeDir := projectDir / ".lake"
  if !(← System.FilePath.pathExists dotLakeDir) then
    IO.FS.createDir dotLakeDir
  runSandBoxed {
    cmd := (← read).whichLake.toString,
    args := #["resolve-deps"],
    envPass := #["PATH", "HOME", "LEAN_ABORT_ON_PANIC"]
    envOverride := #[("LEAN_ABORT_ON_PANIC", some "1")]
    readablePaths := #[projectDir, ← getLeanPrefix, ← getLakeHome]
    writablePaths := #[dotLakeDir]
    tmpfsPaths := #[]
    -- Fetching git dependencies is the one thing here that has to reach out.
    network := true
  }

/-- Directories with state of the host system that a build does not need. -/
public def forbiddenPaths : IO (Array System.FilePath) := do
  -- On macOS, `/var` also contains files that `sh` and time zone lookups need.
  if System.Platform.isOSX then
    return #["/private/var/run", "/private/var/log"]
  else if System.Platform.isLinux then
    return #["/run", "/var"]
  else
    throw <| .userError "Unsupported operating system for sandboxing"

/--
Builds and exports the project in one sandboxed `lake` process, and returns the export.

`LAKE_CHECK_EXPORT` puts that process into the half of `lake check` that runs inside the sandbox,
so the modules to check never cross a process boundary: it resolves them, builds them and dumps the
export itself, writing the export to stdout and everything else to stderr.
-/
def withSafeCheckExport (f : System.FilePath → M α) : M α := do
  if let some checkPath := (← read).moduleStore[ModuleKind.check]? then
    f checkPath
  else
    progress "Building and exporting"
    let projectDir ← getProjectDir
    IO.FS.withTempFile fun handle path => do
      step (.buildModule .check) <| runSandBoxedWithStdoutTo handle {
        cmd := (← read).whichLake.toString,
        args := #["check"],
        envPass := #["PATH", "HOME", "LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"]
        envOverride := #[("LEAN_ABORT_ON_PANIC", some "1"), ("LAKE_CHECK_EXPORT", some "1")]
        readablePaths := #[projectDir, ← getLeanPrefix, ← getLakeHome]
        writablePaths := #[projectDir / ".lake"]
        tmpfsPaths := ← forbiddenPaths
      }
      f path

def safeLakeBuild (kind : ModuleKind) (targets : Array Lean.Name) :
    M Unit := step (.buildModule kind) do
  let targetArgs := targets.map (·.toString)
  let targetList := " ".intercalate targetArgs.toList
  progress s!"Building {targetList}"
  let projectDir ← getProjectDir
  let dotLakeDir := projectDir / ".lake"

  if !(← System.FilePath.pathExists dotLakeDir) then
    IO.FS.createDir dotLakeDir

  let whichLake := (← read).whichLake
  runSandBoxed {
    cmd := whichLake.toString,
    args := #["build"] ++ targetArgs,
    envPass := #["PATH", "LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"]
    envOverride := #[("LEAN_ABORT_ON_PANIC", some "1")]
    readablePaths := #[projectDir, ← getLeanPrefix, ← getLakeHome]
    writablePaths := #[dotLakeDir]
    tmpfsPaths := ← forbiddenPaths
  }

/-- Runs the bundled exporter in the sandbox, with the grants every export needs. -/
def withRunExporter (kind : ModuleKind) (args : Array String) (f : System.FilePath → M α) :
    M α := do
  let projectDir ← getProjectDir
  let whichLean4Export := (← read).whichLean4Export
  IO.FS.withTempFile fun exportHandle exportPath => do
    step (.exportModule kind) <| runSandBoxedWithStdoutTo exportHandle {
      cmd := whichLean4Export.toString
      args
      envPass := #["PATH", "LEAN_PATH", "LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"]
      envOverride := #[("LEAN_ABORT_ON_PANIC", some "1"), ("LEAN_PATH", some (← read).leanPath),
        ("PATH", some (← read).binPath)]
      readablePaths := #[projectDir, projectDir / ".lake", ← getLeanPrefix, whichLean4Export]
      writablePaths := #[]
      tmpfsPaths := ← forbiddenPaths
    }
    f exportPath

def withSafeExport (kind : ModuleKind) (module : Lean.Name) (decls : Array Lean.Name)
    (f : System.FilePath → M α) : M α := do
  progress s!"Exporting {decls} from {module}"
  withRunExporter kind (#[module.toString, "--"] ++ decls.map (·.toString)) f

def withSafeBuildAndExport (kind : ModuleKind) (module : Lean.Name) (decls : Array Lean.Name) (f : System.FilePath → M α) :
    M α := do
  if let some modulePath := (← read).moduleStore[kind]? then
    f modulePath
  else
    safeLakeBuild kind #[module]
    withSafeExport kind module decls f

def runExternalKernel (kernelName : String) (kernel : ExternalKernel)
    (solutionPath : System.FilePath) (challengePath? : Option System.FilePath := none) :
    M (Option String) := do
  let challengePath? := if kernel.comparer then challengePath? else none
  let kernelCommand := kernel.command
  let (steps, rejected, accepted) :=
    if challengePath?.isSome then
      (#[.compareStatements kernelName, .kernel kernelName], "the solution or its statements",
        "the solution and its statements")
    else
      (#[.kernel kernelName], "the solution", "the solution")
  progress s!"Running {kernelName} kernel on {accepted}"
  -- just always put out a nanoda-like config file for now
  IO.FS.withTempFile fun configHandle configPath => do
    let legalAxioms ← getLegalAxioms
    configHandle.putStr <| Lean.Json.compress <| Lean.Json.mkObj [
      ("use_stdin", false),
      ("export_file_path", solutionPath.toString),
      ("permitted_axioms", .arr <| legalAxioms.map (.str ∘ Lean.Name.toString)),
      ("unpermitted_axiom_hard_error", false),
      ("num_threads", 4),
      ("nat_extension", true),
      ("string_extension", true),
    ]
    configHandle.flush

    let mut kernelArgs := kernelCommand[1...*].toArray
    if let some challengePath := challengePath? then
      kernelArgs := kernelArgs ++ #[challengePath.toString, solutionPath.toString]
    else if isNanodaKernel kernelName then
      kernelArgs := kernelArgs.push configPath.toString
    else
      kernelArgs := kernelArgs.push solutionPath.toString

    -- Resolved rather than left to `PATH`: an external kernel installed under the home directory
    -- the sandbox hides has to be made readable again, which needs its path.
    let kernelExe := (← whichExe kernelCommand[0]!).getD kernelCommand[0]!
    let spawnArgs := {
      cmd := kernelExe.toString,
      args := kernelArgs,
      envPass := #["LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"],
      envOverride := #[("LEAN_ABORT_ON_PANIC", some "1")]
      readablePaths := #[configPath, solutionPath, kernelExe, ← getLeanPrefix] ++ challengePath?.toArray
      writablePaths := #[]
      tmpfsPaths := ← forbiddenPaths
      cwd := some (← Std.Internal.UV.System.osTmpdir)
    }
    try
      let ret ← runSandBoxedExitCode spawnArgs
      if ret != 0 then
        progress s!"{kernelName} kernel rejected {rejected}"
        let msg := s!"{kernelName} exited with {ret}"
        recordAll steps .failure msg
        return some msg
      else
        progress s!"{kernelName} kernel accepts {accepted}"
        recordAll steps .success
        return none
    catch e => do
      progress s!"Error while interacting with {kernelName} kernel"
      let msg := s!"Error while interacting with {kernelName} kernel: {e.toString}"
      recordAll steps .failure msg
      return some msg
where
  isNanodaKernel (kernelName : String) : Bool :=
    -- TODO: get rid of this heuristic
    kernelName.contains "noda"

def builtinKernelName : String := "Lean default"

def runBuiltinKernel (solutionPath : System.FilePath) : M (Option String) := do
  let cmd := #[(← read).whichLeanChecker.toString, "--silent", "--from-export"]
  runExternalKernel builtinKernelName { command := cmd } solutionPath

def runKernels (exportPath : System.FilePath) (challengePath? : Option System.FilePath := none) :
    M Unit := do
  /-
  The allocator may still be holding on to the pages from the comparison procedure that just
  happened. As we are about to wait for a bunch of external processes for a while we encourage it to
  return those pages to the OS.
  -/
  Runtime.releaseFreeMemory
  let mut result := none
  for (kernelName, kernel) in ← getExternalKernels do
    result := result <|> (← runExternalKernel kernelName kernel exportPath challengePath?)
  for (kernelName, kernel) in (← read).bundledKernels do
    result := result <|> (← runExternalKernel kernelName kernel exportPath challengePath?)
  result := result <|> (← runBuiltinKernel exportPath)
  if let some error := result then
    throw <| IO.userError error

def primitiveTargets : M (Array Lean.Name) := do
  -- The challenge needs to have all the built-in constants of the kernel, as the
  -- kernel makes no guarantees when fed other definitions here.
  -- List from `git grep new_persistent_expr_const src/kernel/`
  return #[
    -- ``Nat.zero,
    -- ``Nat.succ,
    ``Nat.add,
    ``Nat.sub,
    ``Nat.mul,
    ``Nat.pow,
    ``Nat.gcd,
    ``Nat.div,
    ``Nat.mod,
    ``Nat.beq,
    ``Nat.ble,
    ``Nat.land,
    ``Nat.lor,
    ``Nat.xor,
    ``Nat.shiftLeft,
    ``Nat.shiftRight,
    ``String.ofList,
    ``Char.ofNat,
    ``List,
    ``eagerReduce,
    ``Nat,
    ``String,
    set_option linter.deprecated false in ``String.mk,
    ``Char,
    ``optParam,
    ``autoParam,
    ``semiOutParam,
    ``outParam,
    -- byte array literals, and the first field of string and byte array literals
    ``ByteArray,
    ``ByteArray.size,
    ``ByteArray.getAsNat!,
    ``UInt8,
    ``UInt8.ofNat,
    ``Array,
    ``Array.mk
  ]

def builtinTargets : M (Array Lean.Name) := do
  let mut additional := #[]
  if (← getLegalAxioms).contains ``Quot.sound then
    additional := additional ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
  return additional

def builtinComparerName : String := "comparator"

def verifyMatch (challengeExportPath : System.FilePath) (solutionExportPath : System.FilePath) :
    M Unit := do
  verifyCompare
  runKernels solutionExportPath challengeExportPath
where
  verifyCompare : M Unit := do
    let theoremNames ← getTheoremNames
    let definitionNames ← getDefinitionNames
    let solution ← step (.compareStatements builtinComparerName) do
      let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengeExportPath .read)
      let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionExportPath .read)
      let targets := (← getTheoremNames) ++ (← getLegalAxioms)
      IO.ofExcept <| compareAt challenge solution targets definitionNames (← primitiveTargets)
      return solution
    step .checkAxioms do
      IO.ofExcept <| checkAxioms solution theoremNames definitionNames (← getLegalAxioms)

/-- Pretty-printer options used when synthesizing a clean challenge from a solution's export:
implicit and typeclass instance arguments are omitted (`pp.instances := false`, `pp.explicit := false`)
so re-elaboration binds instances canonically in the clean imported environment rather than copying
file-local/private overrides from the solution. -/
def synthChallengePPOptions : Lean.Options :=
  Lean.Options.empty
    |>.setBool `pp.universes true
    |>.setBool `pp.numericTypes true
    |>.setBool `pp.piBinderTypes true
    |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.instances false
    |>.setBool `pp.explicit false

def formatLevelParams (lvls : List Lean.Name) : String :=
  if lvls.isEmpty then ""
  else ".{" ++ ", ".intercalate (lvls.map toString) ++ "}"

/--
Synthesizes a clean `Challenge.lean` from the solution's NDJSON export (never mapping any untrusted
`.olean` into this process), compiles it inside the sandbox using only the trusted `challengeImports`,
and exports it for comparison against the solution.
-/
def withSynthesizedChallengeExport (solutionExportPath : System.FilePath)
    (exportTargets : Array Lean.Name) (f : System.FilePath → M α) : M α := do
  let leanPrefix ← getLeanPrefix
  let ctx ← read
  let baseLeanPath :=
    if ctx.leanPath.isEmpty then
      (leanPrefix / "lib" / "lean").toString
    else
      ctx.leanPath
  let baseBinPath :=
    if ctx.binPath.isEmpty then
      (leanPrefix / "bin").toString
    else
      ctx.binPath
  IO.FS.withTempDir fun synthDir => do
    let synthModName := `_SynthChallenge
    let synthLean := synthDir / s!"{synthModName}.lean"
    let synthOlean := synthDir / s!"{synthModName}.olean"
    step (.buildModule .challenge) do
      progress "Synthesizing clean challenge from solution export"
      let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionExportPath .read)
      let emptyEnv ← Lean.mkEmptyEnvironment
      let quotTargets := [``Quot.mk, ``Quot.lift, ``Quot.ind]
      let kernelConstMap := quotTargets.foldl (init := solution.constMap) (·.erase ·)
      let kernelEnv ← emptyEnv.toKernelEnv.replay kernelConstMap
      let replayEnv := Lean.Environment.ofKernelEnv kernelEnv

      let mut src := "-- Auto-generated clean challenge for `lake comparator`.\n"
      for imp in ctx.challengeImports do
        if imp != `Init then
          src := src ++ s!"import {imp}\n"
      src := src ++ "set_option autoImplicit false\n\n"

      let coreCtx : Lean.Core.Context := {
        fileName := "<comparator_synthesized_challenge>"
        fileMap := default
        options := synthChallengePPOptions
      }
      let coreState : Lean.Core.State := { env := replayEnv }
      for thmName in ← getTheoremNames do
        let some ci := replayEnv.find? thmName
          | throw <| IO.userError s!"Theorem '{thmName}' not found in solution export"
        let .thmInfo t := ci
          | throw <| IO.userError s!"Solution constant '{thmName}' is not a theorem"
        let (fmt, _) ← (Lean.Meta.ppExpr t.type).run' {} {} |>.toIO coreCtx coreState
        let lvls := formatLevelParams t.levelParams
        src := src ++ s!"theorem _root_.{thmName}{lvls} : {fmt.pretty} := sorry\n\n"

      IO.FS.writeFile synthLean src
      if let some outPath := ctx.emitChallenge? then
        IO.FS.writeFile outPath src
        progress s!"Wrote synthesized clean challenge to {outPath}"

      let projectDir ← getProjectDir
      let dotLakeDir := projectDir / ".lake"
      let mut readable := #[projectDir, leanPrefix, ← getLakeHome]
      if ← dotLakeDir.pathExists then
        readable := readable.push dotLakeDir
      runSandBoxed {
        cmd := ctx.whichLean.toString
        args := #["-R", synthDir.toString, "-o", synthOlean.toString, synthLean.toString]
        envPass := #["PATH", "LEAN_PATH", "LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"]
        envOverride := #[
          ("LEAN_ABORT_ON_PANIC", some "1"),
          ("LEAN_PATH", some baseLeanPath),
          ("PATH", some baseBinPath)
        ]
        readablePaths := readable
        writablePaths := #[synthDir]
        tmpfsPaths := ← forbiddenPaths
      }

    let projectDir ← getProjectDir
    let dotLakeDir := projectDir / ".lake"
    let whichLean4Export := ctx.whichLean4Export
    let exportLeanPath := s!"{synthDir}{System.SearchPath.separator}{baseLeanPath}"
    let mut exportReadable := #[projectDir, synthDir, leanPrefix, whichLean4Export]
    if ← dotLakeDir.pathExists then
      exportReadable := exportReadable.push dotLakeDir
    progress s!"Exporting {exportTargets} from synthesized challenge"
    IO.FS.withTempFile fun exportHandle challengeExportPath => do
      step (.exportModule .challenge) <| runSandBoxedWithStdoutTo exportHandle {
        cmd := whichLean4Export.toString
        args := #[synthModName.toString, "--"] ++ exportTargets.map (·.toString)
        envPass := #["PATH", "LEAN_PATH", "LEAN_ABORT_ON_PANIC", "LEAN_NUM_THREADS"]
        envOverride := #[
          ("LEAN_ABORT_ON_PANIC", some "1"),
          ("LEAN_PATH", some exportLeanPath),
          ("PATH", some baseBinPath)
        ]
        readablePaths := exportReadable
        writablePaths := #[]
        tmpfsPaths := ← forbiddenPaths
      }
      f challengeExportPath

def compareIt : M Unit := do
  let exportTargets := (← builtinTargets) ++ (← getTheoremNames) ++ (← getLegalAxioms)
    ++ (← primitiveTargets) ++ (← getDefinitionNames)

  match ← getChallengeModule with
  | some challengeModule =>
    withSafeBuildAndExport .challenge challengeModule exportTargets fun challengeExportPath => do
      let solutionModule ← getSolutionModule
      withSafeBuildAndExport .solution solutionModule exportTargets fun solutionExportPath => do
        verifyMatch challengeExportPath solutionExportPath
        progress "Your solution is okay!"
  | none =>
    if let some challengeExportPath := (← read).moduleStore[ModuleKind.challenge]? then
      let solutionModule ← getSolutionModule
      withSafeBuildAndExport .solution solutionModule exportTargets fun solutionExportPath => do
        verifyMatch challengeExportPath solutionExportPath
        progress "Your solution is okay!"
    else
      let solutionModule ← getSolutionModule
      withSafeBuildAndExport .solution solutionModule exportTargets fun solutionExportPath => do
        withSynthesizedChallengeExport solutionExportPath exportTargets fun challengeExportPath => do
          verifyMatch challengeExportPath solutionExportPath
          progress "Your solution is okay!"

public structure Config where
  challenge_module? : Option String := none
  challenge_imports? : Option (Array String) := none
  solution_module : String
  theorem_names : Array String
  definition_names : Option (Array String) := none
  permitted_axioms : Array String
  enable_nanoda? : Option Bool
  external_kernels? : Option (Std.TreeMap String ExternalKernel)
  deriving Lean.FromJson, Lean.ToJson, Repr

/--
Report on a run of `lake comparator`.
-/
public structure CompareReport where
  /--
  `lake resolve-deps`.
  -/
  resolve_dependencies : StepReport
  /--
  `lake build Challenge`.
  -/
  build_challenge : StepReport
  /--
  `lean4export Challenge`.
  -/
  export_challenge : StepReport
  /--
  `lake build Solution`.
  -/
  build_solution : StepReport
  /--
  `lean4export Solution`.
  -/
  export_solution : StepReport
  /--
  The judgements of comparator and of each compare-capable kernel.
  -/
  compare_statements : Std.TreeMap String StepReport
  /--
  Check that the statements from solution do not use illegal axioms.
  -/
  check_axioms : StepReport
  /--
  For each configured kernel its judgement.
  -/
  kernel_reports : Std.TreeMap String StepReport
  /--
  The comparator config repeated for ease of use.
  -/
  config : Config
  deriving Lean.FromJson, Lean.ToJson

/--
Report of a run of `lake check`.
-/
public structure CheckReport where
  /--
  `lake resolve-deps`.
  -/
  resolve_dependencies : StepReport
  /--
  `lake build`
  -/
  build_report : StepReport
  /--
  Check that the statements do not use non-standard axioms.
  -/
  check_axioms : StepReport
  /--
  For each configured kernel its judgement on the theorems.
  -/
  kernel_reports : Std.TreeMap String StepReport
  deriving Lean.FromJson, Lean.ToJson

/-- The version of the layout of `Report`. -/
public def Report.currentVersion : StdVer := { major := 0, minor := 2, patch := 0 }

/-- What `lake comparator --json` and `lake check --json` print. -/
public structure Report (α : Type) where
  /--
  Version of the reporting format.
  -/
  version : StdVer := Report.currentVersion
  /--
  Overall problem judgement.
  -/
  judgement : Judgement
  /--
  The command specific report.
  -/
  report : α
  /--
  Whether the run was done with a sandbox.
  -/
  sandboxed : Bool
  deriving Lean.FromJson, Lean.ToJson

public abbrev LakeComparatorReport := Report CompareReport
public abbrev LakeCheckReport := Report CheckReport

/-- Every kernel the run is to check with, including those it skipped. -/
def State.kernelReports (s : State) (ctx : Context) : Std.TreeMap String StepReport :=
  let names := ctx.externalKernels.keys.toArray ++ ctx.bundledKernels.map (·.1)
    |>.push builtinKernelName
  names.foldl (init := {}) fun reports name => reports.insert name (s.get (.kernel name))

def State.comparerReports (s : State) (ctx : Context) : Std.TreeMap String StepReport :=
  let kernels := ctx.externalKernels.toArray ++ ctx.bundledKernels
  let names := kernels.filter (·.2.comparer) |>.map (·.1)
    |>.push builtinComparerName
  names.foldl (init := {}) fun reports name => reports.insert name (s.get (.compareStatements name))

def State.toCompareReport (s : State) (ctx : Context) (config : Config) : CompareReport where
  resolve_dependencies := s.get .resolveDependencies
  build_challenge := s.get <| .buildModule .challenge
  export_challenge := s.get <| .exportModule .challenge
  build_solution := s.get <| .buildModule .solution
  export_solution := s.get <| .exportModule .solution
  compare_statements := s.comparerReports ctx
  check_axioms := s.get .checkAxioms
  kernel_reports := s.kernelReports ctx
  config

def State.toCheckReport (s : State) (ctx : Context) : CheckReport where
  resolve_dependencies := s.get .resolveDependencies
  build_report := s.get <| .buildModule .check
  check_axioms := s.get .checkAxioms
  kernel_reports := s.kernelReports ctx

/--
Runs `x` as the whole of a run, and reports the verdict: in JSON mode as the report `mkReport` makes
of the run's steps, otherwise by printing any error.
-/
def runReporting [Lean.ToJson α] (ctx : Context) (mkReport : State → α) (x : M Unit) :
    IO ExitCode := do
  let run : M Bool := do
    try
      x
      return true
    catch e =>
      unless ctx.json do
        IO.eprintln s!"error: {e}"
      return false
  let (accepted, state) ← run.run ctx |>.run {}
  if ctx.json then
    let report : Report α := {
      judgement := if accepted then .accepted else .failure
      report := mkReport state
      sandboxed := !(ctx.whichSandbox matches .noSandbox)
    }
    IO.println (Lean.toJson report).pretty
  return if accepted then 0 else 1

/-- Reports a failure to even start, which is distinct from a judgment. -/
def cannotRun (msg : String) : IO ExitCode := do
  IO.eprintln s!"error: {msg}"
  return 2

/--
Reports whether the project carries the manifest that sandboxed dependency resolution needs.

Resolution writes the manifest, and the sandbox does not grant write access to the project
directory, so a project without one fails inside the sandbox with a bare `permission denied`.
-/
def checkManifest (cmd : String) (projectDir : System.FilePath) : IO (Option ExitCode) := do
  if ← (projectDir / "lake-manifest.json").pathExists then
    return none
  return some (← cannotRun s!"'{projectDir}' has no `lake-manifest.json`, and `lake {cmd}` resolves \
    dependencies inside a sandbox that cannot write to the project directory. Run `lake build` \
    there first.")

/--
The checkers release toolchains bundle besides `leanchecker`, each as a name and a kernel as for
`Context.externalKernels`. With `compare`, those that can also compare statements are comparers.
-/
def bundledKernels (lean : LeanInstall) (compare : Bool) : Array (String × ExternalKernel) :=
  let exe (name : String) := lean.binDir / name |>.addExtension System.FilePath.exeExtension |>.toString
  #[
    ("Lean paranoid", { command := #[exe "leanchecker-paranoid", "--silent", "--from-export"] }),
    -- lean4lean and nanoda: disabled until caught up with the kernel renovation
    -- ("lean4lean", { command := #[exe "lean4lean", "--import"] }),
    -- ("nanoda", { command := #[exe "nanoda_bin"] }),
    ("con-leche",
      if compare then
        { command := #[exe "con-leche", "--compare"], comparer := true }
      else
        { command := #[exe "con-leche"] }),
    ("con-ron", { command := #[exe "con-ron"] })
  ]

def resolveModuleStore (cmd : String)
    (entries : Array (String × ModuleKind × Option System.FilePath)) :
    IO (Except ExitCode (Std.HashMap ModuleKind System.FilePath)) := do
  let mut store := {}
  for (flag, kind, path?) in entries do
    let some path := path? | continue
    unless ← path.pathExists do
      return .error (← cannotRun s!"`lake {cmd} {flag}`: '{path}' does not exist")
    if ← path.isDir then
      return .error (← cannotRun s!"`lake {cmd} {flag}`: '{path}' is a directory")
    store := store.insert kind (← IO.FS.realPath path)
  return .ok store

/--
Resolves the external tools the commands need and builds the context they share, or reports why
that is not possible.
-/
def mkContext (cmd : String) (paranoid : Bool) (inadvisablyNoSandbox : Bool) (json : Bool)
    (lean : LeanInstall) (lake : LakeInstall) (projectDir : System.FilePath)
    (moduleStore : Std.HashMap ModuleKind System.FilePath) : IO (Except ExitCode Context) := do
  let whichSandbox ←
    if inadvisablyNoSandbox then
      -- The JSON report says so instead.
      unless json do
        IO.eprintln s!"WARNING: Sandbox disabled, this run is not trustworthy."
      pure .noSandbox
    else if System.Platform.isOSX then
      unless ← seatbeltExe.pathExists do
        return .error (← cannotRun
          s!"`lake {cmd}` needs `{seatbeltExe}` to sandbox the code it checks, and it was not found.")
      pure <| .seatbelt seatbeltExe.toString
    else
      if !System.Platform.isLinux then
        return .error (← cannotRun s!"`lake {cmd}` sandboxes the code it checks with `bwrap` on \
          Linux and with Seatbelt on macOS, and has no sandbox for this platform.")

      let whichSandbox := (← IO.getEnv "COMPARATOR_BWRAP").getD "bwrap"
      let some sandboxPath ← whichExe whichSandbox
        | return .error (← cannotRun (missingSandboxError cmd whichSandbox))
      pure <| .bwrap sandboxPath.toString
  -- Always the bundled exporter: the export format has to match the compiler that produced the
  -- oleans, so letting this be pointed elsewhere would reintroduce the toolchain-pinning problem.
  let whichLean4Export := lean.binDir / "leanexport" |>.addExtension System.FilePath.exeExtension
  let whichLeanChecker := lean.binDir / "leanchecker" |>.addExtension System.FilePath.exeExtension
  let some _ ← whichExe "git"
    | return .error (← cannotRun s!"`lake {cmd}` needs `git` on PATH to build inside the sandbox")
  let some envBinPath ← whichExe "env"
    | return .error (← cannotRun s!"`lake {cmd}` needs `env` on PATH to build inside the sandbox")
  let bundledKernels :=
    if paranoid then Check.bundledKernels lean (compare := cmd == "comparator") else #[]

  return .ok {
    projectDir := ← IO.FS.realPath projectDir
    challengeModule := none
    challengeImports := #[]
    emitChallenge? := none
    solutionModule := .anonymous
    theoremNames := #[]
    definitionNames := #[]
    legalAxioms := #[]
    leanPrefix := lean.sysroot
    leanPath := ""
    binPath := ""
    whichSandbox := whichSandbox
    whichLake := lake.lake
    whichLean := lean.lean
    lakeHome := lake.home
    whichLean4Export
    whichLeanChecker
    whichEnvBin := envBinPath
    externalKernels := {}
    bundledKernels
    moduleStore
    json
  }

/-- Resolves the external kernels a configuration asks for. -/
def resolveExternalKernels (cfg : Config) : IO (Except ExitCode (Std.TreeMap String ExternalKernel)) := do
  let mut externalKernels := cfg.external_kernels?.getD {}
  if cfg.enable_nanoda?.getD false && !externalKernels.isEmpty then
    return .error (← cannotRun "cannot use `enable_nanoda` and `external_kernels` at the same \
      time; register nanoda in the list instead")
  for (kernelName, kernel) in externalKernels do
    if kernel.command.isEmpty then
      return .error (← cannotRun s!"`{kernelName}` has an empty command")
  if cfg.enable_nanoda?.getD false then
    externalKernels := externalKernels.insert "nanoda" { command := #["nanoda_bin"] }
  for (kernelName, kernel) in externalKernels do
    if (← whichExe kernel.command[0]!).isNone then
      return .error (← cannotRun s!"`{kernelName}` kernel `{kernel.command[0]!}` was not found")
  return .ok externalKernels

def standardAxioms : Array Lean.Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/-- Reports the axioms the checked modules rest on, and rejects any beyond `standardAxioms`. -/
def checkUsedAxioms (exported : LeanExport.ExportedEnv) : M Unit := step .checkAxioms do
  let used := usedAxioms exported
  let msg :=
    if used.isEmpty then
      "Uses no axioms"
    else
      s!"Uses axioms: {", ".intercalate (used.toList.map (·.1.toString))}"
  progress msg
  let illegal := used.filter fun (ax, _) => !standardAxioms.contains ax
  unless illegal.isEmpty do
    throw <| .userError <| "\n".intercalate <| illegal.toList.map fun (ax, ref) =>
      s!"Axiom '{ax}' is not permitted; it is used by '{ref}'"
  appendOutput (.str msg)

/-- Checks a set of module roots at once against the kernel with no challenge to compare it to. -/
def checkProject : M Unit := do
  unless (← read).moduleStore.contains .check do
    safeResolveDeps
  withSafeCheckExport fun exportPath => do
    checkUsedAxioms (← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk exportPath .read))
    runKernels exportPath

/--
Runs `lake comparator`: builds and exports the challenge and the solution in a sandbox, then judges
the solution against the challenge.
-/
public def runComparator (configFile? : Option System.FilePath)
    (challengeFromExport? solutionFromExport? emitChallenge? : Option System.FilePath)
    (paranoid : Bool) (inadvisablyNoSandbox : Bool) (json : Bool) (lean : LeanInstall)
    (lake : LakeInstall) (projectDir : System.FilePath) : IO ExitCode := do
  let resolved ← resolveModuleStore "comparator" #[
      ("--challenge-from-export", .challenge, challengeFromExport?),
      ("--solution-from-export", .solution, solutionFromExport?)
    ]
  let moduleStore ←
    match resolved with
    | .error rc => return rc
    | .ok store => pure store
  let base ←
    match ← mkContext "comparator" paranoid inadvisablyNoSandbox json lean lake projectDir
      moduleStore with
    | .error rc => return rc
    | .ok ctx => pure ctx

  let configFile := configFile?.getD "comparator.json"
  let contents ←
    try IO.FS.readFile configFile
    catch e => return ← cannotRun s!"could not read the configuration: {e}"
  let cfg ←
    match Lean.Json.parse contents >>= Lean.fromJson? (α := Config) with
    | .error e => return ← cannotRun s!"malformed configuration in '{configFile}': {e}"
    | .ok cfg => pure cfg

  let theoremNames := cfg.theorem_names.map String.toName
  let definitionNames := cfg.definition_names.getD #[] |>.map String.toName
  let challengeModule := cfg.challenge_module?.map String.toName
  let challengeImports := cfg.challenge_imports?.getD #[] |>.map String.toName
  let synthesizingChallenge := challengeModule.isNone && !moduleStore.contains .challenge
  if theoremNames.isEmpty && definitionNames.isEmpty then
    return ← cannotRun "nothing to check: the configuration names no theorems or definitions"
  if synthesizingChallenge && !definitionNames.isEmpty then
    return ← cannotRun "cannot synthesize a challenge when `definition_names` is non-empty; provide `challenge_module` instead"
  let externalKernels ←
    match ← resolveExternalKernels cfg with
    | .error rc => return rc
    | .ok ks => pure ks
  let ownKernels := base.bundledKernels.map (·.1) |>.push builtinKernelName
  if let some name := ownKernels.find? externalKernels.contains then
    return ← cannotRun s!"the external kernel `{name}` has the name of a kernel Lake runs itself"
  if externalKernels.contains builtinComparerName then
    return ← cannotRun s!"the external kernel `{builtinComparerName}` has the name of Lake's own \
      comparer"

  let needsProject :=
    if synthesizingChallenge then
      !moduleStore.contains .solution || !challengeImports.isEmpty
    else
      !(moduleStore.contains .challenge && moduleStore.contains .solution)
  if needsProject then
    if let some rc ← checkManifest "comparator" base.projectDir then
      return rc

  let ctx := { base with
    challengeModule,
    challengeImports,
    emitChallenge?,
    solutionModule := cfg.solution_module.toName,
    theoremNames,
    definitionNames,
    legalAxioms := cfg.permitted_axioms.map String.toName,
    externalKernels
  }
  runReporting ctx (·.toCompareReport ctx cfg) do
    if needsProject then
      let (leanPath, binPath) ← safeResolveWorkspace
      withReader (fun ctx => { ctx with leanPath, binPath }) compareIt
    else
      compareIt

/--
Runs `lake check`: builds and exports the project's default targets in the sandbox and checks them
with the kernel, with no challenge to compare them against.
-/
public def runCheck (fromExport? : Option System.FilePath) (paranoid : Bool)
    (inadvisablyNoSandbox : Bool) (json : Bool) (lean : LeanInstall) (lake : LakeInstall)
    (projectDir : System.FilePath) : IO ExitCode := do
  let resolved ← resolveModuleStore "check" #[("--from-export", .check, fromExport?)]
  let moduleStore ←
    match resolved with
    | .error rc => return rc
    | .ok store => pure store
  let base ←
    match ← mkContext "check" paranoid inadvisablyNoSandbox json lean lake projectDir moduleStore with
    | .error rc => return rc
    | .ok ctx => pure ctx
  unless moduleStore.contains .check do
    if let some rc ← checkManifest "check" base.projectDir then
      return rc
  -- Checkers that police axioms themselves are held to the axioms `checkUsedAxioms` permits.
  let ctx := { base with legalAxioms := standardAxioms }
  runReporting ctx (·.toCheckReport ctx) checkProject

end Lake.Check
