/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Lake.CLI.Check
public import Lake.Config.Env
import Lake.Load.Resolve
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.ToString.Macro
import Init.System.IO
import Init.System.Platform

/-!
# Running Lake commands in a sandbox

Loading a workspace elaborates its configuration files and building it runs its elaborators, so
every command that does either executes code from the project and its dependencies. On request,
such a command re-runs itself under the sandbox of `lake check`: the invoking user's files are not
readable, only `.lake` is writable, and only dependency resolution has a network.
-/

namespace Lake.Sandbox
open System (FilePath)

/-- What a sandboxed command may do beyond reading the project and writing its `.lake`. -/
public structure Policy where
  /-- The command is itself the dependency resolution, so it gets the network and the manifest. -/
  resolves : Bool := false
  /-- The command edits the project's sources. -/
  writesProject : Bool := false
  /-- The command still runs when dependency resolution fails. -/
  toleratesUnresolved : Bool := false

public structure Request where
  /-- The arguments `lake` was called with. -/
  args : Array String
  /-- The options among `args` that decide how the workspace is loaded. -/
  loadArgs : Array String
  wsDir : FilePath
  relManifestFile : FilePath
  lakeEnv : Lake.Env
  policy : Policy := {}
  /-- Further variables for the command, on top of the inherited ones. -/
  env : Array (String × String) := #[]
  /-- Whether to return what the command writes to standard out instead of passing it on. -/
  captureStdout : Bool := false

/-- Variables the sandboxed command inherits. Anything else may hold a credential. -/
def inheritedVars : Array String := #[
  "PATH", "TERM", "COLORTERM", "NO_COLOR", "LANG", "LANGUAGE", "LC_ALL", "LC_CTYPE", "TZ", "USER",
  "LOGNAME", "SHELL",
  "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "LIBRARY_PATH", "CPATH", "C_INCLUDE_PATH", "CC", "CXX",
  "SSL_CERT_FILE", "SSL_CERT_DIR", "CURL_CA_BUNDLE", "GIT_SSL_CAINFO",
  "http_proxy", "https_proxy", "no_proxy", "all_proxy",
  "HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY", "ALL_PROXY",
  "RESERVOIR_API_URL", "RESERVOIR_API_BASE_URL",
  "LEAN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_CC", "LEAN_AR", "LEAN_GITHASH",
  "LEAN_NUM_THREADS", "LEAN_ABORT_ON_PANIC", "LEAN_BACKTRACE",
  "LAKE", "LAKE_HOME", "LAKE_NO_CACHE", "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS",
  "LAKE_PKG_URL_MAP", "LAKE_OVERRIDE_LEAN", "LAKE_CACHE_SERVICE", "LAKE_CACHE_ARTIFACT_ENDPOINT",
  "LAKE_CACHE_REVISION_ENDPOINT", "LAKE_SANDBOX",
  "ELAN_HOME", "ELAN_TOOLCHAIN"
]

/--
Prefixes of further variables the sandboxed command inherits, where the platform can list its
environment.
-/
def inheritedPrefixes : Array String := #["LEAN_", "LAKE_", "ELAN_", "LC_", "NIX_"]

/-- Variables withheld although `inheritedPrefixes` covers them. -/
def withheldVars : Array String :=
  #["LAKE_CACHE_KEY", "LAKE_CACHE_SESSION_TOKEN", Env.sandboxResolvedEnvVar]

/-- The variables of this process's environment that the sandboxed command inherits. -/
def inheritedEnv : IO (Array (String × String)) := do
  let mut env := #[]
  for name in inheritedVars do
    if let some value ← IO.getEnv name then
      env := env.push (name, value)
  -- Only Linux exposes the whole environment, through `/proc`.
  let procEnv : FilePath := "/proc/self/environ"
  unless ← procEnv.pathExists do
    return env
  let bytes ← IO.FS.readBinFile procEnv
  let mut start := 0
  for i in [0:bytes.size] do
    if bytes[i]! == 0 then
      if let some entry := String.fromUTF8? (bytes.extract start i) then
        if let name :: value := entry.split '=' |>.toStringList then
          if inheritedPrefixes.any (name.startsWith ·) && !withheldVars.contains name &&
              !env.any (·.1 == name) then
            env := env.push (name, "=".intercalate value)
      start := i + 1
  return env

def isUnder (root path : FilePath) : Bool :=
  path == root || path.toString.startsWith (root.toString ++ "/")

/-- The home and temporary directories `bwrap` covers. -/
def coveredPaths : Array FilePath := #["/home", "/root", "/run/user", "/tmp"]

/--
Replaces `path` by what it links to if it lies below `Check.forbiddenPaths`, which keeps a system
profile such as NixOS's `/run/current-system` usable.
-/
def resolveForbidden (forbidden : Array FilePath) (path : FilePath) : IO FilePath := do
  if forbidden.any (isUnder · path) then
    try IO.FS.realPath path catch _ => pure path
  else
    pure path

/--
The Lake cache of sandboxed builds, next to the regular one. What a sandboxed package writes must
not end up in a build that runs with the user's access.
-/
def sandboxCache? (lakeEnv : Lake.Env) : IO (Option FilePath) := do
  let some cache := lakeEnv.lakeCache? | return none
  let some name := cache.dir.fileName | return none
  let dir := cache.dir.withFileName (name ++ "-sandbox")
  try
    IO.FS.createDirAll dir
    return some (← IO.FS.realPath dir)
  catch _ =>
    return none

/-- The environment of the sandboxed command. -/
def sandboxEnv (req : Request) (cache? config? : Option FilePath) :
    IO (Array (String × Option String)) := do
  let forbidden ← Check.forbiddenPaths
  let mut env := #[]
  for (name, value) in ← inheritedEnv do
    if name == "PATH" then
      -- `lean` and `lake` must not resolve to an `elan` proxy under the hidden home directory.
      let binDirs := [req.lakeEnv.lake.binDir, req.lakeEnv.lean.binDir]
      let entries ← System.SearchPath.parse value |>.mapM (resolveForbidden forbidden)
      env := env.push (name, some <| System.SearchPath.toString (binDirs ++ entries).eraseDups)
    else if name == "LEAN_CC" then
      env := env.push (name, some (← resolveForbidden forbidden value).toString)
    else
      env := env.push (name, some value)
  env := env ++ #[
    ("LAKE_CACHE_DIR", some (cache?.elim "" (·.toString))),
    ("LAKE_CONFIG", some (config?.elim "" (·.toString))),
    -- Without `elan`, a toolchain update ends the command with `restartCode` for `withToolchain`.
    ("ELAN", some "")
  ]
  return env ++ req.env.map fun (name, value) => (name, some value)

def unavailable (reason : String) : IO α :=
  throw <| .userError s!"{reason}\n\
    Use `--inadvisably-no-sandbox` or set `{Check.noSandboxEnvVar}=1` to run without the sandbox."

/-- Finds the sandbox of this platform and `env`, and checks that the sandbox is usable. -/
def findSandbox : IO (Check.SandboxLocation × FilePath) := do
  let some env ← Check.whichExe "env"
    | unavailable "the sandbox needs `env` on PATH"
  if System.Platform.isOSX then
    unless ← Check.seatbeltExe.pathExists do
      unavailable s!"the sandbox needs `{Check.seatbeltExe}`, and it was not found"
    return (.seatbelt Check.seatbeltExe.toString, env)
  unless System.Platform.isLinux do
    unavailable "there is no sandbox for this platform"
  let exe := (← IO.getEnv "COMPARATOR_BWRAP").getD "bwrap"
  let some bwrap ← Check.whichExe exe
    | unavailable s!"the sandbox needs `{exe}` (bubblewrap), and it was not found"
  let probe ← IO.Process.output {
    cmd := env.toString
    args := #["-i", bwrap.toString, "--ro-bind", "/", "/", "--unshare-all", "--die-with-parent",
      "--", env.toString]
    stdin := .null
  }
  if probe.exitCode != 0 then
    unavailable s!"`{exe}` cannot create a sandbox here:\n{probe.stderr.trimAscii}"
  return (.bwrap bwrap.toString, env)

/--
Runs `x` with the manifest in place for the sandbox to make writable, since it cannot grant that
for a file that does not exist. An empty manifest counts as a missing one, and is removed again if
`x` leaves it so.
-/
def withManifest (manifest : FilePath) (x : IO α) : IO α := do
  if ← manifest.pathExists then
    x
  else
    IO.FS.writeFile manifest ""
    try
      x
    finally
      if (← IO.FS.readFile manifest).isEmpty then
        IO.FS.removeFile manifest

/--
Runs the dependency resolution `x`, which may update `toolchainFile`, and restarts the command on
the new toolchain if it did.

The file decides which toolchain `elan` downloads and runs the next time, outside the sandbox. So
the only change accepted is the one Lake's own update makes, to a newer official release or
nightly; anything else is undone and fails.
-/
def withToolchain (req : Request) (toolchainFile : FilePath) (x : IO (ExitCode × String)) :
    IO (ExitCode × String) := do
  unless ← toolchainFile.pathExists do
    return ← x
  let old ← IO.FS.readFile toolchainFile
  let (rc, out) ← x
  let new ← IO.FS.readFile toolchainFile
  if new == old then
    return (rc, out)
  let oldVer := ToolchainVer.ofString old.trimAscii.copy
  let newVer := ToolchainVer.ofString new.trimAscii.copy
  unless oldVer < newVer && newVer.toString == new.trimAscii.copy do
    IO.FS.writeFile toolchainFile old
    throw <| .userError s!"the sandboxed command changed '{toolchainFile}' to something other \
      than a newer release or nightly of Lean; the change was undone"
  unless rc == restartCode do
    return (rc, out)
  let some elan := req.lakeEnv.elan?
    | IO.eprintln "info: no Elan detected; you will need to manually restart Lake"
      return (rc, out)
  IO.eprintln "info: restarting Lake via Elan"
  let child ← IO.Process.spawn {
    cmd := elan.elan.toString
    args := #["run", "--install", newVer.toString, "lake"] ++ req.args
    env := req.lakeEnv.noToolchainVars
  }
  return (← child.wait, "")

/-- The parts of a sandboxed command that do not depend on its step. -/
structure Setup where
  sandbox : Check.SandboxLocation
  envBin : FilePath
  projectDir : FilePath
  manifest : FilePath
  toolchainFile : FilePath
  cwd : FilePath
  env : Array (String × Option String)
  readablePaths : Array FilePath
  cache? : Option FilePath
  forbidden : Array FilePath

def Setup.ofRequest (req : Request) : IO Setup := do
  let (sandbox, envBin) ← findSandbox
  let projectDir ← IO.FS.realPath req.wsDir
  IO.FS.createDirAll (projectDir / ".lake")
  let cache? ← sandboxCache? req.lakeEnv
  let config? ← id do
    let some config := req.lakeEnv.lakeConfig? | return none
    if ← config.pathExists then
      return some (← IO.FS.realPath config)
    return none
  return {
    sandbox, envBin, projectDir, cache?
    manifest := projectDir / req.relManifestFile
    toolchainFile := projectDir / toolchainFileName
    cwd := ← IO.currentDir
    env := ← sandboxEnv req cache? config?
    readablePaths :=
      (#[projectDir, req.lakeEnv.lean.sysroot, req.lakeEnv.lake.home] ++ config?.toArray)
        |>.toList.eraseDups.toArray
    forbidden := ← Check.forbiddenPaths
  }

/--
Runs `lake` with `args` in the sandbox. A step that `resolves` gets the network, the manifest and
the toolchain file; one that `writesProject` gets the project directory except for its `.git`.
-/
def Setup.spawn (s : Setup) (req : Request) (args : Array String)
    (resolves writesProject : Bool) (stdout : IO.Process.Stdio) : IO (ExitCode × String) := do
  let gitDir := s.projectDir / ".git"
  let toolchain := if resolves && (← s.toolchainFile.pathExists) then #[s.toolchainFile] else #[]
  -- `bwrap` cannot change to a directory its covers hide, so it gets an empty one in its place.
  let cwdCover :=
    if s.sandbox matches .bwrap _ then
      if !isUnder s.projectDir s.cwd && coveredPaths.any (isUnder · s.cwd) then #[s.cwd] else #[]
    else
      #[]
  let spec : Check.SandboxArgs := {
    cmd := req.lakeEnv.lake.lake.toString
    args
    envPass := #[]
    envOverride := s.env
    readablePaths := s.readablePaths
    writablePaths :=
      (if writesProject then #[s.projectDir] else #[s.projectDir / ".lake"])
        ++ s.cache?.toArray ++ (if resolves then #[s.manifest] ++ toolchain else #[])
    protectedPaths := if writesProject && (← gitDir.pathExists) then #[gitDir] else #[]
    tmpfsPaths := (if resolves then #[] else s.forbidden) ++ cwdCover
    network := resolves
    cwd := some s.cwd
  }
  Check.withSandboxInvocation s.sandbox s.envBin.toString s.projectDir spec fun spawnArgs => do
    if req.captureStdout && stdout matches .inherit then
      let child ← IO.Process.spawn { spawnArgs with stdout := .piped }
      let out ← child.stdout.readToEnd
      return (← child.wait, out)
    else
      let child ← IO.Process.spawn { spawnArgs with stdout }
      return (← child.wait, "")

/-- Runs the step `x` that resolves dependencies. -/
def Setup.resolving (s : Setup) (req : Request) (x : IO (ExitCode × String)) :
    IO (ExitCode × String) :=
  withToolchain req s.toolchainFile <| withManifest s.manifest x

/--
Resolves the dependencies of the workspace in the sandbox, as `lake resolve-deps` does.

It only reports errors: what else there is to say about loading the workspace, the command that
follows says as well.
-/
def Setup.resolve (s : Setup) (req : Request) : IO ExitCode := do
  let args := req.loadArgs ++ #["--log-level=error", "resolve-deps"]
  -- Standard out belongs to the command itself.
  return (← s.resolving req <| s.spawn req args true false .null).1

/--
Resolves the dependencies of the workspace of `req` in the sandbox and returns the exit code.
Fails if there is no usable sandbox.
-/
public def resolve (req : Request) : IO ExitCode := do
  (← Setup.ofRequest req).resolve req

/--
Re-runs the command of `req` under the sandbox and returns its exit code and, if asked for, its
standard out. Fails if there is no usable sandbox.

A command that is not the dependency resolution is preceded by one, because fetching dependencies
needs a network and the command itself gets none.
-/
public def run (req : Request) : IO (ExitCode × String) := do
  let s ← Setup.ofRequest req
  let writesProject := req.policy.writesProject
  if req.policy.resolves then
    return ← s.resolving req <| s.spawn req req.args true writesProject .inherit
  let rc ← s.resolve req
  if rc != 0 && !req.policy.toleratesUnresolved then
    return (rc, "")
  s.spawn req req.args false writesProject .inherit
