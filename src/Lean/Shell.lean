/-
Copyright (c) 2025 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mac Malone
-/
module

prelude
import Lean.Elab.Frontend
import Lean.Elab.ParseImportsFast
import Lean.Server.Watchdog
import Lean.Server.FileWorker
import Lean.Compiler.LCNF.EmitC
import Init.System.Platform
import Init.Data.String.Lossy
import Init.Data.ByteArray.Extra
import Lean.Compiler.Options
import Std.Async.Process

/-  Lean companion to  `shell.cpp` -/

open System

namespace Lean

/- Runs the `main` function of the module with `args` using the Lean interpreter. -/
@[extern "lean_eval_main"]
opaque runMain (env : @& Environment) (opts : @& Options) (args : @& List String) : BaseIO UInt32

/--
Initializes the LLVM subsystem.
If Lean lacks LLVM support, this function will fail with an assertion violation.
-/
@[extern "lean_init_llvm"]
opaque initLLVM : IO Unit

/--
Emits LLVM bitcode for the module.
Before calling this function, the LLVM subsystem must first be successfully initialized.
-/
@[extern "lean_emit_llvm"]
opaque emitLLVM (env : Environment) (modName : Name) (filepath : FilePath) : IO Unit

/-- Whether Lean was built with an address sanitizer enabled. -/
@[extern "lean_internal_has_address_sanitizer"]
opaque Internal.hasAddressSanitizer (_ : Unit) : Bool

/-- Whether Lean was built with multithread support (i.e., `LEAN_MULTI_THREAD`). -/
@[extern "lean_internal_is_multi_thread"]
opaque Internal.isMultiThread (_ : Unit) : Bool

/-- Whether Lean was built in debug mode (i.e., `LEAN_DEBUG`). -/
@[extern "lean_internal_is_debug"]
opaque Internal.isDebug (_ : Unit) : Bool

/-- Returns the mode Lean was built in (i.e., `LEAN_BUILD_TYPE`). -/
@[extern "lean_internal_get_build_type"]
opaque Internal.getBuildType (_ : Unit) : String

/--
Returns the default max memory (in megabytes) Lean was built with
(i.e., `LEAN_DEFAULT_MAX_MEMORY`).
-/
@[extern "lean_internal_get_default_max_memory"]
opaque Internal.getDefaultMaxMemory (_ : Unit) : Nat

/-- Sets Lean's internal maximum memory (in bytes) for the C runtime. -/
@[extern "lean_internal_set_max_memory"]
opaque Internal.setMaxMemory (max : USize) : BaseIO Unit

/--
Returns the default max heartbeats (in thousands) Lean was built with
(i.e., `LEAN_DEFAULT_MAX_HEARTBEAT`).
-/
@[extern "lean_internal_get_default_max_heartbeat"]
opaque Internal.getDefaultMaxHeartbeat (_ : Unit) : Nat

/-- Sets Lean's internal maximum heartbeats for the C runtime. -/
@[extern "lean_internal_set_max_heartbeat"]
opaque Internal.setMaxHeartbeat (max : USize) : BaseIO Unit

/-- Returns whether Lean was built as verbose by default (i.e., `LEAN_DEFAULT_VERBOSE`). -/
@[extern "lean_internal_get_default_verbose"]
opaque Internal.getDefaultVerbose (_ : Unit) : Bool

/-- Sets whether Lean aborts when a panic occurs. -/
@[extern "lean_internal_set_exit_on_panic"]
opaque Internal.setExitOnPanic (exit : Bool) : BaseIO Unit

/-- Sets the stack size (in bytes) of a Lean thread. -/
@[extern "lean_internal_set_thread_stack_size"]
opaque Internal.setThreadStackSize (sz : USize) : BaseIO Unit

/-- Enables debug assertions with the given tag. -/
@[extern "lean_internal_enable_debug"]
opaque Internal.enableDebug (tag : @& String) : BaseIO Unit

/--
Lean's short version string (i.e., what is printed by `lean --short-version`).

This is the Lean equivalent of of the C++ `LEAN_VERSION_STRING` / `g_short_version_string`.
-/
def shortVersionString : String :=
  if version.specialDesc ≠ "" then
    s!"{versionStringCore}-{version.specialDesc}"
  else if !version.isRelease then
    s!"{versionStringCore}-pre"
  else
    versionStringCore

/-- The full Lean version header (i.e, what is printed by `lean --version`). -/
def versionHeader : String := Id.run do
  let mut ver := shortVersionString
  if Platform.target ≠ "" then
    ver := s!"{ver}, {Platform.target}"
  if githash ≠ "" then
    ver := s!"{ver}, commit {githash}"
  s!"Lean (version {ver}, {Internal.getBuildType ()})"

/--
A string containing the list of additional features Lean was built with.

This is printed by `lean --features`.
-/
def featuresString :=
  if Internal.hasLLVMBackend () then
    "[LLVM]"
  else "[]"

/-- Print the Lean CLI help message. -/
def displayHelp (useStderr : Bool) : IO Unit := do
  let out ← if useStderr then IO.getStderr else IO.getStdout
  out.putStrLn    versionHeader
  out.putStrLn    "Miscellaneous"
  out.putStrLn    "  -h, --help             display this message"
  out.putStrLn    "      --features         display features compiler provides (eg. LLVM support)"
  out.putStrLn    "  -v, --version          display version information"
  out.putStrLn    "  -V, --short-version    display short version number"
  out.putStrLn    "  -g, --githash          display the git commit hash number used to build this binary"
  out.putStrLn    "      --run <file>       call the 'main' definition in the given file with the remaining arguments"
  out.putStrLn    "  -o, --o=oname          create olean file"
  out.putStrLn    "  -i, --i=iname          create ilean file"
  out.putStrLn    "  -c, --c=fname          name of the C output file"
  out.putStrLn    "  -b, --bc=fname         name of the LLVM bitcode file"
  out.putStrLn    "      --stdin            take input from stdin"
  out.putStrLn    "  -R, --root=dir         set package root directory from which the module name\n"
  out.putStrLn    "                         of the input file is calculated\n"
  out.putStrLn    "                         (default: current working directory)\n";
  out.putStrLn    "  -t, --trust=num        trust level (default: max) 0 means do not trust any macro,\n"
  out.putStrLn    "                         and type check all imported modules\n";
  out.putStrLn    "  -q, --quiet            do not print verbose messages"
  out.putStrLn    "  -M, --memory=num       maximum amount of memory that should be used by Lean"
  out.putStrLn    "                         (in megabytes)"
  out.putStrLn    "  -T, --timeout=num      maximum number of memory allocations per task"
  out.putStrLn    "                         this is a deterministic way of interrupting long running tasks"
  if Internal.isMultiThread () then
    out.putStrLn  "  -j, --threads=num      number of threads used to process lean files"
    out.putStrLn  "  -s, --tstack=num       thread stack size in Kb"
    out.putStrLn  "      --server           start lean in server mode"
    out.putStrLn  "      --worker           start lean in server-worker mode"
  out.putStrLn    "      --plugin=file[=fn] load and initialize Lean shared library for registering linters etc."
  out.putStrLn    "      --load-dynlib=file load shared library to make its symbols available to the interpreter"
  out.putStrLn    "      --setup=file       JSON file with module setup data (supersedes the file's header)"
  out.putStrLn    "      --json             report Lean output (e.g., messages) as JSON (one per line)"
  out.putStrLn    "  -E, --error=kind       report Lean messages of kind as errors"
  out.putStrLn    "      --deps             just print dependencies of a Lean input"
  out.putStrLn    "      --src-deps         just print dependency sources of a Lean input"
  out.putStrLn    "      --print-prefix     print the installation prefix for Lean and exit"
  out.putStrLn    "      --print-libdir     print the installation directory for Lean's built-in libraries and exit"
  out.putStrLn    "      --profile          display elaboration/type checking time for each definition/theorem"
  out.putStrLn    "      --stats            display environment statistics"
  out.putStrLn    "      --incr-save=file   EXPERIMENTAL: save a full incremental snapshot of post-elaboration state at end of run"
  out.putStrLn    "      --incr-load=file   EXPERIMENTAL: reuse a snapshot saved by `--incr-(header-)save` at start of run"
  out.putStrLn    "      --incr-header-save=file"
  out.putStrLn    "                         EXPERIMENTAL: like `--incr-save`, but save only the header (state after importing)"
  if Internal.isDebug () then
    out.putStrLn  "      --debug=tag        enable assertions with the given tag"
  out.putStrLn    "      -D name=value      set a configuration option (see set_option command)"

inductive ShellComponent
| frontend
| watchdog
| worker
/-- Serve the module build requests of a build session. -/
| buildWorker

builtin_initialize maxMemory : Lean.Option Nat ←
  Lean.Option.register `max_memory {defValue := Internal.getDefaultMaxMemory ()}

builtin_initialize timeout : Lean.Option Nat ←
  Lean.Option.register `timeout {defValue := Internal.getDefaultMaxHeartbeat ()}

builtin_initialize verbose : Lean.Option Bool ←
  Lean.Option.register `verbose {defValue := Internal.getDefaultVerbose ()}

/-- Returns any option overrides Lean was built with (i.e., those set in `stdlib_flags.h`). -/
@[extern "lean_internal_get_option_overrides"]
opaque Internal.getOptionOverrides (_ : Unit) : Options

/--
Returns the believer trust level of the Lean environment (i.e., `LEAN_BELIEVER_TRUST_LEVEL`).

If an environment is created with a trust level greater than this, then we can add declarations
to it without type checking them.
-/
@[extern "lean_internal_get_believer_trust_level"]
opaque Internal.getBelieverTrustLevel (_ : Unit) : UInt32

/-- Returns the shell's default trust level. -/
def defaultTrustLevel : UInt32 :=
  Internal.getBelieverTrustLevel () + 1

/-- Returns the default number of threads for the shell's task manager. -/
def defaultNumThreads : UInt32 :=
  if Internal.isMultiThread () then
    Platform.Internal.getHardwareConcurrency ()
  else 0

structure ShellOptions where
  leanOpts : Options := {}
  forwardedArgs : Array String := #[]
  component : ShellComponent := .frontend
  printPrefix : Bool := false
  printLibDir : Bool := false
  useStdin : Bool := false
  onlyDeps : Bool := false
  onlySrcDeps : Bool := false
  depsJson : Bool := false
  opts : Options := {}
  trustLevel : UInt32 := defaultTrustLevel
  numThreads : UInt32 := defaultNumThreads
  rootDir? : Option System.FilePath := none
  setupFileName? : Option System.FilePath := none
  oleanFileName? : Option System.FilePath := none
  ileanFileName? : Option System.FilePath := none
  cFileName? : Option System.FilePath := none
  bcFileName? : Option System.FilePath := none
  jsonOutput : Bool := false
  errorOnKinds : Array Name := #[]
  printStats : Bool := false
  run : Bool := false
  incrSaveFileName? : Option System.FilePath := none
  incrLoadFileName? : Option System.FilePath := none
  incrHeaderSaveFileName? : Option System.FilePath := none
  /-- The request pipe a build worker serves. -/
  buildWorkerSocket? : Option String := none

@[export lean_shell_options_mk]
def mkShellOptions (_ : Unit) : ShellOptions := {}

@[export lean_shell_options_get_run]
def ShellOptions.getRun (opts : ShellOptions) : Bool :=
  opts.run

@[export lean_shell_options_get_profiler]
def ShellOptions.getProfiler (opts : ShellOptions) : Bool :=
  profiler.get opts.leanOpts

@[export lean_shell_options_get_num_threads]
def ShellOptions.getNumThreads (opts : ShellOptions) : UInt32 :=
  opts.numThreads

def checkOptArg (optName : String) (optArg? : Option String) : IO String := do
  if let some arg := optArg? then
    return arg
  else
    throw <| .userError s!"argument missing for option '-{optName}'"

def setConfigOption (opts : Options) (arg : String) : IO Options := do
  let pos := arg.find '='
  if h : pos.IsAtEnd then
    throw <| .userError "invalid -D parameter, argument must contain '='"
  else
    let name := arg.sliceTo pos |>.toName
    let val := arg.sliceFrom (pos.next h) |>.copy
    if let some decl := (← getOptionDecls).find? name then
      Language.Lean.setOption opts decl name val
    else
      -- More options may be registered by imports, so we leave validating them to the elaborator.
      -- This (minor) duplication may be resolved later.
      return opts.set name val

/--
Process a command-line option parsed by the C++ shell.

Runs under `IO.initializing` and without a task manager.
-/
@[export lean_shell_options_process]
def ShellOptions.process (opts : ShellOptions)
    (opt : Char) (optArg? : Option String) : EIO UInt32 ShellOptions := do
  have : MonadLift IO (EIO UInt32) := ⟨liftIO⟩
  match opt with
  | 'e' => -- undocumented
    Internal.setExitOnPanic true
    return opts
  | 'j' => -- `-j, --threads=num`
    let arg ← checkOptArg "j" optArg?
    let some numThreads := arg.toNat?
      | throwExpectedNumeric "j"
    if h : numThreads < UInt32.size then
      let numThreads := UInt32.ofNatLT numThreads h
      let forwardedArgs := opts.forwardedArgs.push s!"-j{arg}";
      return {opts with forwardedArgs, numThreads}
    else
      throwTooLarge "j"
  | 'v' => --- `-v, --version`
    IO.println Lean.versionHeader
    throw 0
  | 'V' => --- `-V, --short-version`
    IO.println Lean.shortVersionString
    throw 0
  | 'g' => -- `-g, --githash`
    IO.println Lean.githash
    throw 0
  | 'h' => -- `-h, --help`
    displayHelp (useStderr := false)
    throw 0
  | 'f' => -- `--features`
    IO.println Lean.featuresString
    throw 0
  | 'c' => -- `-c, --c=fname`
    return {opts with cFileName? := ← checkOptArg "c" optArg?}
  | 'b' => -- `-b, --bc=fname`
    return {opts with bcFileName? := ← checkOptArg "b" optArg?}
  | 's' => -- `-s, --tstack=num`
    let arg ← checkOptArg "s" optArg?
    let some stackSize := arg.toNat?
      | throwExpectedNumeric "s"
    let stackSize := stackSize / 4 * 4 * 1024
    if h : stackSize < USize.size then
      let stackSize := USize.ofNatLT stackSize h
      Internal.setThreadStackSize stackSize
      let forwardedArgs := opts.forwardedArgs.push s!"-s{arg}"
      return {opts with forwardedArgs}
    else
      throwTooLarge "s"
  | 'I' => -- `-I, --stdin`
    return {opts with useStdin := true}
  | 'r' => -- `--run`
    return {opts with
      run := true
      -- can't get IR if it's postponed
      leanOpts := Compiler.compiler.postponeCompile.set opts.leanOpts false }
  | 'o' => -- `--o, olean=fname`
    return {opts with oleanFileName? := ← checkOptArg "o" optArg?}
  | 'i' => -- `--i, ilean=fname`
    return {opts with ileanFileName? := ← checkOptArg "i" optArg?}
  | 'R' => -- `-R, --root=dir`
    let arg ← checkOptArg "R" optArg?
    let forwardedArgs := opts.forwardedArgs.push s!"-R{arg}"
    return {opts with forwardedArgs, rootDir? := arg}
  | 'M' => -- `-M, --memory=num`
    let arg ← checkOptArg "M" optArg?
    let some val := arg.toNat?
      | throwExpectedNumeric "M"
    let leanOpts := maxMemory.set opts.leanOpts val
    let forwardedArgs := opts.forwardedArgs.push s!"-M{arg}"
    return {opts with forwardedArgs, leanOpts}
  | 'T' => -- `-T, --timeout=num`
    let arg ← checkOptArg "T" optArg?
    let some val := arg.toNat?
      | throwExpectedNumeric "T"
    let leanOpts := timeout.set opts.leanOpts val
    let forwardedArgs := opts.forwardedArgs.push s!"-T{arg}"
    return {opts with forwardedArgs, leanOpts}
  | 't' => -- `--trust=num`
    let arg ← checkOptArg "t" optArg?
    let some trustLevel := arg.toNat?
      | throwExpectedNumeric "t"
    if h : trustLevel < UInt32.size then
      let trustLevel := UInt32.ofNatLT trustLevel h
      let forwardedArgs := opts.forwardedArgs.push s!"-t{arg}";
      return {opts with forwardedArgs, trustLevel}
    else
      throwTooLarge "t"
  | 'q' =>
    return {opts with leanOpts := verbose.set opts.leanOpts false}
  | 'd' => -- `--deps`
    return {opts with onlyDeps := true}
  | 'O' => -- `--src-deps`
    return {opts with onlySrcDeps := true}
  | 'N' => -- `--deps-json`
    return {opts with onlyDeps := true, depsJson := true}
  | 'J' => -- `--json`
    return {opts with jsonOutput := true}
  | 'a' => -- `--stats`
    return {opts with printStats := true}
  | 'x' =>  -- `--print-prefix`
    return {opts with printPrefix := true}
  | 'L' =>  -- `--print-libdir`
    return {opts with printLibDir := true}
  | 'D' => -- `-D name=value`
    let arg ← checkOptArg "D" optArg?
    let leanOpts ← setConfigOption opts.leanOpts arg
    let forwardedArgs := opts.forwardedArgs.push s!"-D{arg}"
    return {opts with forwardedArgs, leanOpts}
  | 'S' => -- `--server`
    return {opts with component := .watchdog}
  | 'W' => -- `--worker`
    return {opts with component := .worker}
  | 'K' => -- `--build-worker[=socket]`
    return {opts with component := .buildWorker, buildWorkerSocket? := optArg?}
  | 'P' => -- `--profile`
    return {opts with leanOpts := profiler.set opts.leanOpts true}
  | 'B' => -- `--debug=tag`
    if Internal.isDebug () then
      let arg ← checkOptArg "B" optArg?
      Internal.enableDebug arg
      return opts
    -- if not `LEAN_DEBUG`, fall through to unknown option
  | 'p' => -- `--plugin=file[=fn]`
    let arg ← checkOptArg "p" optArg?
    let (path, fn?) :=
      let pos := arg.find '='
      if h : pos.IsAtEnd then
        (FilePath.mk arg, none)
      else
        let path := arg.sliceTo pos
        let initFn := arg.sliceFrom (pos.next h)
        (FilePath.mk path.copy, some initFn.copy)
    Lean.loadPlugin path fn?
    let forwardedArgs := opts.forwardedArgs.push s!"-p{arg}"
    return {opts with forwardedArgs}
  | 'l' => -- `--load-dynlib=file`
    let arg ← checkOptArg "l" optArg?
    Lean.loadDynlib arg
    let forwardedArgs := opts.forwardedArgs.push s!"-l{arg}"
    return {opts with forwardedArgs}
  | 'u' => -- `--setup=file`
    return {opts with setupFileName? := ← checkOptArg "u" optArg?}
  | 'E' => -- `-E, --error=kind`
    let arg ← checkOptArg "E" optArg?
    let errorOnKinds := opts.errorOnKinds.push arg.toName
    return {opts with errorOnKinds}
  | 'Y' => -- `--incr-save=file`
    return {opts with incrSaveFileName? := ← checkOptArg "Y" optArg?}
  | 'Z' => -- `--incr-load=file`
    return {opts with incrLoadFileName? := ← checkOptArg "Z" optArg?}
  | 'H' => -- `--incr-header-save=file`
    return {opts with incrHeaderSaveFileName? := ← checkOptArg "H" optArg?}
  | _ =>
    pure ()
  eprint "Unknown command line option\n"
  displayHelp (useStderr := true)
  throw 1
where
  @[inline] eprint msg := do
    IO.eprint msg |>.catchExceptions fun _ => pure ()
  @[inline] liftIO {α} (x : IO α) := do
    match (← x.toBaseIO) with
    | .ok a =>
      return a
    | .error e =>
      eprint s!"error: "
      eprint (toString e)
      eprint "\n"
      throw 1
  @[inline] throwExpectedNumeric opt := do
    eprint s!"error: expected numeric argument for option '-{opt}'\n"
    throw 1
  @[inline] throwTooLarge opt := do
    eprint s!"error: argument value for '-{opt}' is too large\n"
    throw 1

/--
Runs the frontend on the given command line. If `noExit` is set, returns after an elaboration
instead of exiting the process without garbage collection.
-/
def shellMainCore (args : List String) (opts : ShellOptions) (noExit := false)
    (preloadedSetup? : Option ModuleSetup := none)
    (buildWorkerMain : ShellOptions → IO UInt32 := fun _ => pure 1) : IO UInt32 := do
  let opts := { opts with leanOpts := opts.leanOpts.mergeBy (fun _ _ v => v) (Internal.getOptionOverrides ()) }
  if opts.printPrefix then
    IO.println (← getBuildDir)
    return 0
  if opts.printLibDir then
    IO.println (← getLibDir (← getBuildDir))
    return 0
  let maxMemory := maxMemory.get opts.leanOpts
  if maxMemory != 0 then
    Internal.setMaxMemory (maxMemory.toUSize * 1024 * 1024)
  let timeout := timeout.get opts.leanOpts
  if timeout != 0 then
    Internal.setMaxHeartbeat (timeout.toUSize * 1000)
  match opts.component with
  | .frontend =>
    pure ()
  | .watchdog =>
    return ← Server.Watchdog.watchdogMain opts.forwardedArgs.toList
  | .worker =>
    return ← Server.FileWorker.workerMain opts.leanOpts
  | .buildWorker =>
    return ← buildWorkerMain opts
  if opts.onlyDeps && opts.depsJson then
    let fns ←
      if opts.useStdin then
        (← IO.getStdin).lines
      else
        pure args.toArray
    printImportsJson fns
    return 0
  let (fileName?, args) :=
    match args with
    | fileName :: args => (some fileName, args)
    | [] => (none, args)
  if !opts.run && !args.isEmpty then
    IO.eprintln "Expected exactly one file name"
    displayHelp (useStderr := true)
    return 1
  let fileName ←
    if let some fileName := fileName? then
      pure fileName
    else if opts.useStdin then
      pure "<stdin>"
    else
      IO.eprintln "Expected exactly one file name"
      displayHelp (useStderr := true)
      return 1
  let contents ← String.fromUTF8Lossy <$> do
    if opts.useStdin then
      (← IO.getStdin).readBinToEnd
    else
      IO.FS.readBinFile fileName
  if opts.onlyDeps then
    Elab.printImports contents fileName
    return 0
  if opts.onlySrcDeps then
    Elab.printImportSrcs contents fileName
    return 0
  -- Quick and dirty `#lang` support
  ---TODO: make it extensible, and add `lean4md`
  let contents ←
    if let some contents := contents.dropPrefix? "#lang" then
      let endLinePos := contents.find '\n'
      let langId := contents.sliceTo endLinePos |>.trimAscii
      if langId == "lean4" then
        pure () -- do nothing for now
      else
        IO.eprintln s!"unknown language '{langId}'\n";
        return 1
      -- Remove up to `\n`
      pure (contents.sliceFrom endLinePos).copy
    else
      pure contents
  -- a build worker has read the setup file already, which for a large project is not small
  let setup? ← match preloadedSetup? with
    | some setup => pure (some setup)
    | none => opts.setupFileName?.mapM ModuleSetup.load
  let mainModuleName ←
    if let some setup := setup? then
      pure setup.name
    else if let some fileName := fileName? then
      try moduleNameOfFileName fileName opts.rootDir? catch e =>
        if opts.oleanFileName?.isNone && opts.cFileName?.isNone then
          pure `_stdin
        else
          throw e
    else
      pure `_stdin
  let env? ← Elab.runFrontend contents opts.leanOpts fileName mainModuleName
    opts.trustLevel opts.oleanFileName? opts.ileanFileName? opts.jsonOutput opts.errorOnKinds
    #[] opts.printStats setup?
    (incrSaveFileName? := opts.incrSaveFileName?)
    (incrLoadFileName? := opts.incrLoadFileName?)
    (incrHeaderSaveFileName? := opts.incrHeaderSaveFileName?)
  if let some env := env? then
    if opts.run then
      return ← runMain env opts.leanOpts args
    if let some c := opts.cFileName? then
      writeFileAtomically c fun out => do
        profileitIO "C code generation" opts.leanOpts do
          let data ← Compiler.LCNF.emitC mainModuleName
            |>.toIO' { fileName, fileMap := default } { env }
          out.write data.toUTF8
    if let some bc := opts.bcFileName? then
      initLLVM
      profileitIO "LLVM code generation" opts.leanOpts do
        emitLLVM env mainModuleName bc
  displayCumulativeProfilingTimes
  if noExit || Internal.hasAddressSanitizer () then
    return if env?.isSome then 0 else 1
  else
    -- When not using the address/leak sanitizer, we interrupt execution without garbage collecting.
    -- This is useful when profiling improvements to Lean startup time.
    IO.Process.exit <| if env?.isSome then 0 else 1
where
  writeFileAtomically (name : FilePath) (f : IO.FS.Handle → IO Unit) : IO Unit := do
    let pid ← Std.IO.Process.getId
    let tempName := name.addExtension s!"tmp{pid.toUInt64}"
    try
      IO.FS.withFile tempName .write fun h => do
        f h
        h.flush
      IO.FS.rename tempName name
    catch e =>
      if ← tempName.pathExists then
        IO.FS.removeFile tempName
      throw e

/-! ## Build workers

`lean --build-worker=<pipe>` serves the `lean` processes of a build session, one request at a
time; see `run_in_build_session` in `shell.cpp`. All requests share the memory-mapped `.olean`
files and the process-wide initialization, and each one allocates in a heap of its own.
-/

/-- Long options a build request may use, with their short option and whether they take a value. -/
def buildWorkerLongOpts : List (String × Char × Bool) := [
  ("setup", 'u', true), ("json", 'J', false), ("error", 'E', true), ("root", 'R', true),
  ("o", 'o', true), ("i", 'i', true), ("c", 'c', true), ("bc", 'b', true), ("stats", 'a', false),
  ("quiet", 'q', false), ("profile", 'P', false), ("trust", 't', true), ("memory", 'M', true),
  ("timeout", 'T', true), ("plugin", 'p', true), ("load-dynlib", 'l', true)]

/-- Short options of a build request that take a value. -/
def buildWorkerShortOptsWithArg : List Char :=
  ['o', 'i', 'c', 'b', 'R', 'D', 'E', 't', 'M', 'T', 'p', 'l']

/-- Parses the command line of a build request, which `getopt` handles in a regular `lean` run. -/
partial def parseBuildWorkerArgs (args : List String) (opts : ShellOptions := {})
    (files : Array String := #[]) : EIO UInt32 (ShellOptions × List String) := do
  match args with
  | [] => return (opts, files.toList)
  | arg :: args =>
    if arg.startsWith "--" then
      let body := (arg.drop 2).copy
      let pos := body.find '='
      let (name, val?) :=
        if h : pos.IsAtEnd then
          (body, none)
        else
          ((body.sliceTo pos).copy, some (body.sliceFrom (pos.next h)).copy)
      let some (_, c, hasArg) := buildWorkerLongOpts.find? (·.1 == name)
        | unknown arg
      if !hasArg then
        parseBuildWorkerArgs args (← opts.process c none) files
      else if let some val := val? then
        parseBuildWorkerArgs args (← opts.process c (some val)) files
      else match args with
        | val :: args => parseBuildWorkerArgs args (← opts.process c (some val)) files
        | [] => unknown arg
    else if arg.startsWith "-" && arg.length > 1 then
      let some c := (buildWorkerShortOptsWithArg ++ ['q', 'a']).find? fun c =>
          arg.startsWith ("-" ++ c.toString)
        | unknown arg
      let rest := (arg.drop 2).copy
      if buildWorkerShortOptsWithArg.contains c then
        if !rest.isEmpty then
          parseBuildWorkerArgs args (← opts.process c (some rest)) files
        else match args with
          | val :: args => parseBuildWorkerArgs args (← opts.process c (some val)) files
          | [] => unknown arg
      else if rest.isEmpty && (c == 'q' || c == 'a') then
        parseBuildWorkerArgs args (← opts.process c none) files
      else
        unknown arg
    else
      parseBuildWorkerArgs args opts (files.push arg)
where
  unknown {α} (arg : String) : EIO UInt32 α := do
    (IO.eprintln s!"build worker: unsupported command-line argument '{arg}'").catchExceptions
      fun _ => pure ()
    throw 1

/--
Loads the setup file of a request, if it has one that can be read. If not, running the request
reports the problem.
-/
def buildWorkerRequestSetup? (args : Array String) : IO (Option ModuleSetup) := do
  match (← (parseBuildWorkerArgs args.toList).toBaseIO) with
  | .error _ => return none
  | .ok (opts, _) =>
    let some setupFile := opts.setupFileName? | return none
    try
      return some (← ModuleSetup.load setupFile)
    catch _ =>
      return none

/--
Returns whether a request must run in a process of its own:
* The worker's parser does not accept its command line, which `getopt` may still do.
* It sets a limit of the process, which would stay in force for later requests.
* It loads a plugin or dynamic library. That one stays loaded in the worker, and its native
  initializer runs only once, so what it registered and created would belong to the first request
  that loaded it.
-/
def buildWorkerRequestNeedsProcess (args : Array String) (setup? : Option ModuleSetup) :
    BaseIO Bool := do
  match (← (parseBuildWorkerArgs args.toList).toBaseIO) with
  | .error _ => return true
  | .ok (opts, _) =>
    return maxMemory.get opts.leanOpts != 0 || timeout.get opts.leanOpts != 0 ||
      setup?.any fun setup => !setup.dynlibs.isEmpty || !setup.plugins.isEmpty

def runBuildWorkerRequest (args : Array String) (setup? : Option ModuleSetup := none) :
    IO UInt32 := do
  match (← (parseBuildWorkerArgs args.toList).toBaseIO) with
  | .error rc => return rc
  | .ok (opts, files) =>
    try
      shellMainCore files opts (noExit := true) (preloadedSetup? := setup?)
    catch e =>
      -- as `lean_main` reports it
      IO.eprintln s!"{e}"
      return 1

@[extern "lean_build_worker_template"]
opaque buildWorkerTemplate (dir : @& String) : IO String

@[extern "lean_build_worker_reset_threads"]
opaque buildWorkerResetThreads : BaseIO Unit

@[extern "lean_get_set_default_stdout"]
opaque setDefaultStdout : IO.FS.Stream → BaseIO IO.FS.Stream

@[extern "lean_get_set_default_stderr"]
opaque setDefaultStderr : IO.FS.Stream → BaseIO IO.FS.Stream

@[extern "lean_build_worker_listen"]
opaque buildWorkerListen (sock : @& String) : IO UInt32

@[extern "lean_build_worker_accept"]
opaque buildWorkerAccept (listenFd : UInt32) : IO UInt32

@[extern "lean_build_worker_recv"]
opaque buildWorkerRecv (fd : UInt32) : IO (Array String)

@[extern "lean_build_worker_send"]
opaque buildWorkerSend (fd status exitCode : UInt32) (out err : @& ByteArray) : IO Unit

@[extern "lean_build_worker_context"]
opaque buildWorkerContext : BaseIO String

@[extern "lean_build_worker_context_diff"]
opaque buildWorkerContextDiff (client : @& String) : BaseIO String

@[extern "lean_build_worker_retire"]
opaque buildWorkerRetire : BaseIO Bool

@[extern "lean_build_worker_finish"]
opaque buildWorkerFinish : BaseIO Unit

@[extern "lean_build_worker_set_exit_handler"]
opaque buildWorkerSetExitHandler (handler : Option (UInt8 → BaseIO Unit)) : BaseIO Unit

/--
Serves the `lean` processes of a build session on the socket `sock`; see `run_in_build_session`
in `shell.cpp`. Each connection carries one command line. The process exits when the session ends.
-/
def serveBuildWorkerRequest (fd : UInt32) (context : String) : IO Unit := do
  let bOut ← IO.mkRef {}
  let bErr ← IO.mkRef {}
  try
    let req ← buildWorkerRecv fd
    -- Paths in the request are relative to the working directory of the client.
    if req[0]? != some context then
      IO.eprintln s!"build worker: declined a request from another working directory or environment; \
        it differs in: {← buildWorkerContextDiff (req[0]?.getD "")}"
      buildWorkerSend fd 1 0 .empty .empty
    else
    let args := req.extract 1 req.size
    let setup? ← buildWorkerRequestSetup? args
    if (← buildWorkerRequestNeedsProcess args setup?) then
      IO.eprintln "build worker: declined a request that needs a process of its own"
      buildWorkerSend fd 1 0 .empty .empty
    else
      let out := IO.FS.Stream.ofBuffer bOut
      let err := IO.FS.Stream.ofBuffer bErr
      -- The tasks of the request write to its output as well, as the threads of a process write
      -- to its standard streams: their threads start with these streams.
      let oldOut ← setDefaultStdout out
      let oldErr ← setDefaultStderr err
      -- `IO.Process.exit` in the request ends the request of the client, and then the worker
      buildWorkerSetExitHandler <| some fun code => do
        discard <| EIO.toBaseIO do
          buildWorkerSend fd 0 code.toUInt32 (← bOut.get).data (← bErr.get).data
      let exitCode ← try
          IO.withStdout out <| IO.withStderr err <| runBuildWorkerRequest args setup?
        finally
          buildWorkerSetExitHandler none
          discard <| setDefaultStdout oldOut
          discard <| setDefaultStderr oldErr
      -- State that only the end of a process discards ends this worker with the request.
      let retire ← buildWorkerRetire
      buildWorkerSend fd 0 exitCode (← bOut.get).data (← bErr.get).data
      if retire then
        buildWorkerFinish
  catch e =>
    -- decline, so that the client does the work itself
    IO.eprintln s!"build worker: {e}"
    buildWorkerSend fd 1 0 .empty .empty

partial def buildWorkerMain (opts : ShellOptions) : IO UInt32 := do
  let some sock := opts.buildWorkerSocket?
    | IO.eprintln "build worker: `--build-worker` needs the path of the request pipe"
      return 1
  unsafe enableSharedProcess
  -- `--build-worker=template:<dir>` forks a worker for each pipe
  -- that a client asks for; the call returns in each worker
  let sock ← if sock.startsWith "template:" then
      buildWorkerTemplate (sock.drop "template:".length).copy
    else pure sock
  let context ← buildWorkerContext
  let listenFd ← buildWorkerListen sock
  -- every request starts from the global state the worker has now
  requestSnapshotGlobals
  repeat
    let fd ← buildWorkerAccept listenFd
    -- The request runs on this thread, which has the large stack that a process elaborates on.
    -- as the frontend does at the start of a process; the import of the request turns it off
    unsafe enableInitializersExecution
    requestBegin
    -- a process seeds `IO.rand` when it starts
    if let .ok seed ← (IO.getRandomBytes 8).toBaseIO then
      IO.setRandSeed seed.toUInt64LE!.toNat
    -- no object of the request may be in use after `requestEnd`
    match (← (serveBuildWorkerRequest fd context).toBaseIO) with
    | .ok _ => pure ()
    | .error _ => pure ()
    requestEnd
    -- the next request starts with the threads of a fresh process
    buildWorkerResetThreads
  return 0

@[export lean_shell_main]
def shellMain (args : List String) (opts : ShellOptions) : IO UInt32 :=
  shellMainCore args opts (buildWorkerMain := buildWorkerMain)

end Lean
