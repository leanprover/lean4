/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init.System.IO

public section
namespace Lean

/-- Number of running `withImporting` blocks. -/
private builtin_initialize importingRef : IO.Ref Nat ← IO.mkRef 0

/--
PROTOTYPE (shared build process). Returns whether this process elaborates many modules, possibly
in parallel. Imported compacted regions then are read once per file, shared between all
environments, and never freed. Initializer execution stays enabled, and `[init]` declarations run
under a process-wide lock.
-/
@[extern "lean_is_shared_process"]
opaque isSharedProcess : BaseIO Bool

/--
PROTOTYPE (shared build process). Returns whether this is a shared process that frees the data of
an elaboration when it ends. If not, the process keeps all data, as one that elaborates a single
file does.
-/
@[extern "lean_is_shared_process_freeing"]
opaque isSharedProcessFreeing : BaseIO Bool

@[extern "lean_enable_shared_process"]
private opaque enableSharedProcessCore : BaseIO Unit

/-!
PROTOTYPE (request heaps). In a shared process, the Lean objects of one elaboration (a request)
can live in a heap of their own, which is destroyed as a whole when the request and its tasks have
finished; see `runtime/object.cpp`. The functions do nothing on a thread without a request.
-/

/-- Makes the calling thread start a request with a new heap. -/
@[extern "lean_request_begin"]
opaque requestBegin : BaseIO Unit

/-- Ends the request of the calling thread. Its heap is destroyed once its tasks have finished. -/
@[extern "lean_request_end"]
opaque requestEnd : BaseIO Unit

@[extern "lean_request_suspend"]
private opaque requestSuspend : BaseIO USize

@[extern "lean_request_resume"]
private opaque requestResume (token : USize) : BaseIO Unit

/--
Runs `x` with allocations in the main heap. Used for code whose results outlive the request, such
as initializers.
-/
def withMainHeap (x : IO α) : IO α := do
  let token ← requestSuspend
  try x finally requestResume token

/-- Returns the numbers of requests started and of request heaps destroyed. -/
@[extern "lean_request_stats"]
opaque requestStats : BaseIO (Nat × Nat)

private builtin_initialize runInitializersRef : IO.Ref Bool ← IO.mkRef false

/--
By default the `initialize` code is not executed when importing .olean files.
When this flag is set to `true`, the initializers are executed.
This method is meant to be used by the Lean frontend only.
Remark: it is not safe to run `initialize` code when using multiple threads.
Remark: Any loaded native Lean code must match its imported version. In particular,
  no two versions of the same module may be loaded when this flag is set.
  No native code may be loaded after its module has been imported.
Remark: Compacted module regions must not be freed when using this flag as the
  cached initializer results may reference objects in them.
Remark: The Lean frontend executes this method at startup time.
-/
@[export lean_enable_initializer_execution]
unsafe def enableInitializersExecution : BaseIO Unit :=
  runInitializersRef.set true

def isInitializerExecutionEnabled : BaseIO Bool :=
  runInitializersRef.get

/-- PROTOTYPE (shared build process). Switches this process to the mode of `isSharedProcess`. -/
unsafe def enableSharedProcess : BaseIO Unit := do
  enableSharedProcessCore
  enableInitializersExecution

private builtin_initialize initializingModuleRef : IO.Ref (Option Name) ← IO.mkRef none

/--
PROTOTYPE (shared build process). Returns the imported module whose `[init]` declarations are
running, if any. Registries of process-global state record it so that, in a shared process, an
environment sees only what the modules it imports have registered.
-/
def getInitializingModule? : BaseIO (Option Name) :=
  initializingModuleRef.get

/-- Runs `x`, the initializers of `mod`, which must hold the initializer lock. -/
def withInitializingModule (mod : Name) (x : IO α) : IO α := do
  let old ← initializingModuleRef.swap (some mod)
  try x finally initializingModuleRef.set old

/--
We say Lean is "initializing" when it is executing `builtin_initialize` declarations or importing modules.
Recall that Lean executes `initialize` declarations while importing modules.
-/
def initializing : BaseIO Bool :=
  IO.initializing <||> (· > 0) <$> importingRef.get

/--
Execute `x` with "importing" flag turned on.
When the "importing" flag is set to true, we allow user-extensions defined with
the `initialize` command to update global references.
IMPORTANT: There is no semaphore controlling the access to these global references.
We assume these global references are updated by a single execution thread.
This is true in the Lean frontend where we process the `import` commands at the beginning
of the execution only. Users must make sure that when `importModules` is used, there is only
one execution thread accessing the global references.
-/
def withImporting (x : IO α) : IO α :=
  try
    importingRef.modify (· + 1)
    x
  finally
    if (← isSharedProcess) then
      -- Other threads may be importing as well, and the next import needs the initializers again.
      importingRef.modify (· - 1)
    else
      importingRef.set 0
      runInitializersRef.set false

/--
Toggle the "importing" flag.

This is intended for C code that needs to emulate multiple `withImporting` calls.
As with `withImporting`, users must make sure there is only one execution thread accessing
the global references.
-/
@[export lean_set_initializing]
private def setInitializing (initializing : Bool) : BaseIO Unit :=
  importingRef.set (if initializing then 1 else 0)

end Lean
