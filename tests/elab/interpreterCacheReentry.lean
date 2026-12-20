module

meta import Lean.CoreM

/-!
Regression test for #17253. Dropping a cached promise can synchronously reenter the
interpreter, both when replacing the cache and when finalizing a worker thread.
-/

open Lean

meta section

-- Each interpreter cache owns a distinct promise. Its result task does not keep it alive.
@[noinline] unsafe def promise : IO.Promise Unit := unsafeBaseIO IO.Promise.new

@[noinline] unsafe def onDrop (_ : Option Unit) : BaseIO (Task (Option Unit)) :=
  pure promise.result?

unsafe def mkCallback (env : Environment) : IO (Option Unit → BaseIO (Task (Option Unit))) :=
  IO.ofExcept <| env.evalConst (Option Unit → BaseIO (Task (Option Unit))) {} ``onDrop

unsafe def checkReplacement : CoreM Unit := do
  let old := (← getEnv).setMainModule `Old
  let new := (← getEnv).setMainModule `New
  -- Run the callback in the same environment as the incoming cache.
  let callback ← mkCallback new
  let p ← IO.ofExcept <| old.evalConst (IO.Promise Unit) {} ``promise
  let t ← BaseIO.mapTask callback p.result? (sync := true)
  if ← IO.hasFinished t then throwError "old cache released too early"
  let q ← IO.ofExcept <| new.evalConst (IO.Promise Unit) {} ``promise
  unless ← IO.hasFinished t do throwError "old cache was not released"
  unless ptrEq (← IO.wait t) q.result? do throwError "callback missed the incoming cache"

#eval checkReplacement

-- Force the promise on the worker, after the task has started.
@[noinline] unsafe def registerCallback (f : Option Unit → BaseIO (Task (Option Unit))) :
    BaseIO (Task (Task (Option Unit))) :=
  BaseIO.mapTask f promise.result? (sync := true)

unsafe def checkThreadExit : CoreM Unit := do
  let f ← mkCallback ((← getEnv).setMainModule `Callback)
  let worker ← BaseIO.asTask (prio := .dedicated) (registerCallback f)
  let callback ← IO.wait worker
  let result ← IO.wait callback
  unless ← IO.hasFinished result do
    throwError "callback left a cache on the exiting thread"

#eval checkThreadExit
