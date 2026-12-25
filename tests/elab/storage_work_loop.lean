import Lean.Server.Storage
import Lean.Server.Test.Basic

/-!
Tests the work loop of the storage utilities: dropped commands before `start`, commands before
batches, prioritized keys, retries, the idle point, a task that stops with an error, and `stop`. A
newer item replaces one that waits for a retry, and `removeItem` drops a waiting one; the state of
the owner goes from handler to handler. The task drops an item after its last attempt, and it tries
the items of a batch whose handler throws again, with the changes of the handler undone.
-/

open Lean Server Storage Test

/-- The settings of the tests, with short retry delays. -/
def config (batchSize : Nat) : WorkLoop.Config := {
  batchSize
  retryDelayMs := 10
  maxAttempts := 50
}

/-- Adds an item of each of `keys`. -/
def addItems (keys : Array String) : WorkLoop.M Unit Unit Unit := do
  for k in keys do
    discard <| WorkLoop.addItem k ()

/-- Handlers that add the items of each command and process them at once. -/
def simpleHandlers : WorkLoop.Handlers (Array String) Unit Unit := {
  atStart := pure ()
  handleCommand := addItems
  processBatch := fun _ => return #[]
  handleDroppedItem := fun _ => pure ()
  beforeIdle := pure ()
  logError := fun _ => pure ()
}

/-- Before `start`, the task drops commands, and `whenIdle` finishes at once. -/
def droppedBeforeStart : IO Unit := do
  let l ← WorkLoop.new (Command := Array String)
  let processed ← IO.mkRef (#[] : Array String)
  let h := {
    simpleHandlers with
    processBatch := fun ws => do
      processed.modify (· ++ ws.map (·.key))
      return #[]
  }
  l.send #["dropped"]
  discard <|
    IO.asTask (prio := .dedicated) (l.run (pure { state := (), handlers := h, config := config 2 }))
  (← l.whenIdle).wait
  IO.println s!"before the start: {← processed.get}"
  l.start
  l.send #["a"]
  (← l.whenIdle).wait
  IO.println s!"after the start: {← processed.get}"
  l.stop

in_test_run
/--
info: before the start: #[]
after the start: #[a]
-/
#guard_msgs in
#eval droppedBeforeStart

inductive Cmd where
  | add (keys : Array String)
  | prioritize (keys : Array String)
  | fail
deriving Inhabited

/--
The task handles all pending commands before its first batch, so prioritized keys come first. A
key that is not ready comes back in a later attempt, and a failing command is logged.
-/
def commandsAndBatches : IO Unit := do
  let l ← WorkLoop.new (Command := Cmd)
  let processed ← IO.mkRef (#[] : Array (String × Nat))
  let batches ← IO.mkRef (#[] : Array (Array String))
  let errors ← IO.mkRef 0
  let idle ← IO.mkRef 0
  -- `atStart` waits until the test sent its commands, so that all of them are pending.
  let gate ← IO.Promise.new
  let h : WorkLoop.Handlers Cmd Unit Unit := {
    atStart := discard <| IO.wait gate.result?
    handleCommand := fun
      | .add keys => addItems keys
      | .prioritize keys => WorkLoop.prioritize keys
      | .fail => throw <| .userError "failed"
    processBatch := fun ws => do
      batches.modify (·.push (ws.map (·.key)))
      let mut notReady := #[]
      for w in ws do
        -- The key "c" is ready only in its second attempt.
        if w.key == "c" && w.attempts == 0 then
          notReady := notReady.push w
        else
          processed.modify (·.push (w.key, w.attempts))
      return notReady
    handleDroppedItem := fun _ => pure ()
    beforeIdle := do idle.modify (· + 1)
    logError := fun _ => errors.modify (· + 1)
  }
  discard <|
    IO.asTask (prio := .dedicated) (l.run (pure { state := (), handlers := h, config := config 2 }))
  l.start
  l.send (.add #["a", "b", "c", "d", "e"])
  l.send (.prioritize #["d", "e"])
  l.send .fail
  gate.resolve ()
  (← l.whenIdle).wait
  IO.println s!"first batch: {((← batches.get)[0]?.getD #[]).qsort (· < ·)}"
  IO.println s!"processed with their attempts: {← processed.get}"
  IO.println s!"logged errors: {← errors.get}, idle points: {decide ((← idle.get) ≥ 1)}"
  l.send (.add #["f"])
  (← l.whenIdle).wait
  IO.println s!"a later command: {(← processed.get).back?}"
  l.stop

in_test_run
/--
info: first batch: #[d, e]
processed with their attempts: #[(d, 0), (e, 0), (a, 0), (b, 0), (c, 1)]
logged errors: 1, idle points: true
a later command: (some (f, 0))
-/
#guard_msgs in
#eval commandsAndBatches

/--
A task that stops with an error wakes up the waiters of `whenIdle`, and later waiters finish at
once.
-/
def endWithError : IO Unit := do
  let l ← WorkLoop.new (Command := Array String)
  let h := { simpleHandlers with beforeIdle := throw <| .userError "beforeIdle failed" }
  l.start
  l.send #["a"]
  let waiting ← l.whenIdle
  let run ←
    IO.asTask (prio := .dedicated) (l.run (pure { state := (), handlers := h, config := config 2 }))
  let result ←
    match ← IO.wait run with
    | .ok () => pure "no error"
    | .error e => pure (toString e)
  IO.println s!"the loop ends with: {result}"
  IO.println s!"waiter woken up: {← waiting.hasFinished}, later waiter: \
    {← (← l.whenIdle).hasFinished}"

in_test_run
/--
info: the loop ends with: beforeIdle failed
waiter woken up: true, later waiter: true
-/
#guard_msgs in
#eval endWithError

/--
`stop` ends the task after its current batch: the items that still wait are dropped, `whenIdle`
finishes at once, and later commands have no effect.
-/
def stopped : IO Unit := do
  let l ← WorkLoop.new (Command := Array String)
  let processed ← IO.mkRef (#[] : Array String)
  let inBatch ← IO.Promise.new
  let release ← IO.Promise.new
  let h := {
    simpleHandlers with
    processBatch := fun ws => do
      processed.modify (· ++ ws.map (·.key))
      inBatch.resolve ()
      discard <| IO.wait release.result?
      return #[]
  }
  let run ←
    IO.asTask (prio := .dedicated) (l.run (pure { state := (), handlers := h, config := config 1 }))
  l.start
  l.send #["a", "b"]
  discard <| IO.wait inBatch.result?
  l.stop
  release.resolve ()
  IO.println s!"run: {(← IO.wait run) matches .ok ()}, processed: {← processed.get}"
  l.send #["c"]
  IO.println s!"whenIdle after the stop: {← (← l.whenIdle).hasFinished}, processed: \
    {← processed.get}"

in_test_run
/--
info: run: true, processed: #[a]
whenIdle after the stop: true, processed: #[a]
-/
#guard_msgs in
#eval stopped

/-- `stop` also drops the commands that wait behind the command that the task handles. -/
def stopDuringCommand : IO Unit := do
  let l ← WorkLoop.new (Command := Array String)
  let processed ← IO.mkRef (#[] : Array String)
  let inCommand ← IO.Promise.new
  let release ← IO.Promise.new
  let h := {
    simpleHandlers with
    handleCommand := fun keys => do
      if keys == #["block"] then
        inCommand.resolve ()
        discard <| IO.wait release.result?
      else
        addItems keys
    processBatch := fun ws => do
      processed.modify (· ++ ws.map (·.key))
      return #[]
  }
  let run ←
    IO.asTask (prio := .dedicated) (l.run (pure { state := (), handlers := h, config := config 1 }))
  l.start
  l.send #["block"]
  l.send #["c"]
  discard <| IO.wait inCommand.result?
  l.stop
  release.resolve ()
  IO.println s!"run: {(← IO.wait run) matches .ok ()}, processed: {← processed.get}"

in_test_run
/-- info: run: true, processed: #[] -/
#guard_msgs in
#eval stopDuringCommand

/-- A `stop` after `start` but before the task took `start` ends the task before `setup`. -/
def stopBeforeWork : IO Unit := do
  let l ← WorkLoop.new (Command := Array String)
  let hasSetupRun ← IO.mkRef false
  l.start
  l.stop
  l.run do
    hasSetupRun.set true
    return { state := (), handlers := simpleHandlers, config := config 1 }
  IO.println s!"setup ran: {← hasSetupRun.get}"

in_test_run
/-- info: setup ran: false -/
#guard_msgs in
#eval stopBeforeWork

/-- A command of the retry test. -/
inductive RetryCmd where
  /-- Adds `item` under `key`. -/
  | add (key : String) (item : Nat)
  /-- Removes the item of `key`. -/
  | remove (key : String)
deriving Inhabited

/-- The state of the owner in the retry test. -/
structure RetryState where
  processed : Array (String × Nat) := #[]
  /-- The results of `WorkLoop.addItem`, in order. -/
  isNew : Array Bool := #[]

/-- Adds `item` under `key` and records whether the key was new. -/
def addRetryItem (key : String) (item : Nat) : WorkLoop.M Nat RetryState Unit := do
  let isNew ← WorkLoop.addItem key item
  modify fun s => { s with isNew := s.isNew.push isNew }

/--
A newer item replaces one that waits for its retry, and a removed waiting item does not run. A
waiting item counts as present for `addItem`.
-/
def retries : IO Unit := do
  let l ← WorkLoop.new (Command := RetryCmd)
  let result ← IO.mkRef ({} : RetryState)
  let gate ← IO.Promise.new
  let h : WorkLoop.Handlers RetryCmd Nat RetryState := {
    atStart := discard <| IO.wait gate.result?
    handleCommand := fun
      | .add key item => addRetryItem key item
      | .remove key => discard <| WorkLoop.removeItem key
    processBatch := fun ws => do
      let mut notReady := #[]
      for w in ws do
        -- An item 0 is not ready in its first attempt. The task handles the commands of the batch
        -- after it, while the item waits for its retry: a newer item of "x" arrives, and "y" is
        -- removed.
        if w.item == 0 && w.attempts == 0 then
          notReady := notReady.push w
          l.send (if w.key == "x" then .add "x" 7 else .remove w.key)
        else
          modify fun s => { s with processed := s.processed.push (w.key, w.item) }
      return notReady
    handleDroppedItem := fun _ => pure ()
    beforeIdle := do result.set (← get)
    logError := fun _ => pure ()
  }
  discard <|
    IO.asTask (prio := .dedicated) (l.run (pure { state := {}, handlers := h, config := config 1 }))
  l.start
  l.send (.add "x" 0)
  l.send (.add "y" 0)
  gate.resolve ()
  (← l.whenIdle).wait
  let r ← result.get
  IO.println s!"processed: {r.processed}, results of addItem: {r.isNew}"
  l.stop

in_test_run
/-- info: processed: #[(x, 7)], results of addItem: #[true, true, false] -/
#guard_msgs in
#eval retries

/-- The state of the owner in the failure test. -/
structure FailureState where
  processed : Array (String × Nat) := #[]
  dropped : Array (String × Nat) := #[]

/--
The task tries the items of a batch whose handler throws again, with the changes of the handler
undone, and logs the error. It drops an item that is never ready after its last attempt.
-/
def failures : IO Unit := do
  let l ← WorkLoop.new (Command := Array String)
  let result ← IO.mkRef ({} : FailureState)
  let errors ← IO.mkRef 0
  let gate ← IO.Promise.new
  let h : WorkLoop.Handlers (Array String) Unit FailureState := {
    atStart := discard <| IO.wait gate.result?
    handleCommand := fun keys => do
      for k in keys do
        discard <| WorkLoop.addItem k ()
    processBatch := fun ws => do
      let mut notReady := #[]
      for w in ws do
        modify fun s => { s with processed := s.processed.push (w.key, w.attempts) }
        -- "flaky" fails its batch in its first attempt, after a change that the task undoes.
        -- "never" is never ready.
        if w.key == "flaky" && w.attempts == 0 then
          throw <| .userError "batch failed"
        if w.key == "never" then
          notReady := notReady.push w
      return notReady
    handleDroppedItem := fun w =>
      modify fun s => { s with dropped := s.dropped.push (w.key, w.attempts) }
    beforeIdle := do result.set (← get)
    logError := fun _ => errors.modify (· + 1)
  }
  let config := { batchSize := 1, retryDelayMs := 1, maxAttempts := 3 }
  discard <| IO.asTask (prio := .dedicated) (l.run (pure { state := {}, handlers := h, config }))
  l.start
  l.send #["flaky", "never"]
  gate.resolve ()
  (← l.whenIdle).wait
  let r ← result.get
  let attemptsOf (key : String) := (r.processed.filter (·.1 == key)).map (·.2)
  IO.println s!"attempts that processed flaky: {attemptsOf "flaky"}, never: {attemptsOf "never"}"
  IO.println s!"dropped: {r.dropped}, logged errors: {← errors.get}"
  l.stop

in_test_run
/--
info: attempts that processed flaky: #[1], never: #[0, 1, 2]
dropped: #[(never, 2)], logged errors: 1
-/
#guard_msgs in
#eval failures
