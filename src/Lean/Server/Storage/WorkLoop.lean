/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Std.Sync.Channel
public import Std.Data.TreeMap.Basic
public import Std.Data.TreeSet.Basic
public import Init.Data.String.Compare
public import Lean.Server.ServerTask
import Init.While

/-!
# Work loop

A work loop is one dedicated task that handles commands and works off a queue of items, each under
a key such as a module name.

- `WorkLoop.send` gives the task a command. The task handles all pending commands before the next
  batch of items.
- The queue holds at most one item for each key: a newer item replaces an older one, also one that
  waits for a retry. The next items of the keys that `WorkLoop.prioritize` names come first.
- The handler of a batch returns the items that are not ready yet. When no other item is left, the
  task waits `Config.retryDelayMs` milliseconds and takes them again. It drops an item after
  `Config.maxAttempts` attempts. The items of a batch whose handler throws come back in the same
  way.
- The task starts its work at `WorkLoop.start`, for example once it holds a lock. Until then, it
  drops commands, so `atStart` must cover what they would do, and `whenIdle` finishes at once.
- `WorkLoop.whenIdle` gives a task that finishes when the task is idle after all earlier messages:
  no command pending and an empty queue.

To use a loop, create it with `WorkLoop.new` and call `WorkLoop.run` in a dedicated task, with a
`setup` that gives the initial state of the owner, the handlers and the settings. The task runs
until `WorkLoop.stop`. Other threads use `send`, `start`, `whenIdle` and `stop`.

The task owns all state of the loop. Other threads only send it messages through a channel, so the
order of the messages decides what a message sees. The handlers run in `WorkLoop.M`, which holds the
queue and the state of the owner of the loop as values; the task passes both on from one handler
call to the next.
-/

namespace Lean.Server.Storage

variable {Command Item State : Type}

/-- An item of a work queue, with the number of earlier attempts. -/
public structure WorkItem (Item : Type) where
  /-- The key of this item in its work queue, which holds at most one item for each key. -/
  key : String
  /-- What the owner of a work loop put into its work queue under the key `WorkItem.key`. -/
  item : Item
  /--
  The number of earlier attempts of a work loop to process this queue item. The work loop drops the
  item after `WorkLoop.Config.maxAttempts` attempts.
  -/
  attempts : Nat := 0

/--
The queue of a work loop: at most one item for each key, the prioritized keys, and the items that
wait for a later attempt. A key has an item in at most one of `WorkQueue.ready` and
`WorkQueue.retries`.
-/
public structure WorkQueue (Item : Type) where
  /-- The items of the queue that its work loop can take in its next batches, by their key. -/
  ready : Std.TreeMap String (WorkItem Item)
  /--
  The keys whose next item in `WorkQueue.ready` the work loop of the queue takes before the items
  of other keys. A key leaves this set when the work loop takes its item.
  -/
  prioritizedKeys : Std.TreeSet String
  /--
  The items of the queue that wait for a later attempt, by their key. The work loop of the queue
  takes them again when no other item is left, after `WorkLoop.Config.retryDelayMs` milliseconds.
  -/
  retries : Std.TreeMap String (WorkItem Item)

/-- An empty queue. -/
def WorkQueue.empty : WorkQueue Item := { ready := {}, prioritizedKeys := {}, retries := {} }

/-- A message to the task of a work loop. -/
public inductive WorkLoop.Message (Command : Type) where
  /-- The command `c` for the task of a work loop (`WorkLoop.send`). -/
  | command (c : Command)
  /-- Lets the task of a work loop start its work (`WorkLoop.start`). -/
  | start
  /--
  Asks the task of a work loop to resolve `idle` at its next idle point (`WorkLoop.whenIdle`).
  -/
  | whenIdle (idle : IO.Promise Unit)

/-- A work loop with commands of type `Command`. Safe to use from many threads. -/
public structure WorkLoop (Command : Type) where
  /--
  The channel through which other threads send messages to the task of the work loop.
  `WorkLoop.stop` closes it.
  -/
  messages : Std.CloseableChannel (WorkLoop.Message Command)

/--
The monad of the handlers of a work loop: the state `State` of the owner of the loop, over the queue
of the loop. A handler that throws leaves both as they were before it.
-/
-- A `def`: instances for it apply only to it.
@[expose, implicit_reducible]
public def WorkLoop.M (Item State : Type) : Type → Type := StateT State (StateT (WorkQueue Item) IO)

namespace WorkLoop.M

variable {Item State : Type}

-- The instances are explicit, so that the compiler can inline them in other modules. With an
-- instance from `deriving`, each step of a `for` loop in this monad calls `bind` through a closure
-- and keeps its stack frames until the loop ends.

public instance : Monad (M Item State) :=
  inferInstanceAs (Monad (StateT State (StateT (WorkQueue Item) IO)))

public instance : MonadExceptOf IO.Error (M Item State) :=
  inferInstanceAs (MonadExceptOf IO.Error (StateT State (StateT (WorkQueue Item) IO)))

public instance : MonadControlT IO (M Item State) :=
  inferInstanceAs (MonadControlT IO (StateT State (StateT (WorkQueue Item) IO)))

-- The lift of the inner layer also makes the queue a state of the monad, and lifts actions of `IO`.

public instance : MonadStateOf State (M Item State) :=
  inferInstanceAs (MonadStateOf State (StateT State (StateT (WorkQueue Item) IO)))

public instance : MonadLift (StateT (WorkQueue Item) IO) (M Item State) :=
  inferInstanceAs
    (MonadLift (StateT (WorkQueue Item) IO) (StateT State (StateT (WorkQueue Item) IO)))

end WorkLoop.M

/-- What the task of a work loop does with commands and items. -/
public structure WorkLoop.Handlers (Command Item State : Type) where
  /--
  Runs once when the task of the work loop starts its work. It covers the commands that came before
  `WorkLoop.start`, which the task drops.
  -/
  atStart : WorkLoop.M Item State Unit
  /--
  Handles a command that the task of the work loop got (`WorkLoop.send`), for example by adding
  items to the queue of the work loop.
  -/
  handleCommand : Command → WorkLoop.M Item State Unit
  /--
  Processes a batch of items from the queue of the work loop and returns those that are not ready
  yet, which the task of the work loop tries again later (`WorkLoop.Config`). If this handler
  throws, the task logs the error and tries all items of the batch again later. The task then
  undoes the changes of the handler to the state of the owner of the work loop and to the queue,
  but not its effects in `IO`: a handler whose effects a later attempt must not repeat handles its
  errors itself.
  -/
  processBatch : Array (WorkItem Item) → WorkLoop.M Item State (Array (WorkItem Item))
  /--
  Handles an item that the task of the work loop drops after the last attempt to process it
  (`WorkLoop.Config.maxAttempts`).
  -/
  handleDroppedItem : WorkItem Item → WorkLoop.M Item State Unit
  /--
  Runs when no command is pending and the queue of the work loop is empty, before the task of the
  work loop goes idle. It must not add items: the task resolves the waiters of `WorkLoop.whenIdle`
  after it.
  -/
  beforeIdle : WorkLoop.M Item State Unit
  /--
  Logs the error of a failed command, batch or dropped item. It cannot fail, so these errors never
  end the task of the work loop.
  -/
  logError : IO.Error → BaseIO Unit

/-- The settings of a work loop. -/
public structure WorkLoop.Config where
  /--
  The largest number of queue items that the task of a work loop passes to
  `WorkLoop.Handlers.processBatch` in one batch.
  -/
  batchSize : Nat
  /--
  The time in milliseconds that the task of a work loop waits before it tries the queue items again
  that were not ready. The task waits only when no other item is left.
  -/
  retryDelayMs : UInt32
  /-- The number of attempts for one queue item after which the task of a work loop drops it. -/
  maxAttempts : Nat

/--
What the task of a work loop starts with: the initial state of the owner, the handlers and the
settings.
-/
public structure WorkLoop.Setup (Command Item State : Type) where
  /-- The initial state of the owner of the work loop, which its handlers read and change. -/
  state : State
  /-- What the task of the work loop does with commands and queue items. -/
  handlers : WorkLoop.Handlers Command Item State
  /-- The settings of the work loop. -/
  config : WorkLoop.Config

namespace WorkLoop

/-- A work loop whose task does not run yet. -/
public def new : BaseIO (WorkLoop Command) := do return { messages := ← Std.CloseableChannel.new }

/--
Sends the command `c` to the task of the work loop `l`. Before `WorkLoop.start` and after the task
stopped, the command has no effect.
-/
public def send (l : WorkLoop Command) (c : Command) : BaseIO Unit :=
  discard <| l.messages.send (.command c)

/--
Lets the task of the work loop `l` start its work. Until then, the task drops commands, and
`WorkLoop.whenIdle` finishes at once.
-/
public def start (l : WorkLoop Command) : BaseIO Unit := discard <| l.messages.send .start

/--
Stops the task of the work loop `l` after the command or batch that it handles: the commands and
items that still wait are dropped. Later commands have no effect, and `WorkLoop.whenIdle` finishes
at once.
-/
public def stop (l : WorkLoop Command) : BaseIO Unit := discard <| l.messages.close.toBaseIO

/--
A task that finishes when the task of the work loop `l` is idle after all earlier messages. It
finishes at once before `WorkLoop.start` and after the task of `l` stopped.
-/
public def whenIdle (l : WorkLoop Command) : BaseIO (ServerTask Unit) := do
  let idle ← IO.Promise.new
  let sent ← l.messages.send (.whenIdle idle)
  -- The send fails after the task stopped.
  return (ServerTask.mk sent).bindCheap fun
    | .ok () => .mk (idle.resultD ())
    | .error _ => .pure ()

/--
Adds `item` under `key` to the queue of the loop. It replaces an item of `key`, also one that waits
for a later attempt. Returns whether the queue had no item of `key`.
-/
public def addItem (key : String) (item : Item) : M Item State Bool :=
  modifyGetThe (WorkQueue Item) fun q => (
    ! q.ready.contains key && ! q.retries.contains key,
    { q with ready := q.ready.insert key { key, item }, retries := q.retries.erase key }
  )

/--
Puts the next item of each key in `keys` first in the queue of the loop, also if it arrives later.
-/
public def prioritize (keys : Array String) : M Item State Unit :=
  modifyThe (WorkQueue Item) fun q => {
    q with
    prioritizedKeys := q.prioritizedKeys.insertMany keys
  }

/--
Takes up to `n` items from the queue of the loop: first those of prioritized keys, then the others
in key order.
-/
def takeBatch (n : Nat) : M Item State (Array (WorkItem Item)) :=
  modifyGetThe (WorkQueue Item) fun q => Id.run do
    -- Takes the maps out of `q`, so that the erases change them in place.
    let { ready, prioritizedKeys, retries } := q
    let mut batch := #[]
    for key in prioritizedKeys do
      if batch.size ≥ n then
        break
      if let some w := ready[key]? then
        batch := batch.push w
    for (_, w) in ready do
      if batch.size ≥ n then
        break
      if ! prioritizedKeys.contains w.key then
        batch := batch.push w
    let keys := batch.map (·.key)
    return (
      batch,
      { ready := ready.eraseMany keys, prioritizedKeys := prioritizedKeys.eraseMany keys, retries }
    )

def handle (h : Handlers Command Item State) (c : Command) : M Item State Unit := do
  try h.handleCommand c catch e => h.logError e

/--
Puts `w` back into the queue of the loop for a later attempt, or drops `w` after its last attempt
and gives it to `WorkLoop.Handlers.handleDroppedItem` of `h`. Also drops `w` if the queue already
has a newer item of its key.
-/
def retryOrDrop (h : Handlers Command Item State) (config : Config) (w : WorkItem Item)
    : M Item State Unit := do
  if (← getThe (WorkQueue Item)).ready.contains w.key then
    return
  if w.attempts + 1 < config.maxAttempts then
    modifyThe (WorkQueue Item) fun q => {
      q with
      retries := q.retries.insert w.key { w with attempts := w.attempts + 1 }
    }
    return
  try h.handleDroppedItem w catch e => h.logError e

/--
Processes `batch` with `WorkLoop.Handlers.processBatch` of `h`, and puts the items of `batch` that
are not ready back for a later attempt, or all of them if this handler throws.
-/
def processItems (h : Handlers Command Item State) (config : Config) (batch : Array (WorkItem Item))
    : M Item State Unit := do
  let notReady ←
    try
      h.processBatch batch
    catch e =>
      h.logError e
      pure batch
  for w in notReady do
    retryOrDrop h config w

/--
Waits for `WorkLoop.start` of the loop `l`. Until then, drops commands and answers
`WorkLoop.whenIdle` at once. Returns `false` if the channel of `l` closed, also after a
`WorkLoop.start` that came before `WorkLoop.stop`.
-/
partial def waitForStart (l : WorkLoop Command) : BaseIO Bool := do
  match ← l.messages.sync.recv with
  | none => return false
  | some .start => return !(← l.messages.isClosed)
  | some (.command _) => waitForStart l
  | some (.whenIdle idle) =>
    idle.resolve ()
    waitForStart l

def dispatch
    (l : WorkLoop Command) (h : Handlers Command Item State)
    (waiters : IO.Ref (Array (IO.Promise Unit)))
    : Message Command → M Item State Unit
  | .command c => do
    -- After `stop`, the channel still gives the commands that it holds.
    if !(← l.messages.isClosed) then
      handle h c
  | .start => pure ()
  | .whenIdle idle => waiters.modify (·.push idle)

partial def work
    (l : WorkLoop Command) (h : Handlers Command Item State) (config : Config)
    (waiters : IO.Ref (Array (IO.Promise Unit)))
    : M Item State Unit := do
  if ← l.messages.isClosed then
    return
  repeat
    let some msg ← l.messages.tryRecv
      | break
    dispatch l h waiters msg
  let batch ← takeBatch config.batchSize
  if !batch.isEmpty then
    processItems h config batch
    work l h config waiters
  else if !(← getThe (WorkQueue Item)).retries.isEmpty then
    IO.sleep config.retryDelayMs
    modifyThe (WorkQueue Item) fun q => {
      q with
      ready := q.ready.insertMany q.retries
      retries := {}
    }
    work l h config waiters
  else
    h.beforeIdle
    for idle in ← waiters.swap #[] do
      idle.resolve ()
    let some msg ← l.messages.sync.recv
      | return
    dispatch l h waiters msg
    work l h config waiters

/--
Runs the task of the loop `l` in the current task until `WorkLoop.stop`. Call it once for a loop.
The task waits for `WorkLoop.start`, gets the initial state of the owner and the handlers from
`setup`, runs `WorkLoop.Handlers.atStart`, and then works: pending commands first, then batches of
items, then retries, and the idle point when nothing is left. An error of `setup`,
`WorkLoop.Handlers.atStart` or `WorkLoop.Handlers.beforeIdle` ends the task, and `WorkLoop.run`
throws it: `WorkLoop.whenIdle` then finishes, and later commands have no effect.
-/
public def run (l : WorkLoop Command) (setup : IO (Setup Command Item State)) : IO Unit := do
  -- The `whenIdle` promises of the work phase until the next idle point. `finally` must see them
  -- also after an error, so they are in a reference that only this task uses.
  let waiters ← IO.mkRef #[]
  try
    if !(← waitForStart l) then
      return
    let { state, handlers := h, config } ← setup
    discard <| StateT.run (StateT.run (startAndWork h config waiters) state) .empty
  finally
    discard <| l.messages.close.toBaseIO
    for idle in ← waiters.get do
      idle.resolve ()
    repeat
      let some msg ← l.messages.tryRecv
        | break
      if let .whenIdle idle := msg then
        idle.resolve ()
where
  /--
  Runs `WorkLoop.Handlers.atStart` of `h`, and then works until `WorkLoop.stop` of the loop `l`.
  -/
  startAndWork
      (h : Handlers Command Item State) (config : Config)
      (waiters : IO.Ref (Array (IO.Promise Unit)))
      : M Item State Unit := do
    h.atStart
    work l h config waiters

section Testing

/-! Only tests use the declarations of this section. -/

/--
Removes the item of `key` from the queue of the loop, also one that waits for a later attempt.
Returns whether the queue had an item of `key`.
-/
public def removeItem (key : String) : M Item State Bool :=
  modifyGetThe (WorkQueue Item) fun q => (
    q.ready.contains key || q.retries.contains key,
    { q with ready := q.ready.erase key, retries := q.retries.erase key }
  )

end Testing

end WorkLoop

end Lean.Server.Storage
