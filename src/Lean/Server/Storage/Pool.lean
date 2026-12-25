/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Std.Data.TreeMap.Basic
public import Std.Sync.Mutex
public import Init.Data.String.Compare
public import Lean.Server.ServerTask
import Init.While

/-!
# Pool

A pool keeps idle resources, for example database connections, by a key such as a file path. The
next user of the same key reuses an idle resource instead of opening a new one. Each resource can
hold state that costs memory, for example a page cache, so idle resources close after a while.
-/

namespace Lean.Server.Storage

variable {Resource : Type}

/-- An idle resource of a pool. -/
public structure IdleResource (Resource : Type) where
  /-- A resource that no user holds and that a pool keeps, for example a database connection. -/
  resource : Resource
  /--
  The time when the idle resource `IdleResource.resource` came back to its pool, as `IO.monoMsNow`
  gives it.
  -/
  returnedAt : Nat

/--
A pool of idle resources of type `Resource` by key. Safe to use from many threads.

The pool holds only idle resources: a user takes a resource out of the pool and gives it back
afterwards, so no two users share one.
-/
public structure Pool (Resource : Type) where
  /-- The idle resources of the pool, by their key. -/
  idle : Std.Mutex (Std.TreeMap String (Array (IdleResource Resource)))
  /-- Closes a resource that the pool does not keep. -/
  closeResource : Resource → BaseIO Unit
  /-- The largest number of idle resources that the pool keeps for each key. -/
  maxIdle : Nat

namespace Pool

/--
An empty pool that closes resources with `closeResource` and keeps up to `maxIdle` idle resources
for each key.
-/
public def new (closeResource : Resource → BaseIO Unit) (maxIdle : Nat)
    : BaseIO (Pool Resource) := do
  return { idle := ← Std.Mutex.new {}, closeResource, maxIdle }

/-- Takes the idle resource of `key` that was returned last, if there is one. -/
public def take? (p : Pool Resource) (key : String) : BaseIO (Option Resource) :=
  p.idle.atomically do
    modifyGet fun idle =>
      match idle[key]?.bind (·.back?) with
      | some r => (some r.resource, idle.modify key (·.pop))
      | none => (none, idle)

/--
Gives `resource` back to the pool `p` for `key`. Closes `resource` instead if `p` already keeps
`Pool.maxIdle` idle resources of `key`.
-/
public def give (p : Pool Resource) (key : String) (resource : Resource) : BaseIO Unit := do
  let r : IdleResource Resource := { resource, returnedAt := ← IO.monoMsNow }
  let isKept ←
    p.idle.atomically do
      modifyGet fun idle =>
        if (idle.getD key #[]).size < p.maxIdle then
          (true, idle.alter key fun resources? => some ((resources?.getD #[]).push r))
        else
          (false, idle)
  if !isKept then
    p.closeResource resource

/-- Closes the resources that have been idle for at least `maxIdleMs` milliseconds. -/
public def closeIdle (p : Pool Resource) (maxIdleMs : Nat) : BaseIO Unit := do
  let now ← IO.monoMsNow
  let expired ←
    p.idle.atomically do
      modifyGet fun idle => Id.run do
        let mut kept : Std.TreeMap String (Array (IdleResource Resource)) := {}
        let mut expired := #[]
        for (key, resources) in idle do
          let (old, recent) := resources.partition fun r => now - r.returnedAt ≥ maxIdleMs
          expired := expired ++ old
          if !recent.isEmpty then
            kept := kept.insert key recent
        return (expired, kept)
  -- Outside of the lock, so that a slow close does not block the users of the pool.
  for r in expired do
    p.closeResource r.resource

/--
Starts a dedicated task that closes the resources that have been idle for at least `maxIdleMs`
milliseconds, every `periodMs` milliseconds. A cancel of the task stops it when it wakes up next.
-/
public def startIdleTimer (p : Pool Resource) (maxIdleMs : Nat) (periodMs : UInt32)
    : BaseIO (ServerTask Unit) :=
  ServerTask.BaseIO.asTask do
    while !(← IO.checkCanceled) do
      IO.sleep periodMs
      if !(← IO.checkCanceled) then
        p.closeIdle maxIdleMs

section Testing

/-! Only tests use the declarations of this section. -/

/-- The number of idle resources in the pool. -/
public def size (p : Pool Resource) : BaseIO Nat :=
  p.idle.atomically do return ((← get).valuesArray.map (·.size)).sum

end Testing

end Pool

end Lean.Server.Storage
