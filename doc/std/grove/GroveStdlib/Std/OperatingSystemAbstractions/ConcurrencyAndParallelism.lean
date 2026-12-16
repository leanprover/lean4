/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Std
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.OperatingSystemAbstractions

namespace ConcurrencyAndParallelism

def tasks : Section where
  id := "tasks"
  title := "Tasks"
  types := #[
    ``Task, ``Task.Priority, ``IO.TaskState, ``IO.Promise, ``IO.CancelToken
  ]

def synchronizationPrimitives : Section where
  id := "synchronization-primitives"
  title := "Synchronization primitives"
  types := #[
    ``Std.AtomicT, ``Std.BaseMutex, ``Std.Mutex, ``Std.Condvar, ``Std.BaseRecursiveMutex,
    ``Std.RecursiveMutex, ``Std.BaseSharedMutex, ``Std.SharedMutex, ``Std.Barrier,
    ``Std.Semaphore, ``Std.Notify, ``Std.CancellationReason, ``Std.CancellationToken,
    ``Std.CancellationContext, ``Std.Channel, ``Std.Channel.Sync, ``Std.CloseableChannel, ``Std.CloseableChannel.Sync,
    ``Std.CloseableChannel.Error, ``Std.CloseableChannel.Flavors, ``Std.Broadcast,
    ``Std.Broadcast.Receiver, ``Std.Broadcast.Sync, ``Std.Broadcast.Sync.Receiver,
    ``Std.Broadcast.Error
  ]

end ConcurrencyAndParallelism

def concurrencyAndParallelism : Section where
  id := "concurrency-and-parallelism"
  title := "Concurrency and parallelism"
  types := #[]
  subsections := #[
    ConcurrencyAndParallelism.tasks,
    ConcurrencyAndParallelism.synchronizationPrimitives
  ]

end GroveStdlib.Std.OperatingSystemAbstractions