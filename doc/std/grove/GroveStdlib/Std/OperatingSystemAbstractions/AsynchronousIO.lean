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

namespace AsynchronousIO

end AsynchronousIO

def asynchronousIO : Section where
  id := "asynchronous-io"
  title := "Asynchronous I/O"
  types := #[
    ``Std.Async.MonadAwait, ``Std.Async.MonadAsync, ``Std.Async.ETask, ``Std.Async.AsyncTask,
    ``Std.Async.MaybeTask, ``Std.Async.BaseAsync, ``Std.Async.EAsync, ``Std.Async.Async,
    ``Std.Async.Waiter, ``Std.Async.Selector, ``Std.Async.Selectable, ``Std.Async.Selectable.β,
    ``Std.Async.IO.AsyncRead, ``Std.Async.IO.AsyncWrite, ``Std.Async.IO.AsyncStream,
    ``Std.AnyAsyncStream, ``Std.StreamMap, ``Std.Async.Sleep, ``Std.Async.Interval,
    ``Std.Async.ContextAsync, ``Std.Async.Signal, ``Std.Async.Signal.Waiter,
    ``Std.Async.Watchdog
  ]

end GroveStdlib.Std.OperatingSystemAbstractions