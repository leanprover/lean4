/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Std.Async
public import Std.Async.TCP
public import Std.Sync.CancellationToken
public import Std.Sync.Semaphore
public import Std.Http.Server.Config
public import Std.Http.Server.Handler
public import Std.Http.Server.Connection

public section

/-!
# HTTP Server

This module defines a simple, asynchronous HTTP/1.1 server implementation.

It provides the `Std.Http.Server` structure, which encapsulates all server state, and functions for
starting, managing, and gracefully shutting down the server.

The server runs entirely using `Async` and uses a shared `CancellationContext` to signal shutdowns.
Each active client connection is tracked, and the server automatically signals its shutdown
once all connections have closed.
-/

namespace Std.Http
open Std.Async TCP

set_option linter.all true

/--
The `Server` structure holds all state required to manage the lifecycle of an HTTP server, including
connection tracking and shutdown coordination.
-/
structure Server where

  /--
  The context used for shutting down all connections and the server.
  -/
  context : Std.CancellationContext

  /--
  Active HTTP connections
  -/
  activeConnections : Std.Mutex Nat

  /--
  Semaphore used to enforce the maximum number of simultaneous active connections.
  `none` means no connection limit.
  -/
  connectionLimit : Option Std.Semaphore

  /--
  Cancelled once the server has shut down, which every waiter observes. Its selector, unlike a
  task, can withdraw the waiter of a select that another case won.
  -/
  private shutdownDone : Std.CancellationToken

  /--
  Configuration of the server
  -/
  config : Std.Http.Config

  /--
  The local socket address the server is bound to. When `serve` is called with a port of `0`, this
  reflects the ephemeral port assigned by the OS rather than the requested address.
  `none` for servers constructed without an associated listening socket (e.g. `serveConnection`).
  -/
  localAddr : Option Net.SocketAddress := none

namespace Server

/--
Create a new `Server` structure with an optional configuration.
-/
def new (config : Std.Http.Config := {}) (localAddr : Option Net.SocketAddress := none) :
    IO Server := do
  let context ← Std.CancellationContext.new
  let activeConnections ← Std.Mutex.new 0
  let connectionLimit ←
    if config.maxConnections = 0 then
      pure none
    else
      some <$> Std.Semaphore.new config.maxConnections
  let shutdownDone ← Std.CancellationToken.new

  return { context, activeConnections, connectionLimit, shutdownDone, config, localAddr }

/--
Triggers cancellation of all requests and the accept loop in the server. This function should be used
in conjunction with `waitShutdown` to properly coordinate the shutdown sequence.
-/
@[inline]
def shutdown (s : Server) : Async Unit :=
  s.context.cancel .shutdown

/--
Waits for the server to shut down. Blocks until another task or async operation calls the `shutdown`
function and every connection has ended. Any number of tasks may wait, before or after the shutdown.
-/
@[inline]
def waitShutdown (s : Server) : Async Unit := do
  await (← s.shutdownDone.wait)

/--
Returns a `Selector` that waits for the server to shut down.
-/
@[inline]
def waitShutdownSelector (s : Server) : Selector Unit :=
  s.shutdownDone.selector

/--
Triggers cancellation of all requests and the accept loop, then waits for the server to fully shut down.
This is a convenience function combining `shutdown` and then `waitShutdown`.
-/
@[inline]
def shutdownAndWait (s : Server) : Async Unit := do
  s.context.cancel .shutdown
  s.waitShutdown

@[inline]
private def frameCancellation (s : Server) (releaseConnectionPermit : Bool := false)
    (action : ContextAsync α) : ContextAsync α := do
  s.activeConnections.atomically (modify (· + 1))
  try
    action
  finally
    if releaseConnectionPermit then
      if let some limit := s.connectionLimit then
        limit.release

    s.activeConnections.atomically do
      modify (· - 1)

      if (← get) = 0 ∧ (← s.context.isCancelled) then
        s.shutdownDone.cancel .shutdown

/--
Shuts the server down when `action` fails because the program is finishing, so that `waitShutdown`
returns once its connections have ended.
-/
@[inline]
private def shutdownOnCanceled (s : Server) (action : ContextAsync α) : ContextAsync α := do
  try
    action
  catch e =>
    if e.isCanceled then
      s.context.cancel .shutdown
    throw e

/--
Start a new HTTP/1.1 server on the given socket address. This function uses `Async` to handle tasks
and TCP connections, and returns a `Server` structure that can be used to cancel the server.
-/
def serve {σ : Type} [Handler σ]
    (addr : Net.SocketAddress)
    (handler : σ)
    (config : Config := {}) (backlog : UInt32 := 1024) : Async Server := do

  let server ← Socket.Server.mk
  server.bind addr
  server.listen backlog
  server.noDelay
  let localAddr ← server.getSockName

  let httpServer ← Server.new config (some localAddr)

  let runServer := do
    frameCancellation httpServer (action := shutdownOnCanceled httpServer do
      while true do
        let permitAcquired ←
          if let some limit := httpServer.connectionLimit then
            let permit ← limit.acquire
            await permit
            pure true
          else
            pure false

        let result ← Selectable.one #[
          .case (server.acceptSelector) (fun x => pure <| some x),
          .case (← ContextAsync.doneSelector) (fun _ => pure none)
        ]

        match result with
        | some client =>
          let extensions ← do
            match (← EIO.toBaseIO client.getPeerName) with
            | .ok addr => pure <| Extensions.empty.insert (Server.RemoteAddr.mk addr)
            | .error _ => pure Extensions.empty

          ContextAsync.background
            (frameCancellation httpServer (releaseConnectionPermit := permitAcquired)
              (action := do
                serveConnection client handler config extensions))
        | none =>
          if permitAcquired then
            if let some limit := httpServer.connectionLimit then
              limit.release
          break
    )

  background (runServer httpServer.context)

  return httpServer

end Std.Http.Server
