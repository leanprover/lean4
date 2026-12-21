/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Std.Time
public import Std.Internal.UV.UDP
public import Std.Async.Select

public section

namespace Std
namespace Async
namespace UDP

open Std.Net

/--
Represents a UDP socket.
-/
structure Socket where
  private ofNative ::
    native : Internal.UV.UDP.Socket

/--
Membership type for multicast operations.
-/
inductive Membership
  | leaveGroup
  | enterGroup

namespace Socket

/--
Creates a new UDP socket.
-/
@[inline]
def mk : IO Socket := do
  let native ← Internal.UV.UDP.Socket.new
  return Socket.ofNative native

/--
Binds the UDP socket to the given address. Address reuse is enabled for an explicit port, so
several sockets can bind the same address. Port 0 binds a port that no other socket holds.
-/
@[inline]
def bind (s : Socket) (addr : SocketAddress) : IO Unit :=
  s.native.bind addr

/--
Associates the UDP socket with the given address and port, so every message sent by this socket is
automatically sent to that destination.
-/
@[inline]
def connect (s : Socket) (addr : SocketAddress) : IO Unit :=
  s.native.connect addr

/--
Sends multiple data buffers through an UDP socket. The `addr` parameter specifies the destination
address. If `addr` is `none`, the data is sent to the default peer address set by `connect`.
Throws an `IO.Error.invalidArgument` if a buffer is 4 GiB or larger.
-/
@[inline]
def sendAll (s : Socket) (data : Array ByteArray) (addr : Option SocketAddress := none) : Async Unit :=
  Async.ofPromise <| s.native.send data addr

/--
Sends data through an UDP socket. The `addr` parameter specifies the destination address. If `addr`
is `none`, the data is sent to the default peer address set by `connect`. Throws an
`IO.Error.invalidArgument` if `data` is 4 GiB or larger.
-/
@[inline]
def send (s : Socket) (data : ByteArray) (addr : Option SocketAddress := none) : Async Unit :=
  Async.ofPromise <| s.native.send #[data] addr

/--
Receives data from an UDP socket. `size` is for the maximum bytes to receive.
The promise resolves when some data is available or an error occurs. If the socket
has not been previously bound with `bind`, it is automatically bound to `0.0.0.0`
(all interfaces) with a random port.
Furthermore calling this function in parallel with `recvSelector` is not supported.

A datagram larger than `size` is discarded in its entirety, and this throws an
`IO.Error.resourceExhausted` instead of returning a truncated prefix. The socket stays usable, so a
receive loop should catch that error per datagram, but stop on others: once `main` returns, every
receive fails with an error for which `IO.Error.isCanceled` holds, and a loop that retries it keeps
the program from ending.

Throws an `IO.Error.invalidArgument` if `size` is 0 or at least 4 GiB.
-/
@[inline]
def recv (s : Socket) (size : UInt64) : Async (ByteArray × Option SocketAddress) :=
  Async.ofPromise <| s.native.recv size

/--
Creates a `Selector` that resolves once `s` has data available, up to at most `size` bytes,
and provides that data. If the socket has not been previously bound with `bind`, it is
automatically bound to `0.0.0.0` (all interfaces) with a random port.
Calling this function does starts the data wait, only when it's used with `Selectable.one` or `combine`.
It must not be called in parallel with `recv`.

Fails with an `IO.Error.resourceExhausted` if the datagram is larger than `size`, and with an
`IO.Error.invalidArgument` if `size` is 0 or at least 4 GiB, like `recv`.
-/
def recvSelector (s : Socket) (size : UInt64) : Selector (ByteArray × Option SocketAddress) :=
 {
    tryFn := do
      let readableWaiter ← s.native.waitReadable

      if ← readableWaiter.isResolved then
        let res ← s.recv size
        return some res
      else
        s.native.cancelRecv
        return none
    registerFn waiter := do
      let readableWaiter ← s.native.waitReadable

      -- If we get cancelled the promise will be dropped so prepare for that
      discard <| IO.mapTask (t := readableWaiter.result?) fun res => do
        match res with
        | none => return ()
        | some res =>
          let lose := return ()
          let win promise := do
            try
              discard <| MonadExcept.ofExcept res
              let readPromise ← s.native.recv size
              discard <| BaseIO.mapTask (t := AsyncTask.ofPromise readPromise) promise.resolve
            catch e =>
              promise.resolve (.error e)
          waiter.race lose win

    unregisterFn := s.native.cancelRecv
  }

/--
Gets the local address of the UDP socket.
-/
@[inline]
def getSockName (s : Socket) : IO SocketAddress :=
  s.native.getSockName

/--
Gets the remote address of the UDP socket. On unconnected handles, it throws the `.invalidArgument`.
error.
-/
@[inline]
def getPeerName (s : Socket) : IO SocketAddress :=
  s.native.getPeerName

/--
Enables or disables broadcasting for the UDP socket.
-/
@[inline]
def setBroadcast (s : Socket) (enable : Bool) : IO Unit :=
  s.native.setBroadcast enable

/--
Enables or disables multicast loopback for the UDP socket.
-/
@[inline]
def setMulticastLoop (s : Socket) (enable : Bool) : IO Unit :=
  s.native.setMulticastLoop enable

/--
Sets the time-to-live (TTL) for multicast packets.
-/
@[inline]
def setMulticastTTL (s : Socket) (ttl : UInt32) : IO Unit :=
  s.native.setMulticastTTL ttl

/--
Sets the membership for joining or leaving a multicast group.
-/
@[inline]
def setMembership (s : Socket) (multicastAddr : IPAddr) (interfaceAddr : Option IPAddr) (membership : Membership) : IO Unit :=
  let membership := match membership with
    | .leaveGroup => 0
    | .enterGroup => 1
  s.native.setMembership multicastAddr interfaceAddr membership

/--
Sets the multicast interface for sending packets.
-/
@[inline]
def setMulticastInterface (s : Socket) (interfaceAddr : IPAddr) : IO Unit :=
  s.native.setMulticastInterface interfaceAddr

/--
Sets the TTL for outgoing packets.
-/
@[inline]
def setTTL (s : Socket) (ttl : UInt32) : IO Unit :=
  s.native.setTTL ttl

end Socket

end UDP
end Async
end Std
