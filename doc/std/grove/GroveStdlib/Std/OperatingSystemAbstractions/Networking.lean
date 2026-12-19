/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Std
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.OperatingSystemAbstractions

def networking : Section where
  id := "networking"
  title := "Networking"
  types := #[
    ``Std.Net.MACAddr, ``Std.Net.IPv4Addr, ``Std.Net.SocketAddressV4, ``Std.Net.IPv6Addr,
    ``Std.Net.SocketAddressV6, ``Std.Net.IPAddr, ``Std.Net.SocketAddress, ``Std.Net.AddressFamily,
    ``Std.Net.InterfaceAddress, ``Std.Async.TCP.Socket.Server, ``Std.Async.TCP.Socket.Client,
    ``Std.Async.UDP.Socket, ``Std.Async.UDP.Membership, ``Std.Async.DNS.NameInfo
  ]

end GroveStdlib.Std.OperatingSystemAbstractions
