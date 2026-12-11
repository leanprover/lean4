/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section
import GroveStdlib.Std.OperatingSystemAbstractions.AsynchronousIO
import GroveStdlib.Std.OperatingSystemAbstractions.BasicIO
import GroveStdlib.Std.OperatingSystemAbstractions.ConcurrencyAndParallelism
import GroveStdlib.Std.OperatingSystemAbstractions.EnvironmentFileSystemProcesses
import GroveStdlib.Std.OperatingSystemAbstractions.Locales
import GroveStdlib.Std.OperatingSystemAbstractions.Networking

open Grove.Framework Widget

namespace GroveStdlib.Std

namespace OperatingSystemAbstractions

end OperatingSystemAbstractions

def operatingSystemAbstractions : Section where
  id := "operating-system-abstractions"
  title := "Operating system abstractions"
  types := #[]
  subsections := #[
    OperatingSystemAbstractions.asynchronousIO,
    OperatingSystemAbstractions.basicIO,
    OperatingSystemAbstractions.concurrencyAndParallelism,
    OperatingSystemAbstractions.environmentFileSystemProcesses,
    OperatingSystemAbstractions.locales,
    OperatingSystemAbstractions.networking
  ]

end GroveStdlib.Std
