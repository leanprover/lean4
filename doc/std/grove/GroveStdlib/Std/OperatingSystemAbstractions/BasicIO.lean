/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.OperatingSystemAbstractions

namespace BasicIO

end BasicIO

def basicIO : Section where
  id := "basic-io"
  title := "Basic I/O"
  types := #[
    ``ST.Out, ``ST, ``EST.Out, ``EST, ``STWorld, ``ST.Ref, ``IO.Error, ``IO.RealWorld, ``BaseIO,
    ``EIO, ``IO, ``IO.FS.Stream, ``IO.Ref, ``IO.FS.Stream.Buffer
  ]

end GroveStdlib.Std.OperatingSystemAbstractions