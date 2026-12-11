/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section
import GroveStdlib.Std.Libraries.DateAndTime
import GroveStdlib.Std.Libraries.Http
import GroveStdlib.Std.Libraries.ProgramVerification
import GroveStdlib.Std.Libraries.RandomNumbers

open Grove.Framework Widget

namespace GroveStdlib.Std

namespace Libraries

end Libraries

def libraries : Section where
  id := "libraries"
  title := "Libraries"
  types := #[]
  subsections := #[
    Libraries.dateAndTime,
    Libraries.randomNumbers,
    Libraries.programVerification,
    Libraries.http
  ]

end GroveStdlib.Std
