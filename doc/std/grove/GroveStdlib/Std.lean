/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import GroveStdlib.Std.CoreTypesAndOperations
import GroveStdlib.Std.LanguageConstructs
import GroveStdlib.Std.Libraries
import GroveStdlib.Std.OperatingSystemAbstractions
import GroveStdlib.Std.TypeCoverage

open Grove.Framework Widget

namespace GroveStdlib

namespace Std

def introduction : Node :=
  .text ⟨"introduction", "Welcome to the interactive Lean standard library outline!"⟩

end Std

def sections : Array Section := #[
  Std.coreTypesAndOperations,
  Std.languageConstructs,
  Std.libraries,
  Std.operatingSystemAbstractions
]

def std : Node :=
  Section.toNode {
    id := "stdlib"
    title := "The Lean standard library"
    types := #[]
    content := #[Std.introduction]
    subsections := sections.push (Std.TypeCoverage.typeCoverageSection sections)
  }

end GroveStdlib
