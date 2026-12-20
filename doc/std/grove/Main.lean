/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import GroveStdlib.Project

def main (args : List String) : IO UInt32 :=
  Grove.Framework.main GroveStdlib.project GroveStdlib.imports args
