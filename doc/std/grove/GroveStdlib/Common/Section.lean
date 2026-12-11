/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Grove.Framework

open Grove.Framework Widget

namespace GroveStdlib

/--
A section of the standard library outline.

Every section declares the types from `Init` and `Std` whose API it covers. The assertion
`GroveStdlib.Std.TypeCoverage.typeCoverage` checks that every such type is covered by some section.
-/
structure Section where
  id : String
  title : String
  /-- The types from `Init` and `Std` covered by this section (not including its subsections). -/
  types : Array Lean.Name
  /-- Widgets displayed before the subsections. -/
  content : Array Node := #[]
  subsections : Array Section := #[]

namespace Section

def typesText (s : Section) : Text where
  id := s.id ++ "-types"
  content := "Types covered in this section: " ++
    ", ".intercalate (s.types.toList.map (s!"`{·}`"))

def toNode (s : Section) : Node :=
  let types := if s.types.isEmpty then #[] else #[.text s.typesText]
  .section s.id s.title (types ++ s.content ++ s.subsections.map toNode)
decreasing_by cases s; decreasing_trivial

/--
All types covered by `s` or one of its subsections, together with the ID of the covering section.
-/
def coveredTypes (s : Section) : Array (Lean.Name × String) :=
  s.types.map (·, s.id) ++ s.subsections.flatMap coveredTypes
decreasing_by cases s; decreasing_trivial

end Section

end GroveStdlib
