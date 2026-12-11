/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Std
import Grove.Framework
import GroveStdlib.Common.Section
import GroveStdlib.Std.CoreTypesAndOperations.Containers.AssociativeContainers
import GroveStdlib.Std.CoreTypesAndOperations.Containers.SequentialContainers

open Grove.Framework Widget

namespace GroveStdlib.Std.CoreTypesAndOperations

namespace Containers

namespace PersistentDataStructures

end PersistentDataStructures

def slices : Section where
  id := "slices"
  title := "Slices"
  types := #[
    ``Std.Slice, ``Std.Slice.Self, ``Std.Slice.SliceSize, ``Std.Slice.LawfulSliceSize, ``Subarray,
    ``Std.Rcc.Sliceable, ``Std.Rco.Sliceable, ``Std.Rci.Sliceable, ``Std.Roc.Sliceable,
    ``Std.Roo.Sliceable, ``Std.Roi.Sliceable, ``Std.Ric.Sliceable, ``Std.Rio.Sliceable,
    ``Std.Rii.Sliceable, ``SubarrayIterator, ``ListSlice, ``ByteSlice
  ]

def persistentDataStructures : Section where
  id := "persistent-data-structures"
  title := "Persistent data structures"
  types := #[]

end Containers

def containers : Section where
  id := "containers"
  title := "Containers"
  types := #[]
  subsections := #[
    Containers.sequentialContainers,
    Containers.slices,
    Containers.associativeContainers,
    Containers.persistentDataStructures
  ]

end GroveStdlib.Std.CoreTypesAndOperations
