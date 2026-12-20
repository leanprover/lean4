/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Order
import GroveStdlib.Common.Section

open Grove.Framework Widget
open GroveStdlib.Common

namespace GroveStdlib.Std.CoreTypesAndOperations

namespace Containers

namespace SequentialContainers

def sequentialContainerTypes : Array Lean.Name := #[
  ``List, ``Array, ``Vector, ``ByteArray, ``FloatArray
]

def orderInstances : Table .declaration .declaration .synthesis [()] where
  id := "sequential-container-order-instances"
  title := "Order instances on sequantial containers"
  rowsFrom := .constUnit (pure sequentialContainerTypes)
  columnsFrom := .constUnit (pure OrderClasses.orderClasses)
  cellData := .synthesis OrderClasses.orderClasses

end SequentialContainers

open SequentialContainers

def sequentialContainers : Section where
  id := "sequential-containers"
  title := "Sequential containers"
  types := #[
    ``List, ``Array, ``ByteArray, ``List.Lex, ``List.lt, ``List.le, ``List.Mem, ``List.Subset,
    ``List.Sublist, ``List.IsPrefix, ``List.IsSuffix, ``List.IsInfix, ``List.Pairwise, ``List.Nodup,
    ``List.Perm, ``Array.Mem, ``ByteArray.Iterator, ``Vector, ``Vector.Mem, ``Array.Perm,
    ``FloatArray, ``Std.Queue, ``Vector.Perm
  ]
  content := #[
    .table orderInstances
  ]

end Containers

end GroveStdlib.Std.CoreTypesAndOperations
