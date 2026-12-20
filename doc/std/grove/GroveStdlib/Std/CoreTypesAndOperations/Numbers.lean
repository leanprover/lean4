/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Order
import GroveStdlib.Common.Section

open Grove.Framework Widget
open Std
open GroveStdlib.Common

namespace GroveStdlib.Std.CoreTypesAndOperations

namespace Numbers

def unboundedNumericTypes : Array Lean.Name := #[``Nat, ``Int]
def boundedNumericTypes : Array Lean.Name := #[
  ``Fin, ``BitVec,
  ``Int8, ``Int16, ``Int32, ``Int64, ``ISize,
  ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize
]
def float : Array Lean.Name := #[``Float]

def numericTypes : Array Lean.Name :=
  unboundedNumericTypes ++ boundedNumericTypes ++ float

def orderInstances : Table .declaration .declaration .synthesis [()] where
  id := "numeric-order-instances"
  title := "Order instances on numeric types"
  rowsFrom := .constUnit (pure numericTypes)
  columnsFrom := .constUnit (pure OrderClasses.orderClasses)
  cellData := .synthesis #[]

end Numbers

def numbers : Section where
  id := "numbers"
  title := "Numbers"
  types := #[
    ``Nat, ``Nat.le, ``Nat.lt, ``Fin, ``BitVec, ``UInt8, ``UInt8.lt, ``UInt8.le, ``UInt16, ``UInt32,
    ``UInt64, ``USize, ``NeZero, ``Int, ``Int.NonNeg, ``Int.le, ``Int.lt, ``Nat.hasNotBit,
    ``USize.lt, ``USize.le, ``Nat.Coprime, ``Nat.isPowerOfTwo, ``UInt16.lt, ``UInt16.le,
    ``UInt32.lt, ``UInt32.le, ``UInt64.lt, ``UInt64.le, ``Rat, ``Int8, ``Int16, ``Int32, ``Int64,
    ``ISize, ``Int8.lt, ``Int8.le, ``Int16.lt, ``Int16.le, ``Int32.lt, ``Int32.le, ``Int64.lt,
    ``Int64.le, ``ISize.lt, ``ISize.le, ``Float.Model.UnpackedFloat.Sign,
    ``Float.Model.UnpackedFloat, ``Float.Model.Format, ``Float.Model.Format.Valid,
    ``Float.Model.UnpackedFloat.Accuracy, ``Float.Model.UnpackedFloat.ExtendedMantissa,
    ``Float.Model, ``Float, ``Float32.Model, ``Float32, ``Dyadic, ``Nat.ExtendedGcdResult,
    ``BitVec.Bitblast.DivModState, ``BitVec.Bitblast.DivModArgs,
    ``BitVec.Bitblast.DivModState.Lawful, ``BitVec.Bitblast.DivModState.Poised
  ]
  content := #[.table Numbers.orderInstances]

end GroveStdlib.Std.CoreTypesAndOperations
