/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
namespace Lean.Kernel.LAsm.Impl

inductive MemWidth : Type
  | W8 | W16 | W32 | W64
deriving DecidableEq

structure Align : Type where
  val : Fin 13
deriving DecidableEq

end Lean.Kernel.LAsm.Impl
