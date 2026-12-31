module

namespace LAsm.Impl

inductive MemWidth : Type
  | W8 | W16 | W32 | W64
deriving DecidableEq

structure Align : Type where
  val : Fin 13
deriving DecidableEq

end LAsm.Impl
