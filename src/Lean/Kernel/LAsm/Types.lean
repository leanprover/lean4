module

@[expose] public section

namespace LAsm

inductive AluWidth | W32 | W64 deriving DecidableEq, Repr
inductive AddrWidth | W32 | W64 deriving DecidableEq, Repr
inductive NarrowWidth | W8 | W16 deriving DecidableEq, Repr
-- inductive VecWidth | W128 | W256 | W512 deriving DecidableEq, Repr
inductive FloatFmt | Fp32 | Fp64 deriving DecidableEq, Repr
inductive DataWidth
  | alu : AluWidth → DataWidth
  -- | vec : VecWidth → DataWidth
deriving DecidableEq, Repr
inductive MemWidth
  | narrow : NarrowWidth → MemWidth
  | data : DataWidth → MemWidth
deriving DecidableEq, Repr
inductive Align
  | mem : MemWidth → Align
deriving DecidableEq, Repr
inductive ExtMode | zext | sext deriving DecidableEq, Repr

@[simp, reducible]
def ExtMode.extend {w : Nat} : ExtMode → (n : Nat) → BitVec w → BitVec n
  | .zext, n, v => v.zeroExtend n
  | .sext, n, v => v.signExtend n
inductive Width
  | W1
  | data : DataWidth → Width
deriving DecidableEq, Repr

instance : Coe AluWidth DataWidth where coe := DataWidth.alu
-- instance : Coe VecWidth DataWidth where coe := DataWidth.vec
instance : Coe NarrowWidth MemWidth where coe := MemWidth.narrow
instance : Coe DataWidth MemWidth where coe := MemWidth.data
instance : Coe MemWidth Align where coe := Align.mem
instance : Coe DataWidth Width where coe := Width.data

@[simp, reducible]
def AddrWidth.toAluWidth : AddrWidth → AluWidth
  | .W32 => .W32
  | .W64 => .W64

instance : Coe AddrWidth AluWidth where coe := AddrWidth.toAluWidth

@[simp, reducible]
def FloatFmt.toAluWidth : FloatFmt → AluWidth
  | .Fp32 => .W32
  | .Fp64 => .W64

instance : Coe FloatFmt AluWidth where coe := FloatFmt.toAluWidth

inductive Ty : Type
| bits : Width → Ty
deriving DecidableEq, Repr

instance : Coe Width Ty where coe := Ty.bits

@[simp, reducible]
def AluWidth.bytes : AluWidth → Nat
  | .W32 => 4
  | .W64 => 8

@[simp, reducible]
def AluWidth.bits (w : AluWidth) : Nat := 8 * w.bytes

@[simp, reducible]
def AddrWidth.bytes (w : AddrWidth) : Nat := w.toAluWidth.bytes

@[simp, reducible]
def AddrWidth.bits (w : AddrWidth) : Nat := 8 * w.bytes

@[simp, reducible]
def NarrowWidth.bytes : NarrowWidth → Nat
  | .W8 => 1
  | .W16 => 2

@[simp, reducible]
def NarrowWidth.bits (w : NarrowWidth) : Nat := 8 * w.bytes

/-
@[simp, reducible]
def VecWidth.bytes : VecWidth → Nat
  | .W128 => 16
  | .W256 => 32
  | .W512 => 64

@[simp, reducible]
def VecWidth.bits (w : VecWidth) : Nat := 8 * w.bytes
-/

@[simp, reducible]
def DataWidth.bytes : DataWidth → Nat
  | .alu w => w.bytes
  -- | .vec w => w.bytes

@[simp, reducible]
def DataWidth.bits (w : DataWidth) : Nat := 8 * w.bytes

unif_hint (w : AluWidth) where w =?= .W32 ⊢ Nat.mul 8 w.bytes =?= 32
unif_hint (w : AluWidth) where w =?= .W64 ⊢ Nat.mul 8 w.bytes =?= 64
unif_hint (w : AluWidth) where w =?= .W32 ⊢ Nat.mul 8 (DataWidth.alu w).bytes =?= 32
unif_hint (w : AluWidth) where w =?= .W64 ⊢ Nat.mul 8 (DataWidth.alu w).bytes =?= 64
unif_hint (w : AddrWidth) where w =?= .W32 ⊢ w.toAluWidth =?= .W32
unif_hint (w : AddrWidth) where w =?= .W64 ⊢ w.toAluWidth =?= .W64
unif_hint (w : AddrWidth) where w =?= .W32 ⊢ Nat.mul 8 w.toAluWidth.bytes =?= 32
unif_hint (w : AddrWidth) where w =?= .W64 ⊢ Nat.mul 8 w.toAluWidth.bytes =?= 64
unif_hint (w : AddrWidth) where w =?= .W32 ⊢ Nat.mul 8 (DataWidth.alu w.toAluWidth).bytes =?= 32
unif_hint (w : AddrWidth) where w =?= .W64 ⊢ Nat.mul 8 (DataWidth.alu w.toAluWidth).bytes =?= 64

@[simp, reducible]
def MemWidth.bytes : MemWidth → Nat
  | .narrow w => w.bytes
  | .data w => w.bytes

@[simp, reducible]
def MemWidth.bits (w : MemWidth) : Nat := 8 * w.bytes

@[simp, reducible]
def Align.bytes : Align → Nat
  | .mem w => w.bytes

@[simp, reducible]
def Width.bits : Width → Nat
  | .W1 => 1
  | .data w => w.bits

@[simp, reducible]
def Ty.width : Ty → Nat
  | .bits w => w.bits

@[reducible]
def Ty.Interp (t : Ty) : Type := BitVec t.width

abbrev Ty.bool : Ty := .bits .W1
abbrev Ty.u32 : Ty := .bits (.data (.alu .W32))
abbrev Ty.u64 : Ty := .bits (.data (.alu .W64))

@[reducible]
def vars (var: Ty → Type) (l : List Ty) : Type :=
  match l with
  | .cons t ts => var t × vars var ts
  | .nil => Unit

abbrev FnTy := List Ty × List Ty
def fns (fn: List Ty → List Ty → Type) (l : List FnTy) : Type :=
  match l with
  | .cons (argts, t_r) ts => fn argts t_r × fns fn ts
  | .nil => Unit

structure Var where
  val : Ty → Type
  label : List Ty → Type
  fn : List Ty → List Ty → Type

abbrev Var.unit : Var where
  val := fun _ => Unit
  label := fun _ => Unit
  fn := fun _ _ => Unit

end LAsm
