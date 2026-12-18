module

@[expose] public section

inductive AluWidth | W32 | W64 deriving DecidableEq, Repr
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
def FloatFmt.toAluWidth : FloatFmt → AluWidth
  | .Fp32 => .W32
  | .Fp64 => .W64

instance : Coe FloatFmt AluWidth where coe := FloatFmt.toAluWidth

inductive type : Type
| bits : Width → type
deriving DecidableEq, Repr

instance : Coe Width type where coe := type.bits

@[simp, reducible]
def AluWidth.bytes : AluWidth → Nat
  | .W32 => 4
  | .W64 => 8

@[simp, reducible]
def AluWidth.bits (w : AluWidth) : Nat := 8 * w.bytes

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
def type.width : type → Nat
  | .bits w => w.bits

@[reducible]
def type.Interp (t : type) : Type := BitVec t.width

abbrev type.bool : type := .bits .W1

@[reducible]
def vars (var: type → Type) (l : List type) : Type :=
  match l with
  | .cons t ts => var t × vars var ts
  | .nil => Unit

abbrev FnTy := List type × type
def fns (fn: List type → type → Type) (l : List FnTy) : Type :=
  match l with
  | .cons (argts, t_r) ts => fn argts t_r × fns fn ts
  | .nil => Unit

structure VarTy where
  var : type → Type
  label : List type → Type
  fn : List type → type → Type
