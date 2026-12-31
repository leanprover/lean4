/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
import all Lean.Kernel.LAsm.Impl.Types

/-! ### Forward-compatibility disclaimer

The inductive declarations in this file may be extended in the future.
The only reason their eliminators are public is that
these eliminators are used to define the interpretation of types,
which needs to be public, exposed, and reducible for ergonomics reasons.
Code or proofs that perform case analysis on any inductive type defined in this file
are not supported and may be broken by routine extension of the LAsm language.
-/

namespace Lean.Kernel.LAsm

/-! ### Compile-time parameters of operations -/

@[expose] public section

/-- Size parameter of an (integer) arithmetic or logical operation -/
inductive AluWidth | W32 | W64 deriving DecidableEq, Repr

/-- Size parameter of a memory address -/
inductive AddrWidth | W32 | W64 deriving DecidableEq, Repr

-- inductive VecWidth | W128 | W256 | W512 deriving DecidableEq, Repr
/-- Size parameter (exponent and mantissa) of an IEEE/wasm floating-point operation -/
inductive FloatFmt | Fp32 | Fp64 deriving DecidableEq, Repr

/-- Size parameter of an instruction data operand that can also be stored to memory -/
inductive DataWidth
  | alu : AluWidth → DataWidth
  -- | vec : VecWidth → DataWidth
deriving DecidableEq, Repr

abbrev DataWidth.W32 : DataWidth := .alu .W32
abbrev DataWidth.W64 : DataWidth := .alu .W64

/-- Size parameter of an instruction data operand -/
inductive Width
  | W1
  | data : DataWidth → Width
deriving DecidableEq, Repr

/-- Types of LAsm operands and registers -/
inductive Ty : Type
| bits : Width → Ty
deriving DecidableEq, Repr

end

public section

/-- Memory access widths (`8`, `16`, `32`, `64` bits, sealed for future vector widths). -/
structure MemWidth : Type where
  private mk ::
  private impl : Impl.MemWidth

def MemWidth.W8 : MemWidth := ⟨.W8⟩
def MemWidth.W16 : MemWidth := ⟨.W16⟩
def MemWidth.W32 : MemWidth := ⟨.W32⟩
def MemWidth.W64 : MemWidth := ⟨.W64⟩

def MemWidth.ofData (w : DataWidth) : MemWidth :=
  match w with
  | .alu .W32 => .W32
  | .alu .W64 => .W64

def MemWidth.bytes (w : MemWidth) : Nat :=
  match w.impl with
  | .W8 => 1
  | .W16 => 2
  | .W32 => 4
  | .W64 => 8

def MemWidth.bits (w : MemWidth) : Nat := 8 * w.bytes

end

@[expose] public section

/-- Resizing-policy parameter, used for loading data from memory -/
inductive ExtMode | zext | sext deriving DecidableEq, Repr

@[simp, reducible]
def ExtMode.extend {w : Nat} : ExtMode → (n : Nat) → BitVec w → BitVec n
  | .zext, n, v => v.zeroExtend n
  | .sext, n, v => v.signExtend n

@[simp, reducible]
def AddrWidth.toAluWidth : AddrWidth → AluWidth
  | .W32 => .W32
  | .W64 => .W64

@[simp, reducible]
def FloatFmt.toAluWidth : FloatFmt → AluWidth
  | .Fp32 => .W32
  | .Fp64 => .W64

instance : Coe AluWidth DataWidth where coe := DataWidth.alu
-- instance : Coe VecWidth DataWidth where coe := DataWidth.vec
instance : Coe DataWidth Width where coe := Width.data
instance : Coe AddrWidth AluWidth where coe := AddrWidth.toAluWidth
instance : Coe FloatFmt AluWidth where coe := FloatFmt.toAluWidth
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

end

public section

private def MemWidth.decEq (a b : MemWidth) : Decidable (a = b) :=
  if h : a.impl = b.impl then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse fun heq => h (congrArg MemWidth.impl heq)

private def MemWidth.repr (w : MemWidth) (_ : Nat) : Std.Format :=
  match w.impl with
  | .W8 => "MemWidth.W8"
  | .W16 => "MemWidth.W16"
  | .W32 => "MemWidth.W32"
  | .W64 => "MemWidth.W64"

@[no_expose] instance : DecidableEq MemWidth := MemWidth.decEq
@[no_expose] instance : Repr MemWidth := ⟨MemWidth.repr⟩

end

@[expose] public section

instance : Coe DataWidth MemWidth where coe := MemWidth.ofData

/-! ### Types of LAsm semantics -/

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

def fns.get {fn : List Ty → List Ty → Type} :
    {sig : List FnTy} → fns fn sig → (i : Fin sig.length) → fn sig[i].1 sig[i].2
  | (_, _) :: _, (f, _),  ⟨0, _⟩     => f
  | (_, _) :: _, (_, fs), ⟨n + 1, h⟩ => fns.get fs ⟨n, Nat.lt_of_succ_lt_succ h⟩

structure Var where
  val : Ty → Type
  label : List Ty → Type
  fn : List Ty → List Ty → Type

abbrev Var.unit : Var where
  val := fun _ => Unit
  label := fun _ => Unit
  fn := fun _ _ => Unit

abbrev Var.interp (L : List Ty → Type) (F : List Ty → List Ty → Type) : Var where
  val := Ty.Interp
  label := L
  fn := F

inductive Arg (var : Var) : Ty → Type
  | var {t : Ty} (v : var.val t) : Arg var t
  | imm {t : Ty} (c : t.Interp) : Arg var t

abbrev args (var : Var) (l : List Ty) : Type := vars (Arg var) l

def varArgs {var : Var} : {l : List Ty} → vars var.val l → args var l
  | [], () => ()
  | _ :: _, (v, vs) => (.var v, varArgs vs)

def Arg.eval {L : List Ty → Type} {F : List Ty → List Ty → Type} {t : Ty} :
    Arg (.interp L F) t → t.Interp
  | .var v => v
  | .imm c => c

def evalArgs {L : List Ty → Type} {F : List Ty → List Ty → Type} :
    {l : List Ty} → args (.interp L F) l → vars Ty.Interp l
  | [], () => ()
  | _ :: _, (a, as) => (a.eval, evalArgs as)

end

end Lean.Kernel.LAsm
