module

public import LAsm.Types

@[expose] public section

namespace LAsm.Impl

inductive Arg (val : Ty → Type) : Ty → Type
  | var {t : Ty} (v : val t) : Arg val t
  | imm {t : Ty} (c : t.Interp) : Arg val t

def Arg.eval : {t : Ty} → Arg Ty.Interp t → t.Interp
  | _, .var v => v
  | _, .imm c => c

def evalArgs : {ts : List Ty} → vars (Arg Ty.Interp) ts → vars Ty.Interp ts
  | [], () => ()
  | _ :: _, (a, as) => (a.eval, evalArgs as)

def varArgs {val : Ty → Type} : {ts : List Ty} → vars val ts → vars (Arg val) ts
  | [], () => ()
  | _ :: _, (v, vs) => (.var v, varArgs vs)

theorem evalArgs_varArgs : ∀ {ts : List Ty} (xs : vars Ty.Interp ts), evalArgs (varArgs xs) = xs
  | [], () => rfl
  | _ :: _, (_, xs) => congrArg (Prod.mk _) (evalArgs_varArgs xs)

inductive Op: List Ty → List Ty → Type
  | const {t} : t.Interp → Op [] [t]
  -- arithmetic
  | add {w : AluWidth} : Op [w, w] [w]
  | sub {w : AluWidth} : Op [w, w] [w]
  | mul {w : AluWidth} : Op [w, w] [w]
  | sdiv {w : AluWidth} : Op [w, w] [w]
  | neg {w : AluWidth} : Op [w] [w]
  | umulx {w : AluWidth} : Op [w, w] [w, w]
  | smulx {w : AluWidth} : Op [w, w] [w, w]
  | udiv {w : AluWidth} : Op [w, w] [w]
  | srem {w : AluWidth} : Op [w, w] [w]
  | urem {w : AluWidth} : Op [w, w] [w]
  | ashr {w : AluWidth} : Op [w, w] [w]
  | lshr {w : AluWidth} : Op [w, w] [w]
  | shl {w : AluWidth} : Op [w, w] [w]
  | rotl {w : AluWidth} : Op [w, w] [w]
  | rotr {w : AluWidth} : Op [w, w] [w]
  -- bitwise for all base types
  | or {t} : Op [t, t] [t]
  | xor {t} : Op [t, t] [t]
  | and {t} : Op [t, t] [t]
  -- float arithmetic
  | fadd {f : FloatFmt} : Op [f, f] [f]
  | fsub {f : FloatFmt} : Op [f, f] [f]
  | fmul {f : FloatFmt} : Op [f, f] [f]
  | fdiv {f : FloatFmt} : Op [f, f] [f]
  | ffma {f : FloatFmt} : Op [f, f, f] [f]
  | fsqrt {f : FloatFmt} : Op [f] [f]
  | fneg {f : FloatFmt} : Op [f] [f]
  | fabs {f : FloatFmt} : Op [f] [f]
  -- comparisons eq/ne for all types
  | eq {t} : Op [t, t] [.bool]
  | ne {t} : Op [t, t] [.bool]
  -- signed and unsigned int comparisons
  | sle {w : AluWidth} : Op [w, w] [.bool]
  | slt {w : AluWidth} : Op [w, w] [.bool]
  | sge {w : AluWidth} : Op [w, w] [.bool]
  | sgt {w : AluWidth} : Op [w, w] [.bool]
  | ule {w : AluWidth} : Op [w, w] [.bool]
  | ult {w : AluWidth} : Op [w, w] [.bool]
  | uge {w : AluWidth} : Op [w, w] [.bool]
  | ugt {w : AluWidth} : Op [w, w] [.bool]
  -- float comparisons
  | feq {f : FloatFmt} : Op [f, f] [.bool]
  | fne {f : FloatFmt} : Op [f, f] [.bool]
  | funo {f : FloatFmt} : Op [f, f] [.bool]
  | flt {f : FloatFmt} : Op [f, f] [.bool]
  | fle {f : FloatFmt} : Op [f, f] [.bool]
  | fgt {f : FloatFmt} : Op [f, f] [.bool]
  | fge {f : FloatFmt} : Op [f, f] [.bool]
  -- float extend and truncate
  | exts : Op [FloatFmt.Fp32] [FloatFmt.Fp64]
  | truncd : Op [FloatFmt.Fp64] [FloatFmt.Fp32]
  -- int extend and truncate
  | sext : Op [AluWidth.W32] [AluWidth.W64]
  | zext : Op [AluWidth.W32] [AluWidth.W64]
  | trunc : Op [AluWidth.W64] [AluWidth.W32]
  -- conversions between float and int
  | ftosi {f : FloatFmt} {w : AluWidth} : Op [f] [w]
  | ftoui {f : FloatFmt} {w : AluWidth} : Op [f] [w]
  | sitof {w : AluWidth} {f : FloatFmt} : Op [w] [f]
  | uitof {w : AluWidth} {f : FloatFmt} : Op [w] [f]
  -- copy
  | copy {t} : Op [t] [t]
  -- select
  | select {t} : Op [.bool, t, t] [t]
  -- counting operations
  | ctz {w : AluWidth} : Op [w] [w]
  | clz {w : AluWidth} : Op [w] [w]
  | popcnt {w : AluWidth} : Op [w] [w]
  -- add with carry / sub with borrow
  | addc {w : AluWidth} : Op [w, w, .bool] [w, .bool]
  | subb {w : AluWidth} : Op [w, w, .bool] [w, .bool]
  -- vector ops?

inductive MemOp : List Ty → List Ty → Type
  | load (aW : AluWidth) (mW : MemWidth) (dst : DataWidth) (ext : ExtMode := .zext) : MemOp [aW] [dst]
  | store (aW : AluWidth) (mW : MemWidth) (src : DataWidth) : MemOp [aW, src] []
  | prefetch (hint : UInt8) (aW : AluWidth) : MemOp [aW] []

def Op.Wp {ts : List Ty} : (argts : List Ty) → (op : Op argts ts) → (args : vars Ty.Interp argts) → (Q : vars Ty.Interp ts → Prop) → Prop
  | _, .const c, (), Q => Q (c, ())
  | _, .add, (a, b, ()), Q => Q (a + b, ())
  | _, .mul, (a, b, ()), Q => Q (a * b, ())
  | _, @Op.sdiv w, (a, b, ()), Q => b ≠ 0 ∧ ¬(a = BitVec.intMin w.bits ∧ b = -1) ∧ ∀ r, Q r
  | _, @Op.udiv _, (_, b, ()), Q => b ≠ 0 ∧ ∀ r, Q r
  | _, @Op.srem w, (a, b, ()), Q => b ≠ 0 ∧ ¬(a = BitVec.intMin w.bits ∧ b = -1) ∧ ∀ r, Q r
  | _, @Op.urem _, (_, b, ()), Q => b ≠ 0 ∧ ∀ r, Q r
  | _, @Op.shl w, (a, b, ()), Q => ∀ r, (b.toNat < w.bits → r = a <<< b.toNat) → Q (r, ())
  | _, .eq, (a, b, ()), Q => Q (if a = b then 1#1 else 0#1, ())
  | _, .ne, (a, b, ()), Q => Q (if a = b then 0#1 else 1#1, ())
  | _, _, _, Q => ∀ r, Q r

end LAsm.Impl
