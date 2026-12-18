module

public import Simple.Mem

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

section var

structure VarTy where
  var : type → Type
  label : List type → Type
  fn : List type → type → Type

variable (Var : VarTy)

structure Module.State where
  mem : Mem 64
  romem : Mem 64

structure Module.Env

structure Body.State where
  mem : Mem 64

structure Body.Env where
  romem : Mem 64

def FnWp (argts : List type) (t_r : type): Type :=
  Body.Env → Body.State → vars type.Interp argts → (Body.State → type.Interp t_r → Prop) → Prop

inductive Op: List type → List type → Type
  | const {t} : t.Interp → Op [] [t]
  -- arithmetic
  | add {w : AluWidth} : Op [w, w] [w]
  | sub {w : AluWidth} : Op [w, w] [w]
  | mul {w : AluWidth} : Op [w, w] [w]
  | div {w : AluWidth} : Op [w, w] [w]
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
  | sitof {f : FloatFmt} {w : AluWidth} : Op [w] [f]
  | uitof {f : FloatFmt} {w : AluWidth} : Op [w] [f]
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

inductive MemOp : List type → List type → Type
  | load (aW : AluWidth) (mW : MemWidth) (dst : DataWidth) (ext : ExtMode := .zext) : MemOp [aW] [dst]
  | store (aW : AluWidth) (mW : MemWidth) (src : DataWidth) : MemOp [aW, src] []
  | prefetch (hint : UInt8) (aW : AluWidth) : MemOp [aW] []

section body
variable (t : type)
inductive Body : Type
  | ret : Var.var t → Body
  | call : ∀ {l_d t'}, Var.fn l_d t' → vars Var.var l_d → (Var.var t' → Body) → Body
  | letin : ∀ {t' : List type} (l : List type), vars Var.var l → Op l t' → (vars Var.var t' → Body) → Body
  | memop : ∀ {t' : List type} (l : List type), vars Var.var l → MemOp l t' → (vars Var.var t' → Body) → Body
  | ite : Var.var .bool → Body → Body → Body
  | goto : ∀ {t'}, vars Var.var t' → Var.label t' → Body -- break/continue
  | loop : ∀ {t_c t_b : List type},
    vars Var.var t_c
    → (Var.label t_c → Var.label t_b → vars Var.var t_c → Body) -- support mutual goto blocks?
    → (vars Var.var t_b → Body)
    → Body
  | unreach : Body -- undefined behavior if executed
end body

section mod
variable (sig : List FnTy)
inductive FuncDef (argts : List type) (t_r : type) : Type
  | stackalloc (size : Var.var AluWidth.W64) (alignment : Align) : (Var.var AluWidth.W64 → FuncDef argts t_r) → FuncDef argts t_r
  | body : (vars Var.var argts → Body Var t_r) → FuncDef argts t_r

inductive Module : Type
  | letconst : ∀ {t'} (argts : List type), vars Var.var argts → Op argts t' → (vars Var.var t' → Module) → Module
  | letmemUninit (size : Var.var AluWidth.W64) (alignment : Align) : (Var.var AluWidth.W64 → Module) → Module
  | letmemLiteral (alignment : Align) : ByteArray → (Var.var AluWidth.W64 → Module) → Module
  | letromem (alignment : Align) : ByteArray → (Var.var AluWidth.W64 → Module) → Module
  | letfn : ∀ {t_r} (argts : List type), FuncDef Var argts t_r → (Var.fn argts t_r → Module) → Module
  | export_ : fns Var.fn sig → Module
end mod

abbrev BitVec.signed : BitVec n → Int := BitVec.toInt
abbrev BitVec.unsigned : BitVec n → Int := fun x => x.toNat

def Op.Wp {ts : List type} : (argts : List type) → (op : Op argts ts) → (args : vars type.Interp argts) → (Q : vars type.Interp ts → Prop) → Prop
  | _, .const c, (), Q => Q (c, ())
  | _, .add, (a, b, ()), Q => Q (a + b, ())
  | _, .mul, (a, b, ()), Q => Q (a * b, ())
  | _, @Op.div w, (a, b, ()), Q => b ≠ 0 ∧ ¬(a = BitVec.intMin w.bits ∧ b = -1) ∧ ∀ r, Q r
  | _, @Op.udiv _, (_, b, ()), Q => b ≠ 0 ∧ ∀ r, Q r
  | _, @Op.srem w, (a, b, ()), Q => b ≠ 0 ∧ ¬(a = BitVec.intMin w.bits ∧ b = -1) ∧ ∀ r, Q r
  | _, @Op.urem _, (_, b, ()), Q => b ≠ 0 ∧ ∀ r, Q r
  | _, @Op.shl w, (a, b, ()), Q => ∀ r, (b.toNat < w.bits → r = a <<< b.toNat) → Q (r, ())
  | _, .eq, (a, b, ()), Q => Q (if a = b then 1#1 else 0#1, ())
  | _, .ne, (a, b, ()), Q => Q (if a = b then 0#1 else 1#1, ())
  | _, _, _, Q => ∀ r, Q r

def MemOp.Wp {ts : List type} (env : Body.Env) (s : Body.State) :
    (argts : List type) → (op : MemOp argts ts) →
      (args : vars type.Interp argts) → (Q : Body.State → vars type.Interp ts → Prop) → Prop
  | _, .load _ mW dst ext, (a, ()), Q =>
    let addr := BitVec.zeroExtend 64 a
    ∃ bs, (s.mem.loadBytes addr mW.bytes = .some bs ∨ env.romem.loadBytes addr mW.bytes = .some bs) ∧
      Q s (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ())
  | _, .store _ mW _, (a, x, ()), Q =>
    let addr := BitVec.zeroExtend 64 a
    (s.mem.loadBytes addr mW.bytes).isSome ∧
      Q ⟨s.mem.storeBytes addr (Nat.toBytes mW.bytes x.toNat)⟩ ()
  | _, .prefetch _ _, (_, ()), Q => Q s ()

abbrev Pre : List type → Type := fun t => Body.Env → Body.State → vars type.Interp t → Prop

abbrev WpVar : VarTy := ⟨ type.Interp, Pre, FnWp ⟩

inductive Body.Wp {t : type} (env : Body.Env) : Body.State → (b : Body WpVar t) → (Q : Body.State → type.Interp t → Prop) → Prop
  | ret {state} {Q v} : Q state v → Wp env state (.ret v) Q
  | call {state f x k Q Q'} :
    f env state x Q' →
    (∀ state' r, Q' state' r → Wp env state' (k r) Q) →
    Wp env state (.call f x k) Q
  | letin {state} {t' k Q} {Q' : Body.State → vars type.Interp t' → Prop} {argts args op}:
    (op.Wp argts args (Q' state)) →
    (∀ x, Q' state x → Wp env state (k x) Q) →
    Wp env state (.letin argts args op k) Q
  | memop {state t' k Q} {Q' : Body.State → vars type.Interp t' → Prop} {argts args op}:
    (op.Wp env state argts args Q') →
    (∀ state' x, Q' state' x → Wp env state' (k x) Q) →
    Wp env state (.memop argts args op k) Q
  | ite {state} {c : BitVec 1} {Q e_t e_f} :
    (c = 1 → Wp env state e_t Q) →
    (c = 0 →  Wp env state e_f Q) →
    Wp env state (.ite c e_t e_f) Q
  | goto {state l Q arg} :
    l env state arg →
    Wp env state (.goto arg l) Q
  | loop {state} {Q} {t_b t_c : List type} {arg body after} (P_c : Pre t_c) (P_b : Pre t_b) :
    Wp env state ( body P_c P_b arg) Q →
    (∀ state' arg_c, P_c env state' arg_c → Wp env state' (@Body.loop WpVar t t_c t_b arg_c body after) Q) →
    (∀ state' arg_b, P_b env state' arg_b → Wp env state' (after arg_b) Q) →
    Wp env state (@Body.loop WpVar t t_c t_b arg body after) Q

def FuncDef.Wp {argts : List type} {t_r : type}
    (state : Module.State)
    (f : FuncDef WpVar argts t_r) (args : vars type.Interp argts)
    (Q' : Body.State → t_r.Interp → Prop) : Prop :=
  match f with
  | stackalloc size alignment k =>
    ∀ (a : BitVec 64) (b : ByteArray),
      a ≠ 0#64 →
      b.size = size.toNat →
      a.toNat % alignment.bytes = 0 →
      a.toNat + size.toNat < 2 ^ 64 →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      Wp ⟨state.mem.union mb, state.romem⟩ (k a) args (fun (state' : Body.State) (r : t_r.Interp) =>
        ∃ (memM : Mem 64) (b' : ByteArray),
          b'.size = size.toNat ∧
          let mb' := b'.toList.At a
          memM.inter mb' = ∅ ∧ mb'.union memM = state'.mem ∧
          Q' ⟨memM⟩ r)
  | body b => Body.Wp ⟨state.romem⟩ ⟨state.mem⟩ (b args) Q'

def Module.Wp (state : Module.State) {sig : List FnTy} (mod : Module WpVar sig) (Q: Module.State → fns FnWp sig → Prop): Prop :=
  match mod with
  | @letconst WpVar sig t' argts args op k  =>
    ∃ (Q' : Module.State → vars type.Interp t' → Prop),
    op.Wp argts args (Q' state) ∧
    (∀ x, Q' state x → Wp state (k x) Q)
  | @letmemUninit WpVar sig size alignment k =>
    ∀ (a : BitVec 64) (b : ByteArray),
      a ≠ 0#64 →
      b.size = size.toNat →
      a.toNat % alignment.bytes = 0 →
      a.toNat + size.toNat < 2 ^ 64 →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      Wp (⟨ state.mem.union mb, state.romem ⟩) (k a) Q
  | @letmemLiteral WpVar sig alignment b k =>
    ∀ (a : BitVec 64),
      a ≠ 0#64 →
      a.toNat % alignment.bytes = 0 →
      a.toNat + b.size < 2 ^ 64 →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      Wp (⟨ state.mem.union mb, state.romem ⟩) (k a) Q
  | @letromem WpVar sig alignment b k =>
    ∀ (a : BitVec 64),
      a ≠ 0#64 →
      a.toNat % alignment.bytes = 0 →
      a.toNat + b.size < 2 ^ 64 →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      Wp (⟨ state.mem, state.romem.union mb ⟩) (k a) Q
  | @letfn WpVar sig t_r argts f k =>
    ∃ (F : FnWp argts t_r),
    (∀ (romem' : Mem 64) (mem' : Mem 64) (Q' : Body.State → t_r.Interp → Prop) args,
        F ⟨romem'⟩ ⟨mem'⟩ args Q' → FuncDef.Wp ⟨mem', romem'⟩ f args Q') ∧
    Wp state (k F) Q
  | export_ funcs => Q state funcs

abbrev PBodyTy (t : type) := ∀ Var, Body Var t
abbrev PModuleTy (sig : List FnTy) := ∀ Var, Module Var sig

abbrev byteArrayFnSig : FnTy := ⟨[AluWidth.W64, AluWidth.W64, AluWidth.W64, AluWidth.W64, AluWidth.W64, AluWidth.W64], AluWidth.W64⟩
abbrev byteArraySig : List FnTy := [byteArrayFnSig]
abbrev ByteArrayRetTy : Type := ByteArray × ByteArray × ByteArray × BitVec 64

abbrev Module.State.AllocInit (state : Module.State) (b : ByteArray) (Q : BitVec 64 → Module.State → Prop) :=
  ∀ a,
    a ≠ 0#64 →
    a.toNat + b.size < 2 ^ 64 →
    let mb := b.toList.At a
    state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
    Q a ⟨state.mem.union mb, state.romem⟩

-- TODO: extend definition to byteArraySig n with multiple fns per module
def CallWp (mod : PModuleTy (byteArraySig))
  (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop) : Prop :=
  (mod WpVar).Wp ⟨∅, ∅⟩ (fun state f =>
    state.AllocInit bs₁ (fun addr₁ state => state.AllocInit bs₂ (fun addr₂ state => state.AllocInit bs₃ (fun addr₃ state =>
      (f.1) ⟨state.romem⟩ ⟨state.mem⟩ (addr₁, BitVec.ofNat 64 bs₁.size, addr₂, BitVec.ofNat 64 bs₂.size, addr₃, BitVec.ofNat 64 bs₃.size, ())
        (fun state' val =>
          ∃ (bs₁' bs₂' bs₃' : ByteArray),
            bs₁'.size = bs₁.size ∧ bs₂'.size = bs₂.size ∧ bs₃'.size = bs₃.size ∧
            (∃ R, state'.mem =⋆ (Eq (bs₁'.toList.At addr₁) ⋆ Eq (bs₂'.toList.At addr₂) ⋆ Eq (bs₃'.toList.At addr₃) ⋆ R))
            ∧ Q (bs₁', bs₂', bs₃', val))))))

abbrev FnVal (argts : List type) (t_r : type) : Type := Mem 64 → vars type.Interp argts → Mem 64 × t_r.Interp
end var
