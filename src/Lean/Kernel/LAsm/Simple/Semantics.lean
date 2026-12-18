module

public import Simple.Mem
-- namespace LAsm

@[expose] public section

inductive AluWidth | W32 | W64 deriving DecidableEq, Repr
inductive LaneWidth | W8 | W16 | W32 | W64 deriving DecidableEq, Repr
inductive VecWidth | W128 | W256 | W512 deriving DecidableEq, Repr
inductive FloatFmt | Fp32 | Fp64 deriving DecidableEq, Repr
inductive Width
  | W1
  | AluWidth : AluWidth → Width
  | VecWidth : VecWidth → Width
deriving DecidableEq, Repr

inductive RegWidth
  | AluWidth : AluWidth → RegWidth
  | VecWidth : VecWidth → RegWidth
deriving DecidableEq, Repr

inductive MemWidth
  | W8
  | W16
  | AluWidth : AluWidth → MemWidth
  | VecWidth : VecWidth → MemWidth
 deriving DecidableEq, Repr

def RegWidth.toWidth (w : RegWidth) : Width :=
  match w with
  | .AluWidth w => .AluWidth w
  | .VecWidth w => .VecWidth w

instance : Coe AluWidth Width where coe := Width.AluWidth
instance : Coe VecWidth Width where coe := Width.VecWidth
instance : Coe RegWidth Width where coe := RegWidth.toWidth

def FloatFmt.toWidth (f : FloatFmt) : Width :=
  match f with
  | .Fp32 => .AluWidth .W32
  | .Fp64 => .AluWidth .W64

instance : Coe FloatFmt Width where coe := FloatFmt.toWidth

inductive type : Type
| bits : Width → type
deriving DecidableEq, Repr

instance : Coe Width type where coe := type.bits

@[simp, reducible]
def AluWidth.bits : AluWidth → Nat
  | .W32 => 32
  | .W64 => 64

@[simp, reducible]
def AluWidth.bytes : AluWidth → Nat
  | .W32 => 4
  | .W64 => 8

@[simp, reducible]
def VecWidth.bits : VecWidth → Nat
  | .W128 => 128
  | .W256 => 256
  | .W512 => 512

@[simp, reducible]
def VecWidth.bytes : VecWidth → Nat
  | .W128 => 16
  | .W256 => 32
  | .W512 => 64

@[simp, reducible]
def Width.bits : Width → Nat
  | .W1 => 1
  | .AluWidth w => w.bits
  | .VecWidth w => w.bits

@[simp, reducible]
def RegWidth.bits : RegWidth → Nat
  | .AluWidth w => w.bits
  | .VecWidth w => w.bits

@[simp, reducible]
def RegWidth.bytes : RegWidth → Nat
  | .AluWidth w => w.bytes
  | .VecWidth w => w.bytes

@[simp, reducible]
def MemWidth.bits : MemWidth → Nat
  | .W8 => 8
  | .W16 => 16
  | .AluWidth w => w.bits
  | .VecWidth w => w.bits

@[simp, reducible]
def MemWidth.bytes : MemWidth → Nat
  | .W8 => 1
  | .W16 => 2
  | .AluWidth w => w.bytes
  | .VecWidth w => w.bytes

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
label: List type → Type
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
  -- arithmetic for all base types
  | or {t} : Op [t, t] [t]
  | xor {t} : Op [t, t] [t]
  | and {t} : Op [t, t] [t]
  -- float arithmetic
  | fdiv {f : FloatFmt} : Op [f, f] [f]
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
  | ftosi {f : FloatFmt} : Op [f] [f.toWidth]
  | ftoui {f : FloatFmt} : Op [f] [f.toWidth]
  | stof {f : FloatFmt} : Op [f.toWidth] [f]
  | utof {f : FloatFmt} : Op [f.toWidth] [f]
  -- copy
  | copy {t} : Op [t] [t]
  -- select
  | select {t} : Op [.bool, t, t] [t]
  -- counting operations
  | ctz {w : AluWidth} : Op [w] [w]
  | clz {w : AluWidth} : Op [w] [w]
  | popcnt {w : AluWidth} : Op [w] [w]
  -- add with carry / sub with borrow
  | adc {w: AluWidth} : Op [w, w] [w, .bool]
  | sbb {w: AluWidth} : Op [w, w] [w, .bool]
  -- vector ops?

inductive MemOp: List type → List type → Type
  | load (aW : AluWidth) (rW : RegWidth) : MemOp [aW] [rW]
  | loadext (signed: Bool) (aW : AluWidth) (mW : MemWidth) (rW : RegWidth) : MemOp [aW] [rW]
  | store (aW : AluWidth) (mW : MemWidth) (rW : RegWidth) : MemOp [aW, rW] []
  | prefetch (hint: UInt8) (aW: AluWidth) (dW : MemWidth) : MemOp [aW] []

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
| stackalloc (size : Var.var AluWidth.W64) (alignment : Nat) : (Var.var AluWidth.W64 → FuncDef argts t_r) → FuncDef argts t_r
| body : (vars Var.var argts → Body Var t_r) → FuncDef argts t_r

inductive Module : Type
  | letconst : ∀ {t'} (argts : List type), vars Var.var argts → Op argts t' → (vars Var.var t' → Module) → Module
  | letmemUninit (size : Var.var AluWidth.W64) (alignment : Nat) : (Var.var AluWidth.W64 → Module) → Module
  | letmemLiteral (alignment : Nat) : ByteArray → (Var.var AluWidth.W64 → Module) → Module
  | letromem (alignment : Nat) : ByteArray → (Var.var AluWidth.W64 → Module) → Module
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

def LoadWp {rW : RegWidth} (env : Body.Env) (state : Body.State) (a : BitVec 64) (Q : Body.State → vars type.Interp [rW] → Prop) : Prop :=
  ∃ x, (state.mem.loadBytes a rW.bytes = .some x ∧ Q state (x, ()))
        ∨ (env.romem.loadBytes a rW.bytes = .some x ∧ Q state (x, ()))

def LoadExtWp {rW : RegWidth} (mW : MemWidth) (signed : Bool) (env : Body.Env) (state : Body.State) (a : BitVec 64) (Q : Body.State → vars type.Interp [rW] → Prop) : Prop :=
  match signed with
  | true =>
    ∃ x, (state.mem.loadBytes a mW.bytes = .some x ∧ Q state (BitVec.signExtend rW.bits x, ()))
        ∨ (env.romem.loadBytes a mW.bytes = .some x ∧ Q state (BitVec.signExtend rW.bits x, ()))
  | false =>
    ∃ x, (state.mem.loadBytes a mW.bytes = .some x ∧ Q state (BitVec.zeroExtend rW.bits x, ()))
          ∨ (env.romem.loadBytes a mW.bytes = .some x ∧ Q state (BitVec.zeroExtend rW.bits x, ()))

def StoreWp {rW : RegWidth} (mW : MemWidth) (state : Body.State) (a : BitVec 64) (x : type.Interp rW) (Q : Body.State → vars type.Interp [] → Prop) : Prop :=
  (state.mem.loadBytes a mW.bytes).isSome ∧ Q ⟨state.mem.storeBytes a (BitVec.truncate mW.bits x)⟩ ()

def MemOp.Wp {ts : List type} (env : Body.Env): (s : Body.State) → (argts : List type) → (op : MemOp argts ts) → (args : vars type.Interp argts) → (Q : Body.State → vars type.Interp ts → Prop) → Prop
| s, _, .load .W32 rW, (a, ()), Q =>
  let a' : BitVec 64 := (BitVec.zeroExtend 64) a
  (a + rW.bits) < 2^32 ∧ LoadWp env s a' Q
| s, _, .load .W64 rW, (a, ()), Q => LoadWp env s a Q
| s, _, .loadext signed .W32 mW rW, (a, ()), Q =>
  let a' : BitVec 64 := (BitVec.zeroExtend 64) a
  (a + mW.bits) < 2^32 ∧ LoadExtWp mW signed env s a' Q
| s, _, .loadext signed .W64 mW rW, (a, ()), Q => LoadExtWp mW signed env s a Q
| s, _, .store .W32 mW rW, (a, x, ()), Q =>
  let a' : BitVec 64 := BitVec.zeroExtend 64 a
  a + mW.bits < 2^32 ∧ StoreWp mW s a' x Q
| s, _, .store .W64 mW rW, (a, x, ()), Q => StoreWp mW s a x Q
| s, _, .prefetch _ _ _, (_, ()), Q => Q s ()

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
    (∃ n, alignment = 2^n) ∧
    ∀ (a : BitVec 64) (b : ByteArray),
      b.toList.length = size.toNat →
      a.toNat % alignment = 0 →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      Wp ⟨state.mem.union mb, state.romem⟩ (k a) args (fun (state' : Body.State) (r : t_r.Interp) =>
      ∃ (memM : Mem 64) (b : ByteArray),
        b.toList.length = size.toNat ∧
        a.toNat % alignment = 0 ∧
        let mb := b.toList.At a
        memM.inter mb = ∅ ∧ mb.union memM = state'.mem
        ∧ Q' ⟨memM⟩ r
      )
  | body b => Body.Wp ⟨state.romem⟩ ⟨state.mem⟩ (b args) Q'

def Module.Wp (state : Module.State) {sig : List FnTy} (mod : Module WpVar sig) (Q: Module.State → fns FnWp sig → Prop): Prop :=
  match mod with
  | @letconst WpVar sig t' argts args op k  =>
    ∃ (Q' : Module.State → vars type.Interp t' → Prop),
    op.Wp argts args (Q' state) ∧
    (∀ x, Q' state x → Wp state (k x) Q)
  | @letmemUninit WpVar sig size alignment k =>
    (∃ n, alignment = 2^n) ∧
    ∀ (a : BitVec 64) (b : ByteArray),
      b.toList.length = size.toNat →
      a.toNat % alignment = 0 →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      Wp (⟨ state.mem.union mb, state.romem ⟩) (k a) Q
  | @letmemLiteral WpVar sig alignment b k =>
    (∃ n, alignment = 2^n) ∧
    ∀ (a : BitVec 64),
      a.toNat % alignment = 0 →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      Wp (⟨ state.mem.union mb, state.romem ⟩) (k a) Q
  | @letromem WpVar sig alignment b k =>
    (∃ n, alignment = 2^n) ∧
    ∀ (a : BitVec 64),
      a.toNat % alignment = 0 →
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
-- abbrev byteArraySig (n : Nat): List FnTy := (List.range n).map fun _ => byteArrayFnSig
abbrev byteArraySig : List FnTy := [byteArrayFnSig]
abbrev ByteArrayRetTy : Type := ByteArray × ByteArray × ByteArray × BitVec 64

abbrev Module.State.AllocInit (state : Module.State) (b: ByteArray) (Q: BitVec 64 → Module.State → Prop) :=
  ∀ a,
    let mb := b.toList.At a
    state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅
    → Q a ⟨state.mem.union mb, state.romem⟩

-- TODO: extend definition to byteArraySig n with multiple fns per module
def CallWp (mod : PModuleTy (byteArraySig))
  (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop)
: Prop
  :=
    (mod WpVar).Wp ⟨∅, ∅⟩ (fun state f =>
      state.AllocInit bs₁ (fun addr₁ state => state.AllocInit bs₂ (fun addr₂ state => state.AllocInit bs₃ (fun addr₃ state =>
    (f.1) ⟨state.romem⟩ ⟨state.mem⟩ (addr₁, BitVec.ofNat 64 (bs₁.toList.length), addr₂, BitVec.ofNat 64 (bs₂.toList.length), addr₃, BitVec.ofNat 64 (bs₃.toList.length), ())
      (fun state' val =>
    ∃ (bs₁' bs₂' bs₃' : ByteArray),
      bs₁'.size = bs₁.size ∧ bs₂'.size = bs₂.size ∧ bs₃'.size = bs₃.size ∧
      (∃ R, state'.mem =⋆ ( Eq (bs₁'.toList.At addr₁) ⋆ Eq (bs₂'.toList.At addr₂) ⋆ Eq (bs₃'.toList.At addr₃) ⋆ R))
      ∧ Q (bs₁', bs₂', bs₃', val)
  )))))


abbrev FnVal (argts : List type) (t_r : type) : Type := Mem 64 → vars type.Interp argts → Mem 64 × t_r.Interp
end var
