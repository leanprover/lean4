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

instance : Coe AluWidth Width where coe := Width.AluWidth
instance : Coe VecWidth Width where coe := Width.VecWidth

def FloatFmt.toWidth (f : FloatFmt) : Width :=
  match f with
  | .Fp32 => .AluWidth .W32
  | .Fp64 => .AluWidth .W64

instance : Coe FloatFmt Width where coe := FloatFmt.toWidth

inductive type : Type
| bits : Width → type
deriving DecidableEq, Repr

instance : Coe Width type where coe := type.bits

@[reducible]
def type.Interp (t : type) : Type :=
  match t with
  | .bits .W1 => BitVec 1
  | .bits (.AluWidth .W32) => BitVec 32
  | .bits (.AluWidth .W64) => BitVec 64
  | .bits (.VecWidth .W128) => BitVec 128
  | .bits (.VecWidth .W256) => BitVec 256
  | .bits (.VecWidth .W512) => BitVec 512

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

structure VarTy where -- TODO (var coercion?)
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
  | udiv {w : AluWidth} : Op [w, w] [w, w]
  | srem {w : AluWidth} : Op [w, w] [w, w]
  | urem {w : AluWidth} : Op [w, w] [w, w]
  | ashr {w : AluWidth} : Op [w, w] [w, w]
  | lshr {w : AluWidth} : Op [w, w] [w, w]
  | shl {w : AluWidth} : Op [w, w] [w, w]
  | rotl {w : AluWidth} : Op [w, w] [w, w]
  | rotr {w : AluWidth} : Op [w, w] [w, w]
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
  | load (addrWidth : AluWidth) (dataWidth : Width) : MemOp [addrWidth] [dataWidth]
  | store (addrWidth : AluWidth) (dataWidth : Width) : MemOp [addrWidth, dataWidth] []
  | prefetch (hint: UInt8) (addrWidth: AluWidth) : MemOp [addrWidth] []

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
--stackalloc (size : Nat) (alignment : Nat) : (var .W64 → FuncDef) → FuncDef
| body : (vars Var.var argts → Body Var t_r) → FuncDef argts t_r

inductive Module : Type
  | letconst : ∀ {t'} (argts : List type), vars Var.var argts → Op argts t' → (vars Var.var t' → Module) → Module
  | letmemUninit (size : Var.var (AluWidth.W64)) (alignment : Nat) : (Var.var (AluWidth.W64) → Module) → Module
  | letmemLiteral (alignment : Nat) : ByteArray → (Var.var (AluWidth.W64) → Module) → Module
  | letromem (alignment : Nat) : ByteArray → (Var.var (AluWidth.W64) → Module) → Module
  | letfn : ∀ {t_r} (argts : List type), FuncDef Var argts t_r → (Var.fn argts t_r → Module) → Module
  | export_ : fns Var.fn sig → Module
end mod


abbrev BitVec.signed : BitVec n → Int := BitVec.toInt
abbrev BitVec.unsigned : BitVec n → Int := fun x => x.toNat

def Op.Wp {ts : List type} : (argts : List type) → (op : Op argts ts) → (args : vars type.Interp argts) → (Q : vars type.Interp ts → Prop) → Prop
  | _, .const c, (), Q => Q (c, ())
  -- arithmetic for all base types
  -- | _, @Op.add (.bits .u32), (a, b, ()), Q => Q ((a + b), ())
  -- | _, @Op.add (AluWidth.W64), (a, b, ()), Q => Q ((a + b), ())
  -- | _, @Op.sub .u32, (a, b, ()), Q => Q ((a - b), ())
  -- | _, @Op.sub .u64, (a, b, ()), Q => Q ((a - b), ())
  -- | _, @Op.mul .u32, (a, b, ()), Q => Q ((a * b), ())
  -- | _, @Op.mul .u64, (a, b, ()), Q => Q ((a * b), ())
  -- | _, @Op.div .u32, (a, b, ()), Q => ∀ r, (b ≠ 0 → r = a / b) → Q (r, ())
  -- | _, @Op.div .u64, (a, b, ()), Q => ∀ r, (b ≠ 0 → r = a / b) → Q (r, ())
  -- arithmetic for uint only
  -- | _, .shl, (a, b, ()), Q => ∀ r, (b.toNat < 64 → r = a <<< b) → Q (r, ())
  -- comparisons
    -- unsigned comparisons for uint only
  -- | _, @Op.cule s, (a, b, ()), Q => Q ((if a.signed  then true else false), ())
  -- | _, .cult, (a, b, ()), Q => Q ((if a = b then true else false), ())
  -- | _, .cuge, (a, b, ()), Q => Q ((if a = b then false else true), ())
  -- | _, .cugt, (a, b, ()), Q => Q ((if a = b then false else true), ())
  | _, _, _, _ => False

def MemOp.Wp {ts : List type} (env : Body.Env): (s: Body.State) → (argts : List type) → (op : MemOp argts ts) → (args : vars type.Interp argts) → (Q : Body.State → vars type.Interp ts → Prop) → Prop
-- | s, _, .store addrWidth dataWidth, (a, v, ()), Q => (s.mem.loadInt a 8).isSome ∧ Q ⟨s.mem.storeInt a 8 v.toInt⟩ ()
-- | s, _, .load, (a, ()), Q =>
--   ∃ x, (s.mem.loadInt a 8 = .some x ∧ Q s (x, ()))
--      ∨ (env.romem.loadInt a 8 = .some x ∧ Q s (x, ()))
| _, _, _, _, _ => False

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
  | loop {Q} {t_b t_c : List type} {arg body after} (P_c : Pre t_c) (P_b : Pre t_b) :
    Wp env state ( body P_c P_b arg) Q →
    (∀ state' arg_c, P_c env state' arg_c → Wp env state' (@Body.loop WpVar t t_c t_b arg_c body after) Q) →
    (∀ state' arg_b, P_b env state' arg_b → Wp env state' (after arg_b) Q) →
    Wp env state (@Body.loop WpVar t t_c t_b arg body after) Q

def FuncDef.Wp {argts : List type} {t_r : type}
  (state : Module.State) (Q' : Body.State → t_r.Interp → Prop)
  (f : FuncDef WpVar argts t_r) (args : vars type.Interp argts) : Prop
:= match f with
| body b => Body.Wp ⟨state.romem⟩ ⟨state.mem⟩ (b args) Q'

def Module.Wp (state : Module.State) {sig : List FnTy} (mod : Module WpVar sig) (Q: Module.State → fns FnWp sig → Prop): Prop :=
  match mod with
  | @letconst WpVar sig t' argts args op k  =>
    ∃ (Q' : Module.State → vars type.Interp t' → Prop),
    op.Wp argts args (Q' state) ∧
    (∀ x, Q' state x → Wp state (k x) Q)
  | @letmemUninit WpVar sig size alignment k =>
    ∀ (a : BitVec 64) (b : ByteArray), -- TODO fix order of assumptions
      b.toList.length = size →
        let mb := b.toList.At a
        (∃ n, alignment = 2^n) ∧ (size % alignment = 0) ∧
        state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅
      → (∃ n, alignment = 2^n)
      → Wp (⟨ state.mem.union mb, state.romem ⟩) (k a) Q
  | @letmemLiteral WpVar sig alignment b k =>
    ∀ (a : BitVec 64),
      let mb := b.toList.At a
      (∃ n, alignment = 2^n) ∧ (b.toList.length % alignment = 0) ∧
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅
      → Wp (⟨ state.mem.union mb, state.romem ⟩) (k a) Q
  | @letromem WpVar sig alignment b k =>
    ∀ (a : BitVec 64),
      let mb := b.toList.At a
      (∃ n, alignment = 2^n) ∧ (b.toList.length % alignment = 0) ∧
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅
      → Wp (⟨ state.mem, state.romem.inter mb⟩) (k a) Q
  | @letfn WpVar sig t_r argts f k =>
    ∃ (F : FnWp argts t_r),
    (∀ (romem' : Mem 64) (mem' : Mem 64) (Q' : Body.State → t_r.Interp → Prop) args,
        F ⟨romem'⟩ ⟨mem'⟩ args Q' → FuncDef.Wp ⟨mem', romem'⟩ Q' f args) ∧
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
    state.mem.inter mb = ∅
    → Q a ⟨state.mem.union mb, state.romem⟩

-- def Fns.Forall {sig: List FnTy} (env: Body.Env) (state: Body.State)
-- (F: fns FnWp sig) (Q: Body.State → BitVec 64 → Prop) :=
--   match sig with
--   | .cons (argts, t_r) ts => F.1 env state
--   | .nil => True

def CallWp (mod : PModuleTy (byteArraySig))
  (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop)
: Prop
  :=
    (mod WpVar).Wp ⟨∅, ∅⟩ (fun state f =>
      state.AllocInit bs₁ (fun addr₁ state => state.AllocInit bs₂ (fun addr₂ state => state.AllocInit bs₃ (fun addr₃ state =>
    (f.1) ⟨state.romem⟩ ⟨state.mem⟩ (addr₁, BitVec.ofNat 64 (bs₁.toList.length), addr₂, BitVec.ofNat 64 (bs₂.toList.length), addr₃, BitVec.ofNat 64 (bs₃.toList.length), ())
      (fun state' val =>
    ∃ (bs₁' bs₂' bs₃' : ByteArray),
      (∃ R, state'.mem =⋆ ( Eq (bs₁'.toList.At addr₁) ⋆ Eq (bs₂'.toList.At addr₂) ⋆ Eq (bs₃'.toList.At addr₃) ⋆ R))
      ∧ Q (bs₁', bs₂', bs₃', val)
  )))))


abbrev FnVal (argts : List type) (t_r : type) : Type := Mem 64 → vars type.Interp argts → Mem 64 × t_r.Interp
end var
