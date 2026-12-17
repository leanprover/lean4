module

public import Simple.Semantics

@[expose] public section

inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

def Res.bind {α β} (x : Res α) (f : α → Res β) : Res β :=
  match x with
  | .ok v => f v
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel

def Res.isOk {α} : Res α → Bool
  | .ok _ => true
  | .stuck => false
  | .outOfFuel => false

def Res.getOk {α} : (r : Res α) → r.isOk = true → α
  | .ok v, _ => v

theorem Res.bind_eq_ok {α β} {x : Res α} {f : α → Res β} {r}
    (h : x.bind f = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | ok v => exact ⟨v, rfl, h⟩
  | stuck => cases h
  | outOfFuel => cases h

abbrev AnyVal := Body.State × (t : type) × t.Interp

def AnyVal.get (t : type) (x : AnyVal) : Res (Body.State × t.Interp) :=
  if h : x.2.1 = t then .ok (x.1, h ▸ x.2.2) else .stuck

theorem AnyVal.get_mk state t v :
    AnyVal.get t ⟨state, t, v⟩ = .ok (state, v) := by
  simp [AnyVal.get]

def boolToBv (b : Bool) : BitVec 1 :=
  if b then 1#1 else 0#1

def bvCtz {n : Nat} (a : BitVec n) : BitVec n :=
  let rec go (i : Nat) : Nat :=
    if h : i < n then
      if a.getLsbD i then i else go (i + 1)
    else n
  termination_by n - i
  BitVec.ofNat n (go 0)

def bvClz {n : Nat} (a : BitVec n) : BitVec n :=
  let rec go (i : Nat) : Nat :=
    if h : i < n then
      if a.getMsbD i then i else go (i + 1)
    else n
  termination_by n - i
  BitVec.ofNat n (go 0)

def bvPopcnt {n : Nat} (a : BitVec n) : BitVec n :=
  let rec go (i acc : Nat) : Nat :=
    if h : i < n then
      go (i + 1) (if a.getLsbD i then acc + 1 else acc)
    else acc
  termination_by n - i
  BitVec.ofNat n (go 0 0)

def bvDivRiscv {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then BitVec.allOnes n else BitVec.sdiv a b

def bvUdivRiscv {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then BitVec.allOnes n else a / b

def bvSremRiscv {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then a else BitVec.srem a b

def bvUremRiscv {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then a else a % b

def bvUmulx {n : Nat} (a b : BitVec n) : BitVec n × BitVec n :=
  let p : BitVec (2 * n) := a.zeroExtend (2 * n) * b.zeroExtend (2 * n)
  (p.extractLsb' 0 n, p.extractLsb' n n)

def bvSmulx {n : Nat} (a b : BitVec n) : BitVec n × BitVec n :=
  let p : BitVec (2 * n) := a.signExtend (2 * n) * b.signExtend (2 * n)
  (p.extractLsb' 0 n, p.extractLsb' n n)

def bvAdc {n : Nat} (a b : BitVec n) : BitVec n × BitVec 1 :=
  (a + b, boolToBv (a.toNat + b.toNat ≥ 2 ^ n))

def bvSbb {n : Nat} (a b : BitVec n) : BitVec n × BitVec 1 :=
  (a - b, boolToBv (a.toNat < b.toNat))

def f32ToBits (x : Float32) : BitVec 32 :=
  if x.isNaN then 0x7fc00000#32 else x.toBits.toBitVec

def f64ToBits (x : Float) : BitVec 64 :=
  if x.isNaN then 0x7ff8000000000000#64 else x.toBits.toBitVec

def f32ToSiRiscv (a : BitVec 32) : BitVec 32 :=
  let x := Float32.ofBits (UInt32.ofBitVec a)
  if x.isNaN || x ≥ 2147483648.0 then 0x7fffffff#32
  else if x ≤ -2147483648.0 then 0x80000000#32
  else x.toInt32.toBitVec

def f64ToSiRiscv (a : BitVec 64) : BitVec 64 :=
  let x := Float.ofBits (UInt64.ofBitVec a)
  if x.isNaN || x ≥ 9223372036854775808.0 then 0x7fffffffffffffff#64
  else if x ≤ -9223372036854775808.0 then 0x8000000000000000#64
  else x.toInt64.toBitVec

def f32ToUiRiscv (a : BitVec 32) : BitVec 32 :=
  let x := Float32.ofBits (UInt32.ofBitVec a)
  if x.isNaN || x ≥ 4294967296.0 then 0xffffffff#32
  else if x ≤ 0.0 then 0#32
  else x.toUInt32.toBitVec

def f64ToUiRiscv (a : BitVec 64) : BitVec 64 :=
  let x := Float.ofBits (UInt64.ofBitVec a)
  if x.isNaN || x ≥ 18446744073709551616.0 then 0xffffffffffffffff#64
  else if x ≤ 0.0 then 0#64
  else x.toUInt64.toBitVec

def Op.interp {ts : List type} : (argts : List type) → Op argts ts → vars type.Interp argts → vars type.Interp ts
  | _, .const c, () => (c, ())
  -- arithmetic
  | _, .add, (a, b, ()) => (a + b, ())
  | _, .sub, (a, b, ()) => (a - b, ())
  | _, .mul, (a, b, ()) => (a * b, ())
  | _, .div, (a, b, ()) => (bvDivRiscv a b, ())
  | _, .neg, (a, ()) => (-a, ())
  | _, .umulx, (a, b, ()) =>
    let (lo, hi) := bvUmulx a b
    (lo, hi, ())
  | _, .smulx, (a, b, ()) =>
    let (lo, hi) := bvSmulx a b
    (lo, hi, ())
  | _, .udiv, (a, b, ()) => (bvUdivRiscv a b, ())
  | _, .srem, (a, b, ()) => (bvSremRiscv a b, ())
  | _, .urem, (a, b, ()) => (bvUremRiscv a b, ())
  | _, @Op.ashr w, (a, b, ()) => (BitVec.sshiftRight a (b.toNat % w.bits), ())
  | _, @Op.lshr w, (a, b, ()) => (a >>> (b.toNat % w.bits), ())
  | _, @Op.shl w, (a, b, ()) => (a <<< (b.toNat % w.bits), ())
  | _, @Op.rotl w, (a, b, ()) => (BitVec.rotateLeft a (b.toNat % w.bits), ())
  | _, @Op.rotr w, (a, b, ()) => (BitVec.rotateRight a (b.toNat % w.bits), ())
  -- bitwise for all base types
  | _, .or, (a, b, ()) => (a ||| b, ())
  | _, .xor, (a, b, ()) => (a ^^^ b, ())
  | _, .and, (a, b, ()) => (a &&& b, ())
  -- float arithmetic
  | _, @Op.fdiv .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) / Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.fdiv .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) / Float.ofBits (UInt64.ofBitVec b)), ())
  -- comparisons eq/ne for all types
  | _, .eq, (a, b, ()) => (boolToBv (a == b), ())
  | _, .ne, (a, b, ()) => (boolToBv (a != b), ())
  -- signed and unsigned int comparisons
  | _, .sle, (a, b, ()) => (boolToBv (BitVec.sle a b), ())
  | _, .slt, (a, b, ()) => (boolToBv (BitVec.slt a b), ())
  | _, .sge, (a, b, ()) => (boolToBv (BitVec.sle b a), ())
  | _, .sgt, (a, b, ()) => (boolToBv (BitVec.slt b a), ())
  | _, .ule, (a, b, ()) => (boolToBv (BitVec.ule a b), ())
  | _, .ult, (a, b, ()) => (boolToBv (BitVec.ult a b), ())
  | _, .uge, (a, b, ()) => (boolToBv (BitVec.ule b a), ())
  | _, .ugt, (a, b, ()) => (boolToBv (BitVec.ult b a), ())
  -- float comparisons
  | _, @Op.flt .Fp32, (a, b, ()) =>
    (boolToBv (Float32.ofBits (UInt32.ofBitVec a) < Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.flt .Fp64, (a, b, ()) =>
    (boolToBv (Float.ofBits (UInt64.ofBitVec a) < Float.ofBits (UInt64.ofBitVec b)), ())
  | _, @Op.fle .Fp32, (a, b, ()) =>
    (boolToBv (Float32.ofBits (UInt32.ofBitVec a) ≤ Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.fle .Fp64, (a, b, ()) =>
    (boolToBv (Float.ofBits (UInt64.ofBitVec a) ≤ Float.ofBits (UInt64.ofBitVec b)), ())
  | _, @Op.fgt .Fp32, (a, b, ()) =>
    (boolToBv (Float32.ofBits (UInt32.ofBitVec b) < Float32.ofBits (UInt32.ofBitVec a)), ())
  | _, @Op.fgt .Fp64, (a, b, ()) =>
    (boolToBv (Float.ofBits (UInt64.ofBitVec b) < Float.ofBits (UInt64.ofBitVec a)), ())
  | _, @Op.fge .Fp32, (a, b, ()) =>
    (boolToBv (Float32.ofBits (UInt32.ofBitVec b) ≤ Float32.ofBits (UInt32.ofBitVec a)), ())
  | _, @Op.fge .Fp64, (a, b, ()) =>
    (boolToBv (Float.ofBits (UInt64.ofBitVec b) ≤ Float.ofBits (UInt64.ofBitVec a)), ())
  -- float extend and truncate
  | _, .exts, (a, ()) => (f64ToBits (Float32.ofBits (UInt32.ofBitVec a)).toFloat, ())
  | _, .truncd, (a, ()) => (f32ToBits (Float.ofBits (UInt64.ofBitVec a)).toFloat32, ())
  -- int extend and truncate
  | _, .sext, (a, ()) => (BitVec.signExtend 64 a, ())
  | _, .zext, (a, ()) => (BitVec.zeroExtend 64 a, ())
  | _, .trunc, (a, ()) => (BitVec.truncate 32 a, ())
  -- conversions between float and int
  | _, @Op.ftosi .Fp32, (a, ()) => (f32ToSiRiscv a, ())
  | _, @Op.ftosi .Fp64, (a, ()) => (f64ToSiRiscv a, ())
  | _, @Op.ftoui .Fp32, (a, ()) => (f32ToUiRiscv a, ())
  | _, @Op.ftoui .Fp64, (a, ()) => (f64ToUiRiscv a, ())
  | _, @Op.stof .Fp32, (a, ()) => (f32ToBits (Int32.ofBitVec a).toFloat32, ())
  | _, @Op.stof .Fp64, (a, ()) => (f64ToBits (Int64.ofBitVec a).toFloat, ())
  | _, @Op.utof .Fp32, (a, ()) => (f32ToBits (UInt32.ofBitVec a).toFloat32, ())
  | _, @Op.utof .Fp64, (a, ()) => (f64ToBits (UInt64.ofBitVec a).toFloat, ())
  -- copy & select
  | _, .copy, (a, ()) => (a, ())
  | _, .select, (c, a, b, ()) => (if c == 1#1 then a else b, ())
  -- counting operations
  | _, .ctz, (a, ()) => (bvCtz a, ())
  | _, .clz, (a, ()) => (bvClz a, ())
  | _, .popcnt, (a, ()) => (bvPopcnt a, ())
  -- add with carry / sub with borrow
  | _, .adc, (a, b, ()) =>
    let (s, c) := bvAdc a b
    (s, c, ())
  | _, .sbb, (a, b, ()) =>
    let (d, c) := bvSbb a b
    (d, c, ())

def widthBytes : Width → Nat
  | .W1 => 1
  | .AluWidth .W32 => 4
  | .AluWidth .W64 => 8
  | .VecWidth .W128 => 16
  | .VecWidth .W256 => 32
  | .VecWidth .W512 => 64

def MemOp.interp {ts : List type} (env : Body.Env) (state : Body.State) :
    (argts : List type) → MemOp argts ts → vars type.Interp argts →
      (Body.State × Option (vars type.Interp ts))
  | _, .load _ dataWidth, (a, ()) =>
    let addr := BitVec.zeroExtend 64 a
    let n := widthBytes dataWidth
    match state.mem.loadBytes addr n <|> env.romem.loadBytes addr n with
    | none => (state, .none)
    | some bs => (state, .some (BitVec.ofNat dataWidth.bits (Nat.ofBytes bs), ()))
  | _, .store _ dataWidth, (a, v, ()) =>
    let addr := BitVec.zeroExtend 64 a
    let n := widthBytes dataWidth
    match state.mem.loadBytes addr n with
    | none => (state, .none)
    | some _ => (⟨state.mem.storeBytes addr (Nat.toBytes n v.toNat)⟩, .some ())
  | _, .prefetch _ _, (_, ()) => (state, .some ())

abbrev FnValRes (argts : List type) (t_r : type) : Type :=
  Body.Env → Body.State → vars type.Interp argts → Res (Body.State × t_r.Interp)
abbrev LabelVal (ts : List type) : Type :=
  Body.Env → Body.State → vars type.Interp ts → Res AnyVal

abbrev InterpVar : VarTy := ⟨type.Interp, LabelVal, FnValRes⟩

def Body.interp (fuel : Nat) {t : type} (env : Body.Env) (state : Body.State) :
    Body InterpVar t → Res AnyVal
  | .ret v => .ok ⟨state, t, v⟩
  | .call f x k =>
    (f env state x).bind fun (state', r) => interp fuel env state' (k r)
  | .letin argts args op k => interp fuel env state (k (op.interp argts args))
  | .memop argts args op k =>
    match op.interp env state argts args with
    | (_, .none) => .stuck
    | (state', .some x) => interp fuel env state' (k x)
  | .ite c e_t e_f => if c == 1#1 then interp fuel env state e_t else interp fuel env state e_f
  | .goto arg l => l env state arg
  | .loop init body after =>
    let break_ := fun env' state' b => interp fuel env' state' (after b)
    runLoop (fun continue_ env' state' a => interp fuel env' state' (body continue_ break_ a))
      fuel env state init
  | .unreach => .stuck
where runLoop {α : Type}
    (step : (Body.Env → Body.State → α → Res AnyVal) → Body.Env → Body.State → α → Res AnyVal) :
    (fuel : Nat) → Body.Env → Body.State → α → Res AnyVal
  | 0, _, _, _ => .outOfFuel
  | fuel + 1, env, state, a => step (runLoop step fuel) env state a

def alignUp (addr alignment : Nat) : Nat :=
  if alignment == 0 then addr else ((addr + alignment - 1) / alignment) * alignment

def Module.interp (fuel : Nat) {sig} (state : Module.State) (addr : Nat) :
    Module InterpVar sig → Module.State × Nat × fns FnValRes sig
  | .letconst argts args op k => interp fuel state addr (k (op.interp argts args))
  | .letmemUninit size alignment k =>
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    let bs := List.replicate size.toNat 0
    interp fuel ⟨state.mem.storeBytes a bs, state.romem⟩ (aligned + size.toNat) (k a)
  | .letmemLiteral alignment bs k =>
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    interp fuel ⟨state.mem.storeBytes a bs.toList, state.romem⟩ (aligned + bs.size) (k a)
  | .letromem alignment bs k =>
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    interp fuel ⟨state.mem, state.romem.storeBytes a bs.toList⟩ (aligned + bs.size) (k a)
  | .letfn (t_r := t_r) _ (.body f) k =>
    interp fuel state addr
      (k fun env' state' args => (Body.interp fuel env' state' (f args)).bind (AnyVal.get t_r))
  | .export_ funcs => (state, addr, funcs)

abbrev AddrVar : VarTy := ⟨type.Interp, fun _ => Unit, fun _ _ => Unit⟩

def Module.endAddr (addr : Nat) {sig} : Module AddrVar sig → Nat
  | .letconst argts args op k => endAddr addr (k (op.interp argts args))
  | .letmemUninit size alignment k =>
    let aligned := alignUp addr alignment
    endAddr (aligned + size.toNat) (k (BitVec.ofNat 64 aligned))
  | .letmemLiteral alignment bs k =>
    let aligned := alignUp addr alignment
    endAddr (aligned + bs.size) (k (BitVec.ofNat 64 aligned))
  | .letromem alignment bs k =>
    let aligned := alignUp addr alignment
    endAddr (aligned + bs.size) (k (BitVec.ofNat 64 aligned))
  | .letfn _ _ k => endAddr addr (k ())
  | .export_ _ => addr

def Module.allocFits (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray) : Bool :=
  decide (Module.endAddr 0 (mod AddrVar) + bs₁.size + bs₂.size + bs₃.size ≤ 2 ^ 64)

def callInterpFuel (fuel : Nat) (mod : PModuleTy byteArraySig)
    (bs₁ bs₂ bs₃ : ByteArray) : Res ByteArrayRetTy :=
  let (state₀, addr₀, funcs) := Module.interp fuel ⟨∅, ∅⟩ 0 (mod InterpVar)
  let addr₁ := BitVec.ofNat 64 addr₀
  let mem₁ := state₀.mem.storeBytes addr₁ bs₁.toList
  let addr₂ := BitVec.ofNat 64 (addr₀ + bs₁.size)
  let mem₂ := mem₁.storeBytes addr₂ bs₂.toList
  let addr₃ := BitVec.ofNat 64 (addr₀ + bs₁.size + bs₂.size)
  let mem₃ := mem₂.storeBytes addr₃ bs₃.toList
  let args := (addr₁, BitVec.ofNat 64 bs₁.toList.length,
               addr₂, BitVec.ofNat 64 bs₂.toList.length,
               addr₃, BitVec.ofNat 64 bs₃.toList.length, ())
  (funcs.1 ⟨state₀.romem⟩ ⟨mem₃⟩ args).bind fun (state', val) =>
    match state'.mem.loadBytes addr₁ bs₁.size, state'.mem.loadBytes addr₂ bs₂.size,
      state'.mem.loadBytes addr₃ bs₃.size with
    | some l₁, some l₂, some l₃ => .ok (⟨⟨l₁⟩⟩, ⟨⟨l₂⟩⟩, ⟨⟨l₃⟩⟩, val)
    | _, _, _ => .stuck

def findFuelRel (P : Nat → Bool) (a b : Nat) : Prop :=
  P b = false ∧ a = b + 1

theorem findFuel_acc (P : Nat → Bool) {k} (hk : P k = true) :
    ∀ d, d ≤ k → Acc (findFuelRel P) (k - d) := by
  intro d
  induction d with
  | zero =>
    intro _
    exact .intro _ fun _ ⟨hfalse, _⟩ => by rw [Nat.sub_zero, hk] at hfalse; cases hfalse
  | succ d ih =>
    intro hd
    exact .intro _ fun m ⟨_, hstep⟩ => by
      have : m = k - d := by omega
      subst this
      exact ih (by omega)

def findFuelAux (P : Nat → Bool) (n : Nat) (h : Acc (findFuelRel P) n) :
    {k // P k = true} :=
  h.rec fun n _ ih =>
    match hp : P n with
    | true => ⟨n, hp⟩
    | false => ih (n + 1) ⟨hp, rfl⟩

def findFuel (P : Nat → Bool) (h : ∃ k, P k = true) : {k // P k = true} :=
  findFuelAux P 0 (let ⟨k, hk⟩ := h; Nat.sub_self k ▸ findFuel_acc P hk k (Nat.le_refl k))
