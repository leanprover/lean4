module

public import Simple.Semantics

@[expose] public section

inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  | oom
  deriving DecidableEq, Repr

def Res.bind {α β} (x : Res α) (f : α → Res β) : Res β :=
  match x with
  | .ok v => f v
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel
  | .oom => .oom

def Res.isOk {α} : Res α → Bool
  | .ok _ => true
  | .stuck => false
  | .outOfFuel => false
  | .oom => false

def Res.getOk {α} : (r : Res α) → r.isOk = true → α
  | .ok v, _ => v

theorem Res.bind_eq_ok {α β} {x : Res α} {f : α → Res β} {r}
    (h : x.bind f = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | ok v => exact ⟨v, rfl, h⟩
  | stuck => cases h
  | outOfFuel => cases h
  | oom => cases h

def dataStart : Nat := 4096
def dataLimit : Nat := 2 ^ 63
def stackTop : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 4096)

def Mem.unmapRegion (m : Mem 64) (p : BitVec 64) (sz : Nat) : Mem 64 :=
  (List.range sz).foldl (fun acc i => acc.erase (p + BitVec.ofNat 64 i)) m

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

def bvAddc {n : Nat} (a b : BitVec n) (cin : BitVec 1) : BitVec n × BitVec 1 :=
  (a + b + BitVec.zeroExtend n cin, boolToBv (a.toNat + b.toNat + cin.toNat ≥ 2 ^ n))

def bvSubb {n : Nat} (a b : BitVec n) (bin : BitVec 1) : BitVec n × BitVec 1 :=
  (a - b - BitVec.zeroExtend n bin, boolToBv (a.toNat < b.toNat + bin.toNat))

def f32ToBits (x : Float32) : BitVec 32 :=
  if x.isNaN then 0x7fc00000#32 else x.toBits.toBitVec

def f64ToBits (x : Float) : BitVec 64 :=
  if x.isNaN then 0x7ff8000000000000#64 else x.toBits.toBitVec

def f32ToSi32Riscv (a : BitVec 32) : BitVec 32 :=
  let x := Float32.ofBits (UInt32.ofBitVec a)
  if x.isNaN || x ≥ 2147483648.0 then 0x7fffffff#32
  else if x ≤ -2147483648.0 then 0x80000000#32
  else x.toInt32.toBitVec

def f32ToSi64Riscv (a : BitVec 32) : BitVec 64 :=
  let x := Float32.ofBits (UInt32.ofBitVec a)
  if x.isNaN || x ≥ 9223372036854775808.0 then 0x7fffffffffffffff#64
  else if x ≤ -9223372036854775808.0 then 0x8000000000000000#64
  else x.toInt64.toBitVec

def f64ToSi32Riscv (a : BitVec 64) : BitVec 32 :=
  let x := Float.ofBits (UInt64.ofBitVec a)
  if x.isNaN || x ≥ 2147483648.0 then 0x7fffffff#32
  else if x ≤ -2147483648.0 then 0x80000000#32
  else x.toInt32.toBitVec

def f64ToSi64Riscv (a : BitVec 64) : BitVec 64 :=
  let x := Float.ofBits (UInt64.ofBitVec a)
  if x.isNaN || x ≥ 9223372036854775808.0 then 0x7fffffffffffffff#64
  else if x ≤ -9223372036854775808.0 then 0x8000000000000000#64
  else x.toInt64.toBitVec

def f32ToUi32Riscv (a : BitVec 32) : BitVec 32 :=
  let x := Float32.ofBits (UInt32.ofBitVec a)
  if x.isNaN || x ≥ 4294967296.0 then 0xffffffff#32
  else if x ≤ 0.0 then 0#32
  else x.toUInt32.toBitVec

def f32ToUi64Riscv (a : BitVec 32) : BitVec 64 :=
  let x := Float32.ofBits (UInt32.ofBitVec a)
  if x.isNaN || x ≥ 18446744073709551616.0 then 0xffffffffffffffff#64
  else if x ≤ 0.0 then 0#64
  else x.toUInt64.toBitVec

def f64ToUi32Riscv (a : BitVec 64) : BitVec 32 :=
  let x := Float.ofBits (UInt64.ofBitVec a)
  if x.isNaN || x ≥ 4294967296.0 then 0xffffffff#32
  else if x ≤ 0.0 then 0#32
  else x.toUInt32.toBitVec

def f64ToUi64Riscv (a : BitVec 64) : BitVec 64 :=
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
  | _, @Op.fadd .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) + Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.fadd .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) + Float.ofBits (UInt64.ofBitVec b)), ())
  | _, @Op.fsub .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) - Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.fsub .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) - Float.ofBits (UInt64.ofBitVec b)), ())
  | _, @Op.fmul .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) * Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.fmul .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) * Float.ofBits (UInt64.ofBitVec b)), ())
  | _, @Op.fdiv .Fp32, (a, b, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a) / Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.fdiv .Fp64, (a, b, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a) / Float.ofBits (UInt64.ofBitVec b)), ())
  | _, @Op.ffma .Fp32, (a, b, c, ()) =>
    (f32ToBits (Float32.fma (Float32.ofBits (UInt32.ofBitVec a))
      (Float32.ofBits (UInt32.ofBitVec b)) (Float32.ofBits (UInt32.ofBitVec c))), ())
  | _, @Op.ffma .Fp64, (a, b, c, ()) =>
    (f64ToBits (Float.fma (Float.ofBits (UInt64.ofBitVec a))
      (Float.ofBits (UInt64.ofBitVec b)) (Float.ofBits (UInt64.ofBitVec c))), ())
  | _, @Op.fsqrt .Fp32, (a, ()) =>
    (f32ToBits (Float32.ofBits (UInt32.ofBitVec a)).sqrt, ())
  | _, @Op.fsqrt .Fp64, (a, ()) =>
    (f64ToBits (Float.ofBits (UInt64.ofBitVec a)).sqrt, ())
  | _, @Op.fneg .Fp32, (a, ()) => (a ^^^ 0x80000000#32, ())
  | _, @Op.fneg .Fp64, (a, ()) => (a ^^^ 0x8000000000000000#64, ())
  | _, @Op.fabs .Fp32, (a, ()) => (a &&& 0x7fffffff#32, ())
  | _, @Op.fabs .Fp64, (a, ()) => (a &&& 0x7fffffffffffffff#64, ())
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
  | _, @Op.feq .Fp32, (a, b, ()) =>
    (boolToBv (Float32.ofBits (UInt32.ofBitVec a) == Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.feq .Fp64, (a, b, ()) =>
    (boolToBv (Float.ofBits (UInt64.ofBitVec a) == Float.ofBits (UInt64.ofBitVec b)), ())
  | _, @Op.fne .Fp32, (a, b, ()) =>
    (boolToBv (Float32.ofBits (UInt32.ofBitVec a) != Float32.ofBits (UInt32.ofBitVec b)), ())
  | _, @Op.fne .Fp64, (a, b, ()) =>
    (boolToBv (Float.ofBits (UInt64.ofBitVec a) != Float.ofBits (UInt64.ofBitVec b)), ())
  | _, @Op.funo .Fp32, (a, b, ()) =>
    (boolToBv ((Float32.ofBits (UInt32.ofBitVec a)).isNaN || (Float32.ofBits (UInt32.ofBitVec b)).isNaN), ())
  | _, @Op.funo .Fp64, (a, b, ()) =>
    (boolToBv ((Float.ofBits (UInt64.ofBitVec a)).isNaN || (Float.ofBits (UInt64.ofBitVec b)).isNaN), ())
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
  | _, @Op.ftosi .Fp32 .W32, (a, ()) => (f32ToSi32Riscv a, ())
  | _, @Op.ftosi .Fp32 .W64, (a, ()) => (f32ToSi64Riscv a, ())
  | _, @Op.ftosi .Fp64 .W32, (a, ()) => (f64ToSi32Riscv a, ())
  | _, @Op.ftosi .Fp64 .W64, (a, ()) => (f64ToSi64Riscv a, ())
  | _, @Op.ftoui .Fp32 .W32, (a, ()) => (f32ToUi32Riscv a, ())
  | _, @Op.ftoui .Fp32 .W64, (a, ()) => (f32ToUi64Riscv a, ())
  | _, @Op.ftoui .Fp64 .W32, (a, ()) => (f64ToUi32Riscv a, ())
  | _, @Op.ftoui .Fp64 .W64, (a, ()) => (f64ToUi64Riscv a, ())
  | _, @Op.sitof .Fp32 .W32, (a, ()) => (f32ToBits (Int32.ofBitVec a).toFloat32, ())
  | _, @Op.sitof .Fp32 .W64, (a, ()) => (f32ToBits (Int64.ofBitVec a).toFloat32, ())
  | _, @Op.sitof .Fp64 .W32, (a, ()) => (f64ToBits (Int32.ofBitVec a).toFloat, ())
  | _, @Op.sitof .Fp64 .W64, (a, ()) => (f64ToBits (Int64.ofBitVec a).toFloat, ())
  | _, @Op.uitof .Fp32 .W32, (a, ()) => (f32ToBits (UInt32.ofBitVec a).toFloat32, ())
  | _, @Op.uitof .Fp32 .W64, (a, ()) => (f32ToBits (UInt64.ofBitVec a).toFloat32, ())
  | _, @Op.uitof .Fp64 .W32, (a, ()) => (f64ToBits (UInt32.ofBitVec a).toFloat, ())
  | _, @Op.uitof .Fp64 .W64, (a, ()) => (f64ToBits (UInt64.ofBitVec a).toFloat, ())
  -- copy & select
  | _, .copy, (a, ()) => (a, ())
  | _, .select, (c, a, b, ()) => (if c == 1#1 then a else b, ())
  -- counting operations
  | _, .ctz, (a, ()) => (bvCtz a, ())
  | _, .clz, (a, ()) => (bvClz a, ())
  | _, .popcnt, (a, ()) => (bvPopcnt a, ())
  -- add with carry / sub with borrow
  | _, .addc, (a, b, cin, ()) =>
    let (s, c) := bvAddc a b cin
    (s, c, ())
  | _, .subb, (a, b, bin, ()) =>
    let (d, c) := bvSubb a b bin
    (d, c, ())

def MemOp.interp {ts : List type} (env : Body.Env) (state : Body.State) :
    (argts : List type) → MemOp argts ts → vars type.Interp argts →
      (Body.State × Option (vars type.Interp ts))
  | _, .load _ mW dst ext, (a, ()) =>
    let addr := BitVec.zeroExtend 64 a
    match state.mem.loadBytes addr mW.bytes <|> env.romem.loadBytes addr mW.bytes with
    | none => (state, .none)
    | some bs => (state, .some (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ()))
  | _, .store _ mW _, (a, v, ()) =>
    let addr := BitVec.zeroExtend 64 a
    match state.mem.loadBytes addr mW.bytes with
    | none => (state, .none)
    | some _ => (⟨state.mem.storeBytes addr (Nat.toBytes mW.bytes v.toNat)⟩, .some ())
  | _, .prefetch _ _, (_, ()) => (state, .some ())

abbrev FnValRes (argts : List type) (t_r : type) : Type :=
  Body.Env → BitVec 64 → Body.State → vars type.Interp argts → Res (Body.State × t_r.Interp)
abbrev LabelVal (ts : List type) : Type :=
  Body.Env → BitVec 64 → Body.State → vars type.Interp ts → Res AnyVal

abbrev InterpVar : VarTy := ⟨type.Interp, LabelVal, FnValRes⟩

def Body.interp (fuel : Nat) {t : type} (env : Body.Env) (sp : BitVec 64) (state : Body.State) :
    Body InterpVar t → Res AnyVal
  | .ret v => .ok ⟨state, t, v⟩
  | .call f x k =>
    (f env sp state x).bind fun (state', r) => interp fuel env sp state' (k r)
  | .letin argts args op k => interp fuel env sp state (k (op.interp argts args))
  | .memop argts args op k =>
    match op.interp env state argts args with
    | (_, .none) => .stuck
    | (state', .some x) => interp fuel env sp state' (k x)
  | .ite c e_t e_f => if c == 1#1 then interp fuel env sp state e_t else interp fuel env sp state e_f
  | .goto arg l => l env sp state arg
  | .loop init body after =>
    let break_ := fun env' sp' state' b => interp fuel env' sp' state' (after b)
    runLoop (fun continue_ env' sp' state' a => interp fuel env' sp' state' (body continue_ break_ a))
      fuel env sp state init
  | .unreach => .stuck
where runLoop {α : Type}
    (step : (Body.Env → BitVec 64 → Body.State → α → Res AnyVal) →
      Body.Env → BitVec 64 → Body.State → α → Res AnyVal) :
    (fuel : Nat) → Body.Env → BitVec 64 → Body.State → α → Res AnyVal
  | 0, _, _, _, _ => .outOfFuel
  | fuel + 1, env, sp, state, a => step (runLoop step fuel) env sp state a

def FuncDef.interp (fuel : Nat) {argts t_r} :
    FuncDef InterpVar argts t_r → FnValRes argts t_r
  | .stackalloc size alignment k => fun env sp state args =>
    let align := alignment.bytes
    if sp.toNat ≥ dataLimit + size.toNat + align then
      let raw := sp.toNat - size.toNat
      let pNat := (raw / align) * align
      let p := BitVec.ofNat 64 pNat
      let bs := List.replicate size.toNat 0
      (FuncDef.interp fuel (k p) env p ⟨state.mem.storeBytes p bs⟩ args).bind fun (state', r) =>
        .ok (⟨Mem.unmapRegion state'.mem p size.toNat⟩, r)
    else .oom
  | .body b => fun env sp state args =>
    (Body.interp fuel env sp state (b args)).bind (AnyVal.get t_r)

def alignUp (addr alignment : Nat) : Nat :=
  if alignment == 0 then addr else ((addr + alignment - 1) / alignment) * alignment

def Module.interp (fuel : Nat) {sig} (state : Module.State) (addr : Nat) :
    Module InterpVar sig → Res (Module.State × Nat × fns FnValRes sig)
  | .letconst argts args op k => interp fuel state addr (k (op.interp argts args))
  | .letmemUninit size alignment k =>
    let aligned := alignUp addr alignment.bytes
    if aligned + size.toNat ≤ dataLimit then
      let a := BitVec.ofNat 64 aligned
      let bs := List.replicate size.toNat 0
      interp fuel ⟨state.mem.storeBytes a bs, state.romem⟩ (aligned + size.toNat) (k a)
    else .oom
  | .letmemLiteral alignment bs k =>
    let aligned := alignUp addr alignment.bytes
    if aligned + bs.size ≤ dataLimit then
      let a := BitVec.ofNat 64 aligned
      interp fuel ⟨state.mem.storeBytes a bs.toList, state.romem⟩ (aligned + bs.size) (k a)
    else .oom
  | .letromem alignment bs k =>
    let aligned := alignUp addr alignment.bytes
    if aligned + bs.size ≤ dataLimit then
      let a := BitVec.ofNat 64 aligned
      interp fuel ⟨state.mem, state.romem.storeBytes a bs.toList⟩ (aligned + bs.size) (k a)
    else .oom
  | .letfn _ f k =>
    interp fuel state addr (k (FuncDef.interp fuel f))
  | .export_ funcs => .ok (state, addr, funcs)

abbrev FitVar : VarTy := ⟨fun t => Option t.Interp, fun _ => Unit, fun _ _ => Option Nat⟩

def varsNone : (l : List type) → vars (fun t => Option t.Interp) l
  | [] => ()
  | _ :: ts => (none, varsNone ts)

def varsSome : {l : List type} → vars type.Interp l → vars (fun t => Option t.Interp) l
  | [], () => ()
  | _ :: _, (a, la) => (some a, varsSome la)

def varsSeq : {l : List type} → vars (fun t => Option t.Interp) l → Option (vars type.Interp l)
  | [], () => some ()
  | _ :: _, (oa, ola) =>
    match oa, varsSeq ola with
    | some a, some la => some (a, la)
    | _, _ => none

def Body.maxStack {t : type} : Body FitVar t → Option Nat
  | .ret _ => some 0
  | .call f _ k =>
    match f, Body.maxStack (k none) with
    | some sf, some sk => some (max sf sk)
    | _, _ => none
  | .letin _ _ _ k => Body.maxStack (k (varsNone _))
  | .memop _ _ _ k => Body.maxStack (k (varsNone _))
  | .ite _ e_t e_f =>
    match Body.maxStack e_t, Body.maxStack e_f with
    | some st, some sf => some (max st sf)
    | _, _ => none
  | .goto _ _ => some 0
  | .loop _ body after =>
    match Body.maxStack (body () () (varsNone _)), Body.maxStack (after (varsNone _)) with
    | some sb, some sa => some (max sb sa)
    | _, _ => none
  | .unreach => some 0

def FuncDef.maxStack {argts t_r} : FuncDef FitVar argts t_r → Option Nat
  | .stackalloc size alignment k =>
    match size, FuncDef.maxStack (k none) with
    | some s, some rest => some (s.toNat + alignment.bytes + rest)
    | _, _ => none
  | .body b => Body.maxStack (b (varsNone _))

def Module.staticBounds (addr : Nat) {sig} :
    Module FitVar sig → Option (Nat × fns (fun _ _ => Option Nat) sig)
  | .letconst argts args op k =>
    let res := match varsSeq args with
      | some xs => varsSome (op.interp argts xs)
      | none => varsNone _
    Module.staticBounds addr (k res)
  | .letmemUninit size alignment k =>
    match size with
    | some s =>
      let aligned := alignUp addr alignment.bytes
      Module.staticBounds (aligned + s.toNat) (k (some (BitVec.ofNat 64 aligned)))
    | none => none
  | .letmemLiteral alignment bs k =>
    let aligned := alignUp addr alignment.bytes
    Module.staticBounds (aligned + bs.size) (k (some (BitVec.ofNat 64 aligned)))
  | .letromem alignment bs k =>
    let aligned := alignUp addr alignment.bytes
    Module.staticBounds (aligned + bs.size) (k (some (BitVec.ofNat 64 aligned)))
  | .letfn _ f k => Module.staticBounds addr (k (FuncDef.maxStack f))
  | .export_ fs => some (addr, fs)

def Module.allocFits (mod : PModuleTy byteArraySig) (bs₁ bs₂ bs₃ : ByteArray) : Bool :=
  match Module.staticBounds dataStart (mod FitVar) with
  | some (endAddr, (some maxStk, ())) =>
    decide (endAddr + bs₁.size + bs₂.size + bs₃.size ≤ dataLimit ∧
      dataLimit + maxStk ≤ stackTop.toNat)
  | _ => false

def callInterpFuel (fuel : Nat) (mod : PModuleTy byteArraySig)
    (bs₁ bs₂ bs₃ : ByteArray) : Res ByteArrayRetTy :=
  (Module.interp fuel ⟨∅, ∅⟩ dataStart (mod InterpVar)).bind fun (state₀, addr₀, funcs) =>
  if addr₀ + bs₁.size + bs₂.size + bs₃.size ≤ dataLimit then
    let addr₁ := BitVec.ofNat 64 addr₀
    let mem₁ := state₀.mem.storeBytes addr₁ bs₁.toList
    let addr₂ := BitVec.ofNat 64 (addr₀ + bs₁.size)
    let mem₂ := mem₁.storeBytes addr₂ bs₂.toList
    let addr₃ := BitVec.ofNat 64 (addr₀ + bs₁.size + bs₂.size)
    let mem₃ := mem₂.storeBytes addr₃ bs₃.toList
    let args := (addr₁, BitVec.ofNat 64 bs₁.size,
                 addr₂, BitVec.ofNat 64 bs₂.size,
                 addr₃, BitVec.ofNat 64 bs₃.size, ())
    (funcs.1 ⟨state₀.romem⟩ stackTop ⟨mem₃⟩ args).bind fun (state', val) =>
      match state'.mem.loadBytes addr₁ bs₁.size, state'.mem.loadBytes addr₂ bs₂.size,
        state'.mem.loadBytes addr₃ bs₃.size with
      | some l₁, some l₂, some l₃ => .ok (⟨⟨l₁⟩⟩, ⟨⟨l₂⟩⟩, ⟨⟨l₃⟩⟩, val)
      | _, _, _ => .stuck
  else .oom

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
