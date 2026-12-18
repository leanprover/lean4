module

public import LAsm.Mem
public import LAsm.MemCfg.Impl.Syntax

@[expose] public section

namespace LAsm.MemCfg.Impl

open LAsm.Impl

structure Module.State where
  mem : Mem 64
  romem : Mem 64

structure Module.Env

structure Body.State where
  mem : Mem 64

structure Body.Env where
  romem : Mem 64

def FnWp (argts : List Ty) (t_r : Ty): Type :=
  Body.Env → Body.State → vars Ty.Interp argts → (Body.State → Ty.Interp t_r → Prop) → Prop

def MemOp.Wp {ts : List Ty} (env : Body.Env) (s : Body.State) :
    (argts : List Ty) → (op : MemOp argts ts) →
      (args : vars Ty.Interp argts) → (Q : Body.State → vars Ty.Interp ts → Prop) → Prop
  | _, .load _ mW dst ext, (a, ()), Q =>
    let addr := BitVec.zeroExtend 64 a
    ∃ bs, (s.mem.loadBytes addr mW.bytes = .some bs ∨ env.romem.loadBytes addr mW.bytes = .some bs) ∧
      Q s (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ())
  | _, .store _ mW _, (a, x, ()), Q =>
    let addr := BitVec.zeroExtend 64 a
    (s.mem.loadBytes addr mW.bytes).isSome ∧
      Q ⟨s.mem.storeBytes addr (Nat.toBytes mW.bytes x.toNat)⟩ ()
  | _, .prefetch _ _, (_, ()), Q => Q s ()

abbrev Pre : List Ty → Type := fun t => Body.Env → Body.State → vars Ty.Interp t → Prop

abbrev WpVar : Var := ⟨ Ty.Interp, Pre, FnWp ⟩

inductive Body.Wp {t : Ty} (env : Body.Env) : Body.State → (b : Body WpVar t) → (Q : Body.State → Ty.Interp t → Prop) → Prop
  | ret {state} {Q v} : Q state v → Wp env state (.ret v) Q
  | call {state f x k Q Q'} :
    f env state x Q' →
    (∀ state' r, Q' state' r → Wp env state' (k r) Q) →
    Wp env state (.call f x k) Q
  | letin {state} {t' k Q} {Q' : Body.State → vars Ty.Interp t' → Prop} {argts args op}:
    (op.Wp argts args (Q' state)) →
    (∀ x, Q' state x → Wp env state (k x) Q) →
    Wp env state (.letin args op k) Q
  | memop {state t' k Q} {Q' : Body.State → vars Ty.Interp t' → Prop} {argts args op}:
    (MemOp.Wp env state argts op args Q') →
    (∀ state' x, Q' state' x → Wp env state' (k x) Q) →
    Wp env state (.memop args op k) Q
  | ite {state} {c : BitVec 1} {Q e_t e_f} :
    (c = 1 → Wp env state e_t Q) →
    (c = 0 →  Wp env state e_f Q) →
    Wp env state (.ite c e_t e_f) Q
  | goto {state l Q arg} :
    l env state arg →
    Wp env state (.goto arg l) Q
  | loop {state} {Q} {t_b t_c : List Ty} {arg body after} (P_c : Pre t_c) (P_b : Pre t_b) :
    Wp env state ( body P_c P_b arg) Q →
    (∀ state' arg_c, P_c env state' arg_c → Wp env state' (@Body.loop WpVar t t_c t_b arg_c body after) Q) →
    (∀ state' arg_b, P_b env state' arg_b → Wp env state' (after arg_b) Q) →
    Wp env state (@Body.loop WpVar t t_c t_b arg body after) Q

def FuncDef.Wp {argts : List Ty} {t_r : Ty}
    (state : Module.State)
    (f : FuncDef WpVar argts t_r) (args : vars Ty.Interp argts)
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
    ∃ (Q' : Module.State → vars Ty.Interp t' → Prop),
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
  | ret funcs => Q state funcs

abbrev PBodyTy (t : Ty) := ∀ Var, Body Var t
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

abbrev FnVal (argts : List Ty) (t_r : Ty) : Type := Mem 64 → vars Ty.Interp argts → Mem 64 × t_r.Interp

end LAsm.MemCfg.Impl
