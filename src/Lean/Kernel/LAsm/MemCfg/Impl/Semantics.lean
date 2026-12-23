module

public import LAsm.Mem
public import LAsm.MemCfg.Impl.Syntax

@[expose] public section

namespace LAsm.MemCfg.Impl

open LAsm.Impl

structure Module.State (w : AddrWidth) where
  mem : Mem w.bits
  romem : Mem w.bits

structure Module.Env

structure Body.State (w : AddrWidth) where
  mem : Mem w.bits

structure Body.Env (w : AddrWidth) where
  romem : Mem w.bits

def FnWp (w : AddrWidth) (argts : List Ty) (t_r : List Ty) : Type :=
  Body.Env w → Body.State w → vars Ty.Interp argts →
    (Body.State w → vars Ty.Interp t_r → Prop) → Prop

variable {w : AddrWidth}

def MemOp.Wp {ts : List Ty} (env : Body.Env w) (s : Body.State w) :
    (argts : List Ty) → (op : MemOp argts ts) →
      (args : vars Ty.Interp argts) → (Q : Body.State w → vars Ty.Interp ts → Prop) → Prop
  | _, .load mW dst ext, (a, ()), Q =>
    a.toNat < 2 ^ w.bits ∧
      let addr := a.setWidth w.bits
      ∃ bs, (s.mem.loadBytes addr mW.bytes = .some bs ∨
          env.romem.loadBytes addr mW.bytes = .some bs) ∧
        Q s (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ())
  | _, .store mW _, (a, x, ()), Q =>
    a.toNat < 2 ^ w.bits ∧
      let addr := a.setWidth w.bits
      (s.mem.loadBytes addr mW.bytes).isSome ∧
        Q ⟨s.mem.storeBytes addr (Nat.toBytes mW.bytes x.toNat)⟩ ()
  | _, .prefetch _, (_, ()), Q => Q s ()

abbrev Pre (w : AddrWidth) : List Ty → Type := fun t => Body.State w → vars Ty.Interp t → Prop

abbrev WpVar (w : AddrWidth) : Var := ⟨ Ty.Interp, Pre w, FnWp w ⟩

inductive Body.Wp {t : List Ty} (env : Body.Env w) :
    Body.State w → (b : Body (WpVar w) t) → (Q : Body.State w → vars Ty.Interp t → Prop) → Prop
  | ret {state} {Q v} : Q state (evalArgs v) → Wp env state (.ret v) Q
  | call {state f x k Q Q'} :
    f env state (evalArgs x) Q' →
    (∀ state' r, Q' state' r → Wp env state' (k r) Q) →
    Wp env state (.call f x k) Q
  | letin {state} {t' k Q} {Q' : Body.State w → vars Ty.Interp t' → Prop} {argts args op} :
    (op.Wp argts (evalArgs args) (Q' state)) →
    (∀ x, Q' state x → Wp env state (k x) Q) →
    Wp env state (.letin args op k) Q
  | memop {state t' k Q} {Q' : Body.State w → vars Ty.Interp t' → Prop} {argts args op} :
    (MemOp.Wp env state argts op (evalArgs args) Q') →
    (∀ state' x, Q' state' x → Wp env state' (k x) Q) →
    Wp env state (.memop args op k) Q
  | ite {state} {c : Arg Ty.Interp .bool} {Q e_t e_f} :
    (c.eval = 1#1 → Wp env state e_t Q) →
    (c.eval = 0#1 →  Wp env state e_f Q) →
    Wp env state (.ite c e_t e_f) Q
  | goto {state l Q arg} :
    l state (evalArgs arg) →
    Wp env state (.goto arg l) Q
  | loop {state} {Q} {t_b t_c : List Ty} {arg body after} (P_c : Pre w t_c) (P_b : Pre w t_b) :
    Wp env state ( body P_c P_b (evalArgs arg)) Q →
    (∀ state' arg_c, P_c state' arg_c →
      Wp env state' (@Body.loop (WpVar w) t t_c t_b (varArgs arg_c) body after) Q) →
    (∀ state' arg_b, P_b state' arg_b → Wp env state' (after arg_b) Q) →
    Wp env state (@Body.loop (WpVar w) t t_c t_b arg body after) Q

def FuncDef.Wp {argts : List Ty} {t_r : List Ty}
    (state : Module.State w)
    (f : FuncDef w (WpVar w) argts t_r) (args : vars Ty.Interp argts)
    (Q' : Body.State w → vars Ty.Interp t_r → Prop) : Prop :=
  match f with
  | stackalloc size alignment k =>
    ∀ (a : BitVec w.bits) (b : ByteArray),
      a ≠ 0 →
      b.size = size →
      a.toNat % alignment.bytes = 0 →
      a.toNat + size < 2 ^ w.bits →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      Wp ⟨state.mem.union mb, state.romem⟩ (k a) args
        (fun (state' : Body.State w) (r : vars Ty.Interp t_r) =>
        ∃ (memM : Mem w.bits) (b' : ByteArray),
          b'.size = size ∧
          let mb' := b'.toList.At a
          memM.inter mb' = ∅ ∧ mb'.union memM = state'.mem ∧
          Q' ⟨memM⟩ r)
  | body b => Body.Wp ⟨state.romem⟩ ⟨state.mem⟩ (b args) Q'

def ByteArrayExpr.Wp : ByteArrayExpr → (ByteArray → Prop) → Prop
  | .literal bs, Q => Q bs
  | .uninit n, Q => ∀ b : ByteArray, b.size = n → Q b

def allocDataWp (state : Module.State w) (alignment : Align) (init : ByteArrayExpr)
    (k : BitVec w.bits → Mem w.bits → Prop) : Prop :=
  init.Wp (fun b =>
    ∀ (a : BitVec w.bits),
      a ≠ 0 →
      a.toNat % alignment.bytes = 0 →
      a.toNat + b.size < 2 ^ w.bits →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
      k a mb)

def Module.Wp (state : Module.State w) {sig : List FnTy} (mod : Module w (WpVar w) sig)
    (Q : Module.State w → fns (FnWp w) sig → Prop) : Prop :=
  match mod with
  | @letro _ _ sig alignment init k =>
    allocDataWp state alignment init (fun a mb => Wp ⟨state.mem, state.romem.union mb⟩ (k a) Q)
  | @letmem _ _ sig alignment init k =>
    allocDataWp state alignment init (fun a mb => Wp ⟨state.mem.union mb, state.romem⟩ (k a) Q)
  | @letfn _ _ sig t_r argts f k =>
    ∃ (F : FnWp w argts t_r),
    (∀ (romem' mem' : Mem w.bits) (Q' : Body.State w → vars Ty.Interp t_r → Prop) args,
        F ⟨romem'⟩ ⟨mem'⟩ args Q' → FuncDef.Wp ⟨mem', romem'⟩ f args Q') ∧
    Wp state (k F) Q
  | ret funcs => Q state funcs

abbrev PBodyTy (t : List Ty) := ∀ Var, Body Var t
abbrev PModuleTy (w : AddrWidth) (sig : List FnTy) := ∀ Var, Module w Var sig

abbrev byteArrayFnSig (w : AddrWidth) : FnTy := ⟨[w, w, w, w, w, w], [AluWidth.W64]⟩
abbrev byteArraySig (w : AddrWidth) : List FnTy := [byteArrayFnSig w]
abbrev ByteArrayRetTy : Type := ByteArray × ByteArray × ByteArray × BitVec 64

abbrev Module.State.AllocInit (state : Module.State w) (b : ByteArray)
    (Q : BitVec w.bits → Module.State w → Prop) :=
  ∀ a,
    a ≠ 0 →
    a.toNat + b.size < 2 ^ w.bits →
    let mb := b.toList.At a
    state.mem.inter mb = ∅ ∧ state.romem.inter mb = ∅ →
    Q a ⟨state.mem.union mb, state.romem⟩

-- TODO: extend definition to byteArraySig n with multiple fns per module
def CallWp (mod : PModuleTy w (byteArraySig w))
  (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop) : Prop :=
  (mod (WpVar w)).Wp ⟨∅, ∅⟩ (fun state f =>
    state.AllocInit bs₁ (fun addr₁ state => state.AllocInit bs₂ (fun addr₂ state => state.AllocInit bs₃ (fun addr₃ state =>
      (f.1) ⟨state.romem⟩ ⟨state.mem⟩
        (addr₁, BitVec.ofNat w.bits bs₁.size,
         addr₂, BitVec.ofNat w.bits bs₂.size,
         addr₃, BitVec.ofNat w.bits bs₃.size, ())
        (fun state' (val, ()) =>
          ∃ (bs₁' bs₂' bs₃' : ByteArray),
            bs₁'.size = bs₁.size ∧ bs₂'.size = bs₂.size ∧ bs₃'.size = bs₃.size ∧
            (∃ R, state'.mem =⋆ (Eq (bs₁'.toList.At addr₁) ⋆ Eq (bs₂'.toList.At addr₂) ⋆ Eq (bs₃'.toList.At addr₃) ⋆ R))
            ∧ Q (bs₁', bs₂', bs₃', val))))))

abbrev FnVal (w : AddrWidth) (argts : List Ty) (t_r : List Ty) : Type :=
  Mem w.bits → vars Ty.Interp argts → Mem w.bits × vars Ty.Interp t_r

end LAsm.MemCfg.Impl
