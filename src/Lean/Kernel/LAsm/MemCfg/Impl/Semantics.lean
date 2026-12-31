/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.State
public import Lean.Kernel.LAsm.MemCfg.Impl.Syntax
import all Lean.Kernel.LAsm.State

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.MemCfg.Impl

@[expose] public section

def FnWp (w : AddrWidth) (argts : List Ty) (t_r : List Ty) : Type :=
  Body.Env w → Body.State w → vars Ty.Interp argts →
    (Body.State w → vars Ty.Interp t_r → Prop) → Prop

variable {w : AddrWidth}
abbrev Pre (w : AddrWidth) : List Ty → Type := fun t => Body.State w → vars Ty.Interp t → Prop

abbrev WpVarFn (w : AddrWidth) (Fn : List Ty → List Ty → Type) : Var := ⟨Ty.Interp, Pre w, Fn⟩

abbrev WpVar (w : AddrWidth) : Var := WpVarFn w (FnWp w)

inductive Body.Wp {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    {t : List Ty} (env : Body.Env w) :
    Body.State w → (b : Body (WpVarFn w Fn) t) → (Q : Body.State w → vars Ty.Interp t → Prop) → Prop
  | ret {state} {Q v} : Q state (evalArgs v) → Wp runFn env state (.ret v) Q
  | call {state f x k Q Q'} :
    runFn f env state (evalArgs x) Q' →
    (∀ state' r, Q' state' r → Wp runFn env state' (k r) Q) →
    Wp runFn env state (.call f x k) Q
  | letin {state} {t' k Q} {Q' : Body.State w → vars Ty.Interp t' → Prop} {argts args}
      {op : Op argts t'} :
    op.Wp (evalArgs args) (Q' state) →
    (∀ x, Q' state x → Wp runFn env state (k x) Q) →
    Wp runFn env state (.letin args op k) Q
  | memop {state t' k Q} {Q' : Body.State w → vars Ty.Interp t' → Prop} {argts args}
      {op : MemOp argts t'} :
    MemOp.Wp env.ro state.mem op (evalArgs args) (fun m' r => Q' (state.withMem m') r) →
    (∀ state' x, Q' state' x → Wp runFn env state' (k x) Q) →
    Wp runFn env state (.memop args op k) Q
  | ite {state} {c : Arg (WpVarFn w Fn) .bool} {Q e_t e_f} :
    (c.eval = 1#1 → Wp runFn env state e_t Q) →
    (c.eval = 0#1 → Wp runFn env state e_f Q) →
    Wp runFn env state (.ite c e_t e_f) Q
  | goto {state l Q arg} :
    l state (evalArgs arg) →
    Wp runFn env state (.goto arg l) Q
  | loop {state} {Q} {t_b t_c : List Ty} {arg body after} (P_c : Pre w t_c) (P_b : Pre w t_b) :
    Wp runFn env state (body P_c P_b (evalArgs arg)) Q →
    (∀ state' arg_c, P_c state' arg_c →
      Wp runFn env state' (@Body.loop (WpVarFn w Fn) t t_c t_b (varArgs arg_c) body after) Q) →
    (∀ state' arg_b, P_b state' arg_b → Wp runFn env state' (after arg_b) Q) →
    Wp runFn env state (@Body.loop (WpVarFn w Fn) t t_c t_b arg body after) Q

def FuncDef.Wp {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    {argts : List Ty} {t_r : List Ty}
    (env : Body.Env w) (state : Body.State w)
    (f : FuncDef w (WpVarFn w Fn) argts t_r) (args : vars Ty.Interp argts)
    (Q' : Body.State w → vars Ty.Interp t_r → Prop) : Prop :=
  match f with
  | stackalloc size alignment k =>
    ∀ (a : BitVec w.bits) (b : ByteArray),
      a ≠ 0 →
      b.size = size →
      a.toNat % alignment.bytes = 0 →
      a.toNat + size < 2 ^ w.bits →
      let mb := b.toList.At a
      state.mem.inter mb = ∅ ∧ env.ro.inter mb = ∅ →
      Wp runFn env (state.withMem (state.mem.union mb)) (k a) args
        (fun (state' : Body.State w) (r : vars Ty.Interp t_r) =>
        ∃ (memM : Mem w.bits) (b' : ByteArray),
          b'.size = size ∧
          let mb' := b'.toList.At a
          memM.inter mb' = ∅ ∧ mb'.union memM = state'.mem ∧
          Q' (state'.withMem memM) r)
  | body b => Body.Wp runFn env state (b args) Q'

def ByteArrayExpr.Wp {var : Var} : ByteArrayExpr var → (ByteArray → Prop) → Prop
  | .literal bs, Q => Q bs
  | .uninit n, Q => ∀ b : ByteArray, b.size = n → Q b

def allocDataWp {var : Var} (state : Module.State w) (alignment : Align)
    (init : ByteArrayExpr var) (k : BitVec w.bits → Mem w.bits → Prop) : Prop :=
  init.Wp (fun b =>
    ∀ (a : BitVec w.bits),
      a ≠ 0 →
      a.toNat % alignment.bytes = 0 →
      a.toNat + b.size < 2 ^ w.bits →
      let mb := b.toList.At a
      state.initState.mem.inter mb = ∅ ∧ state.initEnv.ro.inter mb = ∅ →
      k a mb)

end

public section

def Module.Wp {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    (state : Module.State w) {sig : List FnTy} (mod : Module w (WpVarFn w Fn) sig)
    (Q : Module.State w → fns Fn sig → Prop) : Prop :=
  match mod with
  | @letro _ _ sig alignment init k =>
    allocDataWp state alignment init fun a mb =>
      Wp runFn ⟨state.mem, state.romem.union mb⟩ (k a) Q
  | @letmem _ _ sig alignment init k =>
    allocDataWp state alignment init fun a mb =>
      Wp runFn ⟨state.mem.union mb, state.romem⟩ (k a) Q
  | @letfn _ _ sig t_r argts f k =>
    ∃ (F : Fn argts t_r),
      (∀ (env' : Body.Env w) (s' : Body.State w)
         (Q' : Body.State w → vars Ty.Interp t_r → Prop) args,
        runFn F env' s' args Q' → FuncDef.Wp runFn env' s' f args Q') ∧
      Wp runFn state (k F) Q
  | ret funcs => Q state funcs

end

end Lean.Kernel.LAsm.MemCfg.Impl
