/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module

prelude
public import Init
public import Lean.Kernel.LAsm.MemCfg.Impl.Semantics
public import Lean.Kernel.LAsm.MemCfg.Impl.SyntaxRelations
public import Lean.Kernel.LAsm.MemCfg.Impl.Interp

open Lean.Kernel.LAsm

@[expose] public section

namespace Lean.Kernel.LAsm.MemCfg.Impl

theorem Body.Wp.letin_cps {w t t' argts args} {op : Op argts t'} {k}
    {Q : Body.State w → vars Ty.Interp t → Prop} {env : Body.Env w} {state : Body.State w} :
  op.Wp (evalArgs args) (fun x => Body.Wp env state (k x) Q) →
  Body.Wp env state (.letin args op k) Q :=
  fun h =>
    @Body.Wp.letin w t env state t' k Q
      (fun state x => Body.Wp env state (k x) Q) argts args op h (fun _ hx => hx)

theorem Body.Wp.loop_measure {w env state t t_c t_b body after}
    {Q : Body.State w → vars Ty.Interp t → Prop}
    (I : Nat → Pre w t_c) (P_b : Pre w t_b) {n arg} (hinit : I n state (evalArgs arg))
    (hbody : ∀ n state' a, I n state' a →
      Body.Wp env state' (body (fun state'' a' => ∃ m, m < n ∧ I m state'' a') P_b a) Q)
    (hafter : ∀ state' b, P_b state' b → Body.Wp env state' (after b) Q) :
    Body.Wp env state (.loop arg body after) Q :=
  .loop _ P_b (hbody n state (evalArgs arg) hinit)
    (fun _ a' ⟨_, _, ha⟩ => loop_measure I P_b (arg := varArgs a') (by rwa [evalArgs_varArgs]) hbody hafter)
    hafter
  termination_by n

-- def CallInterpTy := (mem : Mem 64) → (mod : PModuleTy byteArraySig) → (wp : Module.Wp mem (mod type.Interp Pre FnWp) (fun _ _ => True)) → (bs₁ bs₂ bs₃ : ByteArray)
--   → (∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)) → ByteArrayRetTy

-- def CallInterpSound (interp : CallInterpTy): Prop :=
--   ∀ (Q: ByteArrayRetTy → Prop) (mem : Mem 64) (mod : PModuleTy byteArraySig)
--   (wp : Module.Wp mem (mod type.Interp Pre FnWp) (fun _ _ => True))
--   (bs₁ bs₂ bs₃ : ByteArray)
--   (h : ∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)),
--   Q (interp mem mod wp bs₁ bs₂ bs₃ h)

-- theorem module_call_deterministic (mem : Mem 64)
--   (mod : PModuleTy byteArraySig)
--   (bs₁ bs₂ bs₃ : ByteArray) (wp : (mod type.Interp Pre FnWp).Wp mem (fun _ _ => True))
--   (callWp : (∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)))
--   (interp₁ interp₂: CallInterpTy)
--   (h₁: CallInterpSound interp₁) (h₂: CallInterpSound interp₂)
--   : interp₁ mem mod wp bs₁ bs₂ bs₃ callWp = interp₂ mem mod wp bs₁ bs₂ bs₃ callWp
--   := by
--     rcases callWp with ⟨ y, callWp ⟩
--     rw [← h₁ (Eq y) mem mod wp bs₁ bs₂ bs₃ (Exists.intro y callWp)]
--     rw [← h₂ (Eq y) mem mod wp bs₁ bs₂ bs₃ (Exists.intro y callWp)]

def CallInterpTy (w : AddrWidth) :=
  (mod : PModuleTy w (byteArraySig w)) → Module.Wf mod → (bs₁ bs₂ bs₃ : ByteArray) →
  Interp.Module.allocFits mod bs₁ bs₂ bs₃ = true →
  (∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)) → ByteArrayRetTy

def CallInterpSound {w : AddrWidth} (interp : CallInterpTy w) : Prop :=
  ∀ Q mod hwf bs₁ bs₂ bs₃ hfit h,
    CallWp mod bs₁ bs₂ bs₃ Q →
    Q (interp mod hwf bs₁ bs₂ bs₃ hfit h)

theorem module_call_deterministic {w : AddrWidth}
    mod hwf bs₁ bs₂ bs₃ hfit callWp
    (interp₁ interp₂ : CallInterpTy w)
    (h₁ : CallInterpSound interp₁) (h₂ : CallInterpSound interp₂) :
    interp₁ mod hwf bs₁ bs₂ bs₃ hfit callWp = interp₂ mod hwf bs₁ bs₂ bs₃ hfit callWp := by
  rcases callWp with ⟨y, hy⟩
  rw [← h₁ (Eq y) mod hwf bs₁ bs₂ bs₃ hfit ⟨y, hy⟩ hy]
  rw [← h₂ (Eq y) mod hwf bs₁ bs₂ bs₃ hfit ⟨y, hy⟩ hy]

end Lean.Kernel.LAsm.MemCfg.Impl
