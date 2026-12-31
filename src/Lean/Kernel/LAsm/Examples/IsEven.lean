/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm
import Lean.Kernel.LAsm.SemanticsLemmas
import Lean.Kernel.LAsm.ByteInterp
meta import Lean.Kernel.LAsm
meta import Lean.Kernel.LAsm.ByteInterp

/-!
# Public-API Parity Check (`IsEven`)

Demonstrates verifying an `AluWidth`- and `AddrWidth`-polymorphic parity-check module over the
public `LAsm` interface: proves `PFnDef.Wf`/`PModule.Wf` directly from
`Module.Rel`/`FnDef.Rel`/`Body.Rel`, `FnDef.Wp`, and full `CallWp` correctness without ever
matching on `AluWidth` or `AddrWidth`.
-/

namespace Lean.Kernel.LAsm.Examples.IsEven

open Lean.Kernel.LAsm

public section

/-- Parity-check function returning `1#1` iff `x` is even. -/
def isEvenFn (aw : AddrWidth := .W64) (w : AluWidth := .W64) :
    PFnDef aw [w] [.bool] := fun _var =>
  .body fun (x, ()) =>
  .letin () (.const (t := w) 0) fun (c0, ()) =>
  .letin () (.const (t := w) (.ofNat _ (w.bits - 1))) fun (cShift, ()) =>
  .letin (.var x, .var cShift, ()) .shl fun (lsb, ()) =>
  .letin (.var lsb, .var c0, ()) .eq fun (even, ()) =>
  .ret (.var even, ())

def isEvenMod (aw : AddrWidth := .W64) (w : AluWidth := .W64) :
    PModule aw [([w], [.bool])] := fun var =>
  Module.letfn (isEvenFn aw w var) fun f =>
  Module.ret (f, ())

theorem isEvenFn_wf (aw : AddrWidth := .W64) (w : AluWidth := .W64) : (isEvenFn aw w).Wf :=
  PFnDef.Wf.intro fun _ _ =>
    FnDef.Rel.body fun _ _ _ ⟨hx, _⟩ =>
      Body.Rel.letin Args.Rel.nil fun _ _ ⟨hc0, _⟩ =>
      Body.Rel.letin Args.Rel.nil fun _ _ ⟨hcShift, _⟩ =>
      Body.Rel.letin (Args.Rel.cons (Arg.Rel.var hx)
          (Args.Rel.cons (Arg.Rel.var hcShift) Args.Rel.nil)) fun _ _ ⟨hlsb, _⟩ =>
      Body.Rel.letin (Args.Rel.cons (Arg.Rel.var hlsb)
          (Args.Rel.cons (Arg.Rel.var hc0) Args.Rel.nil)) fun _ _ ⟨heven, _⟩ =>
      Body.Rel.ret (Args.Rel.cons (Arg.Rel.var heven) Args.Rel.nil)

theorem isEvenMod_wf (aw : AddrWidth := .W64) (w : AluWidth := .W64) : (isEvenMod aw w).Wf :=
  PModule.Wf.intro fun Vrel Frel =>
    Module.Rel.letfn ((isEvenFn_wf aw w).rel Vrel Frel)
      fun _ _ hf => Module.Rel.ret (Fns.Rel.cons hf Fns.Rel.nil)

private theorem shift_top_zero_iff {n : Nat} (hn : 0 < n) (x : BitVec n) :
    x <<< (n - 1) = 0 ↔ x.toNat % 2 = 0 := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv => lhs; rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
  rw [BitVec.toNat_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (0 : BitVec n).toNat = 0 from rfl, hpow, Nat.mul_mod_mul_right]
  constructor
  · intro h; exact (Nat.mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt hpos)
  · intro h; rw [h, Nat.zero_mul]

theorem isEvenFn_wp {aw : AddrWidth} {w : AluWidth} {env : Body.Env aw} {state : Body.State aw}
    (x : BitVec w.bits) (Q : Post aw [.bool])
    (hQ : ∀ r, (r = 1#1 ↔ x.toNat % 2 = 0) → Q state (r, ())) :
    FnDef.Wp env state (isEvenFn aw w (Var.sem aw)) (x, ()) Q := by
  unfold isEvenFn
  apply FnDef.Wp.body
  apply Body.Wp.letin; apply Op.Wp.const
  apply Body.Wp.letin; apply Op.Wp.const
  apply Body.Wp.letin; simp only [evalArgs, Arg.eval_var]; apply Op.Wp.shl
  apply Body.Wp.letin; simp only [evalArgs, Arg.eval_var]; apply Op.Wp.eq
  apply Body.Wp.ret
  simp only [evalArgs, Arg.eval_var]
  apply hQ
  have hpos := w.bits_pos
  have hlt : w.bits - 1 < 2 ^ w.bits := Nat.lt_trans (by omega) Nat.lt_two_pow_self
  have hmod : (BitVec.ofNat w.bits (w.bits - 1)).toNat % w.bits = w.bits - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  have hiff := shift_top_zero_iff hpos x
  by_cases h : x <<< (w.bits - 1) = 0
  · simp only [h, decide_true, BitVec.ofBool_true]; exact ⟨fun _ => hiff.mp h, fun _ => rfl⟩
  · simp only [h, decide_false, BitVec.ofBool_false]
    exact ⟨fun h1 => absurd h1 (by decide), fun he => absurd (hiff.mpr he) h⟩

theorem isEven_callWp (aw : AddrWidth := .W64) (w : AluWidth := .W64) (x : BitVec w.bits) :
    CallWp (isEvenMod aw w) 0 (x, ()) (fun (r, ()) => r = 1#1 ↔ x.toNat % 2 = 0) := by
  apply Module.Wp.letfn
  intro ms' f _ _ hf
  apply Module.Wp.ret
  apply hf _ _ _ _ (Body.Env.Sub.refl _)
  exact isEvenFn_wp x _ fun _ hr => Post.ret.intro hr

theorem isEven_callWp_eq (aw : AddrWidth := .W64) (w : AluWidth := .W64) (x : BitVec w.bits) :
    CallWp (isEvenMod aw w) 0 (x, ()) (Eq (BitVec.ofBool (x.toNat % 2 == 0), ())) :=
  (isEven_callWp aw w x).mono fun (r, ()) hr => congrArg (·, ()) <| by
    rcases BitVec.eq_zero_or_eq_one r with rfl | rfl
    · cases h : (x.toNat % 2 == 0)
      · rfl
      · exact absurd (hr.mpr (beq_iff_eq.mp h)) (by decide)
    · cases h : (x.toNat % 2 == 0)
      · exact absurd (beq_iff_eq.mpr (hr.mp rfl)) (by rw [h]; exact Bool.false_ne_true)
      · rfl

end

def runIsEven (aw : AddrWidth) (w : AluWidth) (x : BitVec w.bits) : Option (BitVec 1) :=
  (ByteInterp.eval1OfWp? (isEvenMod aw w) (isEvenMod_wf aw w) (x, ())
    ⟨_, isEven_callWp_eq aw w x⟩).map Prod.fst

#guard runIsEven .W32 .W32 7#32 == some 0#1
#guard runIsEven .W32 .W32 42#32 == some 1#1
#guard runIsEven .W64 .W32 7#32 == some 0#1
#guard runIsEven .W64 .W64 42#64 == some 1#1

end Lean.Kernel.LAsm.Examples.IsEven
