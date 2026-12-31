/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.MemLemmas
import Lean.Kernel.LAsm.FloatFmtLemmas
import Lean.Kernel.LAsm.TypesLemmas
public import Lean.Kernel.LAsm.MemCfg.Impl.Semantics
public import Lean.Kernel.LAsm.MemCfg.Impl.Interp
public import Lean.Kernel.LAsm.MemCfg.Impl.SyntaxRelations
import all Lean.Kernel.LAsm.Align
import all Lean.Kernel.LAsm.Impl.Ops
import all Lean.Kernel.LAsm.MemCfg.Impl.Interp
import all Lean.Kernel.LAsm.MemCfg.Impl.Semantics
import all Lean.Kernel.LAsm.State
import all Lean.Kernel.LAsm.Ops

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.MemCfg.Impl.Interp

theorem ByteArray.mk_toList (b : ByteArray) : ByteArray.mk (Array.mk b.toList) = b := by
  rw [_root_.Lean.Kernel.LAsm.ByteArray.toList_eq_data_toList]

theorem ByteArray.length_toList (b : ByteArray) : b.toList.length = b.size := by
  rw [_root_.Lean.Kernel.LAsm.ByteArray.toList_eq_data_toList]; cases b; rfl

private theorem f32ToBits_pack_ne_nan {u : Float.Model.UnpackedFloat} (h : u ≠ .notANumber) :
    f32ToBits (.ofModel (.pack u)) = FloatFmt.Fp32.pack u := by
  have hn : (Float32.ofModel (.pack u)).isNaN = false := FloatFmt.unpack_pack_not_isNaN .Fp32 h
  rw [f32ToBits, ite_eq_right (by simp [hn])]; rfl

private theorem f64ToBits_pack_ne_nan {u : Float.Model.UnpackedFloat} (h : u ≠ .notANumber) :
    f64ToBits (.ofModel (.pack u)) = FloatFmt.Fp64.pack u := by
  have hn : (Float.ofModel (.pack u)).isNaN = false := FloatFmt.unpack_pack_not_isNaN .Fp64 h
  rw [f64ToBits, ite_eq_right (by simp [hn])]; rfl

private theorem f32ToBits_packOrQNaN (u : Float.Model.UnpackedFloat) {Q : BitVec 32 → Prop}
    (h : FloatFmt.Fp32.packOrQNaN u Q) : Q (f32ToBits (.ofModel (.pack u))) := by
  cases u with
  | notANumber =>
    have hn : (Float32.ofModel (.pack .notANumber)).isNaN = true := by
      change (Float.Model.UnpackedFloat.unpack .binary32
        (Float.Model.UnpackedFloat.packedNaN .binary32)).isNaN = true
      decide
    rw [f32ToBits, ite_eq_left hn]
    exact h 0x7fc00000#32 (by decide)
  | infinity _ | zero _ | finite _ _ _ _ =>
    rw [f32ToBits_pack_ne_nan (by simp)]; exact h

private theorem f64ToBits_packOrQNaN (u : Float.Model.UnpackedFloat) {Q : BitVec 64 → Prop}
    (h : FloatFmt.Fp64.packOrQNaN u Q) : Q (f64ToBits (.ofModel (.pack u))) := by
  cases u with
  | notANumber =>
    have hn : (Float.ofModel (.pack .notANumber)).isNaN = true := by
      change (Float.Model.UnpackedFloat.unpack .binary64
        (Float.Model.UnpackedFloat.packedNaN .binary64)).isNaN = true
      decide
    rw [f64ToBits, ite_eq_left hn]
    exact h 0x7ff8000000000000#64 (by decide)
  | infinity _ | zero _ | finite _ _ _ _ =>
    rw [f64ToBits_pack_ne_nan (by simp)]; exact h

private theorem bvUmulx_eq {n : Nat} (a b : BitVec n) :
    bvUmulx a b = (BitVec.ofInt n ((a.toNat : Int) * (b.toNat : Int)),
      BitVec.ofInt n (((a.toNat : Int) * (b.toNat : Int)) >>> n)) := by
  simp [bvUmulx, BitVec.extractLsb', BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.two_mul, Nat.pow_add, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt),
    ← Int.natCast_mul, Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, -Int.natCast_pow,
    ← Int.natCast_ediv]

private theorem bvSmulx_eq {n : Nat} (a b : BitVec n) :
    bvSmulx a b = (BitVec.ofInt n (a.toInt * b.toInt),
      BitVec.ofInt n ((a.toInt * b.toInt) >>> n)) := by
  have hp : a.signExtend (2 * n) * b.signExtend (2 * n) =
      BitVec.ofInt (2 * n) (a.toInt * b.toInt) := by
    simp [BitVec.ofInt_mul, ← BitVec.toInt_signExtend_of_le (by omega : n ≤ 2 * n)]
  have h2 (k : Nat) : ((2 ^ k : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos k; omega
  have hpow : ((2 ^ (2 * n) : Nat) : Int) = (2 ^ n : Nat) * (2 ^ n : Nat) := by
    rw [← Int.natCast_mul, ← Nat.pow_add, Nat.two_mul]
  simp only [bvSmulx, hp]
  refine Prod.ext (BitVec.eq_of_toNat_eq (Int.natCast_inj.mp ?_))
      (BitVec.eq_of_toNat_eq (Int.natCast_inj.mp ?_)) <;>
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow,
      Int.shiftRight_eq_div_pow, Int.natCast_emod, Int.natCast_ediv,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (h2 _))]
  · rw [Nat.pow_zero, Int.natCast_one, Int.ediv_one, Int.emod_emod_of_dvd _ ⟨_, hpow⟩]
  · conv =>
      rhs; lhs; lhs; rw [← Int.emod_add_mul_ediv (a.toInt * b.toInt) (2 ^ (2 * n) : Nat)]
    rw [hpow, Int.mul_assoc, Int.add_mul_ediv_left _ _ (h2 n), Int.add_mul_emod_self_left]

private theorem f32_unpack_ofBits (a : BitVec 32) :
    (Float32.ofBits (UInt32.ofBitVec a)).toModel.unpack = FloatFmt.Fp32.unpack a :=
  FloatFmt.unpack_pack_unpack .Fp32 a

private theorem f64_unpack_ofBits (a : BitVec 64) :
    (Float.ofBits (UInt64.ofBitVec a)).toModel.unpack = FloatFmt.Fp64.unpack a :=
  FloatFmt.unpack_pack_unpack .Fp64 a

theorem Op.Wp_interp {t argts} (op : Op argts t) args Q (h : op.Wp args Q) :
    Q (Op.interp op args) := by
  rcases op with ⟨op⟩
  dsimp only [Op.Wp, Op.interp] at h ⊢
  cases op with
  | const _ => rcases args with ⟨⟩; exact h
  | neg | sext | zext | copy | ctz | clz | popcnt =>
    rcases args with ⟨a, ⟨⟩⟩; exact h
  | add | sub | mul | sdiv | udiv | srem | urem | or | xor | and | ashr | lshr | shl
  | sle | slt | sge | sgt | ule | ult | uge | ugt =>
    rcases args with ⟨a, b, ⟨⟩⟩; exact h
  | @fneg f | @fabs f =>
    rcases args with ⟨a, ⟨⟩⟩; cases f <;> exact h
  | umulx | rotl | rotr =>
    rcases args with ⟨a, b, ⟨⟩⟩
    simpa [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, bvUmulx_eq,
      BitVec.rotateLeft_mod_eq_rotateLeft, BitVec.rotateRight_mod_eq_rotateRight] using h
  | @smulx w =>
    rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp] at h ⊢
    rwa [bvSmulx_eq]
  | @fsqrt f =>
    rcases args with ⟨a, ⟨⟩⟩; cases f
    · simp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, Float32.sqrt, Float32.Model.sqrt,
        f32_unpack_ofBits] at h ⊢
      exact f32ToBits_packOrQNaN _ h
    · simp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, Float.sqrt, Float.Model.sqrt,
        f64_unpack_ofBits] at h ⊢
      exact f64ToBits_packOrQNaN _ h
  | @fadd f | @fsub f | @fmul f | @fdiv f =>
    rcases args with ⟨a, b, ⟨⟩⟩; cases f
    · simp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul,
        Mul.mul, HDiv.hDiv, Div.div, Float32.add, Float32.sub, Float32.mul, Float32.div,
        Float32.Model.add, Float32.Model.sub, Float32.Model.mul, Float32.Model.div,
        f32_unpack_ofBits] at h ⊢
      exact f32ToBits_packOrQNaN _ h
    · simp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul,
        Mul.mul, HDiv.hDiv, Div.div, Float.add, Float.sub, Float.mul, Float.div, Float.Model.add,
        Float.Model.sub, Float.Model.mul, Float.Model.div, f64_unpack_ofBits] at h ⊢
      exact f64ToBits_packOrQNaN _ h
  | @ffma f =>
    rcases args with ⟨a, b, c, ⟨⟩⟩; cases f
    · simp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, Float32.fma, Float32.Model.fma,
        f32_unpack_ofBits] at h ⊢
      exact f32ToBits_packOrQNaN _ h
    · simp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, Float.fma, Float.Model.fma, f64_unpack_ofBits] at h ⊢
      exact f64ToBits_packOrQNaN _ h
  | eq | ne =>
    rcases args with ⟨a, b, ⟨⟩⟩
    simpa [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp,
      show (a == b) = decide (a = b) from Bool.eq_iff_iff.mpr (by simp),
      show (a != b) = decide (a ≠ b) from Bool.eq_iff_iff.mpr (by simp)] using h
  | @feq f | @fne f | @funo f | @flt f | @fgt f | @fle f | @fge f =>
    rcases args with ⟨a, b, ⟨⟩⟩; cases f
    · simpa [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, BEq.beq, bne, LT.lt, LE.le, Float32.beq, Float32.Model.beq,
        Float32.isNaN, Float32.Model.isNaN, Float32.lt, Float32.Model.lt, Float32.le,
        Float32.Model.le, f32_unpack_ofBits] using h
    · simpa [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, BEq.beq, bne, LT.lt, LE.le, Float.beq, Float.Model.beq,
        Float.isNaN, Float.Model.isNaN, Float.lt, Float.Model.lt, Float.le,
        Float.Model.le, f64_unpack_ofBits] using h
  | exts =>
    rcases args with ⟨a, ⟨⟩⟩
    simp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, Float32.toFloat, Float32.Model.toFloat,
      f32_unpack_ofBits] at h ⊢
    exact f64ToBits_packOrQNaN _ h
  | truncd =>
    rcases args with ⟨a, ⟨⟩⟩
    simp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, Float.toFloat32, Float.Model.toFloat32,
      f64_unpack_ofBits] at h ⊢
    exact f32ToBits_packOrQNaN _ h
  | @ftosi f w =>
    rcases args with ⟨a, ⟨⟩⟩
    have hq := FloatFmt.truncTo_toInt f w a (Q := fun r => Q (r, ())) h
    cases f <;> cases w <;>
      simpa [interpOp, Float32.toInt32, Float32.toInt64, Float.toInt32, Float.toInt64,
        Float32.Model.toInt32, Float32.Model.toInt64, Float.Model.toInt32, Float.Model.toInt64,
        f32_unpack_ofBits, f64_unpack_ofBits] using hq
  | @ftoui f w =>
    rcases args with ⟨a, ⟨⟩⟩
    have hq := FloatFmt.truncTo_toUInt f w a (Q := fun r => Q (r, ())) h
    cases f <;> cases w <;>
      simpa [interpOp, Float32.toUInt32, Float32.toUInt64, Float.toUInt32, Float.toUInt64,
        Float32.Model.toUInt32, Float32.Model.toUInt64, Float.Model.toUInt32, Float.Model.toUInt64,
        f32_unpack_ofBits, f64_unpack_ofBits] using hq
  | @sitof w f =>
    rcases args with ⟨a, ⟨⟩⟩
    cases f
    · cases w <;>
        change Q (f32ToBits (.ofModel (.pack (.ofInt .binary32 a.toInt))), ()) <;>
        rwa [f32ToBits_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp32 a.toInt)]
    · cases w <;>
        change Q (f64ToBits (.ofModel (.pack (.ofInt .binary64 a.toInt))), ()) <;>
        rwa [f64ToBits_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp64 a.toInt)]
  | @uitof w f =>
    rcases args with ⟨a, ⟨⟩⟩
    cases f
    · cases w <;>
        change Q (f32ToBits (.ofModel (.pack (.ofInt .binary32 (a.toNat : Int)))), ()) <;>
        rwa [f32ToBits_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp32 (a.toNat : Int))]
    · cases w <;>
        change Q (f64ToBits (.ofModel (.pack (.ofInt .binary64 (a.toNat : Int)))), ()) <;>
        rwa [f64ToBits_pack_ne_nan (FloatFmt.ofInt_ne_nan .Fp64 (a.toNat : Int))]
  | select =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    simpa [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, BitVec.ofBool] using h
  | @addc w | @subb w =>
    rcases args with ⟨a, b, c, ⟨⟩⟩
    dsimp only [Lean.Kernel.LAsm.Impl.Op.Wp, interpOp, bvAddc, bvSubb] at h ⊢
    rw [BitVec.zeroExtend, ← BitVec.ofNat_toNat]
    cases w <;> grind [BitVec.ofBool]

theorem MemOp.Wp_interp {w : AddrWidth} {ts argts} (env : Body.Env w) (state : Body.State w)
    (op : MemOp argts ts) args (Q : Body.State w → vars Ty.Interp ts → Prop)
    (hdisj : env.ro.inter state.mem = ∅)
    (h : MemOp.Wp env.ro state.mem op args (fun m' r => Q (state.withMem m') r)) :
    ∃ state' x, MemOp.interp env state op args = (state', some x) ∧ Q state' x ∧
      (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  rcases op with ⟨op⟩
  dsimp only [MemOp.Wp, MemOp.interp] at h ⊢
  cases op with
  | load mW dst ext =>
    rcases args with ⟨a, ⟨⟩⟩
    obtain ⟨ha, bs, hm | hro, hq⟩ := h
    · exact ⟨state, _, by simp only [interpMemOp, ha, ↓reduceIte, hm]; rfl, hq, fun _ hk => hk⟩
    · have hnone := Mem.loadBytes_disjoint_none (Mem.inter_symm_empty hdisj) mW.bytes_pos hro
      exact ⟨state, _, by simp only [interpMemOp, ha, ↓reduceIte, hnone, hro]; rfl,
        hq, fun _ hk => hk⟩
  | store mW src =>
    rcases args with ⟨a, v, ⟨⟩⟩
    obtain ⟨ha, hok, hq⟩ := h
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hok
    refine ⟨_, (), by simp [interpMemOp, ha, hbs, Body.State.withMem], hq, fun k hk => ?_⟩
    exact Mem.storeBytes_mem_of_loadBytes_isSome
      (by simpa [Nat.toBytes_length] using hok) hk
  | prefetch hint =>
    rcases args with ⟨a, ⟨⟩⟩
    exact ⟨state, (), rfl, h, fun _ hk => hk⟩

def Res.Sat {α} (Q : α → Prop) : Res α → Prop
  | .ok v => Q v
  | .stuck => False
  | .outOfFuel => True
  | .oom => True

theorem Res.Sat.bind {α β} {x : Res α} {f : α → Res β} {P Q}
    (hx : x.Sat P) (hf : ∀ v, P v → (f v).Sat Q) : (x.bind f).Sat Q := by
  cases x <;> grind [Res.Sat, Res.bind]

private theorem Res.Sat.imp {α} {P Q : α → Prop} {r : Res α}
    (h : r.Sat P) (hpq : ∀ x, P x → Q x) : r.Sat Q := by
  cases r <;> first | exact hpq _ h | exact h

theorem Res.Sat_getOk {α Q} {r : Res α} (hok : r.isOk = true) (hsat : r.Sat Q) :
    Q (r.getOk hok) := by
  cases r <;> grind [Res.Sat, Res.isOk, Res.getOk]

abbrev EqRV : ∀ t, Ty.Interp t → Ty.Interp t → Prop := fun _ a b => a = b

private theorem dataLimit_props (w : AddrWidth) :
    dataStart < dataLimit w ∧ 2 * dataLimit w = 2 ^ w.bits := by
  cases w <;> decide

def MemBounded {w : AddrWidth} (ro m : Mem w.bits) (sp : BitVec w.bits) : Prop :=
  (∀ k : BitVec w.bits, k ∈ ro → k.toNat < dataLimit w) ∧
  (∀ k : BitVec w.bits, k ∈ m → k.toNat < dataLimit w ∨ sp.toNat ≤ k.toNat) ∧
  ro.inter m = ∅

private theorem MemBounded.of_subset {w : AddrWidth} {ro m m' : Mem w.bits} {sp : BitVec w.bits}
    (hb : MemBounded ro m sp) (hsub : ∀ k, k ∈ m' → k ∈ m) : MemBounded ro m' sp :=
  ⟨hb.1, fun k hk => hb.2.1 k (hsub k hk),
   Mem.inter_empty_of_disjoint fun k hkr hkm' =>
     Mem.not_mem_of_inter_empty hb.2.2 hkr (hsub k hkm')⟩

private theorem arg_eval_eq {L₁ L₂ F₁ F₂ t} {a₁ : Arg ⟨Ty.Interp, L₁, F₁⟩ t}
    {a₂ : Arg ⟨Ty.Interp, L₂, F₂⟩ t} (h : Arg.Forall₂ EqRV t a₁ a₂) : a₁.eval = a₂.eval := by
  cases h with | var hv => exact hv | imm _ => rfl

private theorem args_eval_eq {L₁ L₂ F₁ F₂} :
    ∀ {l} {xs₁ : args ⟨Ty.Interp, L₁, F₁⟩ l} {xs₂ : args ⟨Ty.Interp, L₂, F₂⟩ l},
      Args.Forall₂ EqRV l xs₁ xs₂ → evalArgs xs₁ = evalArgs xs₂
  | [], (), (), _ => rfl
  | _ :: _, (_, _), (_, _), ⟨h1, h2⟩ => Prod.ext (arg_eval_eq h1) (args_eval_eq h2)

def LabelSound {w : AddrWidth} {t : List Ty} (env : Body.Env w) (sp : BitVec w.bits)
    (Q : Body.State w → vars Ty.Interp t → Prop) :
    ∀ ts, Pre w ts → LabelVal w ts → Prop :=
  fun _ P l => ∀ state a, MemBounded env.ro state.mem sp → P state a →
    (l env sp state a).Sat fun r =>
      ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v ∧ (∀ k, k ∈ state'.mem → k ∈ state.mem)

def FnSound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop) :
    ∀ as t, Fn as t → FnValRes w as t → Prop :=
  fun _ _ F f => ∀ fuel env sp state args Q,
    MemBounded env.ro state.mem sp → runFn F env state args Q →
    (f fuel env sp state args).Sat fun r => Q r.1 r.2 ∧ (∀ k, k ∈ r.1.mem → k ∈ state.mem)

private theorem bv1_cases (c : BitVec 1) : c = 1#1 ∨ c = 0#1 := by
  have hlt := c.isLt
  have : c.toNat = 1 ∨ c.toNat = 0 := by omega
  rcases this with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

theorem Body.sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop} :
    ∀ (fuel : Nat) {t} {env : Body.Env w} {sp state Q b₁ b₂},
    Body.Forall₂ EqRV (LabelSound env sp Q) (FnSound runFn) b₁ b₂ →
    MemBounded env.ro state.mem sp →
    Body.Wp runFn env state b₁ Q →
    (Body.interp fuel env sp state b₂).Sat fun r =>
      ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v ∧ (∀ k, k ∈ state'.mem → k ∈ state.mem)
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | fuel + 1, _, env, sp, state, Q, _, _, h, hb, hw => by
    cases h with
    | ret hv =>
      cases hw with | ret hq =>
      rw [args_eval_eq hv] at hq; exact ⟨state, _, rfl, hq, fun _ hk => hk⟩
    | @call _ _ _ _ _ _ _ k₂ hf hx hk_rel =>
      cases hw with | call hfx hk =>
      rw [args_eval_eq hx] at hfx
      refine (hf fuel _ _ _ _ _ hb hfx).bind fun (state', v) ⟨hv, hsub⟩ => ?_
      have hsat := Body.sound fuel (hk_rel v v (Vars.Forall₂_eq_iff.mpr rfl)) (hb.of_subset hsub) (hk state' v hv)
      dsimp only
      cases hres : Body.interp fuel env sp state' (k₂ v) <;> simp only [hres, Res.Sat] at hsat ⊢
      rcases hsat with ⟨s'', v', hr, hq, hsub'⟩
      exact ⟨s'', v', hr, hq, fun k hk => hsub k (hsub' k hk)⟩
    | letin hx hk_rel =>
      cases hw with | letin hop hk =>
      rw [args_eval_eq hx] at hop
      exact Body.sound fuel (hk_rel _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hb (hk _ (Op.Wp_interp _ _ _ hop))
    | memop hx hk_rel =>
      cases hw with | memop hop hk =>
      rw [args_eval_eq hx] at hop
      obtain ⟨state', x, hstep, hq', hsub⟩ := MemOp.Wp_interp _ _ _ _ _ hb.2.2 hop
      simp only [Body.interp, hstep]
      have hsat := Body.sound fuel (hk_rel x x (Vars.Forall₂_eq_iff.mpr rfl)) (hb.of_subset hsub) (hk state' x hq')
      cases hres : Body.interp fuel env sp state' _ <;> simp only [hres, Res.Sat] at hsat ⊢
      rcases hsat with ⟨s'', v, hr, hq, hsub'⟩
      exact ⟨s'', v, hr, hq, fun k hk => hsub k (hsub' k hk)⟩
    | @ite c₁ _ _ _ _ _ hc htr hfr =>
      cases hw with | ite ht hf =>
      have hce := arg_eval_eq hc
      rcases bv1_cases c₁.eval with h1 | h0
      · simpa [Body.interp, ← hce, h1] using Body.sound fuel htr hb (ht h1)
      · simpa [Body.interp, ← hce, h0] using Body.sound fuel hfr hb (hf h0)
    | goto hx hl =>
      cases hw with | goto harg => rw [args_eval_eq hx] at harg; exact hl state _ hb harg
    | loop hinit hbody hafter =>
      cases hw with | loop _ _ hbw hcont haw =>
      rw [args_eval_eq hinit] at hbw
      exact Body.sound fuel (hbody _ _ _ _
        (fun state' a' hb' ha' =>
          Body.sound fuel (.loop (varArgs_rel (Vars.Forall₂_eq_iff.mpr rfl)) hbody hafter)
            hb' (hcont state' a' ha'))
        (fun state' b hb' hpb => Body.sound fuel (hafter b b (Vars.Forall₂_eq_iff.mpr rfl)) hb' (haw state' b hpb))
        _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hb hbw
    | unreach => cases hw

private theorem Mem.unmapRegion_apply {w : Nat} (m : Mem w)
    (p : BitVec w) (sz : Nat) (k : BitVec w) :
    Mem.unmapRegion m p sz k =
      if ∃ i < sz, k = p + BitVec.ofNat w i then none else m k := by
  unfold Mem.unmapRegion
  induction sz with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Mem.get?_erase, ih]
    by_cases hlast : k = p + BitVec.ofNat w n
    · subst hlast
      have hex : ∃ i < n + 1, p + BitVec.ofNat w n = p + BitVec.ofNat w i := ⟨n, by omega, rfl⟩
      simp only [↓reduceIte, hex]
    · simp only [hlast, ↓reduceIte]
      have hiff : (∃ i < n + 1, k = p + BitVec.ofNat w i) ↔
          (∃ i < n, k = p + BitVec.ofNat w i) := by
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases h : i = n
          · subst h; exact absurd rfl hlast
          · exact ⟨i, by omega, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
      by_cases hex : ∃ i < n, k = p + BitVec.ofNat w i
      · simp [hiff, hex]
      · simp [hiff, hex]

private theorem Mem.unmapRegion_union_At {w : Nat} {memM m_end : Mem w} {p : BitVec w}
    {b' : ByteArray} {sz : Nat}
    (hlen : b'.toList.length = sz)
    (hdisj : memM.inter (b'.toList.At p) = ∅)
    (hunion : (b'.toList.At p).union memM = m_end) :
    Mem.unmapRegion m_end p sz = memM := by
  funext k
  rw [Mem.unmapRegion_apply]
  by_cases hex : ∃ i < sz, k = p + BitVec.ofNat w i
  · rw [ite_eq_left hex]
    have hkb : k ∈ b'.toList.At p := by rw [mem_At_iff, hlen]; exact hex
    cases hm : memM k with
    | none => rfl
    | some _ => exact absurd hkb (Mem.not_mem_of_inter_empty hdisj (by simp [hm]))
  · rw [ite_eq_right hex, ← hunion]
    have hnb : k ∉ b'.toList.At p := by rw [mem_At_iff, hlen]; exact hex
    have hnone : (b'.toList.At p) k = none := by
      cases h : (b'.toList.At p) k with
      | none => rfl
      | some _ => exact absurd (by simp [h]) hnb
    simp [Mem.union, hnone]

private theorem alignUp_ge (addr alignment : Nat) : addr ≤ alignUp addr alignment := by
  unfold alignUp
  split
  · exact Nat.le_refl _
  · next h =>
    have hpos : 0 < alignment := by simp at h; omega
    have hmod := Nat.div_add_mod (addr + alignment - 1) alignment
    have hlt := Nat.mod_lt (addr + alignment - 1) hpos
    rw [Nat.mul_comm]
    omega

private theorem alignUp_mod (addr alignment : Nat) (hpos : 0 < alignment) :
    alignUp addr alignment % alignment = 0 := by
  unfold alignUp
  rw [ite_eq_right (by simp; omega)]
  exact Nat.mul_mod_left _ _

private theorem alignUp_one (addr : Nat) : alignUp addr 1 = addr := by
  simp [alignUp]

private theorem stackFrame_props {w : AddrWidth} {ro m : Mem w.bits} {sp : BitVec w.bits}
    (hb : MemBounded ro m sp) (size : Nat) (alignment : Nat) (hpos : 0 < alignment)
    (hroom : sp.toNat ≥ dataLimit w + size + alignment) :
    let raw := sp.toNat - size
    let pNat := (raw / alignment) * alignment
    let p := BitVec.ofNat w.bits pNat
    let b : ByteArray := ⟨Array.replicate size 0⟩
    let mb := b.toList.At p
    b.toList = List.replicate size 0 ∧
    b.size = size ∧
    p ≠ 0 ∧
    p.toNat = pNat ∧
    p.toNat % alignment = 0 ∧
    p.toNat + size < 2 ^ w.bits ∧
    m.inter mb = ∅ ∧
    ro.inter mb = ∅ ∧
    MemBounded ro (m.storeBytes p (List.replicate size 0)) p := by
  intro raw pNat p b mb
  have hspLt : sp.toNat < 2 ^ w.bits := sp.isLt
  have ⟨hdl0, hdl1⟩ := dataLimit_props w
  have hdivMod := Nat.div_add_mod raw alignment
  have hmodLt := Nat.mod_lt raw hpos
  have hpLe : pNat ≤ raw := by rw [Nat.mul_comm] at hdivMod; omega
  have hpGe : dataLimit w ≤ pNat := by
    have : pNat = raw - raw % alignment := by rw [Nat.mul_comm] at hdivMod; omega
    omega
  have hpLt : pNat < 2 ^ w.bits := by omega
  have hpToNat : p.toNat = pNat := by
    simp [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpLt]
  have hlist : b.toList = List.replicate size 0 := by
    rw [Lean.Kernel.LAsm.ByteArray.toList_eq_data_toList]; simp [b]
  have hblen : b.toList.length = size := by simp [hlist]
  have hlen : b.size = size := by rw [← ByteArray.length_toList]; exact hblen
  have hpNe : p ≠ 0 := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [hpToNat] at this
    change pNat = 0 at this
    dsimp only [dataStart] at hdl0
    omega
  have hpMod : p.toNat % alignment = 0 := by
    rw [hpToNat]; exact Nat.mul_mod_left _ _
  have hbound : pNat + b.toList.length ≤ 2 ^ w.bits := by rw [ByteArray.length_toList]; omega
  have hdisjM : m.inter mb = ∅ :=
    Mem.inter_empty_of_disjoint fun k hkm hkmb => by
      have h1 := hb.2.1 k hkm
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      omega
  have hdisjR : ro.inter mb = ∅ :=
    Mem.inter_empty_of_disjoint fun k hkr hkmb => by
      have h1 := hb.1 k hkr
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      omega
  refine ⟨hlist, hlen, hpNe, hpToNat, hpMod, by omega, hdisjM, hdisjR, hb.1, ?_, ?_⟩
  · intro k hk
    rw [Mem.storeBytes, Mem.mem_union_iff] at hk
    rcases hk with hkm | hkmb
    · rcases hb.2.1 k hkm with hlt | hge
      · exact .inl hlt
      · exact .inr (by omega)
    · rw [← hlist] at hkmb
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      exact .inr (by omega)
  · apply Mem.inter_empty_of_disjoint
    intro k hkr hk
    rw [Mem.storeBytes, Mem.mem_union_iff] at hk
    rcases hk with hkm | hkmb
    · exact Mem.not_mem_of_inter_empty hb.2.2 hkr hkm
    · rw [← hlist] at hkmb
      have h1 := hb.1 k hkr
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      omega

private theorem stackFrame_zero_ok {w : AddrWidth} {alignment : Align} {state : Module.State w} :
    let p := BitVec.ofNat w.bits alignment.bytes
    let b : ByteArray := ⟨#[]⟩
    p ≠ 0 ∧ b.size = 0 ∧ p.toNat % alignment.bytes = 0 ∧ p.toNat + 0 < 2 ^ w.bits ∧
    (state.mem.inter (b.toList.At p) = ∅ ∧ state.romem.inter (b.toList.At p) = ∅) ∧
    state.mem.union (b.toList.At p) = state.mem := by
  have hpos := alignment.bytes_pos
  have hlt : alignment.bytes < 2 ^ w.bits := by
    cases w <;> exact Nat.lt_of_le_of_lt alignment.bytes_le_4096 (by decide)
  have htn : (BitVec.ofNat w.bits alignment.bytes).toNat = alignment.bytes := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine ⟨fun h0 => by
      have := congrArg BitVec.toNat h0; rw [htn] at this
      change alignment.bytes = 0 at this; omega,
    rfl, by simp [htn], by omega, ⟨?_, ?_⟩, ?_⟩
  all_goals funext k; simp [Lean.Kernel.LAsm.ByteArray.toList_eq_data_toList, List.At, Mem.inter, Mem.union]

private theorem reclaim_zero {w : AddrWidth} {memM : Mem w.bits} {state' : Body.State w}
    {p : BitVec w.bits} {b' : ByteArray}
    (hlen : b'.size = 0) (hunion : (b'.toList.At p).union memM = state'.mem) : ⟨memM⟩ = state' := by
  have hnil : b'.toList = [] := List.eq_nil_of_length_eq_zero (by rw [ByteArray.length_toList]; exact hlen)
  rw [hnil] at hunion
  cases state'
  congr 1
  exact (show ([].At p).union memM = memM by funext k; simp [List.At, Mem.union]).symm.trans hunion

theorem FuncDef.sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {argts t_r} {f₁ : FuncDef w (WpVarFn w Fn) argts t_r}
    {f₂ : FuncDef w (InterpVar w) argts t_r}
    (h : FuncDef.Forall₂ EqRV (FnSound runFn) f₁ f₂) :
    ∀ fuel env sp state args Q,
      MemBounded env.ro state.mem sp →
      FuncDef.Wp runFn env state f₁ args Q →
      (FuncDef.interp f₂ fuel env sp state args).Sat fun r =>
        Q r.1 r.2 ∧ (∀ k, k ∈ r.1.mem → k ∈ state.mem) := by
  induction h with
  | @stackalloc size alignment _ _ _ ih =>
    intro fuel env sp state args Q hb hw
    have hpos : 0 < alignment.bytes := alignment.bytes_pos
    simp only [FuncDef.interp]
    by_cases hzero : size = 0
    · subst hzero
      simp only [beq_self_eq_true, ↓reduceIte]
      obtain ⟨hpNe, hlen, hpMod, hpLt, hdisj, hunion⟩ :=
        stackFrame_zero_ok (alignment := alignment) (state := ⟨state.mem, env.ro⟩)
      have hwp' := hw _ _ hpNe hlen hpMod hpLt hdisj
      rw [hunion, Body.State.withMem_mem] at hwp'
      exact (ih _ _ rfl fuel env sp state args _ hb hwp').imp
        fun ⟨state', r⟩ ⟨⟨_, _, hlen', _, hunion', hq⟩, hsub⟩ =>
          ⟨reclaim_zero hlen' hunion' ▸ hq, hsub⟩
    · simp only [beq_false_of_ne hzero, Bool.false_eq_true, ↓reduceIte]
      split
      · next hroom =>
        obtain ⟨hlist, hlen, hpNe, _, hpMod, hpLt, hdisjM, hdisjR, hb'⟩ :=
          stackFrame_props hb size alignment.bytes hpos hroom
        let raw := sp.toNat - size
        let pNat := (raw / alignment.bytes) * alignment.bytes
        let p := BitVec.ofNat w.bits pNat
        let b : ByteArray := ⟨Array.replicate size 0⟩
        have hwp' := hw p b hpNe hlen hpMod hpLt ⟨hdisjM, hdisjR⟩
        rw [hlist] at hwp'
        have hsat := ih p p rfl fuel env p
          (state.withMem (state.mem.storeBytes p (List.replicate size 0))) args _ hb' hwp'
        refine hsat.bind fun (state', r) ⟨⟨memM, b', hlen', hdisj', hunion', hq⟩, hsub⟩ => ?_
        have hunmap : Mem.unmapRegion state'.mem p size = memM :=
          Mem.unmapRegion_union_At (by rw [ByteArray.length_toList]; exact hlen') hdisj' hunion'
        dsimp only [p, pNat, raw] at hunmap
        simp only [Res.Sat, hunmap]
        exact ⟨hq, Mem.reclaim_mem_subset (by rw [List.length_replicate, ByteArray.length_toList, hlen']) hdisj' hunion' hsub⟩
      · trivial
  | body hf =>
    intro fuel env sp state args Q hb hw
    refine (Body.sound fuel (hf (LabelSound env sp Q) args args (Vars.Forall₂_eq_iff.mpr rfl)) hb hw).bind ?_
    rintro _ ⟨_, _, rfl, hv, hsub⟩
    simpa [AnyVal.get_mk, Res.Sat] using ⟨hv, hsub⟩

def MemPrefix {w : AddrWidth} (state : Module.State w) (addr : Nat) : Prop :=
  dataStart ≤ addr ∧ addr ≤ dataLimit w ∧
  (∀ k : BitVec w.bits, (k ∈ state.mem ∨ k ∈ state.romem) → k.toNat < addr) ∧
  state.romem.inter state.mem = ∅

theorem MemPrefix.empty {w : AddrWidth} : MemPrefix (w := w) Module.State.empty dataStart :=
  ⟨Nat.le_refl _, Nat.le_of_lt (dataLimit_props w).1,
   fun k hk => by cases hk <;> simp [Module.State.empty, Module.State.mem, Module.State.romem] at *,
   Mem.inter_empty_of_disjoint fun _ h => by simp [Module.State.empty, Module.State.romem] at h⟩

private theorem MemPrefix.toMemBounded {w : AddrWidth} {state : Module.State w} {addr}
    (h : MemPrefix state addr) :
    MemBounded state.romem state.mem (stackTop w) :=
  ⟨fun k hk => Nat.lt_of_lt_of_le (h.2.2.1 k (.inr hk)) h.2.1,
   fun k hk => .inl (Nat.lt_of_lt_of_le (h.2.2.1 k (.inl hk)) h.2.1),
   h.2.2.2⟩

private theorem MemPrefix.alloc {w : AddrWidth} {state : Module.State w} {addr}
    (h : MemPrefix state addr)
    (alignment : Nat) (hpos : 0 < alignment) (bs : List UInt8)
    (hbound : alignUp addr alignment + bs.length ≤ dataLimit w) :
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat w.bits aligned
    let mb := bs.At a
    a ≠ 0 ∧
    a.toNat % alignment = 0 ∧
    a.toNat + bs.length < 2 ^ w.bits ∧
    state.mem.inter mb = ∅ ∧
    state.romem.inter mb = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes a bs, state.romem⟩ (aligned + bs.length) ∧
    MemPrefix ⟨state.mem, state.romem.storeBytes a bs⟩ (aligned + bs.length) := by
  intro aligned a mb
  have hge : addr ≤ aligned := alignUp_ge addr alignment
  have ⟨hdl0, hdl1⟩ := dataLimit_props w
  have hlt : aligned < 2 ^ w.bits := by omega
  have haToNat : a.toNat = aligned := by simp [a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have haNe : a ≠ 0 := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [haToNat] at this
    change aligned = 0 at this
    have := h.1; dsimp only [dataStart] at this; omega
  have hboundW : aligned + bs.length ≤ 2 ^ w.bits := by omega
  have hdisjM : state.mem.inter mb = ∅ :=
    Mem.inter_empty_of_disjoint fun k hkm hkmb => by
      have h1 := h.2.2.1 k (.inl hkm)
      have h2 := (Mem.mem_At_toNat_range hboundW hkmb).1
      omega
  have hdisjR : state.romem.inter mb = ∅ :=
    Mem.inter_empty_of_disjoint fun k hkr hkmb => by
      have h1 := h.2.2.1 k (.inr hkr)
      have h2 := (Mem.mem_At_toNat_range hboundW hkmb).1
      omega
  refine ⟨haNe, by rw [haToNat]; exact alignUp_mod addr alignment hpos,
    by rw [haToNat]; omega, hdisjM, hdisjR, ?_⟩
  have hstep : ∀ {m₁ m₂ : Mem w.bits}, MemPrefix (w := w) ⟨m₁, m₂⟩ addr →
      MemPrefix (w := w) ⟨m₁.storeBytes a bs, m₂⟩ (aligned + bs.length) := by
    intro m₁ m₂ hm
    refine ⟨by have := hm.1; omega, hbound, fun k hk => ?_, Mem.inter_empty_of_disjoint fun k h₂ hk => ?_⟩
    · rcases hk with hkm | hkr
      · rcases (Mem.mem_union_iff ..).mp hkm with hkm | hkmb
        · have := hm.2.2.1 k (.inl hkm); omega
        · exact (Mem.mem_At_toNat_range hboundW hkmb).2
      · have := hm.2.2.1 k (.inr hkr); omega
    · rcases (Mem.mem_union_iff ..).mp hk with hkm | hkmb
      · exact Mem.not_mem_of_inter_empty hm.2.2.2 h₂ hkm
      · have := hm.2.2.1 k (.inr h₂); have := (Mem.mem_At_toNat_range hboundW hkmb).1; omega
  have hswap : ∀ {m₁ m₂ : Mem w.bits} {n},
      MemPrefix (w := w) ⟨m₁, m₂⟩ n → MemPrefix (w := w) ⟨m₂, m₁⟩ n :=
    fun hm => ⟨hm.1, hm.2.1, fun k hk => hm.2.2.1 k hk.symm, Mem.inter_symm_empty hm.2.2.2⟩
  exact ⟨hstep h, hswap (hstep (hswap h))⟩

private theorem MemPrefix.allocByteArray {w : AddrWidth} {state : Module.State w} {addr}
    (h : MemPrefix state addr)
    (bs : ByteArray) (hbound : addr + bs.size ≤ dataLimit w) :
    let a := BitVec.ofNat w.bits addr
    a ≠ 0 ∧
    a.toNat + bs.size < 2 ^ w.bits ∧
    state.mem.inter (bs.toList.At a) = ∅ ∧
    state.romem.inter (bs.toList.At a) = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes a bs.toList, state.romem⟩ (addr + bs.size) := by
  have h' := h.alloc 1 (by omega) bs.toList (by simpa [alignUp_one, ByteArray.length_toList] using hbound)
  simp only [alignUp_one, ByteArray.length_toList] at h'
  exact ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.1⟩

private theorem ByteArrayExpr.Wp_eval {var₁ var₂ : Var} {e₁ : ByteArrayExpr var₁}
    {e₂ : ByteArrayExpr var₂} (hr : ByteArrayExpr.Forall₂ e₁ e₂) {Q} (h : e₁.Wp Q) :
    Q (ByteArrayExpr.eval e₂) := by
  cases hr with
  | literal _ => exact h
  | uninit _ => exact h _ (by simp [ByteArrayExpr.eval, ByteArray.size])

private theorem ByteArrayExpr.eval_size {var : Var} (e : ByteArrayExpr var) :
    (ByteArrayExpr.eval e).size = ByteArrayExpr.staticSize e := by
  cases e <;> simp only [ByteArrayExpr.eval, ByteArrayExpr.staticSize, ByteArray.size, Array.size_replicate]

private theorem ByteArrayExpr.staticSize_eq {var₁ var₂ : Var} {e₁ : ByteArrayExpr var₁}
    {e₂ : ByteArrayExpr var₂} (hr : ByteArrayExpr.Forall₂ e₁ e₂) :
    ByteArrayExpr.staticSize e₁ = ByteArrayExpr.staticSize e₂ := by
  cases hr <;> rfl

private theorem allocDataStep_ok {w : AddrWidth} {var₁ var₂ : Var} {state : Module.State w}
    {addr alignment} {init₁ : ByteArrayExpr var₁} {init₂ : ByteArrayExpr var₂} {k}
    (hpre : MemPrefix state addr) (hr : ByteArrayExpr.Forall₂ init₁ init₂)
    (hwp : allocDataWp state alignment init₁ k)
    (hbound : alignUp addr alignment.bytes + ByteArrayExpr.staticSize init₂ ≤ dataLimit w) :
    ∃ a bs, allocDataStep w alignment init₂ addr =
      .ok (a, bs, alignUp addr alignment.bytes + ByteArrayExpr.staticSize init₂) ∧
      MemPrefix ⟨state.mem.storeBytes a bs, state.romem⟩
        (alignUp addr alignment.bytes + ByteArrayExpr.staticSize init₂) ∧
      MemPrefix ⟨state.mem, state.romem.storeBytes a bs⟩
        (alignUp addr alignment.bytes + ByteArrayExpr.staticSize init₂) ∧
      k a (bs.At a) := by
  let b := ByteArrayExpr.eval init₂
  have hlen : b.toList.length = ByteArrayExpr.staticSize init₂ := by
    rw [ByteArray.length_toList, ByteArrayExpr.eval_size]
  obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpreM, hpreR⟩ :=
    hpre.alloc alignment.bytes alignment.bytes_pos b.toList (by rwa [hlen])
  refine ⟨_, b.toList, ?_, hlen ▸ hpreM, hlen ▸ hpreR,
    ByteArrayExpr.Wp_eval hr hwp _ haNe hmod
      (by rw [← ByteArray.length_toList]; exact hlt) ⟨hdisjM, hdisjR⟩⟩
  simp only [allocDataStep, ↓reduceIte, b, hlen, hbound]

private theorem allocDataStep_sound {w : AddrWidth} {var₁ var₂ : Var} {state : Module.State w}
    {addr alignment} {init₁ : ByteArrayExpr var₁} {init₂ : ByteArrayExpr var₂} {k}
    (hpre : MemPrefix state addr) (hr : ByteArrayExpr.Forall₂ init₁ init₂)
    (hwp : allocDataWp state alignment init₁ k) :
    (allocDataStep w alignment init₂ addr).Sat (fun (a, bs, addr') =>
      MemPrefix ⟨state.mem.storeBytes a bs, state.romem⟩ addr' ∧
      MemPrefix ⟨state.mem, state.romem.storeBytes a bs⟩ addr' ∧
      k a (bs.At a)) := by
  by_cases hbound : alignUp addr alignment.bytes + ByteArrayExpr.staticSize init₂ ≤ dataLimit w
  · obtain ⟨_, _, heq, hpreM, hpreR, hk⟩ := allocDataStep_ok hpre hr hwp hbound
    rw [heq]; exact ⟨hpreM, hpreR, hk⟩
  · have hlen : (ByteArrayExpr.eval init₂).toList.length = ByteArrayExpr.staticSize init₂ := by
      rw [ByteArray.length_toList, ByteArrayExpr.eval_size]
    simp only [allocDataStep, ↓reduceIte, hlen, hbound, Res.Sat]

private theorem callWp_alloc3 {w : AddrWidth} {state₀ : Module.State w} {addr₀}
    {bs₁ bs₂ bs₃ : ByteArray}
    {P : BitVec w.bits → BitVec w.bits → BitVec w.bits → Mem w.bits → Prop}
    (hpre₀ : MemPrefix state₀ addr₀)
    (hfit : addr₀ + bs₁.size + bs₂.size + bs₃.size ≤ dataLimit w)
    (h : ∀ (a₁ a₂ a₃ : BitVec w.bits) (m₀ : Mem w.bits),
      a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 →
      a₁.toNat + bs₁.size < 2 ^ w.bits →
      a₂.toNat + bs₂.size < 2 ^ w.bits →
      a₃.toNat + bs₃.size < 2 ^ w.bits →
      let mb₁ := bs₁.toList.At a₁
      let mb₂ := bs₂.toList.At a₂
      let mb₃ := bs₃.toList.At a₃
      (m₀ =⋆ (Eq state₀.initState.mem ⋆ Eq mb₁ ⋆ Eq mb₂ ⋆ Eq mb₃)) →
      state₀.initEnv.ro.inter mb₁ = ∅ →
      state₀.initEnv.ro.inter mb₂ = ∅ →
      state₀.initEnv.ro.inter mb₃ = ∅ →
      P a₁ a₂ a₃ m₀) :
    let a₁ := BitVec.ofNat w.bits addr₀
    let m₁ := state₀.mem.storeBytes a₁ bs₁.toList
    let a₂ := BitVec.ofNat w.bits (addr₀ + bs₁.size)
    let m₂ := m₁.storeBytes a₂ bs₂.toList
    let a₃ := BitVec.ofNat w.bits (addr₀ + bs₁.size + bs₂.size)
    let m₃ := m₂.storeBytes a₃ bs₃.toList
    P a₁ a₂ a₃ m₃ ∧
      MemPrefix ⟨m₃, state₀.romem⟩ (addr₀ + bs₁.size + bs₂.size + bs₃.size) ∧
      bs₁.size ≤ 2 ^ w.bits ∧ bs₂.size ≤ 2 ^ w.bits ∧ bs₃.size ≤ 2 ^ w.bits := by
  obtain ⟨hne₁, hlt₁, hdM₁, hdR₁, hp₁⟩ := hpre₀.allocByteArray bs₁ (by omega)
  obtain ⟨hne₂, hlt₂, hdM₂, hdR₂, hp₂⟩ := hp₁.allocByteArray bs₂ (by omega)
  obtain ⟨hne₃, hlt₃, hdM₃, hdR₃, hp₃⟩ := hp₂.allocByteArray bs₃ (by omega)
  have ⟨_, hdl1⟩ := dataLimit_props w
  have hsep :
      ((state₀.mem.union (bs₁.toList.At (BitVec.ofNat w.bits addr₀))).union
        (bs₂.toList.At (BitVec.ofNat w.bits (addr₀ + bs₁.size)))).union
        (bs₃.toList.At (BitVec.ofNat w.bits (addr₀ + bs₁.size + bs₂.size))) =⋆
      (Eq state₀.initState.mem ⋆ Eq (bs₁.toList.At (BitVec.ofNat w.bits addr₀)) ⋆
        Eq (bs₂.toList.At (BitVec.ofNat w.bits (addr₀ + bs₁.size))) ⋆
        Eq (bs₃.toList.At (BitVec.ofNat w.bits (addr₀ + bs₁.size + bs₂.size)))) :=
    ⟨_, _, rfl, hdM₃, ⟨_, _, rfl, hdM₂, ⟨_, _, rfl, hdM₁, rfl, rfl⟩, rfl⟩, rfl⟩
  exact ⟨h _ _ _ _ hne₁ hne₂ hne₃ hlt₁ hlt₂ hlt₃ hsep hdR₁ hdR₂ hdR₃, hp₃,
    by omega, by omega, by omega⟩

private theorem loadBytes_call3 {w : AddrWidth} {m : Mem w.bits} {a₁ a₂ a₃}
    {bs₁ bs₂ bs₃ : ByteArray}
    {val : BitVec 64} {Q : ByteArrayRetTy → Prop}
    (hb₁ : bs₁.size ≤ 2 ^ w.bits) (hb₂ : bs₂.size ≤ 2 ^ w.bits) (hb₃ : bs₃.size ≤ 2 ^ w.bits)
    (hpost : ∃ bs₁' bs₂' bs₃',
      bs₁'.size = bs₁.size ∧ bs₂'.size = bs₂.size ∧ bs₃'.size = bs₃.size ∧
      (∃ R, m =⋆ (Eq (bs₁'.toList.At a₁) ⋆ Eq (bs₂'.toList.At a₂) ⋆
        Eq (bs₃'.toList.At a₃) ⋆ R)) ∧
      Q (bs₁', bs₂', bs₃', val)) :
    ∃ bs₁' bs₂' bs₃',
      m.loadBytes a₁ bs₁.size = some bs₁'.toList ∧
      m.loadBytes a₂ bs₂.size = some bs₂'.toList ∧
      m.loadBytes a₃ bs₃.size = some bs₃'.toList ∧
      Q (bs₁', bs₂', bs₃', val) := by
  rcases hpost with ⟨bs₁', bs₂', bs₃', hlen₁, hlen₂, hlen₃, ⟨_, hsep⟩, hq⟩
  obtain ⟨hl₁, hl₂, hl₃⟩ := Mem.loadBytes_sep3
    (by rw [ByteArray.length_toList]; omega)
    (by rw [ByteArray.length_toList]; omega)
    (by rw [ByteArray.length_toList]; omega) hsep
  rw [ByteArray.length_toList, hlen₁] at hl₁
  rw [ByteArray.length_toList, hlen₂] at hl₂
  rw [ByteArray.length_toList, hlen₃] at hl₃
  exact ⟨bs₁', bs₂', bs₃', hl₁, hl₂, hl₃, hq⟩

def TopCallWpFn {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    {sig : List FnTy} (mod : PModuleTy w sig)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop) : Prop :=
  Module.Wp runFn Module.State.empty (mod (WpVarFn w Fn)) fun ms fs =>
    ∀ (addr₁ addr₂ addr₃ : BitVec w.bits) (m₀ : Mem w.bits),
      addr₁ ≠ 0 → addr₂ ≠ 0 → addr₃ ≠ 0 →
      addr₁.toNat + bs₁.size < 2 ^ w.bits →
      addr₂.toNat + bs₂.size < 2 ^ w.bits →
      addr₃.toNat + bs₃.size < 2 ^ w.bits →
      let mb₁ := bs₁.toList.At addr₁
      let mb₂ := bs₂.toList.At addr₂
      let mb₃ := bs₃.toList.At addr₃
      (m₀ =⋆ (Eq ms.initState.mem ⋆ Eq mb₁ ⋆ Eq mb₂ ⋆ Eq mb₃)) →
      ms.initEnv.ro.inter mb₁ = ∅ →
      ms.initEnv.ro.inter mb₂ = ∅ →
      ms.initEnv.ro.inter mb₃ = ∅ →
      runFn (hi ▸ fns.get fs idx : Fn (byteArrayFnSig w).1 (byteArrayFnSig w).2)
        ms.initEnv (ms.initState.withMem m₀)
        (addr₁, BitVec.ofNat w.bits bs₁.size,
         addr₂, BitVec.ofNat w.bits bs₂.size,
         addr₃, BitVec.ofNat w.bits bs₃.size, ())
        (fun state' (val, ()) =>
          ∃ (bs₁' bs₂' bs₃' : ByteArray),
            bs₁'.size = bs₁.size ∧ bs₂'.size = bs₂.size ∧ bs₃'.size = bs₃.size ∧
            (∃ R, state'.mem =⋆ (Eq (bs₁'.toList.At addr₁) ⋆ Eq (bs₂'.toList.At addr₂) ⋆
              Eq (bs₃'.toList.At addr₃) ⋆ R)) ∧
            Q (bs₁', bs₂', bs₃', val))

def TopCallWp {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop) : Prop :=
  TopCallWpFn (Fn := FnWp w) (fun f => f) mod idx hi bs₁ bs₂ bs₃ Q

def CallWpAtFn {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    {sig : List FnTy} (mod : PModuleTy w sig)
    (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    (Q : vars Ty.Interp sig[idx].2 → Prop) : Prop :=
  Module.Wp runFn Module.State.empty (mod (WpVarFn w Fn)) fun ms fs =>
    runFn (fns.get fs idx) ms.initEnv ms.initState xs (fun _ r => Q r)

def CallWpAt {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig)
    (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    (Q : vars Ty.Interp sig[idx].2 → Prop) : Prop :=
  CallWpAtFn (Fn := FnWp w) (fun f => f) mod idx xs Q

theorem Module.sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {sig} {state : Module.State w} {addr Q m₁ m₂}
    (h : Module.Forall₂ EqRV (FnSound runFn) m₁ m₂) (hpre : MemPrefix state addr)
    (hw : Module.Wp runFn state m₁ Q) :
    (Module.interp state addr m₂).Sat fun r =>
      ∃ funcs₁, MemPrefix r.1 r.2.1 ∧
        Fns.Forall₂ (FnSound runFn) sig funcs₁ r.2.2 ∧ Q r.1 funcs₁ := by
  induction h generalizing state addr with
  | letro hr _ ih =>
    exact (allocDataStep_sound hpre hr hw).bind
      (fun (_, _, _) ⟨_, hpre', hk⟩ => ih _ _ rfl hpre' hk)
  | letmem hr _ ih =>
    exact (allocDataStep_sound hpre hr hw).bind
      (fun (_, _, _) ⟨hpre', _, hk⟩ => ih _ _ rfl hpre' hk)
  | letfn hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    refine ih F _ (fun fuel' env' sp' state' args Q' hb hq =>
      FuncDef.sound hf fuel' env' sp' state' args Q' hb (hF env' state' Q' args hq)) hpre hk
  | ret hfs => exact ⟨_, hpre, hfs, hw⟩

private theorem cast_fnSound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {p q : FnTy} (h : p = q)
    {F : Fn p.1 p.2} {f : FnValRes w p.1 p.2} (hs : FnSound runFn p.1 p.2 F f) :
    FnSound runFn q.1 q.2 (h ▸ F) (h ▸ f) := by
  subst h; exact hs

theorem callInterpFuel_sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    (fuel : Nat) {sig : List FnTy} (mod : PModuleTy w sig)
    (hwf : Module.Wf mod) (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    bs₁ bs₂ bs₃ {Q} (hQ : TopCallWpFn runFn mod idx hi bs₁ bs₂ bs₃ Q) :
    (callInterpFuel fuel mod idx hi bs₁ bs₂ bs₃).Sat Q := by
  unfold callInterpFuel
  unfold TopCallWpFn at hQ
  have hmod := Module.sound
    (hwf Ty.Interp Ty.Interp (Pre w) (LabelVal w) Fn (FnValRes w) EqRV (FnSound runFn))
    (MemPrefix.empty (w := w)) hQ
  refine hmod.bind fun r ⟨funcs₁, hpre₀, hfs, hQ₀⟩ => ?_
  rcases r with ⟨state₀, addr₀, funcs₂⟩
  dsimp only at hpre₀ hfs hQ₀ ⊢
  split
  · next hfit =>
    obtain ⟨hQ₃, hpre₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ hfit hQ₀
    have hf := cast_fnSound hi (Fns.Forall₂_get hfs idx)
    refine (hf fuel _ _ _ _ _ hpre₃.toMemBounded hQ₃).bind (fun (_, _, ()) ⟨hpost, _⟩ => ?_)
    obtain ⟨_, _, _, hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
    simpa only [hl₁, hl₂, hl₃, ByteArray.mk_toList, Res.Sat] using hq
  · trivial

private abbrev FuelLabel (w : AddrWidth) (ts : List Ty) : Type := Nat → LabelVal w ts
private abbrev FuelFnPair (w : AddrWidth) (as : List Ty) (r : List Ty) : Type :=
  FnValRes w as r × Nat
private abbrev FuelVar (w : AddrWidth) : Var := ⟨Ty.Interp, FuelLabel w, FuelFnPair w⟩

private def LabelMono {w : AddrWidth} {ts} (l₁ l₂ : LabelVal w ts) : Prop :=
  ∀ env sp state a r, l₁ env sp state a = .ok r → l₂ env sp state a = .ok r

private def FnMono {w : AddrWidth} {as t} (n₁ n₂ : Nat) (f₁ f₂ : FnValRes w as t) : Prop :=
  ∀ env sp state args r, f₁ n₁ env sp state args = .ok r → f₂ n₂ env sp state args = .ok r

private def RL_mono {w : AddrWidth} (n₁ n₂ : Nat) : ∀ ts, FuelLabel w ts → FuelLabel w ts → Prop :=
  fun _ l₁ l₂ => LabelMono (l₁ n₁) (l₂ n₂)

private def RF_mono {w : AddrWidth} : ∀ as t, FuelFnPair w as t → FuelFnPair w as t → Prop :=
  fun _ _ f₁ f₂ => ∀ a b, a ≤ b → FnMono a b f₁.1 f₂.1

private abbrev RF_eq {w : AddrWidth} : ∀ as t, FuelFnPair w as t → FnValRes w as t → Prop :=
  fun _ _ fp f => fp.1 = f

private def argCastVar {V L₁ L₂ F₁ F₂ t} : Arg ⟨V, L₁, F₁⟩ t → Arg ⟨V, L₂, F₂⟩ t
  | .var v => .var v
  | .imm c => .imm c

private def argsCastVar {V L₁ L₂ F₁ F₂} :
    {l : List Ty} → args ⟨V, L₁, F₁⟩ l → args ⟨V, L₂, F₂⟩ l
  | [], () => ()
  | _ :: _, (a, as) => (argCastVar a, argsCastVar as)

private theorem arg_castVar_eval {L₁ L₂ F₁ F₂ t} (a : Arg ⟨Ty.Interp, L₁, F₁⟩ t) :
    (argCastVar (L₂ := L₂) (F₂ := F₂) a).eval = a.eval := by cases a <;> rfl

private theorem args_castVar_eval {L₁ L₂ F₁ F₂} :
    ∀ {l} (xs : args ⟨Ty.Interp, L₁, F₁⟩ l),
      evalArgs (argsCastVar (L₂ := L₂) (F₂ := F₂) xs) = evalArgs xs
  | [], () => rfl
  | _ :: _, (a, as) => Prod.ext (arg_castVar_eval a) (args_castVar_eval as)

private theorem arg_castVar_eq {L₁ L₂ F₁ F₂ t} {a₁ : Arg ⟨Ty.Interp, L₁, F₁⟩ t}
    {a₂ : Arg ⟨Ty.Interp, L₂, F₂⟩ t} (h : Arg.Forall₂ EqRV t a₁ a₂) :
    argCastVar a₁ = a₂ := by cases h with | var hv => subst hv; rfl | imm _ => rfl

private theorem args_castVar_eq {L₁ L₂ F₁ F₂} :
    ∀ {l} {xs₁ : args ⟨Ty.Interp, L₁, F₁⟩ l} {xs₂ : args ⟨Ty.Interp, L₂, F₂⟩ l},
      Args.Forall₂ EqRV l xs₁ xs₂ → argsCastVar xs₁ = xs₂
  | [], (), (), _ => rfl
  | _ :: _, (_, _), (_, _), ⟨h1, h2⟩ => Prod.ext (arg_castVar_eq h1) (args_castVar_eq h2)

private theorem argsCastVar_varArgs {V L₁ L₂ F₁ F₂} :
    ∀ {l} (xs : vars V l),
      argsCastVar (L₂ := L₂) (F₂ := F₂) (varArgs (var := ⟨V, L₁, F₁⟩) xs) = varArgs xs
  | [], () => rfl
  | _ :: _, (_, xs) => Prod.ext rfl (argsCastVar_varArgs xs)

private noncomputable def Body.instFuel {w : AddrWidth} (fuel : Nat) {t : List Ty} :
    Body (FuelVar w) t → Body (InterpVar w) t
  | .ret v => .ret (argsCastVar v)
  | .call f x k => .call f.1 (argsCastVar x) (fun r => instFuel fuel (k r))
  | .letin args op k => .letin (argsCastVar args) op (fun x => instFuel fuel (k x))
  | .memop args op k => .memop (argsCastVar args) op (fun x => instFuel fuel (k x))
  | .ite c e_t e_f => .ite (argCastVar c) (instFuel fuel e_t) (instFuel fuel e_f)
  | .goto args l => .goto (argsCastVar args) (l fuel)
  | .loop init body after =>
    .loop (argsCastVar init)
      (fun c b a => instFuel fuel (body (fun _ => c) (fun _ => b) a))
      (fun b => instFuel fuel (after b))
  | .unreach => .unreach

private theorem Body.instFuel_interp_mono {w : AddrWidth} : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ {m₁ m₂ t}
    {b₁ : Body (FuelVar w) t} {b₂},
    Body.Forall₂ EqRV (RL_mono m₁ m₂) RF_mono b₁ b₂ →
    ∀ {env sp state r},
    Body.interp k₁ env sp state (Body.instFuel m₁ b₁) = .ok r →
    Body.interp k₂ env sp state (Body.instFuel m₂ b₂) = .ok r
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hok => by cases hok
  | _ + 1, 0, hk, _, _, _, _, _, _, _, _, _, _, _ => absurd hk (Nat.not_succ_le_zero _)
  | k₁ + 1, k₂ + 1, hk, _, _, _, _, _, h, env, sp, state, _, hok => by
    have hk' := Nat.le_of_succ_le_succ hk
    cases h with
    | ret hv => rw [Args.Forall₂_eq_iff] at hv; subst hv; exact hok
    | call hf hx hk_rel =>
      rw [Args.Forall₂_eq_iff] at hx; subst hx
      simp only [Body.instFuel, Body.interp] at hok ⊢
      obtain ⟨⟨_, _⟩, hfv, hkr⟩ := Res.bind_eq_ok hok
      rw [hf k₁ k₂ hk' _ _ _ _ _ hfv]
      exact Body.instFuel_interp_mono k₁ k₂ hk' (hk_rel _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hkr
    | letin hx hk_rel =>
      rw [Args.Forall₂_eq_iff] at hx; subst hx
      exact Body.instFuel_interp_mono k₁ k₂ hk' (hk_rel _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hok
    | memop hx hk_rel =>
      rw [Args.Forall₂_eq_iff] at hx; subst hx
      simp only [Body.instFuel, Body.interp] at hok ⊢
      cases hstep : MemOp.interp env state _ _ with
      | mk _ ox =>
        rw [hstep] at hok
        cases ox with
        | none => cases hok
        | some x => exact Body.instFuel_interp_mono k₁ k₂ hk' (hk_rel x x (Vars.Forall₂_eq_iff.mpr rfl)) hok
    | ite hc htr hfr =>
      rw [Arg.Forall₂_eq_iff] at hc; subst hc; simp only [Body.instFuel, Body.interp] at hok ⊢
      split at hok
      · next h => rw [ite_eq_left h]; exact Body.instFuel_interp_mono k₁ k₂ hk' htr hok
      · next h => rw [ite_eq_right h]; exact Body.instFuel_interp_mono k₁ k₂ hk' hfr hok
    | goto hx hl =>
      rw [Args.Forall₂_eq_iff] at hx; subst hx; exact hl _ _ _ _ _ hok
    | loop hinit hbody hafter =>
      rw [Args.Forall₂_eq_iff] at hinit; subst hinit
      exact Body.instFuel_interp_mono k₁ k₂ hk' (hbody (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => _)
        (fun _ _ _ a _ hr => by
          dsimp only at hr ⊢
          rw [← argsCastVar_varArgs (L₁ := FuelLabel w) (F₁ := FuelFnPair w)] at hr ⊢
          exact Body.instFuel_interp_mono k₁ k₂ hk'
            (.loop (Args.Forall₂_eq_iff.mpr rfl) hbody hafter) hr)
        (fun _ _ _ b _ hr => Body.instFuel_interp_mono k₁ k₂ hk' (hafter b b (Vars.Forall₂_eq_iff.mpr rfl)) hr)
        _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hok
    | unreach => cases hok

private theorem Body.instFuel_eq {w : AddrWidth} {t} n {b₁ : Body (FuelVar w) t} {b₂}
    (h : Body.Forall₂ EqRV (fun _ l₁ l₂ => l₁ n = l₂) RF_eq b₁ b₂) :
    Body.instFuel n b₁ = b₂ := by
  induction h with
  | ret hv => simp only [Body.instFuel, args_castVar_eq hv]
  | unreach => rfl
  | call hf hx _ ih =>
    simp only [Body.instFuel, hf, args_castVar_eq hx]
    congr 1; funext r; exact ih r r (Vars.Forall₂_eq_iff.mpr rfl)
  | letin hx _ ih | memop hx _ ih =>
    simp only [Body.instFuel, args_castVar_eq hx]
    congr 1; funext r; exact ih r r (Vars.Forall₂_eq_iff.mpr rfl)
  | ite hc _ _ ih₁ ih₂ => simp only [Body.instFuel, arg_castVar_eq hc, ih₁, ih₂]
  | goto hx hl => simp only [Body.instFuel, args_castVar_eq hx, hl]
  | loop hx _ _ ihb iha =>
    simp only [Body.instFuel, args_castVar_eq hx]
    congr 1
    · funext c b a; exact ihb _ _ _ _ rfl rfl a a (Vars.Forall₂_eq_iff.mpr rfl)
    · funext b; exact iha b b (Vars.Forall₂_eq_iff.mpr rfl)

private theorem FuncDef.interp_mono {w : AddrWidth} {argts t_r n₁ n₂} (hn : n₁ ≤ n₂)
    {f : FuncDef w (FuelVar w) argts t_r} {f_i : FuncDef w (InterpVar w) argts t_r}
    (h_i : FuncDef.Forall₂ EqRV RF_eq f f_i)
    (h : FuncDef.Forall₂ EqRV RF_mono f f) :
    FnMono n₁ n₂ (FuncDef.interp f_i) (FuncDef.interp f_i) := by
  induction h_i with
  | stackalloc _ ih =>
    cases h with | stackalloc hm =>
    intro env sp state args r hok
    simp only [FuncDef.interp] at hok ⊢
    split at hok
    · next hz => rw [ite_eq_left hz]; exact ih _ _ rfl (hm _ _ rfl) _ _ _ _ _ hok
    · next hz =>
      rw [ite_eq_right hz]
      split at hok
      · next hroom =>
        rw [ite_eq_left hroom]
        obtain ⟨⟨s', v⟩, hrec, hret⟩ := Res.bind_eq_ok hok
        rw [ih _ _ rfl (hm _ _ rfl) _ _ _ _ _ hrec]; exact hret
      · cases hok
  | body hf_i =>
    cases h with | body hm =>
    intro env sp state args r hok
    simp only [FuncDef.interp] at hok ⊢
    obtain ⟨v, hb, hget⟩ := Res.bind_eq_ok hok
    rw [← Body.instFuel_eq n₁ (hf_i (fun _ l₁ l₂ => l₁ n₁ = l₂) args args (Vars.Forall₂_eq_iff.mpr rfl))] at hb
    have hb₂ := Body.instFuel_interp_mono n₁ n₂ hn (hm (RL_mono n₁ n₂) args args (Vars.Forall₂_eq_iff.mpr rfl)) hb
    rw [Body.instFuel_eq n₂ (hf_i (fun _ l₁ l₂ => l₁ n₂ = l₂) args args (Vars.Forall₂_eq_iff.mpr rfl))] at hb₂
    rw [hb₂]; exact hget

private theorem varsUnit_rel : ∀ (l : List Ty) (xs : vars Ty.Interp l),
    Vars.Forall₂ (fun _ _ _ => True) l (varsUnit l) xs
  | [], () => trivial
  | _ :: ts, (_, xs) => ⟨trivial, varsUnit_rel ts xs⟩

private def FuelLabelOk {w : AddrWidth} {t : List Ty} (env : Body.Env w) (sp : BitVec w.bits)
    (Q : Body.State w → vars Ty.Interp t → Prop) :
    ∀ ts, Pre w ts → FuelLabel w ts → Prop :=
  fun _ P l =>
    (∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (l n₁) (l n₂)) ∧
    (∀ state a, MemBounded env.ro state.mem sp → P state a →
      ∃ n state' v, l n env sp state a = .ok ⟨state', t, v⟩ ∧ Q state' v ∧
        (∀ k, k ∈ state'.mem → k ∈ state.mem))

private def FuelFnOk {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop) :
    ∀ as t, Fn as t → FuelFnPair w as t → Prop :=
  fun _ _ F fp =>
    (∀ n₁ n₂, n₁ ≤ n₂ → FnMono n₁ n₂ fp.1 fp.1) ∧
    (∀ env sp state args Q,
      MemBounded env.ro state.mem sp →
      dataLimit w + fp.2 ≤ sp.toNat →
      runFn F env state args Q →
      ∃ n state' v, fp.1 n env sp state args = .ok (state', v) ∧ Q state' v ∧
        (∀ k, k ∈ state'.mem → k ∈ state.mem))

private def RF_fit {w : AddrWidth} : ∀ as t, Nat → FuelFnPair w as t → Prop :=
  fun _ _ n fp => n = fp.2

private theorem Body.exists_fuel {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {t} {env : Body.Env w} {sp state Q b₁}
    {b₂ : Body (FuelVar w) t} {b_fit : Body FitVar t}
    (hw : Body.Wp runFn env state b₁ Q)
    (hb : MemBounded env.ro state.mem sp)
    (hfit_rel : Body.Forall₂ (fun _ _ _ => True) (fun _ _ _ => True) RF_fit b_fit b₂)
    (h_sem : Body.Forall₂ EqRV (FuelLabelOk env sp Q) (FuelFnOk runFn) b₁ b₂)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → Body.Forall₂ EqRV (RL_mono n₁ n₂) RF_mono b₂ b₂)
    (hsp : dataLimit w + Body.maxStack b_fit ≤ sp.toNat) :
    ∃ n state' v,
      Body.interp n env sp state (Body.instFuel n b₂) = .ok ⟨state', t, v⟩ ∧ Q state' v ∧
        (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  revert b₂ b_fit
  induction hw with
  | ret hq =>
    intro _ _ _ h_sem _ _
    cases h_sem with | ret hv =>
    exact ⟨1, _, _, by simp only [Body.instFuel, Body.interp, args_castVar_eval, args_eval_eq hv],
      hq, fun _ hk => hk⟩
  | call hf hk ih =>
    intro _ _ hfit_rel h_sem h_mono hsp
    cases h_sem with
    | @call _ _ _ _ _ _ _ k₂ hrel_f hxe hrel_k =>
      cases hfit_rel with
      | @call _ _ _ _ _ _ k_fit _ hf_fit _ hk_fit =>
        simp only [Body.maxStack] at hsp
        dsimp only [RF_fit] at hf_fit
        rw [args_eval_eq hxe] at hf
        obtain ⟨n₁, state₁, r, hfr, hq', hsub₁⟩ :=
          hrel_f.2 env sp _ _ _ hb (by omega) hf
        have h_mono_k : ∀ a b, a ≤ b →
            Body.Forall₂ EqRV (RL_mono a b) RF_mono (k₂ r) (k₂ r) :=
          fun a b hab => by cases h_mono a b hab with | call _ _ hm => exact hm r r (Vars.Forall₂_eq_iff.mpr rfl)
        obtain ⟨n₂, state₂, v, hkv, hq, hsub₂⟩ :=
          ih state₁ r hq' (hb.of_subset hsub₁)
            (hk_fit (varsUnit _) r (varsUnit_rel _ _)) (hrel_k r r (Vars.Forall₂_eq_iff.mpr rfl)) h_mono_k (by omega)
        refine ⟨max n₁ n₂ + 1, state₂, v, ?_, hq, fun k hk => hsub₁ k (hsub₂ k hk)⟩
        simp only [Body.instFuel, Body.interp, args_castVar_eval]
        rw [hrel_f.1 n₁ (max n₁ n₂) (Nat.le_max_left _ _) _ _ _ _ _ hfr]
        exact Body.instFuel_interp_mono n₂ (max n₁ n₂) (Nat.le_max_right _ _)
          (h_mono_k n₂ (max n₁ n₂ + 1) (by omega)) hkv
  | @letin state _ _ _ Q' argts args op hop _ ih =>
    intro _ _ hfit_rel h_sem h_mono hsp
    cases h_sem with
    | @letin _ _ _ _ _ _ k₂ hxe hrel_k =>
      cases hfit_rel with
      | @letin _ _ _ _ _ k_fit _ _ hk_fit =>
        have heq := args_eval_eq hxe
        let x := Op.interp op (evalArgs args)
        have h_mono_k : ∀ a b, a ≤ b → Body.Forall₂ EqRV (RL_mono a b) RF_mono (k₂ x) (k₂ x) :=
          fun a b hab => by cases h_mono a b hab with | letin _ hm => exact hm x x (Vars.Forall₂_eq_iff.mpr rfl)
        obtain ⟨n, state', v, hok, hq, hsub⟩ :=
          ih (Op.interp op (evalArgs args)) (Op.Wp_interp op (evalArgs args) (Q' state) hop) hb
            (hk_fit (varsUnit _) _ (varsUnit_rel _ _))
            (hrel_k _ _ (Vars.Forall₂_eq_iff.mpr rfl)) h_mono_k hsp
        refine ⟨n + 1, state', v, ?_, hq, hsub⟩
        simp only [Body.instFuel, Body.interp, args_castVar_eval, ← heq]
        exact Body.instFuel_interp_mono n n (Nat.le_refl n) (h_mono_k n (n + 1) (Nat.le_succ n)) hok
  | @memop state _ _ _ Q' argts args op hop _ ih =>
    intro _ _ hfit_rel h_sem h_mono hsp
    cases h_sem with
    | @memop _ _ _ _ _ _ k₂ hxe hrel_k =>
      cases hfit_rel with
      | @memop _ _ _ _ _ k_fit _ _ hk_fit =>
        have heq := args_eval_eq hxe
        obtain ⟨state', x, hstep, hq', hsub₁⟩ := MemOp.Wp_interp env state op (evalArgs args) Q' hb.2.2 hop
        have h_mono_k : ∀ a b, a ≤ b → Body.Forall₂ EqRV (RL_mono a b) RF_mono (k₂ x) (k₂ x) :=
          fun a b hab => by cases h_mono a b hab with | memop _ hm => exact hm x x (Vars.Forall₂_eq_iff.mpr rfl)
        obtain ⟨n, state'', v, hok, hq, hsub₂⟩ :=
          ih state' x hq' (hb.of_subset hsub₁)
            (hk_fit (varsUnit _) x (varsUnit_rel _ _))
            (hrel_k x x (Vars.Forall₂_eq_iff.mpr rfl)) h_mono_k hsp
        refine ⟨n + 1, state'', v, ?_, hq, fun k hk => hsub₁ k (hsub₂ k hk)⟩
        simp only [Body.instFuel, Body.interp, args_castVar_eval, ← heq, hstep]
        exact Body.instFuel_interp_mono n n (Nat.le_refl n) (h_mono_k n (n + 1) (Nat.le_succ n)) hok
  | @ite _ c _ _ _ _ _ iht ihf =>
    intro _ _ hfit_rel h_sem h_mono hsp
    cases h_sem with
    | @ite _ _ _ _ a₂ b₂' hce hrel_t hrel_f =>
      cases hfit_rel with
      | @ite _ _ _ _ _ _ _ hfit_t hfit_f =>
        simp only [Body.maxStack] at hsp
        have heqc := arg_eval_eq hce
        rcases bv1_cases c.eval with hc | hc
        · have hm_t : ∀ a b, a ≤ b → Body.Forall₂ EqRV (RL_mono a b) RF_mono a₂ a₂ :=
            fun a b hab => by cases h_mono a b hab with | ite _ hm _ => exact hm
          obtain ⟨n, state', v, hok, hq, hsub⟩ := iht hc hb hfit_t hrel_t hm_t (by omega)
          exact ⟨n + 1, state', v, by
            simp only [Body.instFuel, Body.interp, arg_castVar_eval, ← heqc, hc,
              beq_self_eq_true, ↓reduceIte]
            exact Body.instFuel_interp_mono n n (Nat.le_refl n) (hm_t n (n + 1) (Nat.le_succ n)) hok, hq, hsub⟩
        · have hm_f : ∀ a b, a ≤ b → Body.Forall₂ EqRV (RL_mono a b) RF_mono b₂' b₂' :=
            fun a b hab => by cases h_mono a b hab with | ite _ _ hm => exact hm
          obtain ⟨n, state', v, hok, hq, hsub⟩ := ihf hc hb hfit_f hrel_f hm_f (by omega)
          exact ⟨n + 1, state', v, by
            simp only [Body.instFuel, Body.interp, arg_castVar_eval, ← heqc, hc]
            exact Body.instFuel_interp_mono n n (Nat.le_refl n) (hm_f n (n + 1) (Nat.le_succ n)) hok, hq, hsub⟩
  | goto hl =>
    intro _ _ _ h_sem _ _
    cases h_sem with | goto hxe hrel_l =>
      rw [args_eval_eq hxe] at hl
      obtain ⟨n, state', v, hok, hq, hsub⟩ := hrel_l.2 _ _ hb hl
      refine ⟨n + 1, state', v, ?_, hq, hsub⟩
      simp only [Body.instFuel, Body.interp, args_castVar_eval]
      exact hrel_l.1 n (n + 1) (Nat.le_succ n) _ _ _ _ _ hok
  | @loop _ Q t_b t_c arg _ _ P_c P_b _ _ _ ihbody ihcont ihafter =>
    intro _ _ hfit_rel h_sem h_mono hsp
    cases h_sem with
    | @loop _ _ _ _ _ body₂ _ after₂ hxe hrel_body hrel_after =>
      cases hfit_rel with
      | @loop _ _ _ _ _ _ _ _ _ hfit_body hfit_after =>
        simp only [Body.maxStack] at hsp
        have heq := args_eval_eq hxe
        let c_fuel : FuelLabel w t_c := fun n e sp' s a =>
          Body.interp n e sp' s (Body.instFuel n (.loop (varArgs a) body₂ after₂))
        let b_fuel : FuelLabel w t_b := fun n e sp' s b =>
          Body.interp n e sp' s (Body.instFuel n (after₂ b))
        have h_mono_loop : ∀ a n₁ n₂, n₁ ≤ n₂ →
            Body.Forall₂ EqRV (RL_mono n₁ n₂) RF_mono
              (.loop (varArgs a) body₂ after₂) (.loop (varArgs a) body₂ after₂) :=
          fun _ n₁ n₂ hn => by
            cases h_mono n₁ n₂ hn with
            | loop _ hmb hma => exact .loop (Args.Forall₂_eq_iff.mpr rfl) hmb hma
        have h_mono_after : ∀ b n₁ n₂, n₁ ≤ n₂ →
            Body.Forall₂ EqRV (RL_mono n₁ n₂) RF_mono (after₂ b) (after₂ b) :=
          fun b n₁ n₂ hn => by
            cases h_mono n₁ n₂ hn with
            | loop _ _ hma => exact hma b b (Vars.Forall₂_eq_iff.mpr rfl)
        have hc_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (c_fuel n₁) (c_fuel n₂) :=
          fun n₁ n₂ hn _ _ _ a _ hok => Body.instFuel_interp_mono n₁ n₂ hn (h_mono_loop a n₁ n₂ hn) hok
        have hb_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (b_fuel n₁) (b_fuel n₂) :=
          fun n₁ n₂ hn _ _ _ b _ hok => Body.instFuel_interp_mono n₁ n₂ hn (h_mono_after b n₁ n₂ hn) hok
        have hc_ok : FuelLabelOk env sp Q t_c P_c c_fuel :=
          ⟨hc_mono, fun s a hbs hpc =>
            ihcont s a hpc hbs
              (.loop (varArgs_rel (varsUnit_rel _ _)) hfit_body hfit_after)
              (.loop (varArgs_rel (Vars.Forall₂_eq_iff.mpr rfl)) hrel_body hrel_after)
              (h_mono_loop a) hsp⟩
        have hb_ok : FuelLabelOk env sp Q t_b P_b b_fuel :=
          ⟨hb_mono, fun s b hbs hpb =>
            ihafter s b hpb hbs (hfit_after (varsUnit _) b (varsUnit_rel _ _))
              (hrel_after b b (Vars.Forall₂_eq_iff.mpr rfl)) (h_mono_after b) (by omega)⟩
        obtain ⟨n, state', v, hok, hq, hsub⟩ :=
          ihbody hb
            (hfit_body () c_fuel () b_fuel trivial trivial (varsUnit _) (evalArgs arg) (varsUnit_rel _ _))
            (hrel_body P_c c_fuel P_b b_fuel hc_ok hb_ok (evalArgs arg) (evalArgs arg) (Vars.Forall₂_eq_iff.mpr rfl))
            (fun n₁ n₂ hn => by
              cases h_mono n₁ n₂ hn with
              | loop _ hmb _ =>
                exact hmb _ _ _ _ (hc_mono n₁ n₂ hn) (hb_mono n₁ n₂ hn) (evalArgs arg) (evalArgs arg)
                  (Vars.Forall₂_eq_iff.mpr rfl))
            (by omega)
        refine ⟨n + 1, state', v, ?_, hq, hsub⟩
        simp only [Body.instFuel, Body.interp, args_castVar_eval, ← heq]
        cases h_mono n (n + 1) (Nat.le_succ n) with
        | loop _ hmb hma =>
          exact Body.instFuel_interp_mono n n (Nat.le_refl n)
            (hmb c_fuel (fun _ => _) b_fuel (fun _ => _)
              (fun _ _ _ a _ hr => by
                simpa only [Body.instFuel, argsCastVar_varArgs] using
                  Body.instFuel_interp_mono n n (Nat.le_refl n)
                    (h_mono_loop a n (n + 1) (Nat.le_succ n)) hr)
              (fun _ _ _ b _ hr => Body.instFuel_interp_mono n n (Nat.le_refl n) (hma b b (Vars.Forall₂_eq_iff.mpr rfl)) hr)
              (evalArgs arg) (evalArgs arg) (Vars.Forall₂_eq_iff.mpr rfl)) hok

private theorem FuncDef.exists_fuel {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {argts t_r} {f₁ : FuncDef w (WpVarFn w Fn) argts t_r}
    {f₂ : FuncDef w (FuelVar w) argts t_r} {f_i : FuncDef w (InterpVar w) argts t_r}
    {f_fit : FuncDef w FitVar argts t_r}
    (hfit_rel : FuncDef.Forall₂ (fun _ _ _ => True) RF_fit f_fit f₂)
    (h_sem : FuncDef.Forall₂ EqRV (FuelFnOk runFn) f₁ f₂)
    (h_i : FuncDef.Forall₂ EqRV RF_eq f₂ f_i)
    (h_mono : FuncDef.Forall₂ EqRV RF_mono f₂ f₂) :
    ∀ env sp state args Q,
      MemBounded env.ro state.mem sp →
      dataLimit w + FuncDef.maxStack f_fit ≤ sp.toNat →
      FuncDef.Wp runFn env state f₁ args Q →
      ∃ n state' v,
        FuncDef.interp f_i n env sp state args = .ok (state', v) ∧ Q state' v ∧
          (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  induction h_sem generalizing f_i f_fit with
  | @stackalloc size alignment _ k₂ _ ih =>
    cases h_i with | stackalloc hk_i =>
    cases hfit_rel with
    | @stackalloc _ _ k_fit _ hk_fit =>
      intro env sp state args Q hb hsp hw
      have hpos : 0 < alignment.bytes := alignment.bytes_pos
      simp only [FuncDef.maxStack] at hsp
      by_cases hzero : size = 0
      · subst hzero
        obtain ⟨hpNe, hlen, hpMod, hpLt, hdisj, hunion⟩ :=
          stackFrame_zero_ok (alignment := alignment) (state := ⟨state.mem, env.ro⟩)
        have hwp' := hw _ _ hpNe hlen hpMod hpLt hdisj
        rw [hunion, Body.State.withMem_mem] at hwp'
        obtain ⟨fuel, state', v, hok, ⟨_, _, hlen', _, hunion', hq⟩, hsub⟩ :=
          ih _ _ rfl (hk_fit () _ trivial) (hk_i _ _ rfl)
            (by cases h_mono with | stackalloc hm => exact hm _ _ rfl)
            env sp state args _ hb (by simpa using hsp) hwp'
        exact ⟨fuel, state', v, by simp only [FuncDef.interp, beq_self_eq_true, ↓reduceIte]; exact hok,
          reclaim_zero hlen' hunion' ▸ hq, hsub⟩
      · have hnz : (size == 0) = false := beq_false_of_ne hzero
        simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hsp
        have hroom : sp.toNat ≥ dataLimit w + size + alignment.bytes := by omega
        obtain ⟨hlist, hlen, hpNe, hpToNat, hpMod, hpLt, hdisjM, hdisjR, hb'⟩ :=
          stackFrame_props hb size alignment.bytes hpos hroom
        let raw := sp.toNat - size
        let pNat := (raw / alignment.bytes) * alignment.bytes
        let p := BitVec.ofNat w.bits pNat
        let b : ByteArray := ⟨Array.replicate size 0⟩
        have hdivMod := Nat.div_add_mod raw alignment.bytes
        have hmodLt := Nat.mod_lt raw hpos
        have hpGeRest : dataLimit w + FuncDef.maxStack (k_fit ()) ≤ p.toNat := by
          rw [hpToNat]
          have hEq : pNat = raw - raw % alignment.bytes := by rw [Nat.mul_comm] at hdivMod; omega
          dsimp only [pNat, raw] at hEq hmodLt
          omega
        have hwp' := hw p b hpNe hlen hpMod hpLt ⟨hdisjM, hdisjR⟩
        rw [hlist] at hwp'
        have h_mono_k : FuncDef.Forall₂ EqRV RF_mono (k₂ p) (k₂ p) :=
          by cases h_mono with | stackalloc hm => exact hm p p rfl
        obtain ⟨fuel, state', v, hok, ⟨memM, b', hlen', hdisj', hunion', hq⟩, hsub⟩ :=
          ih p p rfl (hk_fit () p trivial) (hk_i p p rfl) h_mono_k
            env p (state.withMem (state.mem.storeBytes p (List.replicate size 0))) args _
            hb' hpGeRest hwp'
        have hunmap : Mem.unmapRegion state'.mem p size = memM :=
          Mem.unmapRegion_union_At (by rw [ByteArray.length_toList]; exact hlen') hdisj' hunion'
        refine ⟨fuel, state'.withMem memM, v, ?_, hq,
          Mem.reclaim_mem_subset (by rw [List.length_replicate, ByteArray.length_toList, hlen']) hdisj' hunion' hsub⟩
        dsimp only [p, pNat, raw] at hok hunmap
        simp only [FuncDef.interp, hnz, Bool.false_eq_true, hroom, ↓reduceIte, hok, Res.bind, hunmap]
  | body hf =>
    cases h_i with | body hf_i =>
    cases hfit_rel with
    | body hfit_b =>
      cases h_mono with | body hm =>
      intro env sp state args Q hb hsp hw
      obtain ⟨fuel, state', v, hok, hq, hsub⟩ :=
        Body.exists_fuel hw hb
          (hfit_b (fun _ _ _ => True) (varsUnit _) args (varsUnit_rel _ _))
          (hf (FuelLabelOk env sp Q) args args (Vars.Forall₂_eq_iff.mpr rfl))
          (fun n₁ n₂ _ => hm (RL_mono n₁ n₂) args args (Vars.Forall₂_eq_iff.mpr rfl))
          hsp
      rw [Body.instFuel_eq fuel (hf_i (fun _ l₁ l₂ => l₁ fuel = l₂) args args (Vars.Forall₂_eq_iff.mpr rfl))] at hok
      exact ⟨fuel, state', v, by simp only [FuncDef.interp, hok, Res.bind, AnyVal.get_mk],
        hq, hsub⟩

private theorem Module.staticBounds_addr_le {w : AddrWidth} (addr : Nat) {sig}
    (m : Module w FitVar sig) :
    addr ≤ (Module.staticBounds addr m).1 := by
  induction m generalizing addr with
  | letro alignment _ _ ih | letmem alignment _ _ ih =>
    dsimp only [Module.staticBounds]
    exact Nat.le_trans (alignUp_ge addr alignment.bytes) (Nat.le_trans (Nat.le_add_right _ _) (ih () _))
  | letfn _ _ _ ih => exact ih _ addr
  | ret _ => exact Nat.le_refl _

private theorem Module.exists_fuel_aux {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {sig} {state : Module.State w} {addr Q m_wp}
    {m_fuel : Module w (FuelVar w) sig} {m_i : Module w (InterpVar w) sig}
    {m_fit : Module w FitVar sig} {endAddr fs_fit}
    (hfit_rel : Module.Forall₂ (fun _ _ _ => True) RF_fit m_fit m_fuel)
    (h_sem : Module.Forall₂ EqRV (FuelFnOk runFn) m_wp m_fuel)
    (h_i : Module.Forall₂ EqRV RF_eq m_fuel m_i)
    (h_mono : Module.Forall₂ EqRV RF_mono m_fuel m_fuel)
    (hpre : MemPrefix state addr)
    (hb_fit : Module.staticBounds addr m_fit = (endAddr, fs_fit))
    (hlim : endAddr ≤ dataLimit w)
    (hw : Module.Wp runFn state m_wp Q) :
    ∃ state₀ funcs_wp funcs_fuel funcs_i,
      MemPrefix state₀ endAddr ∧
      Q state₀ funcs_wp ∧
      Fns.Forall₂ (FuelFnOk runFn) sig funcs_wp funcs_fuel ∧
      Fns.Forall₂ RF_fit sig fs_fit funcs_fuel ∧
      Fns.Forall₂ RF_eq sig funcs_fuel funcs_i ∧
      Module.interp state addr m_i = .ok (state₀, endAddr, funcs_i) := by
  induction h_sem generalizing state addr m_i m_fit with
  | @letro alignment init_wp init_f _ _ hr_sf _ ih =>
    cases h_i with | @letro _ _ init_i _ _ hr_fi hk_i =>
    cases hfit_rel with | @letro _ init_fit _ k_fit _ hr_fit hk_fit =>
    simp only [Module.staticBounds] at hb_fit
    have hsz1 := ByteArrayExpr.staticSize_eq hr_fit
    have hsz2 := ByteArrayExpr.staticSize_eq hr_fi
    have hr_si : ByteArrayExpr.Forall₂ init_wp init_i := by
      cases hr_sf <;> cases hr_fi <;> constructor
    have hstep : alignUp addr alignment.bytes + ByteArrayExpr.staticSize init_i ≤ dataLimit w :=
      Nat.le_trans (by
        have h := Module.staticBounds_addr_le
          (alignUp addr alignment.bytes + ByteArrayExpr.staticSize init_fit) (k_fit ())
        rw [hb_fit, hsz1, hsz2] at h; exact h) hlim
    obtain ⟨_, _, heq, _, hpre', hk⟩ := allocDataStep_ok hpre hr_si hw hstep
    simp only [Module.interp, heq, Res.bind]
    rw [hsz1, hsz2] at hb_fit
    exact ih _ _ rfl (hk_fit () _ trivial) (hk_i _ _ rfl)
      (by cases h_mono with | letro _ hm => exact hm _ _ rfl) hpre' hb_fit hk
  | @letmem alignment init_wp init_f _ _ hr_sf _ ih =>
    cases h_i with | @letmem _ _ init_i _ _ hr_fi hk_i =>
    cases hfit_rel with | @letmem _ init_fit _ k_fit _ hr_fit hk_fit =>
    simp only [Module.staticBounds] at hb_fit
    have hsz1 := ByteArrayExpr.staticSize_eq hr_fit
    have hsz2 := ByteArrayExpr.staticSize_eq hr_fi
    have hr_si : ByteArrayExpr.Forall₂ init_wp init_i := by
      cases hr_sf <;> cases hr_fi <;> constructor
    have hstep : alignUp addr alignment.bytes + ByteArrayExpr.staticSize init_i ≤ dataLimit w :=
      Nat.le_trans (by
        have h := Module.staticBounds_addr_le
          (alignUp addr alignment.bytes + ByteArrayExpr.staticSize init_fit) (k_fit ())
        rw [hb_fit, hsz1, hsz2] at h; exact h) hlim
    obtain ⟨_, _, heq, hpre', _, hk⟩ := allocDataStep_ok hpre hr_si hw hstep
    simp only [Module.interp, heq, Res.bind]
    rw [hsz1, hsz2] at hb_fit
    exact ih _ _ rfl (hk_fit () _ trivial) (hk_i _ _ rfl)
      (by cases h_mono with | letmem _ hm => exact hm _ _ rfl) hpre' hb_fit hk
  | @letfn t_r argts _ f_fuel _ k_fuel hf _ ih =>
    cases h_i with | @letfn _ _ _ f_i _ k_i hf_i hk_i =>
    cases hfit_rel with
    | @letfn _ _ f_fit _ k_fit _ hf_fit hk_fit =>
      obtain ⟨F, hF, hk⟩ := hw
      let g_fuel : FuelFnPair w argts t_r := (FuncDef.interp f_i, FuncDef.maxStack f_fit)
      cases h_mono with | letfn hf_mono hmk =>
      have hg_mono : ∀ n₁ n₂, n₁ ≤ n₂ → FnMono n₁ n₂ g_fuel.1 g_fuel.1 :=
        fun _ _ hn => FuncDef.interp_mono hn hf_i hf_mono
      have hg_ok : FuelFnOk runFn argts t_r F g_fuel :=
        ⟨hg_mono, fun env' sp' state' args Q' hb hsp hq' =>
          FuncDef.exists_fuel hf_fit hf hf_i hf_mono env' sp' state' args Q' hb hsp
            (hF env' state' Q' args hq')⟩
      simp only [Module.interp]
      exact ih F g_fuel hg_ok
        (hk_fit (FuncDef.maxStack f_fit) g_fuel rfl)
        (hk_i g_fuel (FuncDef.interp f_i) rfl)
        (hmk _ _ hg_mono)
        hpre hb_fit hk
  | ret hfs =>
    cases h_i with | ret hfs_i =>
    cases hfit_rel with
    | ret hfs_fit =>
      simp only [Module.staticBounds, Prod.mk.injEq] at hb_fit
      rcases hb_fit with ⟨rfl, rfl⟩
      exact ⟨state, _, _, _, hpre, hw, hfs, hfs_fit, hfs_i, rfl⟩

private theorem cast_fuelFnOk {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {p q : FnTy} (h : p = q)
    {F : Fn p.1 p.2} {fp : FuelFnPair w p.1 p.2} (hs : FuelFnOk runFn p.1 p.2 F fp) :
    FuelFnOk runFn q.1 q.2 (h ▸ F) (h ▸ fp) := by subst h; exact hs

private theorem cast_rfEq {w : AddrWidth} {p q : FnTy} (h : p = q)
    {fp : FuelFnPair w p.1 p.2} {fi : FnValRes w p.1 p.2} (heq : fp.1 = fi) :
    (h ▸ fp : FuelFnPair w q.1 q.2).1 = (h ▸ fi : FnValRes w q.1 q.2) := by subst h; exact heq

private theorem cast_rfFit {w : AddrWidth} {p q : FnTy} (h : p = q)
    {n : Nat} {fp : FuelFnPair w p.1 p.2} (heq : n = fp.2) :
    n = (h ▸ fp : FuelFnPair w q.1 q.2).2 := by subst h; exact heq

theorem callInterpFuel_exists_fuel {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {sig : List FnTy} (mod : PModuleTy w sig)
    (hwf : Module.Wf mod) (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    bs₁ bs₂ bs₃ (hfit : Module.allocFits mod idx bs₁ bs₂ bs₃ = true) {Q}
    (hQ : TopCallWpFn runFn mod idx hi bs₁ bs₂ bs₃ Q) :
    ∃ fuel r, callInterpFuel fuel mod idx hi bs₁ bs₂ bs₃ = .ok r ∧ Q r := by
  unfold Module.allocFits at hfit
  rcases hb : Module.staticBounds dataStart (mod FitVar) with ⟨endAddr, stacks⟩
  simp only [hb, decide_eq_true_eq] at hfit
  rcases hfit with ⟨hdataFit, hstkFit⟩
  unfold TopCallWpFn at hQ
  obtain ⟨state₀, funcs_wp, funcs_fuel, funcs_i, hpre₀, hQ₀, hfs, hfs_fit, hfs_i, hmod_eq⟩ :=
    Module.exists_fuel_aux
      (hwf (fun _ => Unit) Ty.Interp (fun _ => Unit) (FuelLabel w)
        (fun _ _ => Nat) (FuelFnPair w) (fun _ _ _ => True) RF_fit)
      (hwf Ty.Interp Ty.Interp (Pre w) (FuelLabel w) Fn (FuelFnPair w) EqRV (FuelFnOk runFn))
      (hwf Ty.Interp Ty.Interp (FuelLabel w) (LabelVal w) (FuelFnPair w) (FnValRes w) EqRV RF_eq)
      (hwf Ty.Interp Ty.Interp (FuelLabel w) (FuelLabel w)
        (FuelFnPair w) (FuelFnPair w) EqRV RF_mono)
      (MemPrefix.empty (w := w)) hb (by omega) hQ
  obtain ⟨hQ₃, hpre₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ hdataFit hQ₀
  have hf₁ := cast_fuelFnOk hi (Fns.Forall₂_get hfs idx)
  have hf₁_eq := cast_rfEq hi (Fns.Forall₂_get hfs_i idx)
  have hf₁_fit := cast_rfFit hi (Fns.Forall₂_get hfs_fit idx)
  obtain ⟨fuel, state', ⟨val, ⟨⟩⟩, hok, hpost, _⟩ :=
    hf₁.2 _ (stackTop w) _ _ _ hpre₃.toMemBounded (hf₁_fit ▸ hstkFit) hQ₃
  obtain ⟨bs₁', bs₂', bs₃', hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
  refine ⟨fuel, (bs₁', bs₂', bs₃', val), ?_, hq⟩
  unfold callInterpFuel
  rw [hmod_eq]
  simp only [Res.bind, hdataFit, ↓reduceIte, ← hf₁_eq]
  dsimp only [Mem.storeBytes, Module.State.initEnv, Module.State.initState,
    Body.State.withMem, Body.State.mem] at hok ⊢
  rw [hok]
  dsimp only [Body.State.mem] at hl₁ hl₂ hl₃
  simp only [hl₁, hl₂, hl₃, ByteArray.mk_toList]

def callInterpOfWp {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig)
    (hwf : Module.Wf mod) (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    bs₁ bs₂ bs₃ (hfit : Module.allocFits mod idx bs₁ bs₂ bs₃ = true)
    (h : ∃ Q, TopCallWp mod idx hi bs₁ bs₂ bs₃ Q) : ByteArrayRetTy :=
  let f := findFuel (fun fuel => (callInterpFuel fuel mod idx hi bs₁ bs₂ bs₃).isOk) (by
    rcases h with ⟨Q, hQ⟩
    obtain ⟨fuel, r, hok, _⟩ := callInterpFuel_exists_fuel mod hwf idx hi bs₁ bs₂ bs₃ hfit hQ
    exact ⟨fuel, by simp [hok, Res.isOk]⟩)
  (callInterpFuel f.1 mod idx hi bs₁ bs₂ bs₃).getOk f.2

theorem callInterpOfWp_sound {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig)
    (hwf : Module.Wf mod) (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    bs₁ bs₂ bs₃ (hfit : Module.allocFits mod idx bs₁ bs₂ bs₃ = true)
    (h : ∃ Q, TopCallWp mod idx hi bs₁ bs₂ bs₃ Q)
    {Q} (hQ : TopCallWp mod idx hi bs₁ bs₂ bs₃ Q) :
    Q (callInterpOfWp mod hwf idx hi bs₁ bs₂ bs₃ hfit h) :=
  Res.Sat_getOk _ (callInterpFuel_sound _ mod hwf idx hi bs₁ bs₂ bs₃ hQ)

theorem evalFuel_sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    (fuel : Nat) {sig : List FnTy} (mod : PModuleTy w sig)
    (hwf : Module.Wf mod) (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    {Q : vars Ty.Interp sig[idx].2 → Prop} (hQ : CallWpAtFn runFn mod idx xs Q) :
    (evalFuel fuel mod idx xs).Sat Q := by
  unfold evalFuel
  unfold CallWpAtFn at hQ
  have hmod := Module.sound
    (hwf Ty.Interp Ty.Interp (Pre w) (LabelVal w) Fn (FnValRes w) EqRV (FnSound runFn))
    (MemPrefix.empty (w := w)) hQ
  refine hmod.bind fun r ⟨funcs₁, hpre₀, hfs, hQ₀⟩ => ?_
  rcases r with ⟨state₀, addr₀, funcs₂⟩
  dsimp only at hpre₀ hfs hQ₀ ⊢
  have hf := Fns.Forall₂_get hfs idx
  refine (hf fuel state₀.initEnv (stackTop w) state₀.initState xs _
    hpre₀.toMemBounded hQ₀).bind fun (_, r) ⟨hr, _⟩ => hr

theorem eval_exists_fuel {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {sig : List FnTy} (mod : PModuleTy w sig) (hwf : Module.Wf mod)
    (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    (hfit : Module.allocFitsCall mod idx = true)
    {Q : vars Ty.Interp sig[idx].2 → Prop} (hQ : CallWpAtFn runFn mod idx xs Q) :
    ∃ fuel r, evalFuel fuel mod idx xs = .ok r ∧ Q r := by
  unfold Module.allocFitsCall at hfit
  rcases hb : Module.staticBounds dataStart (mod FitVar) with ⟨endAddr, stacks⟩
  simp only [hb, decide_eq_true_eq] at hfit
  rcases hfit with ⟨hdataFit, hstkFit⟩
  unfold CallWpAtFn at hQ
  obtain ⟨state₀, funcs_wp, funcs_fuel, funcs_i, hpre₀, hQ₀, hfs, hfs_fit, hfs_i, hmod_eq⟩ :=
    Module.exists_fuel_aux
      (hwf (fun _ => Unit) Ty.Interp (fun _ => Unit) (FuelLabel w)
        (fun _ _ => Nat) (FuelFnPair w) (fun _ _ _ => True) RF_fit)
      (hwf Ty.Interp Ty.Interp (Pre w) (FuelLabel w) Fn (FuelFnPair w) EqRV (FuelFnOk runFn))
      (hwf Ty.Interp Ty.Interp (FuelLabel w) (LabelVal w) (FuelFnPair w) (FnValRes w) EqRV RF_eq)
      (hwf Ty.Interp Ty.Interp (FuelLabel w) (FuelLabel w)
        (FuelFnPair w) (FuelFnPair w) EqRV RF_mono)
      (MemPrefix.empty (w := w)) hb hdataFit hQ
  have hf₁ := Fns.Forall₂_get hfs idx
  have hf₁_eq : (fns.get funcs_fuel idx).1 = fns.get funcs_i idx := Fns.Forall₂_get hfs_i idx
  have hf₁_fit : fns.get stacks idx = (fns.get funcs_fuel idx).2 := Fns.Forall₂_get hfs_fit idx
  obtain ⟨fuel, state', r, hok, hpost, _⟩ :=
    hf₁.2 state₀.initEnv (stackTop w) state₀.initState xs _
      hpre₀.toMemBounded (hf₁_fit ▸ hstkFit) hQ₀
  refine ⟨fuel, r, ?_, hpost⟩
  unfold evalFuel
  rw [hmod_eq]
  simp only [Res.bind, ← hf₁_eq, hok]

def evalOfWp {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig) (hwf : Module.Wf mod)
    (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    (hfit : Module.allocFitsCall mod idx = true)
    (h : ∃ Q, CallWpAt mod idx xs Q) : vars Ty.Interp sig[idx].2 :=
  let f := findFuel (fun fuel => (evalFuel fuel mod idx xs).isOk) (by
    rcases h with ⟨Q, hQ⟩
    obtain ⟨fuel, r, hok, _⟩ := eval_exists_fuel mod hwf idx xs hfit hQ
    exact ⟨fuel, by simp [hok, Res.isOk]⟩)
  (evalFuel f.1 mod idx xs).getOk f.2

theorem evalOfWp_sound {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig)
    (hwf : Module.Wf mod) (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    (hfit : Module.allocFitsCall mod idx = true) (h : ∃ Q, CallWpAt mod idx xs Q)
    {Q : vars Ty.Interp sig[idx].2 → Prop} (hQ : CallWpAt mod idx xs Q) :
    Q (evalOfWp mod hwf idx xs hfit h) :=
  Res.Sat_getOk _ (evalFuel_sound _ mod hwf idx xs hQ)

end Lean.Kernel.LAsm.MemCfg.Impl.Interp

