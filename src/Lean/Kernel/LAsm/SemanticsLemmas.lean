/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm
import Lean.Kernel.LAsm.MemLemmas

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm

theorem loadBytes_of_sep {w : AddrWidth} {m : Mem w.bits} {mW : MemWidth}
    {a : BitVec w.bits} {bs : List UInt8} {F : Mem w.bits → Prop}
    (hlen : bs.length = mW.bytes) (hsep : m =⋆ (Eq (bs.At a) ⋆ F)) :
    m.loadBytes a mW.bytes = some bs := by
  rcases hsep with ⟨_, _, rfl, hdisj, rfl, _⟩
  exact Mem.loadBytes_union_left_of_disjoint hdisj
    (hlen ▸ Mem.loadBytes_At bs a (hlen ▸ mW.bytes_le_two_pow w))

public section

theorem Post.Imp.ret {w : AddrWidth} {rs : List Ty}
    {f₁ f₂ : Body.State w → vars Ty.Interp rs → Prop}
    (h : ∀ s r, f₁ s r → f₂ s r) : Post.Imp (Post.ret f₁) (Post.ret f₂) :=
  Post.Imp.of_ret fun s r hr => Post.ret.intro (h s r hr)

theorem MemOp.Wp.load_mem_sep {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth}
    {dst : DataWidth} {ext : ExtMode} {a : BitVec w.bits}
    {Q : Mem w.bits → vars Ty.Interp [dst] → Prop} {bs : List UInt8} {F : Mem w.bits → Prop}
    (hlen : bs.length = mW.bytes)
    (hsep : m =⋆ (Eq (bs.At a) ⋆ F))
    (h : Q m (ext.extend dst.bits (.ofNat mW.bits (Nat.ofBytes bs)), ())) :
    MemOp.Wp romem m (.load mW dst ext) (a, ()) Q :=
  MemOp.Wp.load_mem (loadBytes_of_sep hlen hsep) h

theorem MemOp.Wp.load_ro_sep {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth}
    {dst : DataWidth} {ext : ExtMode} {a : BitVec w.bits}
    {Q : Mem w.bits → vars Ty.Interp [dst] → Prop} {bs : List UInt8} {F : Mem w.bits → Prop}
    (hlen : bs.length = mW.bytes)
    (hsep : romem =⋆ (Eq (bs.At a) ⋆ F))
    (h : Q m (ext.extend dst.bits (.ofNat mW.bits (Nat.ofBytes bs)), ())) :
    MemOp.Wp romem m (.load mW dst ext) (a, ()) Q :=
  MemOp.Wp.load_ro (loadBytes_of_sep hlen hsep) h

theorem MemOp.Wp.store_sep {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth}
    {src : DataWidth} {a : BitVec w.bits} {x : BitVec src.bits}
    {Q : Mem w.bits → vars Ty.Interp [] → Prop}
    {oldBs : List UInt8} {F : Mem w.bits → Prop} (hlen : oldBs.length = mW.bytes)
    (hsep : m =⋆ (Eq (oldBs.At a) ⋆ F))
    (h : ∀ m', (m' =⋆ (Eq ((Nat.toBytes mW.bytes x.toNat).At a) ⋆ F)) → Q m' ()) :
    MemOp.Wp romem m (.store mW src) (a, x, ()) Q := by
  have hload := loadBytes_of_sep hlen hsep
  rcases hsep with ⟨_, m₂, rfl, hdisj, rfl, hF⟩
  obtain ⟨hst, hdisj'⟩ := Mem.storeBytes_union_At_same_len
    ((Nat.toBytes_length mW.bytes x.toNat).trans hlen.symm) hdisj
  refine MemOp.Wp.store (by simp only [hload, Option.isSome_some]) ?_
  exact h _ ⟨(Nat.toBytes mW.bytes x.toNat).At a, m₂, hst.symm, hdisj', rfl, hF⟩

theorem Post.stackDealloc_sep {w : AddrWidth} {rs : List Ty} {Q : Post w rs}
    {p : BitVec w.bits} {sz : Nat}
    {s : Body.State w} {r : vars Ty.Interp rs} {R : Mem w.bits → Prop} {bs : List UInt8}
    (hlen : bs.length = sz)
    (hsep : s.mem =⋆ (Eq (bs.At p) ⋆ R))
    (h : ∀ s', (s'.mem =⋆ R) → Q s' r) :
    Q.stackDealloc p sz s r := by
  rcases Mem.sep_comm.mp hsep with ⟨m', _, hu, hd, hR, rfl⟩
  exact Post.stackDealloc.intro hlen ⟨m', bs.At p, hu, hd, rfl, rfl⟩
    (h (s.withMem m') (by simpa only [Body.State.mem_withMem] using hR))

theorem FnDef.Wp.stackAlloc_sep {w : AddrWidth} {as rs : List Ty} {env : Body.Env w}
    {s : Body.State w}
    {size : Nat} {alignment : Align} {k : BitVec w.bits → FnDef w (Var.sem w) as rs}
    {xs : vars Ty.Interp as} {Q : Post w rs} {R : Mem w.bits → Prop}
    (hR : s.mem =⋆ R)
    (hk : ∀ (a : BitVec w.bits) (b : ByteArray) (s' : Body.State w),
      a ≠ 0 → b.size = size → a.toNat % alignment.bytes = 0 → a.toNat + size < 2 ^ w.bits →
      (s'.mem =⋆ (Eq (b.toList.At a) ⋆ R)) →
      FnDef.Wp env s' (k a) xs (Q.stackDealloc a size)) :
    FnDef.Wp env s (.stackAlloc size alignment k) xs Q :=
  FnDef.Wp.stackAlloc fun a b hne hsz halign hlt ⟨hd_m, _⟩ =>
    hk a b (s.withMem (s.mem.union (b.toList.At a))) hne hsz halign hlt <| by
      rw [Body.State.mem_withMem]
      exact Mem.sep_comm.mp ⟨s.mem, b.toList.At a, rfl, hd_m, hR, rfl⟩

theorem Module.Wp.letro_sep {w : AddrWidth} {ms : Module.State w} {sig : List FnTy}
    {alignment : Align} {init : ByteArrayExpr (Var.sem w)}
    {k : BitVec w.bits → Module w (Var.sem w) sig}
    {Q : Module.State w → ExportFns w sig → Prop} {R : Mem w.bits → Prop}
    (hR : ms.initEnv.ro =⋆ R)
    (hk : init.Wp fun b =>
      ∀ (ms' : Module.State w) (a : BitVec w.bits),
        a ≠ 0 →
        a.toNat % alignment.bytes = 0 →
        a.toNat + b.size < 2 ^ w.bits →
        (ms'.initEnv.ro =⋆ (Eq (b.toList.At a) ⋆ R)) →
        ms'.initState = ms.initState →
        ms.initEnv.Sub ms'.initEnv →
        Module.Wp ms' (k a) Q) :
    Module.Wp ms (.letro alignment init k) Q :=
  Module.Wp.letro (hk.mono fun b hb ms' a hne halign hlt ⟨_, hd_r⟩ hro hst hsub =>
    hb ms' a hne halign hlt
      (by
        rw [hro]
        exact Mem.sep_comm.mp ⟨ms.initEnv.ro, b.toList.At a, rfl, hd_r, hR, rfl⟩)
      hst hsub)

theorem Module.Wp.letmem_sep {w : AddrWidth} {ms : Module.State w} {sig : List FnTy}
    {alignment : Align} {init : ByteArrayExpr (Var.sem w)}
    {k : BitVec w.bits → Module w (Var.sem w) sig}
    {Q : Module.State w → ExportFns w sig → Prop} {R : Mem w.bits → Prop}
    (hR : ms.initState.mem =⋆ R)
    (hk : init.Wp fun b =>
      ∀ (ms' : Module.State w) (a : BitVec w.bits),
        a ≠ 0 →
        a.toNat % alignment.bytes = 0 →
        a.toNat + b.size < 2 ^ w.bits →
        ms'.initEnv.ro = ms.initEnv.ro →
        (ms'.initState.mem =⋆ (Eq (b.toList.At a) ⋆ R)) →
        ms.initEnv.Sub ms'.initEnv →
        Module.Wp ms' (k a) Q) :
    Module.Wp ms (.letmem alignment init k) Q :=
  Module.Wp.letmem (hk.mono fun b hb ms' a hne halign hlt ⟨hd_m, _⟩ hro hst hsub =>
    hb ms' a hne halign hlt hro
      (by
        rw [hst, Body.State.mem_withMem]
        exact Mem.sep_comm.mp ⟨ms.initState.mem, b.toList.At a, rfl, hd_m, hR, rfl⟩)
      hsub)

theorem Body.Env.Sub.loadBytes_ro {w : AddrWidth} {e e' : Body.Env w}
    {a : BitVec w.bits} {n : Nat} {bs : List UInt8}
    (h : e.Sub e') (hload : e.ro.loadBytes a n = some bs) :
    e'.ro.loadBytes a n = some bs :=
  Mem.loadBytes_of_sub h.ro hload

theorem Body.Env.Sub.ro_sep {w : AddrWidth} {e e' : Body.Env w} {P R : Mem w.bits → Prop}
    (h : e.Sub e') (hP : e.ro =⋆ (P ⋆ R)) : ∃ F, e'.ro =⋆ (P ⋆ F) :=
  Mem.Sub.sep h.ro hP

theorem Body.Wp.ite_ofBool {w : AddrWidth} {rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {b : Bool} {e_t e_f : Body (Var.sem w) rs} {Q : Post w rs}
    (ht : b = true → Body.Wp env s e_t Q)
    (hf : b = false → Body.Wp env s e_f Q) :
    Body.Wp env s (.ite (.var (BitVec.ofBool b)) e_t e_f) Q :=
  Body.Wp.ite
    (fun h => ht (by cases b <;> first | rfl | cases h))
    (fun h => hf (by cases b <;> first | rfl | cases h))

theorem Body.Wp.call_ret {w : AddrWidth} {rs as bs : List Ty} {env : Body.Env w}
    {s : Body.State w}
    {f : Fn w as bs} {xs : args (Var.sem w) as} {k : vars Ty.Interp bs → Body (Var.sem w) rs}
    {Q : Post w rs} {P : Pre w bs}
    (hf : f.Wp env s (evalArgs xs) (Post.ret P))
    (hk : ∀ s' r, P s' r → Body.Wp env s' (k r) Q) :
    Body.Wp env s (.call f xs k) Q :=
  Body.Wp.call (hf.mono (Post.Imp.of_ret fun s' r hr => Post.withRet.intro (hk s' r hr)))

theorem Body.Wp.loop_induction.{u} {w : AddrWidth} {rs t_c t_b : List Ty} {env : Body.Env w}
    {s : Body.State w} {init : args (Var.sem w) t_c}
    {body : Pre w t_c → Pre w t_b → vars Ty.Interp t_c → Body (Var.sem w) rs}
    {after : vars Ty.Interp t_b → Body (Var.sem w) rs} {Q : Post w rs}
    {α : Sort u} {r : α → α → Prop} (hr : WellFounded r)
    (P_c : α → Pre w t_c) (P_b : Pre w t_b) (a₀ : α)
    (hinit : P_c a₀ s (evalArgs init))
    (hbody : ∀ a s' vs, P_c a s' vs →
      Body.Wp env s' (body (fun s'' vs'' => ∃ a', r a' a ∧ P_c a' s'' vs'') P_b vs) Q)
    (hafter : ∀ s' xs, P_b s' xs → Body.Wp env s' (after xs) Q) :
    Body.Wp env s (Body.loop init body after) Q := by
  have hstep : ∀ a s' vs, P_c a s' vs →
      Body.Wp env s' (Body.loop (varArgs vs) body after) Q :=
    fun a => hr.induction (C := fun a =>
        ∀ s' vs, P_c a s' vs → Body.Wp env s' (Body.loop (varArgs vs) body after) Q) a
      fun a ih s' vs hP =>
        Body.Wp.loop (fun s'' vs'' => ∃ a', r a' a ∧ P_c a' s'' vs'') P_b
          (by simpa only [evalArgs_varArgs] using hbody a s' vs hP)
          (fun s'' vs'' ⟨a', hra, hPa'⟩ => ih a' hra s'' vs'' hPa')
          hafter
  exact Body.Wp.loop (fun s'' vs'' => ∃ a', r a' a₀ ∧ P_c a' s'' vs'') P_b
    (hbody a₀ s (evalArgs init) hinit)
    (fun s'' vs'' ⟨a', _, hPa'⟩ => hstep a' s'' vs'' hPa')
    hafter

theorem Body.Wp.loop_nat {w : AddrWidth} {rs t_c t_b : List Ty} {env : Body.Env w}
    {s : Body.State w} {init : args (Var.sem w) t_c}
    {body : Pre w t_c → Pre w t_b → vars Ty.Interp t_c → Body (Var.sem w) rs}
    {after : vars Ty.Interp t_b → Body (Var.sem w) rs} {Q : Post w rs}
    (P_c : Nat → Pre w t_c) (P_b : Pre w t_b) (n₀ : Nat)
    (hinit : P_c n₀ s (evalArgs init))
    (hbody : ∀ n s' vs, P_c n s' vs →
      Body.Wp env s' (body (fun s'' vs'' => ∃ n', n' < n ∧ P_c n' s'' vs'') P_b vs) Q)
    (hafter : ∀ s' xs, P_b s' xs → Body.Wp env s' (after xs) Q) :
    Body.Wp env s (Body.loop init body after) Q :=
  Body.Wp.loop_induction Nat.wellFoundedRelation.wellFounded P_c P_b n₀ hinit hbody hafter

theorem CallWp.mono {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    {idx : Fin sig.length} {xs : vars Ty.Interp sig[idx].1}
    {Q₁ Q₂ : vars Ty.Interp sig[idx].2 → Prop}
    (h : CallWp mod idx xs Q₁) (hQ : ∀ r, Q₁ r → Q₂ r) : CallWp mod idx xs Q₂ :=
  Module.Wp.mono h fun _ _ hcall =>
    hcall.mono (Post.Imp.ret fun _ r hr => hQ r hr)

theorem TopCallWp.mono {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    {idx : Fin sig.length} {hi : sig[idx] = byteArrayFnSig w} {bs₁ bs₂ bs₃ : ByteArray}
    {Q₁ Q₂ : ByteArrayRetTy → Prop}
    (h : TopCallWp mod idx hi bs₁ bs₂ bs₃ Q₁) (hQ : ∀ r, Q₁ r → Q₂ r) :
    TopCallWp mod idx hi bs₁ bs₂ bs₃ Q₂ :=
  Module.Wp.mono h fun _ _ hcall a₁ a₂ a₃ m₀ h1 h2 h3 l1 l2 l3 hsep hr1 hr2 hr3 =>
    (hcall a₁ a₂ a₃ m₀ h1 h2 h3 l1 l2 l3 hsep hr1 hr2 hr3).mono
      (Post.Imp.ret fun _ (_, ()) ⟨b₁, b₂, b₃, s1, s2, s3, hs, hq⟩ =>
        ⟨b₁, b₂, b₃, s1, s2, s3, hs, hQ _ hq⟩)

end

end Lean.Kernel.LAsm
