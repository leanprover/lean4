/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.State
public import Lean.Kernel.LAsm.Syntax
import Lean.Kernel.LAsm.MemLemmas
import all Lean.Kernel.LAsm.State
import all Lean.Kernel.LAsm.Syntax
import all Lean.Kernel.LAsm.MemCfg.Impl.Semantics
import all Lean.Kernel.LAsm.MemCfg.Impl.SemanticsLemmas

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm

def PostImpl (w : AddrWidth) (rs : List Ty) : Type :=
  Body.State w → vars Ty.Interp rs → Prop

public section

structure Post (w : AddrWidth) (rs : List Ty) : Type where
  private mk ::
  private impl : PostImpl w rs

def Post.apply {w : AddrWidth} {rs : List Ty} (Q : Post w rs)
    (s : Body.State w) (r : vars Ty.Interp rs) : Prop :=
  Q.impl s r

def Post.ret {w : AddrWidth} {rs : List Ty}
    (f : Body.State w → vars Ty.Interp rs → Prop) : Post w rs :=
  ⟨f⟩

def Post.withRet {w : AddrWidth} {rs bs : List Ty} (_Q : Post w rs)
    (f : Body.State w → vars Ty.Interp bs → Prop) : Post w bs :=
  ⟨f⟩

def Post.stackDealloc {w : AddrWidth} {rs : List Ty} (Q : Post w rs)
    (p : BitVec w.bits) (sz : Nat) : Post w rs :=
  ⟨fun s r =>
    ∃ (m' : Mem w.bits) (bs : List UInt8),
      bs.length = sz ∧ (Eq m' ⋆ Eq (bs.At p)) s.mem ∧ Q.impl (s.withMem m') r⟩

def Post.Imp {w : AddrWidth} {rs : List Ty} (Q₁ Q₂ : Post w rs) : Prop :=
  ∀ s r, Q₁.impl s r → Q₂.impl s r

end

def FnImpl (w : AddrWidth) (as rs : List Ty) : Type :=
  { run : Body.Env w → Body.State w → vars Ty.Interp as → Post w rs → Prop //
    ∀ env s xs Q₁ Q₂, Post.Imp Q₁ Q₂ → run env s xs Q₁ → run env s xs Q₂ }

public section

structure Fn (w : AddrWidth) (as rs : List Ty) : Type where
  private mk ::
  private impl : FnImpl w as rs

private def Fn.runRaw {w : AddrWidth} {as rs : List Ty} (f : Fn w as rs)
    (env : Body.Env w) (s : Body.State w) (xs : vars Ty.Interp as)
    (Q : Body.State w → vars Ty.Interp rs → Prop) : Prop :=
  f.impl.1 env s xs ⟨Q⟩

end

@[expose] public section

instance Post.instCoeFun {w : AddrWidth} {rs : List Ty} :
    CoeFun (Post w rs) (fun _ => Body.State w → vars Ty.Interp rs → Prop) where
  coe := Post.apply

abbrev Pre (w : AddrWidth) (ts : List Ty) : Type := Body.State w → vars Ty.Interp ts → Prop

abbrev Var.sem (w : AddrWidth) : Var :=
  { val := Ty.Interp, label := Pre w, fn := Fn w }

abbrev ExportFns (w : AddrWidth) (sig : List FnTy) : Type := fns (Fn w) sig

end

public section

theorem Post.ret.intro {w : AddrWidth} {rs : List Ty}
    {f : Body.State w → vars Ty.Interp rs → Prop}
    {s : Body.State w} {r : vars Ty.Interp rs} (h : f s r) : Post.ret f s r := h

theorem Post.withRet.intro {w : AddrWidth} {rs bs : List Ty} {Q : Post w rs}
    {f : Body.State w → vars Ty.Interp bs → Prop}
    {s : Body.State w} {r : vars Ty.Interp bs} (h : f s r) : Q.withRet f s r := h

theorem Post.stackDealloc.intro {w : AddrWidth} {rs : List Ty} {Q : Post w rs}
    {p : BitVec w.bits} {sz : Nat} {s : Body.State w} {r : vars Ty.Interp rs}
    {m' : Mem w.bits} {bs : List UInt8}
    (hlen : bs.length = sz) (hsep : (Eq m' ⋆ Eq (bs.At p)) s.mem)
    (h : Q (s.withMem m') r) : Q.stackDealloc p sz s r :=
  ⟨m', bs, hlen, hsep, h⟩

theorem Post.Imp.refl {w : AddrWidth} {rs : List Ty} (Q : Post w rs) : Post.Imp Q Q :=
  fun _ _ h => h

theorem Post.Imp.trans {w : AddrWidth} {rs : List Ty} {Q₁ Q₂ Q₃ : Post w rs}
    (h₁ : Post.Imp Q₁ Q₂) (h₂ : Post.Imp Q₂ Q₃) : Post.Imp Q₁ Q₃ :=
  fun s r h => h₂ s r (h₁ s r h)

theorem Post.Imp.of_ret {w : AddrWidth} {rs : List Ty}
    {f : Body.State w → vars Ty.Interp rs → Prop}
    {Q : Post w rs} (h : ∀ s r, f s r → Q s r) : Post.Imp (Post.ret f) Q :=
  fun s r hs => h s r hs

theorem Post.Imp.withRet {w : AddrWidth} {rs bs : List Ty} {Q₁ Q₂ : Post w rs}
    {f₁ f₂ : Body.State w → vars Ty.Interp bs → Prop}
    (_hQ : Post.Imp Q₁ Q₂) (hf : ∀ s r, f₁ s r → f₂ s r) :
    Post.Imp (Q₁.withRet f₁) (Q₂.withRet f₂) :=
  fun s r hs => hf s r hs

theorem Post.Imp.stackDealloc {w : AddrWidth} {rs : List Ty} {Q₁ Q₂ : Post w rs}
    (h : Post.Imp Q₁ Q₂) (p : BitVec w.bits) (sz : Nat) :
    Post.Imp (Q₁.stackDealloc p sz) (Q₂.stackDealloc p sz) :=
  fun _ r ⟨m', bs, hlen, hsep, hq⟩ => ⟨m', bs, hlen, hsep, h _ r hq⟩

theorem Post.Imp.apply {w : AddrWidth} {rs : List Ty} {Q₁ Q₂ : Post w rs} (h : Post.Imp Q₁ Q₂)
    {s : Body.State w} {r : vars Ty.Interp rs} (h1 : Q₁ s r) : Q₂ s r :=
  h s r h1

def ByteArrayExpr.Wp {w : AddrWidth} (e : ByteArrayExpr (Var.sem w)) (Q : ByteArray → Prop) :
    Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.ByteArrayExpr.Wp e.impl Q

theorem ByteArrayExpr.Wp.literal {w : AddrWidth} {bs : ByteArray} {Q : ByteArray → Prop}
    (h : Q bs) : (ByteArrayExpr.literal (var := Var.sem w) bs).Wp Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.ByteArrayExpr.Wp.literal h

theorem ByteArrayExpr.Wp.uninit {w : AddrWidth} {n : Nat} {Q : ByteArray → Prop}
    (h : ∀ b : ByteArray, b.size = n → Q b) :
    (ByteArrayExpr.uninit (var := Var.sem w) n).Wp Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.ByteArrayExpr.Wp.uninit h

theorem ByteArrayExpr.Wp.mono {w : AddrWidth} {e : ByteArrayExpr (Var.sem w)}
    {Q₁ Q₂ : ByteArray → Prop} (h : e.Wp Q₁) (hQ : ∀ b, Q₁ b → Q₂ b) : e.Wp Q₂ :=
  Lean.Kernel.LAsm.MemCfg.Impl.ByteArrayExpr.Wp.mono h hQ

def Fn.Wp {w : AddrWidth} {as rs : List Ty} (env : Body.Env w) (s : Body.State w)
    (f : Fn w as rs) (xs : vars Ty.Interp as) (Q : Post w rs) : Prop :=
  f.impl.1 env s xs Q

theorem Fn.Wp.mono {w : AddrWidth} {as rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {f : Fn w as rs} {xs : vars Ty.Interp as} {Q₁ Q₂ : Post w rs}
    (h : f.Wp env s xs Q₁) (hQ : Q₁.Imp Q₂) : f.Wp env s xs Q₂ :=
  f.impl.2 _ _ _ _ _ hQ h

def Body.Wp {w : AddrWidth} {rs : List Ty} (env : Body.Env w) (s : Body.State w)
    (b : Body (Var.sem w) rs) (Q : Post w rs) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp Fn.runRaw env s b.impl Q.impl

theorem Body.Wp.ret {w : AddrWidth} {rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {xs : args (Var.sem w) rs} {Q : Post w rs}
    (h : Q s (evalArgs xs)) : Body.Wp env s (.ret xs) Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp.ret h

theorem Body.Wp.call {w : AddrWidth} {rs as bs : List Ty} {env : Body.Env w} {s : Body.State w}
    {f : Fn w as bs} {xs : args (Var.sem w) as} {k : vars Ty.Interp bs → Body (Var.sem w) rs}
    {Q : Post w rs}
    (hf : f.Wp env s (evalArgs xs) (Q.withRet fun s' r => Body.Wp env s' (k r) Q)) :
    Body.Wp env s (.call f xs k) Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp.call_cps hf

theorem Body.Wp.letin {w : AddrWidth} {rs as ts : List Ty} {env : Body.Env w} {s : Body.State w}
    {xs : args (Var.sem w) as} {op : Op as ts} {k : vars Ty.Interp ts → Body (Var.sem w) rs}
    {Q : Post w rs}
    (h : op.Wp (evalArgs xs) (fun r => Body.Wp env s (k r) Q)) :
    Body.Wp env s (.letin xs op k) Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp.letin_cps h

theorem Body.Wp.memop {w : AddrWidth} {rs as ts : List Ty} {env : Body.Env w} {s : Body.State w}
    {xs : args (Var.sem w) as} {op : MemOp as ts} {k : vars Ty.Interp ts → Body (Var.sem w) rs}
    {Q : Post w rs}
    (h : MemOp.Wp env.ro s.mem op (evalArgs xs)
      (fun m' r => Body.Wp env (s.withMem m') (k r) Q)) :
    Body.Wp env s (.memop xs op k) Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp.memop_cps h

theorem Body.Wp.ite {w : AddrWidth} {rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {c : Arg (Var.sem w) .bool} {e_t e_f : Body (Var.sem w) rs} {Q : Post w rs}
    (ht : c.eval = 1#1 → Body.Wp env s e_t Q)
    (hf : c.eval = 0#1 → Body.Wp env s e_f Q) :
    Body.Wp env s (.ite c e_t e_f) Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp.ite ht hf

theorem Body.Wp.goto {w : AddrWidth} {rs ts : List Ty} {env : Body.Env w} {s : Body.State w}
    {xs : args (Var.sem w) ts} {l : Pre w ts} {Q : Post w rs}
    (h : l s (evalArgs xs)) : Body.Wp env s (.goto xs l) Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp.goto h

theorem Body.Wp.loop {w : AddrWidth} {rs t_c t_b : List Ty} {env : Body.Env w} {s : Body.State w}
    {init : args (Var.sem w) t_c}
    {body : Pre w t_c → Pre w t_b → vars Ty.Interp t_c → Body (Var.sem w) rs}
    {after : vars Ty.Interp t_b → Body (Var.sem w) rs} {Q : Post w rs}
    (P_c : Pre w t_c) (P_b : Pre w t_b)
    (hbody : Body.Wp env s (body P_c P_b (evalArgs init)) Q)
    (hcont : ∀ s' arg_c, P_c s' arg_c →
      Body.Wp env s' (Body.loop (varArgs arg_c) body after) Q)
    (hafter : ∀ s' arg_b, P_b s' arg_b → Body.Wp env s' (after arg_b) Q) :
    Body.Wp env s (Body.loop init body after) Q :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp.loop P_c P_b hbody hcont hafter

theorem Body.Wp.letjoin {w : AddrWidth} {rs as : List Ty} {env : Body.Env w} {s : Body.State w}
    {body : Pre w as → Body (Var.sem w) rs} {join : vars Ty.Interp as → Body (Var.sem w) rs}
    {Q : Post w rs}
    (P : Pre w as)
    (hbody : Body.Wp env s (body P) Q)
    (hjoin : ∀ s' xs, P s' xs → Body.Wp env s' (join xs) Q) :
    Body.Wp env s (Body.letjoin body join) Q :=
  Body.Wp.loop (fun _ _ => False) P hbody (fun _ _ hf => False.elim hf) hjoin

theorem Body.Wp.unreach {w : AddrWidth} {rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {Q : Post w rs} (h : False) : Body.Wp env s .unreach Q :=
  False.elim h

theorem Body.Wp.mono {w : AddrWidth} {rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {b : Body (Var.sem w) rs} {Q₁ Q₂ : Post w rs}
    (h : Body.Wp env s b Q₁) (hQ : Q₁.Imp Q₂) : Body.Wp env s b Q₂ :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wp.mono hQ h

def FnDef.Wp {w : AddrWidth} {as rs : List Ty} (env : Body.Env w) (s : Body.State w)
    (f : FnDef w (Var.sem w) as rs) (xs : vars Ty.Interp as) (Q : Post w rs) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Wp Fn.runRaw env s f.impl xs Q.impl

theorem FnDef.Wp.body {w : AddrWidth} {as rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {b : vars Ty.Interp as → Body (Var.sem w) rs} {xs : vars Ty.Interp as} {Q : Post w rs}
    (h : Body.Wp env s (b xs) Q) : FnDef.Wp env s (.body b) xs Q := h

theorem FnDef.Wp.stackAlloc {w : AddrWidth} {as rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {size : Nat} {alignment : Align} {k : BitVec w.bits → FnDef w (Var.sem w) as rs}
    {xs : vars Ty.Interp as} {Q : Post w rs}
    (h : ∀ (a : BitVec w.bits) (b : ByteArray),
      a ≠ 0 → b.size = size → a.toNat % alignment.bytes = 0 → a.toNat + size < 2 ^ w.bits →
      let mb := b.toList.At a
      s.mem.inter mb = ∅ ∧ env.ro.inter mb = ∅ →
      FnDef.Wp env (s.withMem (s.mem.union mb)) (k a) xs (Q.stackDealloc a size)) :
    FnDef.Wp env s (.stackAlloc size alignment k) xs Q :=
  fun a b hne hsz hal hlt hdisj =>
    Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Wp.mono
      (fun s' r ⟨m', bs, hlen, ⟨_, _, hsm, hd, hm1, hm2⟩, hq⟩ => by
        subst hm1; subst hm2
        have hbl : ByteArray.toList ⟨bs.toArray⟩ = bs := ByteArray.toList_eq_data_toList _
        refine ⟨m', ⟨bs.toArray⟩, by simpa [ByteArray.size] using hlen, by rwa [hbl], ?_, hq⟩
        rw [hbl, Mem.union_comm_of_disjoint (Mem.inter_symm_empty hd)]
        exact hsm)
      (h a b hne hsz hal hlt hdisj)

theorem FnDef.Wp.mono {w : AddrWidth} {as rs : List Ty} {env : Body.Env w} {s : Body.State w}
    {f : FnDef w (Var.sem w) as rs} {xs : vars Ty.Interp as} {Q₁ Q₂ : Post w rs}
    (h : FnDef.Wp env s f xs Q₁) (hQ : Q₁.Imp Q₂) : FnDef.Wp env s f xs Q₂ :=
  Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Wp.mono hQ h

def Module.Wp {w : AddrWidth} (ms : Module.State w) {sig : List FnTy}
    (mod : Module w (Var.sem w) sig)
    (Q : Module.State w → ExportFns w sig → Prop) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module.Wp Fn.runRaw ms mod.impl Q

theorem Module.Wp.mono {w : AddrWidth} {ms : Module.State w} {sig : List FnTy}
    {mod : Module w (Var.sem w) sig} {Q₁ Q₂ : Module.State w → ExportFns w sig → Prop}
    (h : Module.Wp ms mod Q₁) (hQ : ∀ ms' fs, Q₁ ms' fs → Q₂ ms' fs) :
    Module.Wp ms mod Q₂ :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module.Wp.mono h hQ

theorem Module.Wp.letro {w : AddrWidth} {ms : Module.State w} {sig : List FnTy}
    {alignment : Align} {init : ByteArrayExpr (Var.sem w)}
    {k : BitVec w.bits → Module w (Var.sem w) sig}
    {Q : Module.State w → ExportFns w sig → Prop}
    (hk : init.Wp fun b =>
      ∀ (ms' : Module.State w) (a : BitVec w.bits),
        a ≠ 0 →
        a.toNat % alignment.bytes = 0 →
        a.toNat + b.size < 2 ^ w.bits →
        let mb := b.toList.At a
        ms.initState.mem.inter mb = ∅ ∧ ms.initEnv.ro.inter mb = ∅ →
        ms'.initEnv.ro = ms.initEnv.ro.union mb →
        ms'.initState = ms.initState →
        ms.initEnv.Sub ms'.initEnv →
        Module.Wp ms' (k a) Q) :
    Module.Wp ms (.letro alignment init k) Q :=
  ByteArrayExpr.Wp.mono hk fun b hb a hne halign hlt hdisj =>
    hb (Module.State.ofMem ms.mem (ms.romem.union (b.toList.At a))) a hne halign hlt hdisj rfl rfl
      (Lean.Kernel.LAsm.MemCfg.Impl.Body.Env.Sub.union_left hdisj.2)

theorem Module.Wp.letmem {w : AddrWidth} {ms : Module.State w} {sig : List FnTy}
    {alignment : Align} {init : ByteArrayExpr (Var.sem w)}
    {k : BitVec w.bits → Module w (Var.sem w) sig}
    {Q : Module.State w → ExportFns w sig → Prop}
    (hk : init.Wp fun b =>
      ∀ (ms' : Module.State w) (a : BitVec w.bits),
        a ≠ 0 →
        a.toNat % alignment.bytes = 0 →
        a.toNat + b.size < 2 ^ w.bits →
        let mb := b.toList.At a
        ms.initState.mem.inter mb = ∅ ∧ ms.initEnv.ro.inter mb = ∅ →
        ms'.initEnv.ro = ms.initEnv.ro →
        ms'.initState = ms.initState.withMem (ms.initState.mem.union mb) →
        ms.initEnv.Sub ms'.initEnv →
        Module.Wp ms' (k a) Q) :
    Module.Wp ms (.letmem alignment init k) Q :=
  ByteArrayExpr.Wp.mono hk fun b hb a hne halign hlt hdisj =>
    hb (Module.State.ofMem (ms.mem.union (b.toList.At a)) ms.romem) a hne halign hlt hdisj rfl rfl
      (Body.Env.Sub.refl _)

theorem Module.Wp.letfn {w : AddrWidth} {ms : Module.State w} {as rs : List Ty} {sig : List FnTy}
    {f : FnDef w (Var.sem w) as rs} {k : Fn w as rs → Module w (Var.sem w) sig}
    {Q : Module.State w → ExportFns w sig → Prop}
    (hk : ∀ (ms' : Module.State w) (g : Fn w as rs),
      ms.initEnv.Sub ms'.initEnv →
      ms.initState.mem.Sub ms'.initState.mem →
      (∀ (env : Body.Env w) (s : Body.State w) (xs : vars Ty.Interp as) (Q' : Post w rs),
        ms'.initEnv.Sub env → FnDef.Wp env s f xs Q' → g.Wp env s xs Q') →
      Module.Wp ms' (k g) Q) :
    Module.Wp ms (.letfn f k) Q :=
  let F : Fn w as rs :=
    ⟨⟨fun env s xs Q' => Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Wp Fn.runRaw env s f.impl xs Q'.impl,
      fun _ _ _ _ _ hQ h => Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Wp.mono hQ h⟩⟩
  ⟨F, fun _ _ _ _ h => h,
    hk ms F (Body.Env.Sub.refl _) (fun _ _ h => h) fun _ _ _ _ _ hf => hf⟩

theorem Module.Wp.ret {w : AddrWidth} {ms : Module.State w} {sig : List FnTy}
    {funcs : ExportFns w sig} {Q : Module.State w → ExportFns w sig → Prop}
    (h : Q ms funcs) : Module.Wp ms (.ret funcs) Q := h

end

@[expose] public section

abbrev byteArrayFnSig (w : AddrWidth) : FnTy :=
  ([w, w, w, w, w, w], [AluWidth.W64])

abbrev ByteArrayRetTy : Type := ByteArray × ByteArray × ByteArray × BitVec 64

def CallWp {w : AddrWidth} {sig : List FnTy} (mod : PModule w sig)
    (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    (Q : vars Ty.Interp sig[idx].2 → Prop) : Prop :=
  Module.Wp Module.State.empty (mod (Var.sem w)) fun ms fs =>
    (fns.get fs idx).Wp ms.initEnv ms.initState xs (Post.ret fun _ r => Q r)

def TopCallWp {w : AddrWidth} {sig : List FnTy} (mod : PModule w sig)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArrayRetTy → Prop) : Prop :=
  Module.Wp Module.State.empty (mod (Var.sem w)) fun ms fs =>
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
      (hi ▸ fns.get fs idx : Fn w (byteArrayFnSig w).1 (byteArrayFnSig w).2).Wp
        ms.initEnv (ms.initState.withMem m₀)
        (addr₁, BitVec.ofNat w.bits bs₁.size,
         addr₂, BitVec.ofNat w.bits bs₂.size,
         addr₃, BitVec.ofNat w.bits bs₃.size, ())
        (Post.ret fun state' (val, ()) =>
          ∃ (bs₁' bs₂' bs₃' : ByteArray),
            bs₁'.size = bs₁.size ∧ bs₂'.size = bs₂.size ∧ bs₃'.size = bs₃.size ∧
            (∃ R, state'.mem =⋆ (Eq (bs₁'.toList.At addr₁) ⋆ Eq (bs₂'.toList.At addr₂) ⋆
              Eq (bs₃'.toList.At addr₃) ⋆ R)) ∧
            Q (bs₁', bs₂', bs₃', val))

end

end Lean.Kernel.LAsm
