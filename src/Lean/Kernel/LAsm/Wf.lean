/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Syntax
public import Lean.Kernel.LAsm.WfAttr
import all Lean.Kernel.LAsm.Syntax
import Lean.Kernel.LAsm.MemCfg.Impl.SyntaxRelations

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm

@[expose] public section

abbrev ValRel (v₁ v₂ : Var) : Type := ∀ {t : Ty}, v₁.val t → v₂.val t → Prop
abbrev LabelRel (v₁ v₂ : Var) : Type := ∀ {ts : List Ty}, v₁.label ts → v₂.label ts → Prop
abbrev FnRel (v₁ v₂ : Var) : Type := ∀ {as rs : List Ty}, v₁.fn as rs → v₂.fn as rs → Prop

end

public section

def PBody.Wf {rs : List Ty} (b : PBody rs) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Wf fun var => (b var).impl

def PFnDef.Wf {w : AddrWidth} {as rs : List Ty} (f : PFnDef w as rs) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Wf fun var => (f var).impl

def PModule.Wf {w : AddrWidth} {sig : List FnTy} (mod : PModule w sig) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module.Wf fun var => (mod var).impl

section
variable {var₁ var₂ : Var}

@[expose] def Vars.Rel (Vrel : ValRel var₁ var₂) :
    {ts : List Ty} → vars var₁.val ts → vars var₂.val ts → Prop
  | [], (), () => True
  | _ :: _, (a, as), (b, bs) => Vrel a b ∧ Vars.Rel @Vrel as bs

def Arg.Rel (Vrel : ValRel var₁ var₂) (_Frel : FnRel var₁ var₂) {t : Ty}
    (a₁ : Arg var₁ t) (a₂ : Arg var₂ t) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.Arg.Forall₂ (fun _ => Vrel) t a₁ a₂

@[expose] def Args.Rel (Vrel : ValRel var₁ var₂) (Frel : FnRel var₁ var₂) :
    {ts : List Ty} → args var₁ ts → args var₂ ts → Prop
  | [], (), () => True
  | _ :: _, (a, as), (b, bs) => Arg.Rel @Vrel @Frel a b ∧ Args.Rel @Vrel @Frel as bs

@[expose] def Fns.Rel (Frel : FnRel var₁ var₂) :
    {sig : List FnTy} → fns var₁.fn sig → fns var₂.fn sig → Prop
  | [], (), () => True
  | (_, _) :: _, (f, fs), (g, gs) => Frel f g ∧ Fns.Rel @Frel fs gs

def ByteArrayExpr.Rel (_Vrel : ValRel var₁ var₂) (_Frel : FnRel var₁ var₂)
    (e₁ : ByteArrayExpr var₁) (e₂ : ByteArrayExpr var₂) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.ByteArrayExpr.Forall₂ e₁.impl e₂.impl

def Body.Rel (Vrel : ValRel var₁ var₂) (Lrel : LabelRel var₁ var₂) (Frel : FnRel var₁ var₂)
    {rs : List Ty} (b₁ : Body var₁ rs) (b₂ : Body var₂ rs) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂ (fun _ => Vrel) (fun _ => Lrel) (fun _ _ => Frel)
    b₁.impl b₂.impl

def FnDef.Rel (Vrel : ValRel var₁ var₂) (Frel : FnRel var₁ var₂)
    {w : AddrWidth} {as rs : List Ty} (f₁ : FnDef w var₁ as rs) (f₂ : FnDef w var₂ as rs) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Forall₂ (fun _ => Vrel) (fun _ _ => Frel) f₁.impl f₂.impl

def Module.Rel (Vrel : ValRel var₁ var₂) (Frel : FnRel var₁ var₂)
    {w : AddrWidth} {sig : List FnTy} (m₁ : Module w var₁ sig) (m₂ : Module w var₂ sig) : Prop :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module.Forall₂ (fun _ => Vrel) (fun _ _ => Frel) m₁.impl m₂.impl

end

end

section
variable {var₁ var₂ : Var} {Vrel : ValRel var₁ var₂} {Frel : FnRel var₁ var₂}

theorem varsRel_of_core :
    {ts : List Ty} → {xs₁ : vars var₁.val ts} → {xs₂ : vars var₂.val ts} →
    Lean.Kernel.LAsm.MemCfg.Impl.Vars.Forall₂ (fun _ => Vrel) ts xs₁ xs₂ → Vars.Rel @Vrel xs₁ xs₂
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨h1, h2⟩ => ⟨h1, varsRel_of_core h2⟩

theorem argsRel_toCore :
    {ts : List Ty} → {xs₁ : args var₁ ts} → {xs₂ : args var₂ ts} →
    Args.Rel @Vrel @Frel xs₁ xs₂ →
    Lean.Kernel.LAsm.MemCfg.Impl.Args.Forall₂ (fun _ => Vrel) ts xs₁ xs₂
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨h1, h2⟩ => ⟨h1, argsRel_toCore h2⟩

theorem fnsRel_toCore :
    {sig : List FnTy} → {fs₁ : fns var₁.fn sig} → {fs₂ : fns var₂.fn sig} →
    Fns.Rel @Frel fs₁ fs₂ → Lean.Kernel.LAsm.MemCfg.Impl.Fns.Forall₂ (fun _ _ => Frel) sig fs₁ fs₂
  | [], (), (), _ => .nil
  | (_, _) :: _, (_, _), (_, _), ⟨h1, h2⟩ => .cons h1 (fnsRel_toCore h2)

end

public section

section
variable {var₁ var₂ : Var} {Vrel : ValRel var₁ var₂} {Lrel : LabelRel var₁ var₂}
  {Frel : FnRel var₁ var₂}

local notation "VarsR" => Vars.Rel @Vrel
local notation "ArgsR" => Args.Rel @Vrel @Frel
local notation "BodyR" => Body.Rel @Vrel @Lrel @Frel
local notation "FuncR" => FnDef.Rel @Vrel @Frel
local notation "ModR" => Module.Rel @Vrel @Frel

theorem Arg.Rel.var {t : Ty} {v₁ v₂} (hv : @Vrel t v₁ v₂) :
    Arg.Rel @Vrel @Frel (.var v₁) (.var v₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Arg.Forall₂.var hv

theorem Arg.Rel.imm {t : Ty} {c : t.Interp} :
    Arg.Rel @Vrel @Frel (.imm c) (.imm c) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Arg.Forall₂.imm c

theorem Args.Rel.nil {p₁ : args var₁ []} {p₂ : args var₂ []} :
    Args.Rel @Vrel @Frel (ts := []) p₁ p₂ := trivial

theorem Args.Rel.cons {t : Ty} {ts : List Ty}
    {p₁ : args var₁ (t :: ts)} {p₂ : args var₂ (t :: ts)}
    (ha : Arg.Rel @Vrel @Frel p₁.1 p₂.1) (hxs : ArgsR p₁.2 p₂.2) :
    Args.Rel @Vrel @Frel (ts := t :: ts) p₁ p₂ :=
  ⟨ha, hxs⟩

theorem Args.Rel.varArgs :
    {ts : List Ty} → {xs₁ : vars var₁.val ts} → {xs₂ : vars var₂.val ts} →
    Vars.Rel @Vrel xs₁ xs₂ →
    Args.Rel @Vrel @Frel (Lean.Kernel.LAsm.varArgs xs₁) (Lean.Kernel.LAsm.varArgs xs₂)
  | [], (), (), _ => trivial
  | _ :: _, (_, _), (_, _), ⟨h1, h2⟩ => ⟨Arg.Rel.var h1, varArgs h2⟩

theorem Fns.Rel.nil {p₁ : fns var₁.fn []} {p₂ : fns var₂.fn []} :
    Fns.Rel @Frel (sig := []) p₁ p₂ := trivial

theorem Fns.Rel.cons {as rs : List Ty} {sig : List FnTy}
    {p₁ : fns var₁.fn ((as, rs) :: sig)} {p₂ : fns var₂.fn ((as, rs) :: sig)}
    (hf : Frel p₁.1 p₂.1) (hfs : Fns.Rel @Frel p₁.2 p₂.2) :
    Fns.Rel @Frel (sig := (as, rs) :: sig) p₁ p₂ :=
  ⟨hf, hfs⟩

theorem ByteArrayExpr.Rel.literal {bs : ByteArray} :
    ByteArrayExpr.Rel @Vrel @Frel (.literal bs) (.literal bs) :=
  Lean.Kernel.LAsm.MemCfg.Impl.ByteArrayExpr.Forall₂.literal bs

theorem ByteArrayExpr.Rel.uninit {n : Nat} :
    ByteArrayExpr.Rel @Vrel @Frel (.uninit n) (.uninit n) :=
  Lean.Kernel.LAsm.MemCfg.Impl.ByteArrayExpr.Forall₂.uninit n

namespace Body.Rel

theorem ret {rs : List Ty} {xs₁ xs₂} (hxs : ArgsR xs₁ xs₂) :
    Body.Rel @Vrel @Lrel @Frel (rs := rs) (.ret xs₁) (.ret xs₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂.ret (argsRel_toCore hxs)

theorem call {as bs rs : List Ty} {f₁ f₂ xs₁ xs₂ k₁ k₂}
    (hf : @Frel as bs f₁ f₂) (hxs : ArgsR xs₁ xs₂)
    (hk : ∀ r₁ r₂, VarsR r₁ r₂ →
      Body.Rel @Vrel @Lrel @Frel (rs := rs) (k₁ r₁) (k₂ r₂)) :
    BodyR (.call f₁ xs₁ k₁) (.call f₂ xs₂ k₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂.call hf (argsRel_toCore hxs) fun r₁ r₂ h =>
    hk r₁ r₂ (varsRel_of_core h)

theorem letin {as ts rs : List Ty} {xs₁ xs₂} {op : Op as ts} {k₁ k₂}
    (hxs : ArgsR xs₁ xs₂)
    (hk : ∀ r₁ r₂, VarsR r₁ r₂ →
      Body.Rel @Vrel @Lrel @Frel (rs := rs) (k₁ r₁) (k₂ r₂)) :
    BodyR (.letin xs₁ op k₁) (.letin xs₂ op k₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂.letin (argsRel_toCore hxs) fun r₁ r₂ h =>
    hk r₁ r₂ (varsRel_of_core h)

theorem memop {as ts rs : List Ty} {xs₁ xs₂} {op : MemOp as ts} {k₁ k₂}
    (hxs : ArgsR xs₁ xs₂)
    (hk : ∀ r₁ r₂, VarsR r₁ r₂ →
      Body.Rel @Vrel @Lrel @Frel (rs := rs) (k₁ r₁) (k₂ r₂)) :
    BodyR (.memop xs₁ op k₁) (.memop xs₂ op k₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂.memop (argsRel_toCore hxs) fun r₁ r₂ h =>
    hk r₁ r₂ (varsRel_of_core h)

theorem ite {rs : List Ty} {c₁ c₂ e_t₁ e_f₁ e_t₂ e_f₂}
    (hc : Arg.Rel @Vrel @Frel c₁ c₂)
    (ht : Body.Rel @Vrel @Lrel @Frel (rs := rs) e_t₁ e_t₂) (hf : BodyR e_f₁ e_f₂) :
    BodyR (.ite c₁ e_t₁ e_f₁) (.ite c₂ e_t₂ e_f₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂.ite hc ht hf

theorem goto {ts rs : List Ty} {xs₁ xs₂ l₁ l₂}
    (hxs : ArgsR xs₁ xs₂) (hl : @Lrel ts l₁ l₂) :
    Body.Rel @Vrel @Lrel @Frel (rs := rs) (.goto xs₁ l₁) (.goto xs₂ l₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂.goto (argsRel_toCore hxs) hl

theorem loop {t_c t_b rs : List Ty} {init₁ init₂ body₁ body₂ after₁ after₂}
    (hinit : ArgsR init₁ init₂)
    (hbody : ∀ lc₁ lc₂ lb₁ lb₂ xs₁ xs₂, @Lrel t_c lc₁ lc₂ → @Lrel t_b lb₁ lb₂ →
      VarsR xs₁ xs₂ →
      Body.Rel @Vrel @Lrel @Frel (rs := rs) (body₁ lc₁ lb₁ xs₁) (body₂ lc₂ lb₂ xs₂))
    (hafter : ∀ xs₁ xs₂, VarsR xs₁ xs₂ → BodyR (after₁ xs₁) (after₂ xs₂)) :
    BodyR (.loop init₁ body₁ after₁) (.loop init₂ body₂ after₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂.loop (argsRel_toCore hinit)
    (fun lc₁ lc₂ lb₁ lb₂ hlc hlb xs₁ xs₂ hxs =>
      hbody lc₁ lc₂ lb₁ lb₂ xs₁ xs₂ hlc hlb (varsRel_of_core hxs))
    (fun xs₁ xs₂ hxs => hafter xs₁ xs₂ (varsRel_of_core hxs))

theorem letjoin {as rs : List Ty} {body₁ body₂ join₁ join₂}
    (hbody : ∀ l₁ l₂, @Lrel as l₁ l₂ → BodyR (body₁ l₁) (body₂ l₂))
    (hjoin : ∀ xs₁ xs₂, VarsR xs₁ xs₂ → BodyR (join₁ xs₁) (join₂ xs₂)) :
    BodyR (Body.letjoin (rs := rs) body₁ join₁) (Body.letjoin body₂ join₂) :=
  Body.Rel.loop Args.Rel.nil (fun _ _ lb₁ lb₂ _ _ _ hlb _ => hbody lb₁ lb₂ hlb) hjoin

theorem unreach {rs : List Ty} :
    Body.Rel @Vrel @Lrel @Frel (rs := rs) .unreach .unreach :=
  Lean.Kernel.LAsm.MemCfg.Impl.Body.Forall₂.unreach

end Body.Rel

namespace FnDef.Rel

theorem stackAlloc {w : AddrWidth} {as rs : List Ty} {size alignment k₁ k₂}
    (hk : ∀ a₁ a₂, Vrel a₁ a₂ →
      FnDef.Rel @Vrel @Frel (w := w) (as := as) (rs := rs) (k₁ a₁) (k₂ a₂)) :
    FuncR (.stackAlloc size alignment k₁) (.stackAlloc size alignment k₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Forall₂.stackalloc hk

theorem body {w : AddrWidth} {as rs : List Ty} {b₁ b₂}
    (hb : ∀ (Lrel : LabelRel var₁ var₂) xs₁ xs₂,
      Vars.Rel @Vrel (ts := as) xs₁ xs₂ →
      Body.Rel @Vrel @Lrel @Frel (rs := rs) (b₁ xs₁) (b₂ xs₂)) :
    FnDef.Rel @Vrel @Frel (w := w) (.body b₁) (.body b₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.FuncDef.Forall₂.body fun RL xs₁ xs₂ hxs =>
    hb (fun {ts} => RL ts) xs₁ xs₂ (varsRel_of_core hxs)

end FnDef.Rel

namespace Module.Rel

theorem letro {w : AddrWidth} {sig : List FnTy} {alignment init₁ init₂ k₁ k₂}
    (hinit : ByteArrayExpr.Rel @Vrel @Frel init₁ init₂)
    (hk : ∀ a₁ a₂, Vrel a₁ a₂ →
      Module.Rel @Vrel @Frel (w := w) (sig := sig) (k₁ a₁) (k₂ a₂)) :
    ModR (.letro alignment init₁ k₁) (.letro alignment init₂ k₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module.Forall₂.letro hinit hk

theorem letmem {w : AddrWidth} {sig : List FnTy} {alignment init₁ init₂ k₁ k₂}
    (hinit : ByteArrayExpr.Rel @Vrel @Frel init₁ init₂)
    (hk : ∀ a₁ a₂, Vrel a₁ a₂ →
      Module.Rel @Vrel @Frel (w := w) (sig := sig) (k₁ a₁) (k₂ a₂)) :
    ModR (.letmem alignment init₁ k₁) (.letmem alignment init₂ k₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module.Forall₂.letmem hinit hk

theorem letfn {w : AddrWidth} {as rs : List Ty} {sig : List FnTy} {f₁ f₂ k₁ k₂}
    (hf : FnDef.Rel @Vrel @Frel (w := w) (as := as) (rs := rs) f₁ f₂)
    (hk : ∀ g₁ g₂, Frel g₁ g₂ →
      Module.Rel @Vrel @Frel (w := w) (sig := sig) (k₁ g₁) (k₂ g₂)) :
    ModR (.letfn f₁ k₁) (.letfn f₂ k₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module.Forall₂.letfn hf hk

theorem ret {w : AddrWidth} {sig : List FnTy} {fs₁ fs₂}
    (hfs : Fns.Rel @Frel (sig := sig) fs₁ fs₂) :
    Module.Rel @Vrel @Frel (w := w) (.ret fs₁) (.ret fs₂) :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module.Forall₂.ret (fnsRel_toCore hfs)

end Module.Rel

end

theorem PBody.Wf.intro {rs : List Ty} {b : PBody rs}
    (h : ∀ {var₁ var₂ : Var} (Vrel : ValRel var₁ var₂) (Lrel : LabelRel var₁ var₂)
      (Frel : FnRel var₁ var₂), Body.Rel @Vrel @Lrel @Frel (b var₁) (b var₂)) : b.Wf :=
  fun V₁ V₂ L₁ L₂ F₁ F₂ RV RL RF =>
    h (var₁ := ⟨V₁, L₁, F₁⟩) (var₂ := ⟨V₂, L₂, F₂⟩)
      (fun {t} => RV t) (fun {ts} => RL ts) (fun {as rs} => RF as rs)

theorem PFnDef.Wf.intro {w : AddrWidth} {as rs : List Ty} {f : PFnDef w as rs}
    (h : ∀ {var₁ var₂ : Var} (Vrel : ValRel var₁ var₂) (Frel : FnRel var₁ var₂),
      FnDef.Rel @Vrel @Frel (f var₁) (f var₂)) : f.Wf :=
  fun V₁ V₂ L₁ L₂ F₁ F₂ RV RF =>
    h (var₁ := ⟨V₁, L₁, F₁⟩) (var₂ := ⟨V₂, L₂, F₂⟩) (fun {t} => RV t) (fun {as rs} => RF as rs)

theorem PModule.Wf.intro {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (h : ∀ {var₁ var₂ : Var} (Vrel : ValRel var₁ var₂) (Frel : FnRel var₁ var₂),
      Module.Rel @Vrel @Frel (mod var₁) (mod var₂)) : mod.Wf :=
  fun V₁ V₂ L₁ L₂ F₁ F₂ RV RF =>
    h (var₁ := ⟨V₁, L₁, F₁⟩) (var₂ := ⟨V₂, L₂, F₂⟩) (fun {t} => RV t) (fun {as rs} => RF as rs)

theorem PBody.Wf.rel {rs : List Ty} {b : PBody rs} (hb : b.Wf)
    {var₁ var₂ : Var} (Vrel : ValRel var₁ var₂) (Lrel : LabelRel var₁ var₂)
    (Frel : FnRel var₁ var₂) : Body.Rel @Vrel @Lrel @Frel (b var₁) (b var₂) :=
  hb var₁.val var₂.val var₁.label var₂.label var₁.fn var₂.fn
    (fun _ => Vrel) (fun _ => Lrel) (fun _ _ => Frel)

theorem PFnDef.Wf.rel {w : AddrWidth} {as rs : List Ty} {f : PFnDef w as rs} (hf : f.Wf)
    {var₁ var₂ : Var} (Vrel : ValRel var₁ var₂) (Frel : FnRel var₁ var₂) :
    FnDef.Rel @Vrel @Frel (f var₁) (f var₂) :=
  hf var₁.val var₂.val var₁.label var₂.label var₁.fn var₂.fn
    (fun _ => Vrel) (fun _ _ => Frel)

theorem PModule.Wf.rel {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig} (hm : mod.Wf)
    {var₁ var₂ : Var} (Vrel : ValRel var₁ var₂) (Frel : FnRel var₁ var₂) :
    Module.Rel @Vrel @Frel (mod var₁) (mod var₂) :=
  hm var₁.val var₂.val var₁.label var₂.label var₁.fn var₂.fn
    (fun _ => Vrel) (fun _ _ => Frel)

attribute [lasm_wf]
  Arg.Rel.var Arg.Rel.imm
  Args.Rel.nil Args.Rel.cons Args.Rel.varArgs
  Fns.Rel.nil Fns.Rel.cons
  ByteArrayExpr.Rel.literal ByteArrayExpr.Rel.uninit
  Body.Rel.ret Body.Rel.call Body.Rel.letin Body.Rel.memop Body.Rel.ite Body.Rel.goto
  Body.Rel.loop Body.Rel.letjoin Body.Rel.unreach
  FnDef.Rel.stackAlloc FnDef.Rel.body
  Module.Rel.letro Module.Rel.letmem Module.Rel.letfn Module.Rel.ret
  PBody.Wf.intro PFnDef.Wf.intro PModule.Wf.intro

end

end Lean.Kernel.LAsm
