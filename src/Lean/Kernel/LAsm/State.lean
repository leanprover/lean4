/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Types
public import Lean.Kernel.LAsm.Mem

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm

def BodyStateImpl (w : AddrWidth) : Type := Mem w.bits

def BodyEnvImpl (w : AddrWidth) : Type := Mem w.bits

public section

structure Body.State (w : AddrWidth) : Type where
  private mk ::
  private impl : BodyStateImpl w

def Body.State.empty {w : AddrWidth} : Body.State w := ⟨(∅ : Mem w.bits)⟩

def Body.State.mem {w : AddrWidth} (s : Body.State w) : Mem w.bits := s.impl

def Body.State.withMem {w : AddrWidth} (_s : Body.State w) (m : Mem w.bits) : Body.State w := ⟨m⟩

@[simp] theorem Body.State.mem_empty {w : AddrWidth} :
    (Body.State.empty (w := w)).mem = ∅ := by rfl

@[simp] theorem Body.State.mem_withMem {w : AddrWidth} (s : Body.State w) (m : Mem w.bits) :
    (s.withMem m).mem = m := by rfl

@[simp] theorem Body.State.withMem_mem {w : AddrWidth} (s : Body.State w) :
    s.withMem s.mem = s := by
  cases s; rfl

@[simp] theorem Body.State.withMem_withMem {w : AddrWidth} (s : Body.State w)
    (m₁ m₂ : Mem w.bits) : (s.withMem m₁).withMem m₂ = s.withMem m₂ := by rfl

structure Body.Env (w : AddrWidth) : Type where
  private mk ::
  private impl : BodyEnvImpl w

def Body.Env.empty {w : AddrWidth} : Body.Env w := ⟨(∅ : Mem w.bits)⟩

def Body.Env.ro {w : AddrWidth} (env : Body.Env w) : Mem w.bits := env.impl

@[simp] theorem Body.Env.ro_empty {w : AddrWidth} : (Body.Env.empty (w := w)).ro = ∅ := by rfl

def Body.Env.Sub {w : AddrWidth} (e e' : Body.Env w) : Prop :=
  Mem.Sub e.impl e'.impl

theorem Body.Env.Sub.refl {w : AddrWidth} (e : Body.Env w) : e.Sub e :=
  fun _ _ h => h

theorem Body.Env.Sub.trans {w : AddrWidth} {e₁ e₂ e₃ : Body.Env w}
    (h₁ : e₁.Sub e₂) (h₂ : e₂.Sub e₃) : e₁.Sub e₃ :=
  fun k b h => h₂ k b (h₁ k b h)

theorem Body.Env.Sub.ro {w : AddrWidth} {e e' : Body.Env w} (h : e.Sub e') :
    e.ro.Sub e'.ro := h

structure Module.State (w : AddrWidth) : Type where
  private mk ::
  private mem_ : BodyStateImpl w
  private romem_ : BodyEnvImpl w

def Module.State.empty {w : AddrWidth} : Module.State w := ⟨(∅ : Mem w.bits), (∅ : Mem w.bits)⟩

def Module.State.initEnv {w : AddrWidth} (ms : Module.State w) : Body.Env w := ⟨ms.romem_⟩

def Module.State.initState {w : AddrWidth} (ms : Module.State w) : Body.State w := ⟨ms.mem_⟩

private abbrev Module.State.mem {w : AddrWidth} (ms : Module.State w) : Mem w.bits := ms.mem_

private abbrev Module.State.romem {w : AddrWidth} (ms : Module.State w) : Mem w.bits := ms.romem_

private abbrev Module.State.ofMem {w : AddrWidth} (mem romem : Mem w.bits) : Module.State w :=
  ⟨mem, romem⟩

@[simp] theorem Module.State.initEnv_empty {w : AddrWidth} :
    (Module.State.empty (w := w)).initEnv = Body.Env.empty := by rfl

@[simp] theorem Module.State.initState_empty {w : AddrWidth} :
    (Module.State.empty (w := w)).initState = Body.State.empty := by rfl

end

end Lean.Kernel.LAsm
