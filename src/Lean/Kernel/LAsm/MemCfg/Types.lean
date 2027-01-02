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

namespace Lean.Kernel.LAsm.MemCfg

open Lean.Kernel.LAsm

public structure Body.State (w : AddrWidth) : Type where
  private mk ::
  private mem_ : Mem w.bits

public def Body.State.mem {w : AddrWidth} (s : Body.State w) : Mem w.bits := s.mem_

public def Body.State.withMem {w : AddrWidth} (_s : Body.State w) (m : Mem w.bits) :
    Body.State w := ⟨m⟩

public structure Post (w : AddrWidth) (rs : List Ty) : Type where
  private mk ::
  private onRet_ : Body.State w → vars Ty.Interp rs → Prop

public def Post.apply {w : AddrWidth} {rs : List Ty} (Q : Post w rs)
    (s : Body.State w) (r : vars Ty.Interp rs) : Prop :=
  Q.onRet_ s r

public instance Post.instCoeFun {w : AddrWidth} {rs : List Ty} :
    CoeFun (Post w rs) (fun _ => Body.State w → vars Ty.Interp rs → Prop) where
  coe := Post.apply

public def Post.ret {w : AddrWidth} {rs : List Ty}
    (f : Body.State w → vars Ty.Interp rs → Prop) : Post w rs := ⟨f⟩

public def Post.withRet {w : AddrWidth} {rs bs : List Ty} (_Q : Post w rs)
    (f : Body.State w → vars Ty.Interp bs → Prop) : Post w bs := ⟨f⟩

public def Post.reclaimSlab {w : AddrWidth} {rs : List Ty} (Q : Post w rs)
    (p : BitVec w.bits) (sz : Nat) : Post w rs :=
  ⟨fun s r => ∃ (m' : Mem w.bits) (bs : List UInt8),
    bs.length = sz ∧ (Eq m' ⋆ Eq (bs.At p)) s.mem ∧ Q.onRet_ (s.withMem m') r⟩

public abbrev Pre (w : AddrWidth) (ts : List Ty) : Type := Body.State w → vars Ty.Interp ts → Prop

public structure FnHandle (w : AddrWidth) (as rs : List Ty) : Type where
  private mk ::
  private impl : Mem w.bits → Body.State w → vars Ty.Interp as → Post w rs → Prop

public abbrev Var.sem (w : AddrWidth) : Var :=
  { val := Ty.Interp, label := Pre w, fn := FnHandle w }

end Lean.Kernel.LAsm.MemCfg
