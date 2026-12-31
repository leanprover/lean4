/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Align
public import Lean.Kernel.LAsm.Ops
import Lean.Kernel.LAsm.MemCfg.Impl.Syntax

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm

def ByteArrayExprImpl (var : Var) : Type := Lean.Kernel.LAsm.MemCfg.Impl.ByteArrayExpr var
def BodyImpl (var : Var) (rs : List Ty) : Type := Lean.Kernel.LAsm.MemCfg.Impl.Body var rs
def FnDefImpl (w : AddrWidth) (var : Var) (as rs : List Ty) : Type :=
  Lean.Kernel.LAsm.MemCfg.Impl.FuncDef w var as rs
def ModuleImpl (w : AddrWidth) (var : Var) (sig : List FnTy) : Type :=
  Lean.Kernel.LAsm.MemCfg.Impl.Module w var sig

public section

structure ByteArrayExpr (var : Var) : Type where
  private mk ::
  private impl : ByteArrayExprImpl var

def ByteArrayExpr.literal {var : Var} (bs : ByteArray) : ByteArrayExpr var := ⟨.literal bs⟩

def ByteArrayExpr.uninit {var : Var} (n : Nat) : ByteArrayExpr var := ⟨.uninit n⟩

structure Body (var : Var) (rs : List Ty) : Type where
  private mk ::
  private impl : BodyImpl var rs

structure FnDef (w : AddrWidth) (var : Var) (as rs : List Ty) : Type where
  private mk ::
  private impl : FnDefImpl w var as rs

structure Module (w : AddrWidth) (var : Var) (sig : List FnTy) : Type where
  private mk ::
  private impl : ModuleImpl w var sig

end

@[expose] public section

abbrev PBody (rs : List Ty) : Type 1 := ∀ var : Var, Body var rs
abbrev PFnDef (w : AddrWidth) (as rs : List Ty) : Type 1 := ∀ var : Var, FnDef w var as rs
abbrev PModule (w : AddrWidth) (sig : List FnTy) : Type 1 := ∀ var : Var, Module w var sig

end

public section

def Body.ret {var : Var} {rs : List Ty} (xs : args var rs) : Body var rs :=
  ⟨.ret xs⟩

def Body.call {var : Var} {as bs rs : List Ty} (f : var.fn as bs) (xs : args var as)
    (k : vars var.val bs → Body var rs) : Body var rs :=
  ⟨.call f xs (fun r => (k r).impl)⟩

def Body.letin {var : Var} {as ts rs : List Ty} (xs : args var as) (op : Op as ts)
    (k : vars var.val ts → Body var rs) : Body var rs :=
  ⟨.letin xs op (fun r => (k r).impl)⟩

def Body.memop {var : Var} {as ts rs : List Ty} (xs : args var as) (op : MemOp as ts)
    (k : vars var.val ts → Body var rs) : Body var rs :=
  ⟨.memop xs op (fun r => (k r).impl)⟩

def Body.ite {var : Var} {rs : List Ty} (c : Arg var .bool) (e_t e_f : Body var rs) :
    Body var rs :=
  ⟨.ite c e_t.impl e_f.impl⟩

def Body.goto {var : Var} {ts rs : List Ty} (xs : args var ts) (l : var.label ts) :
    Body var rs :=
  ⟨.goto xs l⟩

def Body.loop {var : Var} {t_c t_b rs : List Ty} (init : args var t_c)
    (body : var.label t_c → var.label t_b → vars var.val t_c → Body var rs)
    (after : vars var.val t_b → Body var rs) : Body var rs :=
  ⟨.loop init (fun lc lb xs => (body lc lb xs).impl) (fun xs => (after xs).impl)⟩

def Body.letjoin {var : Var} {as rs : List Ty}
    (body : var.label as → Body var rs)
    (join : vars var.val as → Body var rs) : Body var rs :=
  Body.loop (t_c := []) (t_b := as) () (fun _ lb () => body lb) join

def Body.unreach {var : Var} {rs : List Ty} : Body var rs :=
  ⟨.unreach⟩

def FnDef.stackAlloc {w : AddrWidth} {var : Var} {as rs : List Ty} (size : Nat)
    (alignment : Align) (k : var.val w → FnDef w var as rs) : FnDef w var as rs :=
  ⟨.stackalloc size alignment (fun p => (k p).impl)⟩

def FnDef.body {w : AddrWidth} {var : Var} {as rs : List Ty}
    (b : vars var.val as → Body var rs) : FnDef w var as rs :=
  ⟨.body (fun xs => (b xs).impl)⟩

def Module.letro {w : AddrWidth} {var : Var} {sig : List FnTy} (alignment : Align)
    (init : ByteArrayExpr var) (k : var.val w → Module w var sig) : Module w var sig :=
  ⟨.letro alignment init.impl (fun p => (k p).impl)⟩

def Module.letmem {w : AddrWidth} {var : Var} {sig : List FnTy} (alignment : Align)
    (init : ByteArrayExpr var) (k : var.val w → Module w var sig) : Module w var sig :=
  ⟨.letmem alignment init.impl (fun p => (k p).impl)⟩

def Module.letfn {w : AddrWidth} {var : Var} {as rs : List Ty} {sig : List FnTy}
    (f : FnDef w var as rs) (k : var.fn as rs → Module w var sig) : Module w var sig :=
  ⟨.letfn as f.impl (fun g => (k g).impl)⟩

def Module.ret {w : AddrWidth} {var : Var} {sig : List FnTy} (fs : fns var.fn sig) :
    Module w var sig :=
  ⟨.ret fs⟩

end

end Lean.Kernel.LAsm
