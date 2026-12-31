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

open Lean.Kernel.LAsm

@[expose] public section

namespace Lean.Kernel.LAsm.MemCfg.Impl

section body
variable (var : Var) (t : List Ty)
inductive Body : Type
  | ret : vars (Arg var) t → Body
  | call : ∀ {l_d t'}, var.fn l_d t' → vars (Arg var) l_d → (vars var.val t' → Body) → Body
  | letin : ∀ {t' : List Ty} {l : List Ty},
      vars (Arg var) l → Op l t' → (vars var.val t' → Body) → Body
  | memop : ∀ {t' : List Ty} {l : List Ty},
      vars (Arg var) l → MemOp l t' → (vars var.val t' → Body) → Body
  | ite : Arg var .bool → Body → Body → Body
  | goto : ∀ {t'}, vars (Arg var) t' → var.label t' → Body
  | loop : ∀ {t_c t_b : List Ty},
    vars (Arg var) t_c
    → (var.label t_c → var.label t_b → vars var.val t_c → Body) -- support mutual goto blocks?
    → (vars var.val t_b → Body)
    → Body
  | unreach : Body -- undefined behavior if executed
end body

inductive ByteArrayExpr (var : Var) : Type
  | literal (bs : ByteArray) : ByteArrayExpr var
  | uninit (n : Nat) : ByteArrayExpr var

section mod
variable (w : AddrWidth) (var : Var) (sig : List FnTy)
inductive FuncDef (argts : List Ty) (t_r : List Ty) : Type
  | stackalloc (size : Nat) (alignment : Align) :
      (var.val w → FuncDef argts t_r) → FuncDef argts t_r
  | body : (vars var.val argts → Body var t_r) → FuncDef argts t_r

inductive Module : Type
  | letro (alignment : Align) (init : ByteArrayExpr var) : (var.val w → Module) → Module
  | letmem (alignment : Align) (init : ByteArrayExpr var) : (var.val w → Module) → Module
  | letfn : ∀ {t_r} (argts : List Ty),
      FuncDef w var argts t_r → (var.fn argts t_r → Module) → Module
  | ret : fns var.fn sig → Module
end mod

abbrev PBodyTy (t : List Ty) := ∀ Var, Body Var t
abbrev PFuncDefTy (w : AddrWidth) (argts t_r : List Ty) := ∀ Var, FuncDef w Var argts t_r
abbrev PModuleTy (w : AddrWidth) (sig : List FnTy) := ∀ Var, Module w Var sig

end Lean.Kernel.LAsm.MemCfg.Impl
