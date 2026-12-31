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

inductive Arg (val : Ty → Type) : Ty → Type
  | var {t : Ty} (v : val t) : Arg val t
  | imm {t : Ty} (c : t.Interp) : Arg val t

def Arg.eval {t : Ty} (a : Arg Ty.Interp t) : t.Interp :=
  match a with
  | .var v => v
  | .imm c => c

def evalArgs {ts : List Ty} (xs : vars (Arg Ty.Interp) ts) : vars Ty.Interp ts :=
  match ts, xs with
  | [], () => ()
  | _ :: _, (a, as) => (a.eval, evalArgs as)

def varArgs {val : Ty → Type} {ts : List Ty} (xs : vars val ts) : vars (Arg val) ts :=
  match ts, xs with
  | [], () => ()
  | _ :: _, (v, vs) => (.var v, varArgs vs)

theorem evalArgs_varArgs {ts : List Ty} (xs : vars Ty.Interp ts) : evalArgs (varArgs xs) = xs :=
  match ts, xs with
  | [], () => rfl
  | _ :: _, (_, xs) => congrArg (Prod.mk _) (evalArgs_varArgs xs)

section body
variable (var : Var) (t : List Ty)
inductive Body : Type
  | ret : vars (Arg var.val) t → Body
  | call : ∀ {l_d t'}, var.fn l_d t' → vars (Arg var.val) l_d → (vars var.val t' → Body) → Body
  | letin : ∀ {t' : List Ty} {l : List Ty}, vars (Arg var.val) l → Op l t' → (vars var.val t' → Body) → Body
  | memop : ∀ {t' : List Ty} {l : List Ty}, vars (Arg var.val) l → MemOp l t' → (vars var.val t' → Body) → Body
  | ite : Arg var.val .bool → Body → Body → Body
  | goto : ∀ {t'}, vars (Arg var.val) t' → var.label t' → Body -- break/continue
  | loop : ∀ {t_c t_b : List Ty},
    vars (Arg var.val) t_c
    → (var.label t_c → var.label t_b → vars var.val t_c → Body) -- support mutual goto blocks?
    → (vars var.val t_b → Body)
    → Body
  | unreach : Body -- undefined behavior if executed
end body

inductive ByteArrayExpr : Type
  | literal (bs : ByteArray)
  | uninit (n : Nat)
  deriving DecidableEq, Inhabited

section mod
variable (w : AddrWidth) (var : Var) (sig : List FnTy)
inductive FuncDef (argts : List Ty) (t_r : List Ty) : Type
  | stackalloc (size : Nat) (alignment : Align) :
      (var.val w → FuncDef argts t_r) → FuncDef argts t_r
  | body : (vars var.val argts → Body var t_r) → FuncDef argts t_r

inductive Module : Type
  | letro (alignment : Align) (init : ByteArrayExpr) : (var.val w → Module) → Module
  | letmem (alignment : Align) (init : ByteArrayExpr) : (var.val w → Module) → Module
  | letfn : ∀ {t_r} (argts : List Ty),
      FuncDef w var argts t_r → (var.fn argts t_r → Module) → Module
  | ret : fns var.fn sig → Module
end mod

end Lean.Kernel.LAsm.MemCfg.Impl
