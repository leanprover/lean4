module

public import LAsm.Impl.Ops

@[expose] public section

namespace LAsm.MemCfg.Impl

open LAsm.Impl

variable (var : Var)

section body
variable (t : Ty)
inductive Body : Type
  | ret : var.val t → Body
  | call : ∀ {l_d t'}, var.fn l_d t' → vars var.val l_d → (var.val t' → Body) → Body
  | letin : ∀ {t' : List Ty} {l : List Ty}, vars var.val l → Op l t' → (vars var.val t' → Body) → Body
  | memop : ∀ {t' : List Ty} {l : List Ty}, vars var.val l → MemOp l t' → (vars var.val t' → Body) → Body
  | ite : var.val .bool → Body → Body → Body
  | goto : ∀ {t'}, vars var.val t' → var.label t' → Body -- break/continue
  | loop : ∀ {t_c t_b : List Ty},
    vars var.val t_c
    → (var.label t_c → var.label t_b → vars var.val t_c → Body) -- support mutual goto blocks?
    → (vars var.val t_b → Body)
    → Body
  | unreach : Body -- undefined behavior if executed
end body

section mod
variable (sig : List FnTy)
inductive FuncDef (argts : List Ty) (t_r : Ty) : Type
  | stackalloc (size : var.val AluWidth.W64) (alignment : Align) : (var.val AluWidth.W64 → FuncDef argts t_r) → FuncDef argts t_r
  | body : (vars var.val argts → Body var t_r) → FuncDef argts t_r

inductive Module : Type
  | letconst : ∀ {t'} (argts : List Ty), vars var.val argts → Op argts t' → (vars var.val t' → Module) → Module
  | letmemUninit (size : var.val AluWidth.W64) (alignment : Align) : (var.val AluWidth.W64 → Module) → Module
  | letmemLiteral (alignment : Align) : ByteArray → (var.val AluWidth.W64 → Module) → Module
  | letromem (alignment : Align) : ByteArray → (var.val AluWidth.W64 → Module) → Module
  | letfn : ∀ {t_r} (argts : List Ty), FuncDef var argts t_r → (var.fn argts t_r → Module) → Module
  | ret : fns var.fn sig → Module
end mod

end LAsm.MemCfg.Impl
