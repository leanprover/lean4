module

public import LAsm.Impl.Ops

@[expose] public section

variable (Var : VarTy)

section body
variable (t : type)
inductive Body : Type
  | ret : Var.var t → Body
  | call : ∀ {l_d t'}, Var.fn l_d t' → vars Var.var l_d → (Var.var t' → Body) → Body
  | letin : ∀ {t' : List type} (l : List type), vars Var.var l → Op l t' → (vars Var.var t' → Body) → Body
  | memop : ∀ {t' : List type} (l : List type), vars Var.var l → MemOp l t' → (vars Var.var t' → Body) → Body
  | ite : Var.var .bool → Body → Body → Body
  | goto : ∀ {t'}, vars Var.var t' → Var.label t' → Body -- break/continue
  | loop : ∀ {t_c t_b : List type},
    vars Var.var t_c
    → (Var.label t_c → Var.label t_b → vars Var.var t_c → Body) -- support mutual goto blocks?
    → (vars Var.var t_b → Body)
    → Body
  | unreach : Body -- undefined behavior if executed
end body

section mod
variable (sig : List FnTy)
inductive FuncDef (argts : List type) (t_r : type) : Type
  | stackalloc (size : Var.var AluWidth.W64) (alignment : Align) : (Var.var AluWidth.W64 → FuncDef argts t_r) → FuncDef argts t_r
  | body : (vars Var.var argts → Body Var t_r) → FuncDef argts t_r

inductive Module : Type
  | letconst : ∀ {t'} (argts : List type), vars Var.var argts → Op argts t' → (vars Var.var t' → Module) → Module
  | letmemUninit (size : Var.var AluWidth.W64) (alignment : Align) : (Var.var AluWidth.W64 → Module) → Module
  | letmemLiteral (alignment : Align) : ByteArray → (Var.var AluWidth.W64 → Module) → Module
  | letromem (alignment : Align) : ByteArray → (Var.var AluWidth.W64 → Module) → Module
  | letfn : ∀ {t_r} (argts : List type), FuncDef Var argts t_r → (Var.fn argts t_r → Module) → Module
  | export_ : fns Var.fn sig → Module
end mod
