module

public import Lean.Compiler.LCNF.Basic

/-!
The facts about opaque constants that the verified passes need. `String.Internal.append`,
`Expr.eqv` and `Expr.mkData` are implemented in C++, and `PersistentHashSet.insert` and
`PersistentHashSet.contains` by `partial` functions, so they have no definitional content and the
facts are stated as axioms. These axioms are consistent because the implementations satisfy them.
They are the only assumptions about the code of the compiler and its libraries that the verified
passes rely on.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

/-!
`String.Internal.append` is the opaque string concatenation implemented in C++ by
`lean_string_append`, used by `Name.appendIndexAfter` for the names of auxiliary declarations.
-/

@[simp] axiom String.Internal.append_eq (s t : String) : String.Internal.append s t = s ++ t

/-!
`==` on `Expr` is the opaque `Expr.eqv`, implemented in C++ by `lean_expr_eqv`, which decides
alpha equivalence. The following facts hold for that implementation.
-/

axiom exprBEq_refl (e : Expr) : (e == e) = true

axiom exprBEq_symm (e₁ e₂ : Expr) : (e₁ == e₂) = (e₂ == e₁)

axiom exprBEq_const (n : Name) (us : List Level) (e : Expr) :
    (Expr.const n us == e) = true → e = .const n us

/-!
The cached data of an `Expr`, which includes the `hasFVar` flag, is computed by the opaque
`Expr.mkData`, implemented in C++ by `lean_expr_mk_data`. A constant is built with the default
flags, so it has no free variables.
-/

axiom Expr.hasFVar_const (n : Name) (us : List Level) : (Expr.const n us).hasFVar = false

/-!
`PersistentHashSet.insert` and `PersistentHashSet.contains` are implemented by the `partial`
functions `PersistentHashMap.insertAux` and `PersistentHashMap.containsAux`, so they are opaque.
`insertResetReuse` keeps the variables it must not reset again in a `PersistentHashSet FVarId`.
-/

/-- The `partial` implementation of `PersistentHashSet` finds the inserted variable and keeps the
others. -/
axiom PersistentHashSet.contains_insert_fvarId (s : PersistentHashSet FVarId) (x y : FVarId) :
    (s.insert x).contains y = (y == x || s.contains y)

/-- The `partial` implementation of `PersistentHashSet` finds nothing in the empty set. -/
axiom PersistentHashSet.contains_empty_fvarId (y : FVarId) :
    (({} : PersistentHashSet FVarId).contains y) = false

end Lean.Compiler.LCNF
