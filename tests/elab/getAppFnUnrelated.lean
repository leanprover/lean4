module

/-! Do not borrow the result of an unrelated `Lean.Expr.getAppFn` when `Lean.Expr` is absent. -/

namespace Lean.Expr

@[noinline] public def getAppFn (a : @& Array Nat) := a.size

end Lean.Expr

@[noinline] public def isEmpty (a : @& Array Nat) := Lean.Expr.getAppFn a == 0

#guard !isEmpty #[3]
