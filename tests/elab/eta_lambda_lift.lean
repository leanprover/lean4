import Lean.Expr

/-!
This test asserts that the compiler will eta contract trivial lambdas instead of lambda lifting
them.
-/

@[noinline] def hasMVarForTest (e : Lean.Expr) : Bool := e.hasMVar

/--
trace: [Compiler.lambdaLifting] size: 2
    def test e : Option Lean.Expr :=
      let _f.1 := hasMVarForTest;
      let _x.2 := Lean.Expr.findImpl? _f.1 e;
      return _x.2
-/
#guard_msgs in
set_option trace.Compiler.lambdaLifting true in
def test (e : Lean.Expr) := e.find? (fun e => hasMVarForTest e)
