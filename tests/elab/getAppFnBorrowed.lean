module
public import Lean.Expr

/-! Checking an application head should borrow it from the expression that keeps it alive. -/

open Lean

set_option trace.Compiler.explicitRc true in
/--
trace: [Compiler.explicitRc] size: 2
    def inspectHead @&e : UInt8 :=
      let _x.1 := Lean.Expr.getAppFnBorrowed e;
      let _x.2 := Lean.Expr.isMVar _x.1;
      return _x.2
[Compiler.explicitRc] size: 3
    def inspectHead._boxed e : tagged :=
      let res := inspectHead e;
      dec[ref] e;
      let r := box res;
      return r
-/
#guard_msgs in
@[noinline] public def inspectHead (e : @& Expr) : Bool :=
  e.getAppFn.isMVar

set_option trace.Compiler.explicitRc true in
/--
trace: [Compiler.explicitRc] size: 3
    def inspectTaggedHead @&e : UInt8 :=
      let _x.1 := Lean.Expr.consumeMDataBorrowed e;
      let _x.2 := Lean.Expr.getAppFnBorrowed _x.1;
      let _x.3 := Lean.Expr.isMVar _x.2;
      return _x.3
[Compiler.explicitRc] size: 3
    def inspectTaggedHead._boxed e : tagged :=
      let res := inspectTaggedHead e;
      dec[ref] e;
      let r := box res;
      return r
-/
#guard_msgs in
@[noinline] public def inspectTaggedHead (e : @& Expr) : Bool :=
  e.consumeMData.getAppFn.isMVar
