/-!
Regression test for float literals in a hot loop.
-/

/--
trace: [Compiler.result] size: 12
    def loop x.1 x.2 : Float :=
      let zero := 0;
      let isZero := Nat.decEq x.1 zero;
      cases isZero : Float
      | Bool.true =>
        dec x.1;
        return x.2
      | Bool.false =>
        let one := 1;
        let n.3 := Nat.sub x.1 one;
        dec x.1;
        let _x.4 := 42.370000;
        let _x.5 := Float.add x.2 _x.4;
        let _x.6 := loop n.3 _x.5;
        return _x.6
[Compiler.result] size: 4
    def loop._boxed x.1 x.2 : obj :=
      let x.37.boxed := unbox x.2;
      dec[ref] x.2;
      let res := loop x.1 x.37.boxed;
      let r := box res;
      return r
-/
#guard_msgs in
set_option trace.Compiler.result true in
def loop : Nat → Float → Float
   | 0, acc => acc
   | n + 1, acc => loop n (acc + 42.37)
