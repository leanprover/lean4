/-!
Tests that the compiler folds `Float` and `Float32` literals and their conversions into literal
values, and how those are printed in LCNF and IR.
-/

/--
trace: [Compiler.result] size: 14
    def lits x : Float :=
      let _x.1 := 2.500000;
      let _x.2 := Float.mul x _x.1;
      let _x.3 := 3.000000;
      let _x.4 := Float.add _x.2 _x.3;
      let _x.5 := 0.001000;
      let _x.6 := Float.sub _x.4 _x.5;
      let _x.7 := -0.000000;
      let _x.8 := Float.add _x.6 _x.7;
      let _x.9 := inf;
      let _x.10 := Float.add _x.8 _x.9;
      let _x.11 := NaN;
      let _x.12 := Float.add _x.10 _x.11;
      let _x.13 := 0.000000;
      let _x.14 := Float.add _x.12 _x.13;
      return _x.14
[Compiler.result] size: 4
    def lits._boxed x : obj :=
      let x.boxed := unbox x;
      dec[ref] x;
      let res := lits x.boxed;
      let r := box res;
      return r
-/
#guard_msgs in
set_option trace.Compiler.result true in
def lits (x : Float) : Float :=
  x * 2.5 + 3 - 1.0e-3 + (-0.0) + 1e309 + Float.ofBits 0x7FF0000000000001 + 5e-324

/--
trace: [Compiler.result] size: 8
    def lits32 x : Float32 :=
      let _x.1 := 2.500000;
      let _x.2 := Float32.mul x _x.1;
      let _x.3 := -7.000000;
      let _x.4 := Float32.add _x.2 _x.3;
      let _x.5 := inf;
      let _x.6 := Float32.add _x.4 _x.5;
      let _x.7 := 0.000000;
      let _x.8 := Float32.add _x.6 _x.7;
      return _x.8
[Compiler.result] size: 4
    def lits32._boxed x : obj :=
      let x.boxed := unbox x;
      dec[ref] x;
      let res := lits32 x.boxed;
      let r := box res;
      return r
-/
#guard_msgs in
set_option trace.Compiler.result true in
def lits32 (x : Float32) : Float32 :=
  x * 2.5 + (-7) + 1e39 + 1e-45

/--
trace: [Compiler.result] size: 2
    def bits._closed_0._boxed_const_1 : tobj :=
      let _x.1 := 4612811918334230528;
      let _x.2 := box _x.1;
      return _x.2
[Compiler.result] size: 2
    def bits._closed_0._boxed_const_2 : tobj :=
      let _x.1 := 1075838976;
      let _x.2 := box _x.1;
      return _x.2
[Compiler.result] size: 5
    def bits._closed_0 : obj :=
      let _x.1 := bits._closed_0._boxed_const_1;
      let _x.2 := bits._closed_0._boxed_const_2;
      inc[persistent] _x.2;
      inc[persistent] _x.1;
      let _x.3 := ctor_0[Prod.mk] _x.1 _x.2;
      return _x.3
[Compiler.result] size: 2
    def bits : obj :=
      let _x.1 := bits._closed_0;
      inc[persistent][ref] _x.1;
      return _x.1
-/
#guard_msgs in
set_option trace.Compiler.result true in
def bits : UInt64 × UInt32 :=
  ((2.5 : Float).toBits, (2.5 : Float32).toBits)

/--
trace: [Compiler.IR] [result]
    def irLits (x_1 : float) (x_2 : float32) : obj :=
      let x_3 : float := 0.100000;
      let x_4 : float := Float.add x_1 x_3;
      let x_5 : float32 := 0.100000;
      let x_6 : float32 := Float32.add x_2 x_5;
      let x_7 : tobj := box x_4;
      let x_8 : tobj := box x_6;
      let x_9 : obj := ctor_0[Prod.mk] x_7 x_8;
      ret x_9
    def irLits._boxed (x_1 : obj) (x_2 : obj) : obj :=
      let x_3 : float := unbox x_1;
      dec x_1;
      let x_4 : float32 := unbox x_2;
      dec x_2;
      let x_5 : obj := irLits x_3 x_4;
      ret x_5
-/
#guard_msgs in
set_option trace.compiler.ir.result true in
def irLits (x : Float) (y : Float32) : Float × Float32 :=
  (x + 0.1, y + 0.1)
