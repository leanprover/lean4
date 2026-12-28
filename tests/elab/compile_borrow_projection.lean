module

/-! Check that nested projections borrow the intermediate object until the last read. -/

public structure Inner where
  x : Nat
  y : Nat

public structure Outer where
  a : Inner
  y : Nat

@[noinline] public def make (n : Nat) : Outer := ⟨⟨n, n + 1⟩, n⟩
@[noinline] public def makePair (n : Nat) : UInt64 × Nat := (n.toUInt64, n)

/--
trace: [Compiler.coalesceRc] size: 5
    def first n : tobj :=
      let _x.1 := make n;
      let a := oproj[0] _x.1;
      let x := oproj[0] a;
      inc x;
      dec[ref] _x.1;
      return x
-/
#guard_msgs in
set_option trace.Compiler.coalesceRc true in
public def first (n : Nat) := (make n).a.x

/--
trace: [Compiler.coalesceRc] size: 4
    def unboxed n : UInt64 :=
      let _x.1 := makePair n;
      let fst := oproj[0] _x.1;
      let _x.2 := unbox fst;
      dec[ref] _x.1;
      return _x.2
[Compiler.coalesceRc] size: 2
    def unboxed._boxed n : tobj :=
      let res := unboxed n;
      let r := box res;
      return r
-/
#guard_msgs in
set_option trace.Compiler.coalesceRc true in
public def unboxed (n : Nat) := (makePair n).1
