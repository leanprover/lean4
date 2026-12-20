module

/-! Preserve record reuse across joins without changing shared aliases (#15771). -/

public section

set_option compiler.check true
set_option compiler.postponeCompile false

structure S where
  a : Array Nat
  b : Array Nat
  n : Nat

@[noinline] def regrow (s : S) : S := { s with a := s.a.push 0 }
@[noinline] def step (s : S) : S := { s with n := s.n + 1 }

/--
trace: [Compiler.result] size: 39
    def insert s₀ x : obj :=
      jp _jp.1 _y.2 : obj :=
        let a.3 := oproj[0] _y.2;
        let b.4 := oproj[1] _y.2;
        let n.5 := oproj[2] _y.2;
        jp resetjp.6 _x.7 isShared.8 : obj :=
          inc x;
          let _x.9 := Array.push ◾ a.3 x;
          let _x.10 := Array.push ◾ b.4 x;
          let _x.11 := 1;
          let _x.12 := Nat.add n.5 _x.11;
          dec n.5;
          jp reusejp.13 _x.14 : obj :=
            return _x.14;
          cases isShared.8 : obj
          | Bool.false =>
            oset _x.7 [2] := _x.12;
            oset _x.7 [1] := _x.10;
            oset _x.7 [0] := _x.9;
            goto reusejp.13 _x.7
          | Bool.true =>
            let reuseFailAlloc.15 := ctor_0[S.mk] _x.9 _x.10 _x.12;
            goto reusejp.13 reuseFailAlloc.15;
        let isSharedCheck.16 := isShared _y.2;
        cases isSharedCheck.16 : obj
        | Bool.false =>
          goto resetjp.6 _y.2 isSharedCheck.16
        | Bool.true =>
          inc n.5;
          inc b.4;
          inc a.3;
          dec _y.2;
          goto resetjp.6 ◾ isSharedCheck.16;
      let s := step s₀;
      let a := oproj[0] s;
      let n := oproj[2] s;
      let _x.17 := Array.size ◾ a;
      let _x.18 := Nat.decLt n _x.17;
      cases _x.18 : obj
      | Bool.false =>
        let _x.19 := regrow s;
        goto _jp.1 _x.19
      | Bool.true =>
        goto _jp.1 s
-/
#guard_msgs in
set_option trace.Compiler.result true in
def insert (s₀ : S) (x : Nat) : S :=
  let s := step s₀
  let s' := if s.n < s.a.size then s else regrow s
  match s' with
  | ⟨a, b, n⟩ => ⟨a.push x, b.push x, n + 1⟩

@[noinline] def bump (s : S) : S := {s with n := s.n + 1}
@[noinline] def grow (s : S) : S := {s with a := s.a.push 0}

-- Both edges construct a record. Elide those temporary constructors.
def fresh (a b : Array Nat) (n x : Nat) : S :=
  let r : S := if n < a.size then ⟨a,b,n⟩ else ⟨b,a,n+1⟩
  match r with
  | ⟨u,v,k⟩ => ⟨u.push x, v.push x, k+1⟩

-- No compatible allocation in the continuation.
def scalar (s₀ : S) : Nat :=
  let s := bump s₀
  let r := if s.n < s.a.size then s else grow s
  match r with
  | ⟨u,v,k⟩ => u.size + 3*v.size + 5*k

-- The incoming record may be reusable only on the first edge.
def mixed (s₀ : S) (p q : Array Nat) (x : Nat) : S :=
  let s := bump s₀
  let r : S := if s.n < s.a.size then s else ⟨p,q,x⟩
  match r with
  | ⟨u,v,k⟩ => ⟨u.push x, v.push x, k+1⟩

private def equalS (t : S) (a b : Array Nat) (n : Nat) : Bool :=
  t.a == a && t.b == b && t.n == n

def main : IO Unit := do
  for n in *...9 do
    let a := #[1,2,3,4]
    let b := #[5]
    let p := #[6,7]
    let q := #[8,9,10]
    let s : S := ⟨a,b,n⟩
    let c := n+1 < 4
    let updated := insert s 11
    unless equalS updated ((if c then a else a.push 0).push 11) (b.push 11) (n+2) do
      throw <| IO.userError "incorrect record update"
    let f := fresh a b n 11
    let m := mixed s p q 11
    unless equalS f ((if n<4 then a else b).push 11)
        ((if n<4 then b else a).push 11) (n + (if n<4 then 1 else 2)) &&
        scalar s == (if c then 4 else 5) + 3 + 5*(n+1) &&
        equalS m ((if c then a else p).push 11)
          ((if c then b else q).push 11) (if c then n+2 else 12) &&
        equalS s a b n do throw <| IO.userError s!"bad update at n={n}"
  pure ()
