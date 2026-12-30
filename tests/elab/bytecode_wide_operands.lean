import Lean

/-!
An operand in bytecode has 8 bits, or 32 bits after the opcode `wide`. `f n` has `n` unused variables
in front of the ones that it uses, so its operands are around the limit of 8 bits. It contains an
instruction of each kind that treats operands specially: calls, tail calls, conditional jumps, jumps
that copy arguments, closures, constants and constructors. The result must not depend on `n`.
-/

open Lean IR

def param (i : Nat) (ty : IRType := .tobject) : Param := { x := ⟨i⟩, borrow := false, ty }
def var (i : Nat) : Arg := .var ⟨i⟩
def info (i size : Nat) : CtorInfo := { name := `c, cidx := i, size, usize := 0, ssize := 0 }

/-- the constant `k := 1000000007 * 1000000009`, a literal for the constant pool -/
def k : Decl :=
  .fdecl `k #[] .tobject (.vdecl ⟨1⟩ .tobject (.lit (.num (1000000007 * 1000000009))) <|
    .ret (var 1)) { maxVar := 1, maxJp := 0 }

/-- `g x_1 … x_n := ret [x_1, x_n]`, as constructors with two fields -/
def g (n : Nat) : Decl :=
  .fdecl `g ((Array.range n).map fun i => param (i + 1)) .tobject
    (.vdecl ⟨n + 1⟩ .tagged (.ctor (info 0 0) #[]) <|
     .vdecl ⟨n + 2⟩ .object (.ctor (info 1 2) #[var n, var (n + 1)]) <|
     .vdecl ⟨n + 3⟩ .object (.ctor (info 1 2) #[var 1, var (n + 2)]) <| .ret (var (n + 3)))
    { maxVar := n + 3, maxJp := 0 }

/--
```
f x_1 x_2 :=            -- x_1 : Bool, x_2 : Nat
  (n variables);
  j_0 a b := let p := pap g a; let q := p b; ret q;
  let c := k; let s := x_2 + c; let l := g x_2 s; let t := l.0;
  case x_1 of
  | false => jmp j_0 s t
  | true => g s … t     -- a tail call with m arguments
```
-/
def f (n m : Nat) : Decl :=
  let v (i : Nat) := n + 3 + i
  .fdecl `f #[param 1 .tagged, param 2 .tagged] .tobject
    (n.fold (init :=
      .jdecl ⟨0⟩ #[param (v 0), param (v 1)]
        (.vdecl ⟨v 2⟩ .object (.pap `g ((Array.range (m - 1)).map fun _ => var (v 0)) .anonymous) <|
         .vdecl ⟨v 3⟩ .tobject (.ap ⟨v 2⟩ #[var (v 1)]) <| .ret (var (v 3))) <|
      .vdecl ⟨v 4⟩ .tobject (.fap `k #[] .anonymous) <|
      .vdecl ⟨v 5⟩ .tobject (.fap ``Nat.add #[var 2, var (v 4)] .anonymous) <|
      .inc ⟨v 5⟩ m true false <|
      .vdecl ⟨v 6⟩ .tobject (.fap `g ((Array.range m).map fun i =>
        if i == 0 then var 2 else var (v 5)) .anonymous) <|
      .vdecl ⟨v 7⟩ .tobject (.proj 0 ⟨v 6⟩) <|
      .case `Bool ⟨1⟩ .tagged #[
        .ctor (info 0 0) (.jmp ⟨0⟩ #[var (v 5), var (v 7)]),
        .ctor (info 1 0) (.vdecl ⟨v 8⟩ .tobject (.fap `g ((Array.range m).map fun i =>
          if i == 0 then var (v 5) else var (v 7)) .anonymous) <| .ret (var (v 8)))])
      fun i _ b => .vdecl ⟨i + 3⟩ .tagged (.lit (.num 1)) b)
    { maxVar := n + 12, maxJp := 0 }

/-- info: wrong: [] -/
#guard_msgs in
run_meta
  let c := 1000000007 * 1000000009
  let mut wrong := #[]
  for m in [2, 3, 8, 9] do
    for n in [0, 1000] ++ (List.range 30).map (235 + ·) do
      let env := [k, g m, f n m].foldl (declMapExt.addEntry ·) (← getEnv)
      let f ← ofExcept <| unsafe env.evalConst (Bool → Nat → List Nat) {} `f
      unless f false 5 == [c + 5, 5] && f true 5 == [c + 5, 5] do wrong := wrong.push (n, m)
  logInfo m!"wrong: {wrong.toList}"

/--
```
f x_1 := let x_2 := reset x_1; let x_3 := 7; let x_4 := reuse x_2 in ctor_1 x_3 x_3; ret x_4
```
-/
def reuse (tag : Nat) (update : Bool) : Decl :=
  .fdecl `f #[param 1 .object] .object
    (.vdecl ⟨2⟩ .tobject (.reset 2 ⟨1⟩) <| .vdecl ⟨3⟩ .tagged (.lit (.num 7)) <|
     .vdecl ⟨4⟩ .object (.reuse ⟨2⟩ (info tag 2) update #[var 3, var 3]) <| .ret (var 4))
    { maxVar := 4, maxJp := 0 }

inductive T where
  | a (x y : Nat) | b (x y : Nat)
  deriving Repr

/-- info: T.b 7 7 T.b 7 7 T.a 7 7 -/
#guard_msgs in
run_meta
  let apply (d : Decl) (t : Nat → T) : CoreM T := do
    let env := declMapExt.addEntry (← getEnv) d
    let f ← ofExcept <| unsafe env.evalConst (T → T) {} `f
    return f (t (← IO.monoMsNow))
  let r1 ← apply (reuse 1 true) fun n => .a n n
  let r2 ← apply (reuse 1 false) fun n => .b n n
  let r3 ← apply (reuse 0 true) fun n => .b n n
  logInfo m!"{repr r1} {repr r2} {repr r3}"
