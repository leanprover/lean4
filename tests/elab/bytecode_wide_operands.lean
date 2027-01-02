import Lean

/-!
Most operands in bytecode have 8 bits, so a variable in a stack slot above 255 is copied before an
instruction can use it. `f n` has `n` unused variables in front of the ones that it uses, so its
stack slots are around this limit. It contains an instruction of each kind that treats operands
specially: calls, tail calls, conditional jumps, jumps that copy arguments, closures, constants and
constructors. The result must not depend on `n`. The other tests cover native calls with boxed
arguments, calls with very many arguments, large constructor indices, large reference count changes and large scalar fields.
-/

open Lean IR

def param (i : Nat) (ty : IRType := .tobject) : Param := { x := ⟨i⟩, borrow := false, ty }
def var (i : Nat) : Arg := .var ⟨i⟩
def info (i size : Nat) : CtorInfo := { name := `c, cidx := i, size, usize := 0, ssize := 0 }

/-- the constant `k := 1000000007 * 1000000009`, a literal for the constant pool -/
def k : Decl :=
  .fdecl `k #[] .tobject (.vdecl ⟨1⟩ .tobject (.lit (.num (1000000007 * 1000000009))) <|
    .ret (var 1)) { maxVar := 1, maxJp := 0 }

/-- `g x_1 … x_n := dec x_2; …; dec x_{n-1}; ret [x_1, x_n]`, as constructors with two fields -/
def g (n : Nat) : Decl :=
  .fdecl `g ((Array.range n).map fun i => param (i + 1)) .tobject
    ((n - 2).fold (init :=
      .vdecl ⟨n + 1⟩ .tagged (.ctor (info 0 0) #[]) <|
      .vdecl ⟨n + 2⟩ .object (.ctor (info 1 2) #[var n, var (n + 1)]) <|
      .vdecl ⟨n + 3⟩ .object (.ctor (info 1 2) #[var 1, var (n + 2)]) <| .ret (var (n + 3)))
      fun i _ b => .dec ⟨i + 2⟩ 1 true false b)
    { maxVar := n + 3, maxJp := 0 }

/--
```
f x_1 x_2 :=            -- x_1 : Bool, x_2 : Nat
  (n variables);
  j_0 a b := inc[m-2] a; let p := pap g a … a; let q := p b; ret q;
  let c := k; let s := x_2 + c; inc[m-1] s; let l := g x_2 s … s; let t := l.0; dec l;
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
        (.inc ⟨v 0⟩ (m - 2) true false <|
         .vdecl ⟨v 2⟩ .object (.pap `g ((Array.range (m - 1)).map fun _ => var (v 0)) .anonymous) <|
         .vdecl ⟨v 3⟩ .tobject (.ap ⟨v 2⟩ #[var (v 1)]) <| .ret (var (v 3))) <|
      .vdecl ⟨v 4⟩ .tobject (.fap `k #[] .anonymous) <|
      .vdecl ⟨v 5⟩ .tobject (.fap ``Nat.add #[var 2, var (v 4)] .anonymous) <|
      .inc ⟨v 5⟩ (m - 1) true false <|
      .vdecl ⟨v 6⟩ .tobject (.fap `g ((Array.range m).map fun i =>
        if i == 0 then var 2 else var (v 5)) .anonymous) <|
      .vdecl ⟨v 7⟩ .tobject (.proj 0 ⟨v 6⟩) <|
      .dec ⟨v 6⟩ 1 true false <|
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

/-- `n` unused variables, starting with `x_2`, and then `b` -/
def unused (n : Nat) (b : FnBody) : FnBody :=
  n.fold (init := b) fun i _ b => .vdecl ⟨i + 2⟩ .tagged (.lit (.num 1)) b

/--
`f x := (n variables); let y := unbox x; Std.Net.IPv6Addr.ofParts y 3 … 3`, a native call with boxed
arguments
-/
def boxed (n : Nat) : Decl :=
  .fdecl `f #[param 1] .object
    (unused n <| .vdecl ⟨n + 2⟩ .uint16 (.lit (.num 3)) <|
     .vdecl ⟨n + 3⟩ .uint16 (.unbox ⟨1⟩) <|
     .vdecl ⟨n + 4⟩ .object (.fap ``Std.Net.IPv6Addr.ofParts
       (#[var (n + 3)] ++ Array.replicate 7 (var (n + 2))) .anonymous) <| .ret (var (n + 4)))
    { maxVar := n + 4, maxJp := 0 }

/--
`f x := (n variables); let y := unbox x; dec x; let z := y + y; let b := z == 14; box b`, where the
operations have their own instructions
-/
def scalars (n : Nat) : Decl :=
  .fdecl `f #[param 1] .tobject
    (unused n <| .vdecl ⟨n + 2⟩ .uint64 (.unbox ⟨1⟩) <| .dec ⟨1⟩ 1 true false <|
     .vdecl ⟨n + 3⟩ .uint64 (.fap ``UInt64.add #[var (n + 2), var (n + 2)] .anonymous) <|
     .vdecl ⟨n + 4⟩ .uint64 (.lit (.num 14)) <|
     .vdecl ⟨n + 5⟩ .uint8 (.fap ``UInt64.decEq #[var (n + 3), var (n + 4)] .anonymous) <|
     .vdecl ⟨n + 6⟩ .tagged (.box .uint8 ⟨n + 5⟩) <| .ret (var (n + 6)))
    { maxVar := n + 6, maxJp := 0 }

/-- `f x := (inc x m times); (dec x m times); ret x` -/
def counts (m : Nat) : Decl :=
  .fdecl `f #[param 1] .tobject
    (.inc ⟨1⟩ m true false <| .dec ⟨1⟩ m true false <| .ret (var 1)) { maxVar := 1, maxJp := 0 }

/-- info: wrong: [] -/
#guard_msgs in
run_meta
  let eval (α : Type) (d : Decl) : CoreM α := do
    ofExcept <| unsafe (declMapExt.addEntry (← getEnv) d).evalConst α {} `f
  let mut wrong := #[]
  for n in [0, 1000] ++ (List.range 30).map (235 + ·) do
    let f ← eval (UInt16 → Std.Net.IPv6Addr) (boxed n)
    unless f 7 == .ofParts 7 3 3 3 3 3 3 3 do wrong := wrong.push (n, 0)
    let f ← eval (UInt64 → Bool) (scalars n)
    unless f 7 && !f 3 do wrong := wrong.push (n, 1)
  for m in [2, 254, 255, 256, 509, 510, 511, 65536] do
    let f ← eval (List Nat → List Nat) (counts m)
    unless f [m] == [m] do wrong := wrong.push (m, 2)
  logInfo m!"wrong: {wrong.toList}"

/--
`f x := let y := g x … x; case y of c_t → 7; default → 9`, where `g` has `n` parameters and returns
the constructor `c_i`. The call uses `n` stack slots for copies of `x`.
-/
def testCtor (n i t : Nat) : List Decl :=
  let num (x v : Nat) : FnBody := .vdecl ⟨x⟩ .tagged (.lit (.num v)) (.ret (var x))
  [.fdecl `g ((Array.range n).map fun i => param (i + 1)) .tagged
    (.vdecl ⟨n + 1⟩ .tagged (.ctor (info i 0) #[]) (.ret (var (n + 1))))
    { maxVar := n + 1, maxJp := 0 },
   .fdecl `f #[param 1] .tagged
    (.vdecl ⟨2⟩ .tagged (.fap `g (.replicate n (var 1)) .anonymous) <|
     .case `E ⟨2⟩ .tagged #[.ctor (info t 0) (num 3 7), .default (num 4 9)])
    { maxVar := 4, maxJp := 0 }]

/-- info: wrong: [] -/
#guard_msgs in
run_meta
  let mut wrong := #[]
  for n in [1, 253, 254, 300] do
    for t in [1, 255, 256, 2 ^ 31 - 1, 2 ^ 31] do
      for i in [0, t] do
        let env := (testCtor n i t).foldl (declMapExt.addEntry ·) (← getEnv)
        let f ← ofExcept <| unsafe env.evalConst (Nat → Nat) {} `f
        unless f 0 == if i == t then 7 else 9 do wrong := wrong.push (n, i, t)
  logInfo m!"wrong: {wrong.toList}"

/-! Types with 300 constructors. The first type is an enumeration, and the second one is not. -/

open Elab Command in
run_cmd
  for (type, field) in [("E", ""), ("O", " (n : Nat)")] do
    let ctors := (List.range 300).map fun i => s!" | c{i}" ++ if i == 0 then field else ""
    let alts := (List.range 299).map fun i =>
      s!" | .c{i}{if i == 0 && field != "" then " n" else ""} => {i + 7}"
    for cmd in [s!"inductive {type} where{String.join ctors}",
        s!"def {type}.f : {type} → Nat{String.join alts} | _ => 5"] do
      elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command cmd)

#guard [E.c0, .c1, .c254, .c255, .c256, .c257, .c298, .c299].map E.f
  == [7, 8, 261, 262, 263, 264, 305, 5]
#guard [O.c0 3, .c1, .c5, .c254, .c255, .c256, .c257, .c298, .c299].map O.f
  == [7, 8, 12, 261, 262, 263, 264, 305, 5]

/-! A constructor object with 320 bytes of scalars. -/

structure Scalars where
  a : Vector UInt64 0 := #v[]
  (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : UInt64)
  (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : UInt64)

def scalarFields (x : UInt64) : UInt64 :=
  let s : Scalars := ⟨#v[], x, 1, 2, 3, 4, 5, 6, 7, 8, 9, x, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    x, 1, 2, 3, 4, 5, 6, 7, 8, 9, x, 1, 2, 3, 4, 5, 6, 7, 8, x + 9⟩
  let t := id' { s with w8 := x }
  t.x0 + 10 * t.w9 + 100 * t.w8
where @[noinline] id' (s : Scalars) : Scalars := s

#guard scalarFields 1 == 201

/-! A call and a partial application of a missing function need space on the value stack for all arguments. -/
run_meta
  for (n, tooLarge) in [(0, false), (1, false), (300, false), (800000, false), (2000000, true)] do
    for pap in [false, true] do
      if n == 0 && !pap then continue -- a constant
      let args := Array.replicate n (var 1)
      let e := if pap then .pap `missing args .anonymous else .fap `missing args .anonymous
      let d : Decl := .fdecl `callMissing #[param 1 .tagged] .tobject
        (.vdecl ⟨2⟩ .tobject e <| .ret (var 2)) { maxVar := 2, maxJp := 0 }
      let env := declMapExt.addEntry (← getEnv) d
      let call : Decl := .fdecl `start #[] .tobject
        (.vdecl ⟨1⟩ .tagged (.lit (.num 7)) <|
         .vdecl ⟨2⟩ .tobject (.fap `callMissing #[var 1] .anonymous) <| .ret (var 2))
        { maxVar := 2, maxJp := 0 }
      match unsafe (declMapExt.addEntry env call).evalConst Nat {} `start with
      | .ok _ => throwError "no error for {n} arguments"
      | .error e =>
        unless (e.splitOn (if tooLarge then "too large" else "unknown declaration 'missing'")).length == 2 do
          throwError "{n} arguments: {e}"
