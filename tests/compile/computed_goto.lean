/-!
Checks `@[computed_goto]`: a tagged function dispatches each exhaustive `match` on an enumeration
through a table of label addresses for GCC and clang, with the ordinary `switch` for other C
compilers. Other `match`es and untagged functions keep the `switch`.
-/

inductive Instr where
  | inc | dbl | neg | swap | halt

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | tri (a b c : Nat)

/-- An interpreter loop: the tail call becomes `goto _start`. -/
@[computed_goto]
partial def exec (code : Array Instr) (pc acc tmp : Nat) : Nat :=
  match code[pc]?.getD .halt with
  | .inc => exec code (pc + 1) (acc + 1) tmp
  | .dbl => exec code (pc + 1) (acc * 2) tmp
  | .neg => exec code (pc + 1) (100 - acc) tmp
  | .swap => exec code (pc + 1) tmp acc
  | .halt => acc

/-- Nested and repeated `match`es on enumerations, next to a `match` on a type with fields and a
`match` with a wildcard. -/
@[computed_goto, noinline]
def classify (a b : Instr) (s : Shape) : Nat :=
  let x := match a with
    | .inc => match b with
      | .inc => 1 | .dbl => 2 | .neg => 3 | .swap => 4 | .halt => 5
    | .dbl => 10
    | .neg => 20
    | .swap => 30
    | .halt => match b with
      | .inc => 6 | .dbl => 7 | .neg => 8 | .swap => 9 | .halt => 0
  let y := match s with
    | .circle r => r
    | .rect w h => w * h
    | .tri a b c => a + b + c
  let z := match b with
    | .inc => 100
    | .dbl => 200
    | _ => 300
  x + y + z

@[noinline]
def plain (a : Instr) : Nat :=
  match a with
  | .inc => 1 | .dbl => 2 | .neg => 3 | .swap => 4 | .halt => 5

def all : List Instr := [.inc, .dbl, .neg, .swap, .halt]

def main : IO Unit := do
  IO.println (exec #[.inc, .inc, .dbl, .swap, .inc, .swap, .neg, .halt, .inc] 0 0 0)
  IO.println (all.flatMap fun a => all.map fun b => classify a b (.rect 2 3))
  IO.println (all.map fun a => classify a .halt (.tri 1 2 3) + classify a .dbl (.circle 4))
  IO.println (all.map plain)
