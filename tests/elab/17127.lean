/-!
Regression test for #17127: in the LCNF specialization cache key, a default alternative of a
`cases` must not collide with a constructor alternative.
-/

inductive T (n : Nat) where
  | a : T n
  | b : T n
  | c : T n

def Val (b : Bool) : Type :=
  match b with
  | true => Nat
  | false => T 42

@[specialize, noinline]
def S {α : Type} (f : T 42 → α) (x : T 42) : α :=
  f x

@[noinline]
def run2 (b : Bool) (hb : b = false) (g : Nat → Val b) : Val b :=
  let tc : T 42 := T.c
  let v : Val b := hb ▸ tc
  S (fun x => match x with
    | T.a => g 1
    | T.b => g 2
    | _ => v) T.c

@[noinline]
def run1 (b : Bool) (hb : b = true) (g : Nat → Val b) : Val b :=
  let c42 : Nat := 42
  let v : Val b := hb ▸ c42
  S (fun x => match x with
    | T.a => g 1
    | T.b => g 2
    | T.c => v) T.c

def ans : Nat := run1 true rfl (fun n => n)

theorem ans_eq : ans = 42 := rfl

/-- info: 42 -/
#guard_msgs in
#eval ans
