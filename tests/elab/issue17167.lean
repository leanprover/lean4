/-!
Regression test for #17167: refuting a discriminant of an inductive family whose constructor
indices are numerals at a parameter-dependent type, such as `(0 : Fin (n + 1))`, used to panic
with `loose bvar in expression` and fail with `unknown goal`.
-/

inductive Step (n : Nat) : Fin (n + 1) → Fin (n + 1) → Prop
  | reset (i : Fin (n + 1)) : Step n i 0

example : ¬ Step 2 0 1 := nofun

example (h : Step 2 0 1) : False := nomatch h

def target : (i j : Fin 3) → Step 2 i j → Nat
  | _, 0, .reset _ => 0
