/-!
Regression test for #16926: constructors whose fields are all proofs are erased at runtime, so the
computed field implementation must treat them as scalar constructors, consistently with the IR type
of the inductive.
-/

inductive Tri (a b : Nat) where
  | lt (h : a < b)
  | eq (h : a = b)
  | gt (h : b < a)
with
  @[computed_field] sign : (a b : Nat) → Tri a b → Nat
    | _, _, .lt _ => 1
    | _, _, .eq _ => 0
    | _, _, .gt _ => 2

def tri (a b : Nat) : Tri a b :=
  if h : a < b then .lt h
  else if e : a = b then .eq e
  else .gt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) fun e' => e e'.symm)

def isGt {a b : Nat} : Tri a b → Bool
  | .lt _ => false
  | .eq _ => false
  | .gt _ => true

def gtCheck (a b : Nat) : Bool := isGt (tri a b)

#guard gtCheck 1 0
#guard !gtCheck 0 1
#guard (tri 0 1).sign == 1
#guard (tri 1 1).sign == 0
#guard (tri 1 0).sign == 2

inductive TriInline (a b : Nat) where
  | lt (h : a < b)
  | eq (h : a = b)
  | gt (h : b < a)
with
  @[computed_field, inline] sign : (a b : Nat) → TriInline a b → Nat
    | _, _, .lt _ => 1
    | _, _, .eq _ => 0
    | _, _, .gt _ => 2

def triInline (a b : Nat) : TriInline a b :=
  if h : a < b then .lt h
  else if e : a = b then .eq e
  else .gt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) fun e' => e e'.symm)

#guard (triInline 0 1).sign == 1
#guard (triInline 1 1).sign == 0
#guard (triInline 1 0).sign == 2
#guard match triInline 1 0 with | .gt _ => true | _ => false

inductive TriAlways (a b : Nat) where
  | lt (h : a < b)
  | eq (h : a = b)
  | gt (h : b < a)
with
  @[computed_field, always_inline] sign : (a b : Nat) → TriAlways a b → Nat
    | _, _, .lt _ => 1
    | _, _, .eq _ => 0
    | _, _, .gt _ => 2

def triAlways (a b : Nat) : TriAlways a b :=
  if h : a < b then .lt h
  else if e : a = b then .eq e
  else .gt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) fun e' => e e'.symm)

#guard (triAlways 0 1).sign == 1
#guard (triAlways 1 1).sign == 0
#guard (triAlways 1 0).sign == 2
#guard match triAlways 1 0 with | .gt _ => true | _ => false

/-! Proof-only and data-carrying constructors mixed. -/

inductive Mixed (n : Nat) where
  | pos (h : 0 < n)
  | zero (h : n = 0)
  | val (x : Nat)
with
  @[computed_field] code : (n : Nat) → Mixed n → Nat
    | _, .pos _ => 1
    | _, .zero _ => 2
    | _, .val x => x + 10

def mixed (n : Nat) (b : Bool) : Mixed n :=
  if b then .val n
  else if h : n = 0 then .zero h else .pos (Nat.pos_of_ne_zero h)

#guard (mixed 3 false).code == 1
#guard (mixed 0 false).code == 2
#guard (mixed 5 true).code == 15
#guard match mixed 3 false with | .pos _ => true | _ => false

/-!
A field whose type lives in `Sort u` is relevant for the generic declaration, even when instantiated
with a proposition.
-/

universe u

inductive Poly (α : Sort u) where
  | a (x : α)
  | b (x : α)
with
  @[computed_field] k : (α : Sort u) → Poly α → Nat
    | _, .a _ => 1
    | _, .b _ => 2

def isB {α : Sort u} : Poly α → Bool
  | .a _ => false
  | .b _ => true

def useProp (n : Nat) : Bool × Nat :=
  let f : Poly (0 < n + 1) := if n == 3 then .b (Nat.succ_pos n) else .a (Nat.succ_pos n)
  (isB f, f.k)

#guard useProp 3 == (true, 2)
#guard useProp 4 == (false, 1)
#guard (Poly.b 5).k == 2
#guard isB (Poly.b 5)
