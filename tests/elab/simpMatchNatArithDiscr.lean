/-!
Regression tests for #17244. The simplifier must try equations whose literal patterns
unify with `Nat` arithmetic, including offsets and arithmetic nested in constructors.
-/

def f : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 2
  | _, _ => 0

example : f 0 (0 + 1) = 2 := by simp only [f]
example : f 0 (6 % 5) = 2 := by simp only [f]
example : f 0 (3 - 2) = 2 := by simp only [f]
example : f 0 (1 * 1) = 2 := by simp only [f]
example : f 0 (3 / 2) = 2 := by simp only [f]
example : f 0 (Nat.add 0 1) = 2 := by simp only [f]
example : f 0 ((0 + 1) % 5) = 2 := by simp only [f]
example : f (0 * 5) (2 ^ 0) = 2 := by simp only [f]
example : f 0 (7 - 2 * 3) = 2 := by simp only [f]
-- No alternative other than the catch-all has the pattern `2`.
example : f 0 (1 + 1) = 0 := by simp only [f]

def fo : Option Nat → Nat
  | some 0 => 1
  | some 1 => 2
  | _ => 0

example : fo (some (0 + 1)) = 2 := by simp only [fo]

def fl : List Nat → Nat
  | [] => 1
  | [1] => 2
  | _ => 0

example : fl [0 + 1] = 2 := by simp only [fl]

def fb : BitVec 8 → Nat
  | 0#8 => 1
  | 1#8 => 2
  | _ => 0

example : fb (BitVec.ofNat 8 (0 + 1)) = 2 := by simp only [fb]

/-!
The arithmetic can occur under a reducible definition or a projection, and inside a value of
another type.
-/

def f2 : Nat → Nat
  | 2 => 1
  | _ => 0

abbrev mkSome (x : Nat) := some x

example : f2 (Nat.succ (0 + 1)) = 1 := by simp only [f2]
example : f 0 (Nat.succ (0 + 0)) = 2 := by simp only [f]
example : f 0 (nat_lit 0 + nat_lit 1) = 2 := by simp only [f]
example : f 0 ((0, 0 + 1).2) = 2 := by simp only [f]
example : fo (mkSome (0 + 1)) = 2 := by simp only [fo]
example : fb (BitVec.ofNat (4 + 4) 1) = 2 := by simp only [fb]

abbrev one := 0 + 1
abbrev uno := 1
abbrev addOne (x : Nat) := x + 1
abbrev pick (_ : Nat) := 0

example : f 0 one = 2 := by simp only [f]
example : fo (some one) = 2 := by simp only [fo]
example : f2 (one + 1) = 1 := by simp only [f2]
example : f2 (uno + 1) = 1 := by simp only [f2]
example : f2 (addOne 1) = 1 := by simp only [f2]
example : f2 (addOne uno) = 1 := by simp only [f2]
example : f2 (addOne (addOne (pick 7))) = 1 := by simp only [f2]
example (x : Nat) : f 0 (pick x + 1) = 2 := by simp only [f]

abbrev addInst : HAdd Nat Nat Nat := inferInstance

example (x : Nat) : f 0 (@HAdd.hAdd _ _ _ addInst (pick x) 1) = 2 := by simp only [f]
example : f 0 (@OfNat.ofNat Nat (0 + 1) (instOfNatNat (0 + 1))) = 2 := by simp only [f]
example (x : Nat) : f 0 (OfNat.ofNat (pick x + 1) + 0) = 2 := by simp only [f]

-- Reducing the base discards the metavariable without assigning it.
example : ∃ x : Nat, f 0 (pick x + 1) = 2 := by
  refine ⟨?_, ?_⟩
  case refine_2 => simp only [f]
  exact 0

-- Unfolding can expose primitive operations on raw literals.
abbrev gcdOne := Nat.gcd (nat_lit 1) (nat_lit 2)

example : f 0 gcdOne = 2 := by simp only [f]
example : f2 (gcdOne + 1) = 1 := by simp only [f2]

-- The arithmetic can be closed even when a type argument contains a variable.
abbrev Dom (_ : Nat) := Nat

example (x : Nat) : f 0 (@HMul.hMul (Dom x) Nat Nat _ 1 1) = 2 := by simp only [f]

/-! The numeral index can contain arithmetic at other types. -/

def fi : Int → Nat
  | 1 => 2
  | -1 => 3
  | _ => 0

example : fi (OfNat.ofNat (0 + 1)) = 2 := by simp only [fi]
example : fi (-(OfNat.ofNat one)) = 3 := by simp only [fi]

def ff : Fin 5 → Nat
  | 1 => 2
  | _ => 0

example (x : Nat) : ff (OfNat.ofNat (pick x + 1)) = 2 := by simp only [ff]

def fc : Char → Nat
  | 'a' => 1
  | _ => 0

example : fc (Char.ofNat (96 + 1)) = 1 := by simp only [fc]

inductive T where
  | a | b

abbrev ta := T.a

def ft : T → Nat → Nat
  | .a, 1 => 2
  | _, _ => 0

example : ft ta (0 + 1) = 2 := by simp only [ft]

/-! The arithmetic is evaluated in a constructor application with free variables. -/

example (x : Nat) : fl (x :: []) = fl [x] := by simp only [fl]

def fl2 : List Nat → Nat
  | [_, 1] => 2
  | _ => 0

example (x : Nat) : fl2 [x, 0 + 1] = 2 := by simp only [fl2]

/-!
The discriminant of the `match` becomes closed only after `simp` unfolds `step` at a literal.
-/

def g (a : Nat → Nat) : Nat → Nat
  | 0 => a 0
  | 1 => a 1 + a 2
  | 2 => a 3
  | _ => 0

def step (a : Nat → Nat) (x : Nat) : Nat := g a ((x + 1) % 5)

example (a : Nat → Nat) : step a 0 = a 1 + a 2 := by
  simp only [step, g]

/-! The first discriminant rules out every alternative. Evaluating the second would warn. -/

def blocked : Bool → Nat → Nat
  | true, 0 => 1
  | true, _ => 2
  | false, _ => 3

#guard_msgs in
example (b : Bool) : blocked b (2 ^ 257) = blocked b (2 ^ 257) := by
  simp only [blocked.eq_def]

/-! An ignored argument can occur before or between the other patterns. -/

def skipFirst : Nat → Bool → Nat
  | _, true => 1
  | _, false => 2

#guard_msgs in
example (b : Bool) : skipFirst (2 ^ 257) b = skipFirst (2 ^ 257) b := by
  simp only [skipFirst.eq_def]

def skipMiddle : Bool → Nat → Bool → Nat
  | true, _, true => 1
  | true, _, false => 2
  | false, 0, _ => 3
  | false, _, _ => 4

#guard_msgs in
example (b : Bool) : skipMiddle true (2 ^ 257) b = skipMiddle true (2 ^ 257) b := by
  simp only [skipMiddle.eq_def]

/-! The second discriminant rules out the alternative that tests the first one. -/

def mixed : Nat → Bool → Nat
  | 0, true => 1
  | _, true => 2
  | _, false => 3

#guard_msgs in
example (b : Bool) : mixed (2 ^ 257) b = mixed (2 ^ 257) b := by
  simp only [mixed.eq_def]

abbrev hugeShift := Nat.shiftLeft (nat_lit 1) (nat_lit 65537)

#guard_msgs in
example (b : Bool) : mixed hugeShift b = mixed hugeShift b := by
  simp only [mixed.eq_def]

/-! Unfolding `twice` produces a shared expression with exponentially many paths. -/

def twice (x : Nat) := x + x
def times32 (x : Nat) := twice (twice (twice (twice (twice x))))
def shared := times32 (times32 (times32 (times32 (times32 1))))

example (b : Bool) : mixed shared b = mixed shared b := by
  simp only [shared, times32, twice, mixed.eq_def]

example (x : Nat) (b : Bool) : mixed (x + shared) b = mixed (x + shared) b := by
  simp only [shared, times32, twice, mixed.eq_def]
