/-! Examples of typical uses of raw terms `raw⟦ … ⟧`. -/

-- 1. Overloaded operations: bind each operation once, use it many times.
def poly1 : Rat → Rat → Rat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (@instHAdd.{0} @Rat @Rat.instAdd));
  raw_let $mul := (@HMul.hMul.{0,0,0} @Rat @Rat @Rat (@instHMul.{0} @Rat @Rat.instMul));
  fun (x y : @Rat) => ($add ($mul x x) ($add ($mul x y) ($mul y y))) ⟧

-- 2. The same, letting typeclass resolution find the instances (once per meta-let).
def poly2 : Rat → Rat → Rat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (?[] : (@HAdd.{0,0,0} @Rat @Rat @Rat)));
  raw_let $mul := (@HMul.hMul.{0,0,0} @Rat @Rat @Rat (?[] : (@HMul.{0,0,0} @Rat @Rat @Rat)));
  fun (x y : @Rat) => ($add ($mul x x) ($add ($mul x y) ($mul y y))) ⟧

example : poly1 = poly2 := rfl

-- 3. Numerals: a meta-let with a literal parameter, applied to raw literals.
def poly3 : Rat → Rat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (?[] : (@HAdd.{0,0,0} @Rat @Rat @Rat)));
  raw_let $mul := (@HMul.hMul.{0,0,0} @Rat @Rat @Rat (?[] : (@HMul.{0,0,0} @Rat @Rat @Rat)));
  raw_let $q := fun n : @Nat => (@OfNat.ofNat.{0} @Rat n (@Rat.instOfNat n));
  fun x : @Rat => ($add ($mul ($q 3) x) ($q 42)) ⟧

example : poly3 = fun x => 3 * x + 42 := rfl

-- 4. Pattern matching: `cases` (all constructors) and `if_let` (one constructor + else).
def pred' : Nat → Nat := raw⟦ fun n : @Nat => cases.{1} n : @Nat motive (fun _ : @Nat => @Nat) { zero => 0 | succ m => m } ⟧

def headOr (d : Nat) : List Nat → Nat := raw⟦ fun l : (@List.{0} @Nat) =>
  if_let.{1} cons x _ := l : (@List.{0} @Nat) motive (fun _ : (@List.{0} @Nat) => @Nat) then x else d ⟧

-- `with h` binds the constructor index of the scrutinee
def headOr' (d : Nat) : List Nat → Nat := raw⟦ fun l : (@List.{0} @Nat) =>
  if_let.{1} cons x _ := l : (@List.{0} @Nat) motive (fun _ : (@List.{0} @Nat) => @Nat) with h then x else d ⟧

-- 5. Holes solved by a tactic right away: `?(tac)`.
theorem t : ∀ n : Nat, n + 0 = n := raw⟦ fun n : @Nat => (?(simp) : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧

-- 6. Getting raw syntax for a term (as a "Try this" suggestion).
example : Rat → Rat := show_raw_term fun x => x * x + 3 / 4

-- 7. Meta-lets under binders: operations and numerals in an abstract ring. The meta-lets
-- mention the bound `R` (and `?[]` finds instances via the local `[CommRing R]`).
def twice : {R : Type} → [Lean.Grind.CommRing R] → R → R := raw⟦
  fun {R : Type} [inst : (@Lean.Grind.CommRing.{0} R)] =>
    raw_let $add := (@HAdd.hAdd.{0,0,0} R R R (?[] : (@HAdd.{0,0,0} R R R)));
    raw_let $mul := (@HMul.hMul.{0,0,0} R R R (?[] : (@HMul.{0,0,0} R R R)));
    raw_let $num := fun n : @Nat => (@OfNat.ofNat.{0} R n (?[] : (@OfNat.{0} R n)));
    fun x : R => ($add ($mul ($num 2) x) ($num 1)) ⟧

example {R : Type} [Lean.Grind.CommRing R] (x : R) : twice x = 2 * x + 1 := rfl
