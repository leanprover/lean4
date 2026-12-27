/-! Tests `set_option raw.check true`: ill-typed raw terms are reported at the innermost ill-typed subterm. -/

set_option raw.check true

-- well-typed terms pass
def ok1 : Nat := raw⟦ (@Nat.add 1 2) ⟧
theorem ok2 : ∀ n : Nat, n + 0 = n := by
  refine raw⟦ fun n : @Nat => (?h : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧
  case h => rfl

-- an ill-typed argument deep inside: reported at the innermost ill-typed subterm
/--
error: raw: this term is not type correct:
  application type mismatch
    Nat.succ "oops"
  argument
    "oops"
  has type
    String
  but is expected to have type
    Nat
-/
#guard_msgs in
def bad1 : Nat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat));
  fun x : @Nat => ($add x ($add x (@Nat.succ "oops"))) ⟧

-- ill-typed under binders and in a meta-let
/--
error: raw: this term is not type correct:
  application type mismatch
    x.add true
  argument
    true
  has type
    Bool
  but is expected to have type
    Nat
-/
#guard_msgs in
def bad2 : Nat → Nat := raw⟦
  fun x : @Nat => raw_let $y := (@Nat.add x @Bool.true); (@Nat.add $y $y) ⟧

-- wrong universe
/--
error: raw: this term is not type correct:
  application type mismatch
    List.cons
  argument
    Nat
  has type
    Type
  but is expected to have type
    Type 1
-/
#guard_msgs in
def bad3 := raw⟦ (@List.cons.{1} @Nat 1 (@List.nil.{0} @Nat)) ⟧

-- holes need a type annotation (the parser does no type inference)
/-- error: missing type annotation for this hole, use `?h : T` -/
#guard_msgs in
theorem noAnn : True := by refine raw⟦ ?h ⟧

-- a raw literal where a numeral of another type is expected
/--
error: raw: this term is not type correct:
  application type mismatch
    x.add 5
  argument
    5
  has type
    Nat
  but is expected to have type
    Int
  
  Hint: `5` is a raw `Nat` literal (`Expr.lit`), not a numeral of type
    Int
  Numerals are written `(@OfNat.ofNat.{u} T 5 inst)`, typically through a meta-let such as `raw_let $n := fun (k : @Nat) => (@OfNat.ofNat.{u} T k (?[] : (@OfNat.{u} T k)));`
-/
#guard_msgs in
def badNum : Int → Int := raw⟦ fun x : @Int => (@Int.add x 5) ⟧

-- shared subterms are checked once: 40 levels of meta-lets used twice each
/--
error: raw: this term is not type correct:
  application type mismatch
    Nat.succ true
  argument
    true
  has type
    Bool
  but is expected to have type
    Nat
-/
#guard_msgs in
def badShared : Nat → Nat := raw⟦ fun x : @Nat =>
  raw_let $a0 := (@Nat.add x x);
  raw_let $a1 := (@Nat.add $a0 $a0); raw_let $a2 := (@Nat.add $a1 $a1); raw_let $a3 := (@Nat.add $a2 $a2);
  raw_let $a4 := (@Nat.add $a3 $a3); raw_let $a5 := (@Nat.add $a4 $a4); raw_let $a6 := (@Nat.add $a5 $a5);
  raw_let $a7 := (@Nat.add $a6 $a6); raw_let $a8 := (@Nat.add $a7 $a7); raw_let $a9 := (@Nat.add $a8 $a8);
  raw_let $b0 := (@Nat.add $a9 $a9); raw_let $b1 := (@Nat.add $b0 $b0); raw_let $b2 := (@Nat.add $b1 $b1);
  raw_let $b3 := (@Nat.add $b2 $b2); raw_let $b4 := (@Nat.add $b3 $b3); raw_let $b5 := (@Nat.add $b4 $b4);
  raw_let $b6 := (@Nat.add $b5 $b5); raw_let $b7 := (@Nat.add $b6 $b6); raw_let $b8 := (@Nat.add $b7 $b7);
  raw_let $b9 := (@Nat.add $b8 $b8); raw_let $c0 := (@Nat.add $b9 $b9); raw_let $c1 := (@Nat.add $c0 $c0);
  raw_let $c2 := (@Nat.add $c1 $c1); raw_let $c3 := (@Nat.add $c2 $c2); raw_let $c4 := (@Nat.add $c3 $c3);
  raw_let $c5 := (@Nat.add $c4 $c4); raw_let $c6 := (@Nat.add $c5 $c5); raw_let $c7 := (@Nat.add $c6 $c6);
  raw_let $c8 := (@Nat.add $c7 $c7); raw_let $c9 := (@Nat.add $c8 $c8); raw_let $d0 := (@Nat.add $c9 $c9);
  raw_let $d1 := (@Nat.add $d0 $d0); raw_let $d2 := (@Nat.add $d1 $d1); raw_let $d3 := (@Nat.add $d2 $d2);
  raw_let $d4 := (@Nat.add $d3 $d3); raw_let $d5 := (@Nat.add $d4 $d4); raw_let $d6 := (@Nat.add $d5 $d5);
  raw_let $d7 := (@Nat.add $d6 $d6); raw_let $d8 := (@Nat.add $d7 $d7); raw_let $d9 := (@Nat.add $d8 $d8);
  (@Nat.add $d9 (@Nat.succ @Bool.true)) ⟧

-- the raw term ends at the first `⟧`, also inside a string literal
/--
error: unterminated string literal

Hint: the raw term ends at the first `⟧`, also inside string literals; write `⟧` as `\u27e7` there
-/
#guard_msgs in
def badStr : String := raw⟦ "a⟧ -- b" ⟧

-- written as `\u27e7`, it is fine
example : raw⟦ "a\u27e7b" ⟧ = "a⟧b" := rfl

-- errors in substituted copies of meta-let values are reported at the use, naming the meta-let
/--
error: raw: this term is not type correct:
  application type mismatch
    x.add true
  argument
    true
  has type
    Bool
  but is expected to have type
    Nat

Note: This term comes from the meta-let `$f` defined at line 141, column 10.
-/
#guard_msgs in
def badBeta : Nat → Nat := raw⟦ fun x : @Nat =>
  raw_let $f := fun (k : @Nat) => (@Nat.add k @Bool.true);
  (@Nat.add ($f x) 0) ⟧

/--
error: raw: this term is not type correct:
  application type mismatch
    x.add true
  argument
    true
  has type
    Bool
  but is expected to have type
    Nat

Note: This term comes from the meta-let `$m` defined at line 159, column 10.
-/
#guard_msgs in
def badLifted : Nat → Nat → Nat := raw⟦ fun x : @Nat =>
  raw_let $m := (@Nat.add x @Bool.true);
  fun y : @Nat => (@Nat.add $m y) ⟧

-- an error in a `<|` segment is reported at that segment
/--
error: raw: this term is not type correct:
  application type mismatch
    Nat.succ true
  argument
    true
  has type
    Bool
  but is expected to have type
    Nat
-/
#guard_msgs in
def badPipe : Nat := raw⟦ (@Nat.add 1 <| @Nat.add 2 <| @Nat.succ @Bool.true) ⟧

-- a failing `?[]` is reported at the hole (for `?(tac)`, see `rawTermTacHole.lean`)
/--
@ +2:54...55
error: failed to synthesize
  HAdd Nat Bool Nat

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs (positions := true) in
def badInst : Nat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (?[] : (@HAdd.{0,0,0} @Nat @Bool @Nat)));
  ($add 1 2) ⟧

-- in a meta-let's value, `?[]` is solved once, with the meta-let's parameters as variables: fine
-- for instances that exist for all values, with a note when the instance depends on them
def generic : Rat := raw⟦
  raw_let $q := fun (n : @Nat) => (@OfNat.ofNat.{0} @Rat n (?[] : (@OfNat.{0} @Rat n)));
  (@HAdd.hAdd.{0,0,0} @Rat @Rat @Rat (@instHAdd.{0} @Rat @Rat.instAdd) ($q 3) ($q 4)) ⟧

/--
@ +3:5...6
error: failed to synthesize
  NeZero (OfNat.ofNat n)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.

Note: `?[]` is solved once, where the meta-let `$nz` is defined, so its parameters are variables here; if the instance depends on their values, write the `?[]` where the meta-let is used, or make the instance a parameter of the meta-let.
-/
#guard_msgs (positions := true) in
theorem nonZero : NeZero 3 := raw⟦
  raw_let $nz := fun (n : @Nat) =>
    (?[] : (@NeZero.{0} @Nat (@Zero.ofOfNat0.{0} @Nat (@instOfNatNat 0)) (@OfNat.ofNat.{0} @Nat n (@instOfNatNat n))));
  ($nz 3) ⟧
