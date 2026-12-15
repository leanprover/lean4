import Lean
/-! Tests `match` in raw terms: the forms of the motive, catch-all alternatives, and printing
`casesOn` and sparse `casesOn` applications as `match` so that they parse back to the same term. -/

open Lean Meta Elab

/-! ## Parsing -/

-- a motive that is not a `fun` or a meta-let is the return type of a non-dependent motive
def pred : Nat → Nat := raw⟦ fun n : @Nat => match.{1} n : @Nat motive @Nat { zero => 0 | succ m => m } ⟧
example : pred 5 = 4 := rfl

-- names followed by `=>` bind the indices and the major premise
theorem symm' (a b : Nat) (h : a = b) : b = a := raw⟦
  match.{0} h : (@Eq.{1} @Nat a b) motive c _ => (@Eq.{1} @Nat c a) { refl => (@Eq.refl.{1} @Nat a) } ⟧

-- a return type that is a local: a name not followed by `=>`
def const (α : Type) (x : α) (n : Nat) : α := raw⟦
  match.{1} n : @Nat motive α { zero => x | succ m => x } ⟧

-- `fun` always takes typed binders
/-- error: expected `:` -/
#guard_msgs in
def untypedFun (n : Nat) : Nat := raw⟦ match.{1} n : @Nat motive fun k => @Nat { zero => 0 | succ m => m } ⟧

-- a dependent motive on `Nat`
def toFin (n : Nat) : Fin (n + 1) := raw⟦
  match.{1} n : @Nat motive k => (@Fin (@Nat.succ k))
  { zero => (@Fin.mk 1 0 (@Nat.zero_lt_one)) | succ m => (@Fin.last (@Nat.succ m)) } ⟧

-- a `fun` with typed binders, or a meta-let, is the motive itself
def pred₂ : Nat → Nat := raw⟦ fun n : @Nat =>
  match.{1} n : @Nat motive fun (k : @Nat) => @Nat { zero => 0 | succ m => m } ⟧
def pred₃ : Nat → Nat := raw⟦ raw_let $M := fun k : @Nat => @Nat; fun n : @Nat =>
  match.{1} n : @Nat motive $M { zero => 0 | succ m => m } ⟧
example : pred = pred₂ := rfl

-- a typed `fun` is used as written, also with binder types other than the computed ones
def pred₄ : Nat → Nat := raw⟦ fun n : @Nat =>
  match.{1} n : @Nat motive fun (k : (@id.{2} Type @Nat)) => @Nat { zero => 0 | succ m => m } ⟧

/--
info: type:
∀ (a : @Nat), @Nat
value:
fun (n : @Nat) => match.{1} n : @Nat motive fun (k : (@id.{2} Type @Nat)) => @Nat { zero => 0 | succ m => m }
-/
#guard_msgs in
#print raw pred₄
example : pred = pred₃ := rfl

def getD (o : Option Nat) : Nat := raw⟦
  match.{1} o : (@Option.{0} @Nat) motive @Nat { some x => x | _ => 42 } ⟧
example : getD none = 42 := rfl

/--
error: the motive of a `match` on `Eq` needs 2 binders, one for each index and one for the major premise, got 1
-/
#guard_msgs in
theorem badCount (a b : Nat) (h : a = b) : b = a := raw⟦
  match.{0} h : (@Eq.{1} @Nat a b) motive c => (@Eq.{1} @Nat c a) { refl => (@Eq.refl.{1} @Nat a) } ⟧

/--
error: a motive that is not a `fun` or a meta-let is the (non-dependent) return type; write the motive as `motive x… => …`, or as a `fun` without parentheses
-/
#guard_msgs in
def badParen : Nat → Nat := raw⟦ fun n : @Nat =>
  match.{1} n : @Nat motive (fun k : @Nat => @Nat) { zero => 0 | succ m => m } ⟧

/-! ## Catch-all alternatives: sparse `casesOn` -/

inductive Color where
  | red | green | blue
  | rgb (r g b : Nat)

def isWarm (c : Color) : Bool := raw⟦
  match.{1} c : @Color motive @Bool { red => @Bool.true | rgb r g b => (@Nat.blt g r) | _ => @Bool.false } ⟧
example : isWarm .red = true := rfl
example : isWarm .blue = false := rfl
example : isWarm (.rgb 3 2 1) = true := rfl

-- `_ h` binds that the constructor is none of the listed ones
def notRed (c : Color) : Bool := raw⟦ match.{1} c : @Color motive @Bool
  { red => @Bool.false | _ h => ((fun _ : (@Lean.HasNotBit 1 (@Color.ctorIdx c)) => @Bool.true) h) } ⟧

def getD' (o : Option Nat) : Nat := raw⟦
  match.{1} o : (@Option.{0} @Nat) motive @Nat
  { some x => x | _ h => ((fun _ : (@Lean.HasNotBit 2 (@Option.ctorIdx.{0} @Nat o)) => 42) h) } ⟧
example : getD' none = 42 := rfl

/--
error: all constructors of `Option` have an alternative, so there is no catch-all; use `match` without `_`
-/
#guard_msgs in
def allCovered (o : Option Nat) : Nat := raw⟦
  match.{1} o : (@Option.{0} @Nat) motive @Nat { none => 0 | some x => x | _ => 1 } ⟧

/--
error: a catch-all needs `Or` to eliminate into any universe
-/
#guard_msgs in
theorem propOnly (a b : Prop) (h : a ∨ b) : True := raw⟦
  match h : (@Or a b) motive @True { inl x => @True.intro | _ => @True.intro } ⟧

/-! ## Printing -/

/--
info: type:
∀ (a : @Nat), @Nat
value:
fun (n : @Nat) => match.{1} n : @Nat motive @Nat { zero => 0 | succ m => m }
-/
#guard_msgs in
#print raw pred

/--
info: type:
∀ (c : @Color), @Bool
value:
fun (c : @Color) => match.{1} c : @Color motive @Bool { red => @Bool.true | rgb r g b => (@Nat.blt g r) | _ => @Bool.false }
-/
#guard_msgs in
#print raw isWarm

/--
info: type:
∀ (c : @Color), @Bool
value:
fun (c : @Color) => raw_let $HasNotBit := (@Lean.HasNotBit 1 (@Color.ctorIdx c));
match.{1} c : @Color motive @Bool { red => @Bool.false | _ h => ((fun (x : $HasNotBit) => @Bool.true) h) }
-/
#guard_msgs in
#print raw notRed

/--
info: type:
∀ (o : (@Option.{0} @Nat)), @Nat
value:
raw_let $Option := (@Option.{0} @Nat);
fun (o : $Option) => match.{1} o : $Option motive @Nat { some x => x | _ => 42 }
-/
#guard_msgs in
#print raw getD

/--
info: type:
∀ (o : (@Option.{0} @Nat)), @Nat
value:
raw_let $Option := (@Option.{0} @Nat);
fun (o : $Option) => raw_let $HasNotBit := (@Lean.HasNotBit 2 (@Option.ctorIdx.{0} @Nat o));
match.{1} o : $Option motive @Nat { some x => x | _ h => ((fun (x : $HasNotBit) => 42) h) }
-/
#guard_msgs in
#print raw getD'

-- Lean's own `if let` compiles to a sparse `casesOn` too, printed as a `match` with a catch-all
/--
info: Try this:
  [apply] raw⟦ raw_let $Option := (@Option.{0} @Nat);
  fun (o : $Option) => match.{1} o : $Option motive @Nat { some val => val | _ => (@OfNat.ofNat.{0} @Nat 0 (@instOfNatNat 0)) } ⟧
-/
#guard_msgs in
example : Option Nat → Nat := show_raw_term fun o => if let some x := o then x else 0

/--
info: type:
raw_let $Eq := (@Eq.{1} @Nat);
∀ (a : @Nat) (b : @Nat) (h : ($Eq a b)), ($Eq b a)
value:
raw_let $Eq_1 := (@Eq.{1} @Nat);
fun (a : @Nat) => raw_let $Eq := ($Eq_1 a);
fun (b : @Nat) (h : ($Eq b)) => match.{0} h : ($Eq b) motive c x => ($Eq_1 c a) { refl => (@Eq.refl.{1} @Nat a) }
-/
#guard_msgs in
#print raw symm'

/--
info: type:
∀ (n : @Nat), (@Fin (@HAdd.hAdd.{0, 0, 0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) n (@OfNat.ofNat.{0} @Nat 1 (@instOfNatNat 1))))
value:
fun (n : @Nat) => match.{1} n : @Nat motive k => (@Fin (@Nat.succ k)) { zero => (@Fin.mk 1 0 @Nat.zero_lt_one) | succ m => (@Fin.last (@Nat.succ m)) }
-/
#guard_msgs in
#print raw toFin

-- arguments after the alternatives (the motive returns a function type)
def addTo (n : Nat) : Nat := raw⟦
  (match.{1} n : @Nat motive ∀ (k : @Nat), @Nat { zero => fun k : @Nat => k | succ m => fun k : @Nat => m } 5) ⟧
example : addTo 0 = 5 := rfl

/--
info: type:
∀ (n : @Nat), @Nat
value:
fun (n : @Nat) => (match.{1} n : @Nat motive ∀ (k : @Nat), @Nat { zero => fun (k : @Nat) => k | succ m => fun (k : @Nat) => m } 5)
-/
#guard_msgs in
#print raw addTo

-- an alternative that is not a `fun` over the fields is printed as a `casesOn` application
/--
info: (@Nat.casesOn.{1} (fun (x : @Nat) => @Nat) @Nat.zero (@OfNat.ofNat.{0} @Nat 0 (@instOfNatNat 0)) @Nat.succ)
-/
#guard_msgs in
#eval show MetaM Unit from do
  let e := mkApp4 (mkConst ``Nat.casesOn [1]) (.lam `x (mkConst ``Nat) (mkConst ``Nat) .default)
    (mkConst ``Nat.zero) (mkNatLit 0) (mkConst ``Nat.succ)
  IO.println (← RawTerm.Delab.exprToRaw e)
  if let some err ← RawTerm.roundtrip e then throwError err

-- all of the above print as terms that parse back to themselves
#eval show MetaM Unit from do
  for n in [``pred, ``symm', ``const, ``toFin, ``pred₂, ``pred₃, ``pred₄, ``getD, ``addTo, ``isWarm, ``notRed, ``getD'] do
    let some v := (← getConstInfo n).value? (allowOpaque := true) | throwError "no value: {n}"
    if let some err ← RawTerm.roundtrip v then throwError "{n}: {err}"
