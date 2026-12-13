/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Gladshtein, Sebastian Graf
-/
module

prelude
public import Std.WP.Assertion
@[expose] public section

set_option linter.missingDocs true

/-!
# Exception Postcondition Stack Notation

A monad transformer stack carries one exception postcondition for each transformer that throws.
A stack of postconditions is a right-nested `×` chain with the marker type `EStackEnd` as its
last component. `EStack⟨Nat → σ → Prop, String → σ → Prop⟩` is the stack of
`ExceptT Nat (ExceptT String (StateM σ))`, and `estack⟨e₁, e₂⟩` is a value of it. The notation
hides the nesting and the markers. `EStackEnd` and `EStackEnd.mk` are abbreviations of `Unit`
and `()`, so the unexpanders can recognize a stack while every `Unit` instance still applies.

A base monad has one exception postcondition and no stack, so it does not use the notation:
`Except ε` carries a bare `ε → Prop`.

Any other type of exception postconditions can declare a `ToEStack` instance, and `vcgen` then
weakens its values one stack component at a time.
-/

namespace Std.WP

/-- The last component of an exception postcondition stack. It reduces to `Unit`, so every
`Unit` instance applies. It is a named constant, so only a stack prints as `EStack⟨…⟩`. -/
abbrev EStackEnd := Unit

/-- The value of the last stack component. It reduces to `()`. It is a named constant, so only a
stack value prints as `estack⟨…⟩`. -/
abbrev EStackEnd.mk : EStackEnd := ()

/-- Exception postcondition stack **type**: `EStack⟨ε₁ → l, ε₂ → l⟩` is `(ε₁ → l) × (ε₂ → l) × EStack⟨⟩`. -/
syntax "EStack⟨" term,* "⟩" : term
/-- Exception postcondition stack **value**: `estack⟨e₁, e₂⟩` is `(e₁, e₂, ())`. -/
syntax "estack⟨" term,* "⟩" : term

macro_rules
  | `(EStack⟨⟩) => `(EStackEnd)
  | `(EStack⟨$x⟩) => `($x × EStackEnd)
  | `(EStack⟨$x, $xs,*⟩) => `($x × EStack⟨$xs,*⟩)
  | `(estack⟨⟩) => `(EStackEnd.mk)
  | `(estack⟨$x⟩) => `(($x, EStackEnd.mk))
  | `(estack⟨$x, $xs,*⟩) => `(($x, estack⟨$xs,*⟩))

/-- Prints `EStackEnd` as `EStack⟨⟩`. -/
@[app_unexpander EStackEnd] meta def unexpandEStackEnd : Lean.PrettyPrinter.Unexpander
  | `($(_)) => `(EStack⟨⟩)

/-- Prints a product that ends in `EStack⟨⟩` as `EStack⟨e₁, e₂, …⟩`. -/
@[app_unexpander Prod] meta def unexpandEStack : Lean.PrettyPrinter.Unexpander
  | `($(_) $x $xs) =>
    match xs with
    | `(EStack⟨⟩) => `(EStack⟨$x⟩)
    | `(EStack⟨$y⟩) => `(EStack⟨$x, $y⟩)
    | `(EStack⟨$y, $ys,*⟩) => `(EStack⟨$x, $y, $ys,*⟩)
    | _ => throw ()
  | _ => throw ()

/-- Prints `EStackEnd.mk` as `estack⟨⟩`. -/
@[app_unexpander EStackEnd.mk] meta def unexpandEStackEndMk : Lean.PrettyPrinter.Unexpander
  | `($(_)) => `(estack⟨⟩)

/-- Prints a tuple that ends in `estack⟨⟩` as `estack⟨e₁, e₂, …⟩`. -/
@[app_unexpander Prod.mk] meta def unexpandEStackMk : Lean.PrettyPrinter.Unexpander
  | `($(_) $x $xs) =>
    match xs with
    | `(estack⟨⟩) => `(estack⟨$x⟩)
    | `(estack⟨$y⟩) => `(estack⟨$x, $y⟩)
    | `(estack⟨$y, $ys,*⟩) => `(estack⟨$x, $y, $ys,*⟩)
    | _ => throw ()
  | _ => throw ()

open Lean.Order in
/-- `⊥` at the end of an exception postcondition stack is the empty stack value. -/
theorem EStackEnd.bot_eq [CCPO EStackEnd] : (⊥ : EStackEnd) = estack⟨⟩ :=
  PUnit.eq_punit _

open Lean.Order in
/-- `toEStack` exposes the exception postconditions `E` as a stack. Example: `Thrown` with the field
`onThrow : String → Prop` has `toEStack t = estack⟨t.onThrow⟩`, and `vcgen` weakens `onThrow`. -/
class ToEStack (E : Type u) (T : outParam (Type u)) [PartialOrder E] [PartialOrder T] where
  /-- The stack that `E` converts to. -/
  toEStack : E → T
  /-- An entailment between the stacks is an entailment between the originals. -/
  le_of_toEStack_le {x y : E} : toEStack x ⊑ toEStack y → x ⊑ y

end Std.WP
