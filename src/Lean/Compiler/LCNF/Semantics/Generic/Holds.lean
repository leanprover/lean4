/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Init.Data.Option.Instances
public import Init.NotationExtra
import Init.Data.Option.Lemmas
/-! Infrastructure around the `Option.Holds` combinator. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- Equivalent to `Option.getD x False`. -/
def Option.Holds : Option Prop → Prop
  | some p => p
  | none => False

namespace Option

@[simp, grind =]
theorem Holds_some (p : Prop) : Holds (some p) ↔ p := .rfl

@[simp, grind =]
theorem Holds_none : Holds (none : Option Prop) ↔ False := .rfl

@[simp, grind =]
theorem Holds_pure (p : Prop) : Holds (pure p : Option Prop) ↔ p := .rfl

@[simp, grind =]
theorem Holds_bind {α} (o : Option α) (f : α → Option Prop)
    : Holds (o >>= f) ↔ ∃ a, o = some a ∧ Holds (f a) := by
  cases o <;> simp [Holds]

@[simp, grind =]
theorem Holds_optionBind {α} (o : Option α) (f : α → Option Prop)
    : Holds (o.bind f) ↔ ∃ a, o = some a ∧ Holds (f a) := by
  cases o <;> simp [Holds]

theorem Holds.mono_bind
    {α} {o : Option α} {f g : α → Option Prop} (h : ∀ a, Holds (f a) → Holds (g a))
    : Holds (o >>= f) → Holds (o >>= g) := by
  simp only [Holds_bind]
  exact fun ⟨a, ha, hf⟩ => ⟨a, ha, h a hf⟩

end Option

end Lean.Compiler.LCNF.Sem
