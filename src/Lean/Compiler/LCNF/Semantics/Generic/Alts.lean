/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Basic

/-! Utilities for `Alt`. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- The body of the first constructor alternative with index `tag`. -/
def findCtorAlt (tag : Nat) : List (Alt .impure) → Option (Code .impure)
  | [] => none
  | .ctorAlt info k _ :: alts => if info.cidx = tag then some k else findCtorAlt tag alts
  | _ :: alts => findCtorAlt tag alts

/-- The body of the first default alternative. -/
def findDefaultAlt : List (Alt .impure) → Option (Code .impure)
  | [] => none
  | .default k :: _ => some k
  | _ :: alts => findDefaultAlt alts

/-- The code that a `cases` on a value with tag `tag` enters. -/
def selectAlt (tag : Nat) (alts : List (Alt .impure)) : Option (Code .impure) :=
  match findCtorAlt tag alts with
  | some k => some k
  | none => findDefaultAlt alts

end Lean.Compiler.LCNF.Sem
