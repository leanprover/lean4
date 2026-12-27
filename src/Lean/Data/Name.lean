/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
public import Init.Data.Ord.Basic
public import Init.Data.UInt.Basic
public import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Collect
import Init.Data.String.TakeDrop
import Init.Data.Ord.String
import Init.Data.Ord.UInt
import Init.Data.String.Search
import Init.Data.String.Length

public section
namespace Lean

namespace Name
-- Remark: we export the `Name.hash` to make sure it matches the hash implemented in C++
set_option compiler.exportBorrowAnnotation true in
@[export lean_name_hash_exported] def hashEx : @& Name → UInt64 :=
  Name.hash

def getPrefix : Name → Name
  | anonymous => anonymous
  | str p _   => p
  | num p _   => p

def getString! : Name → String
  | str _ s => s
  | _       => unreachable!

def getNumParts : Name → Nat
  | anonymous => 0
  | str p _   => getNumParts p + 1
  | num p _   => getNumParts p + 1

def updatePrefix : Name → Name → Name
  | anonymous, _    => anonymous
  | str _ s,   newP => Name.mkStr newP s
  | num _ s,   newP => Name.mkNum newP s

def componentsRev : Name → List Name
  | anonymous => []
  | str n s   => Name.mkStr anonymous s :: componentsRev n
  | num n v   => Name.mkNum anonymous v :: componentsRev n

def components (n : Name) : List Name :=
  n.componentsRev.reverse

/-- Removes the last `k` components of `n`. -/
def dropLastComponents : Name → Nat → Name
  | n,         0     => n
  | anonymous, _     => anonymous
  | str p _,   k + 1 => dropLastComponents p k
  | num p _,   k + 1 => dropLastComponents p k

/-- The internal state of `Name.revIter`. -/
structure RevComponentIterator where
  /-- The prefix whose components have not been yielded yet. -/
  rest : Name
deriving Inhabited

/--
Returns an iterator over the components of `n` as atomic names, starting with the last one. This is
a streaming version of `Name.componentsRev`.

Examples:
* ``(`a.b.c).revIter.toList = [`c, `b, `a]``
* ``(`a.b.c).revIter.first? = some `c``
-/
def revIter (n : Name) : Std.Iter (α := RevComponentIterator) Name :=
  ⟨⟨n⟩⟩

namespace RevComponentIterator

/-- The step function of `Name.revIter`, which also serves as its plausibility specification. -/
@[inline]
def step : Std.IterM (α := RevComponentIterator) m Name →
    Std.IterStep (Std.IterM (α := RevComponentIterator) m Name) Name
  | ⟨⟨anonymous⟩⟩ => .done
  | ⟨⟨str p s⟩⟩ => .yield ⟨⟨p⟩⟩ (Name.mkStr anonymous s)
  | ⟨⟨num p v⟩⟩ => .yield ⟨⟨p⟩⟩ (Name.mkNum anonymous v)

instance [Pure m] : Std.Iterator RevComponentIterator m Name where
  IsPlausibleStep it step := step = RevComponentIterator.step it
  step it := pure (.deflate ⟨RevComponentIterator.step it, rfl⟩)

private def finitenessRelation [Pure m] :
    Std.Iterators.FinitenessRelation RevComponentIterator m where
  Rel := InvImage WellFoundedRelation.Rel (·.internalState.rest.getNumParts)
  wellFounded := WellFounded.invImage _ WellFoundedRelation.wellFounded
  subrelation {it it'} h := by
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨⟨n⟩⟩ := it
    cases n <;> cases h <;> simp_wf <;> simp [getNumParts]

instance [Pure m] : Std.Iterators.Finite RevComponentIterator m :=
  .of_finitenessRelation finitenessRelation

instance [Monad m] [Monad n] : Std.IteratorLoop RevComponentIterator m n :=
  .defaultImplementation

end RevComponentIterator

/-- The internal state of `Name.iter`. -/
structure ComponentIterator where
  /-- The components of the name, in reverse order. -/
  revComponents : Array Name
  /-- The components at indices `pos - 1` down to `0` have not been yielded yet. -/
  pos : Nat
  pos_le : pos ≤ revComponents.size

instance : Inhabited ComponentIterator := ⟨⟨#[], 0, Nat.le_refl _⟩⟩

/--
Returns an iterator over the components of `n` as atomic names, starting with the root. This is a
streaming version of `Name.components`.

Since names are stored back to front, creating the iterator collects all components of `n` into an
array. Prefer `Name.revIter` if the order of the components does not matter.

Examples:
* ``(`a.b.c).iter.toList = [`a, `b, `c]``
* ``(`a.b.c).iter.first? = some `a``
-/
def iter (n : Name) : Std.Iter (α := ComponentIterator) Name :=
  let revComponents := n.revIter.toArray
  ⟨⟨revComponents, revComponents.size, Nat.le_refl _⟩⟩

namespace ComponentIterator

/-- The step function of `Name.iter`, which also serves as its plausibility specification. -/
@[inline]
def step : Std.IterM (α := ComponentIterator) m Name →
    Std.IterStep (Std.IterM (α := ComponentIterator) m Name) Name
  | ⟨⟨_, 0, _⟩⟩ => .done
  | ⟨⟨revComponents, k + 1, h⟩⟩ =>
    .yield ⟨⟨revComponents, k, Nat.le_of_succ_le h⟩⟩ revComponents[k]

instance [Pure m] : Std.Iterator ComponentIterator m Name where
  IsPlausibleStep it step := step = ComponentIterator.step it
  step it := pure (.deflate ⟨ComponentIterator.step it, rfl⟩)

private def finitenessRelation [Pure m] :
    Std.Iterators.FinitenessRelation ComponentIterator m where
  Rel := InvImage WellFoundedRelation.Rel (·.internalState.pos)
  wellFounded := WellFounded.invImage _ WellFoundedRelation.wellFounded
  subrelation {it it'} h := by
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨⟨_, _ | k, _⟩⟩ := it <;> cases h
    simp_wf

instance [Pure m] : Std.Iterators.Finite ComponentIterator m :=
  .of_finitenessRelation finitenessRelation

instance [Monad m] [Monad n] : Std.IteratorLoop ComponentIterator m n :=
  .defaultImplementation

end ComponentIterator

def eqStr : Name → String → Bool
  | str anonymous s, s' => s == s'
  | _,                 _  => false

def isPrefixOf : Name → Name → Bool
  | p, anonymous    => p == anonymous
  | p, n@(num p' _) => p == n || isPrefixOf p p'
  | p, n@(str p' _) => p == n || isPrefixOf p p'


def isSuffixOf : Name → Name → Bool
  | anonymous, _         => true
  | str p₁ s₁, str p₂ s₂ => s₁ == s₂ && isSuffixOf p₁ p₂
  | num p₁ n₁, num p₂ n₂ => n₁ == n₂ && isSuffixOf p₁ p₂
  | _,         _         => false

def cmp : Name → Name → Ordering
  | anonymous, anonymous => Ordering.eq
  | anonymous, _         => Ordering.lt
  | _,         anonymous => Ordering.gt
  | num p₁ i₁, num p₂ i₂ =>
    match cmp p₁ p₂ with
    | Ordering.eq => compare i₁ i₂
    | ord => ord
  | num _ _,   str _ _   => Ordering.lt
  | str _ _,   num _ _   => Ordering.gt
  | str p₁ n₁, str p₂ n₂ =>
    match cmp p₁ p₂ with
    | Ordering.eq => compare n₁ n₂
    | ord => ord

def lt (x y : Name) : Bool :=
  cmp x y == Ordering.lt

def quickCmpAux : Name → Name → Ordering
  | anonymous, anonymous => Ordering.eq
  | anonymous, _         => Ordering.lt
  | _,         anonymous => Ordering.gt
  | num n v, num n' v' =>
    match compare v v' with
    | Ordering.eq => n.quickCmpAux n'
    | ord => ord
  | num _ _, str _  _  => Ordering.lt
  | str _ _, num _  _  => Ordering.gt
  | str n s, str n' s' =>
    match compare s s' with
    | Ordering.eq => n.quickCmpAux n'
    | ord => ord

private theorem quickCmpAux_isEq {n₁ n₂ : Name} (h : n₁ = n₂) : (quickCmpAux n₁ n₂).isEq := by
  subst n₂
  induction n₁ <;> simp [quickCmpAux, *]

@[inline] private def quickCmpImpl (n₁ n₂ : Name) : Ordering :=
  match compare n₁.hash n₂.hash with
  | .eq =>
    -- The compiler shares the result of `quickCmpAux` across the test and the else branch.
    if withPtrEq n₁ n₂ (fun _ => (quickCmpAux n₁ n₂).isEq) quickCmpAux_isEq then .eq
    else quickCmpAux n₁ n₂
  | ord => ord

@[implemented_by quickCmpImpl]
def quickCmp (n₁ n₂ : Name) : Ordering :=
  match compare n₁.hash n₂.hash with
  | Ordering.eq => quickCmpAux n₁ n₂
  | ord => ord

@[inline] def quickLt (n₁ n₂ : Name) : Bool :=
  quickCmp n₁ n₂ == Ordering.lt

/-- The frontend does not allow user declarations to start with `_` in any of its parts.
   We use name parts starting with `_` internally to create auxiliary names (e.g., `_private`). -/
def isInternal : Name → Bool
  | str p s => s.front == '_' || isInternal p
  | num p _ => isInternal p
  | _       => false

/--
The frontend does not allow user declarations to start with `_` in any of its parts.
We use name parts starting with `_` internally to create auxiliary names (e.g., `_private`).

This function checks if any component of the name starts with `_`, or is numeric.
-/
def isInternalOrNum : Name → Bool
  | .str p s => s.front == '_' || isInternalOrNum p
  | .num _ _ => true
  | _       => false

/--
Returns true if this a part of name that is internal or dynamically
generated so that it may easily be changed.

Generally, user code should not explicitly use internal names.
-/
def isInternalDetail : Name → Bool
  | .str p s     =>
    s.startsWith "_"
      || matchPrefix s "eq_"
      || matchPrefix s "match_"
      || matchPrefix s "proof_"
      || matchPrefix s "omega_"
      || p.isInternalOrNum
  | .num _ _     => true
  | p            => p.isInternalOrNum
where
  /-- Check that a string begins with the given prefix, and then is only digits/'_'. -/
  matchPrefix (s : String) (pre : String) :=
    (s.dropPrefix? pre).any (·.all fun c => c.isDigit || c == '_')

/--
Checks whether the name is an implementation-detail hypothesis name.

Implementation-detail hypothesis names start with a double underscore.
-/
def isImplementationDetail : Name → Bool
  | str anonymous s => s.startsWith "__"
  | num p _ => p.isImplementationDetail
  | str p _ => p.isImplementationDetail
  | anonymous => false

def isAtomic : Name → Bool
  | anonymous       => true
  | str anonymous _ => true
  | num anonymous _ => true
  | _               => false

/--
Checks whether `n` has exactly one component. Unlike `Name.isAtomic`, this is `false` for
`Name.anonymous`.
-/
def hasSingleComponent : Name → Bool
  | str anonymous _ => true
  | num anonymous _ => true
  | _               => false

def isAnonymous : Name → Bool
  | anonymous         => true
  | _                 => false

def isStr : Name → Bool
  | str .. => true
  | _      => false

def isNum : Name → Bool
  | num .. => true
  | _      => false

/--
Return `true` if `n` contains a string part `s` that satisfies `f`.

Examples:
```
#eval (`foo.bla).anyS (·.startsWith "fo") -- true
#eval (`foo.bla).anyS (·.startsWith "boo") -- false
```
-/
def anyS (n : Name) (f : String → Bool) : Bool :=
  match n with
  | .str p s => f s || p.anyS f
  | .num p _ => p.anyS f
  | _ => false

/-- Return true if the name is in a namespace associated to metaprogramming. -/
def isMetaprogramming (n : Name) : Bool :=
  n.getRoot == `Lean || n.revIter.any (· matches `Tactic | `Linter | `Simproc | `Meta)

end Name
end Lean

open Lean
