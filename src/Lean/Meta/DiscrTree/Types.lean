/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Expr
public import Std.Data.TreeMap.Raw.Basic
public section
namespace Lean.Meta
/-! See file `DiscrTree.lean` for the actual implementation and documentation. -/
namespace DiscrTree
/--
Discrimination tree key. See `DiscrTree`
-/
inductive Key where
  | star  : Key
  | other : Key
  | lit   : Literal → Key
  | fvar  : FVarId → Nat → Key
  | const : Name → Nat → Key
  | arrow : Key
  | proj  : Name → Nat → Nat → Key
  deriving Inhabited, BEq, Repr

protected def Key.hash : Key → UInt64
  | .const n a   => mixHash 5237 $ mixHash (hash n) (hash a)
  | .fvar n a    => mixHash 3541 $ mixHash (hash n) (hash a)
  | .lit v       => mixHash 1879 $ hash v
  | .star        => 7883
  | .other       => 2411
  | .arrow       => 17
  | .proj s i a  =>  mixHash (hash a) $ mixHash (hash s) (hash i)

instance : Hashable Key := ⟨Key.hash⟩

/-- Three-way comparison in the same order as the sorted child arrays. -/
def Key.quickCmp : Key → Key → Ordering
  | .lit v₁,        .lit v₂        => compareOfLessAndBEq v₁ v₂
  | .fvar n₁ a₁,    .fvar n₂ a₂    => (n₁.name.quickCmp n₂.name).then (compare a₁ a₂)
  | .const n₁ a₁,   .const n₂ a₂   => (n₁.quickCmp n₂).then (compare a₁ a₂)
  | .proj s₁ i₁ a₁, .proj s₂ i₂ a₂ => ((s₁.quickCmp s₂).then (compare i₁ i₂)).then (compare a₁ a₂)
  | k₁,             k₂             => compare k₁.ctorIdx k₂.ctorIdx

/--
Keep the sorted child array shared and record only the children changed since the first
persistent update. Even a temporary extension such as `simp [h]` can touch a large imported node.
-/
structure WideChildren (α : Type) where
  base : Array (Key × α)
  updates : Std.TreeMap.Raw Key α Key.quickCmp := {}

/--
Discrimination tree trie. See `DiscrTree`.
-/
inductive Trie (α : Type) where
    /--
    In many use cases, tries do a lot of their actual discrimination near the root and end up with
    long chains of singleton nodes. The special-cased `.chain key child` node is equivalent to
    `.node #[] #[(key, child)]` but is more memory efficient.
    -/
  | chain (key : Key) (child : Trie α) : Trie α
  | node (vs : Array α) (children : Array (Key × Trie α)) : Trie α
    /--
    A node shared by the tries of several imported modules, merged on first access (see
    `DiscrTree.ofModuleRoots`). The merged node is never itself `lazy`.
    -/
  | lazy (t : Thunk (Trie α)) : Trie α
    /--
    Most paths end in a single value after the last branching point. The special-cased
    `.suffix keys i v` node stands for the path of `v` through the remaining keys `keys[i:]`,
    equivalent to `.chain` nodes for these keys ending in `.node #[v] #[]`, but takes a single node
    instead of one per key, as `keys` is usually shared with `v`'s own keys.
    -/
  | suffix (keys : Array Key) (i : Nat) (v : α) : Trie α
    /--
    A `node` with many children, used for persistent updates of instance and simp indexes.
    -/
  | wide (vs : Array α) (children : WideChildren (Trie α)) : Trie α

end DiscrTree

open DiscrTree

/-!
Notes regarding term reduction at the `DiscrTree` module.

- In `simp`, we want to have `simp` theorem such as
```
@[simp] theorem liftOn_mk (a : α) (f : α → γ) (h : ∀ a₁ a₂, r a₁ a₂ → f a₁ = f a₂) :
    Quot.liftOn (Quot.mk r a) f h = f a := rfl
```
If we enable `iota`, then the lhs is reduced to `f a`.
Note that when retrieving terms, we may also disable `beta` and `zeta` reduction.
See issue https://github.com/leanprover/lean4/issues/2669

- During type class resolution, we often want to reduce types using even `iota` and projection reduction.
Example:
```
inductive Ty where
  | int
  | bool

@[reducible] def Ty.interp (ty : Ty) : Type :=
  Ty.casesOn (motive := fun _ => Type) ty Int Bool

def test {a b c : Ty} (f : a.interp → b.interp → c.interp) (x : a.interp) (y : b.interp) : c.interp :=
  f x y

def f (a b : Ty.bool.interp) : Ty.bool.interp :=
  -- We want to synthesize `BEq Ty.bool.interp` here, and it will fail
  -- if we do not reduce `Ty.bool.interp` to `Bool`.
  test (.==.) a b
```
-/

/--
Discrimination trees. It is an index from terms to values of type `α`.
-/
structure DiscrTree (α : Type) where
  root : PersistentHashMap Key (Trie α) := {}

end Lean.Meta
