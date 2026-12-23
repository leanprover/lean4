/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.While
public import Lean.LocalContext
public import Std.Data.TreeSet.Basic

/-!
# Local name lookup during term elaboration

Even a global name like `Nat` can be shadowed by a local declaration. In a telescope
`(x₁ : Nat) ... (xₙ : Nat)`, scanning all preceding binders for each occurrence of `Nat`
takes quadratic time. The term elaborator keeps a single index in `Term.State` and updates
it on demand. Constructing a local context in `MetaM` incurs no index maintenance cost.

## Extending a telescope

`LocalContext.decls` is a persistent array. We index the full leaves of its tree and scan
the tail directly. For example, a context with 70 declarations has the following layout.

```text
       root
      /    \
  [0..31] [32..63]     [64..69]
  └── indexed ───┘       tail
```

Adding another binder changes only the tail. When the context reaches 96 declarations,
the tail becomes a new leaf, and the next lookup indexes positions 64 through 95.
Contexts with fewer than 32 declarations fit entirely in the tail and bypass the index.

## Switching goals

A tactic can switch goals, rename or clear an older declaration, or restore a saved state.
At lookup time we compare the last indexed root with the current root. Pointer equality
lets us skip any shared subtree. For example, renaming declaration 40 above changes the
root and the second leaf, so we only reindex positions 32 through 63. Tactics need no
special support for invalidating the index.

Keeping the last root alive lets us detect sharing, but switching between unrelated
contexts can still require removing and inserting every indexed declaration.
-/

public section

namespace Lean.Elab.Term

/--
An index of the declarations in `root`. Each occupied position occurs either in the set
for its user name in `ordinary` or in `aux`. Positions are indices in the original local
context, so clearing a declaration leaves the positions of later declarations unchanged.
-/
structure LocalNameIndex where
  private mk ::
  /-- The last indexed root. The current goal may have a different one. -/
  root : PersistentArrayNode (Option LocalDecl) := .node #[]
  /-- The bit shift used to select a child of `root` in the persistent array. -/
  private shift : USize := PersistentArray.initShift
  /-- Keep shadowed positions too, since a tactic can rename or clear the shadowing declaration. -/
  private ordinary : PersistentHashMap Name (Std.TreeSet Nat) := {}
  /-- Auxiliary declarations may also match by their full name or a suffix of it. -/
  private aux : Std.TreeSet Nat := {}
  deriving Inhabited

namespace LocalNameIndex

/-- Keep the initial index out of the expansion of `{}` at each use of `Term.State`. -/
def empty : LocalNameIndex := {}

/-- A subtree of `LocalContext.decls`. Cleared declarations leave `none` entries in its leaves. -/
private abbrev Node := PersistentArrayNode (Option LocalDecl)

/--
Insert or remove one declaration's position, ignoring holes. Remove the user name along
with its last position so that `candidates` can take the maximum of every set it finds.
-/
private def updateDecl (add : Bool) (idx : LocalNameIndex) (decl? : Option LocalDecl) : LocalNameIndex := Id.run do
  let some decl := decl? | return idx
  let update (s : Std.TreeSet Nat) := if add then s.insert decl.index else s.erase decl.index
  if decl.isAuxDecl then
    return { idx with aux := update idx.aux }
  let ordinary := idx.ordinary.alter decl.userName fun old? =>
    let s := update (old?.getD {})
    if s.isEmpty then none else some s
  return { idx with ordinary }

/-- Insert or remove all positions in a subtree that occurs on only one side of an update. -/
private partial def updateTree (add : Bool) (idx : LocalNameIndex) (t : Node) : LocalNameIndex :=
  match t with
  | .node cs => cs.foldl (updateTree add) idx
  | .leaf ds => ds.foldl (updateDecl add) idx

/--
Update the position sets for two subtrees at the same height and offset. Corresponding
children cover the same range of positions. Skip shared children and replace changed
leaves by removing their old entries before inserting the new ones.
-/
private partial def update (idx : LocalNameIndex) (old new : Node) : LocalNameIndex := Id.run do
  if unsafe ptrEq old new then return idx
  match old, new with
  | .node xs, .node ys =>
    let mut idx := idx
    for i in [:max xs.size ys.size] do
      match xs[i]?, ys[i]? with
      | some x, some y => idx := update idx x y
      | some x, none => idx := updateTree false idx x
      | none, some y => idx := updateTree true idx y
      | none, none => unreachable!
    return idx
  | _, _ => return updateTree true (updateTree false idx old) new

/--
Bring the index up to date with the tree of `decls`. When the array grows a level, the old
root becomes the first child of the new root. Temporarily wrap the shorter tree in unary
nodes so that `update` recognizes this sharing in either direction.
-/
def refresh (idx : LocalNameIndex) (decls : PArray (Option LocalDecl)) : LocalNameIndex :=
  let liftRoot (root : Node) (shift : USize) :=
    let levels := (max idx.shift decls.shift - shift).toNat / PersistentArray.initShift.toNat
    Nat.iterate (fun t => PersistentArrayNode.node #[t]) levels root
  let idx := update idx (liftRoot idx.root idx.shift) (liftRoot decls.root decls.shift)
  { idx with root := decls.root, shift := decls.shift }

/--
Collect candidates for `resolveLocalNameCore`. The index must be current for `lctx.decls.root`.

For `x.foo.bar`, any prefix can name a local, with the remaining components interpreted
as projections. Look up each prefix with the original macro scopes. Only the most recent
ordinary declaration at each prefix can win. Auxiliary declarations such as `let rec`
and `where` can match even when their user names differ from the prefix, so keep them all.

Merge the positions in declaration order and append the current tail so the resolver's
backwards scan respects shadowing. If the tree contributes no candidates, reuse the tail
directly without copying its entries.
-/
def candidates (idx : LocalNameIndex) (lctx : LocalContext) (view : MacroScopesView) :
    PArray (Option LocalDecl) := Id.run do
  let mut positions := idx.aux
  let mut view := view
  repeat
    if let some indices := idx.ordinary.find? view.review then
      positions := positions.insert indices.max!
    let .str pre _ := view.name | break
    view := { view with name := pre }
  let tail := lctx.decls.tail
  if positions.isEmpty then
    return { tail, size := tail.size }
  let mut decls : PArray (Option LocalDecl) := {}
  for i in positions do
    decls := decls.push (lctx.getAt? i)
  return tail.foldl (init := decls) (·.push ·)

end LocalNameIndex
end Lean.Elab.Term
