/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Lean.ResolveName
import Init.Data.Array.Bootstrap
import Init.Data.Array.Monadic
import Init.Data.Array.QSort
import Init.Data.List.Nat.Range
import Init.Data.List.Range

namespace Lean

/-!
Maps keyed by declarations whose imported part is assembled from per-module data without inserting
every entry: an entry about a constant declared in the module that added it is looked up in that
module's sorted array, found using the imported constants, and only the remaining entries are kept
in a hash map.
-/

/-- Keys of an `ImportedDeclKeyedMap`: a declaration name plus possibly more data. -/
public class ImportedDeclKeyedMap.Key (κ : Type) where
  declName : κ → Name
  /-- A strict total order compatible with `==`, for binary search. -/
  lt : κ → κ → Bool

public instance : ImportedDeclKeyedMap.Key Name where
  declName := id
  lt := Name.quickLt

/-- The imported part of a `DeclKeyedMap`. -/
public structure ImportedDeclKeyedMap (κ α : Type) [BEq κ] [Hashable κ] where
  /-- The imported constants, used to find the module declaring a constant. -/
  consts  : ImportedConsts ConstantInfo := .empty
  /-- Per module index, the keys of the entries owned by the module (see `isOwned`), sorted. -/
  ownedKeys : Array (Array κ) := #[]
  /--
  Per module index, the values of the owned entries, in the order of `ownedKeys`, or no values if
  they are all `default`.
  -/
  ownedVals : Array (Array α) := #[]
  /-- The entries not owned by the module declaring their constant; they override owned entries. -/
  foreign : PHashMap κ α := {}
  deriving Inhabited

namespace ImportedDeclKeyedMap

variable {κ α : Type} [BEq κ] [Hashable κ] [Key κ] [Inhabited α]

/--
Whether the current module owns an entry about constant `n`: it declares `n`, which does not have
a reserved name. Constants with reserved names, such as equational theorems, may be realized by
several modules.
-/
public def isOwned (env : Environment) (n : Name) : Bool :=
  -- consult the private view, which `ImportedDeclKeyedMap.ofModules` looks names up in
  ((env.setExporting false).getModuleIdxFor? n).isNone && !isReservedName env n

/--
Sorts the entries a module owns by key, keeping the last entry of each key, and returns their keys
and values.
-/
public def sortOwned (es : Array (κ × α)) : Array κ × Array α :=
  let es := es.mapIdx fun i e => (i, e)
  let es := es.qsort fun (i₁, k₁, _) (i₂, k₂, _) => Key.lt k₁ k₂ || (k₁ == k₂ && i₁ > i₂)
  es.foldl (init := (#[], #[])) fun (ks, vs) (_, k, v) =>
    if ks.back?.any (· == k) then (ks, vs) else (ks.push k, vs.push v)

/-- The index of `k` in the sorted array `ks`. -/
def findIdx? (ks : Array κ) (k : κ) : Option Nat :=
  go 0 ks.size
where
  go (lo hi : Nat) : Option Nat :=
    if _ : lo < hi then
      let mid := (lo + hi) / 2
      if h : mid < ks.size then
        let k' := ks[mid]
        if Key.lt k' k then go (mid + 1) hi
        else if Key.lt k k' then go lo mid
        else some mid
      else
        none
    else
      none
  termination_by hi - lo

/-- The value at index `j` of values given for some keys, or `default` if `vs` is empty. -/
@[inline] def valAt (vs : Array α) (j : Nat) : α :=
  if vs.isEmpty then default else vs[j]!

def findOwned? (m : ImportedDeclKeyedMap κ α) (k : κ) : Option α := do
  if m.ownedKeys.isEmpty then none
  let i ← m.consts.findConstModIdxCached? (Key.declName k)
  let j ← findIdx? m.ownedKeys[i]! k
  return valAt m.ownedVals[i]! j

/--
Assembles the imported entries of all modules, given in module order as keys and values (or no
values if they are all `default`): those owned by a module, as returned by `sortOwned`, at the
module's index, and the remaining ones, of which later ones override earlier ones.
-/
public def ofModules (consts : ImportedConsts ConstantInfo) (owned : Array (Array κ × Array α))
    (foreign : Array (Array κ × Array α)) : ImportedDeclKeyedMap κ α := Id.run do
  let mut m : ImportedDeclKeyedMap κ α := {
    consts, ownedKeys := owned.map (·.1), ownedVals := owned.map (·.2) }
  for (ks, vs) in foreign do
    for h : j in [0:ks.size] do
      m := { m with foreign := m.foreign.insert ks[j] (valAt vs j) }
  return m

/--
Specialization of `ofModules` for sets. Keep one sorted key array per module and read foreign
keys directly from the summaries, avoiding intermediate pairs of key and value arrays.
-/
@[inline] public def ofModules' {σ : Type} (consts : ImportedConsts ConstantInfo)
    (ownedKeys : Array (Array κ)) (summaries : Array σ) (foreignKeys : σ → Array κ) :
    ImportedDeclKeyedMap κ Unit := Id.run do
  let mut foreign : PHashMap κ Unit := {}
  for s in summaries do
    for k in foreignKeys s do
      foreign := foreign.insert k ()
  return { consts, ownedKeys, ownedVals := .replicate ownedKeys.size #[], foreign }

omit [Key κ] in
public theorem ofModules'_eq_ofModules {σ : Type} (consts : ImportedConsts ConstantInfo)
    (ownedKeys : Array (Array κ)) (summaries : Array σ) (foreignKeys : σ → Array κ) :
    ofModules' consts ownedKeys summaries foreignKeys =
      ofModules consts (ownedKeys.map (·, #[])) (summaries.map fun s => (foreignKeys s, #[])) := by
  simp only [ofModules', ofModules, Array.forIn_map]
  simp [Function.comp_def, Array.map_const', Std.Legacy.Range.size, valAt]
  -- Only the foreign map changes in the two nested loops of `ofModules`.
  let withForeign (foreign : PHashMap κ Unit) : ImportedDeclKeyedMap κ Unit :=
    { consts, ownedKeys, ownedVals := .replicate ownedKeys.size #[], foreign }
  symm
  refine Array.foldl_hom withForeign ?_
  intro _ s
  -- The indexed loop visits the keys in array order.
  have keys (ks : Array κ) :
      (List.range' 0 ks.size).attach.map (fun i => ks[i.val]'(by simpa using i.property)) =
        ks.toList := by
    apply List.ext_getElem <;> simp
  rw [← Array.foldl_toList, ← keys (foreignKeys s), List.foldl_map]
  apply List.foldl_hom withForeign
  exact fun _ _ => rfl

public def find? (m : ImportedDeclKeyedMap κ α) (k : κ) : Option α :=
  m.foreign.find? k <|> findOwned? m k

public def contains (m : ImportedDeclKeyedMap κ α) (k : κ) : Bool :=
  (find? m k).isSome

@[specialize] public def foldM [Monad m] (f : β → κ → α → m β) (init : β)
    (d : ImportedDeclKeyedMap κ α) : m β := do
  let mut b := init
  for h : i in [0:d.ownedKeys.size] do
    let vs := d.ownedVals[i]!
    for h : j in [0:d.ownedKeys[i].size] do
      let k := d.ownedKeys[i][j]
      unless d.foreign.contains k do
        b ← f b k (valAt vs j)
  d.foreign.foldlM f b

end ImportedDeclKeyedMap

/--
A map keyed by declarations, consisting of entries imported as an `ImportedDeclKeyedMap` and the
changes made since.
-/
public structure DeclKeyedMap (κ α : Type) [BEq κ] [Hashable κ] where
  imported   : ImportedDeclKeyedMap κ α := {}
  /-- The erased imported keys not in `added`. -/
  removed  : PHashSet κ := {}
  /-- The entries added since the import, overriding imported ones. -/
  added    : PHashMap κ α := {}
  deriving Inhabited

namespace DeclKeyedMap

variable {κ α : Type} [BEq κ] [Hashable κ] [ImportedDeclKeyedMap.Key κ] [Inhabited α]

public def find? (m : DeclKeyedMap κ α) (k : κ) : Option α :=
  m.added.find? k <|> if m.removed.contains k then none else m.imported.find? k

public def contains (m : DeclKeyedMap κ α) (k : κ) : Bool :=
  (m.find? k).isSome

public def insert (m : DeclKeyedMap κ α) (k : κ) (v : α) : DeclKeyedMap κ α :=
  { m with added := m.added.insert k v, removed := m.removed.erase k }

public def erase (m : DeclKeyedMap κ α) (k : κ) : DeclKeyedMap κ α :=
  { m with
    added := m.added.erase k
    removed := if m.imported.contains k then m.removed.insert k else m.removed }

@[specialize] public def foldM [Monad m] (f : β → κ → α → m β) (init : β) (d : DeclKeyedMap κ α) :
    m β := do
  let b ← d.imported.foldM (init := init) fun b k v =>
    if d.removed.contains k || d.added.contains k then pure b else f b k v
  d.added.foldlM f b

@[inline] public def fold (f : β → κ → α → β) (init : β) (d : DeclKeyedMap κ α) : β :=
  Id.run <| d.foldM (pure <| f · · ·) init

public def toList (d : DeclKeyedMap κ α) : List (κ × α) :=
  d.fold (init := []) fun l k v => (k, v) :: l

/-- Whether the map is empty, by visiting entries up to the first one. -/
public def isEmpty (d : DeclKeyedMap κ α) : Bool :=
  d.foldM (m := Except Unit) (fun _ _ _ => throw ()) () matches .ok _

end DeclKeyedMap

end Lean
