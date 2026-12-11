module

import all Lean.ConstTrie

/-!
`ImportedConsts.mergeModuleTreesLazyAndRestrict` also restricts lazily merged constant prefix trees
to a subset of the modules: lookups and iteration agree with merging only the trees of these modules,
also when the depth limit for sharing nodes is hit.
-/

open Lean

def mod₀ := #[`a, `a.b, `a.b.c, `x.y.z, `p]
def mod₁ := #[`a.b.d, `a.e, `x.y.z, `x.w, `q, `a]
def mod₂ := #[`a.b.c.f, `x.y, `r, `a.b]
def mod₃ := #[`a.b.c, `a.b.c.f.g, `s, `x.y.z]

def trees : Array (Nat × ConstTrie Nat) :=
  #[mod₀, mod₁, mod₂, mod₃].mapIdx fun i names =>
    (i, ConstTrie.ofArrays names (names.map fun _ => i))

def allNames := (mod₀ ++ mod₁ ++ mod₂ ++ mod₃ ++ #[`missing, `a.missing, `a.b.c.f.g.h])

/-- Picks the entry of the last module to make the choice among duplicates observable. -/
def resolve (es : Array (Nat × Nat)) : Option (Nat × Nat) := es.back?

def check (keep : Nat → Bool) (depth : Nat) : Bool :=
  -- the tree to restrict has to be built for the same `keep`
  let full : ImportedConsts Nat := { tree := ImportedConsts.mergeLazy (some keep) resolve .anonymous trees }
  let restricted := full.restrictLazy keep resolve depth
  let expected := ImportedConsts.mergeModuleTreesLazy (trees.filter (keep ·.1)) resolve
  allNames.all (fun n => restricted.findEntry? n == expected.findEntry? n) &&
    restricted.toArray == expected.toArray &&
    -- the tree itself is unaffected by `keep`
    full.toArray == (ImportedConsts.mergeModuleTreesLazy trees resolve).toArray

def subsets : List (Nat → Bool) :=
  (List.range 16).map fun mask i => mask >>> i % 2 == 1

#guard subsets.all fun keep => (List.range 6).all fun depth => check keep depth
#guard subsets.all fun keep => check keep 32

def full := ImportedConsts.mergeModuleTreesLazy trees resolve

#guard allNames.all fun n => (full.findEntry? n).isSome == (trees.any (·.2.find? n |>.isSome))

/-- The restriction to the modules satisfying `keep`. -/
def restricted (keep : Nat → Bool) :=
  (ImportedConsts.mergeModuleTreesLazyAndRestrict trees resolve keep).2

#guard subsets.all fun keep =>
  let (full', restricted') := ImportedConsts.mergeModuleTreesLazyAndRestrict trees resolve keep
  let expected := ImportedConsts.mergeModuleTreesLazy (trees.filter (keep ·.1)) resolve
  allNames.all (fun n => restricted'.findEntry? n == expected.findEntry? n &&
    full'.findEntry? n == full.findEntry? n)

-- a name of a dropped module is not found
#guard ((restricted (· != 0)).find? `p).isNone
#guard ((restricted (· != 0)).findEntry? `a) == some (1, 1)
#guard (full.findEntry? `a) == some (1, 1)
#guard ((restricted (· == 0)).findEntry? `a) == some (0, 0)
