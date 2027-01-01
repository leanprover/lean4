import Lean
namespace LinkTable

structure Key where
  name : String
  deriving DecidableEq, Lean.ToExpr

def keys : List Key := by_elab
  return Lean.toExpr <| (List.range 128).map fun i => Key.mk s!"val{i}"

def resolve (xs : List Key) : List (Key × Key) :=
  xs.filterMap fun x => if xs.contains x then some (x, x) else none

abbrev valid (xs : List (Key × Key)) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.1 = b.1 ↔ a.2 = b.2

#guard resolve keys == keys.map fun x => (x, x)

#time example : valid (resolve keys) := by decide +kernel

#time example : valid (keys.map fun x => (x, x)) := by decide +kernel

end LinkTable
