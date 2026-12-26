module

import Lean

/-! Run with `lean KernelReduction.lean`. The timed kernel check walks nested trees,
then checks parent references in a growing map. Vary the entry count to scale both passes. -/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Tree where
  | leaf (n : Nat)
  | branch (children : List Tree)
  deriving Lean.ToExpr

mutual
  def valid : Tree → Bool
    | .leaf n => n != 0
    | .branch ts => validAll ts

  def validAll : List Tree → Bool
    | [] => true
    | t :: ts => valid t && validAll ts
end

structure Entry where
  key : String
  parent : String
  body : Tree
  deriving Lean.ToExpr

-- Materialize the input as constructor terms before asking the kernel to check it.
def input : List Entry := by_elab
  let key (i : Nat) := s!"node_{i}"
  return Lean.toExpr <| (List.range 460).map fun i =>
    let children := (List.range 6).map fun j =>
      Tree.branch [.leaf (6 * i + j + 1), .leaf (j + 1)]
    Entry.mk (key (i + 1)) (key (i / 2)) (.branch children)

-- Compare the shared prefixes byte by byte in the kernel.
def cmp (a b : String) : Ordering :=
  compare a.toByteArray.data.toList b.toByteArray.data.toList

def resolved (xs : List Entry) : Bool :=
  let initial := (∅ : Std.TreeMap String Bool cmp).insert "node_0" true
  (xs.foldlM (fun (seen : Std.TreeMap String Bool cmp) (x : Entry) =>
    if seen[x.parent]? == some true then some (seen.insert x.key true) else none) initial).isSome

#time example : (input.all (fun x => valid x.body) && resolved input) = true := by decide +kernel
