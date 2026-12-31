import Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

/-!
Which annotation shows and reports a verification condition of `vcgen` when several annotations, or
an annotation and the code after it, compete for it.
-/

open Std.WP Lean.Order
--^ collectDiagnostics

/-! The code after an `assert` does not belong to the `assert`. -/

def assertThenReturn (x : Nat) : Id Nat
    ensures r => r = x + 1 := do
  assert x < 5
   --^ $/lean/plainGoal
  return x
   --^ $/lean/plainGoal

def assertThenPure (x : Nat) : Id Nat
    ensures r => r = x + 1 := do
  assert x = x
  pure x

def assertInState (x : Nat) : StateM Nat Nat
    ensures r s => r = s := do
  assert s => s = x
   --^ $/lean/plainGoal
  set (x + 1)
  pure x

/-! The code after a nested `do` block does not belong to a `return` of the block. -/

def nestedReturn (x : Nat) : Id Nat
    ensures r => r = x + 1 := do
  let y ← (do return x : Id Nat)
  pure (y + y)

/-! Two branches that return the same value each own the verification condition of their branch. -/

def sameReturn (c : Bool) : Id Nat
    ensures r => c = true ∧ r = 0 := do
  if c then
    return 0
  else
    return 0

/-! A nested `by` block shows its own goal only. -/

def nestedBy (n : Nat) (h : 0 < n) : Id { m : Nat // 0 < m }
    ensures r => r.val = n + 1 := do
  return ⟨n, by omega⟩
   --^ $/lean/plainGoal
              --^ $/lean/plainGoal

/-! The annotations of a definition without a contract show no goals. -/

def plain (n : Nat) : Id Nat := do
  let mut i := n
  while i > 0
      invariant exit => if exit then i = 0 else True
       --^ $/lean/plainGoal
      decreasing i
       --^ $/lean/plainGoal
    do
    i := i - 1
  return i

theorem plain_spec (n : Nat) : ⦃True⦄ plain n ⦃fun r => r = 0⦄ := by
  vcgen [plain] with finish

/-! An `invariants` alternative for a loop with a `decreasing` clause shows the verification
conditions of the invariant, and not those of the code after the loop. -/

set_option vcgen.notes true in
def countdown (n : Nat) : Id Nat := do
  let mut i := n
  while i > 0
      decreasing i
    do
    i := i - 1
  return i

theorem countdown_spec (n : Nat) : ⦃True⦄ countdown n ⦃fun r => r = 0 ∧ r ≤ n⦄ := by
  vcgen [countdown] invariants
  · WhileInvariant.ofInvariantAndBreak (fun i => i ≤ n) (fun i => i = 0)
 --^ $/lean/plainGoal
  with finish

set_option vcgen.notes true in
def find (xs : Array Nat) : Id Nat := do
  let mut i := 0
  while i < xs.size
      decreasing xs.size - i
    do
    if xs[i]! = 0 then return i
    i := i + 1
  return xs.size

theorem find_spec (xs : Array Nat) : ⦃True⦄ find xs ⦃fun r => r ≤ xs.size⦄ := by
  vcgen [find] invariants
  · WhileInvariant.mk fun _ i => i ≤ xs.size
 --^ $/lean/plainGoal
  with finish
