import Lean

/-!
Tests that `match` splitters are theorems eliminating into `Prop`, that the `psplitter`
definitions are used when splitting a goal that is not a proposition, and that matchers without
overlapping or named patterns serve as their own splitters (#11252).
-/

def f : List Nat → Nat
  | [] => 0
  | [_] => 1
  | _ => 2

theorem f_le (xs : List Nat) : f xs ≤ 2 := by
  unfold f
  split <;> omega

/--
info: private theorem f.match_1.splitter : ∀ (motive : List Nat → Prop) (x : List Nat),
  (∀ (_ : Unit), motive []) →
    (∀ (head : Nat), motive [head]) →
      (∀ (x : List Nat), (x = [] → False) → (∀ (head : Nat), x = [head] → False) → motive x) → motive x
-/
#guard_msgs in
#print sig f.match_1.splitter

/-! Splitting in code uses the `psplitter`, which can eliminate into any universe. -/

def T : List Nat → Type
  | [] => Nat
  | [_] => String
  | _ => Bool

def t (xs : List Nat) : T xs := by
  unfold T
  split
  · exact (0 : Nat)
  · exact "one"
  · exact true

def describe (xs : List Nat) : String := by
  have x := t xs
  unfold T at x
  split at x
  · exact s!"nat {x}"
  · exact s!"string {x}"
  · exact s!"bool {x}"

/-- info: ["nat 0", "string one", "bool true"] -/
#guard_msgs in
#eval [describe [], describe [1], describe [1, 2]]

def bound (xs : List Nat) : Fin (f xs + 1) := by
  unfold f
  split
  · exact 0
  · exact 1
  · exact 2

/-- info: [0, 1, 2] -/
#guard_msgs in
#eval [(bound []).val, (bound [1]).val, (bound [1, 2]).val]

/--
info: private def f.match_1.psplitter.{u_1} : (motive : List Nat → Sort u_1) →
  (x : List Nat) →
    (Unit → motive []) →
      ((head : Nat) → motive [head]) →
        ((x : List Nat) → (x = [] → False) → (∀ (head : Nat), x = [head] → False) → motive x) → motive x
-/
#guard_msgs in
#print sig f.match_1.psplitter

/-!
Without overlapping patterns, the splitter is an alias of the matcher. It must not be the matcher
itself: Well-founded recursion would refine recursive calls through the matcher, losing the
substitutions that `split` performs in the alternatives. (Reduced from a failure in
`Std.Tactic.BVDecide`.)
-/

inductive E : Nat → Type
  | lit (n : Nat) : E w
  | bin (l r : E w) : E w
  | app (l : E w) (r : E v) : E (w + v)

def g (c : Nat) (e : E w) : Nat :=
  match e with
  | .lit n => n + c
  | .bin l r => g c l + g c r
  | .app l r => g c l + g c r

theorem g_nonneg (c : Nat) : ∀ (e : E w), g c e ≥ 0 := by
  intro e
  generalize hres : g c e = res
  unfold g at hres
  split at hres
  · omega
  · next l r =>
    have := g_nonneg c l
    omega
  · omega
termination_by e => sizeOf e

def m : List Nat → Nat
  | [] => 0
  | _ :: _ => 1

theorem m_le (xs : List Nat) : m xs ≤ 1 := by
  unfold m
  split <;> omega

def m' (xs : List Nat) : Fin (m xs + 1) := by
  unfold m
  split
  · exact 0
  · exact 1

/--
info: private theorem m.match_1.splitter : ∀ (motive : List Nat → Prop) (x : List Nat),
  (∀ (_ : Unit), motive []) → (∀ (head : Nat) (tail : List Nat), motive (head :: tail)) → motive x
-/
#guard_msgs in
#print sig m.match_1.splitter

/-! Generating the equations does not generate the splitters. -/

def p : Nat → Nat
  | 0 => 1
  | n => n

open Lean Meta in
/-- info: (true, false, false) -/
#guard_msgs in
#eval show MetaM _ from do
  let eqns ← Match.getEquationsFor `p.match_1
  let env ← getEnv
  let base := mkPrivateName env `p.match_1
  return (env.contains eqns.eqnNames[0]!, env.contains (base ++ `splitter),
    env.contains (base ++ `psplitter))

/-! Generating a splitter does not generate the equations. -/

def q : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n => n

open Lean Meta in
/-- info: (true, false) -/
#guard_msgs in
#eval show MetaM _ from do
  let splitter ← Match.getSplitter `q.match_1 [Level.zero]
  let env ← getEnv
  return (env.contains splitter.name, env.contains (mkPrivateName env `q.match_1 ++ `eq_1))
