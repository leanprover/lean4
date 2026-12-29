import Lean
import Std.WP
import Std.Tactic.Do

set_option sym.debug true

/-! Tests for `vcgen +jp`. A shared tail after an `if` or a `match` makes the do-elaborator emit a
join point `__do_jp`. `+jp` proves the tail once and closes each jump against that proof, instead of
unfolding the tail at each jump. Ported from `mvcgenJPs.lean`. -/

open Lean Order Meta Elab Tactic Sym Std WP

set_option grind.warning false
set_option experimental.vcgen true

def ifs_pure (n : Nat) : Id Nat := do
  let mut x := 0
  if n > 0 then x := x + 1 else x := x + 2
  if n > 1 then x := x + 3 else x := x + 4
  if n > 2 then x := x + 1 else x := x + 2
  if n > 3 then x := x + 1 else x := x + 2
  if n > 4 then x := x + 1 else x := x + 2
  if n > 5 then x := x + 1 else x := x + 2
  return x

theorem ifs_pure_triple : ⦃ True ⦄ ifs_pure n ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [ifs_pure] with finish

def difs_pure (n : Nat) : Id Nat := do
  let mut x := 0
  if h : n > 0 then x := x + 1 else x := x + 2
  if h : n > 1 then x := x + 3 else x := x + 4
  if h : n > 2 then x := x + 1 else x := x + 2
  if h : n > 3 then x := x + 1 else x := x + 2
  if h : n > 4 then x := x + 1 else x := x + 2
  if h : n > 5 then x := x + 1 else x := x + 2
  return x

theorem difs_pure_triple : ⦃ True ⦄ difs_pure n ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [difs_pure] with finish

def matches_pure (f : Nat → Option Nat) : Id Nat := do
  let mut x := 0
  match f 0 with | some y => x := x + y + 1 | none => x := x + 2
  match f 1 with | some y => x := x + y + 1 | none => x := x + 2
  match f 2 with | some y => x := x + y + 1 | none => x := x + 2
  match f 3 with | some y => x := x + y + 1 | none => x := x + 2
  match f 4 with | some y => x := x + y + 1 | none => x := x + 2
  match f 5 with | some y => x := x + y + 1 | none => x := x + 2
  return x

theorem matches_pure_triple : ⦃ True ⦄ matches_pure f ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [matches_pure] with finish

def dmatches_pure (f : Nat → Option Nat) : Id Nat := do
  let mut x := 0
  match h : f 0 with | some y => x := x + (cast (congrArg (fun _ => Nat) h) y) + 1 | none => x := x + 2
  match h : f 1 with | some y => x := x + (cast (congrArg (fun _ => Nat) h) y) + 1 | none => x := x + 2
  match h : f 2 with | some y => x := x + (cast (congrArg (fun _ => Nat) h) y) + 1 | none => x := x + 2
  match h : f 3 with | some y => x := x + (cast (congrArg (fun _ => Nat) h) y) + 1 | none => x := x + 2
  match h : f 4 with | some y => x := x + (cast (congrArg (fun _ => Nat) h) y) + 1 | none => x := x + 2
  match h : f 5 with | some y => x := x + (cast (congrArg (fun _ => Nat) h) y) + 1 | none => x := x + 2
  return x

theorem dmatches_pure_triple : ⦃ True ⦄ dmatches_pure f ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [dmatches_pure] with finish

def mixed_matches_pure (f : Nat → Option Nat) : Id Nat := do
  let mut x := 0
  match h : f 0, f 10 with | some y, some z => x := x + (cast (congrArg (fun _ => Nat) h) y) + z + 1 | _, some _ => x := x + 2 | _, _ => x := x + 1
  match h : f 1, f 11 with | some y, some z => x := x + (cast (congrArg (fun _ => Nat) h) y) + z + 1 | _, some _ => x := x + 2 | _, _ => x := x + 1
  match h : f 2, f 12 with | some y, some z => x := x + (cast (congrArg (fun _ => Nat) h) y) + z + 1 | _, some _ => x := x + 2 | _, _ => x := x + 1
  match h : f 3, f 13 with | some y, some z => x := x + (cast (congrArg (fun _ => Nat) h) y) + z + 1 | _, some _ => x := x + 2 | _, _ => x := x + 1
  match h : f 4, f 14 with | some y, some z => x := x + (cast (congrArg (fun _ => Nat) h) y) + z + 1 | _, some _ => x := x + 2 | _, _ => x := x + 1
  match h : f 5, f 15 with | some y, some z => x := x + (cast (congrArg (fun _ => Nat) h) y) + z + 1 | _, some _ => x := x + 2 | _, _ => x := x + 1
  return x

theorem mixed_matches_pure_triple : ⦃ True ⦄ mixed_matches_pure f ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [mixed_matches_pure] with finish

def if_state (f : Nat → Bool) : StateM Nat Nat := do
  let mut x := 0
  if f 0 then x := x + 1 else x := x + 2
  if f 1 then x := x + 1 else x := x + 2
  if f 2 then x := x + 1 else x := x + 2
  if f 3 then x := x + 1 else x := x + 2
  if f 4 then x := x + 1 else x := x + 2
  if f 5 then x := x + 1 else x := x + 2
  return x

theorem if_state_triple : ⦃ fun _ => True ⦄ if_state f ⦃ fun r => ⌜r > 0⌝ ⦄ := by
  vcgen +jp [if_state] with finish

def matches_state (f : Nat → Option Nat) : StateM Nat Nat := do
  let mut x := 0
  match f 0 with | some y => x := x + y + 1 | none => x := x + 2
  match f 1 with | some y => x := x + y + 1 | none => x := x + 2
  match f 2 with | some y => x := x + y + 1 | none => x := x + 2
  match f 3 with | some y => x := x + y + 1 | none => x := x + 2
  match f 4 with | some y => x := x + y + 1 | none => x := x + 2
  match f 5 with | some y => x := x + y + 1 | none => x := x + 2
  return x

theorem matches_state_triple : ⦃ fun _ => True ⦄ matches_state f ⦃ fun r => ⌜r > 0⌝ ⦄ := by
  vcgen +jp [matches_state] with finish

def set42 : StateM Nat Unit := set 42

@[spec]
theorem set42_triple : ⦃ fun _ => True ⦄ set42 ⦃ fun _ s => ⌜s > 13⌝ ⦄ := by
  vcgen [set42]

def mixed_matches_state (f : Nat → Option Nat) : StateM Nat Nat := do
  set 42
  let mut x := 0
  match h : f 0, f 10 with
  | some y, some z =>
    set y
    set42
    x := x + (cast (congrArg (fun _ => Nat) h) y) + z + 1
  | _, some _ =>
    x := x + 2
  | _, _ =>
    x := x + (← get)
  match h : f 1, f 11 with
  | some y, some z =>
    set y
    x := x + (cast (congrArg (fun _ => Nat) h) y) + z + 1
  | _, some _ =>
    set42
    x := x + 2
  | _, _ =>
    x := x + (← get)
  return x

theorem mixed_matches_state_triple : ⦃ fun _ => True ⦄ mixed_matches_state f ⦃ fun r => ⌜r > 0⌝ ⦄ := by
  vcgen +jp [mixed_matches_state] with finish

def early_return (f : Nat → Option Nat) : Id Nat := do
  let mut x := 1
  match f 0 with | some _ => return x | none => x := x + 1
  match f 1 with | some y => x := x + y + 1 | none => return x
  match f 2 with | some y => x := x + y + 1 | none => x := x + 1
  return x

theorem early_return_triple : ⦃ True ⦄ early_return f ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [early_return] with finish

-- Two mutable variables: the join carries several join-argument equalities.
def multi_mut (f : Nat → Option Nat) : Id Nat := do
  let mut x := 0
  let mut y := 1
  match f 0 with | some z => x := x + z; y := y + x | none => y := y + 2
  match f 1 with | some z => x := x + z + y | none => x := x + y
  return x + y

theorem multi_mut_triple : ⦃ True ⦄ multi_mut f ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [multi_mut] with finish

-- The shared tail performs an effect, so the join RHS applies specs under the
-- precondition hypothesis that the jumps provide.
def monadic_tail (f : Nat → Option Nat) : StateM Nat Nat := do
  let mut x := 1
  match f 0 with | some y => x := x + y | none => x := x + 2
  set x
  match f 1 with | some y => x := x + y | none => x := x + 2
  set x
  return x

theorem monadic_tail_triple : ⦃ fun _ => True ⦄ monadic_tail f ⦃ fun r => ⌜r > 0⌝ ⦄ := by
  vcgen +jp [monadic_tail] with finish

-- Literal and successor patterns produce a `Nat.casesOn`-shaped matcher.
def literal_patterns (n m : Nat) : Id Nat := do
  let mut x := 1
  match n with | 0 => x := x + 1 | k+1 => x := x + k + 2
  match m with | 0 => x := x + 1 | k+1 => x := x + k + 2
  return x

theorem literal_patterns_triple : ⦃ True ⦄ literal_patterns n m ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [literal_patterns] with finish

-- A split nested inside an alt: both branches of the inner `if` jump to the outer join point,
-- so its precondition has one disjunct per branch of the inner `if`.
def nested_split (f : Nat → Option Nat) : Id Nat := do
  let mut x := 0
  match f 0 with
  | some y => if y > 0 then x := x + y else x := x + 1
  | none => x := x + 2
  match f 1 with
  | some y => if y > 0 then x := x + y else x := x + 1
  | none => x := x + 2
  return x

theorem nested_split_triple : ⦃ True ⦄ nested_split f ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [nested_split] with finish

-- The `none` alt throws: its jump is dead code behind `throw`, so the precondition of the join
-- point has no disjunct for it.
def throwing (f : Nat → Option Nat) : ExceptT String (StateM Nat) Nat := do
  let mut x := 1
  match f 0 with | some y => x := x + y | none => throw "none"
  match f 1 with | some y => x := x + y | none => x := x + 2
  return x

theorem throwing_triple :
    ⦃ fun _ => True ⦄ throwing f ⦃ fun r => ⌜r > 0⌝; estack⟨fun _ _ => True⟩ ⦄ := by
  vcgen +jp [throwing] with finish

-- A `for` loop inside an alt has a loop invariant whose local context contains the alt's `y`.
-- The jump's payload closes over `y`, so it re-scopes the invariant over `y` as well.
def loop_in_alt (f : Nat → Option Nat) : Id Nat := do
  let mut x := 1
  match f 0 with
  | some y => for _ in [0:y] do x := x + 1
  | none => x := x + 2
  match f 1 with | some z => x := x + z | none => x := x + 2
  return x

theorem loop_in_alt_triple : ⦃ True ⦄ loop_in_alt f ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [loop_in_alt] invariants
  | inv1 y _ => fun _ _ x => ⌜x > 0 ∧ y ≤ y⌝
  with finish

-- The join RHS starts in the state of each jump: the payloads record `s = 5`, so the join RHS
-- can use the `set 5` before the split.
def set_before (b : Bool) : StateM Nat Nat := do
  set 5
  let mut x := 0
  if b then x := 1 else x := 2
  let s ← get
  return s + x

theorem set_before_triple : ⦃ fun _ => True ⦄ set_before b ⦃ fun r => ⌜r ≥ 6⌝ ⦄ := by
  vcgen +jp [set_before] with finish

-- The branches write different states, so each disjunct records its own state.
def set_in_branch (b : Bool) : StateM Nat Nat := do
  let mut x := 0
  if b then set 1; x := 1 else set 2; x := 2
  let s ← get
  return s + x

theorem set_in_branch_triple : ⦃ fun _ => True ⦄ set_in_branch b ⦃ fun r => ⌜r ≥ 2⌝ ⦄ := by
  vcgen +jp [set_in_branch] with finish

-- The precondition constrains the initial state, which is still the state at each jump.
def read_after (b : Bool) : StateM Nat Nat := do
  let mut x := 0
  if b then x := 1 else x := 2
  let s ← get
  return s + x

theorem read_after_triple : ⦃ fun s => ⌜s > 3⌝ ⦄ read_after b ⦃ fun r => ⌜r ≥ 5⌝ ⦄ := by
  vcgen +jp [read_after] with finish

-- One join point with five jumps: the `else if` chain disjoins five payloads in one `?H`.
def wide (x : Nat) : StateM Nat Nat := do
  let mut y := 0
  if x = 0 then y := 2
  else if x = 1 then y := 3
  else if x = 2 then y := 4
  else if x = 3 then y := 5
  else y := 6
  let s ← get
  return y + s

theorem wide_triple : ⦃ fun _ => True ⦄ wide x ⦃ fun r => ⌜r > 1⌝ ⦄ := by
  vcgen +jp [wide] with finish

-- The jump arguments are reduced, and the `__r : PUnit` parameter of the join point gets no
-- equation.
/--
trace: case vc1
b : Nat → Bool
s₀ s✝¹ : Nat
a✝ : s✝¹ = s₀
x✝ : PUnit
s✝ : Nat
h✝¹ : ∃ z, s✝ = s₀ + z ∧ (b 0 = true ∧ z = 1 ∨ ¬b 0 = true ∧ z = 2)
h✝ : b 1 = true
⊢ s₀ + 2 ≤ s✝ + 1

case vc2
b : Nat → Bool
s₀ s✝¹ : Nat
a✝ : s✝¹ = s₀
x✝ : PUnit
s✝ : Nat
h✝¹ : ∃ z, s✝ = s₀ + z ∧ (b 0 = true ∧ z = 1 ∨ ¬b 0 = true ∧ z = 2)
h✝ : ¬b 1 = true
⊢ s₀ + 2 ≤ s✝ + 2
-/
#guard_msgs in
example (b : Nat → Bool) (s₀ : Nat) :
    ⦃fun s => s = s₀⦄ (do
      if b 0 then modify (· + 1) else modify (· + 2)
      if b 1 then modify (· + 1) else modify (· + 2) : StateM Nat Unit)
    ⦃fun _ s => s₀ + 2 ≤ s⦄ := by
  vcgen +jp
  trace_state
  all_goals grind

-- A join point nested in a branch of another one: the inner `__do_jp` and `__do_jp_spec` are
-- `let`s in the context of the jumps to the outer join point.
def nested (b c : Bool) : Id Nat := do
  let mut y := 0
  if b then
    if c then y := 1 else y := 2
    y := y + 1
  else y := 5
  return y

theorem nested_triple : ⦃ True ⦄ nested b c ⦃ fun r => r > 0 ⦄ := by
  vcgen +jp [nested] with finish

-- A `match` join point nested in a `match` alternative, with state.
def match_in_match (o p : Option Nat) : StateM Nat Nat := do
  let mut y := 0
  match o with
  | some n =>
    match p with
    | some m => y := n + m + 1
    | none => y := n + 1
    modify (· + y)
  | none => y := 5
  let s ← get
  return y + s

theorem match_in_match_triple :
    ⦃ fun _ => True ⦄ match_in_match o p ⦃ fun r => ⌜r > 0⌝ ⦄ := by
  vcgen +jp [match_in_match] with finish

-- The join point above a split `match` is kept by `root_match.eq_2` and shared by `vcgen +jp`.
def root_match (x : Nat) (b : Bool) : StateM Nat Nat := do
  let mut y := 0
  match x with
  | 0 => y := 1
  | _ + 1 => if b then y := 2 else y := 3
  let s ← get
  return y + s

/--
trace: case vc1
k : Nat
b : Bool
s✝ : Nat
x✝¹ : PUnit
x✝ s : Nat
h✝ : s = s✝ ∧ (b = true ∧ x✝ = 2 ∨ ¬b = true ∧ x✝ = 3)
⊢ 0 < x✝ + s
-/
#guard_msgs in
example : ⦃fun _ => True⦄ root_match (k + 1) b ⦃fun r => ⌜r > 0⌝⦄ := by
  vcgen +jp [root_match]
  trace_state
  all_goals grind

-- `vcgen +jp [chain16]` unfolds `chain16` through a spec made from its unfold equation, whose right
-- side is the whole program. Making the spec keeps its join points, so the cost stays within a
-- tenth of the default heartbeats for 16 `if`s.
def chain16 (c : Nat → Bool) : StateM Nat Unit := do
  let mut x ← get
  if c 0 then x := x + 0 else x := x + (0 + 1)
  if c 1 then x := x + 0 else x := x + (0 + 1)
  if c 2 then x := x + 0 else x := x + (0 + 1)
  if c 3 then x := x + 0 else x := x + (0 + 1)
  if c 4 then x := x + 0 else x := x + (0 + 1)
  if c 5 then x := x + 0 else x := x + (0 + 1)
  if c 6 then x := x + 0 else x := x + (0 + 1)
  if c 7 then x := x + 0 else x := x + (0 + 1)
  if c 8 then x := x + 0 else x := x + (0 + 1)
  if c 9 then x := x + 0 else x := x + (0 + 1)
  if c 10 then x := x + 0 else x := x + (0 + 1)
  if c 11 then x := x + 0 else x := x + (0 + 1)
  if c 12 then x := x + 0 else x := x + (0 + 1)
  if c 13 then x := x + 0 else x := x + (0 + 1)
  if c 14 then x := x + 0 else x := x + (0 + 1)
  if c 15 then x := x + 0 else x := x + (0 + 1)
  set x

set_option maxHeartbeats 20000 in
example : ⦃fun s => s = s₀⦄ chain16 c ⦃fun _ s => s₀ ≤ s⦄ := by
  vcgen +jp [chain16] with finish

/-! ## Inlined callees that end in a branch

After `simp only` inlines `pick`, its `if` is followed by the rest of `usePick`, and `vcgen +jp`
proves that rest once for both branches. In `pickChain c 16`, sixteen such rests are nested, so
proving each rest once per branch would exceed the heartbeat limit. -/

def pick (c : Bool) : StateM Nat Nat := if c then pure 1 else pure 2
def pickD (n : Nat) : StateM Nat Nat := if h : n < 3 then pure (Fin.mk n h).val else pure n
def pickC (c : Bool) : StateM Nat Nat := bif c then pure 1 else pure 2

def usePick (p : StateM Nat Nat) : StateM Nat Nat := do
  let v ← p
  set v
  return v + 1

example : ⦃ fun _ => True ⦄ usePick (pick c) ⦃ fun r s => r = s + 1 ∧ s ≤ 2 ⦄ := by
  simp only [usePick, pick]
  vcgen +jp with finish

example : ⦃ fun _ => True ⦄ usePick (pickD n) ⦃ fun r s => r = s + 1 ∧ s = n ⦄ := by
  simp only [usePick, pickD]
  vcgen +jp with finish

example : ⦃ fun _ => True ⦄ usePick (pickC c) ⦃ fun r s => r = s + 1 ∧ s ≤ 2 ⦄ := by
  simp only [usePick, pickC]
  vcgen +jp with finish

def pickChain (c : Nat → Bool) : Nat → StateM Nat Nat
  | 0 => pure 0
  | n + 1 => do
    let v ← pick (c n)
    set v
    let w ← pickChain c n
    return v + w

set_option maxHeartbeats 20000 in
example : ⦃ fun _ => True ⦄ pickChain c 16 ⦃ fun r _ => r ≤ 32 ⦄ := by
  simp only [pickChain, pick]
  vcgen +jp with finish

/-! A jump passes `r`, and the hypothesis `r = n` from the postcondition of `peek` rewrites the value
in the join point's precondition to `n`. -/

def peek : StateM Nat Nat := get

@[spec] theorem peek_spec (n : Nat) : ⦃ fun s => s = n ⦄ peek ⦃ fun r s => r = n ∧ s = n ⦄ := by
  vcgen [peek] with finish

def pickPeek (b : Bool) : StateM Nat Nat := do
  let r ← peek
  let mut y := 0
  if b then y := r
  return y

/--
trace: case vc1
b : Bool
n s✝² : Nat
a✝ : s✝² = n
r s✝¹ : Nat
left✝ : r = n
right✝ : s✝¹ = n
x✝¹ : PUnit
x✝ s✝ : Nat
h✝ : s✝ = n ∧ (b = true ∧ x✝ = n ∨ ¬b = true ∧ x✝ = 0)
⊢ x✝ = 0 ∨ x✝ = n
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (b : Bool) (n : Nat) : ⦃ fun s => s = n ⦄ pickPeek b ⦃ fun r _ => r = 0 ∨ r = n ⦄ := by
  vcgen +jp [pickPeek]
  trace_state
  all_goals sorry

/-! The value of a join point can be any function term. `vcgen` eta-reduces `fun x => store x`, the
join point of `store_const`, to the constant `store`. -/

def store (x : Nat) : StateM Nat Unit := do
  set x
  set (x + 1)

def storeAt (v x : Nat) : StateM Nat Unit := do
  set (v + x)
  set (v + x + 1)

def store_const (v : Nat) : StateM Nat Unit := do
  let s ← get
  let x ← if 0 < s then pure (s + v) else pure v
  store x

example : ⦃ fun _ => True ⦄ store_const v ⦃ fun _ s => v < s ⦄ := by
  vcgen +jp [store_const, store]
  case vc1 => grind
  done

def store_partial_app (v : Nat) : StateM Nat Unit := do
  let s ← get
  let x ← if 0 < s then pure (s + v) else pure v
  storeAt v x

example : ⦃ fun _ => True ⦄ store_partial_app v ⦃ fun _ s => v + v < s ⦄ := by
  vcgen +jp [store_partial_app, storeAt]
  case vc1 => grind
  done

-- The continuation is a local variable.
def store_fvar (k : Nat → StateM Nat Unit) (v : Nat) : StateM Nat Unit := do
  let s ← get
  let x ← if 0 < s then pure (s + v) else pure v
  k x

example (k : Nat → StateM Nat Unit)
    (hk : ∀ x, ⦃ fun _ => True ⦄ k x ⦃ fun _ s => x < s ⦄) :
    ⦃ fun _ => True ⦄ store_fvar k v ⦃ fun _ s => v ≤ s ⦄ := by
  vcgen +jp [store_fvar, hk]
  case vc1 => grind
  done

-- Three splits in a row, each with a partial application as its continuation.
def chain₁ (v x : Nat) : StateM Nat Unit := do
  let y ← if x < 10 then pure (x + v) else pure v
  storeAt v y

def chain₂ (v x : Nat) : StateM Nat Unit := do
  let y ← if x < 20 then pure (x + v) else pure v
  chain₁ v y

def chain₃ (v x : Nat) : StateM Nat Unit := do
  let y ← if x < 30 then pure (x + v) else pure v
  chain₂ v y

example : ⦃ fun _ => True ⦄ chain₃ v x ⦃ fun _ s => v + v < s ⦄ := by
  vcgen +jp [chain₃, chain₂, chain₁, storeAt]
  case vc1 => grind
  done

-- A join point whose value is another join point.
example (b c : Bool) :
    ⦃ fun _ => True ⦄
    (have __vcgen_jp1 := store
     have __vcgen_jp2 := __vcgen_jp1
     if b then (if c then __vcgen_jp1 1 else __vcgen_jp2 2) else __vcgen_jp2 3 : StateM Nat Unit)
    ⦃ fun _ s => s < 5 ⦄ := by
  vcgen +jp [store]
  case vc1 => grind
  done

-- A join point without parameters.
example (b : Bool) (Q : Nat → Prop) (hQ : Q 4) :
    ⦃ fun _ => True ⦄
    (have __vcgen_jp := store 3
     if b then (do set 1; __vcgen_jp) else (do set 2; __vcgen_jp) : StateM Nat Unit)
    ⦃ fun _ s => Q s ⦄ := by
  vcgen +jp [store]
  case vc1 => exact hQ
  done

-- The type `Cont` hides that `__vcgen_jp` is a function, so `vcgen` unfolds it at each jump.
def Cont := Nat → StateM Nat Unit

example (b : Bool) (Q : Nat → Prop) (h₂ : Q 2) (h₃ : Q 3) :
    ⦃ fun _ => True ⦄
    (have __vcgen_jp : Cont := fun x => store x
     if b then (show Nat → StateM Nat Unit from __vcgen_jp) 1
     else (show Nat → StateM Nat Unit from __vcgen_jp) 2 : StateM Nat Unit)
    ⦃ fun _ s => Q s ⦄ := by
  vcgen +jp [store]
  case vc1 => exact h₂
  case vc2 => exact h₃
  done
