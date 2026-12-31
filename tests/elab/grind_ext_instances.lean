/-!
Tests the `extInstances` threshold, which bounds the number of extensionality theorem instances
in a branch of the search tree. See #17277.
-/

/-! Each disequality between two functions needs one instance of `funext`. -/

example (f : Nat → Nat → Nat) (a b : Nat) (h : a = b) : (fun x => f x a) = fun x => f x b := by
  grind

example (f : Nat → Nat → Nat) (a b : Nat) (h : a = b) : (fun x => f x a) = fun x => f x b := by
  grind (extInstances := 1)

/--
error: `grind` has failed after reaching the threshold `(extInstances := 0)`, use `+verbose` to obtain diagnostic information
-/
#guard_msgs in
example (f : Nat → Nat → Nat) (a b : Nat) (h : a = b) : (fun x => f x a) = fun x => f x b := by
  grind (extInstances := 0)

/-! Nested functions: two instances in the same branch. -/

example (g : Nat → Nat → Nat → Nat) (a b : Nat) (h : a = b) :
    (fun x y => g x y a) = fun x y => g x y b := by
  grind (extInstances := 2)

/--
error: `grind` has failed after reaching the threshold `(extInstances := 1)`, use `+verbose` to obtain diagnostic information
-/
#guard_msgs in
example (g : Nat → Nat → Nat → Nat) (a b : Nat) (h : a = b) :
    (fun x y => g x y a) = fun x y => g x y b := by
  grind (extInstances := 1)

/-! The threshold is per branch: each case of the conjunction needs one instance. -/

example (f : Nat → Nat → Nat) (a b c d : Nat) (h₁ : a = b) (h₂ : c = d) :
    ((fun x => f x a) = fun x => f x b) ∧ ((fun x => f x c) = fun x => f x d) := by
  grind (extInstances := 1)

/-! Other extensionality theorems are counted too. -/

example (xs ys : Array Nat) (h₁ : xs.size = ys.size) (h₂ : ∀ i (_ : i < xs.size) (_ : i < ys.size), xs[i] = ys[i]) :
    xs = ys := by
  grind (extInstances := 1)

/--
error: `grind` has failed after reaching the threshold `(extInstances := 0)`, use `+verbose` to obtain diagnostic information
-/
#guard_msgs in
example (xs ys : Array Nat) (h₁ : xs.size = ys.size) (h₂ : ∀ i (_ : i < xs.size) (_ : i < ys.size), xs[i] = ys[i]) :
    xs = ys := by
  grind (extInstances := 0)

/-! The threshold is reported in the diagnostics. -/

/--
error: `grind` failed
case grind
f : Nat → Nat → Nat
a b : Nat
h : a = b
h_1 : ¬(fun x => f x a) = fun x => f x b
⊢ False
[grind] Goal diagnostics
  [facts] Asserted facts
    [prop] a = b
    [prop] ¬(fun x => f x a) = fun x => f x b
  [eqc] False propositions
    [prop] (fun x => f x a) = fun x => f x b
  [eqc] Equivalence classes
    [eqc] {a, b}
  [limits] Thresholds reached
    [limit] maximum number of extensionality theorem instances has been reached, threshold: `(extInstances := 0)`
-/
#guard_msgs in
example (f : Nat → Nat → Nat) (a b : Nat) (h : a = b) : (fun x => f x a) = fun x => f x b := by
  grind +verbose (extInstances := 0)

/-!
The example from #17277. The hypotheses have `>>=` continuations that are lambdas of the same type.
`grind` creates a function extensionality case-split candidate for every pair of them, and each
refuted candidate produces new lambdas. The search is bounded by `extInstances`.
-/

/--
error: `grind` has failed after reaching the threshold `(extInstances := 50)`, use `+verbose` to obtain diagnostic information
-/
#guard_msgs in
example (o : Option Nat) (k : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Bool)
    (h0 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 0 = k)))) = some v0)
    (h1 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 1 = k)))) = some v1)
    (h2 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 2 = k)))) = some v2)
    (h3 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 3 = k)))) = some v3)
    (h4 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 4 = k)))) = some v4)
    (h5 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 5 = k)))) = some v5)
    (h6 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 6 = k)))) = some v6)
    (h7 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 7 = k)))) = some v7)
    (h8 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 8 = k)))) = some v8)
    (h9 : (o >>= fun x => (o >>= fun y => some (decide (x + y + 9 = k)))) = some v9) :
    v0 = v1 := by
  grind
