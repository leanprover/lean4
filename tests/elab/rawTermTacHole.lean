import Lean
/-! Tests `?(tac) : T` holes in raw terms: the tactic is parsed with Lean's tactic parser as part
of the raw term, and run after parsing, as for `by`. -/

open Lean Elab

/-! ## Tactics -/

theorem one : ∀ n : Nat, n + 0 = n := raw⟦ fun n : @Nat =>
  (?(simp) : (@Eq.{1} @Nat (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) n 0) n)) ⟧

-- a tactic sequence
theorem seq : True ∧ True := raw⟦ (?(constructor; trivial; trivial) : (@And @True @True)) ⟧

-- over several lines, with bullets
theorem lines : True ∧ True := raw⟦
  (?(constructor
     · trivial
     · trivial) : (@And @True @True)) ⟧

-- nested parentheses, and a `)` in a string, which do not end the tactic
/-- trace: ) -/
#guard_msgs in
theorem str : True := raw⟦ (?(trace ")"; exact (id (id trivial))) : @True) ⟧

-- a `)` in a comment
theorem cmt : True := raw⟦ (?(trivial -- )
  ) : @True) ⟧

-- holes in the local context of the binders above them
theorem ctx : ∀ p : Prop, p → p := raw⟦ fun (p : Prop) (h : p) => (?(exact h) : p) ⟧

/-! ## Errors, at their position -/

/--
@ +1:37...38
error: cannot parse tactic: unknown tactic
-/
#guard_msgs (positions := true) in
theorem badSyntax : True := raw⟦ (?(nonsense ]) : @True) ⟧

/--
@ +1:47...48
error: expected `)` after the tactics of `?(…)`
-/
#guard_msgs (positions := true) in
theorem unterminated : True := raw⟦ (?(trivial : @True) ⟧

/--
@ +1:30...31
error: missing type annotation for this hole, use `?(tac) : T`
-/
#guard_msgs (positions := true) in
theorem noType : True := raw⟦ ?(trivial) ⟧

/--
@ +1:35...41
error: Tactic `decide` proved that the proposition
  1 = 2
is false
-/
#guard_msgs (positions := true) in
theorem failing : 1 = 2 := raw⟦ (?(decide) : (@Eq.{1} @Nat 1 2)) ⟧

/--
@ +1:42...53
error: unsolved goals
case left
⊢ True

case right
⊢ True
-/
#guard_msgs (positions := true) in
theorem unsolved : True ∧ True := raw⟦ (?(constructor) : (@And @True @True)) ⟧

-- byte positions after non-ASCII characters
/--
@ +1:69...75
error: Expected type must not contain free variables
  x = x + 1

Hint: Use the `+revert` option to automatically clean up and revert free variables
-/
#guard_msgs (positions := true) in
theorem afterUnicode : ∀ x : Nat, x = x + 1 := raw⟦ λ x : @Nat => (?(decide) :
  (@Eq.{1} @Nat x (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) x 1))) ⟧

/-! ## A raw term that is not from the file -/

/-- info: [simp; trivial] -/
#guard_msgs in
#eval show MetaM Unit from do
  let r ← RawTerm.parse "(?(simp; trivial) : @True)"
  logInfo m!"{r.tacHoles.map (·.tac)}"
