/-!
Regression test for #16925: specializing a computed field's `_override` implementation produced a
declaration that was inlined in the base phase, exposing a mismatch between `cases` on the
inductive and on its `_impl` type and thus miscompiling the match.
-/

class Weight (α : Type) where
  weight : α → Nat

instance natWeight : Weight Nat := ⟨fun n => n⟩

inductive Cell (α : Type) (w : Weight α) (z : Nat) where
  | blank
  | bar
  | letter (x : α)
with
  @[computed_field] wt : (α : Type) → (w : Weight α) → (z : Nat) → Cell α w z → Nat
    | _, _, z, .blank => z
    | _, _, z, .bar => z
    | _, w, _, .letter x => w.weight x

def weightOf (c : Cell Nat natWeight 0) : Nat :=
  Cell.wt Nat natWeight 0 c

@[noinline] def step (n : Nat) : Nat := n

def total (c : Cell Nat natWeight 0) (n : Nat) : Nat :=
  let d : Cell Nat natWeight 0 := match c with
    | .blank => .bar
    | .bar => .blank
    | .letter _ => c
  let p := step n
  Cell.wt Nat natWeight 0 d + p

def isZero (n : Nat) : Bool := total (.letter n) 0 == 0

#guard total (.letter 5) 0 == 5
#guard isZero 5 == false
#guard weightOf (.letter 7) == 7

/-! No computed field override (constructor, `casesOn` or field) may be a specialization candidate. -/

set_option trace.Compiler.specialize.candidate true in
def useAll (b : Bool) (c : Cell Nat natWeight 0) (n : Nat) : Cell Nat natWeight 0 × Nat :=
  let c' : Cell Nat natWeight 0 := if b then .letter n else .blank
  let k := match c with
    | .letter x => x
    | .bar => 1
    | .blank => 2
  (c', Cell.wt Nat natWeight 0 c' + k)

#guard (useAll true .bar 3).2 == 4
#guard (useAll false (.letter 5) 3).2 == 5
