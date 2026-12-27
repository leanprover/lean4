/-!
Tests that dependent elimination in `cases` solves an index equation `b x = t`, where `b` is a
chain of constructors and projections of one-field structures applied to a variable `x`, by the
definitional change of variables `x := b⁻¹ t`, in the same way it solves `x = t`.
-/

structure Box (α : Type) where
  val : α

inductive IsZero : Nat → Prop
  | mk : IsZero 0

inductive OfFun : Box Nat → Prop
  | mk (f : Unit → Box Nat) : OfFun (f ())

-- Projection of a one-field structure: `b := ⟨0⟩`.
example (b : Box Nat) (h : IsZero b.val) : b = ⟨0⟩ := by
  cases h
  rfl

-- Constructor of a one-field structure: `n := (f ()).val`.
example (n : Nat) (h : OfFun ⟨n⟩) : ∃ f : Unit → Box Nat, n = (f ()).val := by
  cases h with
  | mk f => exact ⟨f, rfl⟩

-- A chain of both.
structure Box2 (α : Type) where
  val : Box α

example (b : Box2 Nat) (h : IsZero b.val.val) : b = ⟨⟨0⟩⟩ := by
  cases h
  rfl

-- Rewrapping the projection of `x` folds: `y := x` rather than `y := ⟨x.val⟩`.
inductive Same : Nat → Nat → Prop
  | mk (n : Nat) : Same n n

/--
trace: case mk
x : Box Nat
⊢ x = x
-/
#guard_msgs in
example (x y : Box Nat) (h : Same x.val y.val) : x = y := by
  cases h
  trace_state
  rfl

-- No folding across different parameters: `⟨x.val⟩ : Tagged 1` is not `x : Tagged 0`.
structure Tagged (n : Nat) where
  val : Nat

/--
trace: case mk
x : Tagged 0
⊢ x = { val := { val := x.val }.val }
-/
#guard_msgs in
example (x : Tagged 0) (y : Tagged 1) (h : Same x.val y.val) : x = ⟨y.val⟩ := by
  cases h
  trace_state
  rfl

-- Constructors of one-constructor-one-field inductives, not declared as a structure, are
-- inverted, too.
inductive Wrap where
  | mk : Nat → Wrap

/--
trace: case mk
⊢ Wrap.mk 0 = Wrap.mk 0
-/
#guard_msgs in
example (w : Wrap) (h : IsZero w.1) : w = .mk 0 := by
  cases h
  trace_state
  rfl

-- Classes are not inverted: that would replace the local instance by a plain variable.
class Origin (α : Type) where
  origin : α

inductive IsOne : Nat → Prop
  | mk : IsOne 1

/--
error: Dependent elimination failed: Failed to solve equation
  inst.1 = 1
-/
#guard_msgs in
example [inst : Origin Nat] (h : IsOne Origin.origin) : inst = ⟨1⟩ := by
  cases h

-- An equation left over after an inversion is reported as it stands.
inductive Pair : Nat → Nat → Prop
  | mk : Pair 0 2

/--
error: Dependent elimination failed: Failed to solve equation
  f { val := 0 }.val = 2
-/
#guard_msgs in
example (b : Box Nat) (f : Nat → Nat) (h : Pair b.val (f b.val)) : False := by
  cases h

-- If a variable occurs in two different indices of the target, no change of variable can help.
inductive Occurs (b : Box Nat) : Box Nat → Prop
  | mk (f : Box Nat → Box Nat) : Occurs b (f b)

/--
error: Dependent elimination failed: Failed to solve equation
  { val := b.val } = f✝ b
-/
#guard_msgs in
example (b : Box Nat) (h : Occurs b ⟨b.val⟩) : False := by
  cases h

-- `rcases` and `obtain` also invert.
example (b : Box Nat) (h : IsZero b.val) : b = ⟨0⟩ := by
  obtain ⟨⟩ := h
  rfl

-- The inversion happens before `whnf`, so `cases` substitutes the other side as written, as for a
-- plain variable.
inductive IsFive : Nat → Prop
  | mk : IsFive 5

inductive IsSucc : Nat → Prop
  | mk (n : Nat) : IsSucc (n + 1)

/--
trace: case mk
p : Box Nat → Prop
hp : p { val := 5 }
⊢ p { val := 5 }
-/
#guard_msgs in
set_option pp.natLit true in
example (b : Box Nat) (p : Box Nat → Prop) (hp : p b) (h : IsFive b.val) : p ⟨5⟩ := by
  cases h
  trace_state
  exact hp

/--
trace: case mk
p : Box Nat → Prop
n✝ : Nat
hp : p { val := n✝ + 1 }
⊢ True
-/
#guard_msgs in
example (b : Box Nat) (p : Box Nat → Prop) (hp : p b) (h : IsSucc b.val) : True := by
  cases h
  trace_state
  trivial

-- A chain that appears only after `whnf` is inverted, too.
def myVal (b : Box Nat) : Nat := b.val

example (b : Box Nat) (h : IsZero (myVal b)) : b = ⟨0⟩ := by
  cases h
  rfl

/-!
The following tests record where the inversion before `whnf` gives a different result than `whnf`
followed by the cancellation of constructors or by the substitution of a variable.
-/

-- `whnf` would reduce both sides of `ι n✝ = ⟨m⟩` to constructor applications, and `cases` could
-- then cancel the constructors and keep `m`. Because the inversion happens first, `cases`
-- replaces `m` and `n` by `(ι n✝).obj`.
structure LocQ where
  obj : Nat

def ι (n : Nat) : LocQ := ⟨n⟩

inductive R : LocQ → LocQ → Prop
  | id (n : Nat) : R (ι n) (ι n)

/--
trace: case id
n✝ : Nat
⊢ (ι n✝).obj = (ι n✝).obj
-/
#guard_msgs in
example (m n : Nat) (r : R ⟨m⟩ ⟨n⟩) : m = n := by
  cases r
  trace_state
  rfl

-- `whnf` would reduce `idQ q✝` to the variable `q✝`, and `cases` could then substitute `q✝` and
-- keep `m`. Because the inversion happens first, `cases` replaces `m` and `n` by `(idQ q✝).obj`.
def idQ (q : LocQ) : LocQ := q

inductive RId : LocQ → LocQ → Prop
  | id (q : LocQ) : RId (idQ q) (idQ q)

/--
trace: case id
q✝ : LocQ
⊢ (idQ q✝).obj = (idQ q✝).obj
-/
#guard_msgs in
example (m n : Nat) (r : RId ⟨m⟩ ⟨n⟩) : m = n := by
  cases r
  trace_state
  rfl

-- `whnf` would reduce `id x✝` to the variable `x✝`, and `cases` could then substitute `x✝` and
-- keep `m` and `j`. Because the inversion happens first, `cases` replaces `m` by `(id x✝).val`,
-- and with it `j`.
inductive DepId : (b : Box Nat) → Fin b.val → Prop
  | mk (x : Box Nat) (i : Fin x.val) : DepId (id x) i

/--
trace: case mk
x✝ : Box Nat
i✝ : Fin x✝.val
⊢ ↑i✝ < (id x✝).val
-/
#guard_msgs in
example (m : Nat) (j : Fin m) (h : DepId ⟨m⟩ j) : j.val < m := by
  cases h
  trace_state
  exact Fin.isLt _

-- `whnf` would reduce `id n✝ = b.val` to `n✝ = b.val`, and `cases` could then substitute `n✝` and
-- after that `b := f ()`. Because the inversion happens first, `cases` substitutes
-- `b := ⟨id n✝⟩` and cannot solve the second equation.
inductive OfId (f : Unit → Box Nat) : Nat → Box Nat → Prop
  | mk (n : Nat) : OfId f (id n) (f ())

/--
error: Dependent elimination failed: Failed to solve equation
  { val := id n✝ } = f ()
-/
#guard_msgs in
example (b : Box Nat) (f : Unit → Box Nat) (h : OfId f b.val b) : b = f () := by
  cases h
  rfl

-- Because the inversion happens before `whnf`, `cases` does not reduce the other side.
def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

inductive IsCount : Nat → Prop
  | mk : IsCount (count 600)

example (n : Nat) (h : IsCount n) : n = count 600 := by
  cases h
  rfl

example (b : Box Nat) (h : IsCount b.val) : b = ⟨count 600⟩ := by
  cases h
  rfl

-- If one side of the equation is a free variable, `cases` only tries to substitute that variable
-- and does not invert the other side. Here, `cases` cannot substitute `y`, because `x` depends on
-- it.
structure DepCell (n : Nat) where
  val : Nat

/--
error: Dependent elimination failed: Failed to solve equation
  x.val = y
-/
#guard_msgs in
example (y : Nat) (x : DepCell y) (p : DepCell y → Prop) (hp : p x) (h : Same y x.val) : True := by
  cases h
  trivial

-- If the same side is not syntactically a variable, `cases` inverts.
def idN (n : Nat) : Nat := n

/--
trace: case mk
y : Nat
p : DepCell y → Prop
hp : p { val := idN y }
⊢ True
-/
#guard_msgs in
example (y : Nat) (x : DepCell y) (p : DepCell y → Prop) (hp : p x) (h : Same (idN y) x.val) :
    True := by
  cases h
  trace_state
  trivial

-- The other side must not depend on the variable, also not through the types of its variables.
-- Then `cases` tries the other side.
structure Plain where
  val : Nat

def PlainOf (_ : Box Nat) := Plain

example (b : Box Nat) (y : PlainOf b) (h : Same y.val b.val) : b.val = y.val := by
  cases h
  rfl

/--
error: Dependent elimination failed: Failed to solve equation
  b.1 = g y
-/
#guard_msgs in
example (b : Box Nat) (y : Fin b.val) (g : Fin b.val → Nat) (h : Same (g y) b.val) : False := by
  cases h

-- The parameters of the chain must not depend on the variable either.
structure DepBox (n : Nat) where
  val : Nat

inductive OfDepFun (n : Nat) : DepBox n → Prop
  | mk (f : Unit → DepBox n) : OfDepFun n (f ())

/--
error: Dependent elimination failed: Failed to solve equation
  { val := x } = f✝ ()
-/
#guard_msgs in
example (x : Nat) (h : OfDepFun x ⟨x⟩) : False := by
  cases h

-- Auxiliary declarations of recursive definitions are not inverted.
inductive SameBox (α : Type) : Box α → Box α → Type
  | mk (x : Box α) : SameBox α x x

partial def myRec (n : Nat) : Nat := by
  have : ∀ (y : Box2 (Nat → Nat)), SameBox (Nat → Nat) y.val ⟨myRec⟩ → Nat := by
    intro y h
    cases h
    exact 0
  exact n

-- Equation lemmas do not invert, so they keep the equation of the discriminant as a hypothesis,
-- and `simp` and `rw` can use them.
def matchVal (b : Box Nat) (fuel : Nat) : Nat :=
  match b.val, fuel with
  | 0, _ => 0
  | _, 0 => 1
  | n + 1, k + 1 => matchVal ⟨n⟩ k

/-- info: matchVal.eq_1 (b : Box Nat) (fuel_1 : Nat) (h : b.val = 0) : matchVal b fuel_1 = 0 -/
#guard_msgs in
#check matchVal.eq_1

example (b : Box Nat) (k : Nat) (h : b.val = 0) : matchVal b k = 0 := by
  simp [matchVal, h]
