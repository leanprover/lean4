/-!
Regression test for #17325: inductive types without large elimination get the `below`/`brecOn`
construction used for inductive predicates (eliminating into `Prop`), so that theorems about them
can be proved by structural recursion. The constructions relying on large elimination (including
the injectivity theorems, which need `noConfusion`) are skipped.
-/

inductive T.{u} (α : Sort u) : Sort u where
  | mk (x : α) (y : T α)

/--
info: inductive T.below.{u} : {α : Sort u} → {motive : T α → Prop} → T α → Prop
number of parameters: 2
constructors:
T.below.mk : ∀ {α : Sort u} {motive : T α → Prop} (x : α) (y : T α), T.below y → motive y → T.below (T.mk x y)
-/
#guard_msgs in #print T.below

/--
info: @T.brecOn : ∀ {α : Sort u_1} {motive : T α → Prop} (t : T α), (∀ (t : T α), T.below t → motive t) → motive t
-/
#guard_msgs in #check @T.brecOn

/-- error: Unknown constant `T.mk.inj` -/
#guard_msgs in #check T.mk.inj

theorem T.false {α : Sort u} : T α → False
  | .mk _ y => T.false y

/-! A non-recursive type without large elimination; it used to fail in the injectivity theorems. -/

inductive U (α : Sort u) : Sort u where
  | a
  | b (x : α)

/-- error: Unknown constant `U.b.inj` -/
#guard_msgs in #check U.b.inj

/-! The motive may depend on the (non-proof-irrelevant) value. -/

inductive Tree (α : Sort u) : Sort u where
  | leaf
  | node (x : α) (l r : Tree α)

def Tree.P {α : Sort u} : Tree α → Prop := fun _ => True

theorem Tree.dep {α : Sort u} : (t : Tree α) → Tree.P t
  | .leaf => trivial
  | .node _ l r => by have := dep l; have := dep r; trivial

/-! Indexed family -/

inductive TG {α : Sort u} (r : α → α → Sort u) : α → α → Sort u where
  | base : r a b → TG r a b
  | trans : TG r a b → TG r b c → TG r a c

theorem TG.lift {α : Sort u} {r : α → α → Sort u} {p : α → α → Prop}
    (h : ∀ a b, r a b → p a b) (htr : ∀ a b c, p a b → p b c → p a c) {a b : α} :
    TG r a b → p a b
  | .base x => h _ _ x
  | .trans x y => htr _ _ _ (lift h htr x) (lift h htr y)

def TG.Q {α : Sort u} {r : α → α → Sort u} {a b : α} : TG r a b → Prop := fun _ => True

theorem TG.q {α : Sort u} {r : α → α → Sort u} {a b : α} : (t : TG r a b) → t.Q
  | .base _ => trivial
  | .trans x y => by have := q x; have := q y; trivial

/-! Mutual -/

mutual
inductive A (α : Sort u) : Sort u
  | a
  | b (x : α) (y : B α)
inductive B (α : Sort u) : Sort u
  | c (x : α) (y : A α)
end

mutual
theorem A.t {α : Sort u} : A α → True
  | .a => trivial
  | .b _ y => B.t y
theorem B.t {α : Sort u} : B α → True
  | .c _ y => A.t y
end

/-! Nested -/

inductive L (α : Sort u) : Sort u
  | nil
  | cons (x : α) (xs : L α)

inductive Rose (α : Sort u) : Sort u
  | node (x : α) (cs : L (Rose α))

theorem Rose.t {α : Sort u} : Rose α → True
  | .node _ cs => go cs
where go : L (Rose α) → True
  | .nil => trivial
  | .cons r rs => by have := Rose.t r; have := go rs; trivial

/-! Reflexive -/

inductive W (α : Sort u) (β : α → Sort u) : Sort u
  | sup (a : α) (f : β a → W α β)

theorem W.false {α : Sort u} {β : α → Sort u} (b : ∀ a, β a) : W α β → False
  | .sup a f => W.false b (f (b a))

/-!
A motive proof for the subpattern of a named pattern can be used for the name only by proof
irrelevance, so this is rejected (as for large-eliminating types) rather than causing a kernel error.
-/

/--
error: failed to infer structural recursion:
Cannot use parameter t:
  failed to eliminate recursive application
    alias P hs y
-/
#guard_msgs in
theorem T.alias {α : Sort u} (P : T α → Prop) (hs : ∀ a t, P t → P (.mk a t)) (t : T α) : P t :=
  match t with
  | .mk a y@h:(.mk b r) => hs a (.mk b r) (h ▸ alias P hs y)
termination_by structural t

/-! At `Prop`, the named pattern works as for inductive predicates. -/

theorem T.aliasProp {α : Prop} (P : T α → Prop) (hs : ∀ a t, P t → P (.mk a t)) (t : T α) : P t :=
  match t with
  | .mk a y@h:(.mk b r) => hs a (.mk b r) (h ▸ aliasProp P hs y)
termination_by structural t
