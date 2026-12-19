/-!
Tests the shape of the `casesOn` eliminators built from the recursor, for recursive, indexed,
mutual, nested and `Prop`-eliminating inductive types.
-/

set_option pp.proofs true

inductive Tree (α : Type u) where
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)

/--
info: @[reducible] def Tree.casesOn.{u_1, u} : {α : Type u} →
  {motive : Tree α → Sort u_1} →
    (t : Tree α) → motive Tree.leaf → ((l : Tree α) → (x : α) → (r : Tree α) → motive (l.node x r)) → motive t :=
fun {α} {motive} t leaf node => Tree.rec leaf (fun l x r l_ih r_ih => node l x r) t
-/
#guard_msgs in
#print Tree.casesOn

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} (x : α) (xs : Vec α n) : Vec α (n + 1)

/--
info: @[reducible] def Vec.casesOn.{u_1, u} : {α : Type u} →
  {motive : (a : Nat) → Vec α a → Sort u_1} →
    {a : Nat} →
      (t : Vec α a) →
        motive 0 Vec.nil → ({n : Nat} → (x : α) → (xs : Vec α n) → motive (n + 1) (Vec.cons x xs)) → motive a t :=
fun {α} {motive} {a} t nil cons => Vec.rec nil (fun {n} x xs xs_ih => cons x xs) t
-/
#guard_msgs in
#print Vec.casesOn

mutual
inductive Even : Nat → Prop where
  | zero : Even 0
  | succ {n : Nat} (h : Odd n) : Even (n + 1)
inductive Odd : Nat → Prop where
  | succ {n : Nat} (h : Even n) : Odd (n + 1)
end

/--
info: @[reducible] def Even.casesOn : ∀ {motive_1 : (a : Nat) → Even a → Prop} {a : Nat} (t : Even a),
  motive_1 0 Even.zero → (∀ {n : Nat} (h : Odd n), motive_1 (n + 1) (Even.succ h)) → motive_1 a t :=
fun {motive_1} {a} t zero succ => Even.rec zero (fun {n} h h_ih => succ h) (fun {n} h h_ih => PUnit.unit) t
-/
#guard_msgs in
#print Even.casesOn
/--
info: @[reducible] def Odd.casesOn : ∀ {motive_2 : (a : Nat) → Odd a → Prop} {a : Nat} (t : Odd a),
  (∀ {n : Nat} (h : Even n), motive_2 (n + 1) (Odd.succ h)) → motive_2 a t :=
fun {motive_2} {a} t succ => Odd.rec PUnit.unit (fun {n} h h_ih => PUnit.unit) (fun {n} h h_ih => succ h) t
-/
#guard_msgs in
#print Odd.casesOn

mutual
inductive A where
  | base
  | ofB (b : B) (f : Nat → A)
inductive B where
  | ofA (a : A)
end

/--
info: @[reducible] def A.casesOn.{u} : {motive_1 : A → Sort u} →
  (t : A) → motive_1 A.base → ((b : B) → (f : Nat → A) → motive_1 (A.ofB b f)) → motive_1 t :=
fun {motive_1} t base ofB => A.rec base (fun b f b_ih f_ih => ofB b f) (fun a a_ih => PUnit.unit) t
-/
#guard_msgs in
#print A.casesOn
/--
info: @[reducible] def B.casesOn.{u} : {motive_2 : B → Sort u} → (t : B) → ((a : A) → motive_2 (B.ofA a)) → motive_2 t :=
fun {motive_2} t ofA => B.rec PUnit.unit (fun b f b_ih f_ih => PUnit.unit) (fun a a_ih => ofA a) t
-/
#guard_msgs in
#print B.casesOn

inductive Rose (α : Type u) where
  | node (x : α) (children : List (Rose α))

/--
info: @[reducible] def Rose.casesOn.{u_1, u} : {α : Type u} →
  {motive_1 : Rose α → Sort u_1} →
    (t : Rose α) → ((x : α) → (children : List (Rose α)) → motive_1 (Rose.node x children)) → motive_1 t :=
fun {α} {motive_1} t node =>
  Rose.rec (fun x children children_ih => node x children) PUnit.unit (fun head tail head_ih tail_ih => PUnit.unit) t
-/
#guard_msgs in
#print Rose.casesOn

inductive Wrap where
  | mk (f : {n : Nat} → Fin (n + 1) → Wrap) (g : [Inhabited Nat] → Nat)

/--
info: @[reducible] def Wrap.casesOn.{u} : {motive : Wrap → Sort u} →
  (t : Wrap) →
    ((f : {n : Nat} → Fin (n + 1) → Wrap) → (g : [Inhabited Nat] → Nat) → motive (Wrap.mk @f @g)) → motive t :=
fun {motive} t mk => Wrap.rec (fun f g f_ih => mk @f @g) t
-/
#guard_msgs in
#print Wrap.casesOn

inductive MyOr (a b : Prop) : Prop where
  | inl (h : a)
  | inr (h : b)

/--
info: @[reducible] def MyOr.casesOn : ∀ {a b : Prop} {motive : MyOr a b → Prop} (t : MyOr a b),
  (∀ (h : a), motive (MyOr.inl h)) → (∀ (h : b), motive (MyOr.inr h)) → motive t :=
fun {a b} {motive} t inl inr => MyOr.rec (fun h => inl h) (fun h => inr h) t
-/
#guard_msgs in
#print MyOr.casesOn
