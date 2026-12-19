/-!
Regression test for #15987: the `rfl` proof of a structural equation lemma whose right-hand side
is a recursive call must not make the kernel compare the arguments of the two calls, here
`x =?= x * 1103515245 % 5`, which reduces `x * 1103515245` with a free `x`.
-/

def f : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f n ((x * 1103515245) % 5)

-- Still an `rfl` proof (hence `@[backward_defeq]`): `Eq.refl` of the unfolded left-hand side, with
-- `defeqCongr` so that the kernel compares it lazily with the statement.
/--
info: @[backward_defeq] theorem f.eq_2 : ∀ (x n : Nat), f n.succ x = f n (x * 1103515245 % 5) :=
fun x n =>
  defeqCongr
    (Eq.refl
      ((Nat.rec ⟨f._f Nat.zero PUnit.unit, PUnit.unit⟩ (fun n n_ih => ⟨f._f n.succ n_ih, n_ih⟩) n).1
        (x * 1103515245 % 5)))
-/
#guard_msgs in
set_option pp.proofs true in
#print f.eq_2

example : f 1 7 = 0 := by sym => cbv

example : f 1 7 = f 0 (7 * 1103515245 % 5) := by rw [f.eq_2]

def l : List Nat → Nat → Nat
  | [], x => x
  | _ :: xs, x => l xs ((x * 1103515245) % 5)

example : l [1, 2] 7 = 0 := by sym => cbv

example (y x : Nat) (xs : List Nat) : l (y :: xs) x = l xs (x * 1103515245 % 5) := by
  rw [l.eq_2]

-- Nested inductive: the unfolding goes through the auxiliary `brecOn` of the nested type.
inductive T where
  | leaf : T
  | node : List T → T

mutual
def sz : T → Nat → Nat
  | .leaf, x => x
  | .node ts, x => szs ts ((x * 1103515245) % 5)
def szs : List T → Nat → Nat
  | [], x => x
  | t :: ts, x => szs ts ((sz t x * 1103515245) % 5)
end

/--
info: @[backward_defeq] theorem szs.eq_2 : ∀ (x : Nat) (t : T) (ts : List T),
  szs (t :: ts) x = szs ts (sz t x * 1103515245 % 5) :=
fun x t ts =>
  defeqCongr
    (Eq.refl
      (⟨T.rec ⟨sz._f T.leaf PUnit.unit, PUnit.unit⟩ (fun a a_ih => ⟨sz._f (T.node a) a_ih, a_ih⟩)
                ⟨szs._f [] PUnit.unit, PUnit.unit⟩
                (fun head tail head_ih tail_ih => ⟨szs._f (head :: tail) ⟨head_ih, tail_ih⟩, head_ih, tail_ih⟩) t,
              T.rec_1 ⟨sz._f T.leaf PUnit.unit, PUnit.unit⟩ (fun a a_ih => ⟨sz._f (T.node a) a_ih, a_ih⟩)
                ⟨szs._f [] PUnit.unit, PUnit.unit⟩
                (fun head tail head_ih tail_ih => ⟨szs._f (head :: tail) ⟨head_ih, tail_ih⟩, head_ih, tail_ih⟩) ts⟩.2.1
        (⟨T.rec ⟨sz._f T.leaf PUnit.unit, PUnit.unit⟩ (fun a a_ih => ⟨sz._f (T.node a) a_ih, a_ih⟩)
                      ⟨szs._f [] PUnit.unit, PUnit.unit⟩
                      (fun head tail head_ih tail_ih => ⟨szs._f (head :: tail) ⟨head_ih, tail_ih⟩, head_ih, tail_ih⟩) t,
                    T.rec_1 ⟨sz._f T.leaf PUnit.unit, PUnit.unit⟩ (fun a a_ih => ⟨sz._f (T.node a) a_ih, a_ih⟩)
                      ⟨szs._f [] PUnit.unit, PUnit.unit⟩
                      (fun head tail head_ih tail_ih => ⟨szs._f (head :: tail) ⟨head_ih, tail_ih⟩, head_ih, tail_ih⟩)
                      ts⟩.1.1
              x *
            1103515245 %
          5)))
-/
#guard_msgs in
set_option pp.proofs true in
#print szs.eq_2

example : szs [.leaf, .leaf] 7 = 0 := by sym => cbv

-- Fixed parameter.
def q (k : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => q k n ((x * k * 1103515245) % 5)

/--
info: @[backward_defeq] theorem q.eq_2 : ∀ (k x n : Nat), q k n.succ x = q k n (x * k * 1103515245 % 5) :=
fun k x n =>
  defeqCongr
    (Eq.refl
      ((Nat.rec ⟨q._f k Nat.zero PUnit.unit, PUnit.unit⟩ (fun n n_ih => ⟨q._f k n.succ n_ih, n_ih⟩) n).1
        (x * k * 1103515245 % 5)))
-/
#guard_msgs in
set_option pp.proofs true in
#print q.eq_2

example : q 3 1 7 = 0 := by sym => cbv

-- The right-hand side does not call `a` itself: the proof stays `Eq.refl lhs`.
mutual
def a : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => b n (x + 1)
def b : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => a n (x + 1)
end

/--
info: @[backward_defeq] theorem a.eq_2 : ∀ (x n : Nat), a n.succ x = b n (x + 1) :=
fun x n => Eq.refl (a n.succ x)
-/
#guard_msgs in
set_option pp.proofs true in
#print a.eq_2
