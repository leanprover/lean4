/-!
Structural recursion over an inductive predicate through an overapplied `match`.
-/

inductive Pr : Prop where
  | z
  | s : Pr → Pr

theorem Pr.over (t : Pr) : True :=
  (match t with
   | .z => fun _ : True => trivial
   | .s y => fun _ : True => over y) trivial
termination_by structural t

theorem Pr.over2 (t : Pr) (n : Nat) : n = n :=
  (match t with
   | .z => fun (m : Nat) (_ : True) => (rfl : m = m)
   | .s y => fun (m : Nat) (_ : True) => over2 y m) n trivial
termination_by structural t

inductive Ev : Nat → Prop where
  | z : Ev 0
  | ss : Ev n → Ev (n + 2)

theorem Ev.over (h : Ev n) : True :=
  (match n, h with
   | _, .z => fun _ : True => trivial
   | _, .ss h' => fun _ : True => over h') trivial
termination_by structural h

theorem Pr.over3 (t : Pr) : True :=
  match t with
  | .z => trivial
  | .s y =>
    (match y with
     | .z => fun _ : True => trivial
     | .s w => fun _ : True => over3 w) (over3 y)
termination_by structural t
