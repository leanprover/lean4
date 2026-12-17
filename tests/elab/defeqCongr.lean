/-!
Tests for the `defeqCongr` and `defeqHere` kernel hints: the kernel checks the argument of
`defeqCongr` by walking the template against the expected type, and only uses full definitional
unfolding under `defeqHere` markers.
-/

/-! The marker sits under a binder. -/
example : (fun x : Nat => x + 0) = (fun x => x) :=
  defeqCongr ((fun x : Nat => x + 0) = (fun x => defeqHere (x + 0))) rfl

/-! The marker sits in the body of a dependent `let`; its contents refer to the `let`-variable,
whose value is available for unfolding. -/
example (n : Nat) :
    (let x := n + 0; Fin x → Fin x) = (let x := n + 0; Fin x → Fin n) :=
  defeqCongr ((let x := n + 0; Fin x → Fin x) = (let x := n + 0; Fin x → Fin (defeqHere x))) rfl

/-! Several markers, one of them in a binder type. -/
example (f : Nat → Nat) :
    (∀ v : Fin (f 1 + 0), v.val = v.val + 0) = (∀ v : Fin (f 1), v.val = v.val) :=
  defeqCongr
    ((∀ v : Fin (f 1 + 0), v.val = v.val + 0) =
      (∀ v : Fin (defeqHere (f 1 + 0)), v.val = defeqHere (v.val + 0)))
    rfl

/-! The type of the argument differs from the template by more than markers (here, a beta redex),
so the kernel falls back to ordinary definitional equality for that comparison. -/
example : (fun x : Nat => x + 0) = (fun x => x) :=
  defeqCongr ((fun x : Nat => x + 0) = (fun x => defeqHere (x + 0)))
    (@id ((fun y => y) (fun x : Nat => x + 0) = (fun x => x + 0)) rfl)

/-! Outside of markers, the template must match the expected type syntactically, even where the
two are definitionally equal. The elaborator accepts this, the kernel does not. -/
/--
error: (kernel) defeqCongr: template does not match the expected type outside of `defeqHere` markers
-/
#guard_msgs in
example : (fun x : Nat => x + 0) = (fun x => x) :=
  defeqCongr ((fun x : Nat => x + 0) = (fun x => x + 0)) rfl

/-! The template must agree with the type of the argument. -/
/--
error: (kernel) application type mismatch
-/
#guard_msgs (substring := true) in
example : (fun x : Nat => x + 0) = (fun x => x) :=
  defeqCongr ((fun x : Nat => x + 1) = (fun x => defeqHere (x + 0))) rfl

/-! The result type of `defeqCongr` is the expected type, without markers. -/
/--
info: defeqCongr ((fun x => x + 0) = fun x => defeqHere (x + 0)) rfl : (fun x => x + 0) = fun x => x
-/
#guard_msgs in
#check (defeqCongr ((fun x : Nat => x + 0) = (fun x => defeqHere (x + 0))) rfl :
  (fun x : Nat => x + 0) = (fun x => x))
