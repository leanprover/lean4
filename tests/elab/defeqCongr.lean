import Lean

/-!
Tests for the `defeqCongr` kernel hint: the kernel compares the type of the argument with the
expected type structurally, and only uses ordinary definitional unfolding where they differ.
-/

/-! The two types differ under a binder. -/
example : (fun x : Nat => x + 0) = (fun x => x) := defeqCongr rfl

/-! The two types differ in the body of a dependent `let`; the comparison there can use the value
of the `let`-variable. -/
example (n : Nat) :
    (let x := n + 0; Fin x → Fin x) = (let x := n + 0; Fin x → Fin n) :=
  defeqCongr rfl

/-! The two types differ in a binder type and in the body. -/
example (f : Nat → Nat) :
    (∀ v : Fin (f 1 + 0), v.val = v.val + 0) = (∀ v : Fin (f 1), v.val = v.val) :=
  defeqCongr rfl

def g (_a b : Nat) : Nat := b

/-! Applications with the same head whose arguments are not definitionally equal: the lazy
comparison fails, and the kernel falls back to ordinary definitional equality. -/
example : g 1 2 = g 3 2 := defeqCongr rfl

/-! Wrapping a subterm in `id` creates a mismatch, so the kernel compares the whole subterm by
ordinary unfolding. -/
example : g 1 2 = g 3 2 := defeqCongr (rfl : id (g 1 2) = g 1 2)

/-! The type of `defeqCongr a` is the expected type. -/
/--
info: defeqCongr rfl : (fun x => x + 0) = fun x => x
-/
#guard_msgs in
#check (defeqCongr rfl : (fun x : Nat => x + 0) = (fun x => x))

/-!
`N` and `Nat` differ under 40 nested `have`s, each of whose values is used twice. Ordinary kernel
unfolding takes time exponential in the nesting depth here; the lazy comparison takes linear
time. The term is built directly, since elaborating it would make the elaborator compare the
two types.
-/

abbrev N := Nat

def c (i : Nat) : Bool := i % 2 == 0

syntax "jps% " term:max num : term

macro_rules
  | `(jps% $ty $n) => do
    let rec go (i k : Nat) : Lean.MacroM (Lean.TSyntax `term) := do
      match k with
      | 0 => `(x)
      | k + 1 =>
        let idx := Lean.Syntax.mkNumLit (toString i)
        let inner ← go (i + 1) k
        `(have jp : $ty → $ty := fun x => $inner
          if c $idx then jp (x + 1) else jp (x + 2))
    `(fun (x : Nat) => $(← go 0 n.getNat))

opaque P : (Nat → Nat) → Prop
axiom p_all (f : Nat → Nat) : P f

open Lean Elab Term in
#eval show TermElabM Unit from do
  let type ← elabTerm (← `(P (jps% N 40))) none
  let value ← elabTerm (← `(p_all (jps% Nat 40))) none
  synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let value := mkApp2 (mkConst ``defeqCongr [0]) type (← instantiateMVars value)
  addDecl (.thmDecl { name := `nested_haves, levelParams := [], type, value })
