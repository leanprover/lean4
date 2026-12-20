module

/-!
Tests for `backward.dsimp.preventMistypedInstances`: after a definitional rewrite of an argument, `simp` and
`dsimp` check the instance arguments whose types depend on it at `.instances` transparency.
A resynthesized instance is adopted when it is defeq to the old one at `.implicit`
transparency; otherwise the rewrite of the argument is refused.

The check is enabled explicitly so that the tests are independent of the option's default,
which differs between toolchain branches.
-/

-- The defaults that the strict instance checks will have once they are enabled.
set_option backward.isDefEq.preventMistypedInstances true
set_option backward.dsimp.preventMistypedInstances true

set_option backward.dsimp.preventMistypedInstances true

class X (n : Nat)

@[implicit_reducible]
def natZero := 0

instance instXNatZero : X natZero where

theorem natZero_def : natZero = 0 := rfl

def g (m : Nat) [X m] : Nat := m + 1

theorem g_eq {m} [X m] : g m = m + 1 := by
  simp [g]

/-!
Refusal: there is no `X 0` instance, so the rewrite `natZero ↦ 0` inside `g` is refused with a
warning. `g_eq` then still applies, and the goal closes.
-/

/--
warning: The simplifier did not simplify the argument
  natZero
to
  0
inside
  g natZero
because the instance argument
  instXNatZero
would then not have the expected type at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

/-!
Adoption: `Y` has instances for both `natZeroY` and `0`, and they are defeq at `.implicit`
transparency. The rewrite goes through with the resynthesized instance, silently (the trace
shows the adoption).
-/

class Y (n : Nat)

@[implicit_reducible]
def natZeroY := 0

instance instYNatZeroY : Y natZeroY where
instance instY0 : Y 0 where

theorem natZeroY_def : natZeroY = 0 := rfl

def gY (m : Nat) [Y m] : Nat := m + 1

theorem gY_eq {m} [Y m] : gY m = m + 1 := by
  simp [gY]

/--
trace: [Meta.Tactic.simp.mistypedInstances] adopted resynthesized instance in
      gY natZeroY
    old instance
      instYNatZeroY
    new instance
      instY0
-/
#guard_msgs in
set_option trace.Meta.Tactic.simp.mistypedInstances true in
example : gY natZeroY = 1 := by
  simp only [natZeroY_def, gY_eq]

/-!
Standalone `dsimp` refuses the rewrite inside `g` but performs it elsewhere.
-/

/--
warning: The simplifier did not simplify the argument
  natZero
to
  0
inside
  g natZero
because the instance argument
  instXNatZero
would then not have the expected type at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : g natZero = natZero + 1 := by
  dsimp only [natZero_def]
  exact g_eq

/-!
`warning.simp.mistypedInstance := false` silences the warning; the refusal still happens.
-/

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

/-!
A class marked `@[tolerate_mistyped_instances]` is exempt: the rewrite goes through unchecked as in the
old behavior, producing the stale term `@gZ 0 instZNatZeroZ`. Since the class is also exempt
from the strict assignment check in `isDefEq`, `gZ_eq` still applies (the instance assignment
is checked at `.implicit`, where `natZeroZ` unfolds), and the goal closes silently.

The attribute is a backward compatibility feature, and each use logs a warning. The test runner
sets `linter.all false`, so the test turns the warning on.
-/

/--
warning: `tolerate_mistyped_instances` is a backward compatibility feature and will be removed in the future

Note: This linter can be disabled with `set_option linter.deprecated.tolerateMistypedInstances false`
-/
#guard_msgs in
set_option linter.deprecated.tolerateMistypedInstances true in
@[tolerate_mistyped_instances]
class Z (n : Nat)

@[implicit_reducible]
def natZeroZ := 0

instance instZNatZeroZ : Z natZeroZ where

theorem natZeroZ_def : natZeroZ = 0 := rfl

def gZ (m : Nat) [Z m] : Nat := m + 1

theorem gZ_eq {m} [Z m] : gZ m = m + 1 := by
  simp [gZ]

#guard_msgs in
example : gZ natZeroZ = 1 := by
  simp only [natZeroZ_def, gZ_eq]

/-!
The attribute can be applied retroactively and locally; outside the section, `X` is strict
again. `linter.deprecated.tolerateMistypedInstances` disables the warning.
-/

section
#guard_msgs in
set_option linter.deprecated.tolerateMistypedInstances true in
set_option linter.deprecated.tolerateMistypedInstances false in
attribute [local tolerate_mistyped_instances] X

#guard_msgs in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

end

/--
warning: The simplifier did not simplify the argument
  natZero
to
  0
inside
  g natZero
because the instance argument
  instXNatZero
would then not have the expected type at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

/-!
Only classes can be marked.
-/

/--
error: invalid `tolerate_mistyped_instances`, `Nat.add` is not a class
-/
#guard_msgs in
attribute [tolerate_mistyped_instances] Nat.add

/-!
Propositional classes are exempt by default, without the attribute; same behavior as above.
-/

class P (n : Nat) : Prop

@[implicit_reducible]
def natZeroP := 0

instance instPNatZeroP : P natZeroP where

theorem natZeroP_def : natZeroP = 0 := rfl

def gP (m : Nat) [P m] : Nat := m + 1

theorem gP_eq {m} [P m] : gP m = m + 1 := by
  simp [gP]

#guard_msgs in
example : gP natZeroP = 1 := by
  simp only [natZeroP_def, gP_eq]

/-!
The same for a class whose result sort is written through an abbreviation of `Prop`. The test uses
`dsimp`, which runs the same check of instance arguments but builds no proof.
-/

abbrev MyProp := Prop

class PA (n : Nat) : MyProp

instance instPANatZeroP : PA natZeroP where

def gPA (m : Nat) [PA m] : Nat := m + 1

/-- trace: ⊢ gPA 0 = 1 -/
#guard_msgs in
example : gPA natZeroP = 1 := by
  dsimp only [natZeroP_def]
  trace_state
  rfl

/-!
With `simp`, the exemption lets `simp` rewrite as well, but `simp` then builds a congruence lemma
for `gPA` that casts the instance argument, and the kernel rejects the proof because of #17207
(`mkEqNDRec` does not reduce the result sort `MyProp` of the motive). Once #17207 is fixed, this
example compiles, and the expected message below must become empty.
-/

theorem gPA_eq {m} [PA m] : gPA m = m + 1 := by
  simp [gPA]

/--
error: (kernel) application type mismatch
  gPA m
argument has type
  PA m✝
but function has type
  [PA m] → Nat
-/
#guard_msgs in
example : gPA natZeroP = 1 := by
  simp only [natZeroP_def, gPA_eq]

/-!
`backward.dsimp.preventMistypedInstances := false` restores the old behavior: the stale term `@g 0 instXNatZero`
is produced, `g_eq` no longer applies, and the goal remains open.
-/

/--
error: unsolved goals
⊢ g 0 = 1
-/
#guard_msgs in
set_option backward.dsimp.preventMistypedInstances false in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

/-!
Instance families: only the codomain of the type of an instance family is held to `.instances`
transparency, its binder types to `.implicit`. The rewrite `natZero ↦ 0` changes only the binder
type `Fin natZero` of the family `h`, so `dsimp` keeps it, although no instance of
`∀ _ : Fin 0, W` exists. (The family is an explicit argument, because a local instance needs
forward dependencies. `backward.dsimp.preventMistypedInstances` checks explicit arguments of class type as well.)
-/

class W where

def hW (n : Nat) (_ : ∀ _ : Fin n, W) : Nat := n

example (h : ∀ _ : Fin natZero, W) : hW natZero h = natZero := by
  dsimp only [natZero_def]
  guard_target =ₛ hW 0 h = 0
  rfl

/-!
An instance argument that `dsimp` adopted is checked again after `dsimp` puts back the argument
that its type depends on. `dsimp` adopts `instCAll 0` for `CA natZero`, but then puts `natZero`
back, because `DA 0` has no instance. Afterwards `dsimp` adopts `instCAll natZero` again, so that
the type of the instance argument matches.
-/

class CA (n : Nat) where

instance instCAll (n : Nat) : CA n where

class DA (n : Nat) where

instance instDANatZero : DA natZero where

def fA (n : Nat) [CA n] [DA n] : Nat := n

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : fA natZero = natZero := by
  dsimp only [natZero_def]
  guard_target =ₛ @fA natZero (instCAll natZero) instDANatZero = 0
  rfl

/-!
`dsimp` never puts back instance arguments. With `+instances`, `dsimp` rewrites the instance
argument `myInstK` to `instCKNat`. The type of the local instance `h` depends only on that instance
argument, and no replacement for `h` is definitionally equal to it, so `dsimp` keeps `h` mistyped
and reports that in a trace message.
-/

class CK (α : Type) where
  val : Nat

instance instCKNat : CK Nat := ⟨1⟩

set_option warn.classDefReducibility false in
def myInstK : CK Nat := ⟨1⟩

theorem myInstK_eq : myInstK = instCKNat := rfl

class DK (α : Type) [CK α] where

instance instDK (α : Type) [CK α] : DK α where

def fK (α : Type) [CK α] [DK α] : Nat := 0

/--
trace: [Meta.Tactic.simp.mistypedInstances] kept a mistyped instance argument in
      @fK Nat myInstK h
    instance argument
      h
    has type
      @DK Nat myInstK
    but is expected to have type
      @DK Nat instCKNat
    because simp could not put back any argument that its type depends on
-/
#guard_msgs in
set_option pp.explicit true in
set_option trace.Meta.Tactic.simp.mistypedInstances true in
example (h : @DK Nat myInstK) : @fK Nat myInstK h = 0 := by
  dsimp +instances only [myInstK_eq]
  guard_target =ₛ @fK Nat instCKNat h = 0
  rfl
