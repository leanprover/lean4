module

/-!
Tests for `backward.dsimp.preventMistypedInstances`: `simp` and `dsimp` refuse every definitional
rewrite after which an instance argument of an enclosing application is mistyped and has no usable
replacement. A replacement is usable if instance synthesis finds it for the expected type and it is
definitionally equal to the instance argument at `.implicit` transparency. `simp` and `dsimp`
refuse only such rewrites, and they never change an instance argument for this purpose.

The check is enabled explicitly so that the tests are independent of the option's default,
which differs between toolchain branches.
-/

-- The defaults that the strict instance checks will have once they are enabled.
set_option backward.isDefEq.preventMistypedInstances true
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
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instXNatZero
of
  g 0
would then not have the expected type
  X 0
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : g natZero = 1 := by
  simp only [natZero_def, g_eq]

/-!
A usable replacement: `Y` has instances for both `natZeroY` and `0`, and they are defeq at
`.implicit` transparency. So `simp` rewrites silently and keeps the instance argument. `gY_eq`
applies afterwards, because `isDefEq` accepts the instance argument under the same condition.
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

#guard_msgs in
set_option trace.Meta.Tactic.simp.mistypedInstances true in
example : gY natZeroY = 1 := by
  simp only [natZeroY_def, gY_eq]

#guard_msgs in
example : gY natZeroY = 1 := by
  dsimp only [natZeroY_def]
  guard_target =ₛ @gY 0 instYNatZeroY = 1
  rfl

/-!
Standalone `dsimp` refuses the rewrite inside `g` but performs it elsewhere.
-/

/--
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instXNatZero
of
  g 0
would then not have the expected type
  X 0
at `.instances` transparency, and no usable replacement instance was found.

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
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instXNatZero
of
  g 0
would then not have the expected type
  X 0
at `.instances` transparency, and no usable replacement instance was found.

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
`∀ _ : Fin 0, W` exists. (The family is an implicit argument: a local instance needs forward
dependencies, and the check skips explicit arguments.)
-/

class W where

def hW (n : Nat) {_ : ∀ _ : Fin n, W} : Nat := n

example (h : ∀ _ : Fin natZero, W) : @hW natZero h = natZero := by
  dsimp only [natZero_def]
  guard_target =ₛ @hW 0 h = 0
  rfl

/-!
## Refusal of single steps

The examples below have an instance argument without a usable replacement, so `dsimp` simplifies
the arguments again and checks the instance arguments after every step.
-/

@[reducible]
def natOne := 1

theorem natOne_def : natOne = 1 := rfl

/-!
Two arguments: only the rewrite `natZero ↦ 0` is refused. The rewrite `natOne ↦ 1` of the other
argument stays, because `X2 natZero natOne` and `X2 natZero 1` agree at `.instances` transparency.
-/

class X2 (a b : Nat)

instance instX2 : X2 natZero natOne where

def g2 (a b : Nat) [X2 a b] : Nat := a + b

/--
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instX2
of
  g2 0 1
would then not have the expected type
  X2 0 1
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : g2 natZero natOne = 1 := by
  dsimp only [natZero_def, natOne_def]
  guard_target =ₛ g2 natZero 1 = 1
  rfl

/-!
Nested applications: the two rewrites happen inside the same argument of `gS`, below `HAdd.hAdd`.
The check covers every enclosing application, and again only `natZero ↦ 0` is refused.
-/

class XS (n : Nat)

instance instXS : XS (natZero + natOne) where

def gS (m : Nat) [XS m] : Nat := m

theorem gS_eq {m} [XS m] : gS m = m := rfl

/--
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instXS
of
  gS (0 + 1)
would then not have the expected type
  XS (0 + 1)
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : gS (natZero + natOne) = 1 := by
  dsimp only [natZero_def, natOne_def]
  guard_target =ₛ gS (natZero + 1) = 1
  rfl

/-!
The same with `simp`, which simplifies the argument of `gS` with `dsimp` because the instance
argument depends on it. Afterwards `gS_eq` applies, and `natZero ↦ 0` is no longer refused.
-/

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : gS (natZero + natOne) = 1 := by
  simp only [natZero_def, natOne_def, gS_eq]

/-!
Next candidate theorem: `natZero_def` is refused, and `rewrite?` continues with `natZero_two`, for
whose result an instance exists.
-/

@[implicit_reducible]
def natZero2 := 0

theorem natZero_two : natZero = natZero2 := rfl

class XN (n : Nat)

instance instXN : XN natZero where
instance instXN2 : XN natZero2 where

def gN (m : Nat) [XN m] : Nat := m

/--
trace: [Meta.Tactic.simp.mistypedInstances] refused to rewrite
      natZero
    to
      0
    with natZero_def because the instance argument
      instXN
    of
      gN 0
    would then not have the expected type
      XN 0
    at `.instances` transparency, and no usable replacement instance was found
-/
#guard_msgs in
set_option warning.simp.mistypedInstance false in
set_option trace.Meta.Tactic.simp.mistypedInstances true in
example : gN natZero = 0 := by
  dsimp only [natZero_def, natZero_two]
  guard_target =ₛ @gN natZero2 instXN = 0
  rfl

/-!
Sibling arguments: `X3` has no instance for `0 natZeroB natZeroC`, so the rewrite of the first
argument is refused at first. After the second argument changed to `0`, `dsimp` visits the first
argument again, and now an instance exists. The rewrite of the third argument stays refused, and the
warning reports only this one.
-/

@[implicit_reducible]
def natZeroB := 0

@[implicit_reducible]
def natZeroC := 0

theorem natZeroB_def : natZeroB = 0 := rfl
theorem natZeroC_def : natZeroC = 0 := rfl

class X3 (a b c : Nat)

instance instX3 : X3 natZero natZeroB natZeroC where
instance instX3' : X3 natZero 0 natZeroC where
instance instX3'' : X3 0 0 natZeroC where

def g3 (a b c : Nat) [X3 a b c] : Nat := a + b + c

/--
warning: The simplifier did not rewrite
  natZeroC
to
  0
with natZeroC_def because the instance argument
  instX3
of
  g3 0 0 0
would then not have the expected type
  X3 0 0 0
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : g3 natZero natZeroB natZeroC = 0 := by
  dsimp only [natZero_def, natZeroB_def, natZeroC_def]
  guard_target =ₛ @g3 0 0 natZeroC instX3 = 0
  rfl

/-!
Binders: the check also covers steps below a binder. The instance argument of `gF` depends on the
whole function, and again only `natZero ↦ 0` is refused.
-/

class XF (f : Nat → Nat)

instance instXF : XF (fun x => natZero + (natOne + x)) where

def gF (f : Nat → Nat) [XF f] : Nat := f 0

/--
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instXF
of
  gF fun x => 0 + (1 + x)
would then not have the expected type
  XF fun x => 0 + (1 + x)
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example : gF (fun x => natZero + (natOne + x)) = 1 := by
  dsimp only [natZero_def, natOne_def]
  guard_target =ₛ gF (fun x => natZero + (1 + x)) = 1
  rfl

/-!
Usable replacements below a binder: the replacement for the instance argument of `gV` mentions the
bound variable, and the one for the instance argument of `gF` belongs to the rebuilt function. The
rewrite `natZeroB ↦ 0` is refused, because `XF` has no instance for its result.
-/

class XV (n m : Nat)

instance instXV (m : Nat) : XV natZero m where
instance instXV0 (m : Nat) : XV 0 m where

def gV (n m : Nat) [XV n m] : Nat := n + m

instance instXFV : XF (fun x => gV natZero x + natZeroB) where
instance instXFV0 : XF (fun x => gV 0 x + natZeroB) where

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : gF (fun x => gV natZero x + natZeroB) = 0 := by
  dsimp only [natZero_def, natZeroB_def]
  guard_target =ₛ @gF (fun x => @gV 0 x (instXV x) + natZeroB) instXFV = 0
  rfl

/-!
An argument that `simp` rewrites with a proof stays rewritten when the rewrite of another argument
is refused. Here `simp` rewrites `k + 0` with `Nat.add_zero`, and only `natZero ↦ 0` is refused.
-/

def gK (m : Nat) [X m] (k : Nat) : Nat := k

/--
warning: The simplifier did not rewrite
  natZero
to
  0
with natZero_def because the instance argument
  instXNatZero
of
  gK 0 (k + 0)
would then not have the expected type
  X 0
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
example (k : Nat) : gK natZero (k + 0) = k := by
  simp only [natZero_def, Nat.add_zero]
  guard_target =ₛ gK natZero k = k
  rfl

/-!
Two instance arguments depend on the same argument. `CA 0` has a usable replacement, but `DA 0` has
no instance, so `dsimp` refuses the rewrite and changes nothing in the application.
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
With `+instances`, `dsimp` would rewrite the instance argument `myInstK` to `instCKNat`. The type
of the local instance `h` depends on that instance argument, and no replacement for `h` is
definitionally equal to it. So `dsimp` refuses that single rewrite, and the term stays unchanged.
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
warning: The simplifier did not rewrite
  myInstK
to
  instCKNat
with myInstK_eq because the instance argument
  h
of
  @fK Nat instCKNat h
would then not have the expected type
  @DK Nat instCKNat
at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
-/
#guard_msgs in
set_option pp.explicit true in
example (h : @DK Nat myInstK) : @fK Nat myInstK h = 0 := by
  dsimp -failIfUnchanged +instances only [myInstK_eq]
  guard_target =ₛ @fK Nat myInstK h = 0
  rfl

/-!
## Rewrites that are admissible only together

The three type arguments of `q1` must change together: `HAdd Nat MyNat MyNat` has no instance, but
`HAdd Nat Nat Nat` has one that is definitionally equal to the instance argument. `dsimp` and `simp`
first check the instance arguments once after all rewrites, so they admit the three rewrites.
-/

@[implicit_reducible]
def MyNat := Nat

instance instAddMyNat : Add MyNat := inferInstanceAs (Add Nat)

theorem MyNat_def : MyNat = Nat := rfl

def q1 {α β γ : Type} [HAdd α β γ] (a : α) (b : β) : γ := a + b

#guard_msgs in
example (a b : MyNat) (h : @q1 Nat Nat Nat _ a b = a) : @q1 MyNat MyNat MyNat _ a b = a := by
  dsimp only [MyNat_def]
  guard_target =ₛ @q1 Nat Nat Nat (@instHAdd MyNat instAddMyNat) a b = a
  exact h

#guard_msgs in
example (a b : MyNat) (h : @q1 Nat Nat Nat _ a b = a) : @q1 MyNat MyNat MyNat _ a b = a := by
  simp only [MyNat_def]
  guard_target =ₛ @q1 Nat Nat Nat (@instHAdd MyNat instAddMyNat) a b = a
  exact h

/-!
Joint rewrites below an application that refuses a rewrite: `gA` does not admit `plain b ↦ b`, so
`dsimp` visits the argument of `gA` again with a guard. In such a visit, `dsimp` accepts only
rewrites that are admissible on their own. So it refuses the rewrites of the first two type
arguments of `q1`, because `HAdd Nat MyNat MyNat` has no instance. It admits the rewrite of the
third one, which is an output parameter of `HAdd`.
-/

def plain (x : MyNat) : MyNat := x

theorem plain_def (x : MyNat) : plain x = x := rfl

class XA (m : MyNat)

instance instXA (m : MyNat) : XA m where

def gA (m : MyNat) [XA m] : MyNat := m

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example (a b : MyNat) (h : gA (@q1 MyNat MyNat MyNat _ a (plain b)) = a) :
    gA (@q1 MyNat MyNat MyNat _ a (plain b)) = a := by
  dsimp only [MyNat_def, plain_def]
  guard_target =ₛ @Eq Nat (@gA (@q1 MyNat MyNat Nat (@instHAdd MyNat instAddMyNat) a (plain b))
    (instXA (@q1 MyNat MyNat MyNat (@instHAdd MyNat instAddMyNat) a (plain b)))) a
  exact h

/-!
A binder type and the body: `natZeroC ↦ 0` is never admissible, and `natZeroB ↦ 0` in the binder
type is admissible only after `natZero ↦ 0` in the body. `dsimp` visits the function again after it
admitted a rewrite, so it finds both.
-/

def pair (a c : Nat) : Nat := a + c

class XT {α : Type} (f : α → Nat)

instance instXT1 : XT (fun (_ : Fin (natZeroB + 1)) => pair natZero natZeroC) where
instance instXT2 : XT (fun (_ : Fin (natZeroB + 1)) => pair 0 natZeroC) where
instance instXT3 : XT (fun (_ : Fin (0 + 1)) => pair 0 natZeroC) where

def gT {α : Type} (f : α → Nat) [XT f] : Nat := 0

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : gT (fun (_ : Fin (natZeroB + 1)) => pair natZero natZeroC) = 0 := by
  dsimp only [natZero_def, natZeroB_def, natZeroC_def]
  guard_target =ₛ @gT (Fin (0 + 1)) (fun (_ : Fin (0 + 1)) => pair 0 natZeroC) instXT1 = 0
  rfl

/-!
After `dsimp` refused the rewrite with a theorem, it still tries the other steps at the same term.
Here the unfolding of `natZeroU` is admissible.
-/

@[implicit_reducible]
def natZeroU := natZero2

theorem natZeroU_def : natZeroU = 0 := rfl

instance instXNU : XN natZeroU where

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : gN natZeroU = 0 := by
  dsimp only [natZeroU_def, natZeroU]
  guard_target =ₛ @gN natZero2 instXNU = 0
  rfl

/-!
An instance argument that was mistyped without a usable replacement before the rewrite does not
count. Here the elaborator accepts `instXNatZero` for `X (idf 0)` because the check of `isDefEq` is
off.
-/

def idf (n : Nat) : Nat := n

theorem idf_def (n : Nat) : idf n = n := rfl

#guard_msgs in
set_option backward.isDefEq.preventMistypedInstances false in
example : @g (idf 0) instXNatZero = 1 := by
  dsimp only [idf_def]
  guard_target =ₛ @g 0 instXNatZero = 1
  rfl

/-!
## Shapes of applications

An unused `have` in another argument: `dsimp` removes it and still refuses `natZero ↦ 0`.
-/

def kL (m n : Nat) [X n] : Nat := m + n

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : kL (have _x := 5; idf 3) natZero = 3 := by
  dsimp only [natZero_def]
  guard_target =ₛ @kL (idf 3) natZero instXNatZero = 3
  rfl

/-!
An instance-implicit binder whose class is a parameter of the function. `dsimp` rewrites the type
argument of `sink`, which no instance argument depends on, and refuses the rewrite inside `useInst`.
-/

def sink {α : Type} (_ : α) : Nat := 0

set_option checkBinderAnnotations false in
def useInst (α : Type) [i : α] : α := i

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : sink (@useInst (X natZero) instXNatZero) = 0 := by
  dsimp only [natZero_def]
  guard_target =ₛ @sink (X 0) (@useInst (X natZero) instXNatZero) = 0
  rfl

/-! An instance binder that is visible only after the result type of the function is unfolded. -/

def Fam : Type := (n : Nat) → [X n] → Nat

def fam (k : Nat) : Fam := fun n _ => n + k

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example : @fam 1 natZero instXNatZero = 1 := by
  dsimp -failIfUnchanged only [natZero_def]
  guard_target =ₛ @fam 1 natZero instXNatZero = 1
  rfl

/-!
## Local instances and the cache

The guard runs instance synthesis, so its answer depends on the local instances. Below the binder
`[X 0]`, the local instance is a usable replacement for `instXNatZero` (the class `X` has no
fields), and `dsimp` admits `natZero ↦ 0`. Outside it, `dsimp` refuses. The cache must not carry
a result across such a binder, in either direction.
-/

opaque PX {α : Type} : α → Prop

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example (h : PX (@g natZero instXNatZero, fun [X 0] => @g 0 instXNatZero)) :
    PX (@g natZero instXNatZero, fun [X 0] => @g natZero instXNatZero) := by
  dsimp only [natZero_def]
  guard_target =ₛ PX (@g natZero instXNatZero, fun [X 0] => @g 0 instXNatZero)
  exact h

#guard_msgs in
set_option warning.simp.mistypedInstance false in
example (h : PX (fun [X 0] => @g 0 instXNatZero, @g natZero instXNatZero)) :
    PX (fun [X 0] => @g natZero instXNatZero, @g natZero instXNatZero) := by
  dsimp only [natZero_def]
  guard_target =ₛ PX (fun [X 0] => @g 0 instXNatZero, @g natZero instXNatZero)
  exact h
