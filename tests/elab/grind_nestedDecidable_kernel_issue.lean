module
public meta import Lean.Elab.Command
/-!
Paul Reichert's examples: `grind` + kernel interaction through `Grind.nestedDecidable`.

`grind` canonicalizes `Decidable` instances under the identity wrapper `Grind.nestedDecidable`,
leaving the kernel to check `X =?= nestedDecidable p X'`, where `X'` is `X` with normalized
arguments. With a `regular` reducibility hint on the wrapper, the kernel's lazy delta reduction
unfolds `X` first, and reducing it below runs into `Nat.add` on a free variable and `4294967264`.
`Grind.nestedDecidable` is an `abbrev`, so the kernel unfolds the wrapper first.

`MyChar` mirrors `Char.toUpper` and `Char.isLower`, so that `Char` simprocs do not affect the
example.

The instance of `InRange` is defined by an `if`. So, when it is unfolded first, the kernel computes
the weak head normal form of the condition, which is very expensive. When the wrapper is unfolded
first, the two instances are applications of the same constant, and only their arguments are
compared.

It would still be worthwhile to investigate why WHNF'ing `UInt32` arithmetic is so terribly
inefficient. Can we at least stop it from exploding?
-/

section Test

set_option maxHeartbeats 1000 -- for the health of the machine

structure MyChar where
  val : UInt32

def InRange (v : UInt32) : Prop := 97 ≤ v ∧ v ≤ 122

instance (v : UInt32) : Decidable (InRange v) :=
  if h : 97 ≤ v ∧ v ≤ 122 then isTrue h else isFalse h

def MyChar.toUpper (c : MyChar) : MyChar :=
  if InRange c.val then ⟨c.val + (65 - 97)⟩ else c

def MyChar.isLower (c : MyChar) : Bool :=
  if InRange c.val then true else false

/-!
After `split`, the argument of the instance of the `if` from `isLower` is
`{val := c.val + (65 - 97)}.val`. `grind` normalizes it to `c.val + 4294967264` and wraps the
instance, so the kernel has to check the two instances against each other.
-/
theorem MyChar.isLower_toUpper (c : MyChar) : c.toUpper.isLower = false := by
  unfold MyChar.isLower MyChar.toUpper
  split <;> grind only [InRange]

end Test

section Control

/-!
Sanity check: The test above fails if `nestedDecidable` is just a reducible definition,
lacking the `abbrev` kernel hint that it has on the current toolchain.
-/

/-- `Grind.nestedDecidable` with a `regular` reducibility hint. -/
@[reducible]
def regularNestedDecidable {p : Prop} (h : Decidable p) : Decidable p := h

open Lean Elab Command in
/--
Re-checks the proofs of `thm` and its auxiliary lemmas that mention `Grind.nestedDecidable`, with
that constant replaced by `regularNestedDecidable`.
-/
elab "#recheck_with_regular_wrapper " thm:ident : command => liftCoreM do
  let thm ← realizeGlobalConstNoOverload thm
  let some v := (← getConstInfo thm).value? (allowOpaque := true) | throwError "no value"
  let mentionsWrapper (e : Expr) := (e.find? (·.isConstOf ``Grind.nestedDecidable)).isSome
  let replace (e : Expr) := e.replace fun e =>
    if e.isConstOf ``Grind.nestedDecidable then some (mkConst ``regularNestedDecidable) else none
  let mut found := false
  for n in #[thm] ++ v.getUsedConstants.filter (thm.isPrefixOf ·) do
    let ci ← getConstInfo n
    let some v := ci.value? (allowOpaque := true) | continue
    unless mentionsWrapper v do continue
    found := true
    addDecl <| .thmDecl { name := n ++ `regular, levelParams := ci.levelParams, type := replace ci.type, value := replace v }
  unless found do throwError "neither `{thm}` nor its auxiliary lemmas mention `Grind.nestedDecidable`"

set_option maxHeartbeats 1000

/-- error: (kernel) deterministic timeout -/
#guard_msgs in
#recheck_with_regular_wrapper MyChar.isLower_toUpper

end Control
