import NestedDeprecatedAttr.Attr

/-!
Tests `deprecated` (and a simple attribute) applied through a wrapper attribute that forwards
nested attribute instances to their implementations.
-/


def f (x : Nat) : Nat := x

@[deprecated f (since := "2026-01-01")]
def g (x : Nat) : Nat := x

/--
warning: `g` has been deprecated: Use `f` instead

Hint: Replace the deprecated name:
  g̵f̲
-/
#guard_msgs in
def g' := g

-- No warning for uses of deprecated constants inside a declaration deprecated via `wrap_attrs`
#guard_msgs in
@[wrap_attrs (attr := deprecated f (since := "2026-01-01"), inline)]
def h (x : Nat) : Nat := g x

-- An invalid forwarded attribute is reported by the wrapper's `add`, and the valid ones still count
/-- error: Unknown attribute `nonexistent` -/
#guard_msgs in
@[wrap_attrs (attr := deprecated f (since := "2026-01-01"), nonexistent)]
def k (x : Nat) : Nat := g x

-- The missing docs linter skips declarations deprecated via `wrap_attrs`
set_option linter.missingDocs true in
#guard_msgs in
@[wrap_attrs (attr := deprecated f (since := "2026-01-01"))]
def undocumented (x : Nat) : Nat := x
