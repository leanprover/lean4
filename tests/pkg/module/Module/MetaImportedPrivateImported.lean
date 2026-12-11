module

prelude
public meta import Module.PrivateImported

/-!
`#eval`-ing a value that (transitively) depends on an imported `initialize`d value needs that
value's IR. A `meta import` provides it; `ImportedPrivateImported.lean` checks the plain
`public import` counterpart, which relies on the language server loading all IR.
-/

/-- info: 5 -/
#guard_msgs in
#eval publicDefOfPrivatelyInitialized
