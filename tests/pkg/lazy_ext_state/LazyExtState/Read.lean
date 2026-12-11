import LazyExtState.Base

/-!
Tests that reading the state of a simple extension computes the imported state exactly once, and
that scoped and local entries behave as before.
-/

/-- info: imports (0, 0) -/
#guard_msgs in
#ext_imports

/-- info: imports (1, 1), pers #[1, 2], scoped #[10] -/
#guard_msgs in
#ext_states

/-- info: imports (1, 1), pers #[1, 2], scoped #[10] -/
#guard_msgs in
#ext_states

section
open N

/-- info: imports (1, 1), pers #[1, 2], scoped #[10, 20] -/
#guard_msgs in
#ext_states

local add_scoped 40

/-- info: imports (1, 1), pers #[1, 2], scoped #[10, 20, 40] -/
#guard_msgs in
#ext_states

end

/-- info: imports (1, 1), pers #[1, 2], scoped #[10] -/
#guard_msgs in
#ext_states
