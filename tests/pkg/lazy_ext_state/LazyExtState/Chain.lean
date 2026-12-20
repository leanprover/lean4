import LazyExtState.Unused
import LazyExtState.Add

/-!
Tests that entries reach a module through imports that did not compute the imported state
(`LazyExtState.Unused`) as well as through ones that added to it (`LazyExtState.Add`).
-/

/-- info: imports (0, 0) -/
#guard_msgs in
#ext_imports

open N in
/-- info: imports (1, 1), pers #[1, 2, 3], scoped #[10, 11, 20, 21] -/
#guard_msgs in
#ext_states
