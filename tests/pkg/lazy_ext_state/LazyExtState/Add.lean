import LazyExtState.Base

/-!
Tests that adding entries to a simple extension whose imported state has not been computed yet
yields the imported entries followed by the new ones.
-/

add_pers 3

namespace N
scoped add_scoped 21
end N

add_scoped 11

section
open N
local add_scoped 41

/-- info: imports (1, 1), pers #[1, 2, 3], scoped #[10, 11, 20, 21, 41] -/
#guard_msgs in
#ext_states

end

/-- info: imports (1, 1), pers #[1, 2, 3], scoped #[10, 11] -/
#guard_msgs in
#ext_states
