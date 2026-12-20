import LazyExtState.Base

/-!
Tests that the imported state of a simple extension is not computed by a module that does not use
the extension, including when it opens scopes and namespaces without scoped entries.
-/

def unrelated := 1

namespace M
section
theorem unrelated_eq : unrelated = 1 := rfl
end
end M

open M in
example : unrelated = 1 := unrelated_eq

/-- info: imports (0, 0) -/
#guard_msgs in
#ext_imports
