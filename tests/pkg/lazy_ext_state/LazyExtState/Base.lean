import LazyExtState.Def

/-!
Adds global, scoped and local entries for the modules importing this one.
-/

add_pers 1
add_pers 2
add_scoped 10

namespace N
scoped add_scoped 20
end N

section
local add_scoped 30
end
