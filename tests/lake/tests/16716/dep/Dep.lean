module

/-! # Module-system dependency (#16716)

Each non-module file of the test chain imports this module and is warned about it.
-/

public def Dep.value : Nat := 0
