/-!
Counts how often the imported state of the extensions from `LazyExtState.Def` is computed. The
counters live in their own module so that their initializers have run when `LazyExtState.Def`
registers the extensions.
-/

initialize persImports : IO.Ref Nat ← IO.mkRef 0
initialize scopedImports : IO.Ref Nat ← IO.mkRef 0
