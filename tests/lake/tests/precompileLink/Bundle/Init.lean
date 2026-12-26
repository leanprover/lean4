import FooDep

/-! Test native initialization using a dependency from another library. -/

builtin_initialize bundleGreeting : IO.Ref String ← IO.mkRef greeting
