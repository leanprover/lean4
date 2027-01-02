/-! A module with an initializer, whose state a build worker must not carry between modules. -/

initialize counter : IO.Ref Nat ← IO.mkRef 0
