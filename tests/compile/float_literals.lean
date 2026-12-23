/-!
Check Lean's `Float`/`Float32` constant folding vs the opinion of the C compiler.
-/

@[noinline] def hide (x : α) : α := x

def check64 (name : String) (lit rt : Float) : IO Unit :=
  IO.println s!"{name}: {lit.toBits} {if lit.toBits == rt.toBits then "ok" else s!"mismatch {rt.toBits}"}"

def check32 (name : String) (lit rt : Float32) : IO Unit :=
  IO.println s!"{name}: {lit.toBits} {if lit.toBits == rt.toBits then "ok" else s!"mismatch {rt.toBits}"}"

def main : IO Unit := do
  check64 "2.5" 2.5 (Float.ofScientific (hide 25) true 1)
  check64 "0.1" 0.1 (Float.ofScientific (hide 1) true 1)
  check64 "1e-3" 1e-3 (Float.ofScientific (hide 1) true 3)
  check64 "-1.5" (-1.5) (-(Float.ofScientific (hide 15) true 1))
  check64 "0.0" 0.0 (Float.ofScientific (hide 0) true 1)
  check64 "-0.0" (-0.0) (-(Float.ofScientific (hide 0) true 1))
  check64 "3" 3 (Float.ofNat (hide 3))
  check64 "-7" (-7) (-(Float.ofNat (hide 7)))
  check64 "2^70" 1180591620717411303424 (Float.ofNat (hide (2 ^ 70)))
  check64 "1.7976931348623157e308" 1.7976931348623157e308 (Float.ofScientific (hide 17976931348623157) false 292)
  check64 "1e309" 1e309 (Float.ofScientific (hide 1) false 309)
  check64 "-1e309" (-1e309) (-(Float.ofScientific (hide 1) false 309))
  check64 "5e-324" 5e-324 (Float.ofScientific (hide 5) true 324)
  check64 "1e-400" 1e-400 (Float.ofScientific (hide 1) true 400)
  check64 "ofBits subnormal" (Float.ofBits 0x000FFFFFFFFFFFFF) (Float.ofBits (hide 0x000FFFFFFFFFFFFF))
  check64 "ofBits nan" (Float.ofBits 0xFFF0000000000001) (Float.ofBits (hide 0xFFF0000000000001))
  IO.println s!"toBits 2.5: {(2.5 : Float).toBits}"
  IO.println s!"nan: {(Float.ofBits 0x7FF8000000000000).isNaN}"

  check32 "2.5" 2.5 (Float32.ofScientific (hide 25) true 1)
  check32 "0.1" 0.1 (Float32.ofScientific (hide 1) true 1)
  check32 "-7" (-7) (-(Float32.ofNat (hide 7)))
  check32 "-0.0" (-0.0) (-(Float32.ofScientific (hide 0) true 1))
  check32 "3.4028235e38" 3.4028235e38 (Float32.ofScientific (hide 34028235) false 31)
  check32 "1e39" 1e39 (Float32.ofScientific (hide 1) false 39)
  check32 "1e-45" 1e-45 (Float32.ofScientific (hide 1) true 45)
  check32 "ofBits subnormal" (Float32.ofBits 0x007FFFFF) (Float32.ofBits (hide 0x007FFFFF))
  check32 "ofBits nan" (Float32.ofBits 0xFF800001) (Float32.ofBits (hide 0xFF800001))
  IO.println s!"toBits 2.5: {(2.5 : Float32).toBits}"
