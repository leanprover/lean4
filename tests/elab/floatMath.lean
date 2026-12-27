/-!
Checks elementary and special functions on `Float` and `Float32`, including signed zeros,
adjacent values, and the different quotient rules for the two remainders.
-/

/-! ## `Float` -/

#guard Float.hypot (-3) 4 = 5
#guard (Float.hypot 1e200 1e200).isFinite
#guard Float.hypot 1e-200 1e-200 > 1e-200

#guard Float.trunc 1.75 = 1
#guard Float.trunc (-1.75) = -1
#guard Float.trunc (-0.5) = -0.0

#guard !Float.signBit 1
#guard Float.signBit (-1)
#guard !Float.signBit 0.0
#guard Float.signBit (-0.0)
#guard !Float.inf.signBit
#guard (-Float.inf).signBit
#guard !Float.nan.signBit
#guard !(-Float.nan).signBit

#guard Float.copySign (-2) 1 = 2
#guard Float.copySign 2 (-0.0) = -2
#guard Float.copySign 0 (-1) = -0.0
#guard Float.copySign (-2) (-Float.nan) = 2

#guard Float.nextAfter 1 2 = Float.ofBits 0x3ff0000000000001
#guard Float.nextAfter 0 (-1) = -Float.ofBits 1
#guard Float.nextAfter 0 (-0.0) = -0.0

#guard Float.fmod 7 2 = 1
#guard Float.fmod (-7) 2 = -1
#guard Float.fmod (-4) 2 = -0.0
#guard (Float.fmod 1 0).isNaN
#guard Float.remainder 7 2 = -1
#guard Float.remainder 5 2 = 1
#guard Float.remainder (-7) 2 = 1
#guard (Float.remainder 1 0).isNaN

#guard Float.erf (-0.0) = -0.0
#guard 0.8427 < Float.erf 1 ∧ Float.erf 1 < 0.8428
#guard Float.erfc 0 = 1
#guard Float.erfc 8 > 0
#guard Float.gamma 1 = 1
#guard 1.7724 < Float.gamma 0.5 ∧ Float.gamma 0.5 < 1.7725

/-! ## `Float32` -/

#guard Float32.hypot (-3) 4 = 5
#guard (Float32.hypot 1e20 1e20).isFinite
#guard Float32.hypot 1e-20 1e-20 > 1e-20

#guard Float32.trunc 1.75 = 1
#guard Float32.trunc (-1.75) = -1
#guard Float32.trunc (-0.5) = -0.0

#guard !Float32.signBit 1
#guard Float32.signBit (-1)
#guard !Float32.signBit 0.0
#guard Float32.signBit (-0.0)
#guard !Float32.inf.signBit
#guard (-Float32.inf).signBit
#guard !Float32.nan.signBit
#guard !(-Float32.nan).signBit

#guard Float32.copySign (-2) 1 = 2
#guard Float32.copySign 2 (-0.0) = -2
#guard Float32.copySign 0 (-1) = -0.0
#guard Float32.copySign (-2) (-Float32.nan) = 2

#guard Float32.nextAfter 1 2 = Float32.ofBits 0x3f800001
#guard Float32.nextAfter 0 (-1) = -Float32.ofBits 1
#guard Float32.nextAfter 0 (-0.0) = -0.0

#guard Float32.fmod 7 2 = 1
#guard Float32.fmod (-7) 2 = -1
#guard Float32.fmod (-4) 2 = -0.0
#guard (Float32.fmod 1 0).isNaN
#guard Float32.remainder 7 2 = -1
#guard Float32.remainder 5 2 = 1
#guard Float32.remainder (-7) 2 = 1
#guard (Float32.remainder 1 0).isNaN

#guard Float32.erf (-0.0) = -0.0
#guard 0.8427 < Float32.erf 1 ∧ Float32.erf 1 < 0.8428
#guard Float32.erfc 0 = 1
#guard Float32.erfc 8 > 0
#guard Float32.gamma 1 = 1
#guard 1.7724 < Float32.gamma 0.5 ∧ Float32.gamma 0.5 < 1.7725
