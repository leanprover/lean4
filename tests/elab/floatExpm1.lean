/-!
Checks special values and accuracy near zero for `Float.expm1` and `Float32.expm1`.
-/

#guard Float.expm1 0.0 = 0.0
#guard Float.expm1 (-0.0) = -0.0
#guard Float.expm1 Float.inf = Float.inf
#guard Float.expm1 (-Float.inf) = -1.0
#guard (Float.expm1 Float.nan).isNaN
#guard 1.71828 < Float.expm1 1 ∧ Float.expm1 1 < 1.71829
-- For these small inputs, exp rounds to 1 before the subtraction.
#guard Float.expm1 1e-20 = 1e-20
#guard Float.exp 1e-20 - 1 = 0.0

#guard Float32.expm1 0.0 = 0.0
#guard Float32.expm1 (-0.0) = -0.0
#guard Float32.expm1 Float32.inf = Float32.inf
#guard Float32.expm1 (-Float32.inf) = -1.0
#guard (Float32.expm1 Float32.nan).isNaN
#guard 1.71828 < Float32.expm1 1 ∧ Float32.expm1 1 < 1.71829
#guard Float32.expm1 1e-10 = 1e-10
#guard Float32.exp 1e-10 - 1 = 0.0
