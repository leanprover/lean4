/-!
Checks `Float.log1p` and `Float32.log1p` against the C `log1p`/`log1pf`, including a case where
`log1p x` is more accurate than `(1 + x).log`.
-/

#guard Float.log1p 0.0 = 0.0
#guard Float.log1p (-0.0) = -0.0
#guard Float.log1p (-1.0) = -Float.inf
#guard Float.log1p (-2.0) = Float.nan
#guard Float.log1p Float.inf = Float.inf
-- `1 + 1e-20` rounds to `1`, so only `log1p` recovers the result.
#guard Float.log1p 1e-20 = 1e-20
#guard (1.0 + 1e-20 : Float).log = 0.0

#guard Float32.log1p 0.0 = 0.0
#guard Float32.log1p (-0.0) = -0.0
#guard Float32.log1p (-1.0) = -Float32.inf
#guard Float32.log1p (-2.0) = Float32.nan
#guard Float32.log1p Float32.inf = Float32.inf
#guard Float32.log1p 1e-10 = 1e-10
#guard (1.0 + 1e-10 : Float32).log = 0.0
