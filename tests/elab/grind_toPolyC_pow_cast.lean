/-!
Powers of `natCast` and `intCast` numerals in the characteristic-`c` normalizers `Expr.toPolyC`,
`Expr.toPolyC_nc` and their kernel variants are computed as numerals, as in `Expr.toPoly`. They
used to be computed by `k` nested polynomial multiplications, so kernel reduction failed with
`(kernel) deep recursion detected` from `k = 1000` on.
-/

open Lean.Grind.CommRing

example : ((Expr.pow (.natCast 3) 1000).toPolyC 0).beq' (.num (3 ^ 1000)) = true := by decide +kernel
example : ((Expr.pow (.natCast 3) 10000).toPolyC 0).beq' (.num (3 ^ 10000)) = true := by decide +kernel
example : ((Expr.pow (.natCast 3) 10000).toPolyC 7).beq' (.num 4) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 1001).toPolyC 0).beq' (.num ((-3) ^ 1001)) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 10001).toPolyC 7).beq' (.num 2) = true := by decide +kernel

example : ((Expr.pow (.natCast 3) 10000).toPolyC_nc 0).beq' (.num (3 ^ 10000)) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 10001).toPolyC_nc 7).beq' (.num 2) = true := by decide +kernel

example : ((Expr.pow (.natCast 3) 10000).toPolyC_k 0).beq' (.num (3 ^ 10000)) = true := by decide +kernel
example : ((Expr.pow (.natCast 3) 10000).toPolyC_k 7).beq' (.num 4) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 10001).toPolyC_k 0).beq' (.num ((-3) ^ 10001)) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 10001).toPolyC_k 7).beq' (.num 2) = true := by decide +kernel

example : ((Expr.pow (.natCast 3) 10000).toPolyC_nc_k 7).beq' (.num 4) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 10001).toPolyC_nc_k 7).beq' (.num 2) = true := by decide +kernel

-- The balanced normalizer.
example : ((Expr.pow (.natCast 3) 10000).toPolyXC_k true 7).beq' (.num 4) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 10001).toPolyXC_k true 7).beq' (.num 2) = true := by decide +kernel

-- In characteristic 1, `a ^ 0` is still `.num 1`, and a positive power of a numeral is `.num 0`.
example : ((Expr.pow (.natCast 3) 0).toPolyC 1).beq' (.num 1) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 0).toPolyC_k 1).beq' (.num 1) = true := by decide +kernel
example : ((Expr.pow (.natCast 3) 5).toPolyC_k 1).beq' (.num 0) = true := by decide +kernel
example : ((Expr.pow (.intCast (-3)) 5).toPolyC_nc_k 1).beq' (.num 0) = true := by decide +kernel

-- The base is reduced modulo the characteristic first: the unreduced powers below exceed the
-- kernel's maximum numeral size.
example : ((Expr.pow (.natCast (10 ^ 1000 + 1)) 1000000).toPolyC_k 10).beq' (.num 1) = true := by decide +kernel
example : ((Expr.pow (.num (10 ^ 1000 - 1)) 1000000).toPolyC_k 10).beq' (.num 1) = true := by decide +kernel
