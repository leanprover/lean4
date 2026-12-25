/-!
Tests for `Nat.powMod` (modular exponentiation from
`Init.Data.Nat.PowMod`): the windowed/binary kernel model (`decide`/`rfl`),
the `lean_nat_powmod` extern (`#guard`/`native_decide`), the `Nat.reducePowMod`
simproc, edge cases, and the 1024-bit ZMod case from Mathlib that motivated the
feature.
-/

set_option trustEvalAsAxioms true

/-! Basic values and edge cases. `powMod b e m = b ^ e % m`, and `n % 0 = n`. -/
example : Nat.powMod 0 0 1   = 0    := rfl
example : Nat.powMod 0 5 7    = 0    := rfl  -- `b = 0`, positive exponent
example : Nat.powMod 1 0 5    = 1    := rfl  -- `e = 0`
example : Nat.powMod 1 17 5   = 1    := rfl
example : Nat.powMod 2 10 1   = 0    := rfl  -- `m = 1`
example : Nat.powMod 100 0 1  = 0    := rfl  -- `e = 0` and `m = 1`
example : Nat.powMod 2 10 3   = 1    := rfl
example : Nat.powMod 3 4 5    = 1    := rfl
example : Nat.powMod 7 5 13   = 11   := rfl
example : Nat.powMod 3 4 0    = 81   := rfl  -- `m = 0` behaves like `^`
example : Nat.powMod 2 10 0   = 1024 := rfl

/-! The zero-exponent branch preserves the convention for symbolic
bases and moduli, and handles both parities and non-coprime inputs. -/
example (b m : Nat) : Nat.powMod b 0 m = 1 % m := rfl
example : Nat.powMod 0 0 0 = 1 := rfl
example : Nat.powMod 0 (2 ^ 100) 0 = 0 := by decide +kernel
example : Nat.powMod 1 (2 ^ 100) 0 = 1 := by decide +kernel
example : Nat.powMod 6 5 12 = 0 := by decide +kernel
example : Nat.powMod 6 6 12 = 0 := by decide +kernel
example : Nat.powMod 9 5 27 = 0 := by decide +kernel
example : Nat.powMod 9 6 27 = 0 := by decide +kernel

/-! Exhaustive small inputs include modulus zero and agree with ordinary
exponentiation in both the kernel model and compiled evaluation. -/
example : (List.range 12).all (fun b => (List.range 12).all (fun e =>
    (List.range 12).all (fun m => Nat.powMod b e m == b ^ e % m))) := by decide +kernel
#guard (List.range 12).all (fun b => (List.range 12).all (fun e =>
  (List.range 12).all (fun m => Nat.powMod b e m == b ^ e % m)))

/-! The runtime override stays total for `m = 0` even when the exponent exceeds
`UINT_MAX` (`2 ^ 32`). -/
#guard Nat.powMod 1 (2 ^ 32) 0 = 1
#guard Nat.powMod 0 (2 ^ 32) 0 = 0

/-! Kernel reduction (`decide`) and the compiled extern (`native_decide`) must
agree, cross-validating the kernel model against the runtime's `lean_nat_powmod`. A
divergence here would make `native_decide` unsound. -/
-- Fermat's little theorem on a small prime: `3 ^ 100 ≡ 1 (mod 101)`.
example : Nat.powMod 3 100 101 = 1 := by decide
example : Nat.powMod 3 100 101 = 1 := by native_decide
-- A large exponent with a small base: modular exponentiation never materializes the
-- astronomically large `b ^ e`, so `decide` succeeds where `b ^ e % m` could not.
example : Nat.powMod 3 1000 1000003 = 73216 := by decide
example : Nat.powMod 3 1000 1000003 = 73216 := by native_decide

/-! `decide` of `Nat.powMod` is efficient even for very large exponents: the
kernel model reduces in `O(log e)` steps and never materializes
`b ^ e`, which the naive `b ^ e % m` model could never `decide`. -/
example : Nat.powMod 7 65537 1000003 = 881993 := by decide
-- `b ^ (2 ^ 40)` and `b ^ (10 ^ 12)` are astronomically large.
example : Nat.powMod 3 (2 ^ 40) 1000003 = 378344 := by decide
example : Nat.powMod 3 (10 ^ 12) 1000003 = 81 := by decide
-- Large-exponent regression for kernel reduction. Plain `decide` above only
-- checks that the definition also works on small examples through Meta.
example : Nat.powMod 2 (2 ^ 200) 1000000007 = 988385428 := by decide +kernel

/-! `decide +kernel` at 255-bit operand size. -/
example : Nat.powMod 2
    57896044618658097711785492504343953926634992332820282019728792003956564819948
    57896044618658097711785492504343953926634992332820282019728792003956564819949 = 1 := by
  decide +kernel

/-! `simp` evaluates closed `Nat.powMod` terms with the `Nat.reducePowMod` simproc,
but does not unfold `powMod_def` on its own: rewriting to `b ^ e % m` would
replace a cheap goal with an intractable one. -/
#check_simp Nat.powMod 3 4 5 ~> 1
#check_simp Nat.powMod 3 (2 ^ 40) 1000003 ~> 378344
#check_simp Nat.powMod 3 4 0 ~> 81
-- With `m = 0` the result is `b ^ e`, so the exponent guard from `Nat.reducePow` applies.
#check_simp Nat.powMod 2 (2 ^ 40) 0 !~>
variable (b e m : Nat) in
#check_simp Nat.powMod b e m !~>
example (b e m : Nat) : Nat.powMod b e m = b ^ e % m := by
  fail_if_success simp
  exact Nat.powMod_def b e m

/-! Large modular exponentiation (1024-bit prime), motivated by Mathlib's ZMod
test. With the naive `b ^ e % m` model this exponent never terminates; the extern
runs it in milliseconds. -/
abbrev M : Nat := 0xb10b8f96a080e01dde92de5eae5d54ec52c99fbcfb06a3c69a6a9dca52d23b616073e28675a23d189838ef1e2ee652c013ecb4aea906112324975c3cd49b83bfaccbdd7d90c4bd7098488e9c219a73724effd6fae5644738faa31a4ff55bccc0a151af5f0dc8b4bd45bf37df365c1a65e68cfda76d4da708df1fb2bc2e4a4371

abbrev g : Nat := 0xa4d1cbd5c3fd34126765a442efb99905f8104dd258ac507fd6406cff14266d31266fea1e5c41564b777e690f5504f213160217b4b01b886a5e91547f9e2749f4d7fbd7d3b9a92ee1909d0d2263f80a76a6a24c087a091f531dbf0a0169b6a28ad662a4d18e73afa32d779d5918d08bc8858f4dcef97c2a24855e6eeb22b3b2e5

-- Fermat's little theorem: if `M` is prime, `g ^ (M - 1) ≡ 1 (mod M)`.
#guard Nat.powMod g (M - 1) M = 1
-- And via `Fin`, the main motivating use case.
#guard ((Fin.ofNat _ g : Fin M) ^ (M - 1) = 1 : Bool)

/-! Kernel evaluation through the `Fin` consumer. -/
example : (3 : Fin 7) ^ 1000 = 4 := by decide +kernel

/-! Window transitions and exponent digits on either side of a window boundary. -/
example : [64, 512, 1024].all (fun bits =>
    [2 ^ bits - 1, 2 ^ bits, 2 ^ bits + 1].all (fun m =>
      Nat.powMod (m - 1) 65537 m == m - 1)) := by decide +kernel
example : [1, 2, 3, 7, 8, 9, 15, 16, 17, 63, 64, 65].all (fun e =>
    Nat.powMod 7 e 97 == 7 ^ e % 97) := by decide +kernel

/-! Full bases at every dispatch boundary, and a multi-level six-bit-window exponent. -/
example : [64, 512, 1024, 2048, 4096].all (fun bits =>
    [2 ^ bits - 1, 2 ^ bits, 2 ^ bits + 1].all (fun m =>
      Nat.powMod (m - 3) 17 m == m - 129140163)) := by decide +kernel
example : Nat.powMod (2^64-5) (2^64-3) (2^64-59) = 13725768017768333112 := by
  decide +kernel
