/-!
Tests Barrett division of big `Nat`s, from `muDigits` and `muQDigits` divisor digits and quotients of
`3 / 5`, one and two times as many digits: random operands across the thresholds and block sizes,
divisors near powers of two and all ones, quotients whose digits are all near the base, and the
largest and smallest remainders. Each result is checked against `a = q * b + r` with `r < b`, where
`q` comes from `/` and `r` from `%`, which take different paths.
-/

def B : Nat := 2^64

/-- A pseudorandom number of `n` digits. -/
def sample (n seed : Nat) : Nat := Id.run do
  let mut x := seed * 6364136223846793005 + 1442695040888963407
  let mut r := 0
  for _ in [0:n] do
    x := (x * 6364136223846793005 + 1442695040888963407) % B
    r := r * B + x
  return r

/-- Checks one division, returning `1` on failure. -/
def check (a b : Nat) : IO Nat := do
  let q := a / b
  let r := a % b
  if q * b + r == a && r < b then return 0
  IO.println s!"FAIL: {a.log2} bits by {b.log2} bits"
  return 1

def main : IO Unit := do
  let mut bad := 0
  let mut count := 0
  -- random dividends of `n + k` digits by random divisors of `n` digits
  for n in [2499, 2500, 3999, 4000, 5000, 12345] do
    for k in [3 * n / 5 - 2, 3 * n / 5 + 2, n - 1, n + 1, 2 * n + 1] do
      let b := sample n (7 * n + k)
      let a := sample (n + k) (3 * n + 11 * k)
      bad := bad + (← check a b)
      -- just below and at a multiple of the divisor
      bad := bad + (← check (a / b * b - 1) b)
      bad := bad + (← check (a / b * b) b)
      count := count + 3
  -- divisors near powers of two and all ones, with dividends of the same kinds
  for n in [2500, 10001] do
    let divisors := [B ^ n - 1, 2 ^ (64 * n - 1), 2 ^ (64 * n - 1) + 1, B ^ (n - 1),
      B ^ (n - 1) + 1, B ^ n - B ^ (n / 2), 2 ^ (64 * n - 1) - 1, 2 ^ (64 * n - 5) + 3]
    for b in divisors do
      for k in [n] do
        for a in [B ^ (n + k) - 1, B ^ (n + k - 1), 2 ^ (64 * (n + k) - 1) + 12345,
            sample (n + k) (n * k)] do
          bad := bad + (← check a b)
          count := count + 1
  -- quotients whose digits are near the base: `a = q * b + r` with `q` of all-ones digits or
  -- digits `2^64 - 2`, and the largest remainders
  for n in [2500, 9000] do
    let b := sample n (n + 5) + B ^ n
    for k in [n, 2 * n] do
      for q in [B ^ k - 1, (B ^ k - 1) / (B - 1) * (B - 2), B ^ k - B ^ (k / 2) - 1] do
        for r in [b - 1, 0, b / 2] do
          bad := bad + (← check (q * b + r) b)
          count := count + 1
  IO.println s!"{count} divisions, {bad} failures"
