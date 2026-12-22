/-!
Tests big `Nat` division (`Init.Data.Nat.Big`): long division with one and with two quotient digits
per pass, including dividends whose estimated quotient digits are too big and need adding back or
whose leading digits repeat those of the divisor, and divide-and-conquer division. The expected
output was produced with the former GMP-based implementation.
-/

def P : Nat := 2^61 - 1

def B : Nat := 2^64

/-- A pseudorandom number of `n` digits. -/
def sample (n seed : Nat) : Nat := Id.run do
  let mut x := seed * 6364136223846793005 + 1442695040888963407
  let mut r := 0
  for _ in [0:n] do
    x := (x * 6364136223846793005 + 1442695040888963407) % B
    r := r * B + x
  return r

/-- `n` digits: the digits `top` followed by copies of `fill`. -/
def pattern (n : Nat) (top : List Nat) (fill : Nat) : Nat := Id.run do
  let mut v := 0
  for t in top do v := v * B + t
  for _ in [0:n - top.length] do v := v * B + fill
  return v

def digest (n : Nat) : Nat := n % P

def main : IO Unit := do
  -- random operands of `2n` and `n` digits, and of `n` and `n` digits
  for n in [2, 3, 5, 15, 16, 17, 31, 64, 100, 300, 1000] do
    let a := sample (2 * n) n
    let b := sample n (n + 1)
    let c := sample n (n + 2)
    IO.println s!"{n}: {digest (a / b)} {digest (a % b)} {digest (c / b)} {digest (c % b)}"
  -- divisors with patterned top digits, and dividends just below a multiple of the divisor
  let mut h := 0
  for n in [3, 15, 16, 17, 33, 64] do
    for top in [[2^63, 0, 0], [2^63, 1, 5], [2^64-1, 2^64-1, 2^64-2], [2^63 + 12345, 2^64 - 1, 77],
        [2^63, 2^64-1, 2^64-1]] do
      for fill in [B - 1, B - 2, 0] do
        let v := pattern n top fill
        for q in [B * B - 1, B * B - 2, B * (B - 1), B * 2 + 3, 12345678901234567, B * B / 2 + 1] do
          for r in [v - 1, v / 2, 0] do
            for lo in [0, 1, 3] do
              let a := (q * v + r) * B ^ (2 * lo) + (B ^ (2 * lo) - 1) % v
              h := (h * 31 + digest (a / v) + 7 * digest (a % v)) % P
  IO.println s!"patterns: {h}"
  -- dividends `(v * B^4 - 1) * B^k + r` whose windows start with the top two digits of `v`, where
  -- two quotient digits per pass fall back to one, also after a quotient prefix
  let mut g := 0
  for n in [16, 17, 20, 64] do
    let v := sample n (n + 3)
    for k in [40, 41] do
      for p in [0, 7] do
        let a := sample p (n + k) * v * B ^ (k + 4) + (v * B ^ 4 - 1) * B ^ k + sample k (n + k + 1)
        g := (g * 31 + digest (a / v) + 7 * digest (a % v)) % P
  IO.println s!"top digits: {g}"
  -- large quotients by large divisors, by divide-and-conquer division
  let b := 7^150000
  let a := b * b + 17
  IO.println s!"dc: {digest (a / b)} {digest (a % b)} {digest ((a * 3^1000) / b)}"
