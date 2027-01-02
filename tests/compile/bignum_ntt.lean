/-!
Tests multiplication of big `Nat`s by number-theoretic transforms: products and squares of 1099 to
40000 digits, around the thresholds `nttThreshold` and `sqrNttThreshold` and the powers of two
where the transform length changes, unbalanced shapes, and operands of all-ones digits, powers of
two and `2^k - 1`. Each product is checked against references that do not use the transforms:
its residues modulo several word primes, computed by division by a single digit, its quotient and
remainder by one of the factors, and the same product computed by splitting a factor in two.
Squares are also compared with `a * (a + 1) - a`, which does not take the squaring path.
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

/-- Word primes (and `2^64 - 1`), for residues computed by division by one digit. -/
def moduli : List Nat :=
  [18446744073709551557, 18446744073709551533, 4611686018427387847, 4294967291, 1000000007,
    2^64 - 1, 2^61 - 1]

/-- The number of digits of `a`. -/
def digits (a : Nat) : Nat := (a.log2 + 64) / 64

/-- Checks `c = a * b` by residues, exact division, and splitting `a`; returns `1` on failure. -/
def checkProduct (what : String) (a b c : Nat) : IO Nat := do
  let mut ok := true
  for p in moduli do
    if c % p != (a % p) * (b % p) % p then ok := false
  if b != 0 then
    if c / b != a || c % b != 0 then ok := false
  -- split `a` at about a third of its digits, so that the pieces have other transform sizes
  let k := 64 * (digits a / 3 + 1)
  let lo := a % 2 ^ k
  let hi := a >>> k
  if c != (hi * b) <<< k + lo * b then ok := false
  if ok then return 0
  IO.println s!"FAIL {what}: {digits a} by {digits b} digits"
  return 1

def checkMul (what : String) (a b : Nat) : IO Nat :=
  checkProduct what a b (a * b)

def checkSqr (what : String) (a : Nat) : IO Nat := do
  let s := a * a
  let mut bad ← checkProduct what a a s
  if s != a * (a + 1) - a then
    IO.println s!"FAIL {what} (square against product): {digits a} digits"
    bad := bad + 1
  return bad

/-- Operands of `n` digits of special forms. -/
def special (n : Nat) : List (String × Nat) :=
  [("all ones", B ^ n - 1), ("2^(64n-1)", 2 ^ (64 * n - 1)), ("2^(64n-1)-1", 2 ^ (64 * n - 1) - 1),
    ("2^(64n-37)-1", 2 ^ (64 * n - 37) - 1), ("B^(n-1)+1", B ^ (n - 1) + 1),
    ("B^n-B^(n/2)", B ^ n - B ^ (n / 2)), ("sparse", B ^ (n - 1) + B ^ (n / 3) + 2 ^ 63)]

def main : IO Unit := do
  let mut bad := 0
  let mut count := 0
  -- balanced random products and squares, across the thresholds and transform lengths
  for n in [1149, 1150, 1151, 1199, 1200, 1201, 1400, 1499, 1500, 1501, 1536, 1999, 2000, 2001, 2047, 2048, 2049,
      3000, 3072, 4095, 4096, 4097, 6000, 6144, 8192, 10000, 16385, 25000, 40000] do
    let a := sample n (3 * n + 1)
    let b := sample n (5 * n + 2)
    bad := bad + (← checkMul s!"random {n}" a b)
    bad := bad + (← checkSqr s!"random square {n}" a)
    count := count + 2
  -- special operands, against each other and against random ones, and their squares
  for n in [1500, 2000, 4096, 10000] do
    let r := sample n (7 * n + 3)
    for (name, a) in special n do
      bad := bad + (← checkMul s!"{name} * random, {n}" a r)
      bad := bad + (← checkMul s!"{name} * all ones, {n}" a (B ^ n - 1))
      bad := bad + (← checkSqr s!"{name} squared, {n}" a)
      count := count + 3
  -- unbalanced shapes, including ones with the smaller operand just below `nttThreshold`
  for (na, nb) in [(1151, 1150), (1600, 1149), (10000, 1150), (1501, 1500), (1600, 1499), (3000, 1500), (5000, 2000), (10000, 1500),
      (20000, 1600), (40000, 1500), (40000, 12000), (30000, 29999), (16384, 8191)] do
    let a := sample na (11 * na + nb)
    let b := sample nb (13 * nb + na)
    bad := bad + (← checkMul s!"random {na} by {nb}" a b)
    bad := bad + (← checkMul s!"all ones {na} by {nb}" (B ^ na - 1) (B ^ nb - 1))
    bad := bad + (← checkMul s!"all ones {na} by random {nb}" (B ^ na - 1) b)
    count := count + 3
  IO.println s!"{count} products, {bad} failures"
