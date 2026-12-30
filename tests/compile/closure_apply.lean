module

/-!
Calls closures with every combination of captured and new arguments, for closures that are unshared,
shared, and persistent. In particular, a closure with captured arguments can receive as many new
arguments as its arity. In this case the call must first saturate the closure, and then apply the result
to the remaining arguments.
-/

abbrev Curried : Nat → Type
  | 0   => List Nat
  | n+1 => Nat → Curried n

/-- Collect `n` more arguments one at a time. -/
@[noinline] def collect : (n : Nat) → List Nat → Curried n
  | 0,   as => as.reverse
  | n+1, as => fun a => collect n (a :: as)

-- `f{i} r` takes exactly `i` arguments and returns a closure that collects the `r` remaining ones.
@[noinline] def f1 (r a : Nat) : Curried r := collect r [a]
@[noinline] def f2 (r a b : Nat) : Curried r := collect r [b, a]
@[noinline] def f3 (r a b c : Nat) : Curried r := collect r [c, b, a]
@[noinline] def f4 (r a b c d : Nat) : Curried r := collect r [d, c, b, a]
@[noinline] def f5 (r a b c d e : Nat) : Curried r := collect r [e, d, c, b, a]
@[noinline] def f6 (r a b c d e f : Nat) : Curried r := collect r [f, e, d, c, b, a]
@[noinline] def f7 (r a b c d e f g : Nat) : Curried r := collect r [g, f, e, d, c, b, a]

-- `g{i}` takes exactly `i` arguments. A closure for it starts without captured arguments, unlike `f{i} r`.
@[noinline] def g1 (a : Nat) : List Nat := [a]
@[noinline] def g2 (a b : Nat) : List Nat := [a, b]
@[noinline] def g3 (a b c : Nat) : List Nat := [a, b, c]
@[noinline] def g4 (a b c d : Nat) : List Nat := [a, b, c, d]
@[noinline] def g5 (a b c d e : Nat) : List Nat := [a, b, c, d, e]
@[noinline] def g6 (a b c d e f : Nat) : List Nat := [a, b, c, d, e, f]
@[noinline] def g7 (a b c d e f g : Nat) : List Nat := [a, b, c, d, e, f, g]

-- `call{n}` applies an unknown function to `n` arguments at once.
@[noinline] def call1 (f : Nat → α) : α := f 101
@[noinline] def call2 (f : Nat → Nat → α) : α := f 101 102
@[noinline] def call3 (f : Nat → Nat → Nat → α) : α := f 101 102 103
@[noinline] def call4 (f : Nat → Nat → Nat → Nat → α) : α := f 101 102 103 104
@[noinline] def call5 (f : Nat → Nat → Nat → Nat → Nat → α) : α := f 101 102 103 104 105
@[noinline] def call6 (f : Nat → Nat → Nat → Nat → Nat → Nat → α) : α := f 101 102 103 104 105 106
@[noinline] def call7 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α := f 101 102 103 104 105 106 107

/-- Apply `f`, which still expects `n` arguments, to all of them in one call. -/
@[noinline] def callAll : (n : Nat) → Curried n → List Nat
  | 0, f => f
  | 1, f => call1 f
  | 2, f => call2 f
  | 3, f => call3 f
  | 4, f => call4 f
  | 5, f => call5 f
  | 6, f => call6 f
  | 7, f => call7 f
  | _, _ => []

/-- Supply `k` captured arguments one at a time. -/
@[noinline] def capture : (k : Nat) → (n : Nat) → Curried (k + n) → Nat → Curried n
  | 0,   n, f, _ => cast (by rw [Nat.zero_add]) f
  | k+1, n, f, i => capture k n ((cast (by rw [Nat.succ_add]) f : Nat → Curried (k + n)) i) (i + 1)

/-- The function with `arity` arguments that returns a function with `r` arguments. -/
@[noinline] def target (arity r : Nat) : Curried (arity + r) :=
  match arity with
  | 1 => cast (by rw [Nat.add_comm]) (f1 r)
  | 2 => cast (by rw [Nat.add_comm]) (f2 r)
  | 3 => cast (by rw [Nat.add_comm]) (f3 r)
  | 4 => cast (by rw [Nat.add_comm]) (f4 r)
  | 5 => cast (by rw [Nat.add_comm]) (f5 r)
  | 6 => cast (by rw [Nat.add_comm]) (f6 r)
  | 7 => cast (by rw [Nat.add_comm]) (f7 r)
  | _ => collect _ []

/-- The function with `arity` arguments, without captured arguments. -/
@[noinline] def exact : (arity : Nat) → Curried arity
  | 1 => g1
  | 2 => g2
  | 3 => g3
  | 4 => g4
  | 5 => g5
  | 6 => g6
  | 7 => g7
  | _ => collect _ []

def expected (k n : Nat) : List Nat :=
  (List.range k).map (· + 1) ++ (List.range n).map (· + 101)

@[noinline] def check (what : String) (arity k n : Nat) (r : List Nat) : IO Unit := do
  unless r == expected k n do
    throw <| IO.userError s!"{what}: arity {arity}, captured {k}, new {n}: {r}"

public def main : IO Unit := do
  for arity in [1:8] do
    for k in [0:arity] do
      for n in [1:8] do
        -- `total` is the number of arguments the target and the function it returns expect
        let total := k + n
        if h : arity ≤ total then
          let f : Curried (k + n) := cast (congrArg Curried (Nat.add_sub_cancel' h)) (target arity (total - arity))
          -- unshared
          check "unshared" arity k n (callAll n (capture k n f 1))
          -- shared: `g` is used twice
          let g := capture k n f 1
          check "shared" arity k n (callAll n g)
          check "shared, second call" arity k n (callAll n g)
          -- persistent
          let g ← Runtime.markPersistent (capture k n f 1)
          check "persistent" arity k n (callAll n g)
          check "persistent, second call" arity k n (callAll n g)
  for total in [1:8] do
    for k in [0:total] do
      let n := total - k
      if h : k ≤ total then
        let f : Curried (k + n) := cast (congrArg Curried (Nat.add_sub_cancel' h).symm) (exact total)
        check "exact, unshared" total k n (callAll n (capture k n f 1))
        let g := capture k n f 1
        check "exact, shared" total k n (callAll n g)
        check "exact, shared, second call" total k n (callAll n g)
        let g ← Runtime.markPersistent (capture k n f 1)
        check "exact, persistent" total k n (callAll n g)
        check "exact, persistent, second call" total k n (callAll n g)
