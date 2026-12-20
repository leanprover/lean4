/-!
Tests that the runtime implementations of `UInt64.mulHi` and `UInt64.divWide` agree with their
definitions, including wrapped quotients (`hi ≥ d`) and division by zero.
-/

def mulHiSpec (a b : UInt64) : UInt64 := .ofNat (a.toNat * b.toNat / 2 ^ 64)

def divWideSpec (hi lo d : UInt64) : UInt64 := .ofNat ((hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat)

/-- Run-time values, so that the operations are not evaluated at compile time. -/
@[noinline] def values (k : Nat) : Array UInt64 :=
  #[0, 1, 2, 3, 7, 10, 0xffffffff, 0x100000000, 0x123456789abcdef, 0x8000000000000000,
    0xfffffffffffffffe, 0xffffffffffffffff, 0x9e3779b97f4a7c15, 0xdeadbeefcafebabe,
    UInt64.ofNat (3 ^ (39 + k)), UInt64.ofNat (2 ^ 63 + 12345 + k)]

def main (args : List String) : IO Unit := do
  let vs := values args.length
  let mut ok := 0
  let mut bad := 0
  for a in vs do
    for b in vs do
      if UInt64.mulHi a b == mulHiSpec a b then ok := ok + 1 else
        bad := bad + 1
        IO.println s!"mulHi {a} {b}: {UInt64.mulHi a b} != {mulHiSpec a b}"
      for d in vs do
        if UInt64.divWide a b d == divWideSpec a b d then ok := ok + 1 else
          bad := bad + 1
          IO.println s!"divWide {a} {b} {d}: {UInt64.divWide a b d} != {divWideSpec a b d}"
  IO.println s!"{ok} ok, {bad} wrong"
