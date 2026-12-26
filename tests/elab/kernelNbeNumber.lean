module
import Lean
import all Lean.Kernel.Nbe.Number
meta import Lean.Kernel.Nbe
meta import Lean.Kernel.Nbe.Spec

/-!
Test deferred natural operations against concrete naturals, including transitions
between representations, division by zero, and large shifts. Use the same values
as recursor arguments, in comparisons, and in arithmetic that demands all digits.
-/

open Lean Lean.Kernel.Nbe

def count (fuel : Nat) (x : Nat) : Nat :=
  fuel.rec (fun _ => 0) (fun _ ih x => if x < 3 then 0 else ih (x / 3) + 1) x

def prev (x : Nat) : Nat := x.rec 0 (fun n _ => n)
def projected := let n := 2^150 + 5; prev n + 1 == n
def repeated := let n := 2^140 + 37; let x := n / 8; x - 1 + x == n / 4 - 2
def stepped := let n := 3^96; count n n == 96
def product := let n := 2^150 + 5; 7 * ((n * 11) <<< 3) == (n * 616)
def parted := let n := 2^150 + 5; ((n <<< 67) >>> 63) * 3 == n * 48
def mixed := let n := 2^100 + 11; prev ((n / 3) >>> 2) == n / 12 - 2

run_meta do
  let env ← getEnv
  for (c, expected) in [(``projected, LBool.true), (``repeated, .true), (``stepped, .true),
      (``product, .true), (``parted, .true), (``mixed, .false)] do
    let e := mkConst c
    let whnf ← ofExceptKernelException (Kernel.whnf env {} e)
    unless whnf == toExpr (expected == .true) do throwError "bad test {c}"
    for size in [0, 3, 8192] do
      let r := evalBool env.toKernelEnv e 500000 (cacheSize := size)
      let machineResult := Machine.evalBool env.toKernelEnv e 500000 (cacheSize := size)
      unless r == expected && machineResult == expected do throwError "incorrect reduction of {c}"

run_meta do
  let limits := [0, 7, 8, 15, 16, 24, 128]
  let values := [0, 1, 2, 17, 2^63-1, 2^63, 2^64, 2^128+17, 3^150]
  for a in values do
    for b in [0, 1, 2, 3, 10, 63, 64, 127, 2^63, 2^128] do
      let samples := [(Number.lit a, a), (.below a b, a - b), (.above a b, a + b),
        (.quot a b, a / b), (.prod a b a, a*b+a), (.shl a (b%129), a <<< (b%129)),
        (.shr a b, a >>> b), (.succQuot a b, a / b + 1)]
      for (x, n) in samples do
        unless x.val == n && x.pred.val == n-1 && x.succ.val == n+1 do
          throwError "successor/predecessor mismatch on {a}, {b}"
        for limit in limits do
          let bytes := if n < 2^63 then 8 else (n.log2 / 64 + 1) * 8
          for k in [0, 1, 7, 8, 63, 64, 128, 2^32] do
            unless x.shiftTooBig k limit == decide (bytes + k/8 + 1 > limit) do
              throwError "incorrect size check for {n} <<< {k} at {limit}"
          unless x.bytes == bytes && x.fits limit == decide (bytes ≤ limit) do
            throwError "bad size for {n}"
        for (y, m) in samples do
          unless x.equal y == decide (n = m) && x.ble y == decide (n ≤ m) &&
              (x.sub y.val).val == n - m && (x.add y).val == n + m &&
              (x.div y.val).val == n / m && x.mod m == n % m && (x.mul y).val == n*m &&
              (x.shiftLeft (m%81)).val == n <<< (m%81) &&
              (x.shiftRight y.val).val == n >>> m do
            throwError "arithmetic mismatch on {n}, {m}"
  let mut x := Number.lit (7^256)
  for i in [:257] do
    unless x.val == 7^(256-i) do throwError "bad accumulated divisor at {i}"
    x := x.div 7
  let .below .. := (Number.lit (2^1024)).pred.pred | throwError "eager predecessor"
  let .shr .. := ((Number.lit (2^1024)).div 8).shiftRight 10 | throwError "eager shift"
  let .quot .. := ((Number.lit (2^1024)).div 3).div 5 | throwError "eager division"
  let big := Number.lit (2^1024)
  for cancelled in [big.pred.succ, (big.sub 7).add (.lit 7), (Number.lit 7).add (big.sub 7)] do
    let .lit n := cancelled | throwError "retained a cancelled offset"
    unless n == big.val do throwError "changed a cancelled offset"
  let .prod _ 77 0 := (big.mul (.lit 7)).mul (.lit 11) | throwError "eager product"
  let .lit _ := big.mul (.lit (2^32 + 1)) | throwError "deferred wide product"
  let .shl _ 32 := big.mul (.lit (2^32)) | throwError "eager word shift"
  for d in [2^31 - 1, 2^31, 2^31 + 1, 2^32 + 1, 2^63 - 1, 2^63] do
    let z := big.val * d
    for p in [big.mul (.lit d), (Number.lit d).mul big] do
      unless p.val == z && p.fits (numBytes z) && !(p.fits (numBytes z - 1)) do
        throwError "incorrect product at {d}"
  for d in [2, 3, 10, 17, 1000000000] do
    let mut digits := big
    let mut z := big.val
    for i in [:256] do
      digits := (digits.mul (.lit d)).add (.lit (i%d))
      z := z*d+(i%d)
      unless digits.val == z && digits.fits (numBytes z) && !(digits.fits (numBytes z - 1)) do
        throwError "incorrect product with offset at {d}, {i}"
    let .prod .. := digits | throwError "eager digit accumulation"
  let .shl _ 105 := (big.shiftLeft 100).mul (.lit 32) | throwError "eager left shift"
  let .shl _ 19 := ((Number.lit 4).mul big).shiftLeft 17 | throwError "eager doubling"
  for i in [0, 1, 2, 63, 64, 65, 127, 128, 129] do
    for j in [0, 1, 2, 63, 64, 65, 128, 129, 256] do
      let x' := big.shiftLeft i
      unless (x'.shiftRight j).val == (big.val <<< i) >>> j do
        throwError "shift cancellation {i}, {j}"
  let z := (big.mul (.lit 10)).add (.lit 3)
  let .prod _ 10 3 := z.div 1 | throwError "division by one forced the pending product"
  let .lit 0 := z.div 0 | throwError "division by zero"
  let .shr _ 11 := (big.shiftRight 10).div 2 | throwError "division by two failed to fuse"
  let .quot _ 12 := (big.shiftRight 2).div 3 | throwError "eager shifted quotient"
  let .quot _ 24 := (big.div 3).shiftRight 3 | throwError "eager quotient shift"
  let .below _ 2 := (big.sub 3).add (.lit 1) | throwError "eager offset adjustment"
  let .above _ 6 := (big.succ.add (.lit 7)).sub 2 | throwError "eager positive offset"
  let .above _ 7 := (Number.lit 9).add (big.sub 2) | throwError "failed to cross zero"
  let .below _ 9 := ((big.add (.lit 19)).sub 28) | throwError "failed to cross zero"
  for bits in [63, 64, 65, 127, 128, 129, 512] do
    let z := Number.lit (2^bits - 2)
    for y in [z, z.succ, z.succ.succ, z.add (.lit 103)] do
      let bytes := numBytes y.val
      unless y.fits bytes && !(y.fits (bytes-1)) do throwError "carry across a word at {bits}"
  let .below _ 15 := (big.sub 6).sub 9 | throwError "eager subtraction"
  for a in [big.sub 27, big.div 15, big.shiftRight 257, (big.div 13).succ] do
    for b in [0, 1, 2^63-1, 2^63, a.val-1, a.val, a.val+1] do
      unless a.equal (.lit b) == (a.val == b) && (Number.lit b).equal a == (a.val == b) do
        throwError "equality at the boundary {a.val}, {b}"
  for d in [2, 3, 10, 64, 2^62-1] do
    let y := (big.div d).succ
    if let .lit _ := y then throwError "eager successor for divisor {d}"
    for i in [0, 1, 2, 20, 2^1024/d, 2^1024/d+1, 2^1024/d+2] do
      unless y.leFrom i == decide (i ≤ 2^1024 / d + 1) do throwError "bad comparison"
    unless y.pred.val == 2^1024 / d do throwError "bad predecessor"

run_meta do
  let env := (← getEnv).toKernelEnv
  for (x, y) in [(0, 0), (1, 2), (2, 1), (2^64, 0), (3, 2^96)] do
    let e := mkApp2 (mkConst ``Nat.ble) (mkRawNatLit x) (mkRawNatLit y)
    let bytes := max (numBytes x) (numBytes y)
    let expected := if x ≤ y then LBool.true else .false
    for limit in [bytes-1, bytes] do
      for fuel in [1, 2, 100] do
        let r := evalBool env e fuel limit
        unless r == Machine.evalBool env e fuel limit &&
            r == (if limit < bytes || fuel < 2 then .undef else expected) do
          throwError "bad literal comparison {x} ≤ {y} with {limit} bytes and {fuel} steps"

run_meta do
  let env := (← getEnv).toKernelEnv
  for x in [0, 1, 2^63-1, 2^63, 2^64, 2^128-1] do
    for k in [0, 1, 2, 7, 8, 63, 64, 65] do
      let s := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit x) (mkRawNatLit k)
      let t := mkApp2 (mkConst ``Nat.shiftLeft) s (mkRawNatLit k)
      let p := mkApp2 (mkConst ``Nat.beq) t (mkRawNatLit (x <<< (k+k)))
      for limit in [8, 9, 15, 16, 17, 24, 25, 32, 33, 40, 41, 64] do
        let r := evalBool env p 100 limit
        unless r == Spec.evalBool env p 100 limit && r == Machine.evalBool env p 100 limit do
          throwError "left shift changed the size check at {x}, {k}, {limit}"
