module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Sharing in digit counting when one register, tuple field or word varies. -/

namespace Lean.Kernel.VM.Core.MemoDigitsTests
open Lean

-- Count n-bit strings divisible by 17. Each level has at most 17 remainders.
def registers (j : Nat) : Nat → Array Nat → Nat
  | 0, xs => if xs.getD j 0 == 0 then 1 else 0
  | n+1, xs =>
    let i := xs.getD j 0
    registers j n (xs.set! j ((2*i+1)%17)) + registers j n (xs.set! j ((2*i)%17))

def board (j n : Nat) := registers j n (Array.replicate 9 0)

def tuple : Nat → Nat × Nat × Nat × Nat × Nat → Nat
  | 0, p => if p.2.2.2.2 == 0 then 1 else 0
  | n+1, p =>
    let i := p.2.2.2.2
    tuple n (0,0,0,0,(2*i+1)%17) + tuple n (0,0,0,0,(2*i)%17)

def pack (j i : Nat) := (2^255 + (i <<< j) : Nat)
def unpack (j x : Nat) := (x >>> j) % 32

def words (j : Nat) : Nat → Nat → Nat
  | 0, x => if unpack j x == 0 then 1 else 0
  | n+1, x =>
    let i := unpack j x
    words j n (pack j ((2*i+1)%17)) + words j n (pack j ((2*i)%17))

def packet (j n : Nat) := words j n (pack j 0)

-- A shared acceptance table can fill the buffer budget before a
-- repeated call is seen.
def accepted (m : Nat) (ok : Array Nat) : Nat → Nat → Nat
  | 0, i => ok.getD i 0
  | n+1, i => accepted m ok n ((2*i+1)%m) + accepted m ok n ((2*i)%m)

def viaTable (size m n : Nat) := accepted m ((Array.replicate size 0).set! 0 1) n 0

def scalar (m : Nat) : Nat → Nat → Nat
  | 0, i => if i == 0 then 1 else 0
  | n+1, i => scalar m n ((2*i+1)%m) + scalar m n ((2*i)%m)

-- Exercise the buffer limits independently on inputs and results.
def results (k : Nat) (ok : Array Nat) : Nat → Nat → Array Nat
  | 0, i => Array.replicate k (ok.getD i 0)
  | n+1, i =>
    let a := results k ok n ((2*i+1)%17)
    let b := results k ok n ((2*i)%17)
    Array.replicate k (a.getD 0 0 + b.getD 0 0)

def viaResults (size k n : Nat) :=
  (results k ((Array.replicate size 0).set! 0 1) n 0).getD 0 0

def middle (k n : Nat) := registers (k/2) n (Array.replicate k 0)

meta def inputs (n : Nat) (specialize : Bool) : List Expr :=
  let arg := fun f j => mkApp2 (mkConst f) (mkRawNatLit j) (mkRawNatLit n)
  let t := mkApp2 (mkConst ``tuple) (mkRawNatLit n) (toExpr ((0,0,0,0,0) : Nat × Nat × Nat × Nat × Nat))
  let small := [arg ``board 3, arg ``board 4, arg ``board 5, t,
    arg ``packet 56, arg ``packet 64, arg ``packet 192]
  -- The generic implementation constructs arrays one element at a time.
  if !specialize then small else
  let result := fun size k => mkApp3 (mkConst ``viaResults) (mkRawNatLit size)
    (mkRawNatLit k) (mkRawNatLit n)
  let table := fun size => mkApp3 (mkConst ``viaTable) (mkRawNatLit size)
    (mkRawNatLit 17) (mkRawNatLit n)
  small ++ [table 32768, table 131072, arg ``middle 256, arg ``middle 32768,
    result 17 2047, result 17 2048, result 17 8192, result 131072 2048]

run_cmd do
  let env := (← getEnv).toKernelEnv
  let depths := if (← IO.getEnv "TEST_BENCH") == some "1" then
    [8,12,16,24,32,48,64,96,128,256,512] else [24]
  for specialize in [true, false] do
    let s := Session.empty env {specializeLoops := specialize, specializeScalars := specialize}
    for n in depths do
      for x in inputs n specialize do
        let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit ((2^n+16)/17))
        let some r := compile env e 1024 s | throwError "could not compile {x}"
        let a := Lean.Kernel.VM.run r.val (1600 * (n+1))
        unless a.answer == .true do
          logError m!"digit count {x} (specialize={specialize}) took {a.steps} steps and returned {a.answer}"

-- Vary the size of the fixed input across the buffer limits. The number
-- of subproblems is bounded by the number of depths times the modulus.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let sizes := if bench then [1024,2047,2048,4096,8192,16384,32768,65536,131072,262144]
    else [1024,131072]
  for n in (if bench then [32,64] else [24]) do
    for m in (if bench then [251,509] else [509]) do
      for size in sizes do
        let x := mkApp3 (mkConst ``viaTable) (mkRawNatLit size) (mkRawNatLit m) (mkRawNatLit n)
        let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit ((2^n+m-1)/m))
        let some r := compile env e 1024 | throwError "could not compile {x}"
        let a := Lean.Kernel.VM.run r.val (80 * m * (n+1))
        unless a.answer == .true do throwError "{x} took {a.steps} steps and returned {a.answer}"

-- More remainders than primary slots. A fixed input can force all the
-- calls into one slot. Both versions have the same number of subproblems.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let cases := if bench then [(4099,32), (4099,64), (4099,128), (8191,32), (8191,64), (8191,96)]
    else [(4099,32)]
  for (m,n) in cases do
    let scalarCall := mkApp3 (mkConst ``scalar) (mkRawNatLit m) (mkRawNatLit n) (mkRawNatLit 0)
    let tableCall := mkApp3 (mkConst ``viaTable) (mkRawNatLit 131072) (mkRawNatLit m) (mkRawNatLit n)
    for x in [scalarCall, tableCall] do
      let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit ((2^n+m-1)/m))
      let some r := compile env e 1024 | throwError "could not compile {x}"
      let a := Lean.Kernel.VM.run r.val (80 * m * (n+1))
      unless a.answer == .true do throwError "{x} took {a.steps} steps and returned {a.answer}"

-- Change the table just as the first slot fills, then keep it fixed.
-- The history must still recognize that the rest of the calls share it.
def afterChanges (m n k : Nat) :=
  let zeros := Array.replicate 131072 0
  let warm := (List.range k).foldl (fun t i =>
    t + accepted m (zeros.set! 5000 (i+1)) 0 i) 0
  warm + accepted m (zeros.set! 0 1) n 0

run_cmd do
  let env := (← getEnv).toKernelEnv
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let m := 127
  let n := 30
  for k in (if bench then [0,5,7,8,9,16,24] else [8]) do
    let x := mkApp3 (mkConst ``afterChanges) (mkRawNatLit m) (mkRawNatLit n) (mkRawNatLit k)
    let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit ((2^n+m-1)/m))
    let some r := compile env e 1024 | throwError "could not compile {x}"
    let a := Lean.Kernel.VM.run r.val (80 * m * (n+1))
    unless a.answer == .true do throwError "{x} took {a.steps} steps and returned {a.answer}"

-- Two different recurrences evaluated in one run share the same row limit.
-- The first one can fill the table before the second starts.
def reversed (m : Nat) (ok : Array Nat) : Nat → Nat → Nat
  | 0, i => ok.getD i 0
  | n+1, i => reversed m ok n ((2*i)%m) + reversed m ok n ((2*i+1)%m)

def consecutive (m n k d : Nat) :=
  let a := viaTable 131072 m n
  let b := reversed k ((Array.replicate 131072 0).set! 0 1) d 0
  a == (2^n+m-1)/m && b == (2^d+k-1)/k

run_cmd do
  let env := (← getEnv).toKernelEnv
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let cases := if bench then [(2047,32,509,32), (4099,64,4099,64), (509,32,4099,64)]
    else [(2047,32,509,32)]
  for (m,n,k,d) in cases do
    let x := mkApp4 (mkConst ``consecutive) (mkRawNatLit m) (mkRawNatLit n) (mkRawNatLit k) (mkRawNatLit d)
    let some r := compile env x 1024 | throwError "could not compile {x}"
    let a := Lean.Kernel.VM.run r.val (80 * (m * (n+1) + k * (d+1)))
    unless a.answer == .true do throwError "{x} took {a.steps} steps and returned {a.answer}"

-- The changing argument and the fixed table can occur in the same call.
-- A sample can miss the only changing field of the argument.
def count {α : Type} (encode : Nat → α) (decode : α → Nat)
    (ok : Array Nat) : Nat → α → Nat
  | 0, x => ok.getD (decode x) 0
  | n+1, x =>
    let i := decode x
    count encode decode ok n (encode ((2*i+1)%17)) +
      count encode decode ok n (encode ((2*i)%17))

def combined (size width n : Nat) : Bool :=
  let ok := (Array.replicate size 0).set! 0 1
  let expected := (2^n+16)/17
  count (pack 64) (unpack 64) ok n (pack 64 0) == expected &&
  count (fun i => (0,0,0,0,i)) (fun p => p.2.2.2.2) ok n (0,0,0,0,0) == expected &&
  count (fun i => (Array.replicate width 0).set! 4 i) (fun xs => xs.getD 4 0)
    ok n (Array.replicate width 0) == expected

run_cmd do
  let env := (← getEnv).toKernelEnv
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let sizes := if bench then [17,32,33,64,256,1024,2047,2048,4096,32768,131072] else [33,131072]
  for n in (if bench then [24,48] else [24]) do
    for size in sizes do
      for width in (if bench then [9,15,16,17,64] else [9,16]) do
        let x := mkApp3 (mkConst ``combined) (mkRawNatLit size) (mkRawNatLit width) (mkRawNatLit n)
        let some r := compile env x 1024 | throwError "could not compile {x}"
        let a := Lean.Kernel.VM.run r.val (4800 * (n+1))
        unless a.answer == .true do throwError "{x} took {a.steps} steps and returned {a.answer}"

end Lean.Kernel.VM.Core.MemoDigitsTests
