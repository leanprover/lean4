module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Deferred
meta import all Lean.Kernel.VM.Core.Reads
meta import all Lean.Kernel.VM.Memo
meta import all Lean.Kernel.VM.Run

/-! Test sharing across branches, partially applied recursive calls and buffer arguments. -/

namespace Lean.Kernel.VM.Core.RecursiveSharingTests
open Lean

-- A conditional may call the recursive hypothesis once on each path.
-- A call used by both the test and a branch still needs sharing.
run_cmd do
  let rhs := mkApp (mkProj ``PProd 0 (mkBVar 0)) (mkRawNatLit 0)
  let pick := mkApp4 (mkConst ``cond [1]) (mkConst ``Nat)
  let test := mkApp2 (mkConst ``Nat.beq) (mkBVar 1) (mkRawNatLit 0)
  let twice := mkApp2 (mkConst ``Nat.add) rhs rhs
  let linear e : Bool := Id.run ((History.countCalls 1 e).run' {}) ≤ 1
  let shared := Nat.iterate (fun b => pick test b b) 24 rhs
  unless linear shared do throwError "counted calls in mutually exclusive branches together"
  if linear (pick test rhs twice) || linear (pick (mkApp2 (mkConst ``Nat.beq) rhs rhs) rhs rhs) then
    throwError "missed multiple calls in one branch"

-- A case table can contain many references to the same compiled arm.
run_cmd do
  let ds := Deferred.start (← getEnv).toKernelEnv #[]
  let branch (b : Code) := Code.cases ``Bool (.var 1) #[``Bool.false,``Bool.true] #[b,b]
  let call := Code.app (.app (.var 0) #[.lit (.natVal 0)]) #[.var 2]
  let tree := Nat.iterate branch 20 call
  let start ← IO.getNumHeartbeats
  unless History.reads ds 0 tree (.calls 1) > 0 do throwError "lost a recursive call"
  unless History.reads ds 0 tree .direct == 0 do throwError "forced a conditional call"
  if (← IO.getNumHeartbeats) - start > 100000 then throwError "expanded the shared case table"

-- The branches of a match and the continuation of Option.bind each run at most once.
def merge : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if x ≤ y then x :: merge n xs (y::ys) else y :: merge n (x::xs) ys

def chain : List Nat → Nat → Option Nat
  | [], g => some g
  | w :: ws, g => do chain ws (← if w == 0 then some (g+1) else some (g+w))

run_cmd do
  let env := (← getEnv).toKernelEnv
  let xs := mkApp (mkConst ``List.range) (mkRawNatLit 32)
  let m := mkApp3 (mkConst ``merge) (mkRawNatLit 64) xs xs
  let len := mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) m
  let merged := mkApp2 (mkConst ``Nat.beq) len (mkRawNatLit 64)
  let chain := mkApp2 (mkConst ``chain) xs (mkRawNatLit 0)
  let chained := mkApp2 (mkConst ``Option.isSome [0]) (mkConst ``Nat) chain
  for (e,scheme) in [(merged,``Nat.brecOn), (chained,``List.brecOn)] do
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let (result,state) := Lean.Kernel.VM.execute r.val defaultFuel false
    unless result.answer == .true do throwError "failed to evaluate {e}"
    for d in state.decls do
      if d.name == scheme && d.op matches .body (.lam _ (.jump ..) _) then
        throwError "memoized a linear recursion in {e}"

-- The callback escapes into a function that invokes it twice.
def applyTwice (f : Nat → Nat) (x : Nat) := f x + f x

def twiceStep : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => applyTwice (fun y => twiceStep n y) x

-- One occurrence of the recursive function can be called several times.
def aliasStep : Nat → Nat → Nat
  | 0, x => x
  | n+1, x =>
    let f := aliasStep n
    f x + f x

def partialStep : Nat → Nat → Nat → Nat
  | 0, x, y => x * y
  | n+1, x, y =>
    let f := partialStep n x
    f y + f y

-- The callback is captured under a long chain of applications.
def captureStep : Nat → Nat → Nat
  | 0, x => x
  | n+1, x =>
    if x == 0 then x
    else
      id <| id <| id <| id <| id <| id <| id <| id <| id <| id <|
        let f := fun y => captureStep n y
        f x + f x

run_cmd do
  let env := (← getEnv).toKernelEnv
  for f in [``twiceStep, ``aliasStep, ``captureStep, ``partialStep] do
    let x := mkApp2 (mkConst f) (mkRawNatLit 16) (mkRawNatLit 1)
    let x := if f == ``partialStep then mkApp x (mkRawNatLit 1) else x
    let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit (2^16))
    let some r := compile env e 1024 | throwError "could not compile {f}"
    unless (Lean.Kernel.VM.run r.val 2000).answer == .true do throwError "recomputed callback in {f}"

-- The unused branch has exponentially many paths and only 20 shared subexpressions.
def skip : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => if x == 0 then x else skip n x

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some (.defnInfo d) := env.find? ``skip | throwError "expected skip"
  let some (.defnInfo m) := env.find? (``skip ++ `_f) | throwError "expected step function"
  let deep := m.value.replace fun e => do
    guard (e.isAppOfArity ``ite 5)
    let .app (.app t x) y := e | none
    return mkApp2 t x (Nat.iterate (fun b => mkApp2 t b b) 20 y)
  let f := d.value.replace fun e => if e.isConstOf m.name then some deep else none
  if deep == m.value || f == d.value then throwError "expected a conditional step"
  let term := mkApp2 f (mkRawNatLit 2) (mkRawNatLit 0)
  let e := mkApp2 (mkConst ``Nat.beq) term (mkRawNatLit 0)
  let start ← IO.getNumHeartbeats
  unless evaluate env e 2000 == .true do throwError "failed to skip the unused branch"
  if (← IO.getNumHeartbeats) - start > 100000 then throwError "expanded the shared conditional"

-- Swapping the arguments yields at most two saturated calls per depth.
def swapArgs : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | n+1, x, y => swapArgs n x y + swapArgs n y x

def swapList : List Nat → Nat → Nat → Nat
  | [], x, _ => x
  | _::xs, x, y => swapList xs x y + swapList xs y x

run_cmd do
  let env := (← getEnv).toKernelEnv
  let n := mkRawNatLit 14
  for f in [mkApp (mkConst ``swapArgs) n, mkApp (mkConst ``swapList) (mkApp (mkConst ``List.range) n)] do
    for (x,y) in [(1,1),(1,2)] do
      let arg := mkApp2 f (mkRawNatLit x) (mkRawNatLit y)
      let e := mkApp2 (mkConst ``Nat.beq) arg (mkRawNatLit ((x+y) * 2^13))
      let some r := compile env e 1024 | throwError "could not compile recursive calls"
      unless (Lean.Kernel.VM.run r.val 3000).answer == .true do throwError "recomputed recursive calls"

-- Only sixteen distinct four-bit windows are possible at each depth.
def shiftArray : Nat → Array Nat → Nat
  | 0, a => a.size
  | n+1, a =>
    let t := a.extract 1 a.size
    shiftArray n (t.push 0) + shiftArray n (t.push 1)

def shiftBytes : Nat → ByteArray → Nat
  | 0, a => a.size
  | n+1, a =>
    let t := a.extract 1 a.size
    shiftBytes n (t.push 0) + shiftBytes n (t.push 1)

run_cmd do
  let env := (← getEnv).toKernelEnv
  for (f,a) in [(``shiftArray,toExpr (#[0,0,0,0] : Array Nat)), (``shiftBytes,toExpr (ByteArray.mk #[0,0,0,0]))] do
    let x := mkApp2 (mkConst f) (mkRawNatLit 24) a
    let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit (4 * 2^24))
    let some r := compile env e 1024 | throwError "could not compile {f}"
    unless (Lean.Kernel.VM.run r.val 60000).answer == .true do throwError "recomputed windows in {f}"

-- A step may call itself twice with different arguments of the same size.
def swapStrings : Nat → String → String → Nat
  | 0, x, _ => x.utf8ByteSize
  | n+1, x, y => swapStrings n x y + swapStrings n y x

run_cmd do
  let env := (← getEnv).toKernelEnv
  for len in [1,512] do
    let str c := mkStrLit (String.ofList (List.replicate len c))
    let arg := mkApp3 (mkConst ``swapStrings) (mkRawNatLit 14) (str 'a') (str 'b')
    let e := mkApp2 (mkConst ``Nat.beq) arg (mkRawNatLit (len * 2^14))
    let some r := compile env e 1024 | throwError "could not compile string recursion"
    unless (Lean.Kernel.VM.run r.val 3000).answer == .true do throwError "recomputed string recursion"

-- Rotation yields three calls per level. The cache must distinguish
-- levels even when all string lengths agree.
def rotate : Nat → String → String → String → Nat
  | 0, x, y, z => x.utf8ByteSize + y.utf8ByteSize + z.utf8ByteSize
  | n+1, x, y, z => rotate n x y z + rotate n y z x

run_cmd do
  let env := (← getEnv).toKernelEnv
  for len in [0,512,200000] do
    let str c := mkStrLit (String.ofList (List.replicate len c))
    let arg := mkApp4 (mkConst ``rotate) (mkRawNatLit 24) (str 'a') (str 'b') (str 'c')
    let e := mkApp2 (mkConst ``Nat.beq) arg (mkRawNatLit (3 * len * 2^24))
    let some r := compile env e 1024 | throwError "could not compile rotation"
    unless (Lean.Kernel.VM.run r.val 4000).answer == .true do throwError "recomputed rotation at length {len}"

-- Each level can revisit the same index along different paths.
def paths : Nat → Nat → String → Nat
  | 0, i, s => i + s.utf8ByteSize
  | n+1, i, s => paths n i s + paths n ((i+1)%12) s

run_cmd do
  let env := (← getEnv).toKernelEnv
  for len in [0,512] do
    let str := mkStrLit (String.ofList (List.replicate len 'a'))
    let arg := mkApp3 (mkConst ``paths) (mkRawNatLit 32) (mkRawNatLit 0) str
    let e := mkApp2 (mkConst ``Nat.beq) arg (mkRawNatLit 0)
    let some r := compile env e 1024 | throwError "could not compile paths"
    unless (Lean.Kernel.VM.run r.val 16000).answer == .false do throwError "lost paths at length {len}"

-- A change in the size of the result must not turn a rotation
-- into a traversal of the whole call tree.
def rows : Nat → Nat → String → String → String → Array Nat
  | 0, m, x, y, z => Array.replicate m (x.utf8ByteSize + y.utf8ByteSize + z.utf8ByteSize)
  | n+1, m, x, y, z =>
    let a := rows n m x y z
    let b := rows n m y z x
    Array.replicate m (a.getD 0 0 + b.getD 0 0)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let str c := mkStrLit (String.ofList (List.replicate 512 c))
  for m in [8,2048] do
    let a := mkApp5 (mkConst ``rows) (mkRawNatLit 24) (mkRawNatLit m) (str 'a') (str 'b') (str 'c')
    let x := mkApp4 (mkConst ``Array.getD [.zero]) (mkConst ``Nat) a (mkRawNatLit 0) (mkRawNatLit 0)
    let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit (1536 * 2^24))
    let some r := compile env e 1024 | throwError "could not compile array rotation"
    unless (Lean.Kernel.VM.run r.val 4000).answer == .true do throwError "lost array rotation at size {m}"

-- Only one element of each row is read. The table must not keep every row.
def fresh (i : Nat) : Array Nat :=
  let x := i + 1
  Array.replicate 32768 x

def checkRows (n : Nat) : Bool :=
  (List.range n).all fun i => (fresh i).getD i 0 == i + 1

run_cmd do
  let env := (← getEnv).toKernelEnv
  let e := mkApp (mkConst ``checkRows) (mkRawNatLit 32)
  let some r := compile env e 1024 | throwError "could not compile"
  let p := r.val
  let fuel := 5000
  let init : Store := { left := fuel, state := {p.state with decls := p.decls} }
  let depth := 4 * fuel + 1
  let (v, s) := (Lean.Kernel.VM.eval p depth #[] p.main >>= Lean.Kernel.VM.force p depth).run init
  unless v matches .ctor ``Bool.true .. do throwError "wrong result"
  let mut held := 0
  for entry in s.memo.slots do
    for row in entry.rows do
      for call in row do
        if call.value matches .array _ then held := held + 1
    if entry.value matches .array _ then held := held + 1
    for call in entry.recent do
      if call.value matches .array _ then held := held + 1
  if held > Memo.largeCapacity then throwError "retained {held} temporary arrays"

-- Each level of a three-way walk has only 2*n+1 distinct positions.
-- A wrapper, the order of the fields and the word size must preserve sharing.
structure Position where
  x : Int

def walk : Nat → Position → Nat
  | 0, p => p.x.natAbs ^ 2
  | n+1, p => walk n ⟨p.x+1⟩ + walk n p + walk n ⟨p.x-1⟩

structure Point where
  x : Nat
  y : Nat
  z : Nat

def move : Nat → Point → Nat
  | 0, p => p.x + p.y + p.z
  | n+1, p => move n {p with x := p.x+2} + move n {p with x := p.x+1} + move n p

def high : Nat → BitVec 128 → Nat
  | 0, x => x.toNat / 0x1_0000_0000_0000_0000
  | n+1, x => high n (x+0x2_0000_0000_0000_0000) + high n (x+0x1_0000_0000_0000_0000) + high n x

def signed (n : Nat) := walk n ⟨0⟩
def first (n : Nat) := move n ⟨0,0,0⟩
def wide (n : Nat) := high n 0

run_cmd do
  let env := (← getEnv).toKernelEnv
  let n := 16
  for (name,expected) in [(``signed,2*n*3^(n-1)),(``first,n*3^n),(``wide,n*3^n)] do
    let x := mkApp (mkConst name) (mkRawNatLit n)
    let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit expected)
    let some r := compile env e 1024 | throwError "could not compile {name}"
    unless (Lean.Kernel.VM.run r.val 40000).answer == .true do throwError "lost sharing in {name}"

-- A large unchanged list and two alternating records. At each depth
-- the result depends on which record is first.
def swapPoints (xs : List Nat) : Nat → Point → Point → Nat
  | 0, p, _ => xs.headD 0 + p.x
  | n+1, p, q => swapPoints xs n p q + swapPoints xs n q p + p.x

def checkPoints (k : Nat) :=
  swapPoints (List.range k) 14 ⟨0,0,0⟩ ⟨1,0,0⟩ == 2^14 - 1

run_cmd do
  let env := (← getEnv).toKernelEnv
  for size in [1,300] do
    let e := mkApp (mkConst ``checkPoints) (mkRawNatLit size)
    let some r := compile env e 1024 | throwError "could not compile"
    unless (Lean.Kernel.VM.run r.val 3000).answer == .true do throwError "lost sharing at size {size}"

-- Each level reads the same array. The changing indices must still
-- distinguish calls when the array fills the entire buffer budget.
structure Scores where
  table : Array Nat

def score (input : Scores) : Nat → Nat → Nat
  | 0, i => input.table.getD i 0 + i
  | n+1, i => score input n (i+2) + score input n (i+1) + score input n i

def checkScore (n k : Nat) := score ⟨Array.replicate k 1⟩ n 0 == (n+1)*3^n

run_cmd do
  let env := (← getEnv).toKernelEnv
  for size in [1024,32768,131072] do
    let e := mkApp2 (mkConst ``checkScore) (mkRawNatLit 80) (mkRawNatLit size)
    let some r := compile env e 1024 | throwError "could not compile"
    unless (Lean.Kernel.VM.run r.val 300000).answer == .true do throwError "lost sharing at size {size}"

end Lean.Kernel.VM.Core.RecursiveSharingTests
