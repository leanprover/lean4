module
import Lean
import all Lean.Kernel.Nbe.Graph

/-!
Test sharing with different substitutions, repeated finite computations,
deep binders, unsupported terms and resource limits.
-/

open Lean Kernel.Nbe

def repeated (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | k+1 => repeated k + 1

def distinct := (List.range 12).map fun i => repeated i + repeated i

run_meta do
  let env := (← getEnv).toKernelEnv
  let check (e : Expr) (b : LBool) (steps := 1000000) := do
    let r := Graph.evalBool env e steps
    unless r == b do throwError "unexpected result for {e}"
  let beq (x y : Expr) := mkApp2 (mkConst ``Nat.beq) x y
  let lit := mkRawNatLit
  let n := mkApp (mkConst ``List.length [.zero]) (mkConst ``Nat)
  let len := mkApp n (mkConst ``distinct)
  check (beq len (lit 12)) .true
  check (beq len (lit 13)) .false
  check (beq len (lit 12)) .undef 2
  check (mkBVar 0) .undef
  check (mkConst ``Bool) .undef
  let nat := mkConst ``Nat
  let deep := (List.range 175).foldl (fun body _ =>
    mkLet `x nat (lit 5) body) (mkBVar 175)
  let f := mkLambda `a .default nat deep
  check (beq (mkApp f (lit 7)) (mkApp f (lit 9))) .false
  check (beq (mkApp f (lit 7)) (mkApp f (lit 7))) .true
  let v := mkApp (mkConst ``repeated) (mkBVar 0)
  let twice := mkLambda `a .default nat (mkApp2 (mkConst ``Nat.add) v v)
  check (beq (mkApp twice (lit 5)) (mkApp twice (lit 6))) .false
  check (beq (mkApp twice (lit 5)) (lit 12)) .true

def firstValue : Nat → (Nat → Bool) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n+1, f, g => if f n then g n else firstValue n f g

def testPartial : Bool :=
  let f := fun n => n == 4
  let g := fun n => n + 2
  let h := fun n => n + 3
  firstValue 9 f g == 6 && firstValue 9 f h == 7 &&
    firstValue 4 f g == 0 && firstValue 4 f h == 0

def testArithmetic : Bool :=
  let test (x y : Int) (sum product : Int) := x + y == sum && x * y == product
  test (-3) 2 (-1) (-6) && test 3 (-3) 0 (-9) &&
  test (-2) (-4) (-6) 8 && test 0 (-9) (-9) 0 && test 9 10 19 90

run_meta do
  let env := (← getEnv).toKernelEnv
  let some (.defnInfo d) := env.find? ``firstValue | throwError "missing firstValue"
  unless Graph.twoFunctions d.value do throwError "expected two function arguments"
  for name in [``testPartial, ``testArithmetic] do
    let r := Graph.evalBool env (mkConst name) 1000000
    unless r == .true do throwError "unexpected result for {name}"

def testNames (s : String) : Bool :=
  [("prefix-λ", 3), ("prefix-𝒳", 2), ("prefix", 1)].lookup s == some 2

run_meta do
  let env := (← getEnv).toKernelEnv
  for (s,b) in [("prefix-λ", false), ("prefix-𝒳", true), ("prefix", false), ("prefix-𝒴", false)] do
    let r := Graph.evalBool env (mkApp (mkConst ``testNames) (mkStrLit s)) 1000000
    unless r == (if b then .true else .false) do throwError "unexpected result for {s}"

def testCustomLookup : Bool :=
  let _ : BEq String := ⟨fun _ _ => true⟩
  [("x", 3), ("y", 2)].lookup "y" == some 3

run_meta do
  let env := (← getEnv).toKernelEnv
  unless Graph.evalBool env (mkConst ``testCustomLookup) 1000000 == .true do
    throwError "expected the supplied equality instance"

def testIndex : Bool :=
  let xs := [17, 8, 41]
  let f : Fin 3 → Nat := Fin.cases 5 (fun i => i.val + 11)
  xs.get ⟨0, by decide⟩ == 17 && xs.get ⟨2, by decide⟩ == 41 &&
    f 0 == 5 && f 2 == 12 && decide ((-35 : Int) = -35) &&
    !decide ((-35 : Int) = 35) && !decide ((-35 : Int) = -34)

run_meta do
  let env := (← getEnv).toKernelEnv
  unless Graph.evalBool env (mkConst ``testIndex) 1000000 == .true do
    throwError "expected list indexing and finite cases to reduce"

def testAll (n : Nat) : Bool :=
  @decide _ (List.decidableBAll (fun i => i ≤ n) [1, 2, 4])

run_meta do
  let env := (← getEnv).toKernelEnv
  for (n,result) in [(0,LBool.false), (3,.false), (4,.true)] do
    let r := Graph.evalBool env (mkApp (mkConst ``testAll) (mkRawNatLit n)) 1000000
    unless r == result do throwError "unexpected result for bound {n}"

def cancelExample : Bool :=
  (List.finRange 100).all fun i => i.val < 100

run_meta do
  let env := (← getEnv).toKernelEnv
  let polls ← IO.mkRef 0
  let r ← Graph.evalWith env (mkConst ``cancelExample) 32000000 134217728 fun _ => do
    polls.modify (· + 1)
    return false
  unless r.isNone && (← polls.get) == 1 do
    throwError "expected cancellation on the first poll"
  let r ← Graph.evalWith env (mkConst ``testArithmetic) 32000000 134217728 fun _ => pure true
  unless r == some .true do throwError "expected evaluation to continue"

section
variable {R : Type} [DecidableEq R] [Zero R] [One R] [Mul R] [Add R]

def contribution (a b : R) : R := if a = 0 then 0 else if a = 1 then b else a * b

def inner : (n : Nat) → (Fin n → R) → (Fin n → R) → R
  | 0, _, _ => 0
  | n+1, f, g =>
    if f 0 = 0 then inner n (fun i => f i.succ) (fun i => g i.succ)
    else if g 0 = 0 then inner n (fun i => f i.succ) (fun i => g i.succ)
    else contribution (f 0) (g 0) + inner n (fun i => f i.succ) (fun i => g i.succ)
end

opaque unknownEntry : Fin 4 → Nat

def testInner : Bool :=
  let f := fun i : Fin 4 => i.val
  let g := fun i : Fin 4 => if i.val == 2 then 0 else i.val + 2
  inner 4 (fun _ => 0) unknownEntry == 0 &&
  inner 4 f g == 18 && inner 4 f f == 14 && inner 4 g g == 38 &&
  inner 4 g f == 18 && inner 4 f (fun _ => 1) == 6 &&
  inner 4 (fun _ => 0) g == 0 && inner 0 Fin.elim0 Fin.elim0 == (0 : Nat)

run_meta do
  let env := (← getEnv).toKernelEnv
  unless Graph.evalBool env (mkConst ``testInner) 1000000 == .true do
    throwError "expected the fold to skip the second input when the first is zero"
  let .scan .. := Graph.generate ⟨env, 134217728⟩ ``inner 0
    | throwError "expected a finite fold"

structure Coordinates where
  x : Int
  y : Int
  deriving DecidableEq

def testCoordinates : Bool :=
  let a := Coordinates.mk (-2) 3
  decide (a = a) && !decide (a = ⟨2,3⟩) && !decide (a = ⟨-2,-3⟩) &&
    decide (Coordinates.mk 0 (-1) = ⟨0,-1⟩)

run_meta do
  let env := (← getEnv).toKernelEnv
  unless Graph.evalBool env (mkConst ``testCoordinates) 1000000 == .true do
    throwError "expected coordinate comparison"
  let .pair .. := Graph.generate ⟨env, 134217728⟩ ``instDecidableEqCoordinates 0
    | throwError "expected derived equality for two integer fields"

-- The transport in Quot.rec compares the same representatives for
-- different functions. Only the comparison can be shared.
def testTransport : Bool :=
  let q := Quot.mk (fun (x y : Nat) => x = y) 4
  let f := fun (n : Nat) =>
    Quot.recOnSubsingleton (motive := fun _ => Decidable (n = 4)) q (fun _ => inferInstance)
  @decide _ (f 4) && !@decide _ (f 3)

run_meta do
  let env := (← getEnv).toKernelEnv
  unless Graph.evalBool env (mkConst ``testTransport) 1000000 == .true do
    throwError "expected different branches after transport"
