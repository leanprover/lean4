module
import Lean
import all Lean.Kernel.Nbe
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

-- The predicate repeats work on the first field even when the second varies.
def makePairs (n : Nat) := (List.range n).map fun i => (48, i)
def checkPair (p : Nat × Nat) := repeated p.1 == 49 && p.2 < 16
def generated := decide ((makePairs 16).all checkPair = true)
def replicated := decide ((List.replicate 32 (48, 0)).all checkPair = true)
def badLast := decide ((makePairs 17).all checkPair = true)
def ignored := decide ((List.replicate 3 (repeated 5000)).all (fun _ => true) = true)
def nested := decide ((some (makePairs 16)).all (·.all checkPair) = true)
def nestedBad := decide (true = (some (makePairs 17)).all (·.all checkPair))
def checkPairs (cs : Option (List (Nat × Nat))) := cs.all (·.all checkPair)
def wrapped := decide (checkPairs (some (makePairs 16)) = true)
def partialAll := decide (id (makePairs 16).all checkPair = true)
def compound := decide (((makePairs 16).all checkPair && repeated 7 == 8) = true)

run_meta do
  let env := (← getEnv).toKernelEnv
  for (name, expected) in [(``generated, LBool.true), (``replicated, .true), (``badLast, .false),
      (``ignored, .true), (``nested, .true), (``nestedBad, .false), (``wrapped, .true), (``partialAll, .true),
      (``compound, .true)] do
    let some (.defnInfo d) := env.find? name | throwError "expected a definition"
    let steps := if name == ``ignored then 1000 else 100000
    let r ← Graph.evalWith env d.value steps 134217728 (fun _ => pure true)
    unless r == some expected do throwError "unexpected graph result for {name}"
    for e in [d.value, mkConst name] do
      let v ← evalDecisionWith env e 134217728 (fun _ => pure true)
      unless v == expected do throwError "unexpected machine result for {name}"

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

-- Equality within each pair is invariant under renaming. Preserve the
-- equality pattern, including literals in a partially applied predicate.
def equalNames : List (String × String) := [("x", "x"), ("β", "β"), ("cat", "cat")]
def changedNames : List (String × String) := [("x", "x"), ("β", "z")]
def sameShape : List (String × String) := [("x", "x"), ("y", "y")]
def emptyNames : List (String × String) := [("x", "x"), ("", "")]
def sameName : String × String → Bool
  | (x, y) => x == y
def fixedName (x : String) (p : String × String) := p.1 == x
def fixedBody : String × String → Bool
  | (x, _) => x == "x"

example : equalNames.all sameName = true := by decide +kernel
example : changedNames.all sameName = false := by decide +kernel
example : sameShape.all (fixedName "x") = false := by decide +kernel
example : sameShape.all fixedBody = false := by decide +kernel

run_meta do
  let env := (← getEnv).toKernelEnv
  let app (l : Name) (f : Expr) := Id.run do
    let ty := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``String)
    let q := mkApp3 (mkConst ``List.all [.zero]) ty (mkConst l) f
    let e := mkApp2 (mkConst ``instDecidableEqBool) q (mkConst ``Bool.true)
    return mkApp2 (mkConst ``Decidable.decide) (mkApp3 (mkConst ``Eq [.succ .zero])
      (mkConst ``Bool) q (mkConst ``Bool.true)) e
  let grouped (e : Expr) := (Graph.Batch.prepare ⟨env, 134217728⟩ e).isSome
  let good := app ``equalNames (mkConst ``sameName)
  unless grouped good && Graph.evalBool env good 1000000 == .true do
    throwError "expected symbolic equality on all inputs"
  for e in [app ``changedNames (mkConst ``sameName), app ``sameShape (mkApp (mkConst ``fixedName)
      (mkStrLit "x")), app ``emptyNames (mkConst ``sameName)] do
    if grouped e then throwError "unexpected grouping for {e}"
  let fixed := app ``sameShape (mkConst ``fixedBody)
  if Graph.evalBool env fixed 1000000 == .true then
    throwError "a symbolic name cannot stand for a literal in the predicate body"

namespace FiniteSums

def sum (f : Fin 3 → Int) : Int := f 0 + f 1 + f 2
def weight (i : Fin 3) : Int := if i = 0 then -2 else 1
def pair (i j : Fin 3) := weight i * weight j

def valid := decide (∀ i j : Fin 3,
  (sum fun k => pair i k + pair j k) = 0 ∧
  (sum fun k => pair k i * weight j) = 0 ∧
  (sum fun k => pair k j * weight k) = 6 * weight j)
def invalid := decide (∀ i j : Fin 3,
  (sum fun k => pair i k * weight k) = 6 * weight i ∧
  (sum fun k => pair j k * weight k) = 6 * weight i)
def large := decide (∀ i j : Fin 3, 1073741824 * pair i j = pair i j * 1073741824)

run_meta do
  let ctx : Machine.Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let check (n : Name) (expected : LBool) (steps := 1000000) := do
    let some e := (← getConstInfo n).value? | throwError "expected definition"
    let (v,_) := Graph.Grid.runGrid (Graph.eval ctx 8192) e (Graph.initial ctx steps)
    unless Graph.observe v == expected do throwError "unexpected table result for {n}"
  check ``valid .true
  check ``valid .undef 2
  check ``invalid .undef
  check ``large .undef

example : valid = true := by decide +kernel
example : invalid = false := by decide +kernel
example : large = true := by decide +kernel

end FiniteSums


namespace FilterSingleton

def indicator (i j k : Fin 3) : Int :=
  if [i, j].filter (· ≠ 2) = [k] then 1 else 0

def valid := decide (∀ i j k : Fin 3, indicator i j k =
  if (i = k ∧ j = 2 ∧ i ≠ 2) ∨ (i = 2 ∧ j = k ∧ j ≠ 2) then 1 else 0)
def invalid := decide (∀ i j k : Fin 3, indicator i j k =
  if i = k ∧ i ≠ 2 then 1 else 0)

example : valid = true := by decide +kernel
example : invalid = false := by decide +kernel

run_meta do
  let ctx : Machine.Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  unless Graph.Grid.filterOK ctx do throwError "expected filter equations"
  let some e := (← getConstInfo ``valid).value? | throwError "expected definition"
  let (v,_) := Graph.Grid.runGrid (Graph.eval ctx 8192) e (Graph.initial ctx 1000000)
  unless Graph.observe v == .true do throwError "failed to evaluate filter"

end FilterSingleton


namespace FiniteArguments

def entry (p : Fin 3 × Fin 3) : Fin 2 → Fin 2 → Nat :=
  fun i j => 1000*p.1.val + 100*p.2.val + 10*i.val + j.val
def offset (k : Nat) (p : Fin 3 × Fin 3) : Fin 2 → Fin 2 → Nat :=
  fun i j => entry p i j + k
def get (i j : Fin 3) : Fin 2 → Fin 2 → Nat := entry (i,j)

example : ∀ i j : Fin 3, offset 1 (i,j) 0 1 = get i j 0 0 + 2 ∧
    offset 2 (i,j) 1 1 = entry (i,j) 1 1 + 2 := by decide +kernel

example : (∀ i j : Fin 3, offset 0 (i,j) 0 1 = offset 1 (j,i) 0 0) = False := by
  apply propext
  exact iff_false_intro (by decide +kernel)

end FiniteArguments


namespace ListProbe

def holds (p : Bool) :=
  decide (∀ i ∈ [0,1,2,3,4,5], (if p then 0 else i) < 5)

-- A successful probe with the element unavailable applies to every element.
-- When the element is needed, the last element falsifies the predicate.
run_meta do
  let env := (← getEnv).toKernelEnv
  for (p, r) in [(``Bool.true, LBool.true), (``Bool.false, .false)] do
    let e := mkApp (mkConst ``holds) (mkConst p)
    unless Graph.evalBool env e 1000000 == r do
      throwError "unexpected result for {e}"

example : holds true = true := by decide +kernel
example : holds false = false := by decide +kernel

end ListProbe

namespace FiniteProbe

def f (i j k : Fin 3) : Nat := if i.val == 0 then 0 else j.val + k.val
def valid := decide (∀ i j k, f i j k < 5)
def invalid := decide (∀ i j k, f i j k < 4)

run_meta do
  let ctx : Machine.Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for (n,result) in [(``valid,LBool.true), (``invalid,.undef)] do
    let some e := (← getConstInfo n).value? | throwError "expected definition"
    let (v,_) := Graph.Grid.runGrid (Graph.eval ctx 8192) e (Graph.initial ctx 1000000)
    unless Graph.observe v == result do throwError "unexpected result for {n}"

example : valid = true := by decide +kernel
example : invalid = false := by decide +kernel

end FiniteProbe

namespace Diagonal

def mul (i j : Fin 3) : Int := (i.val : Int) * j.val
def valid := decide (∀ i j : Fin 3, mul i i + mul j j = mul j j + mul i i)

-- Repeated arguments must not multiply the size of the table.
run_meta do
  let env := (← getEnv).toKernelEnv
  let ctx : Machine.Context := ⟨env, 134217728⟩
  let x := mkBVar 0
  let axis : Graph.Grid.Axis := ⟨0, #[.fin 0, .fin 1, .fin 2]⟩
  if (Graph.Grid.unfold? ctx [axis] (mkApp2 (mkConst ``mul) x x)).isSome then
    throwError "duplicated table axis"
  unless Graph.evalBool env (mkConst ``valid) 1000000 == .true do throwError "invalid diagonal"

example : valid = true := by decide +kernel

end Diagonal

namespace FiniteBranches

def nested (n : Nat) := decide (∀ i : Fin n, ∀ j : Fin (i.val + 1), j.val ≤ i.val)
def counterexample := decide (∀ i : Fin 4, ∀ j : Fin i.val, j.val < 2)
def within (xs : List Nat) (k : Nat) := xs.all fun n => decide (n < k)
def rangeCheck (n : Nat) (k : Nat) := (List.finRange n).all fun i => decide (i.val < k)

run_meta do
  let env := (← getEnv).toKernelEnv
  let check := fun e (b : Bool) => do
    let expected := if b then LBool.true else LBool.false
    unless Graph.evalBool env e 100000 == expected do
      throwError "incorrect quantifier result for {e}"
  check (mkConst ``counterexample) false
  for n in [0, 1, 7] do
    check (mkApp (mkConst ``nested) (mkRawNatLit n)) true
    for k in [0, 2, 8] do
      check (mkApp2 (mkConst ``within) (toExpr (List.range n)) (mkRawNatLit k)) (n ≤ k)
      check (mkApp2 (mkConst ``rangeCheck) (mkRawNatLit n) (mkRawNatLit k)) (n ≤ k)

end FiniteBranches

namespace ArithmeticRecords

structure PairInt (d : Nat) where
  x : Int
  y : Int
  deriving DecidableEq

instance {d} : Add (PairInt d) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance {d} : Mul (PairInt d) := ⟨fun a b => ⟨a.x * b.x + d * a.y * b.y, a.x * b.y + a.y * b.x⟩⟩

def compute (d : Nat) : PairInt d :=
  let a : PairInt d := ⟨1, -1⟩
  let b : PairInt d := ⟨1, 1⟩
  (a + a) * b

def verify (n m : Nat) : Bool :=
  decide (compute n = ⟨2 - (m : Int) * 2, 0⟩)

def mixed := verify 1 1 && verify 3 3 && !verify 1 3 && !verify 3 1

run_meta do
  let env := (← getEnv).toKernelEnv
  let .decision .. := Graph.generate ⟨env, 134217728⟩ ``instDecidableEqPairInt 0
    | throwError "expected equality on a parameterized record"
  unless Graph.evalBool env (mkConst ``mixed) 100000 == .true do
    throwError "incorrect record arithmetic"

example : mixed = true := by decide +kernel

end ArithmeticRecords

namespace NumeralTable

def classify (i j : Nat) : Nat :=
  match i, j with
  | 0, 0 | 1, 2 => 10
  | 0, 1 => 20
  | _, _ => i + j

def check (i j k : Nat) := decide (classify i j = k)

run_meta do
  let env := (← getEnv).toKernelEnv
  let .table .. := Graph.generate ⟨env, 134217728⟩ ``classify 0
    | throwError "expected numeral matcher"
  for (i,j,k,b) in [(0,0,10,true), (1,2,10,true), (0,1,20,true),
      (1,3,4,true), (0,2,10,false), (3,1,20,false)] do
    let e := mkApp3 (mkConst ``check) (mkRawNatLit i) (mkRawNatLit j) (mkRawNatLit k)
    unless Graph.evalBool env e 100000 == (if b then .true else .false) do
      throwError "incorrect matcher result for {e}"

end NumeralTable

namespace UniformIndex

def outer (b : Bool) :=
  decide (∀ i : Fin 4, ∀ j : Fin 3, if b then True else i.val + j.val < 5)

def inner (n : Nat) :=
  decide (∀ i : Fin 4, ∀ j : Fin 3, i.val < n ∨ j.val < 2)

run_meta do
  let env := (← getEnv).toKernelEnv
  let check := fun n x b => do
    let e := mkApp (mkConst n) x
    unless Graph.evalBool env e 100000 == b do
      throwError "incorrect quantifier result for {e}"
  check ``outer (toExpr true) .true
  check ``outer (toExpr false) .false
  check ``inner (toExpr 4) .true
  check ``inner (toExpr 3) .false

end UniformIndex

namespace FiniteLoops

def poly (i j : Fin 3) : Int :=
  let t (a b : Fin 2) := if (i == j) && (a == b) then (-3 : Int) else 2
  t 0 0 * t 1 1 + t 0 1

def valid := decide (∀ i j : Fin 3, i = j → poly j i = 11)
def invalid := decide (∀ i j : Fin 3, i = j → poly j i = 6)
def both := decide (∀ i j : Fin 3, poly i j = if i = j then 11 else 6)

structure Triple where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

instance : Add Triple := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Mul Triple := ⟨fun x y => ⟨x.a * y.a, x.b * y.b, x.c * y.c⟩⟩

def row (i : Fin 3) : Triple :=
  if i = 0 then ⟨-1, 0, 3⟩ else ⟨2, -2, 1⟩

def rows (xs : List (Fin 3)) := xs.all fun i => (List.finRange 3).all fun j =>
  !(i == j && j != 2) || decide (row i + row j = row i * (⟨2, 2, 2⟩ : Triple))

def wrong (xs : List (Fin 3)) := xs.all fun i =>
  decide (row i + row i = (⟨-2, 0, 6⟩ : Triple))

def allGood := decide (rows (List.finRange 3) = true)
def laterBad := decide (wrong (List.finRange 3) = true)

run_meta do
  let env := (← getEnv).toKernelEnv
  let ctx := Machine.Context.mk env 134217728
  for (n,expected) in [(``valid,true), (``both,true), (``invalid,false), (``allGood,true), (``laterBad,false)] do
    let some (.defnInfo d) := env.find? n | throwError "expected a definition"
    let (v,_) := Graph.Walk.run (Graph.eval ctx 8192) d.value {Graph.initial ctx 1000000 with pairs := true}
    if expected then
      unless Graph.observe v == .true do throwError "expected the loop evaluator to prove {n}"
    else
      unless Graph.observe v == .undef do throwError "unexpected loop result for {n}"
    unless Graph.evalBool env d.value 1000000 == (if expected then .true else .false) do
      throwError "incorrect graph result for {n}"

end FiniteLoops

namespace LazyCompilation

-- The two children share the same expression. Expanding it as a tree
-- would exceed the graph compiler's size limit.
run_meta do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let mut big := mkRawNatLit 0
  for _ in [:24] do big := mkApp2 (mkConst ``Nat.add) big big
  let ignore := mkLambda `x .default nat (mkConst ``Bool.true)
  let check (e : Expr) (b : LBool) := do
    unless Graph.evalBool env e 128 == b do
      throwError "incorrect graph result with an unused argument"
  check (mkApp ignore big) .true
  check (mkLet `x nat big (mkConst ``Bool.false)) .false
  let body := mkLet `y nat big (mkApp2 (mkConst ``Nat.beq) (mkBVar 1) (mkRawNatLit 7))
  let f := mkLambda `x .default nat body
  check (mkApp f (mkRawNatLit 7)) .true
  check (mkApp f (mkRawNatLit 8)) .false

end LazyCompilation

namespace HiddenQuantifier

-- The quantifier instruction must also work below a binder, with the
-- instance passed as a parameter and a continuation waiting for its bit.
def useDecision {p : Prop} (d : Decidable p) := !(@decide p (id d))

def test (k : Nat) : Bool :=
  useDecision (p := ∀ _i _j : Fin 64, repeated k = 49) inferInstance

run_meta do
  let env := (← getEnv).toKernelEnv
  for (n, expected) in [(48, LBool.false), (49, .true)] do
    let e := mkApp (mkConst ``test) (mkRawNatLit n)
    unless evalBool env e 20000 == expected do
      throwError "failed on hidden quantifier for {n}"

end HiddenQuantifier

namespace Materialized

inductive Tree where
  | leaf (n : Nat)
  | branch (children : List Tree)
  deriving Lean.ToExpr

mutual
  def valid : Tree → Bool
    | .leaf n => n != 0
    | .branch ts => validAll ts

  def validAll : List Tree → Bool
    | [] => true
    | t :: ts => valid t && validAll ts
end

-- List.all can consume these constructors directly, including under a wrapper.
def trees : List Tree := by_elab
  return Lean.toExpr <| (List.range 32).map fun i =>
    Tree.branch ((List.range 6).map fun j => Tree.branch [.leaf (6 * i + j + 1), .leaf (j + 1)])

def direct := trees.all valid
def wrapped := (id trees).all (id valid)
def rejected := trees.all (fun t => valid t && !valid t)

run_meta do
  let env := (← getEnv).toKernelEnv
  for (name, expected) in [(``direct, LBool.true), (``wrapped, .true), (``rejected, .false)] do
    unless evalBool env (mkConst name) 5000 == expected do
      throwError "failed on materialized input for {name}"

end Materialized
