module
meta import Lean
meta import all Lean.Kernel.VM.Core

/-! Compile equation-compiler output for structural recursion on naturals and lists. -/

namespace Lean.Kernel.VM.Core.HistoryTests
open Lean Meta Elab Command

def dropBelow (lo : Nat) : List (Nat × Bool) → List (Nat × Bool)
  | [] => []
  | (n, b) :: xs => if n < lo then dropBelow lo xs else (n, b) :: xs

inductive CommandTree where
  | leaf (n : Nat)
  | block (xs : List CommandTree)

-- Each step propagates the new constructor to one more field.
def lag : List Nat → CommandTree × CommandTree
  | [] => (.leaf 0, .leaf 0)
  | _::xs => (.block [], (lag xs).1)

def lag3 : Nat → CommandTree × CommandTree × CommandTree
  | 0 => (.leaf 0, .leaf 0, .leaf 0)
  | n+1 => let x := lag3 n; (.block [], x.1, x.2.1)

def block? : CommandTree → Bool
  | .block _ => true
  | _ => false

-- The base case gives no information about the recursive element layout.
def transform {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: transform f xs

-- The second argument is forwarded unchanged through recursive calls.
def join {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: join xs ys

def concat {α : Type} : List (List α) → List α
  | [] => []
  | xs :: xss => join xs (concat xss)

-- Only the Boolean accumulator changes.
def joinIfEven {α : Type} : List α → Bool → List α → List α
  | [], keep, ys => if keep then ys else []
  | x :: xs, keep, ys => x :: joinIfEven xs (!keep) ys

def concatIfEven {α : Type} : List (List α) → List α
  | [] => []
  | xs :: xss => joinIfEven xs true (concatIfEven xss)

def stopped : Nat → Nat
  | 0 => 0
  | n+1 => if n < 20 then stopped n else n

def total (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => total x i + i + 1

def sum (b : Nat) : List Nat → Nat
  | [] => b
  | x :: xs => Nat.add x (sum b xs)

def step (op : Nat → Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => base
  | i+1 => op i (step op base i)

def isEven : Nat → Bool
  | 0 => true
  | i+1 => ! isEven i

def twice : Nat → Nat
  | 0 => 1
  | k+1 => Nat.add (twice k) (twice k)

def all : List Bool → Bool
  | [] => true
  | x :: xs => x && all xs

def multistep (k : Nat) : List Nat → Nat
  | [] => k
  | x :: xs =>
    let recursive := multistep k xs
    Nat.add x (Nat.add recursive recursive)

def pointwise (rows : List (Nat → Nat)) : Nat → Nat :=
  rows.foldr (fun r acc i => r i + acc i) (fun _ => 0)

def addCubes (rows : List (Nat → Nat → Nat → Nat)) : Nat → Nat → Nat → Nat :=
  rows.foldr (fun r acc i j k => r i j k + acc i j k) (fun _ _ _ => 0)

def addTables (rows : List (Nat → Nat → Nat)) : Nat → Nat → Nat :=
  rows.foldr (fun r acc i j => r i j + acc i j) (fun _ _ => 0)

def subsets (xs : List Nat) : List (List Nat) :=
  xs.foldr (fun x rows => rows.flatMap (fun ys => [ys, x :: ys])) [[]]

def splitLast {α : Type _} : List α → List α × Option α
  | [] => ([], none)
  | [x] => ([], some x)
  | x :: xs =>
    let (init,last) := splitLast xs
    (x :: init,last)

structure Cell where
  value : Nat
  α : Type
  data : α

def cells := [Cell.mk 3 Nat 0, Cell.mk 5 Nat 0, Cell.mk 8 Nat 0]

def through : List (Nat → Nat) → Nat
  | [] => 1
  | f :: fs => f (through fs)

def attachFn {α : Type} (f : α) (tail : List α) := f :: tail

def nonempty (n : Nat) [h : NeZero n] : Nat :=
  match n, h with
  | 0, h => False.elim (h.out rfl)
  | k+1, _ => k

def emptyFns : Nat → List (Fin 0 → Nat)
  | 0 => [Fin.elim0]
  | _ + 1 => []

def count : List (Fin 0 → Nat) → Nat
  | [] => 0
  | _ :: xs => count xs + 1

def runAll : List (Nat → Nat) → Nat → Nat
  | [], x => x
  | f :: fs, x => runAll fs (f x)

def checks : List (Nat → Nat) → Nat → Bool
  | [], _ => true
  | f :: fs, x => f x == x && checks fs x

mutual
  def scan : List Nat → Option Nat
    | [] => none
    | x :: xs => if x == 0 then some x else if flag xs then some x else none
  def flag : List Nat → Bool
    | [] => false
    | x :: xs => if x == 3 then true else (scan xs).isSome
end

mutual
  def width : List Nat → Option Nat
    | [] => none
    | x :: xs =>
      if x == 0 then some 0
      else if x == 1 then escaped xs
      else (width xs).map (· + 1)
  def escaped : List Nat → Option Nat
    | [] => none
    | _ :: xs => (width xs).map (· + 2)
end

mutual
  def phase : Nat → Nat
    | 0 => 0
    | n+1 => if n == 9 then 3 else nextPhase n
  def nextPhase : Nat → Nat
    | 0 => 1
    | n+1 => phase n + 2
end

mutual
  def double : Nat → Nat
    | 0 => 1
    | n+1 => twiceMore n + twiceMore n
  def twiceMore : Nat → Nat
    | 0 => 1
    | n+1 => double n + double n
end

def oddValue : Nat → Option Nat
  | 0 => none
  | i+1 => if i == 2 then some i else oddValue i

mutual
  def first : Nat → Nat → Option Nat
    | 0, _ => none
    | n+1, x => if x == 0 then some n else second n x (x+1)
  termination_by structural n _ => n
  def second : Nat → Nat → Nat → Option Nat
    | 0, _, _ => none
    | n+1, x, y => if third n (y-x) then some y else none
  termination_by structural n _ _ => n
  def third : Nat → Nat → Bool
    | 0, _ => false
    | n+1, x => (first n (x-1)).isSome
  termination_by structural n _ => n
end

mutual
  def advance : List Nat → Nat → Nat
    | [], x => x
    | y :: ys, x => hop ys (x+y) (x+1)
  def hop : List Nat → Nat → Nat → Nat
    | [], x, y => x+y
    | y :: ys, x, z => advance ys (x+y+z)
end

inductive Fragment where
  | payload (xs : List Nat)
  | skip (xs : List Nat)

def annotateFirst : List Fragment → List Fragment
  | .payload xs :: rest => .payload (1 :: xs) :: rest
  | .skip ys :: rest => .skip ys :: annotateFirst rest
  | [] => []

def fragments (n : Nat) := (List.range n).map fun i =>
  if i == 2 then Fragment.payload (List.range i) else Fragment.skip (List.range i)

def preservesCount (n : Nat) := (annotateFirst (fragments n)).length == n

run_cmd do
  let env := (← getEnv).toKernelEnv
  for n in [1,3] do
    let e := mkApp (mkConst ``preservesCount) (mkRawNatLit n)
    unless evaluate env e == .true && Spec.evalBool (.kernel env) e 10000 == .true do
      throwError "failed to carry the element layout through {e}"

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(pointwise [id, Nat.succ] 3 = 7), LBool.true),
      (← `(pointwise [] 5 = 0), .true),
      (← `(addCubes [fun i j k => i + 2 * j + 3 * k] 1 2 3 = 14), .true),
      (← `(pointwise [Nat.succ, fun x => x * 2] 4 = 12), .false),
      (← `(block? (lag [1,2]).2 = true), .true),
      (← `(block? (lag [1]).2 = true), .false),
      (← `(block? (lag3 3).2.2 = true), .true),
      (← `(block? (lag3 2).2.2 = true), .false),
      (← `((transform CommandTree.leaf [1,2,3]).length = 3), .true),
      (← `((transform id [CommandTree.leaf 0]).isEmpty = true), .false),
      (← `((transform (fun x => [x.val]) [CommandTree.leaf 0].attach).length = 1), .true),
      (← `((transform CommandTree.leaf []).isEmpty = true), .true),
      (← `((concat [[CommandTree.block []]]).length = 1), .true),
      (← `((concat [[CommandTree.block [.leaf 1]], [.leaf 0]]).length = 1), .false),
      (← `((concatIfEven [[CommandTree.block [.leaf 1]], [.leaf 0]]).length = 2), .false),
      (← `((concatIfEven [[CommandTree.block [], .leaf 1], [.leaf 0]]).length = 3), .true),
      (← `(addTables [Nat.add, Nat.mul] 3 2 = 11), .true),
      (← `(addTables [fun i j => i + j] 3 2 = 6), .false)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"

meta def checkDecisions (cases : Array (TSyntax `term × LBool)) : Term.TermElabM Unit := do
  for (prop, expected) in cases do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(first 1 0 = some 0), LBool.true),
    (← `(first 3 8 = some 9), .false),
    (← `(first 4 8 = some 9), .true),
    (← `(second 3 1 2 = some 2), .true),
    (← `(third 2 1 = true), .true),
    (← `(advance [1,2,3] 5 = 32), .true),
    (← `(hop [1,2] 3 4 = 19), .true),
    (← `(phase 10 = 3), .true),
    (← `(phase 14 = 7), .true),
    (← `(nextPhase 13 = 6), .false),
    (← `(scan [] = none), LBool.true),
    (← `(scan [2,3] = some 2), .true),
    (← `(scan [2,4,0] = some 4), .false),
    (← `(flag [1,0] = true), .true),
    (← `(flag [1,1] = true), .false),
    (← `(width [2,1,0,0] = some 3), .true),
    (← `(escaped [2,1,0,0] = some 4), .true),
    (← `(escaped [] = some 0), .false)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(total 3 0 = 3), .true),
    (← `(total 4 5 = 19), .true),
    (← `((subsets [2,3]).length = 4), .true),
    (← `((subsets [2,3]).all (fun ys => ys.length < 2) = true), .false),
    (← `((oddValue 1).getD 9 = 9), .true),
    (← `((oddValue 4).getD 9 = 9), .false),
    (← `(([1,2,3].find? (· == 2)).getD 9 = 2), .true),
    (← `(([1,2,3].find? (· == 4)).getD 9 = 4), .false),
    (← `(total 2 3 = 9), .false),
    (← `(sum 3 [2,3,7] = 15), .true),
    (← `(sum 3 [2,3,7] = 16), .false),
    (← `((splitLast ([] : List Nat)).1.length = 0), .true),
    (← `((splitLast [1,2,3]).1.length = 2), .true),
    (← `((splitLast [1,2,3]).2.getD 0 = 2), .false),
    (← `((splitLast [1,2,3]).2.getD 0 = 3), .true),
    (← `((splitLast cells).1.length = 2), .true),
    (← `(((splitLast cells).2.getD ⟨0,Nat,0⟩).value = 8), .true),
    (← `(sum 7 [] = 7), .true)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(through [(· + 1), (2 * ·)] = 3), .true),
    (← `(through [(· + 1), (2 * ·)] = 4), .false),
    (← `(through [] = 1), .true),
    (← `(through ([Nat.succ] ++ [(2 * ·)]) = 3), .true),
    (← `(through ([Nat.succ] ++ [(2 * ·)]) = 4), .false),
    (← `(count (emptyFns 0 ++ emptyFns 1) = 1), .true),
    (← `(count (emptyFns 0 ++ emptyFns 0) = 1), .false),
    (← `(through (attachFn Nat.succ []) = 2), .true),
    (← `(through (attachFn Nat.succ [Nat.succ, (2 * ·)]) = 4), .true),
    (← `(through (attachFn Nat.succ [Nat.succ, (2 * ·)]) = 5), .false),
    (← `(nonempty 3 = 2), .true),
    (← `(nonempty 4 = 2), .false),
    (← `(runAll [(· + 1), (2 * ·)] 1 = 4), .true),
    (← `(runAll [(· + 1), (2 * ·)] 1 = 3), .false),
    (← `(checks [id, (2 * ·)] 0 = true), .true),
    (← `(checks [id, (2 * ·)] 1 = true), .false),
    (← `(sum 3 ([2,3,7].map Nat.succ) = 18), .true),
    (← `((([2,3] : List Nat).map Nat.succ).foldr Nat.add 0 = 7), .true)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `((([1,2,2,3] : List Nat).foldr (fun a l => a :: l) []).length = 4), .true),
    (← `((([1,2,2,3] : List Nat).foldr (fun a l => if a > 1 then a :: l else l) []).length = 3), .true),
    (← `((([2,3] : List UInt8).map UInt8.toBitVec).foldr BitVec.add 0#8 = 5#8), .true),
    (← `((([2,3] : List Nat).map Nat.succ).isEmpty = true), .false),
    (← `((([] : List Nat).map Nat.succ).isEmpty = true), .true),
    (← `(step Nat.add 2 4 = 8), .true),
    (← `(step (fun _ x => Nat.succ x) 5 4 = 10), .false),
    (← `(isEven 8 = true), .true),
    (← `(isEven 7 = true), .false),
    (← `(twice 4 = 16), .true),
    (← `(twice 4 = 15), .false),
    (← `(all [true,true] = true), .true),
    (← `(all [true,false,true] = true), .false),
    (← `(multistep 5 [2,3] = 28), .true)]

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for prop in #[← `((dropBelow 3 ((1,true) :: List.replicate 1000 (3,false))).isEmpty = false),
                ← `(stopped 50000 = 49999),
                ← `(first 50000 0 = some 49999),
                ← `(width (List.replicate 1000 0) = some 0),
                ← `(flag (List.replicate 1000 3) = true),
                ← `(width (List.replicate 20 2) = none)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    unless evaluate env e 2000 == .true do throwError "forced an unused recursive result in {e}"
  let e := mkApp2 (mkConst ``Nat.beq) (mkApp (mkConst ``double) (mkRawNatLit 20)) (mkRawNatLit (2^20))
  unless evaluate env e 10000 == .true do throwError "duplicated mutual recursion"
  let e := mkApp2 (mkConst ``Nat.beq) (mkApp (mkConst ``twice) (mkRawNatLit 40)) (mkRawNatLit (2^40))
  unless evaluate env e 10000 == .true do throwError "repeated recursive work"
  unless evaluate env e 2 == .undef do throwError "ignored execution fuel"

end Lean.Kernel.VM.Core.HistoryTests
