module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Fix
meta import all Lean.Kernel.VM.InputSlot
meta import all Lean.Kernel.VM.Refinement.Nat

/-! Check recursion with a decreasing Nat measure and captured data. -/

namespace Lean.Kernel.VM.Core.FixTests
open Lean Elab Command Meta

def total : Nat → Nat :=
  WellFounded.Nat.fix (motive := fun _ => Nat) (fun n => n)
    (fun n step => match n with
      | 0 => 0
      | k+1 => n + step k (Nat.lt_succ_self _))

def halfCount (n : Nat) : Nat :=
  if h : n = 0 then 0 else 1 + halfCount (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def measureList : List Nat → Nat :=
  WellFounded.Nat.fix (motive := fun _ => Nat) (fun xs => xs.length)
    (fun xs step => match xs with
      | [] => 0
      | y::ys => y + step ys (Nat.lt_succ_self _))

def isEven : Nat → Bool :=
  WellFounded.Nat.fix (motive := fun _ => Bool) (fun n => n)
    (fun n step => match n with
      | 0 => true
      | k+1 => !step k (Nat.lt_succ_self _))

def addOffset (offset k : Nat) : Nat :=
  WellFounded.Nat.fix (motive := fun _ => Nat) (fun n => n)
    (fun n step => match n with
      | 0 => offset
      | k+1 => offset + step k (Nat.lt_succ_self _)) k

inductive Node where
  | skip
  | nop
  | tip (n : Nat)
  | branch (xs : List Node)
  | fork (xs ys : List Node)

-- Product layouts and recursive child lists can share both fields at each level.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair a b := Refinement.ScalarType.record ``Prod.mk 0 (.cons a (.cons b .nil))
  let fork t := Refinement.ScalarType.record ``Node.fork 4 (.cons (.list t) (.cons (.list t) .nil))
  let leaf := Refinement.ScalarType.record ``Node.skip 0 .nil
  let xs := Nat.iterate (fun t => pair t t) 17 (pair (.list .nat) (.list .bool))
  let tree := Nat.iterate fork 11 leaf
  let rows := Nat.iterate (fun t => Refinement.ScalarType.choice t t) 17 leaf
  let start ← IO.getNumHeartbeats
  let product := FixedPoint.domain env xs
  let children := FixedPoint.domain env (.list tree)
  let members := FixedPoint.members env rows {}
  if (← IO.getNumHeartbeats) - start > 200000 then
    throwError "expanded shared recursive layouts"
  unless product == Nat.iterate (fun t => pair t t) 17 (pair (.chunk .nat) (.chunk .bool)) do
    throwError "merged distinct list layouts"
  unless children matches .chunk (.choice (.record ``Node.fork ..) (.record ``Node.skip ..)) do
    throwError "missed a recursive child"
  unless members.domains[``Node]? == some leaf do throwError "missed a mutual input"
  -- A second occurrence of the first list must retain the intervening join.
  let right := Refinement.ScalarType.choice (.record ``Node.nop 1 .nil) leaf
  let root := Refinement.ScalarType.record ``Node.fork 4 (.cons (.list leaf) (.cons (.list right) .nil))
  unless FixedPoint.domain env (.list root) matches
      .chunk (.choice _ (.choice _ (.record ``Node.nop ..))) do
    throwError "discarded a sibling layout"

-- Mutual parameters may share both copies of a nested sum type.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair t := mkApp2 (mkConst ``PSum [1,1]) t t
  let left t := Refinement.ScalarType.record ``PSum.inl 0 (.cons t .nil)
  let type := Nat.iterate pair 15 (mkConst ``Node)
  let arg := Nat.iterate left 15 (.record ``Node.skip 0 .nil)
  let start ← IO.getNumHeartbeats
  let result := FixedPoint.input env type arg
  if (← IO.getNumHeartbeats) - start > 100000 then
    throwError "expanded a shared sum type"
  unless result.val matches .choice (.record ``PSum.inl ..) (.record ``PSum.inr ..) do
    throwError "missing alternative for a shared sum type"

def bounded (xs : List Node) : List Node :=
  xs.attach.flatMap fun ⟨x,_⟩ =>
    x :: match x with
    | .branch ys => if _h : ys.length < xs.length then bounded ys else []
    | _ => []
termination_by xs.length
decreasing_by exact _h

def copy : List Node → List Node :=
  WellFounded.Nat.fix (motive := fun _ => List Node) (fun xs => xs.length)
    (fun xs step => match xs with
      | [] => []
      | x::ys => x :: step ys (Nat.lt_succ_self _))

def expand (xs : List Node) : List Node :=
  xs.attach.flatMap fun ⟨x,_⟩ =>
    x :: match x with
    | .branch ys => expand ys
    | .fork ys zs => expand ys ++ expand zs
    | _ => []
termination_by sizeOf xs
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem (by assumption : _ ∈ xs)
    simp_all
    omega

noncomputable def weight (xs : List Node) := sizeOf xs

def layers (d : Nat) (xs : List Node) : Nat :=
  match d, xs with
  | 0, _ | _, [] => 0
  | d+1, x::ys =>
    1 + match x with
    | .branch zs => layers d zs
    | .fork us vs => layers d us + layers d vs
    | _ => layers d ys
termination_by d

def narrow (xs : List Node) (d : Nat) : Nat :=
  if h : d = 0 then xs.length else narrow (xs.map id) (d-1)
termination_by d
decreasing_by omega

structure Work where
  xs : List Node
  count : Nat

def countWork (ops : Work) (d : Nat) : Nat :=
  if h : d = 0 then ops.count else
    countWork ⟨ops.xs.map id, ops.xs.length + ops.count⟩ (d-1)
termination_by d
decreasing_by omega

opaque unknown : Nat → Nat

def opaqueBound : Nat → Nat :=
  WellFounded.Nat.fix (motive := fun _ => Nat) unknown (fun _ _ => 1)

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(total 0 = 0), LBool.true),
      (← `(total 3 = 6), .true),
      (← `(total 4 = 9), .false),
      (← `(([2,3,4].map total).getD 2 0 = 10), .true),
      (← `(halfCount 33 = 6), .true),
      (← `(halfCount 17 = 6), .false),
      (← `(measureList [9,2,4] = 15), .true),
      (← `(measureList [] = 2), .false),
      (← `(isEven 12 = true), .true),
      (← `(isEven 11 = true), .false),
      (← `((copy []).length = 0), .true),
      (← `((copy [.skip]).length = 1), .true),
      (← `((copy [.branch [.tip 1],.skip]).length = 3), .false),
      (← `((bounded []).length = 0), .true),
      (← `((bounded [.skip]).length = 1), .true),
      (← `((bounded [.branch [.tip 1],.skip]).length = 3), .true),
      (← `((bounded [.branch [.branch [.tip 1]],.skip,.skip]).length = 5), .false),
      (← `(weight [] = 1), .true),
      (← `(weight [.skip] = 3), .true),
      (← `(weight [.branch [.tip 1]] = 7), .true),
      (← `(weight [.branch []] = 4), .true),
      (← `((expand [.branch [.tip 1],.skip]).length = 3), .true),
      (← `((expand [.fork [.skip] [.branch [.tip 1]],.nop]).length = 5), .true),
      (← `((expand [.branch [.branch [.tip 1]],.skip,.skip]).length = 4), .false),
      (← `(layers 2 [.branch [.tip 3]] = 2), .true),
      (← `(layers 1 [.branch [.tip 3]] = 2), .false),
      (← `(layers 4 [.fork [.skip] [.branch [.nop]]] = 4), .true),
      (← `(narrow [.branch [.tip 1]] 1 = 1), .true),
      (← `(narrow [.skip, .skip] 2 = 1), .false),
      (← `(countWork ⟨[.skip,.tip 1],0⟩ 2 = 4), .true),
      (← `(countWork ⟨[.skip],0⟩ 3 = 2), .false),
      (← `(addOffset 3 4 = 15), .true)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"
  let env := (← getEnv).toKernelEnv
  let e := mkApp2 (mkConst ``Nat.beq) (mkApp (mkConst ``total) (mkRawNatLit 17)) (mkRawNatLit 153)
  let stuck := mkApp2 (mkConst ``Nat.beq) (mkApp (mkConst ``opaqueBound) (mkRawNatLit 2)) (mkRawNatLit 1)
  unless evaluate env stuck == .undef do throwError "ignored an opaque measure"
  unless evaluate env e 2 == .undef do throwError "ignored execution fuel"
  unless evaluate env e 10000 == .true do throwError "failed to evaluate total"

end Lean.Kernel.VM.Core.FixTests
