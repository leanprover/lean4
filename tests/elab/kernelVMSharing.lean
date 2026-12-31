module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Definition
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Initial
meta import all Lean.Kernel.VM.Refinement.NatCode
meta import all Lean.Kernel.VM.Refinement.Nat
meta import all Lean.Kernel.VM.Run

/-! Reuse code across calls with the same argument representations. -/

namespace Lean.Kernel.VM.Core.SharingTests

inductive Axis where
  | x (i : Nat)
  | y (i : Nat)

def locate (p : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if p == x then some x else locate p xs

def finishes (fuel target : Nat) : Bool :=
  match fuel with
  | 0 => false
  | n+1 => n == target || finishes n target

def nestedLoop (fuel n : Nat) : Bool :=
  match fuel with
  | 0 => false
  | k+1 => (finishes n k && (locate k [2,3]).isSome) || nestedLoop k n

open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let e := mkApp2 (mkConst ``locate) (mkBVar 1) (mkBVar 0)
  let Γ : List Refinement.Slot := [.value (.list .nat),.value .nat]
  let ds : DeclBuffer env := { DeclBuffer.empty with limit := 64, inputs := .collect 1 (.cons .nat .nil) }
  let some a := lower lib 512 Γ e ds | throwError "could not compile loop helper"
  let some b := lower lib 512 Γ e a.decls | throwError "could not reuse loop helper"
  let .call i _ := a.code | throwError "missing loop helper"
  let .call j _ := b.code | throwError "missing repeated call"
  unless i == j && a.decls.size == b.decls.size &&
      a.decls.rev.any (fun d => d.name == ``locate && (d.op matches .body (.block ..) | .body (.memo _ (.block ..)))) &&
      a.decls.rank != 0 && a.decls.rank ≤ ds.limit do
    throwError "deferred helper, rank, or sharing lost"
  let some low := lower lib 512 Γ e {ds with limit := 0} | throwError "low rank"
  unless low.decls.rank == 0 do throwError "suspended a helper at zero rank"
  let e := mkApp2 (mkConst ``finishes) (mkBVar 1) (mkBVar 0)
  let Γ : List Refinement.Slot := [.value .nat,.value .nat]
  let some nested := lower lib 512 Γ e {ds with inputs := .fixed} | throwError "nested checker"
  unless nested.decls.rev.any (fun d => d.name == ``finishes &&
      (d.op matches .body (.block ..) | .body (.memo _ (.block ..)))) do
    throwError "eagerly compiled the inner recursion"
  for (n,result) in [(0,LBool.false),(2,LBool.false),(3,LBool.true)] do
    let x := mkApp2 (mkConst ``nestedLoop) (mkRawNatLit 4) (mkRawNatLit n)
    unless evaluate env x == result && Spec.evalBool (.kernel env) x 4000 == result do
      throwError "unexpected result at {n}"

inductive Pending where
  | leaf
  | branch (xs : List Pending)

structure Work where
  pending : List Nat

def progress : Nat → Work → Work
  | 0, s => s
  | n+1, s => progress n ⟨s.pending.drop 1⟩

def observes : Bool :=
  (progress 1 ⟨[1,2]⟩).pending.length == 1 && (progress 3 ⟨[]⟩).pending.isEmpty

open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let e := mkApp2 (mkConst ``progress) (mkRawNatLit 2) (mkBVar 0)
  let frame (x : Refinement.ScalarType) : List Refinement.Slot :=
    [.value (.record ``Work.mk 0 (.cons x .nil))]
  let some a := lower lib 512 (frame (.list .nat)) e .empty | throwError "could not compile loop"
  let some b := lower lib 512 (frame (.emptyList .nat)) e a.decls
    | throwError "could not reuse loop for an empty work list"
  let leaf := Refinement.ScalarType.record ``Pending.leaf 0 .nil
  let nested := Refinement.ScalarType.record ``Work.mk 0 (.cons (.list .nat) .nil)
  for t in [leaf,nested] do
    unless (fitSlots (frame (.emptyList t)) (frame (.list t))).isSome do
      throwError "expected a general list parameter to accept an empty list"
    if (fitSlots (frame (.list t)) (frame (.emptyList t))).isSome then
      throwError "lost the requirement that a work stack be empty"
  let .call i _ := a.code | throwError "missing loop call"
  let .call j _ := b.code | throwError "missing second loop call"
  unless i == j && a.decls.size == b.decls.size do
    throwError "compiled a second loop with the same packed accumulator"
  if (fitSlots (frame (.emptyList .nat) ++ [.value .int]) (frame (.list .nat) ++ [.value .nat])).isSome then
    throwError "used a helper with another calling convention"
  let probe := mkConst ``observes
  unless evaluate env probe == .true && Spec.evalBool (.kernel env) probe 20000 == .true do
    throwError "wrong result from the reused loop"

open Lean Refinement in
run_cmd do
  let name := Lean.Name.num `Enum (← IO.getNumHeartbeats)
  let row (i : Nat) := ScalarType.record (.num name i) i .nil
  let declared := (List.range 239).foldr (fun i r => .choice (row i) r) (row 239)
  let subset := (List.range 179).foldl (fun r i => .choice (row (i+30)) r) (row 2)
  let start ← IO.getNumHeartbeats
  unless (Widen.into subset declared).isSome do throwError "expected a subset"
  let cost := (← IO.getNumHeartbeats) - start
  if cost > 2000 then throwError "rebuilt the layout for each tag"
  for invalid in [row 240, .record `Other 2 .nil, .record (.num name 2) 2 (.cons .nat .nil)] do
    if (Widen.into (.choice invalid subset) declared).isSome then
      throwError "accepted an incompatible constructor"

open Lean Refinement in
run_cmd do
  let leaf := ScalarType.record ``Pending.leaf 0 .nil
  let node := ScalarType.record ``Pending.branch 1 (.cons (.list .nat) .nil)
  let shapes : Array ScalarType :=
    #[.nat,.int,.bool,.bottom,.list .nat,.chunk .nat,.emptyList .nat,.emptyList .int,
      .list .bottom,.emptyList .bottom,.chunk .int,.array .nat,leaf,node,.choice leaf node,.choice node leaf,
      .choice leaf leaf,.choice leaf .bottom,.list leaf,.list node,.list (.choice leaf node),
      .chunk (.choice leaf node),.chunk node]
  let frame (x : ScalarType) : List Slot :=
    [.value (.record ``Work.mk 0 (.cons (.list x) (.cons .bool .nil))), .value .nat]
  for x in shapes do
    for y in shapes do
      unless (fitSlots (frame x) (frame y) false).isSome == (x == y) do
        throwError "expected exact agreement in strict mode"
      let ok := (Widen.into x y).isSome
      unless (fitSlots [.value x] [.value y]).isSome == ok do
        throwError "slot widening disagrees with Widen.into"
      unless (fitSlots (frame x) (frame y)).isSome == ok do
        throwError "lost a field while comparing nested parameters"

open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let axis := fun n v => mkApp (mkConst n)
    ((List.range 3).foldl (fun x _ => mkApp2 (mkConst ``Nat.add) x (mkRawNatLit 2)) v)
  let x := axis ``Axis.x (mkRawNatLit 3)
  let y := axis ``Axis.y (mkRawNatLit 3)
  let some a := lower lib 512 [] x .empty | throwError "could not compile closed constructor"
  let some b := lower lib 512 [.value .nat] x a.decls | throwError "could not reuse closed constructor"
  let some c := lower lib 512 [] y b.decls | throwError "could not compile other constructor"
  let .call i #[] := a.code | throwError "closed constructor not shared"
  let .call j #[] := b.code | throwError "constructor not reused under a binder"
  unless i == j && a.decls.size == b.decls.size do throwError "duplicate closed constructor"
  if let .call k #[] := c.code then
    if i == k then throwError "shared different constructors"
  let some d := lower lib 512 [.value .nat] (axis ``Axis.x (mkBVar 0)) c.decls
    | throwError "could not compile open constructor"
  if d.code matches .call _ #[] then throwError "shared open constructor"

def inTable (n : Nat) : Bool :=
  (List.range n).all fun k =>
    (let tail := [10,11,12,13,14,15,16]
     0::1::2::3::4::5::6::7::8::tail).contains k

open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  for (n,result) in [(9,LBool.true),(10,LBool.false)] do
    let x := mkApp (mkConst ``inTable) (mkRawNatLit n)
    unless evaluate env x == result && Spec.evalBool (.kernel env) x 30000 == result do
      throwError "incorrect lookup through a closed table"
  let nat := mkConst ``Nat
  let cells := fun v => (List.range 15).foldr
    (fun _ xs => mkApp3 (mkConst ``List.cons [.zero]) nat v xs)
    (mkApp (mkConst ``List.nil [.zero]) nat)
  let block := fun z => mkLet `x nat z (cells (mkBVar 0))
  let xs := block (mkRawNatLit 2)
  let some a := lower lib 512 [.value .nat] xs .empty | throwError "closed block"
  let some b := lower lib 512 [.value .bool] xs a.decls | throwError "shared closed block"
  let .call i #[] := a.code | throwError "closed block left inside the callback"
  let .call j #[] := b.code | throwError "closed block left inside a different callback"
  unless i == j && a.decls.size == b.decls.size do throwError "duplicate closed block"
  let some c := lower lib 512 [.value .nat] (block (mkBVar 0)) b.decls | throwError "open block"
  if c.code matches .call _ #[] then throwError "shared open block"

open Lean Meta Elab Command

def sumThree (f : Fin 3 → Nat) := Nat.add (Nat.add (f 0) (f 1)) (f 2)

run_cmd liftTermElabM do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(Nat.beq (sumThree (·.val)) 3)) none)
  let env := (← getEnv).toKernelEnv
  let some r := compile env e 512 | throwError "could not compile {e}"
  let some d := r.val.decls.find? (·.name == ``sumThree) | throwError "missing higher-order call"
  if d.op matches .body (.memo ..) then throwError "memoized a lone callback argument"
  unless evaluate env e == .true do throwError "incorrect callback sum"

def value : Nat := 9
def add (x y : Nat) := x + y
def duplicate (n : Nat) := add n n
def mix (x y : Nat) := add (duplicate x) (duplicate y)
def passthrough {α : Type} (a : α) := a
def retain {α : Type} (a : α) := id a
def pairSum (a : Nat × Nat) := a.1 + a.2

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected, repeated) in [
      (← `(add value value = 18),LBool.true,``value),
      (← `(add (add 1 2) (add 4 8) = 15),.true,``add),
      (← `(mix (mix 1 3) (mix 3 2) = 35),.false,``duplicate),
      (← `(mix 1 2 = 6),.true,``add),
      (← `(((2 + 3) + (4 + 5)) = 14),.true,``Nat.add),
      (← `(pairSum (2, 5) + pairSum (4, 7) = 18),.true,``Prod.mk),
      (← `((true && false || false) = true),.false,``Bool.false),
      (← `((true && false || false) = true),.false,``Bool.true),
      (← `(passthrough (passthrough 4 == 4) = true), .true, ``passthrough),
      (← `(retain (retain 4 == 4) && retain (retain 5 == 5) = true), .true, ``retain),
      (← `(retain (retain 6 == 6) && retain (retain 7 == 9) = true), .false, ``retain),
      (← `(retain (retain true) && (retain 4 == 4) = true),.true,``retain)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    let count := (p.val.decls.filter (·.name == repeated)).size
    let target := if repeated == ``retain then 2 else if repeated == ``passthrough then 0 else 1
    unless count == target do logError m!"expected {target} declarations for {repeated}, got {count}"
    unless evaluate env e == expected do logError m!"wrong result at {e}"
def area (x y : Nat) :=
  let width := x + 1
  width * (y + 3)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(decide (area 1 4 + area 1 4 = 28)), LBool.true),
      (← `(decide (area 1 4 + area 1 5 = 28)), .false),
      (← `(decide (area 1 4 + area 2 4 = 28)), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "failed to compile {e}"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      logError m!"incorrect result for {e}"
    unless r.val.decls.any (fun d => d.name == ``area && d.op matches .body (.memo ..)) do
      logError m!"expected a memoized function for {e}"

structure Batch where
  delta : Nat
  points : List Nat

def translate (b : Batch) := b.points.map fun n => b.delta + n
def shift (xs : List Nat) := xs.map fun n => 2 + n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(decide (translate ⟨2,[1,4]⟩ = translate ⟨2,[1,4]⟩)), LBool.true),
      (← `(decide (translate ⟨2,[1,4]⟩ = translate ⟨3,[1,4]⟩)), .false),
      (← `(decide (translate ⟨2,[1,4]⟩ = translate ⟨2,[1,5]⟩)), .false),
      (← `(decide (translate ⟨2,[1,4]⟩ = shift [1,4])), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile mapped fields"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      logError m!"incorrect result for {e}"
    unless r.val.decls.any (fun d => d.name == ``translate && d.op matches .body (.memo ..)) do
      logError m!"expected a shared traversal for {e}"
    if r.val.decls.any (fun d => d.name == ``shift && d.op matches .body (.memo ..)) then
      logError m!"memoized a direct list key"

def scale (k : Nat) (xs : List Nat) := xs.map (fun x => k * x)
def products (b : Batch) := scale 4 b.points
def scaledBatch (x : Nat) : Batch := ⟨x, scale x [2,3]⟩

def label (k : Nat) (xs : List Nat) := xs.map fun n => (n,k)
def stamp (a b c : Bool) : Option Nat :=
  let n := if a then 7 else 5
  if b && c then some (n + 1) else none

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected, target) in [
      (← `(decide (products ⟨7,[2,3]⟩ = products ⟨7,[2,3]⟩)), LBool.true, ``products),
      (← `(decide (products ⟨7,[2,3]⟩ = products ⟨7,[2,4]⟩)), .false, ``products),
      (← `(decide (translate (scaledBatch 3) = translate (scaledBatch 3))), .true, ``scaledBatch),
      (← `(decide (translate (scaledBatch 3) = translate (scaledBatch 4))), .false, ``scaledBatch),
      (← `(decide (label 1 [2,3] = label 1 [2,3])), .true, ``label),
      (← `(decide (label 1 [2,3] = label 3 [2,3])), .false, ``label),
      (← `(decide (stamp true true true = stamp true true true)), .true, ``stamp),
      (← `(decide (stamp false true true = stamp true true true)), .false, ``stamp)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile record traversal"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      logError m!"incorrect result for {e}"
    unless r.val.decls.any (fun d => d.name == target && d.op matches .body (.memo ..)) do
      logError m!"expected reuse of {target} in {e}"

def weighted (a b c : Fin 8) := ((a.val + b.val) + c.val) * (b.val + c.val)
def unbounded (a b c : Nat) := ((a + b) + c) * (b + c)
def testIndex (a b c : Fin 8) := if a = b then c.val else 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(Nat.beq (weighted 1 2 3 + weighted 1 2 3 + unbounded 1 2 3 + testIndex 2 2 3) 93), LBool.true),
      (← `(Nat.beq (weighted 1 2 3 + weighted 1 2 4 + unbounded 1 2 3 + testIndex 2 3 3) 93), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile weighted sum"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "incorrect weighted sum"
    for (fn, cached) in [(``weighted,true), (``unbounded,false), (``testIndex,true)] do
      unless r.val.decls.any (fun d => d.name == fn && (d.op matches .body (.memo ..)) == cached) do
        throwError "incorrect sharing policy for {fn}"

def cell : Fin 3 × Fin 3 → Fin 3 → Nat
  | (0, 0) => fun i => i.val + 2
  | (1, 2) => fun i => i.val + 1
  | _ => fun _ => 0

def sampleCell (f : Fin 3 × Fin 3 → Fin 3 → Nat) :=
  f (0, 0) 0 + f (0, 0) 1 + f (1, 2) 2 + f (2, 1) 2

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(Nat.beq (sampleCell cell) 8)) none)
  let some r := compile env e 1024 | throwError "could not compile cell"
  unless evaluate env e == .true && Spec.evalBool (.kernel env) e 4000 == .true do
    throwError "incorrect cell result"
  unless r.val.decls.any (fun d => d.name == .anonymous && d.arity == 1 &&
      d.op matches .body (.memo _ (.cases ..))) do
    throwError "missing sharing for a function selected by pattern matching"

def scaled (x : Nat) := duplicate x * 16

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide (scaled 1 + scaled 1 + scaled 3 = 160))) none)
  let some r := compile env e 1024 | throwError "failed to compile {e}"
  unless evaluate env e == .true do throwError "nested calls produced the wrong result"
  unless r.val.decls.any (fun d => d.name == ``scaled && d.op matches .body (.memo ..)) do
    logError "nested call did not use memoization"

def starts (xs : List Nat) : Bool :=
  match xs with
  | _ :: _ :: _ :: _ => true
  | _ => false

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(starts (List.range 1) = true), LBool.false),
      (← `(starts (List.range 2) = true), .false),
      (← `(starts (List.range 3) = true), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless evaluate (← getEnv).toKernelEnv e == expected do logError m!"wrong result for {e}"

run_cmd do
  let nat := mkConst ``Nat
  let f := mkLambda `x .default nat (mkBVar 0)
  let bind := mkLambda `k .default (.forallE .anonymous nat nat .default)
  let shared := mkApp (mkBVar 0) (mkRawNatLit 2)
  unless duplicates (bind (mkApp2 (mkConst ``Nat.add) shared shared)) [f] do
    throwError "shared arguments count at both occurrences"
  let nested := mkLambda `x .default nat (mkApp (mkBVar 1) (mkBVar 0))
  if duplicates (bind nested) [f] then throwError "local binder counted as an outer argument"
  let n := 256
  let args := List.replicate n f
  let unique := (List.range n).foldl (fun x i => mkApp (mkBVar i) x) (mkRawNatLit 0)
  let fn := (List.range n).foldl (fun x _ => bind x) unique
  if duplicates fn args then throwError "independent continuations treated as shared"

def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) (fun m => k (m+1))

-- Inlining the continuation at every occurrence duplicates the entire
-- remaining computation at each level.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let mut body := mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkRawNatLit 2)
  for _ in [:9] do
    body := mkApp3 (mkConst ``forceNat) (mkConst ``Nat) (mkBVar 0) (mkLambda `x .default (mkConst ``Nat) body)
  let f := mkLambda `x .default (mkConst ``Nat) body
  for n in [0,5] do
    let e := mkApp2 (mkConst ``Nat.beq) (mkApp f (mkRawNatLit n)) (mkRawNatLit (n+2))
    let some r := compile env e 1024 | throwError "could not compile nested continuations"
    if r.val.decls.size > 40 then
      throwError "continuations duplicated, emitted {r.val.decls.size} declarations"
    unless evaluate env e == .true do throwError "wrong result for nested continuations"

inductive Key where
  | root
  | link (index : Nat)

def follow : Nat → Key → Option Nat
  | 0, _ => none
  | _+1, .root => some 0
  | n+1, .link i => if i == 0 then some n else follow n (.link (i-1))

-- A second call with a separately constructed key should reuse the traversal.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(decide (follow 20 (.link 13) = follow 20 (.link (12 + 1)))), LBool.true),
      (← `(decide (follow 20 (.link 13) = follow 20 (.link 12))), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let profile := Lean.Kernel.VM.run r.val defaultFuel true
    unless profile.answer == expected do throwError "wrong result for {e}"
    let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``Nat.brecOn)).map (·.1)
    if expected == .true && calls.foldl (· + ·) 0 > 14 then
      throwError "repeated traversal {calls}"

def hasCode (rows : List (Nat × Bool)) (key : Nat) : Bool :=
  rows.any fun p => p.2 && p.1 == key

def excludesCode (rows : List (Nat × Bool)) (key : Nat) : Bool :=
  rows.all fun p => !p.2 || p.1 != key

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, name) in [
      (← `(let rows := [(3,true), (4,false), (5,true)]
           hasCode rows 5 && !(hasCode rows 4) && hasCode rows 5), ``hasCode),
      (← `(let rows := [(3,true), (4,false), (5,true)]
           excludesCode rows 4 && !(excludesCode rows 5) && excludesCode rows 4), ``excludesCode)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let profile := Lean.Kernel.VM.run r.val defaultFuel true
    unless profile.answer == .true do throwError "wrong list predicate {e}"
    unless profile.decls.any (fun d => d.name == name && d.op matches .body (.memo ..)) do
      throwError "list predicate was not shared for {e}"
    let calls := ((profile.calls.zip profile.decls).filter fun (_,d) =>
      d.name == ``List.any || d.name == ``List.all).map (·.1)
    unless calls.foldl (· + ·) 0 == 7 do throwError "expected two predicate traversals, got {calls}"

def rowsEqual : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && rowsEqual xs ys
  | _, _ => false

def shiftedRow (xs : List Nat) (offset : Nat) : List Nat × Nat :=
  let row := xs.map fun k => k + offset
  (row, offset + 1)

def readRow (p : List Nat × Nat) := p.1.getD 0 0 + p.2

def byKey (k : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (key, val) :: xs => if k == key then some val else byKey k xs

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, name) in [
      (← `(let rows := [1,2,3]
           rowsEqual rows [1,2,3] && !(rowsEqual rows [1,2,4]) && rowsEqual rows [1,2,3]), ``rowsEqual),
      (← `(Nat.beq (readRow (shiftedRow [5,7] 3)) 12 &&
           Nat.beq (readRow (shiftedRow [6,7] 3)) 13 &&
           Nat.beq (readRow (shiftedRow [5,7] 3)) 12 &&
           Nat.beq (readRow (shiftedRow [5,7] 4)) 14), ``shiftedRow),
      (← `(let rows := [(1,8), (2,7), (1,9)]
           Nat.beq ((byKey 1 rows).getD 0) 8 &&
           Nat.beq ((byKey 2 rows).getD 0) 7 &&
           Nat.beq ((byKey 1 rows).getD 0) 8 &&
           Nat.beq ((byKey 3 rows).getD 0) 0), ``byKey)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let profile := Lean.Kernel.VM.run r.val defaultFuel true
    unless profile.answer == .true do throwError "wrong list result for {e}"
    unless profile.decls.any (fun d => d.name == name && d.op matches .body (.memo ..)) do
      throwError "list operation {name} was not shared"

def nextIndex (table : List Nat) (i : Nat) :=
  let n := table.length
  (i + 1) % n

def nextTail (table : List Nat) (i : Nat) := table.drop i

run_cmd liftTermElabM do
  for (fn, term) in [
      (``nextIndex, ← `(decide (nextIndex [2,3,5] 2 = 0))),
      (``nextIndex, ← `(decide (nextIndex (List.range 128) 93 = 94))),
      (``nextTail, ← `(decide (nextTail [2,3,5] 1 = [3,5])))] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let env := (← getEnv).toKernelEnv
    let some r := compile env e 1024 | throwError "could not compile {e}"
    unless evaluate env e == .true do throwError "wrong result for {e}"
    let calls := r.val.decls.filter (·.name == fn)
    if calls.isEmpty || calls.any (·.op matches .body (.memo ..)) then
      logError m!"expected a direct call with a list argument for {e}"

def action : Fin 2 → Fin 2 → (Nat → Nat)
  | 0, 1 => fun n => n+2
  | 1, 0 => fun n => n+3
  | _, _ => fun n => n

def applyAction (i j : Fin 2) := action i j 2 + action i j 4

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(Nat.beq (applyAction 0 1 + applyAction 1 0) 22)) none)
  let some r := compile env e 1024 | throwError "could not compile action"
  let profile := Lean.Kernel.VM.run r.val defaultFuel true
  unless profile.answer == .true do throwError "wrong action"
  let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``instDecidableEqFin)).map (·.1)
  if calls.foldl (· + ·) 0 > 5 then
    throwError "repeated dispatch for partial applications {calls}"

def score (n : Nat) := n * n

def makePair (offset : Nat) : Nat → Nat → Nat :=
  fun i j =>
    let term := fun k => score (offset + k)
    term i + term j

def repeatPair (f : Nat → Nat → Nat) := f 1 4 + f 1 4

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide (repeatPair (makePair 2) = 90))) none)
  let some r := compile env e 1024 | throwError "could not compile nested closure"
  let profile := Lean.Kernel.VM.run r.val defaultFuel true
  unless profile.answer == .true do throwError "wrong result for nested closure"
  let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``score)).map (·.1)
  unless calls.foldl (· + ·) 0 == 2 do throwError "repeated closure applications {calls}"

def scoreAt [DecidableEq Int] (x : Int) :=
  let n := if x = 0 then 1 else 2
  score n

def withInstance (i n : Nat) := scoreAt (Int.ofNat n) + i

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(Nat.beq (withInstance 1 4 + withInstance 2 4) 11)) none)
  let some r := compile env e 1024 | throwError "could not compile closed instance"
  let profile := Lean.Kernel.VM.run r.val defaultFuel true
  unless profile.answer == .true do throwError "wrong result for closed instance"
  let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``score)).map (·.1)
  unless calls.foldl (· + ·) 0 == 1 do throwError "closed instance captured the outer arguments {calls}"

structure Payload where
  tag : Nat
  data : List Nat

def transform (p : Payload) : Payload :=
  [p.tag].foldl (fun r k => { r with data := r.data.map (fun x => score (k + x)) }) p

def matchesPayload (p : Payload) (n : Nat) :=
  p.tag == 7 && p.data.sum == n

def checkPayload (p : Payload) (n : Nat) :=
  matchesPayload (transform p) n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (n,expected) in [(245,LBool.true),(244,LBool.false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize
      (← `(checkPayload ⟨7,[1,2,3]⟩ $(quote n))) none)
    let some r := compile env e 1024 | throwError "could not compile record update"
    let profile := Lean.Kernel.VM.run r.val defaultFuel true
    unless profile.answer == expected do throwError "incorrect record update"
    let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``Nat.mul)).map (·.1)
    unless calls.foldl (· + ·) 0 == 3 do throwError "expected three multiplications, got {calls}"

def route {α β : Type} (x : α) (f : α → β) := id (f x)

run_cmd do
  -- The hint uses the first argument and the result of a callback.
  let slots := fun arg out => [Refinement.Slot.method (.cons .nat (.cons arg .nil)) (.data out)]
  let a := slots .nat .nat
  let b := slots .bool .nat
  unless Entry.hint a == Entry.hint b do throwError "expected colliding callback keys"
  if (fitSlots a b).isSome then throwError "ignored the second callback argument"
  for out in [Refinement.ScalarType.bool, .record ``Option.some 1 (.cons .nat .nil)] do
    if Entry.hint a == Entry.hint (slots .nat out) then
      throwError "did not distinguish callback results"

def visit (x : Nat) : Bool :=
  let a := route x (fun y => y+1)
  let b := route x (fun y => y == 2)
  let c := route x (fun y => some (y+1))
  let d := route x (fun y => y+2)
  b && c.isSome && a+d == 7

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (n, expected) in [(2,LBool.true),(3,LBool.false)] do
    let e := mkApp (mkConst ``visit) (mkRawNatLit n)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let count := (r.val.decls.filter (·.name == ``route)).size
    unless count == 3 do throwError "expected three callback layouts, got {count}"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "incorrect callback dispatch for {e}"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let fn := fun e => mkLambda `i .default (mkConst ``Nat) e
  let p : Program := ⟨#[],.erased,fun _ _ => none,{},fun _ _ _ _ s => s⟩
  let s : Store := {left := 8,state := {}}
  for (e, saved) in [(fn (.bvar 0), 0), (fn (fn (.bvar 1)), 0),
      (fn (.bvar 1), 1), (fn (fn (.bvar 2)), 1)] do
    let some x := lower lib 512 [.value .nat] e .empty | throwError "could not compile method"
    let (.fn 1 _ xs,t) := Lean.Kernel.VM.eval p 4 #[.nat 7] x.code s | throwError "expected a closure"
    unless xs.size == saved && t.left == 7 do throwError "wrong capture count for {e}"

def row (x y : Nat) : Nat → Nat → Nat :=
  if x == y then fun i j => i + j else fun _ _ => 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  for term in [
      (← `(fun (n : Nat) (k : Nat → Nat) => if n = 0 then fun a => a + n else k)),
      (← `(fun (n : Nat) (k : Nat → Nat) => cond (n == 0) (fun a => a + n) k)),
      (← `(fun (n : Nat) (k : Nat → Nat) =>
        Bool.rec (motive := fun _ => Nat → Nat) k (fun a => a + n) (n == 0)))] do
    let branch ← Term.elabTermAndSynthesize term none
    let body := (← instantiateMVars branch).bindingBody!.bindingBody!
    let mut e := (← Term.elabTermAndSynthesize (← `(fun a : Nat => a)) none)
    for _ in [:9] do e := body.instantiate1 e
    let start ← IO.getNumHeartbeats
    let some r := lower lib 512 [.value .nat] e .empty | throwError "could not compile nested callbacks"
    let cost := (← IO.getNumHeartbeats) - start
    unless r.result matches .more .. do throwError "expected a function"
    if cost > 20000 then throwError "recompiled nested callbacks"

def joinRows (k : Nat) (f g : Nat → Nat) (x : Nat) := f k + g x

def rowSum (n : Nat) (a : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun x y => joinRows n (a x) (fun k => k) y

def visitRow (f : Nat → Nat → Nat) := f 3 4

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(Nat.beq (visitRow (rowSum 2 (row 1 0)) +
                    visitRow (rowSum 2 (row 2 0))) 8), LBool.true),
      (← `(Nat.beq (visitRow (rowSum 2 (row 1 0)) +
                    visitRow (rowSum 2 (row 0 0))) 8), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile row application"
    let profile := Lean.Kernel.VM.run r.val defaultFuel true
    unless profile.answer == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "incorrect row application"
    let calls := ((profile.calls.zip profile.decls).filter (·.2.name == ``joinRows)).map (·.1)
    let target := if expected == .true then 1 else 2
    unless calls.foldl (· + ·) 0 == target do throwError "unexpected row calls {calls}"

end Lean.Kernel.VM.Core.SharingTests

namespace Lean.Kernel.VM.Core.SharingTests
open Lean Meta Elab Command

def shiftedPair (x : Nat) :=
  let y := x + 7
  if y <= 10 then (y * 2, y + 1) else (y * 3, y + 2)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `((shiftedPair 3).1 + (shiftedPair 3).2 = 31), LBool.true),
      (← `((shiftedPair 3).1 + (shiftedPair 4).2 = 31), .false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let some r := compile env e 1024 | throwError "failed to compile {e}"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      logError m!"incorrect result for {e}"
    unless r.val.decls.any (fun d => d.name == ``shiftedPair && d.op matches .body (.memo ..)) do
      logError m!"missing result reuse for {e}"

structure Input (α : Type) where
  values : List α
  bias : Nat

def weightedRecord (x : Input Nat) := x.values.length + x.bias

def both (x : Nat) :=
  weightedRecord ⟨[x], 0⟩ + weightedRecord ⟨[], x⟩ == 5

def compareWeights (x y : Option Nat) := decide (x.getD 2 < y.getD 2)

def compareBoth :=
  compareWeights (some (weightedRecord ⟨[],1⟩)) (some (weightedRecord ⟨[3,4],0⟩))

run_cmd do
  let env := (← getEnv).toKernelEnv
  let e := mkConst ``compareBoth
  let some r := compile env e 1024 | throwError "could not compile {e}"
  let count := (r.val.decls.filter (·.name == ``weightedRecord)).size
  unless count == 1 do throwError "expected one shared binary operand specialization, got {count}"
  unless evaluate env e == .true && Spec.evalBool (.kernel env) e 4000 == .true do
    throwError "incorrect binary operand result for {e}"

run_cmd do
  let env := (← getEnv).toKernelEnv
  for (n,expected) in [(4,LBool.true),(5,LBool.false)] do
    let e := mkApp (mkConst ``both) (mkRawNatLit n)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let count := (r.val.decls.filter (·.name == ``weightedRecord)).size
    unless count == 1 do throwError "expected one compatible record specialization, got {count}"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "incorrect record result for {e}"


def listScore (xs : List Nat) (k : Nat) := xs.length + k

run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let frame (ty : Refinement.ScalarType) : List Refinement.Slot := [.value ty]
  let e := mkApp2 (mkConst ``listScore) (mkBVar 0) (mkRawNatLit 2)
  let some all := lower lib 512 (frame (.list .nat)) e .empty | throwError "general call failed"
  let some nil := lower lib 512 (frame (.emptyList .nat)) e all.decls
    | throwError "empty list call failed"
  let .call a _ := all.code | throwError "expected call with list argument"
  let .call b _ := nil.code | throwError "expected call with empty argument"
  unless a == b do throwError "recompiled the same helper for an empty list"
  let some narrow := lower lib 512 (frame (.emptyList .nat)) e .empty | throwError "empty call failed"
  let some wide := lower lib 512 (frame (.list .nat)) e narrow.decls
    | throwError "list call failed"
  let .call c _ := narrow.code | throwError "expected call for empty list"
  let .call d _ := wide.code | throwError "expected call for general list"
  if c == d then throwError "used a specialization that requires an empty list"

def grid : Nat → Nat → Nat
  | 0, 0 => 10 | 0, 1 => 11 | 0, 2 => 12 | 0, 3 => 13
  | 1, 0 => 20 | 1, 1 => 21 | 1, 2 => 22 | 1, 3 => 23
  | 2, 0 => 30 | 2, 1 => 31 | 2, 2 => 32 | 2, 3 => 33
  | 3, 0 => 40 | 3, 1 => 41 | 3, 2 => 42 | 3, 3 => 43
  | _, _ => 99

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(Nat.beq (grid 0 2 + grid 3 3 + grid 5 1) 154), LBool.true),
      (← `(Nat.beq (grid 2 3) 32), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile grid"
    unless (Lean.Kernel.VM.run r.val defaultFuel).answer == expected &&
        Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "incorrect grid result for {e}"
    if r.val.decls.any (·.arity ≥ 16) then
      throwError "compiled closed alternatives as closure arguments"
    unless r.val.decls.any (fun d => d.name == ``grid && d.op matches .body (.memo _ (.cases ..))) do
      throwError "lost sharing on a numeric table"

inductive Register where
  | low (i : Fin 7)
  | high (i : Fin 3)
  | zero

def number : Register → Nat
  | .low i => i.val
  | .high i => 7 + i.val
  | .zero => 4

def offset (r : Register) := number r + 1

def choose (n : Nat) : Register :=
  if n == 0 then .low 4 else if n == 1 then .high 2 else if n == 2 then .zero else .low 5

def sameKey (u v : Register) := decide (number u = number v)
def shiftedKey (u v : Register) := decide (number u = offset v)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(sameKey (choose 0) (choose 2)), LBool.true),
      (← `(sameKey (choose 0) (choose 3)), .false),
      (← `(sameKey (choose 1) (choose 2)), .false),
      (← `(shiftedKey (choose 0) (choose 2)), .false),
      (← `(shiftedKey (choose 3) (choose 0)), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    unless (Lean.Kernel.VM.run r.val defaultFuel).answer == expected &&
        Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "incorrect result for {e}"
    let fused := r.val.decls.any (fun d => d.name == ``Nat.beq && d.op matches .prim (.binary _) .anonymous _)
    unless fused == e.isAppOf ``sameKey do throwError "unexpected comparison code for {e}"

def tags (n : Nat) :=
  Nat.beq ((choose n).ctorIdx + (choose (n+1)).ctorIdx) 3

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [(← `(tags 1), LBool.true), (← `(tags 0), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile tags"
    unless (Lean.Kernel.VM.run r.val defaultFuel).answer == expected &&
        Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "incorrect constructor index for {e}"
    unless (r.val.decls.filter (·.name == ``Register.ctorIdx)).size == 1 do
      throwError "expected one shared classifier"

end Lean.Kernel.VM.Core.SharingTests

open Lean in
run_cmd do
  let a := mkBVar 2
  let b := mkBVar 0
  let x := mkApp a b
  let mut nested := x
  for _ in [:24] do
    for t in [a,b,x,mkApp b a,mkApp a a,nested,mkMData {} nested,mkProj `T 0 nested,mkLet `x a b nested,
        mkLambda `x .default a nested,mkForall `x .default b nested] do
      for i in [:5] do
        unless Lean.Kernel.VM.Core.binderUsed t i == t.hasLooseBVar i do
          throwError "incorrect binder use at {i} in {t}"
    nested := mkApp a nested

  let used := mkLet `x a b (mkBVar 2)
  unless Lean.Kernel.VM.Core.binderUsed.go 8 used 0 == 1 do
    throwError "failed to find a reference in the let value"
  if Lean.Kernel.VM.Core.binderUsed (mkBVar 0) (2^32) then
    throwError "a large binder index wrapped around to zero"
  let absent := mkLet `x a a (mkBVar 0)
  unless Lean.Kernel.VM.Core.binderUsed.go 8 absent 0 > 1 do
    throwError "a local let binder was counted as an outer reference"
  unless Lean.Kernel.VM.Core.binderUsed.go 8 nested 0 == 0 &&
      Lean.Kernel.VM.Core.binderUsed nested 0 do
    throwError "deep binder references must use the fallback scan"
