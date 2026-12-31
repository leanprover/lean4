module

import all Init.Data.Range.Basic
import Std.Data.ExtTreeSet
import Std.Data.ExtTreeMap
import Std.Data.TreeMap.Basic
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.EmptyLoop
meta import all Lean.Kernel.VM.Run

/-! Loops over polymorphic collections, dependent accumulators and proof-only bindings. -/

namespace Lean.Kernel.VM.Core.ForInTests
open Lean Meta Elab Command

def scan (xs : List Nat) : Except Nat Unit := do
  for x in xs do
    if x == 0 then throw x
  return ()

def total (xs : List Nat) : Except Nat Nat := do
  let mut n := 0
  for x in xs do
    n := n+x
  return n

opaque hidden : Nat → Except Nat Unit

def visit (xs : List Nat) : Except Nat Unit := do
  for x in xs do hidden x

def emptyIteration : Except Nat Unit :=
  List.forIn' ([] : List Nat) () fun x _ _ => hidden x *> pure (.done ())

def iterateField (p : List Nat × Nat) : Option Nat :=
  List.forIn' p.1 p.2 fun x _ y => some (.yield (x + y))

def indexedField (p : List Nat × Nat) : Option Nat :=
  List.forIn' p.1.zipIdx p.2 fun x _ y => some (.yield (x.1 + y + x.2))

def joinedFields (p : List Nat × List Nat) : Option Nat :=
  List.forIn' (p.1 ++ p.2) 0 fun x _ y => some (.yield (x + y))

def standardField (p : List Nat × Nat) : Option Nat :=
  ForIn.forIn p.1 p.2 fun x y => some (.yield (x + y))

def customField : Option Nat :=
  letI : ForIn Option (List Nat) Nat := ⟨fun _ _ _ => none⟩
  ForIn.forIn ([] : List Nat) 0 fun x y => some (.yield (x + y))

def optionalField (p : Option Nat × List Nat) : Option Nat :=
  List.forIn' p.1.toList 0 fun x _ y => some (.yield (x + y))

def optionalJoined (p : Option Nat × List Nat) : Option Nat :=
  List.forIn' (p.1.toList ++ p.2) 0 fun x _ y => some (.yield (x + y))

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some (.defnInfo d) := env.find? ``emptyIteration | throwError "expected iteration"
  let next := lower (env := env) {nums := none, dec := none} 256
  let some out := next [] d.value .empty | throwError "could not compile empty iteration"
  unless out.code matches .cases ``List _ #[``List.nil] _ do
    throwError "expected only the empty loop branch"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 256
  let nil := Refinement.ScalarType.emptyList .nat
  let absent := Refinement.ScalarType.record ``Option.none 0 .nil
  for (n, left, right) in [(``standardField, nil, Refinement.ScalarType.nat),
      (``indexedField, nil, .nat), (``joinedFields, nil, nil),
      (``optionalField, absent, nil), (``optionalJoined, absent, nil)] do
    let some (.defnInfo d) := env.find? n | throwError "expected iteration"
    let slot := Refinement.Slot.value (.record ``Prod.mk 2 (.cons left (.cons right .nil)))
    if n == ``standardField then
      let lib : Library env := {nums := numerals env, dec := decisions env}
      unless (EmptyLoop.emit lib.emptyLoop next [slot] d.value.bindingBody! .empty).isSome do
        throwError "expected the standard for-in projection to reduce"
    let some out := next [slot] d.value.bindingBody! .empty | throwError "could not compile {n}"
    unless out.code matches .cases ``List _ #[``List.nil] _ do
      throwError "expected only the empty loop branch in {n}"

def pass : Except Nat Nat :=
  Except.bind (.ok 2 : Except Nat Nat) fun n => .ok (n+1)

def conditionalHidden (b : Bool) : Nat :=
  match Except.bind (if b then .ok 4 else .error 3 : Except Nat Nat)
      (fun x => hidden (x+1)) with
  | .error e => e
  | .ok _ => 0

def checkBind (b : Bool) : Nat :=
  match Except.bind (if b then .ok 4 else .error 3 : Except Nat Nat)
      (fun x => .ok (x+2)) with
  | .error e => e
  | .ok n => n

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some (.defnInfo d) := env.find? ``pass | throwError "expected exception binding"
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 256
  let some out := next [] d.value .empty | throwError "could not compile binding"
  unless out.code matches .cases ``Except _ #[``Except.error,``Except.ok] _ do
    throwError "expected direct binding"

inductive Failure where
  | first
  | second

def distinctErrors (b : Bool) : Except Failure Nat :=
  Except.bind (if b then .ok 4 else .error .first : Except Failure Nat) fun n =>
    Except.bind (if n == 4 then .error .second else .ok n) fun x => .ok (x+n)

def errorCode (b : Bool) : Nat :=
  match distinctErrors b with
  | .error .first => 1
  | .error .second => 2
  | .ok n => n

def conditionalBind (b : Bool) : Except Nat Nat :=
  Except.bind (if b then .ok 4 else .error 3 : Except Nat Nat) fun n =>
    Except.bind (if n == 4 then .ok (n+1) else .error n) fun x => .ok (x+n)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some (.defnInfo d) := env.find? ``conditionalBind | throwError "expected conditional binding"
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 256
  let some out := next [.value .bool] d.value.bindingBody! .empty
    | throwError "could not compile conditional binding"
  unless out.code matches .cases ``Except _ _ #[_,.block ..] do
    throwError "expected a delayed success continuation"

def loop {α : Type} [ForIn Id α Nat] (xs : α) : Nat := Id.run do
  let mut result := 0
  for x in xs do
    result := result + x
  return result

def visitRange (n : Nat) : Except Nat Nat := do
  let mut result := 0
  for i in [:n] do
    result := result + i
  return result

def sumRange (n : Nat) :=
  match visitRange n with
  | .ok x => x
  | .error _ => 99

theorem proofs (x : Nat) : PSigma (fun _ : x = x => 0 ≤ x) := ⟨rfl,Nat.zero_le x⟩

def nested (x : Nat) : PSigma (fun x : Nat => PSigma (fun _ : x = x => 0 ≤ x)) :=
  ⟨x,proofs x⟩

def project (x : Nat) : Nat :=
  match nested x with
  | ⟨n,⟨_,_⟩⟩ => n + 3

opaque hiddenBound : Nat

def ignored : Nat :=
  let v : PSigma (fun _ : Nat => PSigma (fun _ : hiddenBound = hiddenBound => 0 ≤ hiddenBound)) :=
    ⟨5,proofs hiddenBound⟩
  match v with
  | ⟨n,⟨_,_⟩⟩ => n

def sumLoop (xs : List Nat) := loop xs

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(sumLoop [1,2,3] = 6), LBool.true),
      (← `(sumRange 0 = 0), .true),
      (← `(sumRange 3 = 3), .true),
      (← `(sumRange 6 = 16), .false),
      (← `(project 4 = 7), .true),
      (← `(project 9 = 7), .false),
      (← `(ignored = 5), .true),
      (← `(ignored = 4), .false),
      (← `(sumLoop [1,2,3] = 7), .false),
      (← `(0 ∈ Std.ExtTreeSet.ofList [2,0,1] compare), .true),
      (← `(3 ∈ Std.ExtTreeSet.ofList [2,0,1] compare), .false),
      (← `((Std.ExtTreeMap.ofList [(2,3),(0,1),(1,4)] compare)[1]? = some 4), .true),
      (← `(emptyIteration.isOk = true), .true),
      (← `(errorCode true = 2), .true),
      (← `(errorCode false = 1), .true),
      (← `(conditionalHidden false = 3), .true),
      (← `(conditionalHidden false = 0), .false),
      (← `(conditionalHidden true = 0), .undef),
      (← `(checkBind true = 6), .true),
      (← `(checkBind false = 6), .false),
      (← `((match conditionalBind true with | .ok n => n | .error _ => 0) = 9), .true),
      (← `((match conditionalBind false with | .ok _ => 0 | .error n => n) = 3), .true),
      (← `(checkBind false = 3), .true),
      (← `((Except.bind (.error 1 : Except Nat Nat) hidden).isOk = true), .false),
      (← `((Except.bind (.error 1 : Except Nat Nat) (fun n => hidden (n+1))).isOk = true), .false),
      (← `((iterateField ([], 5)).getD 0 = 5), .true),
      (← `((iterateField ([3], 5)).getD 0 = 8), .true),
      (← `((indexedField ([], 2)).getD 0 = 2), .true),
      (← `((indexedField ([3,4], 2)).getD 0 = 10), .true),
      (← `((standardField ([], 2)).getD 0 = 2), .true),
      (← `((standardField ([3], 2)).getD 0 = 5), .true),
      (← `(customField.isNone = true), .true),
      (← `((optionalField (none, [])).getD 2 = 0), .true),
      (← `((optionalField (some 3, [])).getD 0 = 3), .true),
      (← `((optionalJoined (none, [])).getD 2 = 0), .true),
      (← `((optionalJoined (none, [5])).getD 0 = 5), .true),
      (← `((optionalJoined (some 3, [])).getD 0 = 3), .true),
      (← `((optionalJoined (some 3, [5])).getD 0 = 8), .true),
      (← `((joinedFields ([], [])).getD 3 = 0), .true),
      (← `((joinedFields ([2], [4])).getD 0 = 6), .true),
      (← `((joinedFields ([], [4])).getD 0 = 4), .true),
      (← `((joinedFields ([2], [])).getD 0 = 2), .true),
      (← `((scan []).isOk = true), .true),
      (← `((scan [1,2,7]).isOk = true), .true),
      (← `((visit []).isOk = true), .true),
      (← `((visit []).isOk = false), .false),
      (← `((visit [7]).isOk = true), .undef),
      (← `((scan [1,0,3]).isOk = true), .false),
      (← `((total [3,4,5]).isOk = true), .true),
      (← `((match total [3,4,5] with | .ok n => n | .error _ => 0) = 12), .true),
      (← `((match total [3,4,5] with | .ok n => n | .error _ => 0) = 11), .false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let answer := evaluate (← getEnv).toKernelEnv e
    unless answer == expected do logError m!"got {answer} for {e}, expected {expected}"

end Lean.Kernel.VM.Core.ForInTests

namespace Lean.Kernel.VM.Core.ForInTests
open Lean Elab Command Meta

def cmp (a b : String) : Ordering :=
  compare a.toByteArray.data.toList b.toByteArray.data.toList

inductive Tree where
  | leaf (n : Nat)
  | branch (ts : List Tree)

structure Entry where
  key : String
  parent : String
  body : Tree := .leaf 1

def resolve (xs : List Entry) : Bool :=
  let initial := (∅ : Std.TreeMap String Bool cmp).insert "a" true
  (xs.foldlM (fun (seen : Std.TreeMap String Bool cmp) x =>
    if seen[x.parent]? == some true then some (seen.insert x.key true) else none) initial).isSome

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [(← `(resolve [{key := "b", parent := "a"}, {key := "c", parent := "b"}]), LBool.true),
      (← `(resolve [{key := "b", parent := "a"}, {key := "c", parent := "d"}]), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let actual := evaluate env e
    unless actual == expected do throwError "expected {expected}, got {actual} for {e}"

end Lean.Kernel.VM.Core.ForInTests
