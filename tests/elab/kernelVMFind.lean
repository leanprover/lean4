module

prelude
import Init
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Compile first-match searches. Check the order, the selected field and the equality instance. -/

namespace Lean.Kernel.VM.Core.FindTests
open Lean Elab Command Meta

structure Entry where
  stamp : Nat
  key : Nat

def lookup (xs : List Entry) (n : Nat) :=
  xs.find? fun a => a.key == n

def member (n : Nat) (xs : List Nat) :=
  xs.find? fun x => Nat.beq n x

def custom (xs : List Entry) (n : Nat) :=
  xs.find? fun a => @BEq.beq Nat ⟨fun _ _ => true⟩ a.key n

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,scan,answer) in [
      (← `(((lookup [⟨5,3⟩,⟨1,2⟩,⟨9,2⟩] 2).getD ⟨0,0⟩).stamp = 1),true,LBool.true),
      (← `((lookup [⟨5,3⟩,⟨1,2⟩] 1).isSome = true),true,.false),
      (← `((member 9 [2,3,7,9]).isSome = true),true,.true),
      (← `((member 5 [2,3,7,9]).isSome = true),true,.false),
      (← `((custom [⟨5,3⟩,⟨1,2⟩] 1).isSome = true),false,.true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    let emitted := p.val.decls.any fun d => match d.op with
      | .prim _ _ (.find _) => true
      | _ => false
    unless emitted == scan do logError m!"unexpected scan selection {emitted} for {e}"
    let actual := evaluate env e
    unless actual == answer do logError m!"unexpected result {actual} for {e}, expected {answer}"

inductive Key where
  | index (i : Nat)
  | sentinel
  | flag (x : Fin 4)

def number : Key → Nat
  | .index i => i
  | .sentinel => 31
  | .flag i => 32 + i.val

def numeric (a b : Key) : Decidable (number a = number b) :=
  if h : number a = number b then .isTrue h else .isFalse h

def query (cmp : (a b : Key) → Decidable (number a = number b)) (k : Key) :
    List (Key × Nat) → Option Nat
  | [] => none
  | (x,v)::xs => @ite _ (number x = number k) (cmp x k) (some v) (query cmp k xs)

def reversed (cmp : (a b : Key) → Decidable (number a = number b)) (k : Key) :
    List (Key × Nat) → Option Nat
  | [] => none
  | (x,v)::xs => @ite _ (number x = number k) (cmp x k) (reversed cmp k xs) (some v)

def byEquality {α : Type} [DecidableEq α] (k : α) : List (α × Nat) → Option Nat
  | [] => none
  | (x,v)::xs => if x = k then some v else byEquality k xs

def findKey (xs : List Key) (n : Nat) : Option Key :=
  xs.find? fun k => number k == n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,scan,answer) in [
      (← `((findKey [.index 4, .sentinel, .flag 2] 31).isSome = true), true, LBool.true),
      (← `((findKey [.index 4, .flag 2] 31).isSome = true), true, .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    let emitted := p.val.decls.any fun d => match d.op with
      | .prim _ _ (.find _) => true
      | _ => false
    unless emitted == scan do logError m!"unexpected sum find? selection {emitted} for {e}"
    unless evaluate env e == answer do logError m!"unexpected result for {e}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,scan,answer) in [
      (← `((query numeric (.flag 2) [(.index 4,9),(.index 34,2),(.flag 2,7)]).getD 0 = 2), true, LBool.true),
      (← `((query numeric (.flag 2) [(.sentinel,7),(.flag 2,9)]).getD 0 = 7), true, .false),
      (← `((query numeric .sentinel [(.flag 2,7),(.index 31,8)]).getD 0 = 8), true, .true),
      (← `((query numeric .sentinel [(.flag 2,7),(.index 1,8)]).getD 0 = 0), true, .true),
      (← `((byEquality 4 [(3,6),(4,7),(4,8)]).getD 0 = 7), true, .true),
      (← `((reversed numeric .sentinel [(.index 31,2),(.flag 2,7)]).getD 0 = 7), false, .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    let emitted := p.val.decls.any fun d => d.name == ``List.brecOn && d.op matches .prim (.binary _) ..
    unless emitted == scan do logError m!"unexpected search selection {emitted} for {e}"
    unless evaluate env e == answer do logError m!"incorrect result for {e}"

def reordered (k : Key) (cmp : (a b : Key) → Decidable (number a = number b)) :
    List (Key × Nat) → Option Nat
  | [] => none
  | (x,v)::xs => @ite _ (number x = number k) (cmp x k) (some v) (reordered k cmp xs)

def score (xs : List (Key × Nat)) (k : Nat) :=
  (query numeric (.index k) xs).getD 0 + (query numeric (.index (k+1)) xs).getD 0

def project (key : Key → Nat) (cmp : (a b : Key) → Decidable (key a = key b))
    (k : Key) : List (Key × Nat) → Option Nat
  | [] => none
  | (x,v)::xs => @ite _ (key x = key k) (cmp x k) (some v) (project key cmp k xs)

def alternate : Key → Nat
  | .index i => i
  | .sentinel => 30
  | .flag i => 32 + i.val

def alternateEq (a b : Key) : Decidable (alternate a = alternate b) :=
  if h : alternate a = alternate b then .isTrue h else .isFalse h

def both (xs : List (Key × Nat)) :=
  (project number numeric .sentinel xs).getD 0 +
  (project alternate alternateEq .sentinel xs).getD 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,count,answer) in [
      (← `(score [(.index 4,9),(.index 5,7)] 4 = 16), 1, LBool.true),
      (← `(score [(.index 4,9),(.index 5,7)] 5 = 16), 1, .false),
      (← `((reordered .sentinel numeric [(.index 31,8)]).getD 0 = 8), 0, .true),
      (← `(both [(.index 31,8),(.index 30,5)] = 13), 2, .true)] do
    let x ← Term.elabTermAndSynthesize prop (some (mkSort .zero))
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some p := compile env e 512 | throwError "could not compile {e}"
    let emitted := p.val.decls.filter fun d => d.name == ``List.brecOn && d.op matches .prim (.binary _) ..
    unless emitted.size == count do logError m!"expected {count} searches, got {emitted.size} for {e}"
    unless evaluate env e == answer do logError m!"incorrect result for {e}"

end Lean.Kernel.VM.Core.FindTests
