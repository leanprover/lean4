module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Function
meta import all Lean.Kernel.VM.Refinement.NatCode

/-! Check the instruction and result for applications with several arguments. -/

namespace Lean.Kernel.VM.Core.ApplyTests
open Lean Meta Elab Command

structure Value where
  number : Nat

def base (x : Nat) (y : Nat) := Nat.add y x
def use (x : Nat) : Nat → Nat → Nat := let r := Nat.add x 2; fun y z => Nat.add r (Nat.sub y z)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let check := fun (e : Expr) (n : Nat) => do
    let some p := compile env e 1000 | throwError "failed to compile {e}"
    let .app _ xs := p.val.main | throwError "expected application for {e}"
    unless xs.size == n do throwError "expected {n} operands, got {xs.size}"
    unless evaluate env e == .true && Spec.evalBool (.kernel env) e 1000 == .true do
      throwError "incorrect result for {e}"
  -- Keep the operands nontrivial so beta reduction leaves an application.
  let t := mkApp (mkConst ``Bool.not) (mkConst ``Bool.false)
  let f := mkApp (mkConst ``Bool.not) (mkConst ``Bool.true)
  let b := mkConst ``Bool
  let lam := fun (d body : Expr) => Expr.lam .anonymous d body .default
  let sel := lam b (lam b (mkBVar 1))
  let simple := mkApp2 sel (mkConst ``Bool.true) (mkConst ``Bool.false)
  let some reduced := compile env simple 1000 | throwError "failed to reduce literal operands"
  if reduced.val.main matches .app .. then throwError "literal application was retained"
  unless evaluate env simple == .true do throwError "wrong result for literal operands"
  check (mkApp2 sel t f) 2
  check (mkApp3 (lam b sel) f t f) 3
  check (mkApp3 (lam b (lam b (mkApp (lam b sel) (mkBVar 0)))) f f t |>.app f) 4
  check (mkApp2 (mkApp (lam b sel) f) t f) 3
  check (mkApp2 (lam b (lam b (mkBVar 0))) f t) 2

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `((fun v : Value => Nat.succ v.number) ⟨7⟩ = 8), LBool.true),
      (← `((fun (x : Nat) (v : Value) => Nat.add x v.number) 1 ⟨7⟩ = 8), .true),
      (← `((fun (x : Nat) (v : Value) => Nat.add x v.number) 2 ⟨7⟩ = 8), .false),
      (← `(use 1 4 2 = 5), .true),
      (← `(use 1 2 4 = 5), .false),
      (← `((fun f : Nat → Nat → Nat => f 3 4) base = 7), .true)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 1000 == expected do
      throwError "wrong result for {e}"


opaque unavailable : Nat

def ignoreArg (f : Nat → Nat → Nat) (x : Nat) : Nat := f unavailable x

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(decide (1 < 2 → 3 < 4)), LBool.true),
      (← `(decide (1 < 2 → 3 = 4)), .false),
      (← `(decide (48 ≤ (UInt8.ofNat 65).toNat ∧ (UInt8.ofNat 65).toNat ≤ 57 →
        ((4294967231 + (UInt8.ofNat 65).toUInt32) &&& 255) < 6)), .true),
      (← `(decide (ignoreArg (fun x y => x + y) 3 = 4)), .undef)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let actual := evaluate env e
    unless actual == expected do logError m!"expected {expected}, got {actual} for {e}"

-- Calling a local closure must evaluate the operand in the caller's frame,
-- then enter the captured frame with the same depth and fuel as an indirect call.
run_cmd do
  let p : Program := ⟨#[], .erased, fun _ _ => none, {}, fun _ _ _ _ s => s⟩
  let v := fun n => Lean.Kernel.VM.Value.nat n
  let lit := fun n => Code.lit (.natVal n)
  for (arg, expect, cost) in [
      (Code.var 1, 11, 3), (lit 19, 19, 3), (.letE .erased (.var 2), 13, 6)] do
    for (field, n) in [(0, 7), (1, expect)] do
      let env := #[.fn 1 (.var field) #[v 7], v 11, v 13]
      let app := Code.app (.var 0) #[arg]
      for depth in [:9] do
        for fuel in [:9] do
          let s : Store := { left := fuel, state := {} }
          let (value, out) := Lean.Kernel.VM.eval p depth env app s
          if depth < (if cost == 3 then 3 else 4) || fuel ≤ cost then
            unless out.left == 0 do throwError "expected exhausted call"
          else
            let .nat actual := value | throwError "expected natural number"
            unless actual == n && out.left == fuel - cost do throwError "wrong local call"
  let env := #[Lean.Kernel.VM.Value.fn 1 (.var 0) #[v 7], .thunk 0]
  let s : Store := { left := 8, state := {}, heap := #[.fn 0 (lit 5) #[]] }
  let (.nat 7, out) := Lean.Kernel.VM.eval p 7 env (.app (.var 0) #[.var 1]) s
    | throwError "ignored operand affected result"
  unless out.left == 5 && out.forces == 0 do throwError "forced an unused operand"

  let env := #[Lean.Kernel.VM.Value.fn 3 (.var 3) #[v 7], v 11, v 13]
  let app := Code.app (.var 0) #[.erased, .var 1, .letE .erased (.var 2)]
  let (.nat 13, out) := Lean.Kernel.VM.eval p 7 env app s | throwError "wrong saturated call"
  unless out.left == 2 do throwError "wrong saturated call cost"
  let (.fn 2 _ args, _) := Lean.Kernel.VM.eval p 7 env (.app (.var 0) #[.var 1]) s
    | throwError "expected partial application"
  let #[.nat 7, .nat 11] := args | throwError "wrong partial application arguments"
  let env := #[Lean.Kernel.VM.Value.fn 1 (.lam 1 (.var 1)) #[]]
  let (.nat 13, _) := Lean.Kernel.VM.eval p 7 env (.app (.var 0) #[lit 11, lit 13]) s
    | throwError "wrong overapplication"

  let truth : Decl := ⟨``Bool.true, 0, 0, 0, .ctor 1 0, false⟩
  let body := Code.letE (.lam 1 (.var 0)) (.app (.var 0) #[.call 0 #[]])
  let direct := { p with decls := #[truth], main := body }
  for fuel in [:9] do
    let r := Lean.Kernel.VM.run direct fuel true
    let expected := if fuel ≤ 6 then LBool.undef else .true
    unless r.answer == expected && r.steps == min fuel 6 && r.calls[0]! == (if fuel ≥ 5 then 1 else 0) do
      throwError "wrong saturated call behavior at fuel {fuel}"

-- Loading a closure or copying a slot into a let never forces a suspended value.
run_cmd do
  let p : Program := ⟨#[], .erased, fun _ _ => none, {}, fun _ _ _ _ s => s⟩
  let env := #[Lean.Kernel.VM.Value.thunk 0, .nat 8]
  let lit := fun n => Code.lit (.natVal n)
  for (rhs, body, expected, cost) in [
      (Code.var 0, Code.var 1, 8, 3), (.erased, .var 1, 8, 3), (lit 9, .var 2, 9, 3),
      (.lam 1 (.var 1), .app (.var 2) #[.var 0], 8, 5),
      (.lam 1 (.var 0) true, .app (.var 2) #[lit 17], 17, 5)] do
    for fuel in [:8] do
      let s : Store := { left := fuel, state := {}, heap := #[.fn 0 (lit 5) #[]] }
      let (v,t) := Lean.Kernel.VM.eval p 7 env (.letE rhs body) s
      unless t.left == fuel - cost && t.forces == 0 do throwError "wrong let cost at {fuel}"
      if fuel > cost then
        let .nat n := v | throwError "missing let result"
        unless n == expected do throwError "wrong let result"

structure Witness : Prop where
  property : True

instance : Decidable Witness := isTrue ⟨trivial⟩

def useEvidence (_ : Witness) (x : Nat) := x

axiom importedProof (i : Nat) : Witness
axiom importedData (i : Nat) : Bool

-- An imported proof may be visible only as an axiom in the source module.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let proof := mkApp (mkConst ``importedProof) (mkRawNatLit 2)
  let data := mkApp (mkConst ``importedData) (mkRawNatLit 2)
  if (item (env := env) (fun _ _ _ => none) [] data .empty).isSome then
    throwError "erased a non-proof axiom"
  for n in [2,3] do
    let x := mkApp2 (mkConst ``useEvidence) (mkBVar 0) (mkRawNatLit n)
    let e := mkApp (mkLambda .anonymous .default (mkConst ``Witness)
      (mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit 2))) proof
    let expected := if n == 2 then LBool.true else .false
    unless Spec.evalBool (.kernel env) e 1000 == expected && evaluate env e == expected do
      throwError "could not pass an imported proof at {e}"
  let e := mkApp (mkLambda .anonymous .default (mkConst ``Bool) (mkBVar 0)) data
  unless evaluate env e == .undef do throwError "used an axiom as a Boolean"

-- Project the Boolean of an implication before specializing the instance.
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(decide (1 < 2 → 3 = 4)), LBool.false),
      (← `(decide (∀ h : Witness, useEvidence h 2 = 2)), .true),
      (← `(decide (∀ h : Witness, useEvidence h 2 = 3)), .false),
      (← `(decide (2 < 1 → unavailable = 0)), .true),
      (← `(decide (∀ h : 0 < (#[7,8] : Array Nat).size, #[7,8][0]'h = 7)), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some p := compile env e 1024 | throwError "could not compile {e}"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "incorrect implication result for {e}"
    if p.val.decls.any (·.name == ``forall_prop_decidable) then
      throwError "specialized the entire decision record for {e}"

end Lean.Kernel.VM.Core.ApplyTests
