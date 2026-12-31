module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Test constructor fields, primitive applications and short-circuiting decisions. -/

namespace Lean.Kernel.VM.Core.PrimitiveTests
open Lean Meta Elab Command

run_cmd do
  let fields : Array Value := #[.nat 0, .erased, .nat 2, .nat 3, .nat 4]
  for n in [0:4] do
    let args := Array.replicate n (.thunk 0) ++ fields
    let some vs := readyFields? n args | throwError "expected strict fields"
    unless vs.toList matches [.nat 0, .erased, .nat 2, .nat 3, .nat 4] do
      throwError "incorrect constructor fields"
    for i in [n:args.size] do
      unless (readyFields? n (args.set! i (.thunk 7))).isNone do
        throwError "did not detect a suspended field"

def twice (f : Nat → Nat) (x : Nat) := f (f x)
def binary (f : Nat → Nat → Nat) (x y : Nat) := f x y
def unary (f : Bool → Bool) (x : Bool) := f x
def fixed (x : Nat) : Nat → Nat := Nat.add x
def applyBinary (op : Nat → Nat → Nat) (x : Nat) : Nat → Nat := op x

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(twice Nat.succ 2 = 4), LBool.true),
      (← `(twice (Nat.add 3) 2 = 8), .true),
      (← `(twice (Nat.sub 9) 4 = 4), .true),
      (← `(twice (fixed 2) 10 = 13), .false),
      (← `(twice (applyBinary Nat.mul 3) 2 = 18), .true),
      (← `(binary Nat.sub 1 4 = 0), .true),
      (← `(binary Nat.sub 4 1 = 0), .false),
      (← `(binary Nat.gcd 25 10 = 5), .true),
      (← `((fun c : Nat → Nat → Nat => c 6 7) Nat.mul = 42), .true),
      (← `((fun c : Nat → Bool => c 3) (Nat.beq 4) = true), .false),
      (← `(unary Bool.not false = true), .true),
      (← `(unary (Bool.beq true) false = true), .false),
      (← `((fun c : Bool → Bool → Bool => c false false) Bool.beq = true), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let env := (← getEnv).toKernelEnv
    unless evaluate env e == expected do throwError "wrong result for {e}"
    unless Spec.evalBool (.kernel env) e 1000 == expected do throwError "wrong Spec result for {e}"

  let env := (← getEnv).toKernelEnv
  for x in [mkConst ``Bool.true,mkConst ``Bool.false] do
    let mut t := x
    for _ in [:24] do
      let yes := mkConst ``Bool.true
      let prop := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) t yes
      let test := mkApp2 (mkConst ``instDecidableEqBool) t yes
      t := mkApp2 (mkConst ``Bool.beq) (mkApp2 (mkConst ``Decidable.decide) prop test) yes
    unless evaluate env t 10 == evaluate env x 10 do
      throwError "expected comparison with true to preserve the operand"

abbrev second : Max Nat := ⟨fun _ y => y⟩

run_cmd do
  let env := (← getEnv).toKernelEnv
  for (x,y) in [(0,1),(3,3),(90,13)] do
    for (name,instanceName,z) in [(``Max.max,``Nat.instMax,max x y),(``Min.min,``instMinNat,min x y)] do
      let f := mkApp2 (mkConst name [.zero]) (mkConst ``Nat) (mkConst instanceName)
      for op in [f,mkConst (if name == ``Max.max then ``Nat.max else ``Nat.min)] do
        let r := mkApp2 op (mkRawNatLit x) (mkRawNatLit y)
        let e := mkApp2 (mkConst ``Nat.beq) r (mkRawNatLit z)
        unless evaluate env e 3 == .true && Spec.evalBool (.kernel env) e 1000 == .true do
          throwError "expected a direct comparison for {e}"
  let op := mkApp2 (mkConst ``Max.max [.zero]) (mkConst ``Nat) (mkConst ``second)
  let r := mkApp2 op (mkRawNatLit 17) (mkRawNatLit 4)
  unless evaluate env (mkApp2 (mkConst ``Nat.beq) r (mkRawNatLit 4)) == .true do
    throwError "ignored a custom Max instance"

-- A direct read of one operand must preserve forcing of the other.
run_cmd do
  let some op := builtinOp? ``Nat.beq | throwError "expected Nat.beq primitive"
  let cmp : Decl := ⟨``Nat.beq, 2, 3, 0, op, false⟩
  let e := Code.call 0 #[.var 0,.var 1]
  let p : Program := ⟨#[cmp], e, fun _ _ => none, {}, fun _ _ _ _ s => s⟩
  for (left, right, expected, forces) in [
      (Value.nat 7, Value.nat 7, ``Bool.true, 0),
      (.nat 6, .nat 7, ``Bool.false, 0),
      (.thunk 0, .nat 7, ``Bool.true, 1),
      (.nat 7, .thunk 0, ``Bool.true, 1),
      (.thunk 0, .thunk 0, ``Bool.true, 1)] do
    for budget in [:6] do
      let s : Store := { left := budget, state := {}, calls := #[0]
                         heap := #[.fn 0 (.lit (.natVal 7)) #[]] }
      let (v,t) := Lean.Kernel.VM.eval p 8 #[left,right] e s
      let cost := 1 + 2 * forces
      unless t.left == budget - cost do throwError "wrong demand cost at {budget}"
      if budget > cost then
        let .ctor n .. := v | throwError "unresolved binary operand"
        unless n == expected && t.forces == forces && t.calls == #[1] do
          throwError "wrong binary result"

run_cmd do
  let some op := builtinOp? ``Nat.sub | throwError "expected subtraction"
  let sub : Decl := ⟨``Nat.sub, 2, 3, 0, op, false⟩
  let rhs := Code.call 0 #[.var 1, .lit (.natVal 3)]
  let combine := fun x y => Code.call 0 #[x,y]
  let p : Program := ⟨#[sub], .erased, fun _ _ => none, {}, fun _ _ _ _ s => s⟩
  for (x, y, forces) in [(Value.nat 10,Value.nat 7,0),(.thunk 0,.nat 7,1),(.nat 10,.thunk 1,1)] do
    for (e, steps) in [(combine (.var 0) rhs, 2), (.letE rhs (combine (.var 0) (.var 2)), 3),
        (.natLet rhs (combine (.var 0) (.var 2)), 3)] do
      for fuel in [:7] do
        let s : Store := { left := fuel, state := {}, calls := #[0]
                           heap := #[.fn 0 (.lit (.natVal 10)) #[],.fn 0 (.lit (.natVal 7)) #[]] }
        let (v,t) := Lean.Kernel.VM.eval p 12 #[x,y] e s
        let cost := steps + 2 * forces
        unless t.left == fuel - cost do throwError "wrong nested cost at {fuel}"
        if fuel > cost then
          unless (v matches .nat 6) && t.forces == forces && t.calls == #[2] do
            throwError "wrong nested subtraction"

run_cmd do
  let pair := Value.ctor ``Prod.mk 0 #[.array #[.nat 11,.nat 17], .nat 1]
  let env := #[pair,.array #[.nat 11,.nat 17],.thunk 0]
  for name in [``Array.getInternal,``Vector.get] do
    let some op := builtinOp? name | throwError "missing read primitive"
    let decl : Decl := ⟨name, 4, 15, 0, op, true⟩
    for (a,b,extra) in [(Code.var 1, Code.lit (.natVal 1),0),
        (.proj ``Prod 0 (.var 0),.proj ``Prod 1 (.var 0),2),(.var 1,.var 2,2)] do
      let args := if name == ``Array.getInternal then #[.erased,a,b,.erased] else #[.erased,.erased,a,b]
      let p : Program := ⟨#[decl], .call 0 args, fun _ _ => none, {}, fun _ _ _ _ s => s⟩
      for fuel in [:5] do
        let s : Store := { left := fuel, state := {}, calls := #[0]
                           heap := #[.fn 0 (.lit (.natVal 1)) #[]] }
        let (v,t) := Lean.Kernel.VM.eval p 12 env p.main s
        unless t.left == fuel - (1+extra) do throwError "wrong read cost at {fuel}"
        if fuel > 1+extra then
          unless (v matches .nat 17) && t.reads == 1 && t.calls == #[1] do
            throwError "wrong read result"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected, calls) in [
      (← `(decide (2 = 1 ∧ Nat.gcd 18 12 = 6)), LBool.false, 0),
      (← `(decide (2 = 2 ∨ Nat.gcd 18 12 = 6)), .true, 0),
      (← `(decide (2 = 2 ∧ Nat.gcd 18 12 = 6)), .true, 1),
      (← `(decide (2 = 1 ∨ Nat.gcd 18 12 = 7)), .false, 1),
      (← `(decide (¬ (2 = 2 ∨ Nat.gcd 18 12 = 7))), .false, 0)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 512 | throwError "could not compile {e}"
    let profile := Lean.Kernel.VM.run r.val defaultFuel true
    unless profile.answer == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "incorrect decision for {e}"
    let seen := ((profile.calls.zip profile.decls).filter (·.2.name == ``Nat.gcd)).map (·.1)
    unless seen.foldl (· + ·) 0 == calls do
      logError m!"expected {calls} calls to Nat.gcd, got {seen} at {e}"

end Lean.Kernel.VM.Core.PrimitiveTests
