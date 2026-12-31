module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Definition

/-! Closed instance specialization and cache sharing across calls with the same argument layouts. -/

namespace Lean.Kernel.VM.Core.InstanceTests
open Lean Meta Elab Command

run_cmd do
  let env := (← getEnv).toKernelEnv
  let table := mkApp (mkConst ``instBEqOfDecidableEq [.zero]) (mkConst ``Nat)
  unless recordOperand env (mkApp table (mkConst ``instDecidableEqNat)) (constants := true) &&
      !recordOperand env (mkApp table (mkBVar 0)) (constants := true) &&
      !recordOperand env (mkApp table (mkConst ``instDecidableEqNat)) do
    throwError "incorrect specialization of method table arguments"

class Policy where
  count : Nat → Nat
  run : {α β : Type} → Except String α → (α → Except String β) → Except String β

@[instance_reducible] def first : Policy := ⟨fun x => x+1, Except.bind⟩
@[instance_reducible] def second : Policy := ⟨fun x => x+3, Except.bind⟩

def compute [Policy] (n : Nat) := Policy.count n + n
def nested [Policy] (n : Nat) := compute n + 4
def emit [Policy] (n : Nat) := Policy.run (.ok n) (fun x => .ok (x + 1))

def mapped {m : Type → Type} [Monad m] (n : m Nat) : m Nat := do
  let x ← n
  return x + 1

structure Step where
  adjust : Nat → Nat

@[instance_reducible] def generated (n : Nat) (f : Nat → Nat) : Policy :=
  ⟨fun x => f (x+n), Except.bind⟩

def explicit (p : Policy) (n : Nat) := @Policy.count p n + n

def fromStep (n : Nat) (s : Step) :=
  explicit (generated n s.adjust) 4

structure Steps where
  step : Step

def fromSteps (n : Nat) (s : Steps) :=
  explicit (generated n s.step.adjust) 4

def table : Steps := ⟨⟨fun x => x+3⟩⟩

structure Tag where
  value : Nat

def tag : Tag := ⟨7⟩
def computedTable (k : Nat) : Steps := ⟨⟨fun x => x+k⟩⟩
def viaCall := computedTable 3
def selectStep (s : Steps) (n : Nat) := s.step.adjust n

run_cmd do
  let env := (← getEnv).toKernelEnv
  unless recordOperand env (mkConst ``table) (constants := true) &&
      !recordOperand env (mkConst ``table) &&
      !recordOperand env (mkConst ``viaCall) (constants := true) &&
      !recordOperand env (mkConst ``tag) (constants := true) do
    throwError "incorrect specialization of nested methods in a closed record"

def fromTable (n : Nat) :=
  explicit (generated n table.step.adjust) 4

class Outer extends Policy where
  token : Nat

@[instance_reducible] def getOuter (n : Nat) : Outer := @Outer.mk (generated n id) n
def method [Outer] (v : Nat) := Policy.count v + v
def fromOuter (n : Nat) := @method (getOuter (n+1)) 3

structure StateAt (n : Nat) where
  state : Nat

def advance (n v : Nat) : ExceptT String (StateM (StateAt n)) Nat := do
  let st ← getThe (StateAt n)
  set ({st with state := st.state + v} : StateAt n)
  return st.state

def steps (n : Nat) := ((advance n 3).run ⟨n⟩).2.state

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(@compute first 1 = 3), LBool.true),
      (← `(fromSteps 5 ⟨⟨fun x => x+3⟩⟩ = 16), .true),
      (← `(fromSteps 5 ⟨⟨fun x => x+2⟩⟩ = 16), .false),
      (← `(fromTable 5 = 16), .true),
      (← `(selectStep table 4 = 7), .true),
      (← `(selectStep table 5 = 7), .false),
      (← `(fromStep 5 ⟨fun x => x+3⟩ = 16), .true),
      (← `(fromStep 5 ⟨fun x => x+2⟩ = 16), .false),
      (← `(fromOuter 2 = 9), .true),
      (← `(fromOuter 3 = 9), .false),
      (← `(steps 5 = 8), .true),
      (← `(steps 5 = 9), .false),
      (← `(@compute second 1 = 3), .false),
      (← `(@compute first 1 + @compute second 1 = 8), .true),
      (← `(@compute second 1 + @compute first 1 = 6), .false),
      (← `(@nested first 1 + @nested second 1 = 16), .true),
      (← `(@compute first 1 + @compute second 1 + @compute first 1 = 11), .true),
      (← `((@emit first 2).isOk = true), .true),
      (← `((mapped (.error "x" : Except String Nat)).isOk = true), .false),
      (← `((mapped (.ok 2 : Except String Nat)).isOk = true), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let answer := evaluate (← getEnv).toKernelEnv e
    unless answer == expected do logError m!"got {answer} for {e}, expected {expected}"

def validAt (p : Array Nat → Nat → Prop) (xs : Array Nat) (i : Nat) [Decidable (p xs i)] :=
  decide (p xs i)

def shifted (a b : Nat) : Decidable (a = b) :=
  if h : a + 1 = b + 1 then isTrue (Nat.add_right_cancel h)
  else isFalse fun e => h (congrArg (· + 1) e)

def hasKey (α : Type) (eq : DecidableEq α) (xs : List α) (v : α) : Bool :=
  xs.any fun x => @decide _ (eq x v)

abbrev Predicate (α : Type) := α → α → Bool

def before (a b : Nat) := decide (a < b)
def after (a b : Nat) := decide (a > b)
def consult (p : Predicate Nat) (a b : Nat) := p a b && p a b

run_cmd liftTermElabM do
  for (term, expected) in [
      (← `(hasKey Nat shifted [1,2,3] 2), LBool.true),
      (← `(hasKey Nat shifted [3,2,1] 4), .false),
      (← `(validAt (fun xs i => i < xs.size) #[3,4] 1), .true),
      (← `(validAt (fun xs i => i < xs.size) #[3,4] 2), .false),
      (← `((#[3,4][1]?).isSome), .true),
      (← `((#[3,4][2]?).isSome), .false),
      (← `(consult before 1 3 && !consult after 1 3), .true),
      (← `(consult after 1 3 || !consult before 1 3), .false)] do
    let expr ← Term.elabTermEnsuringType term (mkConst ``Bool)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars expr
    let env := (← getEnv).toKernelEnv
    let some r := compile env e 512 | throwError "could not compile {e}"
    unless evaluate env e == expected do logError m!"incorrect value for {e}"
    for key in [``before, ``after] do
      if (e.find? (·.isConstOf key)).isSome && !r.val.decls.any (fun d => d.name == key && d.arity == 2) then
        logError m!"expected a direct call to {key} in {e}"

end Lean.Kernel.VM.Core.InstanceTests
