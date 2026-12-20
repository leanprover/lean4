module

/-!
Regression test for repeated specialization through polymorphic captures (#16723).
The quantified instance must compile within the default heartbeat budget.
-/

public section

set_option compiler.check true
set_option compiler.postponeCompile false

class Sample (α : Type) where
  proxy : Type
  gen : StateM Nat proxy
  interp : proxy → α

instance : Sample Nat where
  proxy := Nat
  gen := get
  interp := id

class Testable (p : Prop) where
  run : StateM Nat Bool

def runProp (p : Prop) [Testable p] : StateM Nat Bool := Testable.run (p := p)

def helper {α : Type} [Sample α] {β : α → Prop} [∀ x, Testable (β x)]
    (x : Sample.proxy α) : StateM Nat Bool :=
  runProp (β (Sample.interp x))

instance {α : Type} [Sample α] {β : α → Prop} [∀ x, Testable (β x)] :
    Testable (∀ x : α, β x) where
  run := do
    let x ← Sample.gen (α := α)
    let _ ← runProp (β (Sample.interp x))
    helper (β := β) x

instance (priority := low) {p : Prop} [Decidable p] : Testable p where
  run := return decide p

set_option maxHeartbeats 200000 in
def many :=
  runProp (∀ (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Nat),
    x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 ≥ 0)

def failing := runProp (∀ (x1 x2 x3 : Nat), x1 + x2 + x3 < 5)

@[specialize] def applyTwice (f : α → α) (x : α) : α := f (f x)

def main : IO Unit := do
  for n in [0, 1, 7, 2^80] do
    unless Id.run (many.run' n) do
      throw <| IO.userError "quantified property failed"
    unless Id.run (failing.run' n) == (3*n < 5) do
      throw <| IO.userError "incorrect counterexample result"
    unless applyTwice (fun x => x + n) 3 == 3 + 2*n do
      throw <| IO.userError "explicit specialization changed the result"
  unless applyTwice (fun x : UInt64 => x + 4) 3 == 11 do
    throw <| IO.userError "specialization at another type changed the result"
