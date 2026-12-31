module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Spec

/-! Quotient constructors, eliminators and callbacks capturing local values. -/

namespace Lean.Kernel.VM.Core.Quotients.Tests
open Lean Elab Command Meta

def pack (α : Type) : List α → Quot (@Eq (List α)) := Quot.mk _

def read (offset : Nat) (q : Quot (@Eq Nat)) : Nat :=
  Quot.lift (fun x => offset + x) (fun _ _ h => by rw [h]) q

def count (q : Quot (@Eq (List Nat))) : Nat :=
  Quot.liftOn q List.length (by intro x y h; rw [h])

def plus (x : Nat) (q : Quot (@Eq Nat)) : Nat :=
  Quot.recOn (motive := fun _ => Nat) q (fun n => x + n) (by intro a b h; subst b; rfl)

def add (q : Quot (@Eq Nat)) : Nat → Nat :=
  Quot.recOn (motive := fun _ => Nat → Nat) q (fun n x => x + n) (by intro a b h; subst b; rfl)

def sum (q : Quot (@Eq (List Nat))) : Nat :=
  Quot.recOn (motive := fun _ => Nat) q (fun xs => xs.foldl Nat.add 0)
    (by intro a b h; subst b; rfl)

def check (q : Quot (@Eq (List Nat))) : Bool :=
  Quot.recOn (motive := fun _ => Bool) q (fun xs => decide (∀ a ∈ xs, a < 4))
    (by intro a b h; subst b; rfl)

def reduce {α : Type} (op : α → α → α) (init : α) : Quot (@Eq (List α)) → α :=
  fun q => Quot.liftOn q (fun xs => xs.foldr op init) (by intro a b h; subst b; rfl)

def hold {α β : Type} (f : α → β) : α → β := f

def readList (offset : Nat) : Quot (@Eq (List Nat)) → Nat :=
  hold (fun q => Quot.liftOn q (fun xs => xs.length + offset) (by intro a b h; subst b; rfl))

def mixed (choose : Bool) : Quot (@Eq (List Nat)) :=
  if choose then pack Nat [1,2,3] else pack Nat (List.range 5)

def fill : Nat → Quot (@Eq (List Nat))
  | 0 => pack Nat []
  | n+1 => Quot.liftOn (fill n) (fun xs => pack Nat ((List.range 2).map Nat.succ ++ xs))
      (by intro a b h; subst b; rfl)

def times : Nat → Nat → Quot (@Eq (List Nat))
  | 0, _ => pack Nat []
  | n+1, k => Quot.liftOn (times n (k+1)) (fun xs => pack Nat ((List.range k).map Nat.succ ++ xs))
      (by intro a b h; subst b; rfl)

def join (q : Quot (@Eq (List Nat))) : Quot (@Eq (List Nat)) :=
  Quot.liftOn q (fun xs => xs.foldr (fun n t => Quot.liftOn t (fun ys =>
    pack Nat ((List.range n).map Nat.succ ++ ys)) (by intro a b h; subst b; rfl)) (pack Nat []))
      (by intro a b h; subst b; rfl)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(read 2 (Quot.mk _ 7) = 9), LBool.true),
      (← `(read 2 (Quot.mk _ 7) = 8), .false),
      (← `(read 2 (hold (Quot.mk (@Eq Nat)) 7) = 9), .true),
      (← `(count (hold (pack Nat) (List.range 5)) = 4), .false),
      (← `(([[1],[2,3]].map (pack Nat) |>.map count).foldl Nat.add 0 = 3), .true),
      (← `(count (Quot.mk _ [1,2,3]) = 3), .true),
      (← `(count (Quot.mk _ (List.range 15)) = 14), .false),
      (← `(count (pack Nat [1,2,3]) = 3), .true),
      (← `(sum (pack Nat [1,2,3]) = 6), .true),
      (← `(sum (pack Nat (List.range 10)) = 45), .true),
      (← `(check (pack Nat (List.range 4)) = true), .true),
      (← `(check (pack Nat (List.range 5)) = true), .false),
      (← `(plus 2 (Quot.mk _ 7) = 9), .true),
      (← `(readList 4 (pack Nat [1,2,3]) = 7), .true),
      (← `(readList 4 (pack Nat (List.range 4)) = 7), .false),
      (← `(readList 1 (mixed true) = 4), .true),
      (← `(readList 1 (mixed false) = 6), .true),
      (← `(hold (reduce Int.add (-2)) (pack Int [2,3,7]) = 10), .true),
      (← `(count (fill 3) = 6), .true),
      (← `(count (fill 4) = 6), .false),
      (← `(count (times 3 2) = 9), .true),
      (← `(sum (join (pack Nat [1,2,3])) = 10), .true),
      (← `(add (Quot.mk _ 2) 7 = 9), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let answer := evaluate env e
    unless answer == expected do
      logError m!"got {answer} for {e}, expected {expected}"
    unless Spec.evalBool (.kernel env) e 30000 == expected do
      logError m!"unexpected reference result for {e}"

end Lean.Kernel.VM.Core.Quotients.Tests
