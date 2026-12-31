module
public import Lean
public meta import Lean.Kernel.VM
import all Lean.Kernel.VM

/-! Only delegate decisions whose reduction inspects known literals and instances. -/

open Lean Meta Elab Command

meta def checkRoute (stx : Syntax) (kernel : Bool) : CommandElabM Unit := liftTermElabM do
  let e ← Term.elabTermEnsuringType stx (mkConst ``Bool)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  unless Lean.Kernel.VM.preferKernel e == kernel do throwError "unexpected route for {e}"
  if kernel then
    unless Lean.Kernel.VM.evalDecision (.kernel (← getEnv).toKernelEnv) e 134217728 == .undef do
      throwError "expected the VM to defer to the kernel for {e}"
    let b ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
    let result := (b.isConstOf ``Bool.true).toLBool
    unless Lean.Kernel.VM.Core.evaluate (← getEnv).toKernelEnv e == result do
      throwError "incorrect direct answer for {e}"
    unless b.isConstOf ``Bool.true || b.isConstOf ``Bool.false do
      throwError "kernel stuck at {b}"

elab "#cheap " t:term : command => checkRoute t true
elab "#regular " t:term : command => checkRoute t false

#cheap decide True
#cheap decide False
#cheap decide (¬False)
#cheap decide (4 = 4)
#cheap decide (3 ≤ 2)
#cheap decide (1 < 2)
#cheap decide (false = true)
#cheap decide (4 ≠ 6)
#cheap decide (4 ≠ 4)
#cheap decide (¬ 4 < 3)
#cheap decide (¬ 4 ≤ 6)
#cheap decide (false ≠ true)
#cheap decide ((3 : Int) = 4)
#cheap decide ((3 : Int) ≠ 3)
#cheap decide ((9223372036854775807 : Int) = 9223372036854775807)
#cheap @decide True (isTrue trivial)
#cheap @decide False (isFalse not_false)

def hidden := (List.range 10000000).length
@[instance_reducible] def custom : OfNat Nat 3 := ⟨hidden⟩
@[instance_reducible] def customInt : OfNat Int 3 := ⟨Int.ofNat hidden⟩
@[instance_reducible] def customInstance : Decidable True :=
  if hidden == 0 then isTrue trivial else isTrue trivial

def trailing := (List.range 6).length

#cheap decide ((UInt8.ofNat 255).toNat = 255)
#cheap decide (∃ _ : 3 ≤ 2, trailing = 0)
#cheap decide (7 < 2 → trailing = 0)
#cheap decide (3 ≤ 2 ∧ trailing = 0)
#cheap decide (4 = 4 ∨ trailing = 0)
#cheap decide (2 ≤ 4 ∧ 4 < 4 → trailing = 0)
#cheap decide (2 ≤ (UInt8.ofNat 1).toNat ∧ (UInt8.ofNat 1).toNat ≤ 7 → trailing = 0)
#cheap decide (2 ≤ (UInt8.ofNat 8).toNat ∧ (UInt8.ofNat 8).toNat ≤ 7 → trailing = 0)
#cheap decide ((UInt16.ofNat 65535).toNat < 65535 → trailing = 0)
#cheap decide ((UInt32.ofNat 65536).toNat = 1 → trailing = 0)
#cheap decide ((UInt64.ofNat 999).toNat < 999 → trailing = 0)

#regular decide ((UInt8.ofNat 256).toNat = 0)
#regular decide ((UInt16.ofNat 65536).toNat = 0)
#regular decide (∃ _ : 2 ≤ 3, trailing = 0)
#regular decide (2 ≤ (UInt8.ofNat 7).toNat ∧ (UInt8.ofNat 7).toNat ≤ 7 → trailing = 0)
#regular decide (2 ≤ 2 ∧ trailing = 0)
#regular decide (4 = 5 ∨ trailing = 0)
#regular decide (2 < 7 → trailing = 0)
#regular decide (2 < (UInt8.ofNat 256).toNat → trailing = 0)
#regular decide (2 < (UInt8.ofNat hidden).toNat → trailing = 0)
#regular decide (2 < (UInt8.ofNat (@OfNat.ofNat Nat 3 custom)).toNat → trailing = 0)
#regular decide (2 < 7 ∧ 7 < hidden → trailing = 0)
#regular decide (2 < hidden ∧ 7 < 6 → trailing = 0)
#regular @decide (True → True) (@forall_prop_decidable True (fun _ => True) customInstance (fun _ => customInstance))

#regular decide (hidden = 10000000)
#regular decide (¬ (4 ≠ 6))
#regular decide (¬ hidden ≤ 1)
#regular decide ((9223372036854775808 : Int) = 0)
#regular decide ((3 : Int) = Int.ofNat hidden)
#regular decide (@OfNat.ofNat Int 3 customInt = 3)
#regular decide (3 ≠ @OfNat.ofNat Int 3 customInt)
#regular @decide (¬ True) (@instDecidableNot True customInstance)
#regular decide (0 < hidden)
#regular decide (hidden ≠ 0)
#regular decide (@OfNat.ofNat Nat 3 custom = 3)
#regular @decide True customInstance
#regular decide (2 ^ 100000 = 1)
#regular decide (18446744073709551616 = 18446744073709551616)
#regular decide (true = (hidden == 0))
#regular decide ((3 : Int) < 4)
#regular decide ((3 : Fin 4) = 2)
#regular true

run_cmd liftTermElabM do
  let raw := mkApp2 (mkConst ``Nat.decLt) (mkRawNatLit 0) (mkRawNatLit 1)
  let e := mkApp2 (mkConst ``Decidable.decide) (← inferType raw).appArg! raw
  unless Lean.Kernel.VM.preferKernel e do throwError "raw numerals"
  let malformed := mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Int) (mkRawNatLit 0)
    (mkApp (mkConst ``instOfNat) (mkRawNatLit 1))
  let cmp := mkApp2 (mkConst ``Int.instDecidableEq) malformed malformed
  if Lean.Kernel.VM.preferKernel (mkApp2 (mkConst ``Decidable.decide) (mkConst ``True) cmp) then
    throwError "mismatched integer instance"
  for v in [mkBVar 0, mkFVar ⟨`x⟩, mkMVar ⟨`y⟩] do
    if Lean.Kernel.VM.preferKernel (mkApp2 (mkConst ``Decidable.decide) v raw) then
      throwError "open input"

run_cmd liftTermElabM do
  let e ← Term.elabTerm (← `(decide ((7 : Nat) + 2 = 9))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if Lean.Kernel.VM.preferKernel e then throwError "unexpected literal"
  unless Kernel.VM.evalDecision (.kernel (← getEnv).toKernelEnv) e 134217728 == .true do
    throwError "expected the VM to reduce the sum"

example (env : Kernel.VM.Decls) (e : Expr) (h : Kernel.VM.preferKernel e = false) :
    Kernel.VM.evalDecision env e 134217728 = Kernel.VM.Core.evaluate env e := by
  simp [Kernel.VM.evalDecision, Kernel.VM.useVM, h]
