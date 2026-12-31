module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Spec

/-! Test elimination of packed scalar wrappers by kernel recursors and projections. -/

namespace Lean.Kernel.VM.Core.WrapperTests
open Lean Elab Command Meta

noncomputable def arraySum (a : Array Nat) : Nat :=
  Array.rec (motive := fun _ => Nat) (fun xs => xs.foldl Nat.add 0) a

noncomputable def vectorSum {n : Nat} (v : Vector Nat n) : Nat :=
  Vector.rec (motive := fun _ => Nat) (fun a _ => arraySum a) v

def coord {n : Nat} : Fin n → Nat
  | ⟨i,_⟩ => i

def unsigned {n : Nat} : BitVec n → Nat
  | ⟨i⟩ => coord i

def byte : UInt8 → Nat
  | ⟨v⟩ => unsigned v

def signed : Int8 → Nat
  | ⟨v⟩ => byte v

def label : Fin 3 → Bool
  | 0 => false
  | 1 => true
  | 2 => false

def makeText (f : (b : ByteArray) → b.IsValidUTF8 → String) : String :=
  f "α".toByteArray "α".isValidUTF8

def finishText (f : ("ok".toByteArray).IsValidUTF8 → String) : String :=
  f "ok".isValidUTF8

def makeFin (f : (i : Nat) → i < 4 → Fin 4) : Nat :=
  (f 2 (by decide) + 2).val

def finishFin (f : 2 < 4 → Fin 4) : Nat :=
  (f (by decide)).val

def makeVector (f : (a : Array Nat) → a.size = 2 → Vector Nat 2) : Nat :=
  let vs := [4,5].map fun x => f #[x,3] rfl
  ((vs ++ [Vector.replicate 2 0]).headD (Vector.replicate 2 0)).toArray.getD 0 0

def finishVector (f : (#[2,3] : Array Nat).size = 2 → Vector Nat 2) : Nat :=
  (f rfl).toArray.getD 1 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let n := mkConst ``Nat
  let v := mkApp3 (mkConst ``Vector.replicate [0]) n (mkRawNatLit 2) (mkRawNatLit 5)
  let a := Expr.proj ``Vector 0 v
  let x := mkApp4 (mkConst ``Array.getD [0]) n a (mkRawNatLit 0) (mkRawNatLit 0)
  let bits ← Term.elabTerm (← `(13#8)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let bits ← instantiateMVars bits
  let val := Expr.proj ``Fin 0 (.proj ``BitVec 0 bits)
  for (t,k) in [(x,5), (val,13)] do
    let e := mkApp2 (mkConst ``Nat.beq) t (mkRawNatLit k)
    unless evaluate env e == .true && Spec.evalBool (.kernel env) e 30000 == .true do
      logError m!"failed to project the wrapped value in {e}"
  for bad in [Expr.proj ``Vector 1 v, Expr.proj ``Fin 0 v] do
    let e := mkApp2 (mkConst ``Array.size [0]) n bad
    unless evaluate env (mkApp2 (mkConst ``Nat.beq) e (mkRawNatLit 2)) == .undef do
      throwError "accepted an invalid wrapper projection"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(arraySum (Array.replicate 3 2) = 6), LBool.true),
      (← `(arraySum (#[] : Array Nat) = 1), .false),
      (← `(vectorSum (Vector.replicate 3 2) = 6), .true),
      (← `(vectorSum (Vector.mk #[2,3] rfl : Vector Nat 2) = 4), .false),
      (← `(vectorSum ((#[1,2] : Array Nat).toVector.set 1 4 (by decide)) = 5), .true),
      (← `(coord (2 : Fin 5) = 2), .true),
      (← `(unsigned 3#8 = 3), .true),
      (← `(byte 25 = 256), .false),
      (← `((([[1,2]].map Array.mk ++ [#[]]).headD #[]).size = 2), .true),
      (← `((([3#8].map UInt8.ofBitVec ++ [0]).headD 0).toNat = 3), .true),
      (← `((([3#8].map (fun x => UInt8.ofBitVec x) ++ [0]).headD 0).toNat = 4), .false),
      (← `((([7#16].map UInt16.ofBitVec ++ [0]).headD 0).toNat = 7), .true),
      (← `((([(9 : UInt8)].map Int8.ofUInt8 ++ [0]).headD 0).toInt = 9), .true),
      (← `((([(5 : Fin 256)].map BitVec.ofFin ++ [0#8]).headD 0).toNat = 5), .true),
      (← `((([(260 : UInt64)].map UInt64.toUInt8 ++ [0]).headD 0).toNat = 4), .true),
      (← `((([#[1,2]].map ByteArray.mk ++ [ByteArray.empty]).headD ByteArray.empty).size = 2), .true),
      (← `((([#[1,2]].map (fun a => ByteArray.mk a) ++ [ByteArray.empty]).headD ByteArray.empty).size = 3), .false),
      (← `(makeText String.ofByteArray = "α"), .true),
      (← `(finishText (String.ofByteArray "ok".toByteArray) = "no"), .false),
      (← `(makeFin Fin.mk = 0), .true),
      (← `(finishFin (Fin.mk 2) = 3), .false),
      (← `(makeVector Vector.mk = 4), .true),
      (← `(finishVector (Vector.mk #[2,3]) = 4), .false),
      (← `(signed (-1) = 255), .true),
      (← `(label 0 = true), .false),
      (← `(label 1 = true), .true),
      (← `(label 2 = true), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let answer := evaluate env e
    unless answer == expected do
      logError m!"got {answer} for {e}, expected {expected}"
    unless Spec.evalBool (.kernel env) e 30000 == expected do
      logError m!"unexpected reference result for {e}"

end Lean.Kernel.VM.Core.WrapperTests
