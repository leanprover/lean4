module

meta import Lean
meta import all Init.Data.String.Iterator
meta import all Lean.Kernel.VM.Core

/-! Check string literals, their byte arrays and byte projections. -/

namespace Lean.Kernel.VM.Core.BytesTests
open Lean Elab Command Meta

def readBytes (s : String) : Array UInt8 := s.toByteArray.data

theorem byteBound : 1 ≤ "α".toUTF8.size := by decide

def position : PSigma fun i => i ≤ "α".toUTF8.size :=
  ⟨1, byteBound⟩

def byteAt : PSigma fun _ : Nat => UInt8 := ⟨1,177⟩

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,answer) in [
      (← `("" = ""), LBool.true),
      (← `("" = "α"), .false),
      (← `("α" = ""), .false),
      (← `("abc" = "zbc"), .false),
      (← `("xα" = "xβ"), .false),
      (← `("xα" = "xα"), .true),
      (← `(String.ofList [] = ""), .true),
      (← `(position.fst = 1), LBool.true),
      (← `(byteAt.snd.toNat = 177), .true),
      (← `((String.fromUTF8? (ByteArray.mk [65,66].toArray)).isSome = true), .true),
      (← `((String.fromUTF8? (ByteArray.mk [255].toArray)).isSome = true), .false),
      (← `(("α".toByteArray.get 0 (by decide)).toNat = 206), LBool.true),
      (← `(("α".toByteArray[1]'(by decide)).toNat = 177), .true),
      (← `(("α".toByteArray.get! 1).toNat = 206), .false),
      (← `("".toByteArray.size = 0), LBool.true),
      (← `((String.ofList []).utf8ByteSize = 0), .true),
      (← `((String.ofList []).toByteArray.size = 1), .false),
      (← `(String.Legacy.Iterator.hasNext ⟨String.ofList [], 0⟩ = false), .true),
      (← `((ByteArray.mk #[65,66]).size = 2), .true),
      (← `((ByteArray.mk [65,66].toArray).getAsNat! 1 = 65), .false),
      (← `((ByteArray.mk [65,66].toArray).getAsNat! 0 = 65), .true),
      (← `((ByteArray.mk [65,66].toArray).data[1]!.toNat = 66), .true),
      (← `("aα".toUTF8.size = 2), .false),
      (← `("α".toByteArray.getAsNat! 0 = 206), .true),
      (← `("α".toByteArray.getAsNat! 1 = 177), .true),
      (← `("α".toByteArray.getAsNat! 2 = 0), .true),
      (← `("α".toByteArray.data.size = 2), .true),
      (← `("α".toByteArray.data[1]!.toNat = 177), .true),
      (← `((readBytes "abc").toList.length = 3), .true),
      (← `((readBytes "abc").toList.head?.isSome = false), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let actual := evaluate env e
    unless actual == answer do logError m!"unexpected result {actual} for {e}, expected {answer}"

noncomputable def byteCount (b : ByteArray) :=
  ByteArray.casesOn (motive := fun _ => Nat) b fun data => data.size

noncomputable def byteCountOf (s : String) :=
  String.casesOn (motive := fun _ => Nat) s fun b _ => byteCount b

noncomputable def same (a b : String) :=
  match a, b with
  | ⟨⟨⟨as⟩⟩, _⟩, ⟨⟨⟨bs⟩⟩, _⟩ => decide (as = bs)

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, answer) in [
      (← `(byteCount (ByteArray.mk #[65,66]) = 2), .true),
      (← `(byteCount "α".toUTF8 = 1), .false),
      (← `(byteCountOf "α" = 2), .true),
      (← `(byteCountOf (String.ofByteArray "abc".toByteArray "abc".isValidUTF8) = 2), .false),
      (← `(same "α" "α" = true), .true),
      (← `(same "α" "β" = true), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    unless Kernel.VM.Spec.evalBool (.kernel env) e 10000 == answer do
      throwError "wrong specification result for {e}"
    unless evaluate env e == answer do logError m!"unexpected result for {e}"

end Lean.Kernel.VM.Core.BytesTests
