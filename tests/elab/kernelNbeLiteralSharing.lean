module
import Lean.Kernel.Nbe.Soundness
meta import Lean.Kernel.Nbe
meta import Lean.Kernel.Nbe.Spec
meta import Lean.Meta.Basic

/-!
Test transport between constructed and literal strings and byte arrays in both directions.
Check that repeated demands for a closed definition can share its value.
-/

open Lean Lean.Kernel.Nbe

noncomputable def transport {α : Type} {a b : α} (e : a = b) : Bool :=
  Eq.rec (motive := fun _ _ => Bool) true e

def dataBytes : ByteArray := ⟨#[206, 187, 0, 97]⟩
def dataString := (String.fromUTF8? dataBytes).getD ""

-- Derived equality transports the remaining fields after comparing the strings.
inductive Entry where
  | text (s : String) (index : Nat)
  | empty
  deriving DecidableEq

def sameEntry := decide (some (Entry.text dataString 7) = some (.text "λ\x00a" 7))
def otherIndex := decide ([Entry.text "λ\x00a" 7] = [.text dataString 8])
def otherString := decide (Entry.text dataString 7 = .text "λ\x00b" 7)

theorem bytesEq : dataBytes = b"\xCE\xBB\x00a" := by rfl
theorem stringEq : dataString = "λ\x00a" := by rfl
axiom wrongBytes : dataBytes = b"\xCE\xBB\x00b"
axiom wrongLength : dataBytes = b"\xCE\xBB"
axiom wrongString : dataString = "λ\x00b"

noncomputable def leftString := transport stringEq
noncomputable def rightString := transport stringEq.symm
noncomputable def leftBytes := transport bytesEq
noncomputable def rightBytes := transport bytesEq.symm
noncomputable def badString := transport wrongString
noncomputable def badBytes := transport wrongBytes.symm
noncomputable def badLength := transport wrongLength

run_meta do
  let k := (← getEnv).toKernelEnv
  for (n, expected) in [(``leftString, LBool.true), (``rightString, .true),
      (``leftBytes, .true), (``rightBytes, .true), (``badString, .undef),
      (``badBytes, .undef), (``badLength, .undef), (``sameEntry, .true),
      (``otherIndex, .false), (``otherString, .false)] do
    let e := mkConst n
    for slots in [0, 1, 7, 32, 8192] do
      let v := evalBool k e 100000 (cacheSize := slots)
      unless v == expected && Machine.evalBool k e 100000 (cacheSize := slots) == expected do
        throwError "unexpected result {v} for {n} with {slots} slots"
    unless Spec.evalBool k e 10000 == expected do throwError "specification failed for {n}"

def globalSum := (List.range 64).foldl (· + ·) 0
def readThree := (globalSum + globalSum + globalSum == 6048)

run_meta do
  let k := (← getEnv).toKernelEnv
  let e := mkConst ``readThree
  for slots in [0, 8192] do
    let expected := if slots == 0 then LBool.undef else LBool.true
    unless evalBool k e 2900 (cacheSize := slots) == expected &&
        Machine.evalBool k e 2900 (cacheSize := slots) == expected do
      throwError "unexpected result for a repeated forced constant with {slots} slots"

example : leftString = true := by decide +kernel
example : rightString = true := by decide +kernel
example : leftBytes = true := by decide +kernel
example : rightBytes = true := by decide +kernel
