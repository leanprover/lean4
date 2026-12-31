module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Signed

/-! Check BitVec literals, modular arithmetic, and comparisons. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd do
  let env := (← getEnv).toKernelEnv
  let missingRead : SignedChecks env := {toInt := Thunk.mk fun _ => none}
  let missingWrite : SignedChecks env := {ofInt := Thunk.mk fun _ => none}
  unless missingRead.shift.get.isNone && missingWrite.shift.get.isNone do
    throwError "signed shift bypassed the supplied conversion checks"

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `((BitVec.ofNat 3 19).toNat = 3), LBool.true),
      (← `((BitVec.ofNat 0 42).toNat = 0), .true),
      (← `((BitVec.ofNat 3 19).toNat + (BitVec.ofNat 2 14).toNat = 5), .true),
      (← `((BitVec.ofNat 3 19).toNat = (BitVec.ofNat 2 14).toNat), .false),
      (← `((BitVec.ofNatLT (w := 4) 6 (by decide)).toNat = 6), .true),
      (← `(15#4 = 7#4), .false),
      (← `(18#4 = 2#4), .true),
      (← `((18 : BitVec 4) = 2), .true),
      (← `((BitVec.ofFin (⟨5, by decide⟩ : Fin (2^3)) : BitVec 3).toNat = 5), .true),
      (← `((BitVec.add 15#4 2#4).toNat = 1), .true),
      (← `(BitVec.sub 0#64 1#64 = 18446744073709551615#64), .true),
      (← `(BitVec.mul 3#4 7#4 = 5#4), .true),
      (← `(BitVec.udiv 6#3 2#3 = 3#3), .true),
      (← `(BitVec.udiv 6#3 0#3 = 0#3), .true),
      (← `(BitVec.umod 6#3 4#3 = 2#3), .true),
      (← `(BitVec.and 6#3 3#3 = 2#3), .true),
      (← `(BitVec.or 6#3 3#3 = 7#3), .true),
      (← `(BitVec.xor 6#3 3#3 = 5#3), .true),
      (← `(BitVec.ult 3#3 6#3 = true), .true),
      (← `(BitVec.ule 6#3 6#3 = true), .true),
      (← `(BitVec.neg 3#3 = 5#3), .true),
      (← `(BitVec.neg 0#0 = 0#0), .true),
      (← `(BitVec.getLsb 2#3 1 = true), .true),
      (← `(BitVec.getLsbD 2#3 0 = true), .false),
      (← `(BitVec.getMsb 1#3 2 = true), .true),
      (← `(BitVec.getMsbD 5#3 3 = false), .true),
      (← `(BitVec.msb 4#3 = true), .true),
      (← `(Nat.testBit 8 3 = true), .true),
      (← `(BitVec.append 3#2 1#3 = 25#5), .true),
      (← `(BitVec.extractLsb' 2 3 26#5 = 6#3), .true),
      (← `(BitVec.toInt 1#1 = Int.neg 1), .true),
      (← `(BitVec.toInt 7#4 = Int.ofNat 7), .true),
      (← `(BitVec.toInt 8#4 = Int.neg 8), .true),
      (← `(BitVec.toInt 8#4 = Int.ofNat 8), .false),
      (← `(BitVec.toInt 15#4 = Int.neg 1), .true),
      (← `(BitVec.toInt 0#0 = 0), .true),
      (← `(BitVec.ofInt 4 (Int.neg 3) = 13#4), .true),
      (← `(BitVec.ofInt 0 (Int.neg 3) = 0#0), .true),
      (← `(BitVec.slt 8#4 1#4 = true), .true),
      (← `(BitVec.sle 9#4 8#4 = true), .false),
      (← `(BitVec.sdiv 9#4 2#4 = 13#4), .true),
      (← `(BitVec.sdiv 8#4 15#4 = 8#4), .true),
      (← `(BitVec.srem 9#4 2#4 = 15#4), .true),
      (← `(BitVec.sshiftRight 9#4 1 = 12#4), .true),
      (← `(BitVec.signExtend 8 9#4 = 249#8), .true),
      (← `((BitVec.signExtend 8 (BitVec.ofInt 4 (Int.neg 3))).toInt = Int.neg 3), .true),
      (← `((BitVec.sshiftRight (BitVec.ofInt 4 (Int.neg 3)) 1).toInt = Int.neg 1), .false),
      (← `((let i := 7#3; BitVec.add i i).toFin.val = 6), .true),
      (← `((#[3#4, 9#4, 17#4])[1].toNat = 9), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    if p.val.decls.any (fun d => d.name == ``OfNat.ofNat || d.name == ``instOfNat) then
      throwError "compiled numeral wrappers for {e}"
    let pairs := [``BitVec.udiv, ``BitVec.umod, ``BitVec.and, ``BitVec.or, ``BitVec.xor,
      ``BitVec.ult, ``BitVec.ule, ``instDecidableEqBitVec, ``BitVec.decEq]
    for key in pairs ++ [``BitVec.add, ``BitVec.sub, ``BitVec.mul,
        ``BitVec.neg, ``BitVec.getLsb, ``BitVec.getLsbD, ``BitVec.getMsb, ``BitVec.getMsbD, ``BitVec.msb,
        ``Nat.testBit, ``BitVec.append, ``BitVec.extractLsb', ``BitVec.toInt,
        ``BitVec.ofInt, ``BitVec.slt, ``BitVec.sle, ``BitVec.sdiv, ``BitVec.srem, ``BitVec.sshiftRight,
        ``BitVec.signExtend] do
      let emitted := p.val.decls.any fun d => match d.op with
        | .prim (.unary _) .anonymous _ =>
          (key == ``BitVec.extractLsb' || key == ``BitVec.append) && d.name == key && d.arity == 1
        | .prim (.binary _) .anonymous _ => pairs.contains key && d.name == key && d.arity == 2
        | .prim _ n _ => if key == ``instDecidableEqBitVec then n == ``Nat.beq && d.arity == 2
          else !pairs.contains key && n == key
        | _ => false
      if (e.find? (·.isConstOf key)).isSome && !emitted then
        logError m!"did not emit {key} for {e}"
    let actual := evaluate env e
    unless actual == expected do
      logError m!"unexpected result {actual} for {e}, expected {expected}"

end Lean.Kernel.VM.Core

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term,want) in [
      (← `(decide (0#0 = 0#0)), LBool.true),
      (← `(decide (15#4 = 7#4)), .false),
      (← `(18#4 == 2#4), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 512 | throwError "could not compile {e}"
    let .call i #[_,_] := r.val.main | throwError "expected a direct word comparison for {e}"
    unless r.val.decls[i]!.name == ``Nat.beq && evaluate env e == want do
      throwError "unexpected word comparison for {e}"
    if e.isAppOf ``Decidable.decide then
      let some d := lower (env := env) {nums := numerals env, dec := decisions env}
        512 [] e.appArg! .empty | throwError "could not compile the decision for {e}"
      let .call j #[_,_] := d.code | throwError "expected a binary decision for {e}"
      unless d.decls.toArray[j]!.name == ``instDecidableEqBitVec do
        throwError "lost the decision record for {e}"
  let custom ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(@BEq.beq (BitVec 4) ⟨fun _ _ => false⟩ 2#4 2#4)) none)
  unless evaluate env custom == .false do throwError "ignored a custom word equality"

def matchBits (x : BitVec 8) := decide ((x &&& 15#8) = 5#8)
def customAnd (x : BitVec 8) :=
  decide (HAnd.hAnd (self := ⟨fun x _ => x⟩) x 15#8 = (5#8 : BitVec 8))
def matchDynamic (x m : BitVec 8) := decide ((x &&& m) = 5#8)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term,want,fixed) in [
      (← `(matchBits 21#8), LBool.true, true),
      (← `(matchBits 22#8), .false, true),
      (← `(decide ((7#3 &&& 9#3) = 9#3)), .true, true),
      (← `(decide ((7#0 &&& 0#0) = 0#0)), .true, true),
      (← `(((21#8 &&& 15#8) == 5#8)), .true, true),
      (← `(customAnd 21#8), .false, false),
      (← `(matchDynamic 21#8 15#8), .true, false),
      (← `(matchDynamic 21#8 3#8), .false, false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 512 | throwError "could not compile {e}"
    let emitted := r.val.decls.any fun d => d.name == ``instDecidableEqBitVec && d.arity == 1
    unless emitted == fixed && evaluate env e == want do throwError "unexpected mask for {e}"

def clip (i n : Nat) (x : BitVec 8) := (BitVec.extractLsb' i n x).toNat

run_cmd liftTermElabM do
  for (prop,fixed) in [
      (← `((BitVec.extractLsb' 2 3 26#8).toNat = 6), true),
      (← `((BitVec.extractLsb' 8 2 26#8).toNat = 0), true),
      (← `((BitVec.extractLsb' 3 0 26#8).toNat = 0), true),
      (← `(clip 2 3 26#8 = 6), false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let env := (← getEnv).toKernelEnv
    let some r := compile env e 512 | throwError "could not compile {e}"
    let emitted := r.val.decls.any fun d => d.name == ``BitVec.extractLsb' && d.arity == 1
    unless emitted == fixed && evaluate env e == .true do throwError "unexpected slice for {e}"

def dynamicWord (x : Nat) := BitVec.ofNat 3 x

run_cmd liftTermElabM do
  for (prop,dynamic) in [
      (← `((BitVec.ofNat 3 19).toNat = 3), false),
      (← `((BitVec.ofNat 0 42).toNat = 0), false),
      (← `((BitVec.ofNat 64 18446744073709551618).toNat = 2), false),
      (← `((dynamicWord 13).toNat = 5), true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let env := (← getEnv).toKernelEnv
    let some r := compile env e 512 | throwError "failed to compile {e}"
    let emitted := r.val.decls.any fun d => d.name == ``BitVec.ofNat
    unless emitted == dynamic do logError m!"unexpected run-time conversion for {e}"
    unless evaluate env e == .true do logError m!"incorrect value for {e}"

end Lean.Kernel.VM.Core
