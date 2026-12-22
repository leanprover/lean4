/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Sym.Arith.MonadRing
public import Lean.Meta.Sym.Arith.MonadSemiring
import Init.Grind.Ring
public section
namespace Lean.Meta.Sym.Arith

/-!
# Cached function expressions for arithmetic operators

Synthesizes and caches the canonical Lean expressions for arithmetic operators
(`+`, `*`, `-`, `^`, `intCast`, `natCast`, etc.). These cached expressions are used
during reification to validate instances via pointer equality (`isSameExpr`).

Each getter checks the cache field first. On a miss, it synthesizes the instance,
verifies it against the expected instance from the ring structure using `isDefEqI`,
canonicalizes the result via `canonExpr`, and stores it.
-/

variable [MonadLiftT MetaM m] [MonadError m] [Monad m] [MonadCanon m]

/--
The pairs of instances that `checkInst` found definitionally equal, when both are closed and built
from imported constants only. Each `grind` goal initializes the operators of its structures again.

The state is a reference created with the environment of the imports, so every declaration of the
file and all its environment branches share it, while other files, whose imports may differ, have
their own.

The gain is small: about 1.4% of the elaboration instructions of a `lia` benchmark with the
`Sym.simp` normalizer, and nothing measurable on `grind`'s ring benchmarks. Reevaluate whether this
cache pays for its complexity.
-/
builtin_initialize checkedInstsExt : EnvExtension (Option (IO.Ref (PHashSet (Expr × Expr)))) ←
  registerEnvExtension (some <$> IO.mkRef {})

private def isClosedImported (env : Environment) (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLevelParam &&
    (e.find? fun e => match e with
      | .const c _ => !env.isImportedConst c
      | _ => false).isNone

private def checkInst (declName : Name) (inst inst' : Expr) : MetaM Unit := do
  let env ← getEnv
  let cacheable := isClosedImported env inst && isClosedImported env inst'
  let checked? := checkedInstsExt.getState env
  if let (true, some checked) := (cacheable, checked?) then
    if (← checked.get).contains (inst, inst') then return
  unless (← withReducibleAndInstances <| isDefEq inst inst') do
    throwError "error while initializing arithmetic operators:\ninstance for `{declName}` {indentExpr inst}\nis not definitionally equal to the expected one {indentExpr inst'}\nwhen only reducible definitions and instances are reduced"
  if let (true, some checked) := (cacheable, checked?) then checked.modify (·.insert (inst, inst'))

private def mkUnaryFn (type : Expr) (u : Level) (instDeclName : Name) (declName : Name) (expectedInst : Expr) : m Expr := do
  let inst ← MonadCanon.synthInstance <| mkApp (mkConst instDeclName [u]) type
  checkInst declName inst expectedInst
  canonExpr <| mkApp2 (mkConst declName [u]) type inst

private def mkBinHomoFn (type : Expr) (u : Level) (instDeclName : Name) (declName : Name) (expectedInst : Expr) : m Expr := do
  let inst ← MonadCanon.synthInstance <| mkApp3 (mkConst instDeclName [u, u, u]) type type type
  checkInst declName inst expectedInst
  canonExpr <| mkApp4 (mkConst declName [u, u, u]) type type type inst

private def mkPowFn (u : Level) (type : Expr) (semiringInst : Expr) : m Expr := do
  let inst ← MonadCanon.synthInstance <| mkApp3 (mkConst ``HPow [u, 0, u]) type Nat.mkType type
  let inst' := mkApp2 (mkConst ``Grind.Semiring.npow [u]) type semiringInst
  checkInst ``HPow.hPow inst inst'
  canonExpr <| mkApp4 (mkConst ``HPow.hPow [u, 0, u]) type Nat.mkType type inst

private def mkNatCastFn (u : Level) (type : Expr) (semiringInst : Expr) : m Expr := do
  let inst' := mkApp2 (mkConst ``Grind.Semiring.natCast [u]) type semiringInst
  let instType := mkApp (mkConst ``NatCast [u]) type
  -- Note: `Semiring.natCast` is not a global instance, so `NatCast α` may not be available.
  -- When present, verify defeq; otherwise fall back to the semiring field.
  let inst ← match (← MonadCanon.synthInstance? instType) with
  | none => pure inst'
  | some inst => checkInst ``NatCast.natCast inst inst'; pure inst
  canonExpr <| mkApp2 (mkConst ``NatCast.natCast [u]) type inst

/--
`HSMul.hSMul scalar type type inst` with the synthesized instance (checked against the
structure's `nsmul`/`zsmul` field), or the field itself when no instance is available.
-/
private def mkSMulFn (u : Level) (type : Expr) (scalar : Expr) (expectedSMulInst : Expr) : m Expr := do
  let inst' := mkApp3 (mkConst ``instHSMul [0, u]) scalar type expectedSMulInst
  let inst ← match (← MonadCanon.synthInstance? (mkApp3 (mkConst ``HSMul [0, u, u]) scalar type type)) with
    | none => pure inst'
    | some inst => checkInst ``HSMul.hSMul inst inst'; pure inst
  canonExpr <| mkApp4 (mkConst ``HSMul.hSMul [0, u, u]) scalar type type inst

/--
The canonical operators of the module `type` with the `IntModule` (`integers`) or `NatModule`
instance `inst`, each checked against the module's structure; the `id` field is left as `0`.
-/
def mkModule (type : Expr) (u : Level) (inst : Expr) (integers : Bool) : m Module := do
  let natInst := if integers then mkApp2 (mkConst ``Grind.IntModule.toNatModule [u]) type inst else inst
  let monoid := mkApp2 (mkConst ``Grind.NatModule.toAddCommMonoid [u]) type natInst
  let addFn ← mkBinHomoFn type u ``HAdd ``HAdd.hAdd <|
    mkApp2 (mkConst ``instHAdd [u]) type (mkApp2 (mkConst ``Grind.AddCommMonoid.toAdd [u]) type monoid)
  let natSMulFn ← mkSMulFn u type Nat.mkType (mkApp2 (mkConst ``Grind.NatModule.nsmul [u]) type natInst)
  let zeroInst' := mkApp2 (mkConst ``Grind.AddCommMonoid.toZero [u]) type monoid
  let zeroInst ← match (← MonadCanon.synthInstance? (mkApp (mkConst ``Zero [u]) type)) with
    | none => pure zeroInst'
    | some inst => checkInst ``Zero.zero inst zeroInst'; pure inst
  let zeroFn ← canonExpr <| mkApp2 (mkConst ``Zero.zero [u]) type zeroInst
  let ofNatInst' := mkApp2 (mkConst ``Zero.toOfNat0 [u]) type zeroInst
  let ofNatInst ← match (← MonadCanon.synthInstance? (mkApp2 (mkConst ``OfNat [u]) type (mkRawNatLit 0))) with
    | none => pure ofNatInst'
    | some inst => checkInst ``OfNat.ofNat inst ofNatInst'; pure inst
  let zeroNum ← canonExpr <| mkApp3 (mkConst ``OfNat.ofNat [u]) type (mkRawNatLit 0) ofNatInst
  let mod : Module := { id := 0, type, u, integers, inst, addFn, natSMulFn, zeroNum, zeroFn }
  unless integers do return mod
  let group := mkApp2 (mkConst ``Grind.IntModule.toAddCommGroup [u]) type inst
  let subFn ← mkBinHomoFn type u ``HSub ``HSub.hSub <|
    mkApp2 (mkConst ``instHSub [u]) type (mkApp2 (mkConst ``Grind.AddCommGroup.toSub [u]) type group)
  let negFn ← mkUnaryFn type u ``Neg ``Neg.neg (mkApp2 (mkConst ``Grind.AddCommGroup.toNeg [u]) type group)
  let intSMulFn ← mkSMulFn u type Int.mkType (mkApp2 (mkConst ``Grind.IntModule.zsmul [u]) type inst)
  return { mod with subFn? := some subFn, negFn? := some negFn, intSMulFn? := some intSMulFn }

section RingFns
variable [MonadRing m]

def getNatSMulFn : m Expr := do
  let ring ← getRing
  if let some fn := ring.natSMulFn? then return fn
  let fn ← mkSMulFn ring.u ring.type Nat.mkType (mkApp2 (mkConst ``Grind.Semiring.nsmul [ring.u]) ring.type ring.semiringInst)
  modifyRing fun s => { s with natSMulFn? := some fn }
  return fn

def getIntSMulFn : m Expr := do
  let ring ← getRing
  if let some fn := ring.intSMulFn? then return fn
  let fn ← mkSMulFn ring.u ring.type Int.mkType (mkApp2 (mkConst ``Grind.Ring.zsmul [ring.u]) ring.type ring.ringInst)
  modifyRing fun s => { s with intSMulFn? := some fn }
  return fn

def getAddFn : m Expr := do
  let ring ← getRing
  if let some addFn := ring.addFn? then return addFn
  let expectedInst := mkApp2 (mkConst ``instHAdd [ring.u]) ring.type <| mkApp2 (mkConst ``Grind.Semiring.toAdd [ring.u]) ring.type ring.semiringInst
  let addFn ← mkBinHomoFn ring.type ring.u ``HAdd ``HAdd.hAdd expectedInst
  modifyRing fun s => { s with addFn? := some addFn }
  return addFn

def getMulFn : m Expr := do
  let ring ← getRing
  if let some mulFn := ring.mulFn? then return mulFn
  let expectedInst := mkApp2 (mkConst ``instHMul [ring.u]) ring.type <| mkApp2 (mkConst ``Grind.Semiring.toMul [ring.u]) ring.type ring.semiringInst
  let mulFn ← mkBinHomoFn ring.type ring.u ``HMul ``HMul.hMul expectedInst
  modifyRing fun s => { s with mulFn? := some mulFn }
  return mulFn

def getSubFn : m Expr := do
  let ring ← getRing
  if let some subFn := ring.subFn? then return subFn
  let expectedInst := mkApp2 (mkConst ``instHSub [ring.u]) ring.type <| mkApp2 (mkConst ``Grind.Ring.toSub [ring.u]) ring.type ring.ringInst
  let subFn ← mkBinHomoFn ring.type ring.u ``HSub ``HSub.hSub expectedInst
  modifyRing fun s => { s with subFn? := some subFn }
  return subFn

def getNegFn : m Expr := do
  let ring ← getRing
  if let some negFn := ring.negFn? then return negFn
  let expectedInst := mkApp2 (mkConst ``Grind.Ring.toNeg [ring.u]) ring.type ring.ringInst
  let negFn ← mkUnaryFn ring.type ring.u ``Neg ``Neg.neg expectedInst
  modifyRing fun s => { s with negFn? := some negFn }
  return negFn

def getPowFn : m Expr := do
  let ring ← getRing
  if let some powFn := ring.powFn? then return powFn
  let powFn ← mkPowFn ring.u ring.type ring.semiringInst
  modifyRing fun s => { s with powFn? := some powFn }
  return powFn

def getIntCastFn : m Expr := do
  let ring ← getRing
  if let some intCastFn := ring.intCastFn? then return intCastFn
  let inst' := mkApp2 (mkConst ``Grind.Ring.intCast [ring.u]) ring.type ring.ringInst
  let instType := mkApp (mkConst ``IntCast [ring.u]) ring.type
  -- Note: `Ring.intCast` is not a global instance. Same pattern as `mkNatCastFn`.
  let inst ← match (← MonadCanon.synthInstance? instType) with
    | none => pure inst'
    | some inst => checkInst ``Int.cast inst inst'; pure inst
  let intCastFn ← canonExpr <| mkApp2 (mkConst ``IntCast.intCast [ring.u]) ring.type inst
  modifyRing fun s => { s with intCastFn? := some intCastFn }
  return intCastFn

def getNatCastFn : m Expr := do
  let ring ← getRing
  if let some natCastFn := ring.natCastFn? then return natCastFn
  let natCastFn ← mkNatCastFn ring.u ring.type ring.semiringInst
  modifyRing fun s => { s with natCastFn? := some natCastFn }
  return natCastFn

end RingFns

section CommRingFns
variable [MonadCommRing m]

def getInvFn : m Expr := do
  let ring ← getCommRing
  let some fieldInst := ring.fieldInst?
    | throwError "internal error: type is not a field{indentExpr ring.type}"
  if let some invFn := ring.invFn? then return invFn
  let expectedInst := mkApp2 (mkConst ``Grind.Field.toInv [ring.u]) ring.type fieldInst
  let invFn ← mkUnaryFn ring.type ring.u ``Inv ``Inv.inv expectedInst
  modifyCommRing fun s => { s with invFn? := some invFn }
  return invFn

def getDivFn : m Expr := do
  let ring ← getCommRing
  let some fieldInst := ring.fieldInst?
    | throwError "internal error: type is not a field{indentExpr ring.type}"
  if let some divFn := ring.divFn? then return divFn
  let expectedInst := mkApp2 (mkConst ``instHDiv [ring.u]) ring.type <| mkApp2 (mkConst ``Grind.Field.toDiv [ring.u]) ring.type fieldInst
  let divFn ← mkBinHomoFn ring.type ring.u ``HDiv ``HDiv.hDiv expectedInst
  modifyCommRing fun s => { s with divFn? := some divFn }
  return divFn

def getZPowFn : m Expr := do
  let ring ← getCommRing
  let some fieldInst := ring.fieldInst?
    | throwError "internal error: type is not a field{indentExpr ring.type}"
  if let some zpowFn := ring.zpowFn? then return zpowFn
  let u := ring.u
  let inst ← MonadCanon.synthInstance <| mkApp3 (mkConst ``HPow [u, 0, u]) ring.type Int.mkType ring.type
  checkInst ``HPow.hPow inst (mkApp2 (mkConst ``Grind.Field.zpow [u]) ring.type fieldInst)
  let zpowFn ← canonExpr <| mkApp4 (mkConst ``HPow.hPow [u, 0, u]) ring.type Int.mkType ring.type inst
  modifyCommRing fun s => { s with zpowFn? := some zpowFn }
  return zpowFn

end CommRingFns

section SemiringFns
variable [MonadSemiring m]

def getNatSMulFn' : m Expr := do
  let sr ← getSemiring
  if let some fn := sr.natSMulFn? then return fn
  let fn ← mkSMulFn sr.u sr.type Nat.mkType (mkApp2 (mkConst ``Grind.Semiring.nsmul [sr.u]) sr.type sr.semiringInst)
  modifySemiring fun s => { s with natSMulFn? := some fn }
  return fn

def getAddFn' : m Expr := do
  let sr ← getSemiring
  if let some addFn := sr.addFn? then return addFn
  let expectedInst := mkApp2 (mkConst ``instHAdd [sr.u]) sr.type <| mkApp2 (mkConst ``Grind.Semiring.toAdd [sr.u]) sr.type sr.semiringInst
  let addFn ← mkBinHomoFn sr.type sr.u ``HAdd ``HAdd.hAdd expectedInst
  modifySemiring fun s => { s with addFn? := some addFn }
  return addFn

def getMulFn' : m Expr := do
  let sr ← getSemiring
  if let some mulFn := sr.mulFn? then return mulFn
  let expectedInst := mkApp2 (mkConst ``instHMul [sr.u]) sr.type <| mkApp2 (mkConst ``Grind.Semiring.toMul [sr.u]) sr.type sr.semiringInst
  let mulFn ← mkBinHomoFn sr.type sr.u ``HMul ``HMul.hMul expectedInst
  modifySemiring fun s => { s with mulFn? := some mulFn }
  return mulFn

def getPowFn' : m Expr := do
  let sr ← getSemiring
  if let some powFn := sr.powFn? then return powFn
  let powFn ← mkPowFn sr.u sr.type sr.semiringInst
  modifySemiring fun s => { s with powFn? := some powFn }
  return powFn

def getNatCastFn' : m Expr := do
  let sr ← getSemiring
  if let some natCastFn := sr.natCastFn? then return natCastFn
  let natCastFn ← mkNatCastFn sr.u sr.type sr.semiringInst
  modifySemiring fun s => { s with natCastFn? := some natCastFn }
  return natCastFn

end SemiringFns

section CommSemiringFns
variable [MonadCommSemiring m]

def getInvFn' : m Expr := do
  let sr ← getCommSemiring
  let some inst := sr.semifieldInst?
    | throwError "internal error: type is not a semifield{indentExpr sr.type}"
  if let some fn := sr.invFn? then return fn
  let expectedInst := mkApp2 (mkConst ``Grind.Semifield.toInv [sr.u]) sr.type inst
  let fn ← mkUnaryFn sr.type sr.u ``Inv ``Inv.inv expectedInst
  modifyCommSemiring fun s => { s with invFn? := some fn }
  return fn

def getDivFn' : m Expr := do
  let sr ← getCommSemiring
  let some inst := sr.semifieldInst?
    | throwError "internal error: type is not a semifield{indentExpr sr.type}"
  if let some fn := sr.divFn? then return fn
  let expectedInst := mkApp2 (mkConst ``instHDiv [sr.u]) sr.type <|
    mkApp2 (mkConst ``Grind.Semifield.toDiv [sr.u]) sr.type inst
  let fn ← mkBinHomoFn sr.type sr.u ``HDiv ``HDiv.hDiv expectedInst
  modifyCommSemiring fun s => { s with divFn? := some fn }
  return fn

/-- The embedding `OfSemiring.toQ` of the semiring into its envelope ring. -/
def getToQFn : m Expr := do
  let s ← getCommSemiring
  if let some toQFn := s.toQFn? then return toQFn
  let toQFn ← canonExpr <| mkApp2 (mkConst ``Grind.Ring.OfSemiring.toQ [s.u]) s.type s.semiringInst
  modifyCommSemiring fun s => { s with toQFn? := some toQFn }
  return toQFn

/-- The `AddRightCancel` instance of the semiring, if any. The result of the search is cached. -/
def getAddRightCancelInst? : m (Option Expr) := do
  let s ← getCommSemiring
  if let some r := s.addRightCancelInst? then return r
  let addRightCancelInst? ← do
    let some addInst ← MonadCanon.synthInstance? (mkApp (mkConst ``Add [s.u]) s.type) | pure none
    MonadCanon.synthInstance? (mkApp2 (mkConst ``Grind.AddRightCancel [s.u]) s.type addInst)
  modifyCommSemiring fun s => { s with addRightCancelInst? := some addRightCancelInst? }
  return addRightCancelInst?

end CommSemiringFns

end Lean.Meta.Sym.Arith
