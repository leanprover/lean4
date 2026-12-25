/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Init.Grind.Ring.CommSemiringAdapter
public import Lean.Meta.Sym.SymM
public section

namespace Lean.Meta.Sym.Arith
export Lean.Grind.CommRing (Var Power Mon Poly)
abbrev RingExpr := Grind.CommRing.Expr
/-
**Note**: recall that we use ring expressions to represent semiring expressions,
and ignore non-applicable constructors.
-/
abbrev SemiringExpr := Grind.CommRing.Expr

/-- Classification state for a type with a `Semiring` instance. -/
structure Semiring where
  id             : Nat
  type           : Expr
  /-- Cached `getDecLevel type` -/
  u              : Level
  /-- `Semiring` instance for `type` -/
  semiringInst   : Expr
  /-- `IsCharP` instance for `type` if available, with its numeral characteristic. -/
  charInst?      : Option (Expr × Nat) := none
  /-- `true` if `type` has an `IsCharP` instance whose characteristic is not a numeral, e.g. `2 ^ w` for `BitVec w`. -/
  symbolicChar   : Bool := false
  addFn?         : Option Expr := none
  mulFn?         : Option Expr := none
  powFn?         : Option Expr := none
  natCastFn?     : Option Expr := none
  natSMulFn?     : Option Expr := none
  deriving Inhabited

/-- Classification state for a type with a `Ring` instance. -/
structure Ring where
  id             : Nat
  type           : Expr
  /-- Cached `getDecLevel type` -/
  u              : Level
  /-- `Ring` instance for `type` -/
  ringInst       : Expr
  /-- `Semiring` instance for `type` -/
  semiringInst   : Expr
  /-- `IsCharP` instance for `type` if available, with its numeral characteristic. -/
  charInst?      : Option (Expr × Nat)
  /-- `true` if `type` has an `IsCharP` instance whose characteristic is not a numeral, e.g. `2 ^ w` for `BitVec w`. -/
  symbolicChar   : Bool := false
  addFn?         : Option Expr := none
  mulFn?         : Option Expr := none
  subFn?         : Option Expr := none
  negFn?         : Option Expr := none
  powFn?         : Option Expr := none
  intCastFn?     : Option Expr := none
  natCastFn?     : Option Expr := none
  natSMulFn?     : Option Expr := none
  intSMulFn?     : Option Expr := none
  one?           : Option Expr := none
  deriving Inhabited

/-- Classification state for a type with a `CommRing` instance. -/
structure CommRing extends Ring where
  /-- Inverse function if `fieldInst?` is `some inst` -/
  invFn?             : Option Expr := none
  /-- Division function if `fieldInst?` is `some inst` -/
  divFn?             : Option Expr := none
  /-- Integer power function if `fieldInst?` is `some inst` -/
  zpowFn?            : Option Expr := none
  /--
  If this is a `OfSemiring.Q α` ring, this field contains the
  `semiringId` for `α`.
  -/
  semiringId?        : Option Nat
  /-- `CommSemiring` instance for `type` -/
  commSemiringInst   : Expr
  /-- `CommRing` instance for `type` -/
  commRingInst       : Expr
  /-- `NoNatZeroDivisors` instance for `type` if available. -/
  noZeroDivInst?     : Option Expr
  /-- `Field` instance for `type` if available. -/
  fieldInst?         : Option Expr
  /-- `PowIdentity` instance, the synthesized `CommSemiring` instance, and exponent `p` if available. -/
  powIdentityInst?   : Option (Expr × Expr × Nat) := none
  deriving Inhabited

/--
Classification state for a type with a `CommSemiring` instance.
Recall that `CommSemiring` types are normalized using the `OfSemiring.Q` envelope.
-/
structure CommSemiring extends Semiring where
  /-- Id of the envelope ring `OfSemiring.Q type` -/
  ringId             : Nat
  /-- `CommSemiring` instance for `type` -/
  commSemiringInst   : Expr
  /-- `Semifield` instance for `type` if available. -/
  semifieldInst?     : Option Expr := none
  /-- Characteristic of a semifield, when available. -/
  charInst?          : Option (Expr × Nat) := none
  invFn?             : Option Expr := none
  divFn?             : Option Expr := none
  /-- `AddRightCancel` instance for `type` if available. -/
  addRightCancelInst? : Option (Option Expr) := none
  toQFn?             : Option Expr := none
  deriving Inhabited

/-- Result of classifying a type's algebraic structure. -/
inductive ClassifyResult where
  | commRing (id : Nat)
  | nonCommRing (id : Nat)
  | commSemiring (id : Nat)
  | nonCommSemiring (id : Nat)
  | /-- No algebraic structure found. -/ none
  deriving Inhabited

/--
Classification state for a type with an `IsPreorder` instance: the order instances, the
canonical `≤`/`<` functions, and the link to the ring classification when the type is also
an ordered ring.
-/
structure Order where
  id                 : Nat
  type               : Expr
  /-- Cached `getDecLevel type` -/
  u                  : Level
  isPreorderInst     : Expr
  /-- `LE` instance -/
  leInst             : Expr
  /-- `LT` instance if available -/
  ltInst?            : Option Expr
  /-- `IsPartialOrder` instance if available -/
  isPartialInst?     : Option Expr
  /-- `IsLinearPreorder` instance if available -/
  isLinearPreInst?   : Option Expr
  /-- `LawfulOrderLT` instance if available -/
  lawfulOrderLTInst? : Option Expr
  /-- Id of the `CommRing` (`rings`) or non-commutative `Ring` (`ncRings`) classification, if available. -/
  ringId?            : Option Nat
  /-- `true` if `ringId?` indexes `rings`, `false` if it indexes `ncRings` -/
  isCommRing         : Bool
  /-- Id of the semiring classification (`semirings` or `ncSemirings`) when the type is an ordered semiring that is not a ring. -/
  semiringId?        : Option Nat := none
  /-- `true` if `semiringId?` indexes `semirings`, `false` if it indexes `ncSemirings` -/
  isCommSemiring     : Bool := true
  /-- `Ring` instance if available -/
  ringInst?          : Option Expr
  /-- `OrderedRing` instance if available (with the semiring instance of `ringId?`, or of `semiringId?`) -/
  orderedRingInst?   : Option Expr
  /-- Canonical `LE.le type leInst` -/
  leFn               : Expr
  /-- Canonical `LT.lt type ltInst`, present iff `lawfulOrderLTInst?` is -/
  ltFn?              : Option Expr
  deriving Inhabited

/--
Classification state for a type with a `Grind.IntModule` or `Grind.NatModule` instance, used by
additive normalization (`Sym.Arith.normalizeAdd?`). The operators are the canonical ones, checked
against the module's structure when the type is classified.
-/
structure Module where
  id         : Nat
  type       : Expr
  /-- Cached `getDecLevel type` -/
  u          : Level
  /-- `true` for an `IntModule`, `false` for a `NatModule`. -/
  integers   : Bool
  /-- The `IntModule` instance if `integers`, the `NatModule` instance otherwise. -/
  inst       : Expr
  addFn      : Expr
  /-- `HSMul.hSMul Nat type type inst` -/
  natSMulFn  : Expr
  /-- `OfNat.ofNat type 0 inst` -/
  zeroNum    : Expr
  /-- `Zero.zero type inst` -/
  zeroFn     : Expr
  subFn?     : Option Expr := none
  negFn?     : Option Expr := none
  /-- `HSMul.hSMul Int type type inst` -/
  intSMulFn? : Option Expr := none
  deriving Inhabited

/-- Arith type classification state, stored as a `SymExtension`. -/
structure State where
  /--
  Maximum exponent eagerly evaluated while computing bounds for `ToInt` and
  the characteristic of a ring. Same meaning as `Grind.Config.exp`.
  -/
  exp            : Nat := 2^20
  /-- Commutative rings. -/
  rings          : Array CommRing := {}
  /-- Commutative semirings. -/
  semirings      : Array CommSemiring := {}
  /-- Non-commutative rings. -/
  ncRings        : Array Ring := {}
  /-- Non-commutative semirings. -/
  ncSemirings    : Array Semiring := {}
  /-- Mapping from types to their classification result. Caches failures as `.none`. -/
  typeClassify   : PHashMap ExprPtr ClassifyResult := {}
  /-- Order structures. -/
  orders         : Array Order := {}
  /-- Mapping from types to their order id. Caches failures as `none`. -/
  typeOrderClassify : PHashMap ExprPtr (Option Nat) := {}
  /-- Module structures. -/
  modules        : Array Module := {}
  /-- Mapping from types to their module id. Caches failures as `none`. -/
  typeModuleClassify : PHashMap ExprPtr (Option Nat) := {}
  deriving Inhabited

builtin_initialize arithExt : SymExtension State ← registerSymExtension (return {})

def getArithState : SymM State :=
  arithExt.getState

@[inline] def modifyArithState (f : State → State) : SymM Unit :=
  arithExt.modifyState f

/-- Get the exponent threshold. -/
def getExpThreshold : SymM Nat :=
  return (← getArithState).exp

/-- Set the exponent threshold. -/
def setExpThreshold (exp : Nat) : SymM Unit :=
  modifyArithState fun s => { s with exp }

/-- Run `k` with a temporary exponent threshold. -/
def withExpThreshold (exp : Nat) (k : SymM α) : SymM α := do
  let oldExp := (← getArithState).exp
  setExpThreshold exp
  try k finally setExpThreshold oldExp

end Lean.Meta.Sym.Arith
