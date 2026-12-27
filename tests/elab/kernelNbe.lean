module
import all Init.Data.Range.Basic
import Std.Data.ExtTreeSet
import Std.Data.ExtTreeMap
import Lean
meta import Lean.Kernel.Nbe
meta import Lean.Kernel.Nbe.Spec

/-!
Compare the specification, abstract machine, and optimized evaluator with kernel reduction.
Check the hints produced by `decide` and `decide +kernel`. Eager arguments in
`grind` proofs must still use ordinary kernel conversion.
-/

open Lean Meta

opaque unknownBool : Bool := true
noncomputable def transported : Bool := Eq.rec (motive := fun _ _ => Bool) true (Eq.refl 0)
theorem computedEq : [1 + 1, 3] = ([2, 3] : List UInt8) := rfl
noncomputable def appliedTransport : Bool :=
  Eq.rec (motive := fun _ _ => Bool → Bool) Bool.not computedEq true
axiom wrongNat : 2 = 3
axiom wrongTag : true = false
axiom wrongField : ([1, 2] : List UInt8) = [1, 3]
axiom wrongString : "a\x00b" = "a\x00c"
axiom wrongBytes : b"\x00\xFF" = b"\x00\xFE"
noncomputable def transport {α : Type} {a b : α} (e : a = b) : Bool :=
  Eq.rec (motive := fun _ _ => Bool) true e
noncomputable def badNat := transport wrongNat
noncomputable def badTag := transport wrongTag
noncomputable def badField := transport wrongField
noncomputable def badString := transport wrongString
noncomputable def badBytes := transport wrongBytes
-- Neither propositional extensionality nor quotient soundness makes the endpoints convertible.
noncomputable def propTransport := transport (and_true True)
theorem sameQuot : Quot.mk (fun _ _ : List Nat => True) [1 + 1] = Quot.mk _ [2] := rfl
noncomputable def quotTransport := transport sameQuot
theorem sameSubtype : (⟨1 + 1, by decide⟩ : { n : Nat // n > 0 }) = ⟨2, by decide⟩ := rfl
noncomputable def subtypeTransport := transport sameSubtype
axiom hiddenProof : True
theorem sameTrue : hiddenProof = True.intro := rfl
noncomputable def trueTransport := Eq.rec (motive := fun _ _ => Bool) true sameTrue
axiom mismatch : (⟨0, false⟩ : Σ _ : Nat, Bool) = ⟨0, true⟩
noncomputable def badSigma := transport mismatch
theorem sameArrow : (Fin (1 + 1) → Nat) = (Fin 2 → Nat) := rfl
noncomputable def arrowTransport := Eq.rec (motive := fun _ _ => Bool) true sameArrow
axiom differentDomain : (Fin 1 → Nat) = (Fin 2 → Nat)
axiom differentRange : (Nat → Int) = (Nat → Nat)
noncomputable def badDomain := Eq.rec (motive := fun _ _ => Bool) true differentDomain
noncomputable def badRange := Eq.rec (motive := fun _ _ => Bool) true differentRange
-- Computing the dependent quotient eliminator does not require comparing functions.
noncomputable def quotFunction : Bool :=
  Quot.rec (motive := fun _ : Quot (@Eq (Nat → Nat)) => Bool)
    (fun f => f 2 == 3) (by intro a b h; subst b; rfl) (Quot.mk _ Nat.succ)
noncomputable def badQuot := transport (Quot.sound (r := fun _ _ : Nat => True)
  (a := 0) (b := 1) trivial)
noncomputable def opaqueTransport := transport (Eq.refl unknownBool)
theorem opaqueEq : unknownBool = unknownBool := rfl
noncomputable def hiddenTransport := transport opaqueEq
theorem sameProof : (Eq.refl unknownBool) = opaqueEq := rfl
noncomputable def proofTransport := Eq.rec (motive := fun _ _ => Bool) true sameProof
def runtimeTrue : Bool := true
@[implemented_by runtimeTrue] def logicalFalse : Bool := false
def lazyBranch := if true then true else unknownBool
def sharedLet (x : Nat) := let y := x + 1; y * y == 49
def higherOrder := (fun (f : Nat → Nat) => f 3 == 9) fun x => x * x
def shadowing := (fun x : Nat => (fun y : Nat => x - y == 1) 3) 4
def pairProj := (unknownBool, true).2
def appliedProj := ((fun x : Nat => x + 1), false).1 2 == 3
noncomputable def boolCases := Bool.rec (motive := fun _ => Bool) false true true
def pairOfSorts : PSigma (fun _ : Nat => Nat) := ⟨7, 11⟩
noncomputable def pairCases := PSigma.rec (motive := fun _ => Bool) (fun x y => x < y) pairOfSorts
set_option linter.defProp false in
def pairOfProofs : PSigma (fun _ : True => True) := ⟨trivial, trivial⟩
noncomputable def proofCases := PSigma.rec (motive := fun _ => Bool) (fun _ _ => true) pairOfProofs
-- Range.forIn' packages the proofs for the next iteration in a theorem of this form.
theorem proofPair (i : Nat) : PSigma (fun _ : i = i => True) := ⟨rfl, trivial⟩
noncomputable def theoremCases :=
  PSigma.rec (motive := fun _ => Bool) (fun _ _ => false) (proofPair 1)
def rangeLoop := Id.run (Std.Legacy.Range.forIn' (m := Id) ⟨0, 3, 1, by decide⟩ 0
  (fun i _ n => .yield (n + i))) == 3
def natCases := Nat.rec (motive := fun _ => Bool) false (fun _ x => !x) 5
def listCases := ([1, 2, 3].map (· + 1)).sum == 9
def decision := decide (∀ n < 4, n + 1 ≤ 4)
def rejected := decide (∀ n < 4, n < 3)
def bigNat := Nat.beq (Nat.mul 18446744073709551616 2) 36893488147419103232
def divZero := Nat.beq (Nat.div 123 0 + Nat.mod 123 0) 123
def subZero := Nat.beq (Nat.sub 1 4) 0
def bigPow := Nat.beq (Nat.pow 2 80) 1208925819614629174706176
def shift := Nat.beq (Nat.shiftRight (Nat.shiftLeft 3 100) 99) 6
def bytes := b"abc".size == 3 && b"abc".getAsNat! 1 == 98 && b"abc".getAsNat! 3 == 0
def builtBytes : ByteArray := ⟨#[97, 98, 99]⟩
def builtSize := builtBytes.size == 3 && (ByteArray.mk #[]).size == 0
def builtGet := builtBytes.getAsNat! 1 == 98 && builtBytes.getAsNat! 3 == 0
def utf8 := "α".toByteArray.size == 2
def utf8List := "α𝄞".toList == ['α', '𝄞']
def emptyBytes := b"".data.toList.isEmpty
def byteList := b"\x00\xFF".data.toList == [0, 255]
def stringEq := decide ("a" = "ab")
def stringNe := decide ("α" ≠ "β")
noncomputable def byteCases := ByteArray.rec (motive := fun _ => Bool)
  (fun data => data.toList == [97, 98]) b"ab"
def quotApp (q : Quot (@Eq Nat)) : Nat → Bool :=
  Quot.lift (fun x y => x == y) (by intro a b h; cases h; rfl) q
def quotYes := quotApp (Quot.mk _ 2) 2
def quotNo := quotApp (Quot.mk _ 2) 3
opaque unknownQuot : Quot (@Eq Nat) := Quot.mk _ 2
def quotUnknown := quotApp unknownQuot 2
def setYes := decide (3 ∈ Std.ExtTreeSet.ofList [2, 1, 3] compare)
def mapNo := decide ((Std.ExtTreeMap.ofList [(2, 3), (1, 2)] compare).get? 2 = some 2)
def iterateDiv (n : Nat) : Nat := n.rec (fun _ => 0) (fun _ ih x =>
  if x < 10 then 0 else ih (x / 10) + 1) n
def sharedDiv := iterateDiv (2 ^ 1023) == 307
def sharedLog := (2 ^ 1024 : Nat).log2 == 1024
def sharedSet := decide (17 ∈ Std.ExtTreeSet.ofList (List.range 45) compare)
def separateCalls (x : Nat) := let y := x + 1; y + y
def separate := separateCalls 5 == separateCalls 6
def hugePow := Nat.beq (Nat.pow 3 4294967296) 0
def hugeShift := Nat.beq (Nat.shiftLeft 1 4294967296) 0
open Nat.Internal.Linear in
noncomputable def polyCancel : Bool :=
  let c : ExprCnstr := ⟨false, .add (.add (.var 1) (.var 0)) (.num 1), .var 2⟩
  let d : ExprCnstr := ⟨false, .add (.add (.var 0) (.var 1)) (.num 1), .var 2⟩
  c.toNormPoly_k.beq'_k d.toPoly_k

open Nat.Internal.Linear in
noncomputable def polyValid : Bool :=
  let s : Nat.Internal.Linear.Expr := .add (.add (.add (.num 1) (.var 1)) (.var 2)) (.var 3)
  let c : ExprCnstr := ⟨false, .add s (.num 1), .add (.add s (.num 1)) (.num 1)⟩
  c.toNormPoly_k.isValid_k

def bitOps := Nat.ble (Nat.xor (Nat.land 15 3) (Nat.lor 4 1)) 5

run_meta do
  let env ← getEnv
  let kenv := env.toKernelEnv
  let check := fun (e : Expr) (expected : LBool) => do
    let r := Kernel.Nbe.evalBool kenv e
    let machineResult := Kernel.Nbe.Machine.evalBool kenv e
    unless r == expected && machineResult == expected do
      throwError "expected {expected}, got {r} and {machineResult} for {e}"
    unless expected == .undef do
      let v ← ofExceptKernelException (Kernel.whnf env {} e)
      unless v == toExpr (expected == .true) do
        throwError "kernel returned {v} for {e}"
  let checkSmall := fun e expected => do
    check e expected
    let r := Kernel.Nbe.Spec.evalBool kenv e 1500
    unless r == expected do throwError "expected {expected}, got {r} by substitution for {e}"
    let light := Kernel.Nbe.evalBoolLight kenv e 256
    unless light == .undef || light == r do
      throwError "lightweight reduction returned {light}, expected {r} for {e}"
  for n in [``Bool.true, ``lazyBranch, ``higherOrder, ``shadowing, ``pairProj, ``appliedProj,
      ``boolCases, ``pairCases, ``proofCases, ``natCases, ``listCases, ``decision, ``bigNat, ``divZero, ``subZero,
      ``bigPow, ``shift, ``bytes, ``utf8, ``utf8List, ``emptyBytes, ``byteList, ``stringNe,
      ``byteCases, ``quotYes, ``setYes, ``transported, ``builtSize, ``builtGet, ``opaqueTransport,
      ``proofTransport, ``quotTransport, ``subtypeTransport, ``trueTransport, ``arrowTransport, ``quotFunction] do
    checkSmall (mkConst n) .true
  checkSmall (mkApp (mkConst ``sharedLet) (mkNatLit 6)) .true
  for n in [``Bool.false, ``logicalFalse, ``rejected, ``bitOps, ``stringEq, ``quotNo, ``mapNo,
      ``appliedTransport, ``theoremCases] do
    checkSmall (mkConst n) .false
  for e in [mkConst ``unknownBool, mkConst ``unknownQuot, mkConst ``quotUnknown,
      mkConst ``badNat, mkConst ``badTag, mkConst ``badField, mkConst ``badString, mkConst ``badBytes,
      mkConst ``propTransport, mkConst ``badQuot, mkConst ``badSigma, mkConst ``badDomain, mkConst ``badRange,
      mkConst ``hiddenTransport, mkConst ``hugePow, mkConst ``hugeShift,
      mkNatLit 5, mkBVar 0, mkFVar ⟨`x⟩, mkMVar ⟨`m⟩, mkConst ``Bool.true [.mvar ⟨`u⟩],
      mkApp (mkConst ``Bool.true) (mkConst ``Bool.true), .proj ``Bool 0 (mkConst ``Bool.true)] do
    checkSmall e .undef
  let ignoreNat := mkLambda `n .default (mkConst ``Nat) (mkConst ``Bool.true)
  for x in [mkBVar 0, mkFVar ⟨`x⟩, mkMVar ⟨`m⟩] do
    checkSmall (mkApp ignoreNat x) .undef
  for i in [0, 1, 120, 238, 239] do
    let mut e := mkBVar i
    for _ in [:240] do
      e := mkLambda `x .default (mkConst ``Bool) e
    for j in [:240] do
      e := mkApp e (toExpr (j + i == 239))
    checkSmall e .true
  -- Sharing must also handle deeply nested arguments that evaluation never forces.
  let mut deep := mkNatLit 0
  for _ in [:20000] do
    deep := mkApp (mkConst ``Nat.succ) deep
  check (mkApp ignoreNat deep) .true
  for n in [``bigPow, ``shift, ``bigNat] do
    unless Kernel.Nbe.evalBool kenv (mkConst n) (maxBytes := 8) == .undef do
      throwError "expected to exceed the numeral size limit in {n}"
  for fuel in [0, 1, 2, 8, 32] do
    unless Kernel.Nbe.evalBool kenv (mkConst ``decision) (fuel := fuel) == .undef do
      throwError "expected to run out of fuel at {fuel}"
  check (mkConst ``separate) .false
  check (mkConst ``rangeLoop) .true
  check (mkConst ``polyCancel) .true
  check (mkConst ``polyValid) .true
  for n in [``sharedDiv, ``sharedLog, ``sharedSet] do
    let e := mkConst n
    unless Kernel.Nbe.evalBool kenv e 250000 == .true do
      throwError "repeated demands exhausted the budget for {n}"
    check e .true
  for a in [0, 1, 15, 2^64, 2^128 + 1] do
    for b in [0, 1, 5, 2^64] do
      let x := mkNatLit a
      let y := mkNatLit b
      for (op, value) in [(``Nat.add, a+b), (``Nat.sub, a-b), (``Nat.mul, a*b),
          (``Nat.div, a/b), (``Nat.mod, a%b), (``Nat.gcd, a.gcd b), (``Nat.shiftRight, a >>> b)] do
        let actual := mkApp2 (mkConst op) x y
        check (mkApp2 (mkConst ``Nat.beq) actual (mkNatLit value)) .true
        check (mkApp2 (mkConst ``Nat.beq) actual (mkNatLit (value+1))) .false

theorem hinted : 2 + 3 = 5 := by decide +kernel

run_meta do
  let env ← getEnv
  let some (.thmInfo thm) := env.find? ``hinted | throwError "expected theorem"
  let some (.thmInfo aux) := env.find? thm.value.constName! | throwError "expected auxiliary lemma"
  unless aux.value.appArg!.isAppOfArity ``nbeReduce 2 do
    throwError "missing NbE hint"
  let falseCases ← [``unknownBool, ``logicalFalse, ``separate, ``mapNo, ``quotNo, ``stringEq,
      ``badNat, ``badTag, ``badField, ``badString, ``badBytes, ``propTransport, ``badQuot,
      ``badSigma, ``badDomain, ``badRange].mapM
    fun n => mkEq (mkConst n) (mkConst ``Bool.true)
  for p in mkConst ``False :: falseCases do
    let d ← mkDecide p
    let eq ← mkEq d (mkConst ``Bool.true)
    for hint in [``id, ``nbeReduce] do
      let h := mkApp2 (mkConst hint [0]) eq reflBoolTrue
      let value := mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! h
      let decl := Declaration.thmDecl { name := `bad, levelParams := [], type := p, value }
      if (env.toKernelEnv.addDeclCore 0 0 decl none).isOk then
        throwError "the kernel accepted {p} using {hint}"

theorem otherRefl : true = true := rfl

-- The two decide hints avoid unfolding the decision procedure in the C++ checker.
run_meta do
  let env := ((← getEnv).toKernelEnv.enableDiag true).resetDiag
  let p := mkConst ``True
  let d ← mkDecide p
  let eq ← mkEq d (mkConst ``Bool.true)
  for (hint, proof) in [(``id, reflBoolTrue), (``nbeReduce, reflBoolTrue), (``id, mkConst ``otherRefl),
      (``id, eagerReflBoolTrue), (``nbeReduce, eagerReflBoolTrue)] do
    let h := mkApp2 (mkConst hint [0]) eq proof
    let value := mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! h
    let decl := Declaration.thmDecl { name := `checked, levelParams := [], type := p, value }
    let checked ← ofExceptKernelException (env.addDeclCore 0 0 decl none)
    let fast := proof == reflBoolTrue && (← IO.getEnv "LEAN_KERNEL_NBE").getD "on" == "on"
    if checked.getDiagnostics.unfoldCounter.contains ``Decidable.decide == fast then
      throwError "unexpected reduction path for {h}"
  let eq ← mkEq (mkConst ``bigNat) (mkConst ``Bool.true)
  let value := mkApp2 (mkConst ``nbeReduce [0]) eq reflBoolTrue
  let decl := Declaration.thmDecl { name := `checked, levelParams := [], type := eq, value }
  let checked ← ofExceptKernelException (env.addDeclCore 0 0 decl none)
  unless checked.getDiagnostics.unfoldCounter.contains ``bigNat do
    throwError "expected nbeReduce to require a decision procedure"

-- The two types must agree everywhere else, including the last argument.
run_meta do
  let p := mkConst ``True
  let d ← mkDecide p
  let eq ← mkEq d (mkConst ``Bool.false)
  for hint in [``id, ``nbeReduce] do
    let h := mkApp2 (mkConst hint [0]) eq reflBoolTrue
    let decl := Declaration.thmDecl { name := `wrongRhs, levelParams := [], type := eq, value := h }
    if ((← getEnv).toKernelEnv.addDeclCore 0 0 decl none).isOk then
      throwError "{hint} bypassed a mismatch on the right-hand side"

-- Cutsat inlines the polynomial and variable indices. The context can still be open.
open Int.Internal.Linear (Poly of_var_eq_mul of_var_eq_mul_cert) in
run_meta do
  let env := ((← getEnv).toKernelEnv.enableDiag true).resetDiag
  withLocalDeclD `ctx (mkConst ``Int.Internal.Linear.Context) fun ctx => do
    for k in [(3 : Int), -7, 0] do
      for valid in [true, false] do
        let p : Poly := .add 1 0 (.add (-k) 1 (.num (if valid then 0 else 1)))
        let f := mkApp5 (mkConst ``of_var_eq_mul) ctx (toExpr 0) (toExpr k) (toExpr 1) (toExpr p)
        let result := (← inferType f).bindingBody!.instantiate1 reflBoolTrue
        let type ← mkForallFVars #[ctx] result
        for arg in [reflBoolTrue, eagerReflBoolTrue] do
          let value ← mkLambdaFVars #[ctx] (mkApp f arg)
          let decl := Declaration.thmDecl { name := `cutsat, levelParams := [], type, value }
          let checked := env.addDeclCore 0 0 decl none
          unless valid do
            if checked.isOk then throwError "accepted an invalid polynomial"
            continue
          let checked ← ofExceptKernelException checked
          unless checked.getDiagnostics.unfoldCounter.contains ``of_var_eq_mul_cert do
            throwError "unexpected certificate reduction path for {arg}"

-- An eager argument alone cannot justify a different equality. Unsupported reductions
-- and proofs of other shapes must still go through ordinary eager conversion.
run_meta do
  let env := ((← getEnv).toKernelEnv.enableDiag true).resetDiag
  let check := fun (lhs rhs : Name) (arg : Expr) (valid : Bool) => do
    let type ← mkEq (mkConst lhs) (mkConst rhs)
    let value := mkApp2 (mkConst ``id [0]) type arg
    let decl := Declaration.thmDecl { name := `eager, levelParams := [], type, value }
    unless (env.addDeclCore 0 0 decl none).isOk == valid do
      throwError "unexpected result for {arg} at {type}"
  check ``bigNat ``Bool.false eagerReflBoolTrue false
  check ``bigNat ``Bool.true eagerReflBoolFalse false
  check ``logicalFalse ``Bool.true eagerReflBoolTrue false
  check ``logicalFalse ``Bool.false eagerReflBoolFalse true
  check ``hiddenTransport ``Bool.true eagerReflBoolTrue true
  check ``unknownBool ``Bool.true eagerReflBoolTrue false

-- An unhinted argument can reuse the comparison established by the first decision.
run_meta do
  let env := ((← getEnv).toKernelEnv.enableDiag true).resetDiag
  let eq ← mkEq (← mkDecide (mkConst ``True)) (mkConst ``Bool.true)
  let type := mkApp2 (mkConst ``And) eq eq
  let first := mkApp2 (mkConst ``id [0]) eq reflBoolTrue
  let value := mkApp4 (mkConst ``And.intro) eq eq first reflBoolTrue
  let decl := Declaration.thmDecl { name := `repeated, levelParams := [], type, value }
  let checked ← ofExceptKernelException (env.addDeclCore 0 0 decl none)
  let enabled := (← IO.getEnv "LEAN_KERNEL_NBE").getD "on" == "on"
  if checked.getDiagnostics.unfoldCounter.contains ``Decidable.decide == enabled then
    throwError "expected the kernel to reuse the first successful comparison"

def openCert (_ : Nat) := true
example (n : Nat) : openCert n = true :=
  @id (openCert n = true) (@eagerReduce (true = true) (Eq.refl true))

-- The ring solver shares closed certificate inputs using local let-declarations.
def flagCert (b : Bool) := b
theorem useFlag (b : Bool) (_ : flagCert b = true) : True := trivial

run_meta do
  let env := ((← getEnv).toKernelEnv.enableDiag true).resetDiag
  for nondep in [false, true] do
    for b in [true, false] do
      let body := mkApp2 (mkConst ``useFlag) (mkBVar 0) eagerReflBoolTrue
      let value := Expr.letE `b (mkConst ``Bool) (toExpr b) body nondep
      let decl := Declaration.thmDecl { name := `localCert, levelParams := [], type := mkConst ``True, value }
      let checked := env.addDeclCore 0 0 decl none
      if nondep || !b then
        if checked.isOk then throwError "accepted a hidden or false certificate input"
      else
        let checked ← ofExceptKernelException checked
        unless checked.getDiagnostics.unfoldCounter.contains ``flagCert do
          throwError "unexpected reduction path for a let-bound input"

example : transported = true := by decide +kernel
example : hiddenTransport = true := by decide +kernel
example : "α" = "α" := by decide +kernel
example : "α" ≠ "β" := by decide +kernel
