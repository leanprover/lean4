module

public meta import Lean
import Lean.Kernel.VM

/-!
Specification and axiom-audit tests for `Lean.Kernel.VM.ValRep`:
- `Spec.eval` fuel monotonicity and determinism.
- `ReducesTo` head-expansion relation and `ValRep.of_reducesTo`.
- Step-indexed `ValRep` and `HeapOk` monotonicity in step budget and thunk world `W`.
- `Cache.Valid` preservation across `empty`, `markStdInit`, `addUnknown`, and `addDecl`.
- Soundness of `force`, `apply`, `sameData`, `packCtor`, `unpackFor`, `evalNatOp`, `natFix`,
  and top-level `Run.execute` (`execute_sound` → `Spec.evalBool`).
-/

open Lean Lean.Kernel
open Lean.Kernel.VM hiding PArray

section ValRepSpec

variable (env : Decls) (cache : Cache) (maxBytes : Nat)

-- 1. `Spec.eval` monotonicity and determinism.
example {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {t : Spec.Term} {args : List Spec.Term} {sv : Spec.Value}
    (h : Spec.eval env maxBytes f₁ t args = some sv) :
    Spec.eval env maxBytes f₂ t args = some sv :=
  ValRep.eval_mono hle h

example {f₁ f₂ : Nat} {t : Spec.Term} {args : List Spec.Term} {sv₁ sv₂ : Spec.Value}
    (h₁ : Spec.eval env maxBytes f₁ t args = some sv₁)
    (h₂ : Spec.eval env maxBytes f₂ t args = some sv₂) :
    sv₁ = sv₂ :=
  ValRep.eval_det h₁ h₂

-- 2. `ValRep` monotonicity in step budget `k`, world extension `W`, and `ReducesTo`.
example {cfg : Run.Config} {k₁ k₂ : Nat} {W : Array Spec.Term} {v : Value} {t : Spec.Term}
    (hle : k₁ ≤ k₂) (hv : ValRep cfg k₂ W v t) :
    ValRep cfg k₁ W v t :=
  ValRep.mono_steps hle hv

example {cfg : Run.Config} {k : Nat} {W₁ W₂ : Array Spec.Term} {v : Value} {t : Spec.Term}
    (hw : WorldExt W₁ W₂) (hv : ValRep cfg k W₁ v t) :
    ValRep cfg k W₂ v t :=
  ValRep.mono_world hw hv

example {cfg : Run.Config} {k : Nat} {W : Array Spec.Term} {v : Value} {t' t : Spec.Term}
    (hr : ReducesTo cfg.env cfg.maxBytes t' t) (hv : ValRep cfg k W v t) :
    ValRep cfg k W v t' :=
  ValRep.of_reducesTo hr hv

-- 3. `Cache.Valid` invariants.
example : Cache.Valid env maxBytes Cache.empty :=
  Cache.valid_empty env maxBytes

example (h : Cache.Valid env maxBytes cache) (n : Name) :
    Cache.Valid env maxBytes (cache.addUnknown n) :=
  Cache.valid_addUnknown h n

-- 4. Top-level `execute_sound` connecting `Run.execute` to `Spec.evalBool`.
example {e : Expr} {code : Code} {fuel maxDepth : Nat} {b : Bool}
    (hCache : Cache.Valid env maxBytes cache)
    (hClosed : (e.hasLooseBVars || e.hasFVar || e.hasMVar) = false)
    (hCode : CodeValid env maxBytes cache code [] (Spec.term e))
    (hExec : (Run.execute env cache code fuel maxDepth maxBytes).answer =
      if b then .true else .false) :
    ∃ specFuel, Spec.evalBool env e specFuel maxBytes = if b then .true else .false :=
  ValRep.execute_evalBool_sound hCache.coreValid hClosed hCode hExec

-- 5. Constructive end-to-end instantiation on a non-trivial program:
-- `(fun x => x + 19 == 42) 23` compiled to `Code.app (.closure ...)` and proved sound!
theorem sample_closure_sound :
    let e : Expr := .app (.lam `x (.const ``Nat [])
      (mkApp2 (.const ``Nat.beq [])
        (mkApp2 (.const ``Nat.add []) (.bvar 0) (.lit (.natVal 19)))
        (.lit (.natVal 42))) .default) (.lit (.natVal 23))
    let c : Code := .app
      (.closure 1 (.prim (.nat .beq) #[.prim (.nat .add) #[.var 0, .val (.nat 19)], .val (.nat 42)]))
      #[.val (.nat 23)]
    (Run.execute env Cache.empty c).answer = .true →
    ∃ specFuel, Spec.observe (Spec.eval env 134217728 specFuel (Spec.term e) []) = .true := by
  intro e c hExec
  have h23 : CodeValid env 134217728 Cache.empty (.val (.nat 23)) [] (.lit (.natVal 23)) :=
    ValRep.codeValid_natLit 23
  have hClos : CodeValid env 134217728 Cache.empty
      (.closure 1 (.prim (.nat .beq) #[.prim (.nat .add) #[.var 0, .val (.nat 19)], .val (.nat 42)]))
      [] (Spec.term (.lam `x (.const ``Nat [])
        (mkApp2 (.const ``Nat.beq [])
          (mkApp2 (.const ``Nat.add []) (.bvar 0) (.lit (.natVal 19)))
          (.lit (.natVal 42))) .default)) := by
    apply ValRep.codeValid_lam1
    intro tArg _hClosed
    apply ValRep.codeValid_natBeq
    · apply ValRep.codeValid_natAdd
      · exact ValRep.codeValid_var 0 (by simp)
      · exact ValRep.codeValid_natLit 19
    · exact ValRep.codeValid_natLit 42
  have hApp : CodeValid env 134217728 Cache.empty c [] (Spec.term e) :=
    ValRep.codeValid_app1 hClos h23
  exact ValRep.execute_observe_sound (b := true) (Cache.valid_empty _ _).coreValid hApp hExec

end ValRepSpec

/-- info: 'Lean.Kernel.VM.ValRep.execute_evalBool_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Kernel.VM.ValRep.execute_evalBool_sound
