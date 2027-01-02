module

public meta import Lean
import Lean.Kernel.VM

/-!
End-to-end compiler, recursor, caching, and soundness tests for `Lean.Kernel.VM.Compiler`:
- All 6 decisions from the downstream AST/TreeMap/mutual-recursion reproducer
  (`directLookup`, `nestedLookup`, `directKeys`, `nestedKeys`, `mapped`, `mutualCopy`).
- Indexed inductive families with `brecOn`, higher-order constructor/primitive partial
  application, `Quot.mk` / `Quot.lift`, `Eq.rec` / `cast`, `Std.Legacy.Range` (`WellFounded.Nat.fix`),
  and η-structure theorems (`And`).
- Monotonic `Cache` reuse, negative `.unknown` caching without cache invalidation, and
  dead-branch `opaque` resilience.
- Static verification of `evaluate_cache_valid`, `evaluate_sound`, and `#print axioms`.
-/

open Lean Lean.Kernel
open Lean.Kernel.VM hiding PArray

-- 1. Downstream reproducer: nested inductives, `TreeMap` over nested payloads, and mutual recursion.
inductive Direct where
  | scalar
  | fn (arg : Direct)

inductive Nested where
  | scalar
  | fn (args : List Nested)

def direct : Std.TreeMap Nat Direct := (∅ : Std.TreeMap Nat Direct).insert 0 .scalar

def nested : Std.TreeMap Nat Nested := (∅ : Std.TreeMap Nat Nested).insert 0 .scalar

def keys {α : Type} (table : Std.TreeMap Nat α) : List Nat :=
  [(0, table)].flatMap fun (_, m) => m.toList.flatMap fun (k, _) => [k]

def directLookup := direct.contains 0

def nestedLookup := nested.contains 0

def directKeys := keys direct == [0]

def nestedKeys := keys nested == [0]

mutual
def copy : Nested → Nested
  | .scalar => .scalar
  | .fn ts => .fn (copyList ts)

def copyList : List Nested → List Nested
  | [] => []
  | t :: ts => copy t :: copyList ts
end

def mapped := !([Nested.scalar].map copy).isEmpty

def mutualCopy := !(copyList [.scalar]).isEmpty

-- Deeply nested tree exercise for `copy` / `copyList` and unapplied constructor `Nested.fn`.
mutual
def countScalars : Nested → Nat
  | .scalar => 1
  | .fn ts => countList ts

def countList : List Nested → Nat
  | [] => 0
  | x :: xs => countScalars x + countList xs
end

def deepNested : Bool :=
  let t : Nested := .fn [.scalar, .fn [.scalar, .scalar], .fn []]
  let wrapped := [ [Nested.scalar], [] ].map Nested.fn
  countScalars (copy t) == 3 && countList wrapped == 1

-- 2. Indexed inductive family (`IVec α n`) with `brecOn` recursion.
inductive IVec (α : Type) : Nat → Type where
  | nil : IVec α 0
  | cons : {n : Nat} → α → IVec α n → IVec α (n + 1)

def ivecSum : {n : Nat} → IVec Nat n → Nat
  | 0, .nil => 0
  | _ + 1, .cons x xs => x + ivecSum xs

def indexedVecCheck : Bool :=
  ivecSum (.cons 10 (.cons 20 (.cons 12 .nil))) == 42

-- 3. Quotient computation (`Quot.mk` + `Quot.lift`), `cast` / `Eq.rec`, η-structure theorem, and `WellFounded.Nat.fix`.
def mod2Rel (a b : Nat) : Prop := a % 2 = b % 2

def quotCheck : Bool :=
  let q := Quot.mk mod2Rel 17
  Quot.lift (fun n => n % 2 == 1) (by intro a b h; simp [mod2Rel] at h; simp [h]) q

theorem sampleConjThm : True ∧ (1 + 1 = 2) := ⟨trivial, rfl⟩

def etaTheoremCheck : Bool :=
  match sampleConjThm with
  | ⟨_, _⟩ => true

structure MonoPair where
  fst : Nat
  snd : Bool

theorem monoTypeEq : MonoPair = MonoPair := rfl
theorem arrowTypeEq : (Nat → Bool) = (Nat → Bool) := rfl

def castCheck : Bool :=
  let p : MonoPair := cast monoTypeEq ⟨7, true⟩
  let f : Nat → Bool := cast arrowTypeEq (fun n => n == 7)
  p.fst == 7 && p.snd && f 7

def wfNatFixSum (n : Nat) : Nat :=
  WellFounded.Nat.fix (fun k : Nat => k)
    (fun k ih =>
      match k with
      | 0 => 0
      | m + 1 => (m + 1) + ih m (Nat.lt_succ_self m))
    n

def wfNatFixCheck : Bool :=
  wfNatFixSum 25 == 325

-- 4. Opaque fallback & dead-branch resilience.
opaque mysteryBool : Bool

def deadOpaqueBranch (x : Nat) : Bool :=
  if x < 10 then x + 5 == 8 else mysteryBool

private meta def assertEq [BEq α] [ToString α] (label : String) (got expected : α) : MetaM Unit := do
  unless got == expected do
    throwError "{label}: got {got}, expected {expected}"

run_meta do
  let env : Decls := .kernel (← getEnv).toKernelEnv
  let mut cache : Cache := Cache.empty

  -- Helper evaluating a closed `Bool` expression and threading `cache`.
  let evalBoolExpr (e : Expr) (c : Cache) : Run.RunResult × Cache :=
    Lean.Kernel.VM.evaluate env c e

  -- All 6 downstream reproducer decisions (`decide (x = true)` AND direct `Bool` evaluation).
  for name in [``directLookup, ``nestedLookup, ``directKeys, ``nestedKeys, ``mapped, ``mutualCopy] do
    let decExpr ← Meta.mkDecide (← Meta.mkEq (mkConst name) (mkConst ``true))
    let (resDec, c1) := evalBoolExpr decExpr cache
    cache := c1
    assertEq s!"{name} (decide)" resDec.answer .true
    let (resRaw, c2) := evalBoolExpr (mkConst name) cache
    cache := c2
    assertEq s!"{name} (raw)" resRaw.answer .true

  let declCountAfter6 := cache.decls.size
  unless declCountAfter6 > 0 do
    throwError "expected compiled declarations in cache"

  -- Re-evaluating hits the warm cache without adding duplicate declarations.
  for name in [``nestedLookup, ``nestedKeys, ``mutualCopy] do
    let (res, c') := evalBoolExpr (mkConst name) cache
    cache := c'
    assertEq s!"{name} (warm)" res.answer .true
  assertEq "warm cache size unchanged" cache.decls.size declCountAfter6

  -- False decisions evaluate to `.false`.
  let falseChecks : List (String × Expr) := [
    ("direct.contains 99", mkApp2 (mkConst ``Bool.beq) (mkConst ``directLookup) (mkConst ``false)),
    ("empty copyList check", mkApp (mkConst ``Bool.not) (mkConst ``mutualCopy))
  ]
  for (lbl, expr) in falseChecks do
    let (res, c') := evalBoolExpr expr cache
    cache := c'
    assertEq lbl res.answer .false

  -- Additional coverage checks.
  for name in [``deepNested, ``indexedVecCheck, ``quotCheck, ``etaTheoremCheck, ``castCheck, ``wfNatFixCheck] do
    let (res, c') := evalBoolExpr (mkConst name) cache
    cache := c'
    assertEq s!"{name}" res.answer .true

  -- Live branch succeeds even when untaken branch references `opaque mysteryBool`.
  let liveCall := mkApp (mkConst ``deadOpaqueBranch) (mkNatLit 3)
  let (resLive, cLive) := evalBoolExpr liveCall cache
  cache := cLive
  assertEq "dead opaque branch ignored" resLive.answer .true

  -- Demanding `opaque mysteryBool` returns `.undef`, caches `.unknown`, and preserves `cache.decls`.
  let preDecls := cache.decls.size
  let (resOpq, cOpq) := evalBoolExpr (mkConst ``mysteryBool) cache
  cache := cOpq
  assertEq "opaque -> undef" resOpq.answer .undef
  assertEq "opaque negatively cached" (cache.findEntry? ``mysteryBool == some .unknown) true
  assertEq "cache decls preserved across undef" cache.decls.size preDecls

-- 5. Static verification of `evaluate_cache_valid`, `evaluate_sound`, and standard-only axioms.
section SoundnessCheck
variable (env : Decls) (cache : Cache) (e : Expr) (fuel maxDepth maxBytes : Nat) (b : Bool)

example (hc : Cache.Valid env maxBytes cache) :
    Cache.Valid env maxBytes (Lean.Kernel.VM.evaluate env cache e fuel maxDepth maxBytes).2 :=
  Lean.Kernel.VM.evaluate_cache_valid hc

example (hc : Cache.Valid env maxBytes cache)
    (he : (Lean.Kernel.VM.evaluate env cache e fuel maxDepth maxBytes).1.answer =
      if b then .true else .false) :
    ∃ specFuel, Spec.evalBool env e specFuel maxBytes = if b then .true else .false :=
  Lean.Kernel.VM.evaluate_sound hc he
end SoundnessCheck

/-- info: 'Lean.Kernel.VM.evaluate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Kernel.VM.evaluate_sound
