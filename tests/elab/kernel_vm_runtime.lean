module

public meta import Lean
import Lean.Kernel.VM

/-!
Unit tests for the Commit 2 decision VM runtime foundation:
- Total 32-way persistent `PArray` operations, non-linear aliasing, multi-level trie boundaries,
  and static `toList` specification theorems.
- Persistent `Cache` declaration and negative `.unknown` lookups.
- Eager bytecode execution (`Run`), partial/over-application of `Value.fn`, call-by-need
  `State.heap` thunk memoization, lazy `PProd.mk` fields, scalar/array packing & unpacking,
  `Eq.rec` structural comparison (`Compare`), `.stuck` propagation in unused fields, and
  tail-call depth decoupling.
-/

open Lean Lean.Kernel
open Lean.Kernel.VM hiding PArray

-- Static check that all core `VM.PArray` specification theorems exist and use only standard axioms.
section PArraySpec
variable {α : Type} (a : VM.PArray α) (x v : α) (i : Nat) (xs : Array α)

example : (VM.PArray.empty : VM.PArray α).WF := VM.PArray.wf_empty
example : a.WF → (a.push x).WF := VM.PArray.wf_push
example : a.WF → a.pop.WF := VM.PArray.wf_pop
example : a.WF → (a.set i v).WF := VM.PArray.wf_set
example : (VM.PArray.ofArray xs).WF := VM.PArray.wf_ofArray xs
example : a.WF → a.size = a.toList.length := VM.PArray.size_eq
example : a.WF → a.get? i = a.toList[i]? := VM.PArray.get?_eq
example : a.WF → (a.push x).toList = a.toList ++ [x] := VM.PArray.toList_push
example : a.WF → a.pop.toList = a.toList.dropLast := VM.PArray.toList_pop
example : a.WF → (a.set i v).toList = a.toList.set i v := VM.PArray.toList_set
example : (VM.PArray.ofArray xs).toList = xs.toList := VM.PArray.toList_ofArray xs
end PArraySpec

/-- info: 'Lean.Kernel.VM.PArray.get?_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Kernel.VM.PArray.get?_eq

private meta def assertEq [BEq α] [ToString α] (label : String) (got expected : α) : MetaM Unit := do
  unless got == expected do
    throwError "{label}: got {got}, expected {expected}"

run_meta do
  -- 1. PArray boundary & persistence tests across depth 0, 1, 2 (0 .. 1100 and 32800 elements).
  for n in [0, 1, 31, 32, 33, 63, 64, 65, 1023, 1024, 1025, 1100] do
    let raw := Array.range n
    let pa := VM.PArray.ofArray raw
    assertEq s!"ofArray size {n}" pa.size n
    for idx in [0, n / 3, n / 2, n - 1, n] do
      assertEq s!"ofArray get? {n}[{idx}]" (pa.get? idx) raw[idx]?
    if n > 0 then
      let mid := n / 2
      let forked1 := pa.set mid 999999
      let forked2 := pa.set mid 777777
      let popped := pa.pop
      assertEq s!"orig untouched {n}" (pa.get? mid) (some mid)
      assertEq s!"fork1 {n}" (forked1.get? mid) (some 999999)
      assertEq s!"fork2 {n}" (forked2.get? mid) (some 777777)
      assertEq s!"popped size {n}" popped.size (n - 1)
      assertEq s!"popped last {n}" (popped.get? (n - 1)) none
      if n > 1 then
        assertEq s!"popped prev {n}" (popped.get? (n - 2)) (some (n - 2))

  -- Push/pop roundtrip across 32^2 + 70 = 1094 elements (exercises depth 0 -> 1 -> 2 -> 1 -> 0).
  let mut acc : VM.PArray Nat := .empty
  for i in [0:1094] do
    acc := acc.push (i * 3)
  assertEq "push 1094 size" acc.size 1094
  assertEq "push 1094 [0]" (acc.get? 0) (some 0)
  assertEq "push 1094 [32]" (acc.get? 32) (some 96)
  assertEq "push 1094 [1024]" (acc.get? 1024) (some 3072)
  assertEq "push 1094 [1093]" (acc.get? 1093) (some (1093 * 3))
  for rem in [0:1094] do
    let k := 1093 - rem
    assertEq s!"pop check [{k}]" (acc.get? k) (some (k * 3))
    acc := acc.pop
  assertEq "popped empty size" acc.size 0
  assertEq "popped empty [0]" (acc.get? 0) none

  -- Depth-3 boundary spot check (32,770 > 32^2 = 1024).
  let big := VM.PArray.ofArray (Array.range 32770)
  assertEq "big size" big.size 32770
  assertEq "big [0]" (big.get? 0) (some 0)
  assertEq "big [1024]" (big.get? 1024) (some 1024)
  assertEq "big [32767]" (big.get? 32767) (some 32767)
  assertEq "big [32768]" (big.get? 32768) (some 32768)
  assertEq "big [32769]" (big.get? 32769) (some 32769)

  -- 2. Cache persistence test.
  let c0 : Cache := {}
  let (id0, c1) := c0.addDecl `foo { arity := 1, code := .var 0 }
  let c2 := c1.addUnknown `badAxiom
  assertEq "cache decl id" id0 0
  assertEq "c0 untouched" (c0.findEntry? `foo).isSome false
  assertEq "c2 hit foo" (c2.getDecl? id0).isSome true
  assertEq "c2 hit unknown" (c2.findEntry? `badAxiom == some .unknown) true

  let env := (← getEnv).toKernelEnv
  let trueVal : Value := .ctor ``Bool.true 1 #[]
  let falseVal : Value := .ctor ``Bool.false 0 #[]

  -- 2b. Standard `Init` detector and non-standard environment bailout.
  assertEq "stdInit detected" (Compare.checkStdInit (.kernel env)) true
  let some c0 := Run.ensureStdInit (.kernel env) c0
    | throwError "expected standard Init environment"
  assertEq "stdInit cached on Cache" c0.stdInit true
  let emptyDecls : Decls := .custom (fun _ => none) 0 0
  let rNonStd := Run.execute emptyDecls {} (.val trueVal)
  assertEq "non-standard Init -> undef" rNonStd.answer .undef
  assertEq "non-standard Init reason" rNonStd.reason `nonStdInit

  -- 3. Partial application, currying, and over-application of unified `Value.fn`.
  -- `fun x y z => (x + y) == z` applied in stages: `(f 10) 20 30`.
  let addEq : Code :=
    .closure 3
      (.prim (.nat .beq) #[.prim (.nat .add) #[.var 0, .var 1], .var 2])
  let progPap : Code :=
    .letE (.app addEq #[.val (.nat 10)])
      (.app (.var 0) #[.val (.nat 20), .val (.nat 30)])
  let rPap := Run.execute (.kernel env) c0 progPap
  assertEq "partial application" rPap.answer .true

  -- 4. Memoized thunk in `State.heap` & lazy `PProd.mk` fields (`lazyMask = 3`).
  -- Field 0 of `PProd.mk` computes `7 + 8` (consumes ticks via closure call); field 1 is `.stuck`.
  -- Reading `.1` twice forces field 0 once, memoizes it, and never forces field 1!
  let compute15 : Code :=
    .app (.closure 1 (.prim (.nat .add) #[.var 0, .val (.nat 8)])) #[.val (.nat 7)]
  let lazyPair : Code :=
    .ctor ``PProd.mk 0 3 #[compute15, .app (.closure 1 (.stuck `boom)) #[.val (.nat 0)]]
  let useTwice : Code :=
    .letE lazyPair
      (.prim (.nat .beq) #[
        .prim (.nat .add) #[.proj ``PProd 0 (.var 0), .proj ``PProd 0 (.var 0)],
        .val (.nat 30)])
  let rLazy := Run.execute (.kernel env) c0 useTwice (fuel := 100)
  assertEq "lazy PProd + thunk memoization" rLazy.answer .true
  -- Only 2 ticks ran (1 thunk force + 1 closure call; second read hits memoized `.val`, and `boom` never runs).
  assertEq "memoized step count" rLazy.stepsUsed 2

  -- 5. Dead `.stuck` inside strict tuple `(true, stuck).1` propagates without failing.
  let deadTuple : Code :=
    .proj ``Prod 0 (.ctor ``Prod.mk 0 0 #[.val trueVal, .stuck `deadProof])
  assertEq "dead stuck field ignored" (Run.execute (.kernel env) c0 deadTuple).answer .true
  -- Demanding `.stuck` directly yields `.undef` with the recorded reason.
  let liveStuck : Code :=
    .proj ``Prod 1 (.ctor ``Prod.mk 0 0 #[.val trueVal, .stuck `demandedProof])
  let rStuck := Run.execute (.kernel env) c0 liveStuck
  assertEq "demanded stuck -> undef" rStuck.answer .undef
  assertEq "demanded stuck reason" rStuck.reason `demandedProof

  -- 6. Scalar & Array/Vector packing, unpacking, and `Eq.rec` (`Compare`).
  -- Build `UInt8` via `Fin.mk` -> `BitVec.ofFin` -> `UInt8.ofBitVec`, project back, and compare via `Eq.rec`.
  let mkU8 (n : Nat) : Code :=
    .ctor ``UInt8.ofBitVec 0 0 #[
      .ctor ``BitVec.ofFin 0 0 #[
        .ctor ``Fin.mk 0 0 #[.val (.nat n), .erased]]]
  -- Unpack `UInt8` via `.cases` and `.proj` down to `Nat`.
  let projU8 : Code :=
    .prim (.nat .beq) #[
      .proj ``Fin 0 (.proj ``BitVec 0 (.proj ``UInt8 0 (mkU8 42))),
      .val (.nat 42)]
  assertEq "UInt8 pack/proj roundtrip" (Run.execute (.kernel env) c0 projU8).answer .true

  -- `Eq.rec` comparing two `Fin.mk 42 .erased` values succeeds (trailing proof field skipped).
  let eqRecFinOk : Code :=
    .prim (.eqRec false) #[
      .erased,
      .ctor ``Fin.mk 0 0 #[.val (.nat 42), .erased],
      .erased,
      .val trueVal,
      .ctor ``Fin.mk 0 0 #[.val (.nat 42), .erased],
      .erased]
  assertEq "Eq.rec on Fin skips proof field" (Run.execute (.kernel env) c0 eqRecFinOk).answer .true

  -- `Eq.rec` comparing distinct `Fin.mk 42` vs `Fin.mk 43` returns `.undef` (never a bogus Bool).
  let eqRecFinBad : Code :=
    .prim (.eqRec false) #[
      .erased,
      .ctor ``Fin.mk 0 0 #[.val (.nat 42), .erased],
      .erased,
      .val trueVal,
      .ctor ``Fin.mk 0 0 #[.val (.nat 43), .erased],
      .erased]
  assertEq "Eq.rec mismatch -> undef" (Run.execute (.kernel env) c0 eqRecFinBad).answer .undef

  -- `Eq.rec` on `Prod Bool Prop` with `.erased` in polymorphic data field returns `.undef` safely.
  let eqRecErasedData : Code :=
    .prim (.eqRec false) #[
      .erased,
      .ctor ``Prod.mk 0 0 #[.val trueVal, .erased],
      .erased,
      .val trueVal,
      .ctor ``Prod.mk 0 0 #[.val trueVal, .erased],
      .erased]
  assertEq "Eq.rec erased data field -> undef" (Run.execute (.kernel env) c0 eqRecErasedData).answer .undef

  -- `Code.array` + `Array.casesOn` unpack to `List` + `Vector.mk` zero-copy pack.
  let vecCode : Code :=
    .ctor ``Vector.mk 0 0 #[.array false #[.val (.nat 10), .val (.nat 20)], .erased]
  let vecEq : Code :=
    .prim (.eqRec false) #[.erased, vecCode, .erased, .val trueVal, vecCode, .erased]
  assertEq "Code.array + Vector.mk + Eq.rec" (Run.execute (.kernel env) c0 vecEq).answer .true

  -- 7. Tail-call depth decoupling: 5,000 tail-recursive iterations succeed with `maxDepth := 32`.
  -- `loop n acc = match n with | 0 => acc == 5000 | n' + 1 => loop n' (acc + 1)`
  let loopBody : Code :=
    .cases ``Nat (.var 0) #[
      (``Nat.zero, 0, .prim (.nat .beq) #[.var 1, .val (.nat 5000)]),
      (``Nat.succ, 1, .call 0 #[.var 2, .prim (.nat .add) #[.var 1, .val (.nat 1)]])]
  let (_, cLoop) := ({} : Cache).addDecl `tailLoop { arity := 2, code := loopBody }
  let rLoop := Run.execute (.kernel env) cLoop (.call 0 #[.val (.nat 5000), .val (.nat 0)])
    (fuel := 20000) (maxDepth := 32)
  assertEq "tail-recursive 5000 steps in maxDepth=32" rLoop.answer .true

  -- 8. `WellFounded.Nat.fix` (`PrimOp.natFix`): sum 1..100 = 5050 in `maxDepth := 32`.
  -- `x` is `(n, acc)` as `Prod.mk n acc`; measure is `x.1`; step unpacks `(n, acc)` and recurses on `(n-1, acc+n)`.
  let measureFn : Code := .closure 1 (.proj ``Prod 0 (.var 0))
  let stepFn : Code :=
    .closure 2 -- var 0 = x, var 1 = recFn
      (.letE (.proj ``Prod 0 (.var 0)) -- var 2 = n
        (.letE (.proj ``Prod 1 (.var 0)) -- var 3 = acc
          (.cases ``Nat (.var 2) #[
            (``Nat.zero, 0, .prim (.nat .beq) #[.var 3, .val (.nat 5050)]),
            (``Nat.succ, 1, -- var 4 = n'
              .app (.var 1) #[
                .ctor ``Prod.mk 0 0 #[.var 4, .prim (.nat .add) #[.var 3, .var 2]],
                .erased])])))
  let fixCall : Code :=
    .prim .natFix #[measureFn, stepFn, .ctor ``Prod.mk 0 0 #[.val (.nat 100), .val (.nat 0)]]
  let rFix := Run.execute (.kernel env) c0 fixCall (fuel := 5000) (maxDepth := 32)
  assertEq "WellFounded.Nat.fix 100 steps in maxDepth=32" rFix.answer .true
  let _ := falseVal
