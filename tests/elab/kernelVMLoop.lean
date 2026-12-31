module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Environment
meta import all Lean.Kernel.VM.Run

/-!
Test direct structural recursion with captured locals, duplicated induction
hypotheses and an open minor premise. Check the same VM with loop specialization disabled.
-/

namespace Lean.Kernel.VM.Core.LoopTests
open Lean Meta Elab Command

opaque hidden : Nat → Nat → Nat

noncomputable def fuel (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 5 (fun i ih => hidden i ih) n

noncomputable def walk (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 7 (fun i _ ih => hidden i ih) xs

noncomputable def duplicate (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun _ x => Nat.add x x) n

noncomputable def openStep (step : Nat → Nat → Nat) (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 1 step n

noncomputable def count (k x n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) x (fun i y => Nat.add i (Nat.add k y)) n

noncomputable def sum (base : Nat) (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) base (fun x _ ih => Nat.add x ih) xs

noncomputable def all (xs : List Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => Bool.and x ih) xs

noncomputable def alternate (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun _ r => Bool.not r) n

noncomputable def shift (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun i f => fun x => f (Nat.add i x)) n

noncomputable def echo (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ x => Nat.succ x) n

def runList (k : List Nat → Nat) (xs : List Nat) := k xs + 1

noncomputable def addList (n : Nat) (xs : List Nat) :=
  runList (List.rec (motive := fun _ => Nat) n (fun a _ r => a + r)) xs

def runNat (k : Nat → Nat) (n : Nat) := k n + k n

noncomputable def twiceTotal (n : Nat) :=
  runNat (Nat.rec (motive := fun _ => Nat) 0 (fun i r => i + r)) n

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(duplicate 5 = 32), LBool.true),
      (← `(duplicate 0 = 0), .false),
      (← `(addList 8 [3,4] = 16), .true),
      (← `(addList 8 [] = 8), .false),
      (← `(twiceTotal 4 = 12), .true),
      (← `(twiceTotal 3 = 12), .false),
      (← `(fuel 0 = 5), .true),
      (← `(fuel 0 = 3), .false),
      (← `(fuel 1 = 5), .undef),
      (← `(walk [] = 7), .true),
      (← `(walk [] = 0), .false),
      (← `(walk [1] = 7), .undef),
      (← `(openStep Nat.add 2 = 2), .true),
      (← `(openStep (fun _ k => Nat.succ k) 6 = 6), .false),
      (← `(count 4 9 0 = 9), .true),
      (← `(count 4 9 4 = 31), .true),
      (← `(sum 3 [2,3,7] = 15), .true),
      (← `(sum 3 [2,3,7] = 16), .false),
      (← `(sum 7 [] = 7), .true),
      (← `(all [true,true] = true), .true),
      (← `(all [true,false,true] = true), .false),
      (← `(alternate 8 = true), .true),
      (← `(alternate 7 = true), .false),
      (← `(shift 4 7 = 13), .true)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"
  let env := (← getEnv).toKernelEnv
  let e := mkApp2 (mkConst ``Nat.beq) (mkApp (mkConst ``duplicate) (mkRawNatLit 40)) (mkRawNatLit (2^40))
  unless evaluate env e 10000 == .true do throwError "induction hypothesis evaluated repeatedly"
  unless evaluate env e 2 == .undef do throwError "ignored execution fuel"
  let size := fun n => ((compile env
    (mkApp2 (mkConst ``Nat.beq) (mkApp (mkConst ``duplicate) (mkRawNatLit n)) (mkRawNatLit 1))
    100).map (fun p => p.val.decls.size))
  unless (size 1).isSome && size 1 == size 50000 do throwError "recursion unrolled by compiler"

-- Lowering the major twice at each level gives exponential work.
set_option maxHeartbeats 1500 in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let mut term := mkRawNatLit 2
  for _ in [:14] do term := mkApp (mkConst ``echo) term
  unless evaluate env (mkApp2 (mkConst ``Nat.beq) term (mkRawNatLit 2)) == .true do
    throwError "failed to compile nested recursion"

-- Nest the recursors in their steps. Each step reads its child twice.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let lam := fun b => mkLambda .anonymous .default nat b
  let add := fun a b => mkApp2 (mkConst ``Nat.add) a b
  let loop := fun n term =>
    let step := lam (lam (add (add (mkBVar 0) (mkBVar 0)) term))
    mkApp4 (mkConst ``Nat.rec [1]) (lam nat) (mkRawNatLit 0) step n
  let n := mkApp (mkConst ``Nat.pred) (mkRawNatLit 2)
  let mut term := mkRawNatLit 1
  for _ in [:12] do term := loop n term
  let start ← IO.getNumHeartbeats
  unless evaluate env (mkApp2 (mkConst ``Nat.beq) term (mkRawNatLit 1)) == .true do
    throwError "failed to compile nested steps"
  let work := (← IO.getNumHeartbeats) - start
  if work > 500000 then throwError "recompiled nested steps ({work} heartbeats)"
  let long := loop (mkRawNatLit 40) term
  unless evaluate env (mkApp2 (mkConst ``Nat.beq) long (mkRawNatLit (2^40-1))) 50000 == .true do
    throwError "nested recursor failed to share the result of a child"

opaque unavailableStep : (Nat → Nat) → Nat → Nat

-- Unselected method-valued steps can contain an opaque application.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let fn := mkForall .anonymous .default nat nat
  let lam := mkLambda .anonymous .default nat
  let recOn := fun n base rhs =>
    let step := lam (mkLambda .anonymous .default fn rhs)
    mkApp4 (mkConst ``Nat.rec [1]) (lam fn) base step n
  let pred := fun n => mkApp (mkConst ``Nat.pred) (mkRawNatLit n)
  let mut rhs := mkApp (mkConst ``unavailableStep) (mkBVar 0)
  for _ in [:11] do rhs := recOn (pred 2) (mkBVar 0) rhs
  for (n,expected) in [(1,LBool.true),(2,.undef)] do
    let x := recOn (pred n) (lam (mkBVar 0)) rhs
    let e := mkApp2 (mkConst ``Nat.beq) (mkApp x (mkRawNatLit 7)) (mkRawNatLit 7)
    let start ← IO.getNumHeartbeats
    let answer := evaluate env e 3000
    let work := (← IO.getNumHeartbeats) - start
    if work > 500000 then throwError "retried failed recursive steps ({work} heartbeats)"
    unless answer == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"got {answer}, expected {expected} for {e}"

opaque unknownNat : Nat

-- Lowering an unsupported arm can discard a nested loop's declarations.
-- A type alias in the conditional can hide its result layout.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let lam := mkLambda .anonymous .default nat
  let add := fun a b => mkApp2 (mkConst ``Nat.add) a b
  let n := mkApp (mkConst ``Nat.pred) (mkRawNatLit 2)
  let ty := mkLet .anonymous nat (mkRawNatLit 0) nat
  let mut term := mkRawNatLit 1
  for _ in [:11] do
    let test := mkApp2 (mkConst ``Nat.beq) (mkBVar 1) (mkRawNatLit 0)
    let side := mkApp4 (mkConst ``cond [1]) ty test (mkRawNatLit 1) (add term (mkConst ``unknownNat))
    let step := lam (lam (add (add (mkBVar 0) (mkBVar 0)) side))
    term := mkApp4 (mkConst ``Nat.rec [1]) (lam nat) (mkRawNatLit 0) step n
  let e := mkApp2 (mkConst ``Nat.beq) term (mkRawNatLit 1)
  let start ← IO.getNumHeartbeats
  let answer := evaluate env e
  let work := (← IO.getNumHeartbeats) - start
  if work > 500000 then throwError "retried discarded recursive steps ({work} heartbeats)"
  unless answer == .true && Spec.evalBool (.kernel env) e 10000 == .true do
    throwError "discarded unsupported arm prevented evaluating a loop"

opaque missingBase : Nat
opaque missingMethod : Nat → Nat
noncomputable def recover (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) missingBase (fun i r => if i == 0 then 42 else r) n
noncomputable def recoverMethod (n : Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat) missingMethod
    (fun i g x => if i == 0 then x else g x) n
noncomputable def change (n : Nat) :=
  Nat.rec (motive := fun _ => Option Nat) none
    (fun i acc => some (i + acc.getD 0)) n
noncomputable def grow (n : Nat) :=
  Nat.rec (motive := fun _ => List Nat) [] (fun i acc => i :: acc) n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term,expected) in [
      (← `(recover 1 == 42),LBool.true), (← `(recover 0 == 42),.undef),
      (← `(recoverMethod 1 77 == 77),.true), (← `(recoverMethod 0 77 == 77),.undef),
      (← `((change 0).isSome),.false), (← `((change 3).getD 9 == 3),.true),
      (← `((grow 0).length == 0),.true), (← `((grow 3).length == 3),.true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let answer := evaluate env e 3000
    unless answer == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"got {answer}, expected {expected} for {e}"

-- Common step bodies must keep repeated and conditional uses of the hypothesis visible.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let lam := mkLambda .anonymous .default nat
  let plus := fun a b => mkApp2 (mkConst ``Nat.add) a b
  let eq := fun a n => mkApp2 (mkConst ``Nat.beq) a (mkRawNatLit n)
  let succ := mkApp (mkConst ``Nat.succ)
  let recN := fun seed step n =>
    mkApp4 (mkConst ``Nat.rec [1]) (lam nat) seed (lam (lam step))
      (mkApp (mkConst ``Nat.pred) (mkRawNatLit (n+1)))
  let mut rhs := mkBVar 0
  let mut yes := mkRawNatLit 1
  for _ in [:8] do
    rhs := succ rhs
    yes := succ yes
  let loop := recN (mkApp (mkConst ``String.utf8ByteSize) (mkBVar 0)) (plus rhs rhs)
  let term := mkLet `s (mkConst ``String) (mkStrLit "x") (plus (loop 1) (loop 10))
  unless evaluate env (eq term (17 * 2^10 + 2)) 2000 == .true do
    throwError "shared step duplicated the induction hypothesis"
  let pick := mkApp4 (mkConst ``cond [1]) nat (eq (mkBVar 1) 0) yes rhs
  let base := recN (mkRawNatLit 0) (succ (mkBVar 0)) 3000
  let term := plus (recN (mkRawNatLit 1) pick 1) (recN base pick 1)
  unless evaluate env (eq term 18) 2000 == .true do
    throwError "shared step forced a skipped induction hypothesis"
  -- Adding an identity crosses the threshold for deferring the arm.
  -- Both forms must share the child on demand and skip it on the other path.
  for k in [9,10] do
    let mut twice := plus (mkBVar 0) (mkBVar 0)
    for _ in [:k] do twice := mkApp2 (mkConst ``id [1]) nat twice
    let step := mkApp4 (mkConst ``cond [1]) nat (eq (mkBVar 1) 1023) (mkRawNatLit 0) twice
    for (n,expected) in [(16,65536),(1024,0)] do
      let e := eq (recN (mkRawNatLit 1) step n) expected
      unless evaluate env e 2000 == .true do
        logError m!"failed to share a conditional recursive call at depth {k}, n = {n}"
  -- A separate computation over the predecessor can still share its subterms.
  let mut dag := mkBVar 1
  for _ in [:14] do dag := plus dag dag
  let term := recN (mkRawNatLit 0) (plus (mkBVar 0) dag) 2
  unless evaluate env (eq term (2^14)) 2000 == .true do
    throwError "duplicated predecessor computation"
  -- A shared subexpression may itself depend on the hypothesis.
  let mut repeated := mkBVar 0
  for _ in [:14] do repeated := plus repeated repeated
  let term := recN (mkRawNatLit 1) repeated 1
  let start ← IO.getNumHeartbeats
  unless evaluate env (eq term (2^14)) 2000 == .true do
    throwError "duplicated shared reads of the induction hypothesis"
  if (← IO.getNumHeartbeats) - start > 100000 then
    throwError "expanded the shared step while counting recursive reads"

inductive Path where
  | a | b | c | d | e | f | g | next (p : Path)

noncomputable def distance (base : Nat) (p : Path) : Nat :=
  Path.rec (motive := fun _ => Nat) base 1 2 3 4 5 6
    (fun _ n => n+1) p

inductive Steps where
  | next (tail : Steps)
  | done (n : Nat)
  | stride (n : Nat) (tail : Steps)

noncomputable def total (p : Steps) : Nat :=
  Steps.rec (motive := fun _ => Nat) (fun _ n => n+1) (fun n => n) (fun k _ n => n+k) p

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term,expected) in [
      (← `(decide (distance 10 (.next (.next .a)) = 12)), LBool.true),
      (← `(decide (total (.stride 7 (.next (.done 6))) = 14)), .true),
      (← `(decide (total (.next (.stride 5 (.done 1))) = 8)), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong result for {e}"

inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)

noncomputable def sumRec (x : Tree) :=
  Tree.rec (motive := fun _ => Nat) id (fun _ _ l r => l + r) x

inductive Ternary where
  | branch (a : Ternary) (bias : Nat) (b c : Ternary)
  | leaf (n : Nat)

noncomputable def sumThree (k : Nat) (x : Ternary) :=
  Ternary.rec (motive := fun _ => Nat) (fun _ n _ _ a b c => a + n + 2*b + 3*c + k) id x

noncomputable def pick (left : Bool) (x : Tree) :=
  Tree.rec (motive := fun _ => Nat) (fun n => if n == 0 then hidden n n else n)
    (fun _ _ l r => if left then l else r) x

noncomputable def skip (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i r => if i == 0 then r else i) n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term,expected) in [
      (← `(decide (sumRec (.node (.leaf 2) (.leaf 3)) = 5)), LBool.true),
      (← `(decide (sumRec (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3)) = 5)), .false),
      (← `(decide (sumThree 3 (.branch (.leaf 1) 7 (.leaf 2) (.leaf 3)) = 24)), .true),
      (← `(decide (pick true (.node (.leaf 4) (.leaf 0)) = 4)), .true),
      (← `(decide (pick false (.node (.leaf 0) (.leaf 3)) = 4)), .false),
      (← `(decide (pick true (.node (.leaf 0) (.leaf 3)) = 4)), .undef),
      (← `(decide (skip 50000 = 49999)), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong expected value for {e}"
    unless evaluate env e 3000 == expected do
      logError m!"wrong result for {e}"

noncomputable def twiceLeft (x : Tree) :=
  Tree.rec (motive := fun _ => Nat) id (fun _ _ l _ => l + l) x

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let t ← `(decide (twiceLeft (.node (.leaf 3) (.node (.leaf 7) (.leaf 8))) = 6))
  let e ← instantiateMVars (← Term.elabTermAndSynthesize t none)
  let some r := compile env e 1024 | throwError "could not compile {e}"
  let profile := Lean.Kernel.VM.run r.val defaultFuel true
  unless profile.answer == .true do throwError "wrong result for {e}"
  let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``Tree.rec)).map (·.1)
  unless calls.foldl (· + ·) 0 == 1 do throwError "expected one child to run once, got {calls}"

opaque unknownFlag : Bool

noncomputable def skipOpaque (n acc : Nat) :=
  Nat.brecOn (motive := fun _ => Nat → Nat) n (fun i h a =>
    match i, h with
    | 0, _ => a
    | 1, _ => hidden a a
    | _+2, h => h.2.1 (a+2)) acc

def emptyLoop : Nat := Id.run do
  let mut acc := 7
  for x in ([] : List Nat) do
    acc := hidden x acc
  return acc

def digits : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, x => if x < 10 then 0 else digits f (x / 10) + 1

noncomputable def tag (xs : List Nat) : List Nat :=
  xs.pmap (P := fun _ => True) (fun n _ => n + 4) (fun _ _ => trivial)

-- Collection operations and loop selection should only affect performance.
-- Always compile from an empty session so the two runs cannot share code.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let generic := Session.empty env {specializeLoops := false}
  for (term,expected) in [
      (← `(decide (digits 5 1234 = 3)), LBool.true),
      (← `(decide (skipOpaque 4 3 = 7)), .true),
      (← `(decide (emptyLoop = 7)), .true),
      (← `(decide ([0,1].any (fun n => if n == 0 then true else unknownFlag) = true)), .true),
      (← `(decide ([0,1].all (fun n => if n == 0 then false else unknownFlag) = true)), .false),
      (← `(decide ([1,2,3].foldl (fun n x => n*10+x) 0 = 123)), .true),
      (← `(decide (([] : List Nat).foldl hidden 7 = 7)), .true),
      (← `(decide (([3,4].map Nat.succ).get ⟨1,by decide⟩ = 5)), .true),
      (← `(decide ((tag [2,3]).get ⟨1,by decide⟩ = 7)), .true),
      (← `(decide ([4,5,7].get ⟨1,by decide⟩ = 5)), .true),
      (← `(decide ([4,5,7][1]? = some 5)), .true),
      (← `(decide (#[4,5,7][3]? = none)), .true),
      (← `(decide ((Array.mk [4,5,7]).getInternal 1 (by decide) = 7)), .false),
      (← `(decide ((Vector.mk #[3,4] rfl : Vector Nat 2).get 1 = 4)), .true)
    ] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let ref := Spec.evalBool (.kernel env) e 30000
    unless ref == expected do throwError "expected {expected}, got {ref} from Spec for {e}"
    for (enabled,s) in [(true, Session.empty env),(false, generic)] do
      let some p := compile env e 4096 s | do
        logError m!"failed to compile {e}, specializeLoops = {enabled}"
        continue
      if (e.find? (·.isConstOf ``digits)).isSome then
        unless p.val.decls.any (fun d => d.op matches .prim _ _ (.division ..)) == enabled do
          throwError "unexpected loop selection for {e}, specializeLoops = {enabled}"
      let answer := (Lean.Kernel.VM.run p.val defaultFuel).answer
      unless answer == ref do logError m!"got {answer}, expected {ref} for {e}, specializeLoops = {enabled}"

-- Disabling a primitive must compile through the ordinary definition.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, key) in [
      (← `(Bool.not false), ``Bool.not),
      (← `(decide ("α" = "β")), ``String.decEq)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let ref := Spec.evalBool (.kernel env) e 30000
    if ref == .undef then throwError "inconclusive specification for {e}"
    for enabled in [true,false] do
      let session := Session.empty env {specializeScalars := enabled}
      let some p := compile env e 10000 session | throwError "failed to compile {e}"
      let used := p.val.decls.any fun d => match d.op with
        | .prim _ n _ => n == key
        | _ => false
      unless used == enabled do logError m!"unexpected primitive selection for {e}, enabled = {enabled}"
      unless (Lean.Kernel.VM.run p.val defaultFuel).answer == ref do logError m!"unexpected result for {e}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [
      (← `(Bool.or true unknownFlag)),
      (← `(Bool.and false unknownFlag)),
      (← `(Bool.beq true false)),
      (← `(decide ([true, false].map Bool.not = [false, true]))),
      (← `(decide ("α" = "α"))),
      (← `(decide ("α" = "a"))),
      (← `(decide ((7 : Fin 11) + 6 = 2))),
      (← `(decide ((250 : UInt8) + 7 = 1))),
      (← `(decide ((7 : Int16) - 9 = -2))),
      (← `(decide (((260 : UInt64).toUInt8).toNat = 4))),
      (← `(decide ((37#8 ^^^ 12#8) = 41#8))),
      (← `(decide (10#8 = 11#8))),
      (← `(decide ((-7 : Int) + 3 = -4))),
      (← `(decide ((5 : Int) < -1))),
      (← `(decide (Nat.testBit 37 2 = true))),
      (← `(decide ((([3#8].map UInt8.ofBitVec ++ [0]).headD 0).toNat = 3)))
    ] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let ref := Spec.evalBool (.kernel env) e 30000
    if ref == .undef then throwError "inconclusive specification for {e}"
    for loops in [true,false] do
      let session := Session.empty env {specializeLoops := loops, specializeScalars := false}
      let answer := (session.eval e).1
      unless answer == ref do logError m!"got {answer}, expected {ref} for {e}, specializeLoops = {loops}"

end Lean.Kernel.VM.Core.LoopTests
