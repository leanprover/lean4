module
meta import Lean
meta import all Lean.Kernel.VM.Spec
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Accumulator
meta import all Lean.Kernel.VM.Refinement.BRec
meta import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
meta import all Lean.Kernel.VM.Refinement
meta import all Lean.Kernel.VM.Symbolic
meta import all Lean.Kernel.VM.Core.AccumulatorMethod
meta import all Lean.Kernel.VM.Core.AccumulatorSource
meta import all Lean.Kernel.VM.Core.HistoryProofs
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Signature
meta import all Lean.Kernel.VM.Core.Initial
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.Refinement.Nat

/-! Test structural recursion with a changing accumulator, including the arraySteps benchmark. -/

namespace Lean.Kernel.VM.Core.AccumulatorTests
open Lean Meta Elab Command

run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let unit := mkConst ``Unit
  let proof := mkApp3 (mkConst ``Eq [.succ .zero]) nat (mkBVar 1) (mkBVar 1)
  let pair := fun dom => mkLambda `i .default nat (mkForall `x .default unit (mkForall `h .default dom nat))
  let args := [mkBVar 1, mkBVar 0]
  unless Accumulator.directMask env (pair proof) args == some 1 do
    throwError "expected direct arguments for a dependent proof"
  unless (Accumulator.directMask env (pair proof) args.tail).isNone do
    throwError "missing closure for partial application"
  unless (Accumulator.directMask env (pair (mkApp (mkConst ``Fin) (mkBVar 1))) args).isNone do
    throwError "missing closure for a dependent data argument"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let checks : Accumulator.Checks env Refinement.BRec.list := {}
  let mut rules : Accumulator.Rules env := {}
  for name in [`List.forIn'.loop._f, `List.zipIdx._f, `List.zipWith._f] do
    let some (.defnInfo d) := env.find? name | throwError "missing loop method {name}"
    let nil := checks.withRules (mkConst name) rules true
    unless nil.size == rules.size + 1 do throwError "expected only {name}'s empty arm"
    let next := checks.withRules (mkConst name) nil
    let target := d.value.getLambdaBody
    for ctor in [``List.nil,``List.cons] do
      let some m := next[mixHash target.hash ctor.hash]? | throwError "missing {name} case for {ctor}"
      unless m.ctor == ctor && m.target == target do throwError "incorrect minor for {name}"
    rules := next
  let count := rules.size
  for f in [mkBVar 2, mkConst ``List.reverse, mkConst `List.forIn'.loop._f] do
    unless (checks.withRules f rules).size == count do throwError "unexpected extra minor"

run_cmd do
  let env := (← getEnv).toKernelEnv
  for scheme in [Refinement.BRec.natural, Refinement.BRec.list] do
    let checks : Accumulator.Checks env scheme := {}
    for size in [1, 2, 3, 2, 1] do
      let expected := Refinement.BRec.Accumulator.check (context env) size scheme
      unless expected.isSome && (checks.get size).map Subtype.val == expected.map Subtype.val do
        throwError "incorrect recursive rule for {size} accumulators"


run_cmd do
  let env := (← getEnv).toKernelEnv
  let narrow := Refinement.FieldTypes.cons .nat .nil
  let wider := Refinement.FieldTypes.cons .int .nil
  let next : Lower env := fun Γ e ds =>
    let x := blockedCall Γ e {ds with inputs := .collect 1 wider} .bool
    some ⟨x.decls,x.code,x.result,x.grows,x.sound⟩
  let result := Accumulator.update next [] narrow .nat (mkBVar 0)
    { DeclBuffer.empty with inputs := .collect 1 narrow } .nat
  let some (.inl retry) := result |
    throwError "expected new input layouts before joining incompatible return types"
  unless retry.decls.size > 0 && retry.fields == wider do
    throwError "lost the declarations compiled before widening the inputs"

  let widen : Lower env := fun Γ e ds => do
    if Γ.head? matches some (.below (.more _ (.data .nat)) _) then
      guard (ds.size > 0)
    return blockedCall Γ e ds .nat
  let ds := { DeclBuffer.empty (env := env) with layouts.loopRetries := 1 }
  let some (.inr checked) := Accumulator.update widen [] narrow .nat (mkBVar 0) ds .bottom |
    throwError "lost the declarations compiled before widening"
  let exhausted := checked.step.decls
  unless exhausted.layouts.loopRetries == 0 do throwError "widening did not spend the budget"
  unless (Accumulator.update widen [] narrow .nat (mkBVar 0) exhausted .bottom).isNone do
    throwError "ignored the shared widening budget"
  unless (Accumulator.update widen [] narrow .nat (mkBVar 0) exhausted .nat).isSome do
    throwError "a stable step needs no retries"

  -- No finite layout contains every nesting depth.
  let grow : Lower env := fun Γ e ds => do
    let .below (.more _ (.data t)) _ :: _ := Γ | none
    return blockedCall Γ e ds (.record `node 1 (.cons (.list t) .nil))
  let seed := Refinement.ScalarType.record `leaf 0 .nil
  unless (Accumulator.update grow [] narrow .nat (mkBVar 0) .empty seed).isNone do
    throwError "accepted an unstable recursive result"

-- An alias may use the history before applying the changing argument.
def before {α : Sort u} (p : PProd (Nat → Nat) (PProd (Nat → Nat) α)) (a : Nat) := p.2.1 (a+2)

noncomputable def skipFn (n a : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat) n (fun i h a =>
    match i, h with
    | 0, _ => a
    | 1, _ => 10
    | _+2, h => before h a) a

noncomputable def letFn (n a : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat) n (fun i h a =>
    match i, h with
    | 0, _ => a
    | 1, _ => 10
    | _+2, h => let t := h.2; t.1 (a+2)) a

noncomputable def skipFList (xs : List Nat) (a : Nat) : Nat :=
  List.brecOn (motive := fun _ => Nat → Nat) xs (fun ys h a =>
    match ys, h with
    | [], _ => a
    | [_], _ => 10
    | x :: _ :: _, h => if x == 0 then a else before h a) a

-- Supply just one of the two arguments expected by the recursive result.
noncomputable def addLater (n a : Nat) : Nat → Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat → Nat) n (fun i h a b =>
    match i, h with
    | 0, _ => a + b
    | _+1, h => h.1 (a+1) b) a

noncomputable def sumLater (xs : List Nat) (a : Nat) : Nat → Nat :=
  List.brecOn (motive := fun _ => Nat → Nat → Nat) xs (fun ys h a b =>
    match ys, h with
    | [], _ => a + b
    | x :: _, h => h.1 (a+x) b) a

abbrev Input (_ : Nat) := Nat → Nat → Nat

noncomputable def addHidden (n a : Nat) : Nat → Nat :=
  Nat.brecOn (motive := Input) n (fun i h a b =>
    match i, h with
    | 0, _ => a + b
    | _+1, h => h.1 (a+1) b) a

abbrev Later := Nat → Nat

noncomputable def addTail (n a : Nat) : Nat → Nat :=
  Nat.brecOn (motive := fun _ => Nat → Later) n (fun i h a b =>
    match i, h with
    | 0, _ => a + b
    | _+1, h => h.1 (a+1) b) a

noncomputable def tagRec {α β : Type} {P : α → Prop} (f : ∀ a, P a → β)
    (xs : List α) (H : ∀ a ∈ xs, P a) : List β :=
  List.brecOn (motive := fun ys => (∀ a ∈ ys, P a) → List β) xs
    (fun ys h good =>
       match ys,h with
       | [], _ => []
       | x :: _, h => f x (List.forall_mem_cons.1 good).1 :: h.1 (List.forall_mem_cons.1 good).2) H

noncomputable def tagElems (xs : List Nat) : List {x // x ∈ xs} :=
  tagRec (@Subtype.mk Nat (fun x => x ∈ xs)) xs (fun _ h => h)

opaque hidden (xs : List Nat) : xs = xs := rfl

noncomputable def countLoop (xs : List Nat) : Nat :=
  List.brecOn (motive := fun ys => ys = ys → Nat) xs (fun ys h _ =>
    match ys, h with
    | [], _ => 0
    | _ :: _, h => 1 + h.1 rfl) (hidden xs)

def earlyFn : Nat → Nat → Nat
  | 0, _ | 1, _ => 0
  | n+2, x => if x == 0 then n else earlyFn n (x-1)

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,expected) in [
      (← `(skipFn 6 3 = 9), LBool.true),
      (← `(skipFn 7 3 = 10), .true),
      (← `(skipFn 7 3 = 9), .false),
      (← `(addLater 2 3 2 = 7), .true),
      (← `(addLater 2 3 2 = 6), .false),
      (← `((let f := addLater 2 3; f 2 + f 3) = 15), .true),
      (← `(sumLater [2,3] 1 4 = 10), .true),
      (← `(sumLater [] 1 4 = 6), .false),
      (← `(addHidden 2 3 2 = 7), .true),
      (← `(addTail 2 3 2 = 7), .true),
      (← `((tagElems [4,5,6]).length = 3), .true),
      (← `((tagElems [4,5,6]).length = 4), .false),
      (← `(countLoop [1,2,3] = 3), .true),
      (← `(countLoop [1,2,3] = 4), .false),
      (← `(countLoop [] = 0), .true),
      (← `(letFn 6 3 = 9), .true),
      (← `(skipFList [1,2,3,4] 3 = 7), .true),
      (← `(skipFList [1,2,3,4,0] 3 = 10), .true),
      (← `(skipFList [1,2] 3 = 3), .false),
      (← `(earlyFn 12 3 = 4), .true),
      (← `(earlyFn 5000 0 = 4998), .true),
      (← `(skipFList (List.replicate 5000 0) 7 = 7), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    unless evaluate env e 1000 == expected do
      throwError "failed to get the requested recursive function for {e}"
    unless Kernel.VM.Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong specification result for {e}"

inductive Branch where
  | leaf
  | node (xs : List Branch)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let scalar : Refinement.ScalarType := .choice (.record ``Bool.false 0 .nil) (.record ``Bool.true 1 .nil)
  let wrap := fun (t : Refinement.ScalarType) =>
    Refinement.FieldTypes.cons (.record ``Prod.mk 0 (.cons scalar (.cons t .nil))) .nil
  let nested : Refinement.ScalarType := .record ``Branch.leaf 0 .nil
  unless (Accumulator.packFields env (wrap scalar)).isNone &&
      (Accumulator.packFields env (wrap (.chunk scalar))).isNone &&
      (Accumulator.packFields env (wrap (.chunk nested))).isSome do
    throwError "expected only nested chunks to require sibling layouts"
  for t in [scalar, .emptyList scalar, .list scalar, .chunk scalar, .chunk (.list scalar),
      .chunk nested, .list nested] do
    let fs := wrap t
    let expected := match t with
      | .list x | .emptyList x => wrap (.chunk x)
      | .chunk (.list x) => wrap (.chunk (.chunk x))
      | _ => fs
    unless Accumulator.prepare env fs == expected do
      throwError "incomplete accumulator layout preparation"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let a := Refinement.ScalarType.record ``Bool.false 0 .nil
  let b := Refinement.ScalarType.choice a (.record ``Bool.true 1 .nil)
  let pair := fun t => Refinement.ScalarType.record ``Prod.mk 0 (.cons b (.cons t .nil))
  let row := fun t => Refinement.FieldTypes.cons (.chunk (pair t)) (.cons (pair b) .nil)
  for t in [Refinement.ScalarType.emptyList b, .list b, .chunk b] do
    unless Accumulator.prepare env (row t) == row (.chunk b) do
      throwError "expected the list underneath the packed row to stay packed"

-- Product parameters in an open motive can also share their child type.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair t := Refinement.ScalarType.record ``Prod.mk 0 (.cons t (.cons t .nil))
  let prod t := mkApp2 (mkConst ``Prod [.zero,.zero]) t t
  let arg := Refinement.FieldTypes.cons (Nat.iterate pair 14 .bool) .nil
  let type := mkForall .anonymous .default (Nat.iterate prod 14 (mkBVar 0)) (mkConst ``Nat)
  let start ← IO.getNumHeartbeats
  let out : Refinement.FieldTypes := (Accumulator.domains env [.typeHint (.data .bool)] arg type).run' {}
  if (← IO.getNumHeartbeats) - start > 150000 then
    throwError "expanded the open product motive"
  unless out == arg do throwError "changed the argument layout of an open product"

run_cmd do
  let name := Name.num `Flag (← IO.getNumHeartbeats)
  let pair t := Refinement.ScalarType.record ``Prod.mk 0 (.cons t (.cons t .nil))
  let row := Refinement.FieldTypes.cons (Nat.iterate pair 16 (.enum name)) .nil
  let tags := Nat.iterate (fun t => Refinement.ScalarType.choice t t) 17 (.record name 0 .nil)
  let start ← IO.getNumHeartbeats
  unless (Accumulator.tags tags).isSome && Accumulator.finiteData false false (.record name 0 row) &&
      !Accumulator.storedMethods false row do throwError "incorrect shared layout inspection"
  if (← IO.getNumHeartbeats) - start > 100000 then throwError "expanded a shared stack layout"
  let payload := Refinement.ScalarType.record ``Branch.node 1 (.cons .nat .nil)
  if Accumulator.finiteData false true (.choice (.list payload) payload) then
    throwError "accepted a direct index outside the child list"
  let method := Refinement.ScalarType.record ``Branch.node 1 (.method .nil (.data .bool) .nil)
  unless Accumulator.storedMethods false (.cons method (.cons (.list method) .nil)) do
    throwError "missed a callback in a stored list"

-- Both fields of each product point to the same child layout.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair t := Refinement.ScalarType.record ``Prod.mk 0 (.cons t (.cons t .nil))
  let row t := Refinement.FieldTypes.cons (Nat.iterate pair 16 t) .nil
  let input := row (.list .bool)
  let start ← IO.getNumHeartbeats
  let packed := Accumulator.prepare env input
  let kept := Accumulator.keepFields (Thunk.mk fun _ => true) env false input packed (direct := true)
  if (← IO.getNumHeartbeats) - start > 150000 then
    throwError "expanded shared accumulator fields"
  unless packed == row (.chunk .bool) && kept == packed do
    throwError "changed a shared accumulator field"

structure Packet where
  items : List Nat

run_cmd do
  let env := (← getEnv).toKernelEnv
  let type := mkConst ``Packet
  let x := blockedCall (env := env) [] (mkBVar 0) .empty .bottom
  let packed := x.initial type true
  let plain := x.initial type
  unless packed.decls.layouts.signatures.contains type.hash &&
      plain.decls.layouts.signatures.contains (literalKey type) do
    throwError "a loop dropped its initial layout cache"
  let dom := mkForall .anonymous .default type (mkConst ``Nat)
  let fields := Refinement.FieldTypes.cons (.record ``Packet.mk 0 (.cons (.list .nat) .nil)) .nil
  let (acc,layouts) := (Accumulator.domains env [] fields dom).run {}
  unless (acc matches .cons (.record _ _ (.cons (.chunk .nat) .nil)) .nil) &&
      layouts.signatures.contains type.hash do
    throwError "a packed loop input failed to share its domain"

def total : List Nat → Nat → Nat
  | [], n => n
  | x :: xs, n => total xs (Nat.add n x)

def process (p : Packet) := total p.items 3

def combine : List Nat → Nat → Nat → Nat
  | [], _, m => m
  | x :: xs, n, _ => combine xs (Nat.add n x) n

def sumPairs : List (Nat × Nat) → Nat → Nat
  | [], n => n
  | (x,i) :: xs, n => sumPairs xs (Nat.add n (x+i))

def paired : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (x,x) :: paired xs

noncomputable def indexed (p : Packet) := sumPairs p.items.zipIdx 3

def fromFlag (b : Bool) : Packet :=
  if b then ⟨[]⟩ else ⟨[1,2]⟩

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, live) in [
      (← `(process ⟨[]⟩ = 3), false),
      (← `(combine [] 9 17 = 17), false),
      (← `(combine [4,5] 9 17 = 13), true),
      (← `(indexed ⟨[]⟩ = 3), false),
      (← `(indexed ⟨[2,3]⟩ = 9), true),
      (← `(sumPairs (paired []) 3 = 3), false),
      (← `(sumPairs (paired [3]) 3 = 9), true),
      (← `(process ⟨[4]⟩ = 7), true),
      (← `(process ⟨[4,5]⟩ = 12), true),
      (← `(process ⟨[]⟩ + process ⟨[2]⟩ = 8), true)] do
    let x ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some p := compile env e 4096 | throwError "failed to compile {e}"
    unless evaluate env e == .true && Spec.evalBool (.kernel env) e 30000 == .true do
      throwError "wrong result for {e}"
    unless p.val.decls.any (·.name == ``Nat.add) == live do
      throwError "unexpected loop step for {e}"
    if !live && (e.find? (fun x => x.isConstOf ``process || x.isConstOf ``combine)).isSome then
      if p.val.decls.any (·.name == ``List.brecOn) then
        throwError "emitted a recursive declaration for a known empty input"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(process (fromFlag true) = 3), LBool.true),
      (← `(process (fromFlag false) = 3), .false),
      (← `(process ⟨[[],[1,2],[]].flatten⟩ = 6), .true),
      (← `(process ⟨[[3],[]].flatten⟩ = 6), .true),
      (← `(process ⟨List.replicate 0 7⟩ = 3), .true),
      (← `(process ⟨([] : List Nat) ++ [3]⟩ = 6), .true),
      (← `(process ⟨([3] : List Nat) ++ []⟩ = 6), .true),
      (← `(process ⟨([] : List Nat).map Nat.succ⟩ = 3), .true)] do
    let x ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong result for {e}"

def stepArray (n : Nat) : Nat → Array Nat → Array Nat
  | 0, arr => arr
  | k + 1, arr =>
    let idx := (k * 37 + 13) % n
    let v := arr.getD idx 0
    stepArray n k (arr.set! idx (v + 1))

def runArray (n k : Nat) : Nat :=
  let arr := stepArray n k (Array.replicate n 0)
  arr.getD 13 0

def totalConst (x : Nat) : Nat → Nat
 | 0 => x
 | i+1 => totalConst x i + i

run_cmd do
  let env := (← getEnv).toKernelEnv
  let f := mkApp (mkConst (``totalConst ++ `_f)) (mkBVar 1)
  let some x := Accumulator.natMethod env f 0 | throwError "could not compile totalConst"
  unless x.rules.size == 2 do throwError "missing zero-accumulator rules"

def stepCount (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i+1, acc => stepCount x i (acc + x)

def prepend : List Nat → List Nat → Except Nat (List Nat)
  | [], ys => .ok ys
  | x :: xs, ys => if x = 0 then .error x else (prepend xs ys).map (x :: ·)

abbrev Bag := { _xs : List Nat // True }

def collect (bag : Bag) (xs : List Nat) : Bag := ⟨xs ++ bag.val, trivial⟩

def mergedSize (xss : List (List Nat)) :=
  (xss.foldl collect ⟨[], trivial⟩).val.length

def gather : List Nat → List Nat → List Nat
  | [], acc => acc
  | i::xs, acc => gather xs (List.range i ++ acc)

def sourceList (x : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i :: xs, acc => sourceList x xs (i+x+acc)

def withRedex (n x acc : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) n ((fun v => v) acc) (fun _ => x)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let major := mkBVar 4
  let redex := mkApp3 (mkConst ``withRedex) major (mkBVar 3) (mkBVar 2)
  let some ⟨cache,base,_⟩ := Accumulator.preselect env .nat false 1 major redex {}
    | throwError "could not specialize a base case with a beta redex"
  unless base == mkBVar 2 do throwError "did not reduce the open base case"
  let next := mkApp3 (mkConst ``withRedex) major (mkBVar 3) (mkBVar 5)
  let some ⟨_,base,_⟩ := Accumulator.preselect env .nat false 1 major next cache
    | throwError "could not reuse the open base case"
  unless base == mkBVar 5 do throwError "reused a previous accumulator"
  let method := mkApp4 (mkConst (``stepCount ++ `_f)) (mkBVar 5) major (mkBVar 3) (mkBVar 2)
  let some ⟨cache,zero,_⟩ := Accumulator.preselect env .nat false 1 major method {}
    | throwError "could not select the zero arm"
  unless zero == mkBVar 2 do throwError "wrong accumulator slot: {zero}"
  let some ⟨both,_,_⟩ := Accumulator.preselect env .nat true 1 major method cache |
    throwError "could not select the successor arm"
  unless both.size == 2 do throwError "expected one entry for each constructor"
  let changed := mkApp4 (mkConst (``stepCount ++ `_f)) (mkBVar 5) major (mkBVar 3) (mkBVar 7)
  let some ⟨_,result,_⟩ := Accumulator.preselect env .nat false 1 major changed both
    | throwError "could not reuse the zero arm"
  unless result == mkBVar 7 do throwError "cached a previous operand"
  let [(key,_)] := cache.toList | throwError "missing base arm"
  let some (_,wrong) := both.toList.find? (fun p => p.1 != key) | throwError "missing step"
  if (Accumulator.preselect env .nat false 1 major method (cache.insert key wrong)).isSome then
    throwError "accepted a cache entry for a different constructor"
  if (Accumulator.preselect env .nat false 1 (mkBVar 5) method both).isSome then
    throwError "substituted the wrong major premise"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let motive := mkLambda .anonymous .default nat nat
  let cold := mkMVar ⟨`unresolved⟩
  let e := mkApp4 (mkConst ``Nat.casesOn [.succ .zero]) motive (mkBVar 2) (mkBVar 0) cold
  let some base := Accumulator.prepareRule env .nat false e
    | throwError "visited the unused successor while preparing a zero arm"
  unless base.expr == mkBVar 0 && base.subject == mkBVar 2 do
    throwError "a local changed while selecting the zero arm"
  if (Accumulator.prepareRule env .nat true e).isSome then
    throwError "selected an unresolved successor"

  let choose := mkLambda `a .default nat (mkLambda `b .default nat (mkBVar 1))
  let yes := mkApp2 choose (mkBVar 0) (mkBVar 5)
  let e := mkApp4 (mkConst ``Nat.casesOn [.succ .zero]) motive (mkBVar 2) yes cold
  let some base := Accumulator.prepareRule env .nat false e
    | throwError "could not prepare an applied minor"
  let base := (Accumulator.opened base).getD base
  unless base.expr == mkBVar 0 do
    throwError "the prepared arm retained an unused argument"

def post : Nat → Nat → Nat
  | 0, acc => acc
  | i+1, acc => Nat.succ (post i (Nat.add i acc))

inductive Stop where | limit | empty

def takeThrough : Nat → Nat → Nat → List Nat → Except Stop (Nat × List Nat)
  | 0, _, _, _ => .error .limit
  | _+1, _, _, [] => .error .empty
  | n+1, i, acc, x::xs =>
    if i = x then .ok (acc, xs) else takeThrough n (i+1) (acc+x) xs

structure Summary where
  data : List Nat
  prior : List Nat

def harvest : List Summary → List Summary → List Summary
  | [], rev => rev
  | item :: xs, rev => harvest xs (item :: rev)

def harvested :=
  (harvest [⟨[],[]⟩, ⟨List.range 4,[]⟩] []).head?.map (·.data.length)

def move : Nat → Summary → List Nat → Nat
  | 0, acc, _ => acc.data.length
  | _+1, acc, [] => acc.prior.length
  | n+1, acc, _::xs => move n ⟨xs,acc.data⟩ xs

inductive Task where
  | leaf (n : Nat)
  | seq (children : List Task)

namespace NestedStacks

structure Checkpoint where
  code : List Task
  score : Nat

structure Saved where
  code : List Task
  frames : List Checkpoint

structure Work where
  remaining : List Task
  frames : List Checkpoint
  saved : List Saved

def work : Nat → Work → Nat
  | 0, w => w.saved.length
  | k+1, w =>
    match w.frames with
    | c::_ => c.score * 3
    | [] =>
      match w.remaining with
      | .leaf _ :: xs =>
        work k ⟨xs, [], ⟨xs, w.frames⟩ :: w.saved⟩
      | .seq xs :: _ => work k ⟨xs, [⟨xs, 4⟩], w.saved⟩
      | [] =>
        match w.saved with
        | [] => 0
        | y :: ys => work k ⟨y.code,y.frames,ys⟩

def push : Nat → Work → Nat
  | 0, w => w.frames.length
  | k+1, w =>
    match w.frames with
    | c::_ => c.score * 3
    | [] =>
      match w.remaining with
      | .leaf n :: xs => push k ⟨xs, [⟨xs, n⟩], w.saved⟩
      | _ => 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, live) in [
      (← `(work 2 ⟨[.leaf 3,.leaf 4],[],[]⟩ = 2), false),
      (← `(push 2 ⟨[.leaf 3],[],[]⟩ = 9), true),
      (← `(work 2 ⟨[],[],[⟨[],[⟨[], 5⟩]⟩]⟩ = 15), true),
      (← `(work 2 ⟨[.seq [.leaf 3]],[],[]⟩ = 12), true)] do
    let x ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some p := compile env e 4096 | throwError "could not compile {e}"
    unless evaluate env e == .true && Spec.evalBool (.kernel env) e 30000 == .true do
      throwError "wrong result for {e}"
    unless p.val.decls.any (·.name == ``Nat.mul) == live do
      throwError "unexpected saved field layout for {e}"

structure Reply where
  value : Nat

structure Hook where
  use : Nat → Reply

structure Job where
  work : Work
  hooks : List Hook

def withHook : Nat → Job → Nat
  | 0, j => j.work.saved.length
  | k+1, j =>
    match j.work.frames with
    | c::_ => c.score * 3
    | [] =>
      match j.work.remaining with
      | .leaf _ :: xs =>
        withHook k {j with work := ⟨xs, [], ⟨xs, j.work.frames⟩ :: j.work.saved⟩}
      | [] =>
        match j.hooks with
        | [] => 0
        | h :: _ => (h.use j.work.saved.length).value
      | .seq xs :: _ => withHook k {j with work := ⟨xs, [⟨xs, 4⟩], j.work.saved⟩}

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, live) in [
      (← `(withHook 2 ⟨⟨[.leaf 3],[],[]⟩,[⟨fun n => ⟨n+1⟩⟩]⟩ = 2), false),
      (← `(withHook 2 ⟨⟨[.seq [.leaf 3]],[],[]⟩,[⟨fun n => ⟨n+1⟩⟩]⟩ = 12), true)] do
    let x ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some p := compile env e 4096 | throwError "could not compile {e}"
    unless evaluate env e == .true && Spec.evalBool (.kernel env) e 30000 == .true do
      throwError "wrong result for {e}"
    unless p.val.decls.any (·.name == ``Nat.mul) == live do
      throwError "unexpected saved field layout with a callback for {e}"

inductive Action where
  | keep
  | stop
  | scale (score : Nat)

structure Frame where
  action : Action
  code : List Task

structure Record where
  code : List Task
  frames : List Frame

structure Jobs where
  remaining : List Task
  frames : List Frame
  saved : List Record

def pop : Nat → List Frame → List Frame
  | 0, xs => xs
  | _+1, [] => []
  | n+1, _::xs => pop n xs

def seed : Nat → List Frame → List Frame
  | 0, frames => frames
  | n+1, frames =>
    if frames.isEmpty then seed n [⟨.scale 5, []⟩] else seed n frames.tail

def resume : Nat → Jobs → Nat
  | 0, w => w.frames.length
  | k+1, w =>
    match w.frames with
    | c::_ =>
      match c.action with
      | .keep => c.code.length
      | .stop => 0
      | .scale n => n * 3
    | [] =>
      match w.remaining with
      | .seq xs :: ys =>
        let tag := if xs.isEmpty then .stop else Action.keep
        resume k ⟨ys, ⟨tag, xs⟩ :: pop 1 w.frames, w.saved⟩
      | .leaf n :: _ => resume k ⟨[], seed n w.frames, w.saved⟩
      | [] =>
        match w.saved with
        | y :: ys => resume k ⟨y.code,y.frames,ys⟩
        | [] => 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, live) in [
      (← `(resume 2 ⟨[.seq []],[],[]⟩ = 0), false),
      (← `(resume 2 ⟨[.leaf 1,.seq []],[],[]⟩ = 15), true),
      (← `(resume 2 ⟨[],[],[⟨[],[⟨.scale 3, []⟩]⟩]⟩ = 9), true)] do
    let x ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some p := compile env e 4096 | throwError "could not compile {e}"
    unless evaluate env e == .true && Spec.evalBool (.kernel env) e 30000 == .true do
      throwError "wrong result for {e}"
    unless p.val.decls.any (·.name == ``Nat.mul) == live do
      throwError "unexpected saved action layout for {e}"

end NestedStacks

structure Snapshot (α : Type) where
  result : Option α
  task : Task

run_cmd do
  let env := (← getEnv).toKernelEnv
  let task := Refinement.ScalarType.record ``Task.leaf 0 (.cons .nat .nil)
  let result := Refinement.ScalarType.record ``Option.none 0 .nil
  let initial := Refinement.ScalarType.record ``Snapshot.mk 0 (.cons result (.cons task .nil))
  let dom := mkApp (mkConst ``Snapshot) (mkConst ``Nat)
  let fn := Lean.mkForall .anonymous .default dom (mkConst ``Nat)
  let .cons (.record _ _ (.cons (.choice ..) (.cons other .nil))) .nil :=
    (Accumulator.domains env [] (.cons initial .nil) fn).run' {}
    | throwError "expected both Option constructors despite the nested recursive field"
  unless other == task do throwError "the unknown field should retain its original layout"

structure Queue (α : Type) where
  tasks : List Task
  state : α

run_cmd do
  let env := (← getEnv).toKernelEnv
  let tag := Refinement.ScalarType.record ``Option.none 0 .nil
  let seed := Refinement.ScalarType.record ``Queue.mk 0 (.cons (.emptyList .bottom) (.cons tag .nil))
  let x := blockedCall (env := env) [.ignored,.typeHint (.data .nat)] (mkBVar 0) .empty seed
  let domain := mkApp (mkConst ``Queue) (mkApp (mkConst ``Option [.zero]) (mkBVar 1))
  let m := mkLambda .anonymous .default (mkConst ``Nat) domain
  unless (x.withMotive m 0).result == .data seed do
    throwError "expected the concrete base when the motive has an incomplete layout"

structure OpenCursor (α : Type) where
  cache : Array (List Nat)
  values : List α
  result : Option Nat
  current : α

run_cmd do
  let env := (← getEnv).toKernelEnv
  let result := Refinement.ScalarType.record ``Option.none 0 .nil
  let initial := Refinement.ScalarType.record ``OpenCursor.mk 0 (.cons (.array (.list .nat))
    (.cons (.list .bottom) (.cons result (.cons .nat .nil))))
  let dom := mkApp (mkConst ``OpenCursor) (mkBVar 0)
  let fn := Lean.mkForall .anonymous .default dom (mkConst ``Nat)
  let bins := mkApp (mkConst ``Array [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
  let inferFields := fun slot => (Accumulator.domains env [slot] (.cons initial .nil) fn).run {}
  let (fields,layouts) := inferFields .ignored
  unless (fields matches .cons (.record _ _ (.cons (.array (.list .nat)) (.cons (.chunk .bottom)
      (.cons (.choice ..) (.cons .nat .nil))))) .nil) && !layouts.signatures.contains bins.hash do
    throwError "expected the open record to widen its reachable fields directly"
  let (fields,_) := inferFields (.typeHint (.data .nat))
  unless fields matches .cons (.record _ _ (.cons _ (.cons (.chunk .nat) _))) .nil do
    throwError "a supplied type argument did not reach the list element"

structure Cursor where
  todo : List Task
  saved : List Task

def follow : Nat → Cursor → Nat
  | 0, c => c.saved.length
  | _+1, ⟨[], _⟩ => 0
  | _+1, ⟨.leaf n :: _, _⟩ => n
  | k+1, ⟨.seq cs :: xs, _⟩ => follow k ⟨cs, xs⟩

def stop : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => if x = 0 then 99 else stop n (x-1)

def first : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, n => x == n || first xs (n+1)

def nextValue (inc : Nat) : Nat → (Nat → Nat) → Nat
  | 0, f => f 1
  | n+1, f => nextValue inc n (fun i => f (i+inc))

def foldF : List Nat → (Nat → Nat) → Nat
  | [], f => f 2
  | n::xs, f => foldF xs (fun i => f (i+n))

def fixed {α : Type} : ∀ {n}, (Fin n → α) → List α
  | 0, _ => []
  | _+1, f => f 0 :: fixed (fun i => f i.succ)

def beforeNat : Nat → Nat → Nat
  | acc,0 => acc
  | acc,n+1 => beforeNat (acc+1) n

def beforeList : Nat → List Nat → Nat
  | acc,[] => acc
  | acc,n::xs => beforeList (acc+n) xs

def sumTwo : Nat → Nat → Nat → Nat
  | a,0,b => a+b
  | a,n+1,b => sumTwo (a+2) n (b+1)

def sumThree : List Nat → Nat → Nat → Nat → Nat
  | [],a,b,c => a+b+c
  | i::xs,a,b,c => sumThree xs (a+b) (b+c) (c+i)

def round : Nat → Nat → (Nat → Nat) → Nat
  | 0,a,f => f a
  | i+1,a,f => round i (a+2) (fun j => f (i+j))

def same : List Nat → List Nat → Bool
  | [], [] => true
  | _::_, [] | [], _::_ => false
  | x::xs, y::ys => x == y && same xs ys

def align (step : Nat → Nat → Nat) : List Nat → List Nat → Nat
  | [], _ => 1
  | _::_, [] => 2
  | x::xs, y::ys => step x y + align step xs ys

def bounded : Nat → Nat → Option Nat
  | 0, acc => some acc
  | n+1, acc => if acc ≤ 3 then bounded n (acc+1) else none

def findTail : List Nat → Nat → Option (List Nat)
  | [], n => if n == 0 then none else some []
  | i::xs, n => if i == n then some xs else findTail xs (n+1)

def scanLeft : List Bool → Nat → Except Nat Nat
  | [], n => .ok n
  | true::xs, n => scanLeft xs (n+1)
  | false::_, n => .error n

def checkScan (xs : List Bool) : Nat :=
  match scanLeft xs 0 with
  | .ok n => n
  | .error n => n+10

def between (fuel lo hi : Nat) (p : Nat → Bool) : Bool :=
  if hi ≤ lo then true
  else if lo + 1 == hi then p lo
  else match fuel with
  | 0 => false
  | n+1 =>
    let mid := (lo+hi)/2
    between n lo mid p && between n mid hi p

noncomputable def explicitStep (n a : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat) n (fun i hist z =>
    match i, z with
    | 0, acc => acc
    | j+1, acc => PProd.fst hist (j+acc)) a

noncomputable def tight (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i hist =>
    match i with
    | 0 => 2
    | j+1 => Nat.add j (PProd.fst hist)

inductive Action where
  | idle
  | add
  | save (active : Bool)
  | split (more : List Action)

structure Saved where
  more : List Action
  key : Nat

structure Work where
  todo : List Action
  saved : List Saved

-- Identical saved stacks can inherit different lists from their enclosing record.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let frame a b :=
    let saved := Refinement.ScalarType.record ``Saved.mk 0 (.cons (.chunk b) (.cons .nat .nil))
    Refinement.ScalarType.record ``Work.mk 0 (.cons (.chunk a) (.cons (.chunk saved) .nil))
  let idle := Refinement.ScalarType.record ``Action.idle 0 .nil
  let add := Refinement.ScalarType.record ``Action.add 1 .nil
  let row a b := Refinement.FieldTypes.cons (frame idle a) (.cons (frame add b) .nil)
  unless Accumulator.prepare env (row .bottom .bottom) == row idle add do
    throwError "lost the enclosing list of a saved stack"

def runWork : Nat → Work → Nat
  | 0, q => q.saved.length
  | n+1, q =>
    match q.todo with
    | [] =>
      match q.saved with
      | [] => 0
      | x :: xs => (List.getD xs n x).key
    | .idle :: rest => runWork n ⟨rest,q.saved⟩
    | .add :: rest => runWork n ⟨rest,⟨rest,n⟩::q.saved⟩
    | .save active :: rest => runWork n ⟨rest,if active then ⟨rest,n⟩::q.saved else q.saved⟩
    | .split more :: rest => runWork n ⟨more++rest,⟨rest,n⟩::q.saved⟩

def aliases : Nat → Work → Nat
  | 0, q => q.saved.length
  | n+1, q =>
    let go := fun state => aliases n state
    match q.todo with
    | [] => q.saved.length
    | .idle :: rest => go ⟨rest,q.saved⟩
    | _ :: rest => go ⟨rest,⟨rest,n⟩::q.saved⟩

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let x ← Term.elabTerm (← `(runWork 3 ⟨[.idle],[]⟩)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars x
  let some out := lower {nums := numerals env, dec := decisions env} 512 [] e .empty
    | throwError "could not compile {e}"
  let p := program out (lower {nums := numerals env, dec := decisions env} 512)
  if p.decls.any (fun d => d.name == ``List.getD) then
    throwError "unexpected nonempty arm for {e}"
  for (prop, expected) in [
      (← `(runWork 3 ⟨[.idle],[]⟩ = 0), LBool.true),
      (← `(aliases 4 ⟨[.add,.idle,.save true],[]⟩ = 2), .true),
      (← `(aliases 4 ⟨[.idle,.idle],[]⟩ = 2), .false),
      (← `(runWork 3 ⟨[.idle],[⟨[.idle],9⟩]⟩ = 9), .true),
      (← `(runWork 3 ⟨[.add,.save false,.idle],[]⟩ = 1), .true),
      (← `(runWork 2 ⟨[.save true,.add],[]⟩ = 2), .true),
      (← `(runWork 2 ⟨[.save false,.add],[]⟩ = 2), .false),
      (← `(runWork 2 ⟨[.split [.add]],[]⟩ = 2), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let arg ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    unless Spec.evalBool (.kernel env) arg 10000 == expected do throwError "wrong specification result for {arg}"
    unless evaluate env arg == expected do logError m!"wrong result for {arg}"

meta def checkDecisions (cases : Array (TSyntax `term × LBool)) : Term.TermElabM Unit := do
  for (prop, expected) in cases do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(stepCount 3 0 7 = 7), LBool.true),
    (← `(explicitStep 4 3 = 9), .true),
    (← `(explicitStep 5 3 = 9), .false),
    (← `(tight 6 = 17), .true),
    (← `(tight 0 = 17), .false),
    (← `((bounded 3 1).getD 99 = 4), .true),
    (← `((bounded 4 1).getD 99 = 4), .false),
    (← `((bounded 4 1).getD 99 = 99), .true),
    (← `(checkScan [true,true] = 2), .true),
    (← `(checkScan [true,false,true] = 11), .true),
    (← `(checkScan [] = 10), .false),
    (← `(between 3 2 6 (· < 6) = true), .true),
    (← `(between 3 2 6 (· < 5) = true), .false),
    (← `(between 0 2 6 (· < 6) = true), .false),
    (← `(between 0 4 3 (· < 2) = true), .true),
    (← `(nextValue 3 4 (fun i => i*2) = 26), .true),
    (← `(nextValue 3 4 (fun i => i*2) = 25), .false),
    (← `(foldF [1,2,3] (fun i => i*2) = 16), .true)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(foldF [] (fun i => i*2) = 16), .false),
    (← `((fixed (fun i : Fin 3 => i.val)).length = 3), .true),
    (← `(beforeNat 7 3 = 10), .true),
    (← `(beforeList 7 [1,2,3] = 13), .true),
    (← `(beforeList 7 [] = 12), .false),
    (← `(sumTwo 7 4 3 = 22), .true),
    (← `(sumTwo 7 0 3 = 11), .false),
    (← `(sumThree [1,2] 2 3 4 = 31), .true),
    (← `(sumThree [2,1] 2 3 4 = 31), .false),
    (← `(round 3 1 (fun i => i*2) = 20), .true),
    (← `(follow 1 ⟨[.seq [.leaf 2], .leaf 4], []⟩ = 1), .true),
    (← `(follow 2 ⟨[.seq [.leaf 2], .leaf 4], []⟩ = 4), .false),
    (← `(same [] [] = true), .true),
    (← `(same [3,4] [3,4] = true), .true),
    (← `(same [3] [4] = true), .false),
    (← `(same [3] [] = true), .false),
    (← `(same [] [3] = true), .false),
    (← `(align Nat.add [2,3] [7,9] = 22), .true)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(align Nat.add [2,3] [7] = 11), .true),
    (← `([2,3,7].getLast? = some 7), .true),
    (← `([2,3,7].getLast? = some 2), .false),
    (← `([7].getLastD 2 = 7), .true),
    (← `(stepCount 3 5 7 = 22), .true),
    (← `((takeThrough 3 0 0 [8, 1, 5]).isOk = true), .true),
    (← `((takeThrough 1 0 0 [8, 1, 5]).isOk = true), .false),
    (← `((takeThrough 4 0 0 (List.range 5)).isOk = true), .true),
    (← `((takeThrough 4 2 0 (List.range 5)).isOk = true), .false),
    (← `(move 2 ⟨[],[]⟩ [1,2,3,4,5] = 3), .true),
    (← `(move 2 ⟨[],[]⟩ (List.range 5) = 3), .true),
    (← `(move 6 ⟨[],[]⟩ (List.range 5) = 0), .false),
    (← `(stepCount 3 5 7 = 23), .false),
    (← `((prepend [1,2] [3,4]).isOk = true), .true),
    (← `((prepend [1,0] [3,4]).isOk = true), .false),
    (← `(mergedSize [List.range 2, List.range 3] = 5), .true),
    (← `(mergedSize [List.range 2, List.range 3] = 4), .false),
    (← `(sourceList 2 [] 7 = 7), .true)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(sourceList 2 ([2,3,4].map Nat.succ) 7 = 25), .true),
    (← `(foldF ([0,1,2].map Nat.succ) (fun i => i*2) = 16), .true),
    (← `(sourceList 2 [3,4,5] 7 = 25), .true),
    (← `(sourceList 2 [3,4,5] 7 = 23), .false),
    (← `((gather [1,2,3] []).length = 6), .true),
    (← `((gather [1,2,3] []).length = 5), .false),
    (← `(harvested = some 4), .true),
    (← `(harvested = some 0), .false),
    (← `((findTail (List.range 5) 0).map List.length = some 4), .true),
    (← `((findTail (List.range 5) 0).map List.length = some 0), .false),
    (← `(findTail (List.range 5) 1 = some []), .true),
    (← `(findTail [] 0 = none), .true),
    (← `(post 6 8 = 29), .true),
    (← `(stop 9 2 = 99), .true),
    (← `(first [1,2,7] 5 = true), .true),
    (← `(first [1,2,7] 6 = true), .false),
    (← `((Array.ofFn fun i : Fin 4 => i.val + 2).getD 2 0 = 4), .true),
    (← `((Array.ofFn fun i : Fin 4 => i.val * 5).getD 3 0 = 10), .false)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `((Array.ofFn fun i : Fin 0 => i.val).getD 1 11 = 11), .true),
    (← `((Array.ofFn fun i : Fin 7 => BitVec.ofNat 8 i.val).getD 3 0#8 = 3#8), .true),
    (← `(runArray 16 0 = 0), .true),
    (← `(runArray 16 1 = 1), .true)]

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e := mkApp2 (mkConst ``Nat.beq)
    (mkApp2 (mkConst ``runArray) (mkRawNatLit 512) (mkRawNatLit 512)) (mkRawNatLit 1)
  unless evaluate env e == .true do throwError "failed on the full arraySteps benchmark"
  let early := mkApp2 (mkConst ``Nat.beq)
    (mkApp2 (mkConst ``stop) (mkRawNatLit 50000) (mkRawNatLit 0)) (mkRawNatLit 99)
  unless evaluate env early 500 == .true do throwError "forced an unused recursive call"

end Lean.Kernel.VM.Core.AccumulatorTests
