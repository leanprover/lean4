module
meta import Lean
meta import all Lean.Kernel.VM.Core.Select
meta import all Lean.Kernel.VM.Core.Definition
meta import all Lean.Kernel.VM.Core.Beta
meta import all Lean.Kernel.VM.Core.Projection
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Environment
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.Refinement.Nat
meta import all Lean.Kernel.VM.Refinement.NatCode

/-! Resolve variables under nested recursor wrappers. The selected arm uses
both an outer variable and constructor fields. Reject an incorrect tag. -/

namespace Lean.Kernel.VM.Core.SelectTests
open Lean Refinement

inductive Op where
  | empty
  | add (x y : Nat)
  | neg (x : Nat)

run_cmd do
  let initial := Select.Scope.root
  let env := (← getEnv).toKernelEnv
  let some .single := Select.staging env (mkApp (mkConst ``Prod.casesOn) (mkBVar 0))
    | throwError "expected a constructor wrapper to preserve its argument scope"
  let arg := mkMData {} (mkApp (mkConst ``Nat.succ) (mkBVar 2))
  let some kept := (initial.extend [arg]).get 0 | throwError "could not read a root argument"
  unless kept.expr.isMData && kept.expr == arg do throwError "rebuilt the argument at the root"
  let xs := initial.extend [mkBVar 2,mkBVar 0]
  let ys := xs.extend [mkBVar 0,mkBVar 1]
  for (i,j) in [(0,2),(1,0)] do
    let some r := ys.resolve (mkBVar i) | throwError "could not forward argument {i}"
    unless r.expr == mkBVar j do throwError "expected argument {j}, got {r.expr}"
  if (ys.resolve (mkBVar 2)).isSome then throwError "accepted out of range argument"
  for (i,j) in [(0,0),(1,1),(2,4),(3,2)] do
    let some r := ys.resolveUnder 2 (mkBVar i) | throwError "could not resolve variable {i}"
    unless r.expr == mkBVar j do throwError "expected variable {j}, got {r.expr}"
  if (ys.resolveUnder 2 (mkBVar 4)).isSome then throwError "accepted out of range variable"
  let lift := fun i => mkLambda .anonymous .default (mkConst ``Nat) (mkBVar i)
  unless ys.hint (lift 1) == some (lift 3) do throwError "incorrect shifted motive"
  if (ys.hint (lift 3)).isSome then throwError "accepted an out-of-range motive"
  let lam := mkLambda .anonymous .default (mkConst ``Nat)
  let plus := mkApp2 (mkConst ``Nat.add)
  let constant := initial.extend [lam (lam (mkConst ``Bool))]
  let forwarded := constant.extend [lam (mkApp2 (mkBVar 1) (mkBVar 0) (mkBVar 0))]
  unless forwarded.result? (mkBVar 0) 1 0 == some (mkConst ``Bool) do
    throwError "expected a constant result through a two-argument motive"
  let binder := mkForall .anonymous .default (mkConst ``Nat)
  let withTail := forwarded.extend [lam (binder (mkApp (mkBVar 2) (mkBVar 1)))]
  unless withTail.result? (mkBVar 0) 1 1 == some (mkConst ``Bool) do
    throwError "expected a constant result after a trailing argument"
  if (withTail.result? (mkBVar 0) 1 0).isSome then
    throwError "ignored a trailing argument"
  let applied := initial.extend [lam (mkApp2 (lam (lam (mkConst ``Bool))) (mkBVar 0) (mkBVar 0))]
  unless applied.result? (mkBVar 0) 1 0 == some (mkConst ``Bool) do
    throwError "expected a constant result through a partially applied motive"
  let openMotive := (initial.extend [lam (mkBVar 0)]).extend [lam (mkApp (mkBVar 1) (mkBVar 0))]
  if (openMotive.result? (mkBVar 0) 1 0).isSome then
    throwError "ignored dependence on the major argument"
  let captured := lam (plus (mkBVar 2) (mkBVar 3))
  let some nested := ys.resolveUnder 2 captured | throwError "could not resolve under lambda"
  unless nested.expr == lam (plus (mkBVar 2) (mkBVar 5)) do
    throwError "mixed a constructor field with an outer variable"
  let fields := plus (mkBVar 0) (mkMData {} (mkBVar 1))
  let some kept := ys.resolveUnder 2 fields | throwError "could not resolve field expression"
  unless kept.expr.appArg!.isMData do throwError "rebuilt a field-only argument"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let lam := fun b => mkLambda .anonymous .default (mkConst ``Nat) b
  let field := mkApp2 (mkBVar 2) (mkBVar 1) (mkBVar 0)
  let swapped := mkApp2 (mkBVar 2) (mkBVar 0) (mkBVar 1)
  let body := mkApp2 (mkConst ``Nat.add) (mkBVar 4) (mkBVar 0)
  let outer := Select.Scope.root.extend [lam (lam body)]
  let scope := (outer.extend [lam (lam field)]).extend [lam (lam field)]
  let some ⟨step,_⟩ := Select.resolveArm (env := env) scope 2 field []
    | throwError "could not forward a two-field branch"
  unless step == body do throwError "rebuilt the forwarded branch under its fields"
  let extra := mkApp3 (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0)
  let caller := Select.Scope.root.extend [lam (lam (lam body))]
  let forward := caller.extend [lam (lam (lam extra))]
  let some ⟨step,_⟩ := Select.resolveArm (env := env) forward 2 field [] [mkBVar 0,mkBVar 1]
    | throwError "could not forward a branch with a trailing binder"
  unless step == lam body do throwError "lifted a forwarded branch before applying the trailing argument"
  let some ⟨bare,_⟩ := Select.resolveArm (env := env) forward 2 field []
    | throwError "could not resolve a partial branch"
  if bare == lam body then throwError "contracted an unapplied lambda"
  let reorder := mkApp3 (mkBVar 3) (mkBVar 2) (mkBVar 0) (mkBVar 1)
  let wrong := caller.extend [lam (lam (lam reorder))]
  if let some ⟨step,_⟩ := Select.resolveArm (env := env) wrong 2 field [] [mkBVar 0] then
    if step == lam body then throwError "ignored a reordered trailing argument"
  let other := outer.extend [lam (lam swapped)]
  if let some ⟨step,_⟩ := Select.resolveArm (env := env) other 2 field [] then
    if step == body then throwError "ignored a permutation of the fields"
  if (Select.resolveArm (env := env) scope 2 (mkApp2 (mkBVar 3) (mkBVar 1) (mkBVar 0)) []).isSome then
    throwError "accepted a branch outside the enclosing scope"


run_cmd do
  let env := (← getEnv).toKernelEnv
  let unit := mkConst ``Unit
  let num := mkConst ``Nat.succ
  let body := (List.range 32).foldl (fun x _ => mkApp num x) (mkBVar 2)
  let f := mkLambda .anonymous .default unit body
  let some ⟨step,_⟩ := Select.finish env 1 f [mkBVar 0]
    | throwError "could not enter a continuation with an unused argument"
  let .letE _ _ v b _ := step | throwError "substituted through the continuation"
  unless b == body && v == mkBVar 1 do throwError "incorrect scope for the last argument"
  let base := (List.range 32).foldl (fun x _ => mkApp num x) (mkBVar 0)
  let proof := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) (mkRawNatLit 0) (mkRawNatLit 0)
  let live := mkLambda .anonymous .default (mkConst ``Nat) base
  let some ⟨step,_⟩ := Select.finish env 1 live [mkBVar 1] | throwError "could not apply a live argument"
  if step.isLet then throwError "hid a live argument behind a let"
  let g := mkLambda .anonymous .default proof base
  let some ⟨step,_⟩ := Select.finish env 1 g [mkBVar 1]
    | throwError "could not bind a continuation argument"
  let .letE _ _ v b _ := step | throwError "rebuilt the large branch body"
  unless b == base && v == mkBVar 2 do throwError "the continuation captured a field"

  let both := mkLambda .anonymous .default proof g
  let some ⟨step,_⟩ := Select.finish env 3 both [mkBVar 1, mkBVar 2]
    | throwError "could not bind both proof arguments"
  let .letE _ _ fst (.letE _ _ snd body _) _ := step
    | throwError "substituted through a continuation with two proof arguments"
  unless fst == mkBVar 4 && snd == mkBVar 6 && body == base do
    throwError "the continuation captured a field or the first argument"
  let mixed := mkLambda .anonymous .default proof live
  let some ⟨step,_⟩ := Select.finish env 1 mixed [mkBVar 0, mkBVar 1]
    | throwError "could not apply a mixed continuation"
  if step.isLet then throwError "hid a live argument behind proof arguments"
  let large := (List.range 96).foldl (fun x _ => mkApp num x) (mkBVar 0)
  let live := mkLambda .anonymous .default (mkConst ``Nat) large
  let some ⟨step,_⟩ := Select.finish env 1 live [mkBVar 1]
    | throwError "could not bind a local operand"
  let .letE _ _ v b _ := step | throwError "rebuilt the large branch body"
  unless b == large && v == mkBVar 2 do throwError "wrong local operand"

structure Signed where
  op : Op
  bias : Nat

def byFields (s : Signed) (zero : Nat → Nat) (add : Nat → Nat → Nat → Nat)
    (neg : Nat → Nat → Nat) : Nat :=
  Signed.casesOn s fun op bias =>
    Op.casesOn op (zero bias) (fun x y => add y bias x) (fun x => neg x bias)

def localFields (s : Signed) (n : Nat) :=
  byFields s (fun a => a + n) (fun a b c => a*1000 + b*100 + c*10 + n)
    (fun a b => n+a+b)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨caller,_⟩ := definition? env ``localFields 0 | throwError "missing nested caller"
  let args := caller.value.getLambdaBody.getAppArgs.toList
  let op := ScalarType.record ``Op.add 1 (.cons .nat (.cons .nat .nil))
  let row := Slot.value (.record ``Signed.mk 0 (.cons op (.cons .nat .nil)))
  let go := lower ({nums := numerals env, dec := decisions env} : Library env) 128
  let some ⟨d,_⟩ := definition? env ``byFields 0 | throwError "missing definition"
  let some f := matcherFrame go [.value .nat,row] d.value args .empty
    | throwError "could not specialize nested matcher"
  unless f.slots matches [.value .erased, .method (.cons .nat (.cons .nat (.cons .nat .nil))) (.data .nat),
      .value .erased, .value (.record ``Signed.mk 0 _)] do
    throwError "wrong continuation selected"

def nested (p : Signed) (a : Nat) (zero : Nat → Nat) (plus : Nat → Nat → Nat → Nat)
    (neg : Nat → Nat → Nat) : Nat :=
  Signed.casesOn p fun op bias =>
    Op.casesOn op (zero bias) (fun x y => plus y bias x) (fun x => neg x (bias + a))

def total (p : Signed) (a : Nat) :=
  nested p a (fun z => z + a)
    (fun y z x => x * 100 + y * 10 + z + a)
    (fun x z => x + z)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨_,info⟩ := definition? env ``nested 0 | throwError "missing match wrapper"
  let some ⟨d,_⟩ := definition? env ``total 0 | throwError "missing nested caller"
  let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
  if h : n = ``nested ∧ us.length = 0 then
    let fields := Refinement.FieldTypes.cons .nat (.cons .nat .nil)
    let inner := Refinement.ScalarType.choice (.record ``Op.empty 0 .nil)
      (.choice (.record ``Op.add 1 fields) (.record ``Op.neg 2 (.cons .nat .nil)))
    let Γ : List Slot := [.value .nat,.value (.record ``Signed.mk 0 (.cons inner (.cons .nat .nil)))]
    let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
    let some x := Select.staged (e := d.value.getLambdaBody) next Γ info args
        (fun ρ => by
          rw [← h.1, ← h.2]
          exact source ρ) .empty
      | throwError "failed to enter a nested match"
    let .cases _ _ _ #[.cases _ _ _ arms] := x.code | throwError "expected nested dispatch"
    unless arms.size == 3 do throwError "missing dynamic branches"
  else throwError "unexpected caller"

-- A lambda over a recursor retains free variables from the caller.
def lambdaTag (a : Nat) (op : Op) : Nat :=
  Op.casesOn op a (fun x y => x * 100 + y * 10 + a) (fun x => a + x)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨d,_⟩ := definition? env ``lambdaTag 0 | throwError "missing open function"
  let body := d.value.bindingBody!
  let fields := Refinement.FieldTypes.cons .nat (.cons .nat .nil)
  let inner := Refinement.ScalarType.choice (.record ``Op.empty 0 .nil)
    (.choice (.record ``Op.add 1 fields) (.record ``Op.neg 2 (.cons .nat .nil)))
  let Γ : List Slot := [.value .nat,.value inner]
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
  let s := site (mkApp body (mkBVar 1)) []
  let some x := Select.lambdaCase next Γ s .empty | throwError "could not stage the lambda"
  let .cases _ _ _ arms := x.code | throwError "expected direct dispatch"
  unless arms.size == 3 do throwError "missing dynamic branches"
  let openScope := Select.Scope.lambdaArgs [mkBVar 1,mkBVar 3]
  let inner := openScope.extend [mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 2)]
  let some r := inner.resolveAt 1 (mkApp (mkBVar 1) (mkBVar 0)) 2
    | throwError "could not shift a nested substitution"
  unless r.expr == mkApp (mkApp2 (mkConst ``Nat.add) (mkBVar 6) (mkBVar 3)) (mkBVar 0) do
    throwError "wrong indices after shifting under a binder"
  if (inner.resolveAt 1 (mkBVar 2) 2).isSome then throwError "accepted an unbound variable"
  for (i,j) in [(0,0),(1,1),(2,5),(3,3),(4,2),(5,3)] do
    let some r := openScope.resolveUnder 2 (mkBVar i) | throwError "could not read variable {i}"
    unless r.expr == mkBVar j do throwError "expected variable {j}, got {r.expr}"

noncomputable def withProof (a b : Nat) (p : a = b) : Nat :=
  Eq.rec (motive := fun _ _ => Nat) a p

-- The major is the first parameter. Further arguments belong to the result.
noncomputable def choose (op : Op) (a : Nat) : Nat → Nat :=
  Op.rec (motive := fun _ => Nat → Nat) (fun b => a + b)
    (fun x y b => x + y + b) (fun x b => a + x + b) op

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨proof,_⟩ := definition? env ``withProof 0 | throwError "missing cast"
  if Select.noSubject env [.value .erased] proof.value 3 [mkNatLit 0,mkNatLit 0,mkBVar 0] then
    throwError "rejected equality transport on an erased proof"
  let some ⟨d,_⟩ := definition? env ``choose 0 | throwError "missing recursor wrapper"
  let arity := d.value.getNumHeadLambdas
  let args := [mkBVar 1,mkBVar 0,mkNatLit 2]
  let op := Slot.value (.record ``Op.empty 0 .nil)
  for other in [Slot.value .bottom, .value .erased] do
    unless Select.noSubject env [.value .nat, other] d.value arity args do
      throwError "missed an unavailable major premise"
    if Select.noSubject env [.value .nat, other] d.value arity [mkBVar 1] then
      throwError "rejected a partial application"
    if Select.noSubject env [other, op] d.value arity args then
      throwError "rejected a reachable major premise"
    if Select.noSubject env [other, other] d.value arity [mkConst ``Op.empty,mkBVar 0] then
      throwError "rejected a literal major premise"

-- Both trailing arguments refer to the caller, outside the constructor fields.
def delayed (op : Op) (f : Nat → Nat) : Nat → Nat → Nat :=
  Op.casesOn op (fun p q => f (p + q)) (fun x y p q => x * 1000 + y * 100 + p * 10 + q)
    (fun x p q => x + f p + q)

def callDelayed (op : Op) (a b : Nat) := delayed op (fun x => a + x) b a

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨_,info⟩ := definition? env ``delayed 0 | throwError "missing match wrapper"
  let some ⟨d,_⟩ := definition? env ``callDelayed 0 | throwError "missing caller"
  let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
  if h : n = ``delayed ∧ us.length = 0 then
    let fields := Refinement.FieldTypes.cons .nat (.cons .nat .nil)
    let inner := Refinement.ScalarType.choice (.record ``Op.empty 0 .nil)
      (.choice (.record ``Op.add 1 fields) (.record ``Op.neg 2 (.cons .nat .nil)))
    let Γ : List Slot := [.value .nat,.value .nat,.value inner]
    let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
    let some x := Select.guarded (e := d.value.getLambdaBody) next Γ info args
        (fun ρ => by
          rw [← h.1, ← h.2]
          exact source ρ) .empty
      | throwError "failed to enter an overapplied match"
    let .cases _ _ _ arms := x.code | throwError "expected dispatch"
    unless arms.size == 3 do throwError "missing branches"
  else throwError "unexpected caller"

inductive Payload where
  | flag (x : Bool)
  | count (n : Nat)
  | pair (xs : Nat × Nat)

noncomputable def selectPayload (x : Payload) (f : Nat → Nat) : (Bool → Nat) → Nat :=
  Payload.rec (motive := fun _ => (Bool → Nat) → Nat)
    (fun _ k => k false) (fun n _ => f n) (fun _ k => k true) x

noncomputable def score (x : Payload) (base : Nat) :=
  selectPayload x (fun n => n + base) (fun _ => base)

noncomputable def scoreLive (x : Payload) (base : Nat) :=
  selectPayload x (fun n => n + base) (fun b => if b then base + 1 else base)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨_,info⟩ := definition? env ``selectPayload 0 | throwError "missing sparse wrapper"
  let some ⟨d,_⟩ := definition? env ``score 0 | throwError "missing sparse caller"
  let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
  if h : n = ``selectPayload ∧ us.length = 0 then
    let pair := ScalarType.record ``Prod.mk 0 (.cons .nat (.cons .nat .nil))
    let ty := ScalarType.choice (.record ``Payload.flag 0 (.cons .bool .nil))
      (.choice (.record ``Payload.count 1 (.cons .nat .nil)) (.record ``Payload.pair 2 (.cons pair .nil)))
    let next : Lower env := fun Γ e ds => do
      if e == mkBVar 1 && Γ.length == 3 then guard (Γ.head? == some .ignored)
      lower (env := env) {nums := numerals env, dec := decisions env} 2048 Γ e ds
    let Γ : List Slot := [.value .nat,.value ty]
    let some x := Select.staged (e := d.value.getLambdaBody) next Γ info args
        (fun ρ => by rw [← h.1, ← h.2]; exact source ρ) .empty
      | throwError "failed to enter a sparse match"
    let .cases _ _ _ #[.var _,_,.var _] := x.code
      | throwError "did not share the fallback independently of the payload"
  else throwError "unexpected caller"

def consume (op : Op) :=
  if h : op.ctorIdx = 1 then Op.add.elim (motive := fun _ => Nat) op h (fun x y => x * 10 + y)
  else 0

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨d,_⟩ := definition? env ``Op.add.elim 1 | throwError "missing eliminator"
  let nat := mkConst ``Nat
  let motive := mkLambda `x .default (mkConst ``Op) nat
  let op := mkBVar 0
  let some exp := Lean.Kernel.VM.Core.instantiate d.value [motive, op, mkBVar 1, mkConst ``Nat.add]
    | throwError "expected constructor eliminator"
  let ⟨.const n us,args,source⟩ := site exp.expr [] | throwError "expected a constant"
  let some ⟨_,info⟩ := definition? env n us.length | throwError "missing definition"
  let Γ : List Slot := [.value (.choice (.record ``Op.empty 0 .nil)
    (.record ``Op.add 1 (.cons .nat (.cons .nat .nil)))),.ignored]
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
  let some x := Select.guarded (e := exp.expr) next Γ info args source .empty
    | throwError "failed to enter a guarded match"
  let .cases _ _ _ arms := x.code | throwError "missing runtime check"
  unless arms.size == 3 && (arms[0]! matches .call _ #[]) do throwError "missing blocked arm"

def direct (op : Op) (n : Nat) : Nat :=
  Op.casesOn op n (fun x y => x * 10 + y + n) (fun x => x + n)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨d,_⟩ := definition? env ``direct 0 | throwError "missing direct caller"
  let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
  let some ⟨_,info⟩ := definition? env n us.length | throwError "missing definition"
  let Γ := [Slot.value .nat,.value (.record ``Op.add 1 (.cons .nat (.cons .nat .nil)))]
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
  let some x := Select.guarded (e := d.value.getLambdaBody) next Γ info args source .empty
    | throwError "failed to enter a direct case"
  let .cases _ _ _ arms := x.code | throwError "missing dispatch"
  unless arms.size == 3 do throwError "missing dynamic branches"

def projected (p : Op × Nat) : Nat :=
  Op.casesOn p.1 p.2 (fun x y => x * 10 + y + p.2) (fun x => x + p.2)

noncomputable def subset (op : Op) (f : Nat → Nat → Nat) : (Nat → Nat) → Nat :=
  Op.rec (motive := fun _ => (Nat → Nat) → Nat)
    (fun k => k Nat.zero) (fun x y _ => f x y) (fun _ k => k Nat.zero) op

noncomputable def withFallback (op : Op) (n : Nat) : Nat :=
  subset op (fun x y => x * 10 + y + n) (fun x => n + x + 4)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨d,_⟩ := definition? env ``withFallback 0 | throwError "missing sparse caller"
  let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
  let some ⟨_,info⟩ := definition? env n us.length | throwError "missing definition"
  let Γ := [Slot.value .nat,.value (.record ``Op.add 1 (.cons .nat (.cons .nat .nil)))]
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
  let some x := Select.guarded (e := d.value.getLambdaBody) next Γ info args source .empty
    | throwError "failed to enter a matcher with a local fallback"
  let .cases _ _ _ arms := x.code | throwError "missing dispatch"
  unless arms.size == 3 do throwError "missing dynamic branches"

noncomputable def forward (op : Op) (f : Nat → Nat → Nat) (k : Nat → Nat) : Nat :=
  subset op f k

noncomputable def forwarded (op : Op) (n : Nat) : Nat :=
  forward op (fun x y => x * 10 + y + n) (fun x => n + x + 4)

def dispatchOp (op : Op) (f : Nat → Nat → Nat) : Nat → Nat :=
  Op.casesOn (motive := fun _ => Nat → Nat) op (fun n => n)
    (fun x y n => f x y + n) (fun x n => x + n)

def dispatchSwapped (op : Op) (f : Nat → Nat → Nat) (n : Nat) : Nat :=
  dispatchOp op (fun x y => f y x) n

def delegated (op : Op) (n : Nat) : Nat :=
  dispatchSwapped op (fun x y => x * 10 + y + n) n

noncomputable def process (op : Op) (f : Nat → Nat → Nat → Nat) :
    (Nat → Nat → Nat) → Nat → Nat :=
  Op.rec (motive := fun _ => (Nat → Nat → Nat) → Nat → Nat)
    (fun k => k Nat.zero) (fun x y _ => f x y) (fun _ k => k Nat.zero) op

noncomputable def over (op : Op) (n : Nat) : Nat :=
  process op (fun x y z => x * 10 + y + z) (fun x z => z + x + 7) n

theorem witness (n : Nat) : n = n := rfl

def finalProof (op : Op) (n : Nat) : Nat :=
  Op.casesOn (motive := fun _ => n = n → Nat) op (fun _ => n)
    (fun x y _ => x * 10 + y + n) (fun x _ => x + n) (witness n)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let op := ScalarType.record ``Op.add 1 (.cons .nat (.cons .nat .nil))
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
  let pair := Slot.value (.record ``Prod.mk 0 (.cons op (.cons .nat .nil)))
  for name in [``projected, ``forwarded, ``delegated, ``over, ``finalProof] do
    let Γ := if name == ``projected then [pair] else [.value .nat, .value op]
    let some ⟨d,_⟩ := definition? env name 0 | throwError "missing call {name}"
    let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
    let some ⟨_,info⟩ := definition? env n us.length | throwError "missing definition"
    let some x := Select.guarded (e := d.value.getLambdaBody) next Γ info args source .empty
      | throwError "failed to enter a match in {name}"
    unless x.code matches .cases ``Op _ _ #[_,_,_] do throwError "missing dispatch in {name}"

noncomputable def computed (op : Op) (f : Nat → Nat → Nat) : (Nat → Nat) → Nat :=
  Op.rec (motive := fun _ => (Nat → Nat) → Nat)
    (fun k => k (Nat.succ 0)) (fun x y _ => f x y) (fun x k => k (Nat.succ x)) op

noncomputable def ignoreField (op : Op) (n : Nat) : Nat :=
  computed op (fun x y => x * 10 + y + n) (fun _ => n + 4)

noncomputable def demandField (op : Op) (n : Nat) : Nat :=
  computed op (fun x y => x * 10 + y + n) (fun x => n + x + 4)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨d,_⟩ := definition? env ``ignoreField 0 | throwError "missing sparse caller"
  let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
  let some ⟨_,info⟩ := definition? env n us.length | throwError "missing definition"
  let Γ := [Slot.value .nat,.value (.record ``Op.neg 2 (.cons .nat .nil))]
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
  let some _ := Select.guarded (e := d.value.getLambdaBody) next Γ info args source .empty
    | throwError "failed to enter a matcher with an ignored computed argument"
  let both := ScalarType.choice (.record ``Op.empty 0 .nil)
    (.choice (.record ``Op.add 1 (.cons .nat (.cons .nat .nil))) (.record ``Op.neg 2 (.cons .nat .nil)))
  let some x := Select.guarded (e := d.value.getLambdaBody) next [.value .nat, .value both] info
      args source .empty | throwError "failed to compile the mixed-arity fallback"
  unless x.code matches .cases ``Op _ _ #[.letE .erased _,_,_] do
    throwError "missing padding for the nullary fallback"

def threeTags (n : Nat) : Op :=
  if n == 0 then .empty else if n == 1 then .neg n else .add n n

noncomputable def withComputed (n : Nat) : Nat :=
  computed (if n == 0 then .neg n else .add n n) (fun x y => x * 10 + y) (fun _ => n + 4)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨d,_⟩ := definition? env ``withComputed 0 | throwError "missing computed caller"
  let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
  let some ⟨_,info⟩ := definition? env n us.length | throwError "missing definition"
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
  let some x := Select.guarded (e := d.value.getLambdaBody) next [.value .nat] info args source .empty
    | throwError "failed to enter a matcher with a computed subject"
  unless x.code matches .cases ``Op _ _ #[_,_,_] do throwError "missing computed dispatch"

inductive Node where
  | payload (a b : Nat)
  | seq (xs : List Node)

def visit (x : Node) (payload : Nat → Nat → Nat) (seq : List Node → Nat) : Nat :=
  Node.casesOn x payload seq

def callVisit (x : Node) (bias : Nat) :=
  visit x (fun a b => a + 10*b + bias) (fun xs => xs.length + bias)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨_,info⟩ := definition? env ``visit 0 | throwError "missing nested match wrapper"
  let some ⟨d,_⟩ := definition? env ``callVisit 0 | throwError "missing nested caller"
  let ⟨.const n us,args,source⟩ := site d.value.getLambdaBody [] | throwError "expected a constant"
  if h : n = ``visit ∧ us.length = 0 then
    let row := Slot.value (.record ``Node.payload 0 (.cons .nat (.cons .nat .nil)))
    let next := lower (env := env) {nums := numerals env, dec := decisions env} 2048
    let some x := Select.staged (e := d.value.getLambdaBody) next [.value .nat,row] info args
        (fun ρ => by
          rw [← h.1, ← h.2]
          exact source ρ) .empty
      | throwError "failed to enter a matcher for a nested inductive type"
    unless x.code matches .cases ``Node _ _ #[_,_] do throwError "missing nested dispatch"
  else throwError "unexpected nested caller"

run_cmd Elab.Command.liftTermElabM do
  for (term,expected) in [
      (← `(decide (callVisit (.payload 2 3) 4 = 36)), LBool.true),
      (← `(decide (callVisit (.payload 2 3) 4 = 27)), .false),
      (← `(decide (callVisit (.seq [.payload 2 3]) 7 = 8)), .true),
      (← `(decide (withFallback (.add 2 3) 4 = 27)), LBool.true),
      (← `(decide (withFallback (.add 2 3) 4 = 36)), .false),
      (← `(decide (projected (.add 2 3, 4) = 27)), .true),
      (← `(decide (projected (.neg 5, 6) = 5)), .false),
      (← `(decide (forwarded (.add 2 3) 4 = 27)), .true),
      (← `(decide (forwarded (.add 2 3) 4 = 36)), .false),
      (← `(decide (delegated (.add 2 3) 4 = 40)), .true),
      (← `(decide (delegated (.add 2 3) 4 = 31)), .false),
      (← `(decide (delegated (.neg 7) 4 = 11)), .true),
      (← `(decide (delegated .empty 4 = 4)), .true),
      (← `(decide (forwarded .empty 4 = 8)), .true),
      (← `(decide (over (.add 2 3) 4 = 27)), .true),
      (← `(decide (over (.add 2 3) 4 = 36)), .false),
      (← `(decide (over .empty 4 = 11)), .true),
      (← `(decide (finalProof (.add 2 3) 4 = 27)), .true),
      (← `(decide (finalProof (.add 2 3) 4 = 36)), .false),
      (← `(decide (finalProof .empty 4 = 4)), .true),
      (← `(decide (withFallback .empty 4 = 8)), .true),
      (← `(decide (withComputed 0 = 4)), .true),
      (← `(decide (withComputed 2 = 22)), .true),
      (← `(decide (withComputed 2 = 6)), .false),
      (← `(decide (ignoreField (.neg 5) 6 = 10)), .true),
      (← `(decide (ignoreField (threeTags 0) 6 = 10)), .true),
      (← `(decide (ignoreField (threeTags 1) 6 = 10)), .true),
      (← `(decide (ignoreField (threeTags 2) 6 = 28)), .true),
      (← `(decide (demandField (threeTags 0) 6 = 11)), .true),
      (← `(decide (demandField (threeTags 1) 6 = 12)), .true),
      (← `(decide (demandField (.neg 5) 6 = 10)), .false),
      (← `(decide (demandField (.neg 5) 6 = 16)), .true),
      (← `(decide (withFallback (.neg 5) 6 = 10)), .true),
      (← `(decide (direct (.add 2 3) 4 = 27)), LBool.true),
      (← `(decide (direct (.add 2 3) 4 = 36)), .false),
      (← `(decide (direct .empty 4 = 4)), .true),
      (← `(decide (total ⟨.add 2 3, 5⟩ 7 = 242)), LBool.true),
      (← `(decide (total ⟨.add 2 3, 5⟩ 7 = 332)), .false),
      (← `(decide (total ⟨.empty, 5⟩ 7 = 12)), .true),
      (← `(decide (total ⟨.neg 9, 5⟩ 7 = 21)), .true),
      (← `(decide (callDelayed (.add 2 3) 7 4 = 2347)), .true),
      (← `(decide (callDelayed (.add 2 3) 7 4 = 2374)), .false),
      (← `(decide (callDelayed (.neg 9) 7 4 = 27)), .true),
      (← `(decide (callDelayed .empty 7 4 = 18)), .true),
      (← `(decide (localFields ⟨.empty, 3⟩ 4 = 7)), .true),
      (← `(decide (localFields ⟨.add 1 2, 3⟩ 4 = 2314)), .true),
      (← `(decide (localFields ⟨.add 1 2, 3⟩ 4 = 1234)), .false),
      (← `(decide (localFields ⟨.neg 9, 3⟩ 4 = 16)), .true),
      (← `(decide (choose (.add 2 3) 7 4 = 9)), .true),
      (← `(decide (choose (.add 2 3) 7 4 = 11)), .false),
      (← `(decide (choose (.neg 9) 7 4 = 20)), .true),
      (← `(decide (choose .empty 7 4 = 11)), .true),
      (← `(decide (scoreLive (.flag true) 15 = 15)), .true),
      (← `(decide (scoreLive (.pair (2,7)) 5 = 6)), .true),
      (← `(decide (scoreLive (.pair (2,7)) 5 = 5)), .false),
      (← `(decide (score (.flag false) 15 = 15)), .true),
      (← `(decide (score (.pair (2,7)) 5 = 5)), .true),
      (← `(decide (score (.count 4) 6 = 6)), .false),
      (← `(decide (score (.count 4) 6 = 10)), .true),
      (← `(decide (consume (.add 2 3) = 23)), LBool.true),
      (← `(decide (consume (.add 2 3) = 32)), .false),
      (← `(decide (consume .empty = 0)), .true)] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Elab.Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "unexpected result for {e}"

end Lean.Kernel.VM.Core.SelectTests
