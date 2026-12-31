module
meta import all Lean.Kernel.VM.Spec
meta import Lean
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.Core.DirectMinor
meta import all Lean.Kernel.VM.Core.Beta
meta import all Lean.Kernel.VM.Core.Eliminator
meta import all Lean.Kernel.VM.Core.Cases
meta import all Lean.Kernel.VM.Core.Layout
meta import all Lean.Kernel.VM.Core.Branch
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Definition
meta import all Lean.Kernel.VM.Refinement.NatCode
meta import all Lean.Kernel.VM.Refinement.Nat

/-! Check generated matchers, direct recursor applications and nested cases. -/

namespace Lean.Kernel.VM.Core.CasesTests
open Lean Meta Elab Command

run_cmd do
  let p : Program := ⟨#[],.erased,fun _ _ => none,{},fun _ _ _ _ s => s⟩
  let s : Store := { left := 16, state := {} }
  let code := Code.cases `Example (.var 0) #[`a,`b] #[.lit (.natVal 1),.var 1]
  for (tag,n) in [(0,1),(1,8)] do
    let env := #[Value.ctor .anonymous tag #[.nat 8]]
    let (.nat m,_) := eval p 50 env code s | throwError "expected selection by constructor tag"
    unless m == n do throwError "wrong constructor field"

run_cmd do
  let env := (← getEnv).toKernelEnv
  unless forwardHead env (mkConst ``Nat.rec) matches some .immediate do
    throwError "missed a direct recursor"
  unless forwardHead env (mkConst ``Nat.casesOn) matches some .single do
    throwError "missed casesOn"
  unless forwardHead env (mkConst ``Quot.lift) matches some .inlineOnly do
    throwError "classified a quotient as a recursor"
  unless forwardHead env (mkConst ``Nat.zero) matches .none do
    throwError "a constructor must not be forwarded"

run_cmd do
  for (size, tags, ok) in [
      (0, [], true), (3, [0,2,1], true), (3, [2,0,2], false), (3, [3], false),
      (130, [129,0,64], true), (130, [0,64,129,64], false),
      (256, (List.range 256).reverse, true), (256, (List.range 256) ++ [0], false)] do
    unless uniqueTags size id tags == ok do
      throwError "wrong duplicate tag check for {tags}"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some (.recInfo r) := env.find? ``Nat.rec | throwError "expected Nat.rec"
  let call := mkConst ``Nat.rec (r.levelParams.map Level.param)
  let some base := r.rules.find? (·.ctor == ``Nat.zero) | throwError "expected zero case"
  let some step := r.rules.find? (·.ctor == ``Nat.succ) | throwError "expected successor case"
  if recursive env r base call then throwError "the base case used an unrelated recursive rule"
  unless recursive env r step call do throwError "missed a recursive call"
  if recursive env r step (mkConst ``Nat.rec [.zero]) then throwError "confused two recursor instances"
  let dom := mkLambda `x .default call (mkBVar 0)
  if recursive env r {base with rhs := dom} call then throwError "a binder type introduced a recursive call"

inductive Indexed : Nat → Type where
  | left : Indexed 0
  | right : Indexed 1

run_cmd do
  let env := (← getEnv).toKernelEnv
  for n in [``Bool.rec, ``Prod.rec, ``List.rec, ``Indexed.rec] do
    let some (.recInfo r) := env.find? n | throwError "expected recursor"
    let fn := mkConst n (r.levelParams.map Level.param)
    let args := (List.range r.getMajorIdx).map mkBVar
    let head := mkAppN fn args.toArray
    let major := mkBVar 123
    if (recursorSite env head).isSome then throwError "accepted a missing major premise"
    for tail in [[], [mkBVar 42], [mkBVar 98, mkBVar 55]] do
      let e := mkAppN (mkApp head major) tail.toArray
      let some result := recursorSite env e | throwError "missing eliminator for {e}"
      let before := args.take r.getFirstIndexIdx
      unless result.major == major && result.before == before && result.after == tail &&
          result.prefix.val == before.reverse.toArray && result.motive? == before[r.numParams]? do
        throwError "misplaced a recursor operand for {n}"

inductive Op where
  | none
  | inc (x : Nat)
  | dec (x : Nat)
  | sum (x y : Nat)
  | diff (x y : Nat)

run_cmd do
  let tag := mkApp (mkConst ``Op.ctorIdx) (mkBVar 0)
  let mkMotive := fun a b => mkLambda `t .default (mkConst ``Op) <|
    mkForall `h .default (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) a b) (mkConst ``Nat)
  let select := fun a b => guardedTag ``Op (mkMotive a b)
  unless select (mkRawNatLit 2) tag == some 2 &&
      select (mkRawNatLit 3) (mkApp (mkConst ``Bool.ctorIdx) (mkBVar 0)) == none &&
      select (mkRawNatLit 1) (mkApp (mkConst ``Op.ctorIdx) (mkBVar 1)) == none &&
      select (mkBVar 1) tag == none do
    throwError "incorrect constructor index in recursor motive"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let arg := mkBVar 0
  let ty := mkForall `x .default (mkConst ``Op) <|
    mkForall `h .default (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat)
      (mkApp (mkConst ``Op.ctorIdx) arg) (mkRawNatLit 0)) (mkConst ``Nat)
  let classify := fun ctor tag n xs =>
    tagGuard env [.value (.record ctor tag .nil)] n xs
  unless (classify ``Op.none 0 ty [arg,arg] matches .ordinary) &&
      (classify ``Op.inc 1 ty [arg] matches .ordinary) &&
      (classify ``Bool.true 1 ty [arg,arg] matches .ordinary) &&
      (classify ``Op.inc 1 ty [arg,arg] matches .conflict) do
    throwError "incorrect pruning of a constructor equality"
  let tags := mkForall `x .default (mkConst ``Op) <|
    mkForall `h .default (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat)
      (mkApp (mkConst ``Op.ctorIdx) (mkBVar 1)) (mkApp (mkConst ``Op.ctorIdx) arg)) (mkConst ``Nat)
  unless (classify ``Op.none 0 tags [arg,arg] matches .split) &&
      (classify ``Bool.false 0 tags [arg,arg] matches .ordinary) do
    throwError "incorrect specialization of equal tags"

run_cmd do
  let rhs := mkApp2 (mkBVar 2) (mkBVar 1) (mkBVar 0)
  unless (DirectMinor.matchFields 0 2 rhs).isSome &&
      (DirectMinor.matchFields 0 2 (mkApp2 (mkBVar 2) (mkBVar 0) (mkBVar 1))).isNone &&
      (DirectMinor.matchFields 0 2 (mkApp2 (mkBVar 2) (mkBVar 1) (mkBVar 1))).isNone &&
      (DirectMinor.matchFields 0 2 (mkBVar 2)).isNone do
    throwError "incorrect recursor field order"

run_cmd do
  let env := (← getEnv).toKernelEnv
  match lookup : (Decls.kernel env).find? ``List.rec with
  | some (.recInfo r) =>
    let lam := fun e => mkLambda `x .default (mkConst ``Nat) e
    let row : Row := ⟨``List.cons,1,.cons .nat (.cons (.list .nat) .nil)⟩
    let inspect := fun body => do
      let args := [mkConst ``Nat,lam (mkConst ``Nat),mkRawNatLit 0,lam (lam (lam body)),mkBVar 0]
      let us := r.levelParams.map fun _ => .zero
      let fn := mkConst ``List.rec us
      let elim ← eliminator (e := args.foldl Expr.app fn) us.length lookup args
        (fun ρ => readApps ρ fn args)
      let arm ← DirectMinor.branch elim row ⟨elim.before.reverse.toArray,rfl⟩
      return arm.val
    unless inspect (mkBVar 2) == some (mkBVar 1) &&
        inspect (mkBVar 3) == some (mkBVar 2) &&
        inspect (lam (mkBVar 4)) == some (lam (mkBVar 3)) &&
        (inspect (mkBVar 0)).isNone && (inspect (lam (mkBVar 1))).isNone do
      throwError "incorrect handling of a trailing recursive argument"
  | _ => throwError "missing List.rec"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  match lookup : (Decls.kernel env).find? ``Ordering.rec with
  | some (.recInfo r) =>
    let ty ← mkArrow (mkConst ``True) (mkConst ``Nat)
    let minor := mkLambda `k .default ty (mkApp (mkBVar 0) (mkConst ``True.intro))
    let k := mkLambda `h .default (mkConst ``True) (mkBVar 1)
    let motive := mkLambda `b .default (mkConst ``Ordering) (← mkArrow ty (mkConst ``Nat))
    let other := mkLambda `k .default ty (mkRawNatLit 0)
    let args := [motive,minor,other,minor,mkConst ``Ordering.lt,k]
    let us := r.levelParams.map fun _ => .succ .zero
    let fn := mkConst ``Ordering.rec us
    let some elim := eliminator (e := args.foldl Expr.app fn) us.length lookup args
      (fun ρ => readApps ρ fn args) | throwError "expected Ordering.rec"
    let row : Row := ⟨``Ordering.lt,0,.nil⟩
    let some arm := DirectMinor.branch elim row ⟨elim.before.reverse.toArray,rfl⟩
      | throwError "expected continuation in minor"
    unless arm.val == mkBVar 0 do throwError "did not apply the continuation"
    let rows := [row,⟨``Ordering.eq,1,.nil⟩,⟨``Ordering.gt,2,.nil⟩]
    let some ⟨arms,_⟩ := prepare elim false ⟨elim.before.reverse.toArray,rfl⟩ rows
      | throwError "expected three rows"
    let count : Lower env := fun _ _ ds =>
      some (.scalar (ds.push default) .erased .erased (.push _) fun _ _ _ => .erased)
    let some t := table count none elim [.value .nat] elim.names.size rfl arms .empty
      | throwError "failed to compile the table"
    unless t.decls.size == 2 do throwError "compiled an identical body twice"
    let fs := Refinement.FieldTypes.cons .nat .nil
    let x : Output env (Refinement.Cases.frame [] fs true) (mkBVar 0) .empty := .erased
    let prev : Recent env [] .empty := ⟨[⟨fs,mkBVar 0,x.code,x.result⟩],by
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact x.sound⟩
    unless (Previous.check (.cons .bool .nil) (mkBVar 0) 8 prev).isNone do
      throwError "reused a branch with a different layout"
  | _ => throwError "missing Ordering.rec"

def adjust (n : Nat) (k : Op) : Nat :=
  match k with
  | .none => n
  | .inc a => a + n
  | .dec a => a - n
  | .sum a b => n + (a + b)
  | .diff a b => n + (a - b)

noncomputable def direct (n : Nat) (k : Op) :=
  Op.rec (motive := fun _ => Nat) n (fun x => n+x) (fun x => n-x)
    (fun x y => n + 4*x + y) (fun x y => n + x - y) k

noncomputable def leftover (n : Nat) (k : Op) :=
  Op.rec (motive := fun _ => Nat → Nat) (fun x => x) Nat.add Nat.sub
    (fun a b m => a + b + m) (fun a b m => a - b + m) k n

noncomputable def sparse (n : Nat) :=
  let k := if n == 0 then Op.diff 13 3 else if n == 1 then Op.none else Op.inc 5
  Op.rec (motive := fun _ => Nat) 8 (fun x => n+x) (fun x => n-x)
    (fun x y => n + 4*x + y) (fun x y => n + x - y) k

def mixed (i n : Nat) : Nat :=
  adjust n (if i == 0 then .none else if i == 1 then .inc 3 else
    if i == 2 then .dec 10 else if i == 3 then .sum 5 7 else .diff 16 6)

inductive Color where
  | red | green | blue

noncomputable def choose (c : Color) : Nat → Option Nat :=
  Color.rec (motive := fun _ => Nat → Option Nat)
    (fun _ => none) (fun n => some (n+1)) (fun n => some (n+2)) c

def consume (f : Nat → Option Nat) (k : Nat) : Nat :=
  (f k).getD 0 + (f (k+1)).getD 0

def kind (k : Nat) : Color :=
  if k == 0 then .red else if k == 1 then .green else .blue

def index : Color → Nat
  | .red => 3
  | .green => 5
  | .blue => 7

inductive Action where
  | stop
  | apply (f : Nat → Nat) (x : Nat)
  | count (n : Nat)

def perform : Action → Nat
  | .stop => 0
  | .apply f x => f x
  | .count x => Nat.succ x

noncomputable def onColor (c : Color) (a b : Nat) := Color.rec (motive := fun _ => Nat) a b 9 c

def head (xs : List Nat) : Nat :=
  match xs with
  | [] => 9
  | x :: _ => x

def combine (x : Option (Sum Bool Nat)) : Nat :=
  match x with
  | none => 0
  | some (.inl false) => 1
  | some (.inl true) => 2
  | some (.inr n) => n

def floorPred (x : Nat) : Nat := match x with
  | 0 => 0
  | n+1 => n

def shift (x : Nat) (m : Option Nat) : Nat :=
  match m with
  | some n => Nat.add n x
  | none => x

noncomputable def ignoreStep (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k _ => Nat.succ k) n

noncomputable def selectColor (c d : Color) : Nat :=
  Color.rec (motive := fun _ => Color → Nat) (fun _ => 0) index (fun _ => 2) c d

opaque missing : Nat

def takeFirst : List Nat → Nat
  | [] => missing
  | x::_ => x

def onEmpty : List Nat → Nat
  | [] => 1
  | x::_ => x + missing

def safeHead (xs : {xs : List Nat // xs.length = 1}) : Nat :=
  match xs with
  | ⟨x :: _, _⟩ => x

def keep (c : Bool) (x : Nat) := if c then x else missing + x

def unpackInt (x : Int) : Nat :=
  match x with
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

inductive Nested where
  | leaf (n : Nat)
  | branch (xs : List Nested)
  | skip | skip2 | skip3 | skip4 | skip5

def children (t : Nested) : Nat :=
  match _h : t with
  | .branch xs => xs.length
  | _ => 0

def score (op : Op) :=
  if h : op.ctorIdx = 0 then Op.none.elim (motive := fun _ => Nat) op h 5
  else if h : op.ctorIdx = 1 then Op.inc.elim (motive := fun _ => Nat) op h (·+1)
  else if h : op.ctorIdx = 3 then Op.sum.elim (motive := fun _ => Nat) op h Nat.add
  else 0

def tag (n : Nat) : Op :=
  if n == 0 then .none else if n == 1 then .inc n else .sum n 9

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(index .red = 3), LBool.true),
      (← `(consume (choose (kind 0)) 7 = 0), .true),
      (← `(consume (choose (kind 1)) 7 = 17), .true),
      (← `(consume (choose (kind 2)) 7 = 17), .false),
      (← `(children (.leaf 8) = 0), .true),
      (← `(children (.branch [.leaf 2, .leaf 3]) = 2), .true),
      (← `(children (.branch [.leaf 3]) = 0), .false),
      (← `(index .green = 5), .true),
      (← `(sparse 0 = 10), .true),
      (← `(sparse 1 = 8), .true),
      (← `(sparse 2 = 7), .true),
      (← `(sparse 2 = 8), .false),
      (← `(mixed 0 2 = 2), .true),
      (← `(direct 10 .none = 10), .true),
      (← `(direct 10 (.inc 3) = 13), .true),
      (← `(direct 10 (.sum 2 3) = 21), .true),
      (← `(direct 10 (.sum 2 3) = 24), .false),
      (← `(direct 10 (.diff 2 3) = 9), .true),
      (← `(leftover 10 (.sum 2 3) = 15), .true),
      (← `(mixed 1 4 = 7), .true),
      (← `(mixed 2 4 = 7), .false),
      (← `(mixed 3 2 = 14), .true),
      (← `(mixed 4 2 = 14), .false),
      (← `(index .blue = 3), .false),
      (← `(perform .stop = 0), .true),
      (← `(perform (.apply (fun x => Nat.succ x) 9) = 10), .true),
      (← `(perform (.count 3) = 4), .true),
      (← `(selectColor .green .blue = 7), .true),
      (← `(selectColor .red .blue = 0), .true),
      (← `(onColor .red 11 13 = 11), .true),
      (← `(onColor .green 11 13 = 11), .false),
      (← `(onColor .blue 11 13 = 9), .true),
      (← `(head [] = 9), .true),
      (← `(takeFirst [2,3] = 2), .true),
      (← `(takeFirst [2,3] = 3), .false),
      (← `(takeFirst [] = 2), .undef),
      (← `(onEmpty [] = 1), .true),
      (← `(onEmpty [1] = 1), .undef),
      (← `(safeHead ⟨[13],rfl⟩ = 13), .true),
      (← `(keep true 2 = 2), .true),
      (← `(keep false 2 = 2), .undef),
      (← `(head [2,3] = 2), .true),
      (← `(combine none = 0), .true),
      (← `(combine (some (.inl true)) = 2), .true),
      (← `(combine (some (.inl false)) = 2), .false),
      (← `(combine (some (.inr 3)) = 3), .true),
      (← `(shift 11 (some 6) = 17), .true),
      (← `(shift 12 none = 12), .true),
      (← `(score (tag 0) = 5), .true),
      (← `(score (tag 1) = 2), .true),
      (← `(score (tag 2) = 11), .true),
      (← `(score (tag 2) = 8), .false),
      (← `(unpackInt (3 - 10) = 13), .true),
      (← `(unpackInt (3 - 10) = 15), .false),
      (← `(unpackInt (10 - 3) = 14), .true),
      (← `(unpackInt 0 = 0), .true),
      (← `(((13 : Int) >>> 2) = 3), .true),
      (← `(((-13 : Int) >>> 2) = -4), .true),
      (← `(floorPred 2 = 1), .true),
      (← `(floorPred 0 = 0), .true),
      (← `(ignoreStep 200 = 200), .true)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"

noncomputable def known (m n : Nat) :=
  let m := m + 1
  let n := n + 1
  Op.rec (motive := fun _ => Nat → Nat) (fun x => x) Nat.add Nat.sub
    (fun a b c => a + b + c) (fun a b c => a - b + c) (.diff m n) 3

run_cmd liftTermElabM do
  for (term, expected) in [(← `(known 8 3 == 8),LBool.true),(← `(known 3 8 == 8),.false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    if p.val.decls.any (·.name == ``Op.diff) then logError "rebuilt the known constructor"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"incorrect result {evaluate env e} for {e}"

def chain (n : Nat) : Bool :=
  if _h : n = 0 then true else
  if _h : n = 1 then false else
  if h : n < 3 then [false, true, true][n]'(by simpa using h) else false

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (n, expected) in [(0,LBool.true),(1,.false),(2,.true),(3,.false)] do
    let e := mkApp (mkConst ``chain) (mkRawNatLit n)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      throwError "incorrect branch for {n}"
  let .defnInfo d ← getConstInfo ``chain | throwError "expected definition"
  let #[_,p,inst,_,no] := d.value.getLambdaBody.getAppArgs | throwError "expected conditional"
  let pf := mkApp2 (mkConst ``Decidable.reflects_decide) p inst
  let nested : Lower env := fun Γ _ _ =>
    if Γ matches .value .erased :: _ then some .erased else none
  let some _ := arm nested (some .bool) [.value .nat] (.app no pf) .empty
    | throwError "substituted through the nested conditional"

inductive Branching where
  | leaf
  | node (xs : List Branching)

noncomputable def sizeTest (x : Branching) : Bool := sizeOf x == 1

run_cmd do
  let env := (← getEnv).toKernelEnv
  let e := mkApp (mkConst ``sizeTest) (mkConst ``Branching.leaf)
  let some p := compile env e 1024 | throwError "could not compile nested size"
  unless p.val.decls.any (·.name == ``Branching._sizeOf_1) do
    throwError "unfolded the unary recursor at the call site"
  unless evaluate env e == .true && Spec.evalBool (.kernel env) e 10000 == .true do
    throwError "incorrect size for a leaf"

end Lean.Kernel.VM.Core.CasesTests
