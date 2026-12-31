module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-!
Test higher-order code generation together with scalar primitives. Include
incorrect binder annotations and argument shapes in raw input expressions.
-/

namespace Lean.Kernel.VM.Core.Tests
open Lean

opaque unavailable : Nat

run_cmd do
  let env := (← getEnv).toKernelEnv
  let check := fun (e : Expr) (out : LBool) => do
    let result := evaluate env e 1000
    unless result == out do
      throwError "expected {out}, got {result} for {e}"
    if out != .undef then
      let spec := Spec.evalBool (.kernel env) e 1000
      unless spec == out do
        throwError "expected {out}, got {spec} from the specification for {e}"
  let t := mkConst ``Bool.true
  let f := mkConst ``Bool.false
  let nat := mkConst ``Nat
  let boolean := mkConst ``Bool
  let arrow := fun (a b : Expr) => Expr.forallE .anonymous a b .default
  let lam := fun (d b : Expr) => Expr.lam `x d b .default
  let bind := fun (d a b : Expr) => Expr.letE `x d a b false
  let v := Expr.bvar
  let app := Expr.app
  let n := mkRawNatLit
  let eq := mkApp2 (mkConst ``Nat.beq)
  let add := mkApp2 (mkConst ``Nat.add)
  let succ := mkApp (mkConst ``Nat.succ)
  let id := lam boolean (v 0)
  let choose := lam boolean (lam boolean (v 1))
  let call := lam (arrow boolean boolean) (lam boolean (app (v 1) (v 0)))
  let twice := lam (arrow nat nat) (lam nat (app (v 1) (app (v 1) (v 0))))
  let plus3 := lam nat (add (v 0) (n 3))
  for (x,y,want) in [(2,8,LBool.true),(5,5,.true),(3,1,.false)] do
    let p := mkApp2 (mkConst ``Nat.LE) (n x) (n y)
    let d := mkApp2 (mkConst ``Nat.decLe) (n x) (n y)
    let value := mkApp2 (mkConst ``Decidable.decide) (v 0) d
    check (bind (mkSort .zero) p value) want
    check (bind boolean (mkApp2 (mkConst ``Decidable.decide) p d) (v 0)) want
  let proof := mkConst ``True
  let forwarded := app (app (lam nat (v 1)) (n 1)) (mkConst ``True.intro)
  check (bind (arrow proof boolean) (lam proof t) forwarded) .true
  check (bind (arrow proof boolean) (lam proof f) forwarded) .false
  check (app id t) .true
  check (app (app choose t) f) .true
  check (app (app call id) f) .false
  check (app (app call (app choose t)) f) .true
  check (bind boolean f (bind (arrow boolean boolean) (lam boolean (v 1)) (app (v 0) t))) .false
  check (bind (arrow boolean boolean) (app choose t) (bind boolean f (app (v 1) (v 0)))) .true
  check (app (lam boolean (app (app choose (v 0)) f)) t) .true
  check (app (lam nat t) (n 17)) .true
  let u := mkConst ``unavailable
  check (app (lam nat t) u) .true
  check (app (lam (mkConst ``True) f) (mkConst ``True.intro)) .false
  check (app (app (lam nat (lam nat (eq (v 1) (n 3)))) (n 3)) u) .true
  check (app (app (lam nat (lam nat (eq (v 0) (n 3)))) u) (n 4)) .false
  check (app (app (lam nat (lam nat (eq (v 1) (n 3)))) u) (n 3)) .undef
  check (app (app (lam nat (lam nat (eq (v 0) (n 3)))) (n 3)) u) .undef
  check (eq (app (app twice plus3) (n 1)) (n 7)) .true
  check (eq (app (app twice plus3) (n 1)) (n 9)) .false
  check (eq (app (app twice (lam nat (succ (v 0)))) (n 4)) (n 6)) .true
  check (bind nat (n 5) (app (lam nat (eq (v 1) (v 0))) (n 5))) .true
  check (app (lam nat (eq (v 0) (n 5))) f) .undef
  check (app (lam boolean (eq (v 0) (n 5))) (n 5)) .undef
  check (app call plus3) .undef
  check (app (app call plus3) f) .undef
  check (app (lam boolean (v 1)) t) .undef
  check (app t f) .undef
  check id .undef
  check (app (lam nat (app (v 0) (v 0))) (lam nat (app (v 0) (v 0)))) .undef

def dependent (b : Bool) : Type := if b then Nat else Bool
def unary {α : Type} (f : α → Option α) (x : α) := (f x).isSome
def binary {α : Type} (f : α → Nat → α × Nat) (x : α) := (f x 5).2

def visit {α : Type} (x : Except Nat α) (next : α → Nat) :=
  match x with
  | .error e => e
  | .ok a => next a

def after {α : Type} (k : α → Nat) (x : Option α) : Nat :=
  match x with | none => 0 | some v => k v

def runAfter (x : Option (dependent true)) : Nat := after (fun a => Nat.succ a) x

def runBefore (x : Option (dependent true)) : Nat :=
  let v := if x.isSome then x else none
  Option.elim v 0 (fun a => Nat.succ a)

inductive Nested where
  | leaf (n : Nat)
  | branch (xs : List Nested)

structure Item where
  id : Nat
  children : Option (List Nested)

def labels (xs : List Item) (i : Nat) :=
  Option.map (fun x => x.id + 1) xs[i]?

def nextHidden (x : dependent true) : Nat := Nat.succ x
def withProof (k : dependent true → Nat) : Nat :=
  (fun (_ : True) => (fun (n : Nat) (f : dependent true → Nat) => f n) 3)
    True.intro k

def withValue (n : Nat) : Nat :=
  (fun x => (fun (a b : Nat) => a + b) x) (n+1) n

def feed {α : Type} (f : α → Nat) (x : α) := f x

def applyTwice (f : Nat → Nat) (x : Nat) := f (f x)
def bump (x : Nat) := Nat.succ x
def addK (k : Nat) (x : Nat) := Nat.add k x
def first (p _q : Bool) : Bool := p
def useMethod (op : Nat → Nat → Nat) (x : Nat) := op x 3
def inc : Nat → Nat := fun n => Nat.succ n
structure Bundle (α : Type) where
  value : α
  count : Nat

def readBundle (wrap : Bundle (List Nat) → Option (Bundle (List Nat))) (xs : List Nat) : Nat :=
  match wrap ⟨xs, 1⟩ with
  | none => 0
  | some b => b.count + b.value.headD 0

def fromBundle {α : Type} (b : Bundle α) : Nat :=
  let get := fun (x : Bundle α) => x.count
  get b + get b

def nested (k : Nat) := let f := addK k; applyTwice f 2

structure Ops where
  number : Nat
  apply : Nat → Nat

def ops (x : Nat) : Ops := ⟨x, addK x⟩
def select (o : Ops) : Nat → Nat := o.apply

def binaryIf (n : Nat) : Nat → Nat → Nat :=
  if n = 0 then fun a b => a + b else fun a b => a - b

def binaryDif (n : Nat) : Nat → Nat → Nat :=
  if _h : n = 0 then fun a b => a - b else fun a b => a + b

def selectFn (n : Nat) : Nat → Nat :=
  match n with
  | 0 => fun a => a + 3
  | _ => fun a => n + a

def byIndex : Fin 2 → Fin 2 → Nat → Nat → Nat
  | 0, 0 => fun a _ => a
  | 1, 1 => fun _ b => b
  | _, _ => fun a b => a + b

open Lean Meta Elab Command
def poly (α : Type) (x : α) := x
def discard (_ : Nat) := true
opaque unknownOp : Nat → Nat
def hiddenOp (n : Nat) := unknownOp n

opaque unknownTest : Bool

opaque missingOption : Nat → Option Nat

def hasValue (f : Nat → Option Nat) : Bool := (f 7).isSome

-- Callback branches can return different constructors. Compile each suffix
-- once, even when the unused callback is unavailable.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let yes ← instantiateMVars (← Term.elabTermAndSynthesize (← `(fun x : Nat => some x)) none)
  let no ← instantiateMVars (← Term.elabTermAndSynthesize (← `(fun _ : Nat => (none : Option Nat))) none)
  for term in [
      (← `(fun g h : Nat → Option Nat => if true then g else h)),
      (← `(fun g h : Nat → Option Nat => cond true g h)),
      (← `(fun g h : Nat → Option Nat =>
        Bool.rec (motive := fun _ => Nat → Option Nat) g h false)),
      (← `(fun g h : Nat → Option Nat => if _ : True then g else h))] do
    let expr ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let body := expr.bindingBody!.bindingBody!
    for (selected,other,expected) in [
        (no,yes,LBool.false),(yes,no,.true),
        (yes,mkConst ``missingOption,.true),(mkConst ``missingOption,yes,.undef)] do
      let mut g := selected
      for _ in [:16] do g := body.instantiateRev #[g,other]
      let e := mkApp (mkConst ``hasValue) g
      let start ← IO.getNumHeartbeats
      unless evaluate env e == expected do throwError "wrong callback result for {e}"
      if (← IO.getNumHeartbeats) - start > 100000 then throwError "retried a conditional"
      unless Spec.evalBool (.kernel env) e 10000 == expected do
        throwError "unexpected specification result for {e}"

def callbackType (_ : Bool) : Type := Nat → Option Nat

noncomputable def hidden (b : Bool) :=
  hasValue (Bool.rec (motive := callbackType) missingOption (fun n => some n) b)

-- The motive of Bool.rec need not have a uniform layout. A known major
-- selects one branch even when the remaining layouts cannot be joined.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(Nat.beq (Bool.rec (motive := fun b => if b then Nat else Bool) true (3:Nat) true) 3),
        LBool.true),
      (← `(hasValue (Bool.rec (motive := fun b => if b then Nat → Option Nat else Bool)
        false (fun n => some n) true)), .true),
      (← `(hidden true), .true), (← `(hidden false), .undef)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      throwError "wrong result for {e}"

def scalarType (b : Bool) : Type := if b then Nat else Bool

-- The major is computed. Both arms are compiled before a scalar consumer
-- selects one of the possible representations.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(Nat.beq (Bool.rec (motive := scalarType) true (3:Nat) (id true)) 3), LBool.true),
      (← `(Bool.rec (motive := scalarType) false (3:Nat) (Bool.not true)), .false),
      (← `(ByteArray.size (Bool.rec (motive := fun b => if b then ByteArray else Nat)
        (3:Nat) "abc".toByteArray (id true)) == 3), .true),
      (← `(Nat.beq (Bool.rec (motive := fun b => if b then Nat else String)
        (Bool.rec (motive := fun b => if b then String else Int) (1:Int) "x" (id true))
        (Bool.rec (motive := scalarType) false (3:Nat) (id true)) (id true)) 3), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless Spec.evalBool (.kernel env) e 10000 == expected do
      throwError "wrong specification result for {e}"
    for enabled in [true,false] do
      let session := Session.empty env {specializeLoops := enabled, specializeScalars := enabled}
      unless (session.eval e).1 == expected do throwError "wrong scalar choice for {e}"

-- The test is unavailable. Recompiling each enclosing conditional
-- through its unfolded definition would duplicate the failed work.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [
      (← `(fun x : Bool => if x then true else false)),
      (← `(fun x : Bool => cond x true false)),
      (← `(fun x : Bool => Bool.rec (motive := fun _ => Bool) false true x)),
      (← `(fun x : Bool => Bool.casesOn (motive := fun _ => Bool) x false true))] do
    let body := (← instantiateMVars (← Term.elabTermAndSynthesize term none)).bindingBody!
    let mut e := mkConst ``unknownTest
    for _ in [:16] do e := body.instantiate1 e
    let start ← IO.getNumHeartbeats
    unless evaluate env e == .undef do throwError "expected an unavailable test"
    if (← IO.getNumHeartbeats) - start > 100000 then throwError "retried a failed condition"
    let skip := mkApp4 (mkConst ``cond [1]) (mkConst ``Bool) (mkConst ``Bool.true) (mkConst ``Bool.true) e
    unless evaluate env skip == .true && Spec.evalBool (.kernel env) skip 1000 == .true do
      throwError "evaluated an unreachable alternative"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in #[
      (← `((let T := Bool; @id T true) = true), LBool.true),
      (← `((let T := Nat; let f := @id T; f 8) = 8), .true),
      (← `((let f := fun (α : Type) (x : α) => x; f Bool true && Nat.beq (f Nat 1) 1) = true), .true),
      (← `((let f := fun (b : Bool) (x : if b then Bool else Nat) => x;
              f true true && Nat.beq (f false (3 : Nat)) 3) = true), .true),
      (← `((let f := @id; @f Bool true && (@f Nat 7 == 7)) = true), .true),
      (← `((let f := poly; f Bool true && (f Nat 17 == 17)) = true), .true),
      (← `((let f := poly; f Bool true && (f Nat 17 == 18)) = true), .false),
      (← `((let f := nextHidden; f (show Nat from 7)) = 8), .true),
      (← `((let x := unavailable; discard x) = true), .true),
      (← `((let x := unknownOp 7; discard x) = true), .true),
      (← `((let x := Nat.succ (hiddenOp 7); discard x) = true), .true),
      (← `((let p := (true, unknownOp 7); p.1) = true), .true),
      (← `((fun (f : (α : Type) → α → α) => f Nat 7) poly = 7), .true),
      (← `((fun (α : Type) (x : α) => x) Bool true = true), .true),
      (← `((fun (α : Type) (x : α) => x) Nat 8 = 8), .true),
      (← `((fun (α : Type) (x : α) => x) Nat 8 = 9), .false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Spec.evalBool (.kernel env) e 10000 == expected do
      throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"

-- A failed nested body or value must not be compiled a second time at every let.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let bind := fun a b => mkLet `x nat a b
  let missing := mkConst ``unavailable
  let eq := fun x => mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit 0)
  for nest in [fun x => bind x (mkBVar 0), fun x => bind (mkRawNatLit 1) (mkApp2 (mkConst ``Nat.add) (mkBVar 0) x)] do
    for depth in [22, 32] do
      let e := (List.range depth).foldl (fun x _ => nest x) missing
      let start ← IO.getNumHeartbeats
      unless evaluate env (eq e) == .undef do throwError "accepted an opaque value"
      let work := (← IO.getNumHeartbeats) - start
      if work > 1000000 then throwError "repeated compilation under nested lets ({work} heartbeats)"
  -- A closed block shared under a binder can itself return a closure.
  let f := bind (mkRawNatLit 7) (mkLambda `y .default nat
    (mkApp2 (mkConst ``Nat.add) (mkBVar 1) (mkBVar 0)))
  let f := (List.range 16).foldl (fun x _ => bind (mkRawNatLit 0) x) f
  let e := bind (mkRawNatLit 1) (mkApp f (mkBVar 0))
  let test := mkApp2 (mkConst ``Nat.beq) e (mkRawNatLit 8)
  unless evaluate env test == .true do throwError "failed to apply a closed let result"
  let e := bind (mkRawNatLit 0) (eq (mkBVar 0))
  let some r := compile env e 128 | throwError "could not compile a local value"
  unless r.val.main matches .letE .. do throwError "eliminated a usable local slot"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in #[
      (← `(binaryIf 0 3 2 = 5), LBool.true),
      (← `(binaryIf 1 3 2 = 5), .false),
      (← `(binaryDif 0 3 2 = 1), .true),
      (← `(binaryDif 1 3 2 = 1), .false),
      (← `(selectFn 0 1 = 4), .true),
      (← `(selectFn 1 1 = 4), .false),
      (← `(applyTwice (selectFn 0) 1 = 7), .true),
      (← `(applyTwice (selectFn 1) 1 = 3), .true),
      (← `(byIndex 0 0 4 5 = 4), .true),
      (← `(byIndex 0 1 4 5 = 4), .false),
      (← `(byIndex 1 1 4 5 = 5), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Spec.evalBool (.kernel env) e 10000 == expected do
      throwError "wrong specification result for {e}"
    unless evaluate env e == expected do
      logError m!"wrong result for {e}"

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(applyTwice (fun x => Nat.add x 2) 3 = 7), LBool.true),
      (← `(unary (α := dependent true) some (show Nat from 7) = true), .true),
      (← `(runAfter (some (show Nat from 7)) = 8), .true),
      (← `(runAfter (some (show Nat from 7)) = 9), .false),
      (← `(runAfter none = 0), .true),
      (← `(runBefore (some (show Nat from 7)) = 8), .true),
      (← `(runBefore (some (show Nat from 7)) = 9), .false),
      (← `(runBefore none = 0), .true),
      (← `(labels [⟨7,some [.leaf 1]⟩] 0 = some 8), .true),
      (← `(labels [⟨7,some [.leaf 1]⟩] 0 = some 9), .false),
      (← `(labels [⟨7,some [.leaf 1]⟩] 1 = none), .true),
      (← `((if _h : 2 < 3 then (if _k : 3 < 2 then 7 else 5) else 6 : Nat) = 5), .true),
      (← `((if 2 < 3 then (if 3 < 2 then 7 else 5) else 6 : Nat) = 7), .false),
      (← `(applyTwice (cond true Nat.succ Nat.pred) 2 = 4), .true),
      (← `(applyTwice (cond false (fun x => x+1) (fun x => x-1)) 3 = 5), .false),
      (← `(applyTwice (Bool.rec (motive := fun _ => Nat → Nat) Nat.pred Nat.succ true) 2 = 4), .true),
      (← `((let f := cond true Nat.succ Nat.pred; f 1) = 2), .true),
      (← `((let f := Bool.rec (motive := fun _ => Nat → Nat) Nat.pred Nat.succ true; f 2) = 3), .true),
      (← `(cond true (cond false false true) false = true), .true),
      (← `(Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) true false false) true = false), .false),
      (← `(withProof Nat.succ = 4), .true),
      (← `(withProof Nat.succ = 5), .false),
      (← `(withValue 5 = 11), .true),
      (← `(binary (α := dependent false) Prod.mk true = 5), .true),
      (← `(binary (α := dependent true) Prod.mk (show Nat from 1) = 6), .false),
      (← `(visit (α := dependent true) (.ok (show Nat from 7)) (fun x => Nat.succ x) = 8), .true),
      (← `(visit (α := dependent true) (.ok (show Nat from 7)) (fun x => Nat.succ x) = 7), .false),
      (← `(visit (α := dependent true) (.error 1) (fun x => Nat.succ x) = 1), .true),
      (← `(fromBundle (α := dependent true) ⟨(show Nat from 7), 3⟩ = 6), .true),
      (← `(fromBundle (α := dependent false) ⟨false, 4⟩ = 5), .false),
      (← `(readBundle some [2,3] = 3), .true),
      (← `(readBundle some [2,3].reverse = 4), .true),
      (← `(readBundle some [2,3].reverse = 3), .false),
      (← `(feed nextHidden (show Nat from 7) = 8), .true),
      (← `(feed nextHidden (show Nat from 7) = 9), .false),
      (← `(applyTwice inc 4 = 6), .true),
      (← `(applyTwice bump 4 = 7), .false),
      (← `(applyTwice (addK 2) 1 = 5), .true),
      (← `(nested 3 = 8), .true),
      (← `(useMethod addK 2 = 5), .true),
      (← `(first true false = true), .true),
      (← `((ops 4).number = 4), .true),
      (← `((ops 3).apply 5 = 8), .true),
      (← `((ops 3).apply 5 = 7), .false),
      (← `(applyTwice (ops 5).apply 4 = 14), .true),
      (← `(applyTwice (select (ops 3)) 2 = 8), .true),
      (← `(applyTwice (fun x => Nat.add x (Nat.succ 2)) 1 = 7), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless evaluate (← getEnv).toKernelEnv e == expected do throwError "wrong result for {e}"

def skipMethod (_f : Nat → Nat) (x : Nat) := Nat.succ x
def square (x : Nat) := Nat.mul x x

run_cmd do
  let env := (← getEnv).toKernelEnv
  let arg := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
  let a := mkApp2 (mkConst ``skipMethod) arg (mkRawNatLit 2)
  let b := mkApp2 (mkConst ``skipMethod) (mkConst ``square) (mkRawNatLit 4)
  let e := mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``Nat.add) a b) (mkRawNatLit 8)
  let some r := compile env e 128 | throwError "could not compile unused methods"
  unless evaluate env e == .true && Spec.evalBool (.kernel env) e 4000 == .true do
    throwError "incorrect result after changing callback form"
  if r.val.decls.any fun d => d.name == ``Nat.mul then
    throwError "an eager lambda caused an unused named callback to be compiled"

def handlers (b : Bool) : List (List Nat → Nat) :=
  if b then [fun xs => xs.length] else []

def callHandler (b : Bool) : Bool :=
  match handlers b with
  | [] => false
  | f :: _ => f [1,2] == 2

structure Handler where
  apply : List Nat → Nat

def packedHandlers (b : Bool) : List Handler :=
  if b then [⟨fun xs => xs.length⟩] else []

def callPacked (b : Bool) : Bool :=
  match packedHandlers b with
  | [] => false
  | f :: _ => f.apply [1,2] == 2

run_cmd do
  let env := (← getEnv).toKernelEnv
  for f in [``callPacked,``callHandler] do
    for (b,expected) in [(``Bool.true,LBool.true),(``Bool.false,LBool.false)] do
      let e := mkApp (mkConst f) (mkConst b)
      unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
        throwError "unexpected result for {e}"

structure TestedValue where
  token : True
  apply : Nat → Nat

structure TestedProof where
  value : Nat
  ok : value > 0

def evalOperand (x : TestedValue) (y : TestedProof) : Nat := x.apply y.value

run_cmd do
  let env := (← getEnv).toKernelEnv
  let increment := mkConst ``Nat.succ
  let x := mkApp2 (mkConst ``TestedValue.mk) (mkConst ``True.intro) increment
  let y := mkApp2 (mkConst ``TestedProof.mk) (mkRawNatLit 1)
    (mkApp (mkConst ``Nat.zero_lt_succ) (mkRawNatLit 0))
  for (n,result) in [(2,LBool.true), (1,LBool.false)] do
    let e := mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``evalOperand) x y) (mkRawNatLit n)
    unless evaluate env e == result && Spec.evalBool (.kernel env) e 10000 == result do
      throwError "incorrect handling of the erased field in {e}"

-- Each call returns a known constructor even when the result type alone
-- does not determine a layout. Keep a single function for both uses.
opaque Payload : Type

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (n,result) in [(7,LBool.true), (8,.false)] do
    let body ← `(let f := fun (x y : Nat) => (Nat.add x y, (none : Option Payload));
                  Nat.beq (Nat.add (f 1 2).1 (f 3 1).1) $(quote n))
    let e ← Term.elabTermEnsuringType body (mkConst ``Bool)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    unless Spec.evalBool (.kernel env) e 10000 == result && evaluate env e == result do
      throwError "incorrect result for {e}"
    let some p := compile env e 1000 | throwError "could not compile {e}"
    unless p.val.main matches .letE (.lam ..) _ do
      throwError "duplicated the local function in {e}"

def natStep (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n (natStep f n)

def listStep (f : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x (listStep f xs)

def predVal {n : Nat} (f : Fin n → Nat) (i : Fin (n+1)) :=
  Fin.induction (motive := fun _ => Nat) 0 (fun j _ => f j) i

-- Ordinary vectors implemented as functions on Fin. Forcing the ignored
-- induction hypothesis makes lookup visit every subsequence of the prefix.
def pushFront {n : Nat} (x : Nat) (xs : Fin n → Nat) (i : Fin (n+1)) :=
  Fin.induction (motive := fun _ => Nat) x (fun j _ => xs j) i

def vector : Fin 16 → Nat := by_elab
  let mut v ← Term.elabTermAndSynthesize (← `((Fin.elim0 : Fin 0 → Nat))) none
  for i in [:16] do
    v := mkApp3 (mkConst ``pushFront) (mkRawNatLit i) (mkRawNatLit (15 - i)) v
  return v

run_cmd liftTermElabM do
  let prop ← Term.elabTermEnsuringType (← `(∀ i, vector i = i.val)) (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (← mkDecide (← instantiateMVars prop))
  let env := (← getEnv).toKernelEnv
  for enabled in [true, false] do
    let s := Session.empty env { specializeLoops := enabled, specializeScalars := enabled }
    unless (s.eval e 10000).1 == .true do throwError "forced an unused induction hypothesis"

def mixedStep (b : Bool) : Nat → Nat → Nat :=
  if b then fun i _ => i else fun i h => i + h

def keep (i _ : Nat) := i
def keepOffset (k i _ : Nat) := k + i
def forwardStep (f : Nat → Nat → Nat) (n : Nat) := natStep f n

def ignoreIH := natStep (fun i _ => i) 8 == 7
def useIH := natStep (fun i h => i + h) 8 == 28

-- Identical callback types can differ in which inputs are needed.
run_cmd do
  let env := (← getEnv).toKernelEnv
  for (a,b) in [(``ignoreIH,``useIH),(``useIH,``ignoreIH)] do
    let (first, s) := (Session.empty env).eval (mkConst a)
    unless first == .true && (s.eval (mkConst b)).1 == .true do
      throwError "incorrect callback reuse for {a} then {b}"

-- The fuel bound excludes evaluating every recursive hypothesis.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [
      (← `(natStep (fun i _ => i) 64 == 63)),
      (← `(natStep keep 64 == 63)),
      (← `(natStep (id (fun i _ => i)) 64 == 63)),
      (← `(natStep (keepOffset 1) 64 == 64)),
      (← `(forwardStep (fun i _ => i) 64 == 63)),
      (← `(listStep (fun i _ => i) [2,3,4,7,9,12] == 2)),
      (← `(predVal (n := 64) (fun j => j.val) 64 == 63)),
      (← `(natStep (mixedStep true) 4 == 3)),
      (← `(natStep (mixedStep false) 4 == 6))] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e 72 == .true && Spec.evalBool (.kernel env) e 10000 == .true do
      throwError "unexpected result for {e}"

end Lean.Kernel.VM.Core.Tests
