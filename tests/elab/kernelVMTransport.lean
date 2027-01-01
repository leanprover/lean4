module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.NatMatch
meta import all Lean.Kernel.VM.Core.Projection
meta import all Lean.Kernel.VM.Core.Transport
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Signature
meta import all Lean.Kernel.VM.Refinement.Nat
meta import all Lean.Kernel.VM.Spec

/-! Test transport over computed endpoints and a dependent case split. -/

namespace Lean.Kernel.VM.Core.TransportTests
open Lean Elab Command Meta

inductive Axis where
  | low | mid | high

open Refinement in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨rules⟩ := NatMatch.transports env | throwError "could not check nondependent recursors"
  let term (n : Name) (k : Nat) (i : Nat) :=
    mkApp6 (mkConst n (List.replicate k (.succ .zero))) (mkConst ``Nat)
      (mkRawNatLit 2) (mkBVar 4) (mkBVar 3) (mkRawNatLit i) (mkBVar 0)
  for n in [``Eq.ndrec, ``Eq.ndrec_symm] do
    let some r := NatMatch.asRec rules (term n 2 3) | throwError "missed {n}"
    let xs := r.expr.getAppArgs
    unless r.expr.isAppOfArity ``Eq.rec 6 && xs[1]! == mkRawNatLit 2 &&
        xs[3]! == mkBVar 3 && xs[4]! == mkRawNatLit 3 do
      throwError "wrong transport endpoints or minor for {n}"
    if (NatMatch.asRec rules (term n 1 3)).isSome ||
        (NatMatch.asRec rules (term n 2 3).appFn!).isSome then
      throwError "accepted malformed {n}"
  let ctor (i : Nat) := ScalarType.record (.num `Row i) i .nil
  let sum := (List.range 512).foldl (fun ty i => .choice ty (ctor (i+1))) (ctor 0)
  unless (checkRows env sum {} {}).isSome do throwError "could not check a wide sum"
  for invalid in [ctor 0, ctor 100, ctor 512, .nat,
      .record ``Axis.high 0 (.method .nil (.data .nat) .nil)] do
    if (checkRows env (.choice sum invalid) {} {}).isSome then
      throwError "accepted duplicate or invalid field layout"
  let item (i : Nat) (t : ScalarType) := ScalarType.record (.num `Row i) i (.cons t .nil)
  let pair (t : ScalarType) := ScalarType.choice (item 0 sum) (item 1 t)
  unless (checkRows env (pair sum) {} {}).isSome do throwError "rejected repeated field types"
  if (checkRows env (pair (.choice sum (ctor 1))) {} {}).isSome then
    throwError "reused a field comparison based on its first constructor"

open Refinement in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let item (i : Nat) (t : ScalarType) := ScalarType.record (.num `Elt i) i (.cons t .nil)
  let wide (ty : ScalarType) :=
    (List.range 128).foldl (fun t i => .choice t (item (i+1) ty)) (item 0 ty)
  let nested := wide (wide .nat)
  unless (supported env (item 0 nested)).isSome do
    throwError "constructor names can recur at different levels"
  if (supported env (item 0 (.choice nested (item 64 .nat)))).isSome then
    throwError "missed a duplicate in a nested sum"

-- Each field is a product from one of the preceding two levels.
-- The two layout keys have the same outer constructor.
open Refinement in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair x y := ScalarType.record ``Prod.mk 0 (.cons x (.cons y .nil))
  let (ty,_) := Nat.iterate (fun (t : ScalarType × ScalarType) => (pair t.1 t.2,t.1)) 20 (.nat,.bool)
  let start ← IO.getNumHeartbeats
  unless (supported env ty).isSome do throwError "rejected a nested product"
  if (← IO.getNumHeartbeats) - start > 20000 then
    throwError "rechecked shared field layouts"

open Refinement in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let low := ScalarType.record ``Axis.low 0 .nil
  let high := ScalarType.record ``Axis.high 2 .nil
  let layout := ScalarType.choice low high
  for (x,y) in [(high,layout),(layout,high)] do
    let some ⟨target,_,_,_⟩ := endpoints env [] (mkConst ``Axis) x y
      | throwError "could not compare a constructor with a sum"
    unless target == layout do throwError "reordered the sum layout"
  let some ⟨ty,_,_,ok⟩ := endpoints env [] (mkConst ``Axis) low layout
    | throwError "expected comparison support for Axis"
  let key := mkConst ``Axis
  let cache : Layouts env := {}
  let cache := {cache with compared := cache.compared.insert ty.layoutHash ⟨ty,ok⟩}
  let (cache,_) := cachedSignature env [] (mkConst ``Nat) cache
  unless cache.compared.contains ty.layoutHash && (endpoints env [] key layout low cache).isSome do
    throwError "lost a checked sum during signature inference"
  let changed := ScalarType.choice low (.record ``Axis.high 2 (.method .nil (.data .nat) .nil))
  if (endpoints env [] key changed changed cache).isSome then
    throwError "reused a comparison across changed payloads"
  for rhs in [layout,changed] do
    let some ⟨selected,_,_,_,_,_⟩ := alignConstructor env low rhs
      | throwError "could not isolate a known endpoint"
    unless selected == low do throwError "compared a disjoint constructor"
  if (alignConstructor env high changed).isSome then
    throwError "ignored a matching endpoint with different fields"
  if (endpoints env [] (mkConst ``Axis) .erased .erased cache).isSome then
    throwError "accepted erased transport endpoints"

noncomputable def coordinate (s : Axis) : Nat :=
  Axis.rec (motive := fun a => a = s → Nat)
    (fun h => Eq.ndrec (motive := fun _ => Nat) 2 h)
    (fun h => Eq.ndrec (motive := fun _ => Nat) 5 h)
    (fun h => Eq.ndrec (motive := fun _ => Nat) 7 h) s rfl

def erased (h k : 3 = 3) : Bool :=
  Eq.rec (motive := fun _ _ => Bool) false (Subsingleton.elim h k)

def transfer (n : Nat) : Bool :=
  Eq.rec (motive := fun _ _ => Bool) (n == 3) (Nat.add_zero n).symm

def plus (n : Nat) : Nat → Nat :=
  Eq.ndrec (motive := fun _ => Nat → Nat) (fun x => n+x) (Nat.add_zero n).symm

def carry {α : Nat → Type} (n : Nat) (x : α (0+n)) : α n :=
  cast (congrArg α (Nat.zero_add n)) x

def later {α : Nat → Type} (n : Nat) (x : α (0+n)) (_ : Bool) : α n :=
  cast (congrArg α (Nat.zero_add n)) x

def signed (n : Nat) (x : Int) : Int :=
  carry (α := fun _ => Int) n x

def position (n : Nat) (x : Fin n) : Nat :=
  (carry (α := fun _ => Fin n) 3 x).val

def nextPos (n : Nat) (x : Fin (0+n+1)) : Nat :=
  (carry (α := fun i => Fin (i+1)) n x).val

def carry₂ {α : Nat → Nat → Type} (n m : Nat) (x : α (0+n) m) : α n m :=
  cast (congrArg (fun i => α i m) (Nat.zero_add n)) x

def row (m : Nat) (x : Fin (m+1)) : Nat :=
  (carry₂ (α := fun _ j => Fin (j+1)) 3 m x).val

def atIdx (n : Nat) (f : Fin n → Int) : Fin n → Int :=
  later (α := fun _ => Fin n → Int) 3 f false

def branch {α : Nat → Type} (n : Nat) (x : α (0+n)) (y : α n) (i : Nat) : α n :=
  if i < n then cast (congrArg α (Nat.zero_add n)) x else y

def edge (n : Nat) (x : Fin (0+n+1)) (y : Fin (n+1)) : Nat :=
  (branch (α := fun i => Fin (i+1)) n x y 1).val

def table (n : Nat) : Nat → Fin n → Int :=
  branch (α := fun _ => Fin n → Int) n (fun i => Int.ofNat i.val) (fun _ => -1)

def dependent (i : Nat) : Nat → Nat :=
  if _h : i < 3 then (fun x => i + x) else fun x => x

def twice (n : Nat) {β : Nat → Type} (x : β 0) : Nat :=
  if n > 0 then n + n else let _ := cast (rfl : β 0 = β 0) x; 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(coordinate .low = 2), LBool.true),
      (← `(coordinate .mid = 7), .false),
      (← `(([Axis.low,.mid,.high].map (fun a => coordinate a)).foldl Nat.add 0 = 14), .true),
      (← `(transfer 3 = true), .true),
      (← `(transfer 4 = true), .false),
      (← `(erased rfl (Nat.add_zero 3) = true), .false),
      (← `(Eq.rec (motive := fun _ _ => Nat) 11 (Eq.refl Nat.succ) = 11), .true),
      (← `((⟨1,2⟩ : Σ _ : Nat, Nat) = ⟨1,2⟩), .true),
      (← `((⟨1,2⟩ : Σ _ : Nat, Nat) = ⟨1,3⟩), .false),
      (← `(cast (rfl : Bool = Bool) true = true), .true),
      (← `(signed 7 (-3) = -2), .false),
      (← `(position 8 4 = 4), .true),
      (← `(nextPos 7 3 = 3), .true),
      (← `(row 5 2 = 4), .false),
      (← `(atIdx 4 (fun i => Int.ofNat i.val) 3 = 3), .true),
      (← `(edge 7 3 2 = 3), .true),
      (← `(table 4 2 1 = 1), .true),
      (← `(table 4 4 1 = 1), .false),
      (← `(dependent 2 3 = 5), .true),
      (← `(dependent 4 3 = 5), .false),
      (← `(plus 2 3 = 5), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let answer := evaluate env e
    unless answer == expected do
      logError m!"got {answer} for {e}, expected {expected}"
    unless Spec.evalBool (.kernel env) e 30000 == expected do
      logError m!"unexpected reference result for {e}"

  -- Specialization must preserve sharing of data arguments before the family.
  let ty := mkLambda `i .default (mkConst ``Nat) (mkConst ``Nat)
  let mut x := mkRawNatLit 1
  for _ in [:6] do
    x := mkApp3 (mkConst ``twice) x ty (mkRawNatLit 1)
  let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit 64)
  let some p := compile env e 500 | throwError "failed to specialize a family argument"
  unless p.val.decls.size < 100 && evaluate env e == .true do
    throwError "duplicated the data argument during specialization"

  -- A forged proof cannot justify a transport between different values.
  let t ← Term.elabTerm (← `(Eq.rec (motive := fun _ _ => Bool) true (Nat.add_zero 1))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let .app (.app fn _) proof := (← instantiateMVars t).consumeMData | throwError "expected Eq.rec"
  let bad := mkApp2 fn (mkRawNatLit 2) proof
  unless (compile env bad 256).isSome do throwError "endpoint check was not compiled"
  unless evaluate env bad == .undef && Spec.evalBool (.kernel env) bad 30000 == .undef do
    throwError "accepted unequal transport endpoints"

  for n in [``Eq.ndrec, ``Eq.ndrec_symm] do
    for i in [1,2] do
      let e := mkApp6 (mkConst n [.succ .zero,.succ .zero]) (mkConst ``Nat) (mkRawNatLit 1)
        (mkLambda `i .default (mkConst ``Nat) (mkConst ``Bool)) (mkConst ``Bool.true) (mkRawNatLit i) proof
      let expected : LBool := if i == 1 then .true else .undef
      unless evaluate env e == expected && Spec.evalBool (.kernel env) e 30000 == expected do
        throwError "unexpected transport result for {n} at {i}"
  for (left,right) in [(mkConst ``Bool,mkConst ``Int),
      (mkApp (mkConst ``Fin) (mkRawNatLit 2),mkApp (mkConst ``Fin) (mkRawNatLit 3))] do
    let bad := mkApp4 (mkConst ``cast [.succ .zero]) left right proof (mkConst ``Bool.true)
    unless (compile env bad 256).isSome do throwError "type endpoint check was not compiled"
    unless evaluate env bad == .undef && Spec.evalBool (.kernel env) bad 30000 == .undef do
      throwError "accepted unequal type endpoints"

end Lean.Kernel.VM.Core.TransportTests
