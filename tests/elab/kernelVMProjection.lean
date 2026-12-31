module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Emit
meta import all Std.Data.TreeMap.Basic
meta import all Lean.Kernel.VM.Core.Projection
meta import all Lean.Kernel.VM.Run

/-! Check projections from structures, arrays and local definitions. -/

namespace Lean.Kernel.VM.Core.ProjectionTests
open Lean Elab Command Meta

run_cmd do
  let env := (← getEnv).toKernelEnv
  let ty := mkConst ``Nat
  let arr := mkApp3 (mkConst ``Array.replicate [0]) ty (mkRawNatLit 3) (mkRawNatLit 8)
  let check (s : Name) (i : Nat) :=
    let xs := Expr.proj s i arr
    let size := mkApp2 (mkConst ``List.length [0]) ty xs
    mkApp2 (mkConst ``Nat.beq) size (mkRawNatLit 3)
  unless evaluate env (check ``Array 0) == .true do throwError "expected the list stored in the array"
  let xs := Expr.proj ``Array 0 arr
  let first := mkApp3 (mkConst ``List.headD [0]) ty xs (mkRawNatLit 0)
  let eq (n : Nat) := mkApp2 (mkConst ``Nat.beq) first (mkRawNatLit n)
  unless evaluate env (eq 8) == .true && evaluate env (eq 0) == .false do
    throwError "expected the replicated element"
  for bad in [check ``Array 1, check ``Prod 0] do
    unless evaluate env bad == .undef do throwError "accepted an invalid array projection"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let emit := lower (env := env) {nums := numerals env, dec := decisions env} 64
  for (ind, ctor, u) in [(``Prod, ``Prod.mk, Level.zero), (``PProd, ``PProd.mk, Level.succ .zero)] do
    let pair := mkApp4 (mkConst ctor [u,u]) (mkConst ``Nat) (mkConst ``Nat)
      (mkRawNatLit 17) (mkRawNatLit 29)
    for (i,n) in [(0,17), (1,29)] do
      let some out := emit [] (.proj ind i pair) .empty | throwError "could not project {ind}.{i}"
      let .lit (.natVal m) := out.code | throwError "constructed the receiver for {ind}.{i}"
      unless n == m do throwError "selected the wrong field of {ind}"
    if (emit [] (.proj ind 2 pair) .empty).isSome then throwError "selected an absent field"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let text := mkStrLit "α"
  let bytes := mkApp (mkConst ``String.toByteArray) text
  let raw := Expr.proj ``String 0 text
  let data (b : Expr) := Expr.proj ``ByteArray 0 b
  let length (xs : Expr) := mkApp2 (mkConst ``Array.size [0]) (mkConst ``UInt8) xs
  let eq (n : Expr) (k : Nat) := mkApp2 (mkConst ``Nat.beq) n (mkRawNatLit k)
  let get (b : Expr) (i : Nat) := mkApp2 (mkConst ``ByteArray.getAsNat!) b (mkRawNatLit i)
  let zero := mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit 0)
  let second := mkApp4 (mkConst ``Array.getD [0]) (mkConst ``UInt8) (data raw) (mkRawNatLit 1) zero
  let empty ← instantiateMVars (← Term.elabTermAndSynthesize (← `(String.ofList [])) none)
  for (term, expected) in [
      (eq (get bytes 1) 177, LBool.true),
      (eq (length (mkApp (mkConst ``ByteArray.data) bytes)) 2, .true),
      (eq (get raw 0) 206, .true),
      (eq (get raw 1) 206, .false),
      (eq (length (data (.lit (.byteArrayVal "α".toUTF8)))) 2, .true),
      (eq (length (data bytes)) 2, .true),
      (eq (length (data raw)) 2, .true),
      (eq (mkApp (mkConst ``UInt8.toNat) second) 177, .true),
      (eq (length (data (.proj ``String 0 empty))) 0, .true)] do
    let actual := evaluate env term
    let spec := Kernel.VM.Spec.evalBool (.kernel env) term 10000
    unless actual == expected && spec == expected do
      logError m!"got {actual}, spec {spec}, expected {expected} for {term}"
  let emit := lower (env := env) {nums := numerals env, dec := decisions env} 64
  unless (emit [] (.proj ``String 1 text) .empty).any (·.code matches .erased) do
    logError "failed to erase String proof"
  for bad in [Expr.proj ``String 2 text, .proj ``ByteArray 1 bytes,
      .proj ``String 0 bytes, .proj ``String 1 bytes, .proj ``ByteArray 0 text] do
    if (emit [] bad .empty).isSome then logError m!"accepted invalid projection {bad}"

run_cmd do
  let mut spine := mkBVar 0
  for _ in [:128] do
    spine := mkApp spine (mkNatLit 0)
  let some seen := countUses 1 1 spine {} | throwError "expected one occurrence"
  unless seen.used == 1 && seen.visits.isEmpty do
    throwError "memoized a linear application spine"
  let pair := mkApp spine spine
  if (countUses 1 1 pair {}).isSome then throwError "expected two occurrences"
  let inside := mkLambda `u .default (mkConst ``Nat) (mkBVar 2)
  let pair := mkApp inside (mkBVar 1)
  if (countUses 1 2 pair {}).isSome then throwError "missed a use under a binder"
  if (countUses 1 2 (mkApp pair (mkBVar 0)) {}).isSome then
    throwError "lost a repeated use in the head"
  let mut dag := spine
  for _ in [:32] do
    dag := mkApp dag dag
  let some seen := countUses 1 2 dag {} | throwError "unexpected outer variable"
  unless seen.used == 0 && !seen.visits.isEmpty do
    throwError "did not recognize the shared argument"

run_cmd do
  let body := mkApp2 (mkConst ``Decidable.decide)
    (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) (mkBVar 0) (mkNatLit 0))
    (mkApp2 (mkConst ``Nat.decEq) (mkBVar 0) (mkNatLit 0))
  let bind := fun e => mkLambda `x .default (mkConst ``Nat) e
  let dup := fun e => repeats (bind e) [mkNatLit 1] fun _ _ => true
  if dup body then throwError "counted an erased occurrence in the proposition"
  unless dup (mkApp2 (mkConst ``Bool.and) body body) do
    throwError "missed a repeated use in the decision procedure"

structure Ops where
  cmp : Nat → Nat → Bool
  ignored : Nat

def ops : Ops := ⟨Nat.beq, 2⟩
def alias := ops
def again := alias

def chooseOps (b : Bool) (x y : Ops) : Ops := if b then x else y
def lookupOps (xs : Array Ops) (i : Nat) : Ops := xs.getD i ops

run_cmd do
  let env := (← getEnv).toKernelEnv
  for n in [``chooseOps, ``lookupOps, ``Nat.brecOn] do
    unless blockedProjection env 8 (mkConst n) do throwError "missed recursor in {n}"
    if blockedProjection env 0 (mkConst n) then throwError "ignored depth limit"
  for e in [mkConst ``again, mkBVar 0, mkConst ``Eq.rec, mkConst ``Prod.fst] do
    if blockedProjection env 8 e then throwError "rejected possible projection on {e}"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some r := (fieldOf env ``Ops 0 4 (mkConst ``again)).run' 4
    | throwError "projection through aliases failed"
  unless r.expr == mkConst ``Nat.beq do throwError "wrong projected function"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨_,h⟩ := definition? env ``Prod.snd 2 | throwError "missing projection"
  let args := [mkConst ``Nat, mkConst ``Bool, mkBVar 3]
  let some (_,r) := projectMethod env {} h args | throwError "failed to project a local value"
  unless r.expr == mkProj ``Prod 1 (mkBVar 3) do throwError "wrong local projection"
  let inner := mkProj ``Prod 0 (mkBVar 2)
  let some (_,nested) := projectMethod env {} h [mkConst ``Nat, mkConst ``Bool, inner]
    | throwError "failed to project a local field"
  unless nested.expr == mkProj ``Prod 1 inner do throwError "lost a projection"
  let pair := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Bool)
    (mkBVar 3) (mkConst ``Bool.true)
  let some (_,known) := projectMethod env {} h [mkConst ``Nat, mkConst ``Bool, pair]
    | throwError "failed to select a constructor field"
  unless known.expr == mkConst ``Bool.true do throwError "lost a known field"
  if (projectMethod env {} h [mkBVar 0]).isSome then throwError "projected a partial application"
  if (projectMethod env {} h (args ++ [mkBVar 0])).isSome then
    throwError "dropped an extra argument"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨_,h⟩ := definition? env ``Ops.cmp 0 | throwError "missing method"
  let args := [mkConst ``again, mkBVar 2, mkBVar 1]
  let some (_,r) := projectMethod env {} h args | throwError "failed to apply a method"
  unless r.expr == mkApp2 (mkConst ``Nat.beq) (mkBVar 2) (mkBVar 1) do
    throwError "method arguments were reordered"
  let some ⟨d,_⟩ := definition? env ``Prod.snd 2 | throwError "missing projection"
  let args := [mkConst ``Nat, mkConst ``Bool, mkBVar 3, mkBVar 2, mkBVar 0]
  let some p := projectionArgs d.value args | throwError "missed an overapplied projection"
  unless p.obj == mkBVar 3 && p.rest == [mkBVar 2, mkBVar 0] do
    throwError "failed to separate method operands from the receiver"
  if (projectionArgs d.value (args.take 2)).isSome then throwError "missing receiver"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let width := mkBVar 2
  let ty := mkApp (mkConst ``BitVec) width
  let op := [``Std.LinearOrderPackage.toLinearPreorderPackage,
    ``Std.LinearPreorderPackage.toPreorderPackage, ``Std.PreorderPackage.toBEq].foldl
    (fun x n => mkApp2 (mkConst n [.zero]) ty x) (mkApp (mkConst ``BitVec.instLinearOrderPackage) width)
  let some r := openReceiver env 8 op | throwError "failed to enter projection path"
  unless r.args == [width] do throwError "substituted the width before selecting a field"
  let some (_,field) := projectField env {} ``BEq 0 op | throwError "failed to select equality"
  unless field.expr.getNumHeadLambdas == 2 && field.expr.hasLooseBVar 2 do
    throwError "lost the open width from the selected field"

-- Projection can discard another field even if it is open in the local context.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  withLocalDeclD `ignored (mkConst ``Nat) fun ignored => do
    let op := mkConst ``Nat.beq
    let ctor := mkApp2 (mkConst ``Ops.mk) (.bvar 0) ignored
    let recv := mkLet `f (← inferType op) op ctor
    let some r := (fieldOf env ``Ops 0 4 recv).run' 4 | throwError "visited a discarded field"
    unless r.expr == op do throwError "wrong field"

def comparator (n other : Nat) : Ops :=
  let cmp := fun a b => Nat.beq (n + a) b
  ⟨cmp, other⟩

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  withLocalDeclD `ignored (mkConst ``Nat) fun ignored => do
    let recv := mkApp2 (mkConst ``comparator) (.bvar 0) ignored
    let some r := (fieldOf env ``Ops 0 8 recv).run' 8 | throwError "visited a discarded parameter"
    unless r.expr.hasLooseBVars do throwError "lost the first argument"

structure Package where
  ops : Ops
  unused : Ops

opaque value : Nat

def package (n : Nat) : Package :=
  let f := fun a b => Nat.beq (n + a) b
  let ops := Ops.mk f value
  ⟨ops, ⟨Nat.ble, value⟩⟩

structure Factory where
  make : Nat → Package
  unused : Nat

def factory : Factory := ⟨fun n => package (n+1),value⟩

def observes (p : Package) := p.ops.cmp 2 5

def methods (n : Nat) := (package n).ops

def chosen := methods 3
def other := methods 4

def comparePkg (p : Ops) (x y : Nat) := p.cmp x y
def readPkg (p : Ops) := Nat.beq p.ignored 7
def compareOffset (n : Nat) (x y : Nat) := comparePkg (methods n) x y
def readOffset (n : Nat) := readPkg (methods n)

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  for (term, expected) in [
      (← `((comparator 3 value).cmp 2 5), LBool.true),
      (← `((comparator 4 value).cmp 2 5), .false),
      (← `((package 3).ops.cmp 2 5), .true),
      (← `((package 3).ops.cmp 2 6), .false),
      (← `((factory.make 2).ops.cmp 2 5), .true),
      (← `((factory.make 2).ops.cmp 2 4), .false),
      (← `(observes (package 3)), .true),
      (← `(observes (package 4)), .false),
      (← `(comparePkg chosen 2 5), .true),
      (← `(comparePkg chosen 2 6), .false),
      (← `(comparePkg chosen 2 5 && comparePkg other 2 6), .true),
      (← `(comparePkg chosen 2 5 && comparePkg other 2 5), .false),
      (← `(readPkg chosen), .undef),
      (← `(compareOffset 3 2 5), .true),
      (← `(compareOffset 3 2 6), .false),
      (← `(readOffset 3), .undef),
      (← `(1#8 == 3#8), .false),
      (← `(2#8 == 2#8), .true),
      (← `(let x : Fin 7 := 3; x == 4), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let env := (← getEnv).toKernelEnv
    unless evaluate env e == expected do logError m!"expected {expected} for {e}"

def distance (p : Nat × Nat) := p.1 + p.2

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(Nat.beq (distance (2,3)) 5)) none)
  let some r := compile env e 1024 | throwError "could not compile pair"
  unless evaluate env e == .true do throwError "incorrect projection"
  if r.val.decls.any (fun d => d.name == ``Prod.fst || d.name == ``Prod.snd) then
    logError "projection still uses a function call"

def compareTwice (p : Ops) (v : Nat) := p.cmp v (v+3)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(compareTwice chosen (distance (2,3)))) none)
  let some r := compile env e 1024 | throwError "could not compile method call"
  unless evaluate env e == .true do throwError "incorrect specialization"
  unless r.val.decls.any (·.name == ``compareTwice) do
    logError "specializing a method table duplicated the other argument"

structure Totals where
  left : Nat
  right : Nat

instance : Add Totals := ⟨fun x y => ⟨x.left + y.left, x.right + y.right⟩⟩

def tabulate : (n : Nat) → (Fin n → Totals) → Totals
  | 0, _ => ⟨0, 0⟩
  | n+1, f => f 0 + tabulate n (fun i => f i.succ)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(Nat.beq (tabulate 10 (fun i => ⟨i.val, i.val+1⟩)).right 55)) none)
  let some r := compile env e 1024 | throwError "could not compile tabulation"
  let profile := Lean.Kernel.VM.run r.val defaultFuel true
  unless profile.answer == .true do throwError "wrong sum"
  let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``Nat.brecOn)).map (·.1)
  if calls.foldl (· + ·) 0 > 10 then
    throwError "projected method duplicated a recursive operand {calls}"

def score (n : Nat) : Totals := tabulate n (fun i => ⟨i.val, i.val+1⟩)
def total (t : Totals) := t.left + t.right
def sum (n : Nat) := total (Add.add (score n) (score (n+1)))

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(Nat.beq (sum 10) 221)) none)
  let some r := compile env e 1024 | throwError "could not compile sum"
  let profile := Lean.Kernel.VM.run r.val defaultFuel true
  unless profile.answer == .true do throwError "wrong sum"
  let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``score)).map (·.1)
  if calls.foldl (· + ·) 0 > 2 then
    throwError "projected method duplicated a named call {calls}"

structure Data where
  values : List Nat
  offset : Nat

def shared : Data :=
  ⟨let xs := List.range 10
   xs ++ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19], 1⟩

run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let x := mkConst ``shared
  let e := mkApp (mkConst ``Data.values) x
  for slots in [[], [.ignored]] do
    let some r := lower lib 1024 slots e .empty | throwError "could not project {e}"
    unless (r.code matches .call _ #[]) && !r.decls.projections.contains x.hash do
      throwError "expected to compile the field in its defining environment"

def consume (d : Data) := d.values.length + d.offset
def inspect (x : Nat) := x + shared.values.length

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(Nat.beq (consume shared + inspect 2 + shared.values.length) 93)) none)
  let some r := compile env e 1024 | throwError "could not compile closed field"
  let some (.defnInfo d) := env.find? ``shared | throwError "missing record"
  let key := Name.num .anonymous d.value.appFn!.appArg!.hash.toNat
  let uses := r.val.decls.filter (·.name == key)
  unless uses.size == 1 do throwError "emitted {uses.size} copies of the closed field"
  unless evaluate env e == .true do throwError "incorrect projection result"

def nextEq (a b : Nat) : Decidable (a = b) :=
  if h : a + 1 = b + 1 then isTrue (Nat.add_right_cancel h)
  else isFalse fun e => h (congrArg (· + 1) e)

def different (a b : Nat) : Decidable (a ≠ b) :=
  if h : a = b then isFalse (fun ne => ne h) else isTrue h

run_cmd liftTermElabM do
  for (term, expected) in [
      (← `(@decide _ (nextEq 7 7)), LBool.true),
      (← `(@decide _ (nextEq 7 8)), .false),
      (← `(@decide _ (different 1 1)), .false),
      (← `(@decide _ (different 2 1)), .true)] do
    let expr ← Term.elabTermEnsuringType term (mkConst ``Bool)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars expr
    let env := (← getEnv).toKernelEnv
    let some r := compile env e 512 | throwError "could not compile {e}"
    unless evaluate env e == expected do logError m!"incorrect value for {e}"
    if e.appArg!.isAppOf ``nextEq then
      let .call i #[_,_] := r.val.main | throwError "expected a direct comparison for {e}"
      unless r.val.decls[i]!.name == ``Nat.beq do throwError "expected a natural equality test"

end Lean.Kernel.VM.Core.ProjectionTests
