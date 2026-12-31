module
meta import all Lean.Kernel.VM.Spec
meta import Lean
meta import all Lean.Kernel.VM.Spec
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Definition
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Environment
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.Core.Join
meta import all Lean.Kernel.VM.Core.Layout
meta import all Lean.Kernel.VM.Core.Eliminator
meta import all Lean.Kernel.VM.Core.Beta
meta import all Lean.Kernel.VM.Refinement.Nat

/-! Join constructor layouts at control-flow merges and in lists of values. -/

namespace Lean.Kernel.VM.Core.JoinTests
open Lean Meta Elab Command

-- Comparing each suffix with the earlier ones makes a wide sum expensive.
run_cmd do
  let name := Name.num `Row (← IO.getNumHeartbeats)
  let row i := Refinement.ScalarType.record (.num name i) i .nil
  let rows offset := ((List.range 90).map fun i => row (offset + i)).foldr
    Refinement.ScalarType.choice (row (offset + 90))
  let a := rows 0
  let b := rows 91
  let start ← IO.getNumHeartbeats
  let some joined := Widen.common a b | throwError "could not join wide sums"
  let work := (← IO.getNumHeartbeats) - start
  if work > 20000 then throwError "revisited alternatives of a wide sum ({work})"
  unless joined.val != a && joined.val != b do throwError "lost an alternative"

-- Both fields mention the same layout. The second may refer to it under
-- another constructor. Join each pair of input layouts just once.
run_cmd do
  for nested in [false, true] do
    let pair (t : Refinement.ScalarType) : Refinement.ScalarType :=
      .record ``Prod.mk 0 (.cons t (.cons (if nested then .list t else t) .nil))
    let a := Nat.iterate pair 12 (.emptyList .nat)
    let b := Nat.iterate pair 12 (.list .nat)
    let start ← IO.getNumHeartbeats
    let some joined := Widen.common a b | throwError "could not join product layouts"
    if (← IO.getNumHeartbeats) - start > 20000 then
      throwError "repeated joins for shared product layouts"
    unless joined.val == b do throwError "incorrect product layout join"

-- Both branches reuse the same layout. In the second branch it occurs
-- four levels deeper. Sharing must be independent of the path to the field.
open Refinement in
run_cmd do
  let name := Name.num `Pair (← IO.getNumHeartbeats)
  let pair t := ScalarType.record name 0
    (.cons t (.cons (Nat.iterate ScalarType.list 4 t) .nil))
  let a := Nat.iterate pair 96 (.list .nat)
  let b := Nat.iterate pair 96 (.chunk .nat)
  let start ← IO.getNumHeartbeats
  let some joined := Widen.common a b | throwError "could not join nested products"
  let work := (← IO.getNumHeartbeats) - start
  if work > 10000 then throwError "revisited a shared field at different depths ({work})"
  unless joined.val == b do throwError "incorrect product layout"

-- A differing leaf may be below many identical constructor prefixes.
open Refinement in
run_cmd do
  let mut seen := Std.HashSet.emptyWithCapacity 128
  let mut t := ScalarType.nat
  for _ in [:128] do
    t := .choice (.record `L 0 (.cons t .nil)) (.record `R 1 (.cons t .nil))
    seen := seen.insert (hash t)
  if seen.size < 100 then throwError "only {seen.size} distinct hashes for 128 nested layouts"

-- An empty list supplies a hint. The last field disagrees after
-- both preceding layouts have been joined. Each level shares the
-- previous two, so discarding those joins repeats the work.
open Refinement in
run_cmd do
  let pair a b := ScalarType.record ``Prod.mk 0 (.cons a (.cons b .nil))
  let layout (empty : Bool) (n : Nat) :=
    let next (p : ScalarType × ScalarType) :=
      let elem := ScalarType.list (pair (pair p.1 p.2) (if empty then .bool else .nat))
      (if empty then ScalarType.emptyList elem else .list elem, p.1)
    (Nat.iterate next n (.nat, .nat)).1
  for n in [16,32] do
    let a := layout true n
    let b := layout false n
    for (x,y) in [(a,b),(b,a)] do
      let start ← IO.getNumHeartbeats
      let some joined := Widen.common x y | throwError "could not join an empty list"
      let work := (← IO.getNumHeartbeats) - start
      unless joined.val == b do throwError "changed a nonempty layout"
      if work > 10000 then throwError "revisited shared fields after a failed join ({work})"

-- A cached function can accept a narrower layout. Both the argument
-- and the parameter contain a shared product with a common first field.
run_cmd do
  let name := Name.num `Pair (← IO.getNumHeartbeats)
  let pair (t : Refinement.ScalarType) : Refinement.ScalarType :=
    .record name 0 (.cons t (.cons t .nil))
  let param (x t : Refinement.ScalarType) :=
    Refinement.Slot.value (Nat.iterate pair 9 (.record ``Prod.mk 0 (.cons x (.cons t .nil))))
  let a := param (Nat.iterate pair 12 .nat) (.emptyList .nat)
  let b := param ((List.range 12).foldl (fun t _ => pair t) .nat) (.list .nat)
  let start ← IO.getNumHeartbeats
  unless (fitSlots [a] [b]).isSome do throwError "failed to widen shared product"
  if (← IO.getNumHeartbeats) - start > 20000 then
    throwError "expanded the product when checking for reuse"
  if (fitSlots [b] [a]).isSome then throwError "narrowed a list to an empty list"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let list := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let adapt := fun src dst =>
    let x : Output env [.value src] (.bvar 0) .empty := .var 0 (.data src) rfl
    (x.shareArgument list [.value dst]).result
  unless adapt (.list .nat) (.chunk .nat) == .data (.chunk .nat) do
    throwError "expected to reuse the compiled list argument"
  unless adapt (.chunk .nat) (.list .nat) == .data (.chunk .nat) do
    throwError "narrowed a packed argument"
  unless adapt (.list .nat) (.chunk .bool) == .data (.list .nat) do
    throwError "reused an incompatible element type"
  unless adapt (.emptyList .nat) (.chunk .nat) == .data (.emptyList .nat) do
    throwError "lost a known empty argument"
  let narrow := Refinement.ScalarType.record ``Ordering.lt 0 .nil
  let wide := Refinement.ScalarType.choice narrow (.record ``Ordering.eq 1 .nil)
  unless adapt (.list narrow) (.chunk wide) == .data (.list narrow) &&
      adapt (.chunk narrow) (.chunk wide) == .data (.chunk narrow) do
    throwError "reused a previous call's extra constructors"
  let field := fun t => Refinement.ScalarType.record ``Prod.mk 0 (.cons t (.cons .nat .nil))
  let empty := field (.emptyList .nat)
  let full := field (.list .nat)
  for (src,dst) in [(Refinement.ScalarType.list empty, Refinement.ScalarType.chunk full),
      (.chunk empty, .chunk full), (.list narrow, .chunk wide)] do
    let x : Output env [.value src] (.bvar 0) .empty := .var 0 (.data src) rfl
    unless (x.shareArgument list [.value dst] (mkConst ``Bool)).result == .data src do
      throwError "previous scalar helper hid an empty field or added a constructor"

-- Inspect each shared field layout once when reusing an earlier argument.
open Refinement in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair t := ScalarType.record ``Prod.mk 0 (.cons t (.cons t .nil))
  let src := Nat.iterate pair 30 (.list .nat)
  let dst := Nat.iterate pair 30 (.chunk .nat)
  let x : Output env [.value src] (.bvar 0) .empty := .var 0 (.data src) rfl
  let y := x.shareArgument (mkConst ``Prod [.zero,.zero]) [.value dst]
  unless y.result == .data dst do throwError "could not share a nested pair"

def mirror (x : Ordering × Nat) := (x,x)

def mirrorCalls (first : Bool) : Bool :=
  let p := mirror ((if first then Ordering.lt else Ordering.eq), 0)
  let q := mirror (.lt, 1)
  p.1.1 == q.2.1

run_cmd do
  let env := (← getEnv).toKernelEnv
  for (input,expected) in [(``Bool.true,LBool.true),(``Bool.false,.false)] do
    let e := mkApp (mkConst ``mirrorCalls) (mkConst input)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 4000 == expected do
      throwError "wrong result for a pair-valued helper"
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let key := mkApp (mkConst ``mirror) (mkBVar 0)
  let a := Refinement.ScalarType.record ``Ordering.lt 0 .nil
  let b := Refinement.ScalarType.record ``Ordering.eq 1 .nil
  let pair := fun t => Refinement.ScalarType.record ``Prod.mk 0 (.cons t (.cons .nat .nil))
  let some x := lower lib 512 [.value (pair (.choice a b))] key .empty
    | throwError "could not compile a pair-valued helper"
  let some y := lower lib 512 [.value (pair a)] key x.decls
    | throwError "could not call the helper with a narrower input"
  let .call i _ := x.code | throwError "expected a helper"
  let .call j _ := y.code | throwError "expected a second call"
  unless i == j && x.decls.size == y.decls.size do
    throwError "specialized a reusable pair-valued helper twice"

namespace NestedLists

def copy (xs : List (List Nat)) := xs.map id

def varied : Bool := (copy ([[1], []].map id)).length == 2

opaque unused (x : Nat) : Nat := x

def singleton : Bool :=
  match copy [[]] with
  | [] => false
  | xs :: _ => (xs.map unused).isEmpty

run_cmd do
  let env := (← getEnv).toKernelEnv
  let input := mkConst ``singleton
  let (first,s) := (Session.empty env).eval (mkConst ``varied)
  unless first == .true && Spec.evalBool (.kernel env) input 10000 == .true &&
      evaluate env input == .true do throwError "expected two true decisions"
  unless (s.eval input).1 == .true do
    throwError "previous call hid an empty list from the next decision"

def pair (xs : List Nat × Nat) := (xs, xs)

def nonempty : Bool :=
  let p := pair ([1],0)
  p.1.1.length == 1

def empty : Bool :=
  let p := pair ([],0)
  (p.1.1.map unused).isEmpty

def nested : Bool := nonempty && empty

run_cmd do
  let env := (← getEnv).toKernelEnv
  let input := mkConst ``empty
  let (first,s) := (Session.empty env).eval (mkConst ``nonempty)
  unless first == .true && Spec.evalBool (.kernel env) input 10000 == .true &&
      evaluate env input == .true do throwError "expected two true decisions"
  unless (s.eval input).1 == .true do
    throwError "previous call hid an empty record field from the next decision"
  let both := mkConst ``nested
  unless evaluate env both == .true && Spec.evalBool (.kernel env) both 10000 == .true do
    throwError "previous call hid an empty record field within the same decision"

end NestedLists

inductive Op where
  | halt
  | add (n : Nat)
  | apply (f : Nat → Nat) (x : Nat)

def run : Op → Nat
  | .halt => 11
  | .add n => n+2
  | .apply f x => f x

def choose (x y : Bool) (n : Nat) : Op :=
  if x then
    if y then .apply (fun v => v+n) 5 else .halt
  else
    if y then .add n else .halt

def transform : Op → Op
  | .halt => .add 10
  | .add _ => .halt
  | .apply f n => .apply f (n+2)

def flatten : Option Op → Nat
  | none => 0
  | some a => run a

def alternate (x y : Bool) : Option Op :=
  if x then
    if y then some .halt else none
  else
    if y then some (.add 7) else some .halt

def pair (x : Bool) : Op × Op :=
  if x then (.halt,.add 2) else (.add 3,.halt)

def first : List Op → Nat
  | [] => 0
  | op :: _ => run op

def ends (x : Bool) : List Op :=
  if x then [.add 2,.halt] else [.apply (fun y => y+6) 7]

def head (xs : Array Op) := first xs.toList

def listSum : List Op → Nat
  | [] => 0
  | op :: xs => run op + listSum xs

structure State where
  read : Nat → Option Nat
  counter : Nat

def empty : State := ⟨fun _ => none,0⟩

def update (s : State) (i : Nat) : State :=
  ⟨fun j => if i = j then some s.counter else s.read j,s.counter+1⟩

def chooseState (b : Bool) : State := if b then empty else update empty 5

def populate : List Nat → State → Option State
  | [], s => some s
  | i::is, s => do populate is (← some (update s i))

def lookup (xs : List Nat) (i : Nat) : Option Nat := do
  let s ← populate xs empty
  s.read i

structure Handler where
  read : List Nat → Nat

structure Table where
  handlers : List Handler
  deriving Inhabited

def handlersAt (i : Nat) : Nat :=
  let tables : Array Table := #[⟨[⟨fun xs => xs.length⟩]⟩]
  tables[i]!.handlers.length

open Refinement in
run_cmd do
  let empty := ScalarType.emptyList .nat
  unless (Widen.common empty (.emptyList .bottom)).map Subtype.val == some empty do
    throwError "lost a known empty list when its element hints differed"
  let pair := fun t => ScalarType.record ``Prod.mk 0 (.cons t (.cons .nat .nil))
  let xs := ScalarType.chunk (pair empty)
  unless (Widen.common xs (.emptyList (pair (.chunk .nat)))).map Subtype.val == some xs do
    throwError "an empty argument widened a known empty field"
  let tags := ScalarType.choice (.record ``Ordering.lt 0 .nil) (.record ``Ordering.eq 1 .nil)
  let full := pair (.choice tags (.record ``Ordering.gt 2 .nil))
  for xs in [ScalarType.chunk (pair tags), .list (pair tags)] do
    for (x,y) in [(xs,ScalarType.emptyList full),(.emptyList full,xs)] do
      unless (Widen.common x y).map Subtype.val == some xs do
        throwError "an empty argument widened a set of tags"
    if (Widen.common xs (.list full)).map Subtype.val == some xs then
      throwError "ignored a tag of a potentially nonempty input"
  let nested := fun t => ScalarType.list (.chunk (.array (.quot t)))
  let record := fun t => ScalarType.record ``Prod.mk 0
    (.cons (nested .nat) (.cons (nested t) .nil))
  let row := fun t => ScalarType.choice (.record ``Option.none 0 .nil)
    (.record ``Option.some 1 (.cons (record t) .nil))
  for f in [nested, record, row] do
    for (x,y) in [(f .bottom, f .nat), (f .nat, f .bottom)] do
      unless (Widen.common x y).map Subtype.val == some (f .nat) do
        throwError "could not widen through a common prefix"
    unless (Widen.common (f .bool) (f .nat)).isNone do
      throwError "joined incompatible nested fields"

open Refinement in
run_cmd do
  let wide := ScalarType.record ``Handler.mk 0 (.method (.cons (.chunk .nat) .nil) (.data .nat) .nil)
  let narrow := ScalarType.record ``Handler.mk 0 (.method (.cons (.list .nat) .nil) (.data .nat) .nil)
  for xs in [ScalarType.list narrow, .chunk narrow] do
    for (a,b) in [(ScalarType.emptyList wide,xs), (xs,ScalarType.emptyList wide)] do
      unless (Widen.common a b).map Subtype.val == some xs do
        throwError "empty list constrained a nonempty layout"
    if (Widen.common xs (.list wide)).isSome then throwError "incompatible populated lists"

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(handlersAt 0 = 1), LBool.true),
      (← `(handlersAt 0 = 0), .false),
      (← `((chooseState true).read 5 = none), LBool.true),
      (← `((chooseState false).read 5 = some 0), .true),
      (← `(lookup [2,3,7] 2 = some 0), .true),
      (← `(lookup [2,3,7] 7 = some 2), .true),
      (← `(lookup [2,3,7] 3 = some 2), .false),
      (← `(lookup [2,3,7] 9 = none), .true),
      (← `(run (choose true true 4) = 9), LBool.true),
      (← `(run (choose false true 4) = 6), .true),
      (← `(run (choose false false 4) = 11), .true),
      (← `(run (choose true false 4) = 6), .false),
      (← `(run (transform (choose false false 4)) = 12), .true),
      (← `(run (transform (choose false true 4)) = 11), .true),
      (← `(run (transform (choose true true 4)) = 11), .true),
      (← `(flatten (alternate true true) = 11), .true),
      (← `(flatten (alternate true false) = 0), .true),
      (← `(flatten (alternate false true) = 9), .true),
      (← `(flatten (alternate false false) = 9), .false),
      (← `(run (pair false).1 = 5), .true),
      (← `(run (pair true).2 = 4), .true),
      (← `(first [.halt,.add 4] = 11), .true),
      (← `((if true then [3,5].map Nat.succ else [8]).length = 2), .true),
      (← `((if false then [8] else [3,5].map Nat.succ).length = 1), .false),
      (← `(first (ends true) = 4), .true),
      (← `(first (ends false) = 13), .true),
      (← `(head #[.add 3,.halt] = 5), .true),
      (← `(listSum [.add 4,.apply (fun n => n+1) 7,.halt] = 25), .true),
      (← `(listSum [.halt,.add 4,.halt] = 26), .false)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"

inductive Axis where | x | y | z
structure Position where
  axis : Axis
  offset : Nat

def coordinate (p : Position) :=
  let scale := match p.axis with | .x => 1 | .y => 10 | .z => 100
  scale * p.offset

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(coordinate ⟨.x,2⟩ + coordinate ⟨.y,1⟩ + coordinate ⟨.z,3⟩ == 312),LBool.true),
      (← `(coordinate ⟨.x,2⟩ + coordinate ⟨.y,1⟩ + coordinate ⟨.z,3⟩ == 213),.false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some p := compile env e 1000 | throwError "could not compile {e}"
    let count := (p.val.decls.filter (·.name == ``coordinate)).size
    unless count == 1 do throwError "expected one shared declaration, got {count}"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      throwError "incorrect result for {e}"

structure Selector where
  axis : Axis
  select : Nat → Axis

def selected (s : Selector) :=
  let axis := s.select (match s.axis with | .x => 1 | .y => 2 | .z => 3)
  match axis with | .x => 3 | .y => 5 | .z => 7

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let term ← `(selected ⟨.x, fun _ => .y⟩ + selected ⟨.z, fun _ => .z⟩ == 12)
  let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
  let some p := compile env e 1000 | throwError "could not compile {e}"
  let count := (p.val.decls.filter (·.name == ``selected)).size
  unless count == 2 do throwError "merged distinct callback results"
  unless evaluate env e == .true && Spec.evalBool (.kernel env) e 10000 == .true do
    throwError "incorrect result for {e}"

def axisSource (x y : Bool) : Axis :=
  if x then .x else if y then .y else .z

def scaled (a : Axis) (n : Nat) :=
  let scale := match a with | .x => 1 | .y => 10 | .z => 100
  scale * n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(scaled (axisSource true false) 2 + scaled .y 1 + scaled .z 3 == 312),LBool.true),
      (← `(scaled (axisSource false false) 2 + scaled .x 1 + scaled .z 3 == 312),.false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some p := compile env e 1000 | throwError "could not compile {e}"
    let count := (p.val.decls.filter (·.name == ``scaled)).size
    unless count == 1 do throwError "expected calls on narrower layouts to share a body, got {count}"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      throwError "incorrect result for {e}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let term ← `(scaled .x 2 + scaled .y 1 + scaled .z 3 == 312)
  let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
  let some p := compile env e 1000 | throwError "could not compile {e}"
  let count := (p.val.decls.filter (·.name == ``scaled)).size
  unless count ≤ 2 do throwError "expected calls on different constructors to share a body, got {count}"
  unless evaluate env e == .true && Spec.evalBool (.kernel env) e 10000 == .true do
    throwError "incorrect result for {e}"

inductive Tag where
  | t00 | t01 | t02 | t03 | t04 | t05 | t06 | t07
  | t08 | t09 | t10 | t11 | t12 | t13 | t14 | t15
  | t16 | t17 | t18 | t19 | t20 | t21 | t22 | t23
  | t24 | t25 | t26 | t27 | t28 | t29 | t30 | t31

open Refinement in
run_cmd do
  let env := (← getEnv).toKernelEnv
  match lookup : (Decls.kernel env).find? ``Tag.rec with
  | some (.recInfo r) =>
    let args := List.replicate (r.getMajorIdx + 1) (mkRawNatLit 0)
    let fn := mkConst ``Tag.rec [.zero]
    let some recursor := eliminator (e := args.foldl Expr.app fn) 1 lookup args
        (fun ρ => readApps ρ fn args) | throwError "expected Tag.rec"
    let records := recursor.inductiveVal.ctors.zipIdx.map fun (n,i) => ScalarType.record n i .nil
    let x :: xs := records | throwError "expected tags"
    let y :: ys := xs | throwError "expected more than one tag"
    let tail := ys.foldl ScalarType.choice y
    let some fresh := Widen.common x tail | throwError "could not add a disjoint tag"
    unless fresh.val == .choice x tail do throwError "rebuilt the disjoint alternatives"
    let some old := Widen.common y fresh.val | throwError "could not merge a repeated tag"
    let some seen := layouts recursor old.val | throwError "could not read merged alternatives"
    let tags := seen.val.map (·.name)
    unless tags.length == records.length && recursor.inductiveVal.ctors.all tags.contains do
      throwError "a repeated tag changed the set of constructors"
    let wide := xs.foldl ScalarType.choice x
    let some rows := layouts recursor wide | throwError "missing constructor layouts"
    unless rows.val.map (·.name) == recursor.inductiveVal.ctors do
      throwError "left-associated choices changed constructor order"
    let both := ScalarType.choice (.choice x y) (.choice x tail)
    let some combined := layouts recursor both | throwError "missing repeated constructor"
    unless combined.val.map (·.name) == [``Tag.t00, ``Tag.t01] ++ recursor.inductiveVal.ctors do
      throwError "nested choices changed row order or multiplicity"
    let invalid := ScalarType.record ``Tag.t00 recursor.names.size .nil
    unless (layouts recursor (.choice invalid wide)).isNone &&
        (layouts recursor (.choice wide invalid)).isNone do
      throwError "accepted an out-of-range constructor tag"
    let bad := ScalarType.record ``Tag.t00 1 .nil
    unless (layouts recursor (.choice wide bad)).isNone do
      throwError "accepted a field with a mismatched tag"
    have _ : recursor.names = recursor.inductiveVal.ctors.toArray := recursor.names_eq
    unless recursor.names.toList == rows.val.map (·.name) do throwError "mismatched tag table"
  | _ => throwError "missing Tag.rec"

inductive PairResult (α β : Type) where
  | hit (a : α) (b : β)
  | empty

def isEmpty {α β} : PairResult α β → Bool
  | .hit .. => false
  | .empty => true

def readPair (x : PairResult Nat Nat) : Nat :=
  match x with
  | .hit a b => a * 100 + b
  | .empty => 5

def pick (a b : Nat) : PairResult Nat Nat :=
  if a < b then .hit a b else .empty

def usePair (f : Nat → PairResult Nat Nat) (x : Nat) := readPair (f x)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let empty := mkApp2 (mkConst ``PairResult.empty) (mkConst ``Nat) (mkConst ``Bool)
  let other := mkApp2 (mkConst ``PairResult.empty) (mkConst ``Bool) (mkConst ``Nat)
  let some x := lower lib 16 [] empty .empty | throwError "could not compile empty"
  let some y := lower lib 16 [] other x.decls | throwError "could not compile empty again"
  let .call i #[] := x.code | throwError "retained parameters of a constructor without fields"
  let .call j #[] := y.code | throwError "retained parameters after changing types"
  unless i == j do throwError "failed to share a constructor across erased parameters"
  let hit := mkApp4 (mkConst ``PairResult.hit) (mkConst ``Nat) (mkConst ``Nat)
    (mkRawNatLit 2) (mkRawNatLit 3)
  let some z := lower lib 16 [] hit y.decls | throwError "could not compile hit"
  let .call _ #[_,_] := z.code | throwError "retained parameters among runtime fields"
  let some pap := lower lib 16 [] hit.appFn! z.decls | throwError "could not compile partial hit"
  let p := {program x (lower lib 16) with decls := pap.decls}
  let init : Store := {left := 10000, state := {p.state with decls := p.decls}}
  for code in [z.code, .app pap.code #[.lit (.natVal 3)]] do
    let (.ctor ``PairResult.hit 0 #[.nat 2,.nat 3], _) := (eval p 10000 #[] code).run init
      | throwError "inconsistent fields between ordinary and partial constructor calls"
  for (term, expected) in [(← `(isEmpty (PairResult.empty : PairResult Nat Bool)), LBool.true),
      (← `(isEmpty (PairResult.hit 2 false)), .false),
      (← `(readPair (pick 2 3) == 203), .true),
      (← `(readPair (pick 3 2) == 5), .true),
      (← `(usePair (PairResult.hit 4) 5 + readPair (pick 2 3) == 608), .true),
      (← `(usePair (PairResult.hit 4) 5 == 504), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"incorrect result for {e}"

end Lean.Kernel.VM.Core.JoinTests

namespace Lean.Kernel.VM.Core.Widen
open Refinement

run_cmd do
  let row := fun i => ScalarType.record `row i .nil
  let set := ScalarType.choice (row 2) (.choice (row 0) (row 1))
  for (i, rest) in [(0, ScalarType.choice (row 2) (row 1)), (1, .choice (row 2) (row 0)),
      (2, .choice (row 0) (row 1))] do
    let some r := takeTag i set | throwError "missing constructor {i}"
    unless r.rest = rest ∧ r.head = row i do throwError "incorrect remainder"
  unless (takeTag 3 set).isNone do throwError "unexpected constructor"
  let reordered := ScalarType.choice (row 0) (.choice (row 1) (row 2))
  let some ⟨out, _, _⟩ := common set reordered | throwError "incompatible order"
  unless out = set do throwError "changed the order of the left operand"
  let conflict := ScalarType.choice (row 2) (.choice (.record `bad 0 .nil) (row 1))
  unless (common set conflict).isNone do throwError "accepted conflicting tags"

run_cmd do
  let row := fun tag => ScalarType.record `row tag .nil
  let many := fun last =>
    (List.range 512).foldl (fun tail i => ScalarType.choice (row (i+2)) tail) last
  let some ⟨joined,_,_⟩ := common (many (row 0)) (many (row 1)) | throwError "could not join rows"
  unless joined = many (.choice (row 0) (row 1)) do throwError "changed a shared row"
  let wide := fun last =>
    (List.range 512).foldl (fun tail _ => FieldTypes.cons .nat tail) (.cons last .nil)
  let a := wide (row 0)
  for b in [row 0, row 1] do
    let some ⟨fields,_,_⟩ := commonFields a (wide b) | throwError "could not join a record prefix"
    let last := if b == row 0 then b else .choice (row 0) b
    unless fields = wide last do throwError "changed a field in a shared prefix"
  if (commonFields a (wide .bool)).isSome then throwError "accepted conflicting trailing fields"

run_cmd do
  let one := FieldTypes.cons .nat .nil
  let both := FieldTypes.cons .nat (.cons .bool .nil)
  let data := MethodResult.data .nat
  let curried := FieldTypes.method one (.more (.cons .bool .nil) data) .nil
  let grouped := FieldTypes.method both data .nil
  for (x,y) in [(curried,grouped), (grouped,curried)] do
    let some ⟨z,_,_⟩ := commonFields x y | throwError "expected a common calling convention"
    unless z == curried do throwError "changed a callback's first arity"
  for bad in [FieldTypes.method one data .nil, .method (.cons .bool (.cons .nat .nil)) data .nil,
      .method both (.data .bool) .nil] do
    if (commonFields curried bad).isSome then throwError "incompatible callback arguments"

-- Each constructor carries the preceding sum. There are 96 rows
-- but a tree comparison would visit 8^12 leaves.
open Lean Refinement in
run_cmd do
  let name := Name.num `Sum (← IO.getNumHeartbeats)
  let layer (t : ScalarType) :=
    let row i := ScalarType.record (.num name i) i (.cons t .nil)
    ((List.range 7).map row).foldr ScalarType.choice (row 7)
  let leaf := ScalarType.enum name
  -- Fail on the smaller input first if comparison loses sharing.
  for n in [4,11] do
    let x := Nat.iterate layer (n+1) leaf
    let y := Nat.iterate layer n (layer leaf)
    let pair t u := ScalarType.record ``Prod.mk 0 (.cons t (.cons u .nil))
    let start ← IO.getNumHeartbeats
    unless x == y && pair x .nat != pair y .bool do
      throwError "incorrect equality on nested sums"
    if (← IO.getNumHeartbeats) - start > 10000 then
      throwError "expanded the payload of each constructor independently"

-- Each let x := (x, x) shares the two fields. Two branches can build
-- identical layouts independently even when their values differ.
run_cmd do
  let pair (t : Refinement.ScalarType) : Refinement.ScalarType :=
    .record ``Prod.mk 0 (.cons t (.cons t .nil))
  -- Keep the comparison inside the measured region.
  let leaf := Refinement.ScalarType.enum (.num `Enum (← IO.getNumHeartbeats))
  for n in [15,47] do
    let x := Nat.iterate pair (n+1) leaf
    let y := Nat.iterate pair n (pair leaf)
    let z := Nat.iterate pair (n+1) .bool
    let start ← IO.getNumHeartbeats
    unless x == y && x != z do throwError "incorrect product layout comparison"
    if (← IO.getNumHeartbeats) - start > 10000 then
      throwError "compared a shared product layout as a tree"

end Lean.Kernel.VM.Core.Widen
