module

meta import Lean
import Lean.ToExpr
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Record
meta import all Lean.Kernel.VM.CompilerBase
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.Core.Signature
meta import all Lean.Kernel.VM.Core.Environment

/-! Compile literal tables directly, including nested and computed entries. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

inductive Row where
  | scalar (n : Nat)
  | other (n : Nat)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let lib := { nums := numerals env, dec := decisions env : Library env }
  let emit := lower lib 2
  for (term, first) in [((← `([Row.scalar 1, Row.scalar 3])), 1), ((← `(#[Row.other 2, Row.other 3])), 2)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some out := emit [] e .empty | throwError "table required a separate pass for each wrapper"
    let xs ← match out.code with
      | .array xs | .list xs => pure xs
      | _ => throwError "expected a literal table"
    let [.call i #[.lit (.natVal a)], .call j #[.lit (.natVal 3)]] := xs.toList
      | throwError "unexpected code for scalar fields"
    unless i == j && a == first do throwError "incorrect wrapper argument"

universe u v in
structure MixedCell (α : Sort (max u v)) (β : Sort (imax u v))
    (γ : Sort u) (δ : Sort v) : Type (max u v) where
  x : α
  y : β
  z : γ
  w : δ

run_cmd do
  let env := (← getEnv).toKernelEnv
  for (n,needed) in [(``Prod.mk,false), (``Option.some,false), (``PProd.mk,true),
      (``PSigma.mk,true), (``Subtype.mk,true), (``MixedCell.mk,true)] do
    let some (.ctorInfo info) := env.find? n | throwError "expected constructor {n}"
    unless levelDependentFields info.type == needed do
      throwError "incorrect universe dependency for {n}"
    let arity := info.numParams + info.numFields
    for i in [:4] do
      let us := info.levelParams.zipIdx.map fun (_,j) =>
        if i.testBit j then Level.succ .zero else .zero
      let ty := info.type.instantiateLevelParams info.levelParams us
      unless ctorMask env info (mkConst n us) arity == maskOf env arity ty true do
        throwError "incorrect field mask for {n} at {us}"

structure Cell where
  value : Option Nat

inductive Item where
  | point (x y : Nat)
  | other (x y : Nat)
  | scale (x y z : Nat)
  deriving Lean.ToExpr

run_cmd do
  let env := (← getEnv).toKernelEnv
  let emit := lower (env := env) {nums := numerals env, dec := decisions env} 64
  let ps := (List.range 12).map fun i => Item.point i (i + 1)
  let ts := (List.range 12).map fun i => Item.scale 0 i 7
  for e in [toExpr ps, toExpr ts, toExpr ps.toArray, toExpr ts.toArray] do
    let some out := emit [] e .empty | throwError "failed to compile the table"
    unless out.code matches .call _ #[] do
      throwError "expected a single constant for {e}"
  let mixed := Item.other 0 1 :: ps
  let some out := emit [] (toExpr mixed) .empty | throwError "failed to compile a mixed table"
  if out.code matches .call _ #[] then throwError "ignored a change of constructor"

def checkItems (xs : List Item) : Bool :=
  (xs.map fun r => match r with
    | .point a b => a + b
    | _ => 999).sum == 144

run_cmd do
  let env := (← getEnv).toKernelEnv
  let ps := (List.range 12).map fun i => Item.point i (i + 1)
  for (rows,expected) in [(ps,LBool.true),(Item.other 0 1 :: ps,.false)] do
    let d := mkApp (mkConst ``checkItems) (toExpr rows)
    unless evaluate env d == expected do
      throwError "incorrect result after reading the table"

instance : Inhabited Cell := ⟨⟨none⟩⟩

def cells := #[Cell.mk (some 11)]

run_cmd do
  let env := (← getEnv).toKernelEnv
  let emit := lower (env := env) {nums := numerals env, dec := decisions env} 128
  let elem := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let nil := mkApp (mkConst ``List.nil [.zero]) elem
  for x in [mkApp (mkConst ``Array.empty [.zero]) elem,
            mkApp2 (mkConst ``Array.emptyWithCapacity [.zero]) elem (mkRawNatLit 2),
            mkApp2 (mkConst ``List.toArray [.zero]) elem nil] do
    let some out := emit [] x .empty | throwError "could not compile empty array {x}"
    unless out.decls.layouts.signatures.contains (literalKey elem) do
      throwError "an empty array discarded its element layout"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let emit := lower (env := env) {nums := numerals env, dec := decisions env} 1024
  let row := List.replicate 32 "x"
  let rows := #[row, row, "y" :: row.tail]
  let pairs : Array (Nat × Nat × Nat) := #[(1, 2, 3), (1, 2, 3), (1, 2, 4)]
  for input in [toExpr rows, toExpr rows.toList, toExpr pairs, toExpr pairs.toList] do
    let some out := emit [] input .empty | throwError "could not compile literal rows"
    let xs ← match out.code with
      | .array xs | .list xs => pure xs
      | _ => throwError "missing literal table"
    let [.call i #[], .call j #[], .call k #[]] := xs.toList
      | throwError "did not share closed table entries"
    unless i == j && i != k do throwError "did not distinguish rows with different heads"

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `((#[1, 2, 3] : Array Nat).size = 3), LBool.true),
      (← `((#[Int.ofNat 3, Int.negSucc 4][0] + 1) = 4), .true),
      (← `((#[Int.ofNat 3, Int.negSucc 4][1] + 1) = 4), .false),
      (← `((cells[0]!).value.getD 0 = 11), .true),
      (← `((cells[1]!).value.getD 0 = 11), .false),
      (← `((Array.get!Internal cells 1).value.isNone = true), .true),
      (← `((cells.getD 0 ⟨none⟩).value.getD 0 = 11), .true),
      (← `((cells.getD 1 ⟨none⟩).value.getD 0 = 0), .true),
      (← `((#[] : Array Nat).size = 0), .true),
      (← `((#[] : Array Bool).getD 0 true = true), .true),
      (← `((#[] : Array Int).getD 0 2 = 1), .false),
      (← `((let i := 3; #[i, Nat.succ i, 5][1]) = 4), .true),
      (← `((#[Int.neg 3, 5, Int.sub 7 9][2]) = Int.neg 2), .true),
      (← `((#[#[1, 2], #[3, 4]][1][0]) = 3), .true),
      (← `((#[#[1, 2], #[]][1]).getD 0 4 = 4), .true),
      (← `((let ns : List Nat := []; ns.toArray.size) = 0), .true),
      (← `((let ns : List Nat := []; (Array.mk ns).size) = 1), .false),
      (← `((let ns : List Nat := []; (ns.toArray.push 7).getD 0 0) = 7), .true),
      (← `((List.toArray [1, 2, 3]).size = 4), .false),
      (← `(Array.getD (Array.mk [1, 2, 3]) 7 8 = 8), .true),
      (← `((let ns := [1, 2, 3]; ns.toArray[2]!) = 3), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    if p.val.decls.any (fun d => d.name == ``List.nil || d.name == ``List.cons) then
      throwError "compiled intermediate list constructor calls for {e}"
    let actual := evaluate env e
    unless actual == expected do
      logError "unexpected result {actual} for {e}, expected {expected}"

end Lean.Kernel.VM.Core

namespace Lean.Kernel.VM.Core
open Lean

open Meta Elab Command

opaque unknownTail : List Nat

-- Missing list operands must fail before any alternative layout is attempted.
run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let list := mkApp (mkConst ``List [.zero]) nat
  let nil := fun t => mkApp (mkConst ``List.nil [.zero]) t
  let cons := fun t => mkApp3 (mkConst ``List.cons [.zero]) t
  let flatten := mkApp2 (mkConst ``List.flatten [.zero]) nat
  let map := mkApp4 (mkConst ``List.map [.zero,.zero]) nat nat (mkLambda `x .default nat (mkBVar 0))
  for (depth,nest) in [(16, cons nat (mkRawNatLit 1)), (14, map),
      (8, fun x => flatten (cons list x (nil list))),
      (8, fun x => flatten (cons list (nil nat) (cons list x (nil list))))] do
    let xs := (List.range depth).foldl (fun x _ => nest x) (mkConst ``unknownTail)
    let len := mkApp2 (mkConst ``List.length [.zero]) nat xs
    let e := mkApp2 (mkConst ``Nat.beq) len (mkRawNatLit 0)
    let start ← IO.getNumHeartbeats
    unless evaluate env e == .undef do throwError "accepted an opaque list"
    let work := (← IO.getNumHeartbeats) - start
    if work > 1000000 then logError m!"repeated lowering of list operands ({work} heartbeats)"
  let meth := Expr.forallE .anonymous nat nat .default
  let id := mkLambda `x .default nat (mkBVar 0)
  let fs := cons meth id (nil meth)
  let mapFn := mkApp4 (mkConst ``List.map [.zero,.zero]) meth meth
    (mkLambda `f .default meth (mkBVar 0))
  let capture := mkApp4 (mkConst ``List.map [.zero,.zero]) nat nat (mkLambda `x .default nat
    (mkApp2 (mkConst ``Nat.add) (mkBVar 1) (mkBVar 0)))
  let emit := lower (env := env) {nums := numerals env, dec := decisions env} 256
  for (depth,nest) in [(12, mapFn), (16, cons meth id)] do
    let body := (List.range depth).foldl (fun x _ => nest x) (mkBVar 0)
    let e := mkLet `fs (mkApp (mkConst ``List [.zero]) meth) fs body
    let start ← IO.getNumHeartbeats
    let some r := emit [] e .empty | throwError "could not compile a list of closures"
    unless r.result matches .data (.methods ..) do throwError "lost method layout"
    let work := (← IO.getNumHeartbeats) - start
    if work > 1000000 then logError m!"repeated compilation of method lists ({work} heartbeats)"
  let input := (List.range 17).foldl (fun xs _ => capture xs) (mkConst ``unknownTail)
  let start ← IO.getNumHeartbeats
  unless (emit [] (mkLet `n nat (mkRawNatLit 1) input) .empty).isNone do
    throwError "compiled an unavailable input to a captured callback"
  let work := (← IO.getNumHeartbeats) - start
  if work > 1000000 then logError m!"repeated lowering during callback fusion ({work} heartbeats)"
  let singleton := cons nat (mkRawNatLit 0) (nil nat)
  let nested := (List.range 12).foldl (fun x _ =>
    let len := mkApp2 (mkConst ``List.length [.zero]) nat x
    mkApp4 (mkConst ``List.map [.zero,.zero]) nat nat (mkLambda `x .default nat len) singleton)
    (mkConst ``unknownTail)
  let start ← IO.getNumHeartbeats
  unless (emit [] nested .empty).isNone do throwError "compiled an unavailable map callback"
  let work := (← IO.getNumHeartbeats) - start
  if work > 1000000 then logError m!"repeated compilation under map callbacks ({work} heartbeats)"

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(((List.map (fun (x y : Nat) => x + y) [2,3]).map (fun f => f 4)) = [6,7]), LBool.true),
      (← `((let k := 2; (List.map (fun (f : Nat → Nat) => f k) [Nat.succ, id]) = [3,3])), .false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let env := (← getEnv).toKernelEnv
    unless evaluate env e == expected && Kernel.VM.Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"wrong result for {e}"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let count := 2048
  let ty := mkConst ``Nat
  let mut xs := mkApp (mkConst ``List.nil [.zero]) ty
  for i in [0:count] do
    xs := mkApp3 (mkConst ``List.cons [.zero]) ty (mkRawNatLit i) xs
  let arr := mkApp2 (mkConst ``List.toArray [.zero]) ty xs
  let size := mkApp2 (mkConst ``Array.size [.zero]) ty arr
  let e := mkApp2 (mkConst ``Nat.beq) size (mkRawNatLit count)
  let some p := compile env e 8 | throwError "literal length exhausted compiler depth"
  unless p.val.decls.size == 2 do throwError "unexpected declarations for a literal"
  unless (run p.val).answer == .true do throwError "incorrect array size"

end Lean.Kernel.VM.Core
