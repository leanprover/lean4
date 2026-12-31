module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Test compilation and evaluation of expressions with shared subterms. -/

namespace Lean.Kernel.VM.Core.SharedExprTests

-- Optional recognizers translate their inputs to trees. A rejected
-- callback must not expand the shared body before ordinary compilation.
open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let one := mkRawNatLit 1
  let xs := mkApp3 (mkConst ``List.cons [0]) nat one (mkApp (mkConst ``List.nil [0]) nat)
  let body := Nat.iterate (fun t => mkApp2 (mkConst ``Nat.add) t t) 15 (mkBVar 0)
  let fn b := mkLambda `a .default nat (mkLambda `b .default nat b)
  let fold := mkApp5 (mkConst ``List.foldl [0,0]) nat nat (fn body) (mkRawNatLit 0) xs
  let beq := mkApp2 (mkConst ``Nat.beq)
  let inst := mkApp2 (mkConst ``BEq.mk [0]) nat (fn (beq (mkBVar 1) body))
  let cmp := mkApp4 (mkConst ``List.beq [0]) nat inst xs xs
  let motive := mkLambda `n .default nat (mkForall .anonymous .default nat nat)
  let below := mkApp2 (mkConst ``Nat.below [1]) motive (mkBVar 0)
  let step := mkLambda `n .default nat (mkLambda `r .default below (mkLambda `x .default nat
    (mkApp2 (mkConst ``Nat.div) body (mkRawNatLit 2))))
  let loop := mkApp4 (mkConst ``Nat.brecOn [1]) motive one step one
  for (e,expected) in [(beq fold (mkRawNatLit (2^15)),LBool.true), (cmp,.false),
      (beq loop (mkRawNatLit (2^14)),.true)] do
    let start ← IO.getNumHeartbeats
    let some r := compile env e 1024 | throwError "could not compile shared callback"
    let work := (← IO.getNumHeartbeats) - start
    if work > 50000 then throwError "expanded the callback ({work} heartbeats)"
    unless (Lean.Kernel.VM.run r.val 5000).answer == expected do throwError "wrong callback result"

-- Both occurrences of each sum use the same local buffer.
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [
      (← `((fun s : String => s.utf8ByteSize) "x")),
      (← `((fun s : ByteArray => s.size) "x".toByteArray)),
      (← `((fun a : Array Nat => a.size) #[7]))] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let .app (.lam n ty body _) value := e | throwError "expected app {e}"
    let mut size := body
    for _ in [:11] do size := mkApp2 (mkConst ``Nat.add) size size
    let b := mkLet n ty value size
    let input := mkApp2 (mkConst ``Nat.beq) b (mkRawNatLit 2048)
    let some p := compile env input 1024 | throwError "could not compile a shared sum"
    unless (Lean.Kernel.VM.run p.val 1800).answer == .true do throwError "recomputed a shared sum"

-- A buffer in a closure must not disable sharing in the enclosing frame.
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [
      (← `((fun s : String => let f := fun _ : Nat => s.utf8ByteSize; f 0) "x")),
      (← `((fun a : Array Nat => let f := fun _ : Nat => a.size; f 0) #[7]))] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let .app (.lam n ty (.letE fn ft fv body _) _) value := e | throwError "expected let {e}"
    let mut size := body
    for _ in [:13] do size := mkApp2 (mkConst ``Nat.add) size size
    let b := mkLet n ty value (mkLet fn ft fv size)
    let input := mkApp2 (mkConst ``Nat.beq) b (mkRawNatLit 8192)
    let some p := compile env input 1024 | throwError "could not compile a captured buffer"
    unless (Lean.Kernel.VM.run p.val 1800).answer == .true do throwError "recomputed a captured buffer"

-- In each iteration, evaluate the sum once with the current index.
open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let arg := mkStrLit (String.ofList (List.replicate 512 'y'))
  let mut a := mkApp2 (mkConst ``Nat.add) (mkBVar 0)
    (mkApp (mkConst ``String.utf8ByteSize) (mkBVar 1))
  for _ in [:13] do a := mkApp2 (mkConst ``Nat.add) a a
  let expected := mkApp2 (mkConst ``Nat.mul) (mkRawNatLit 8192)
    (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkRawNatLit 512))
  let pred := mkLambda `k .default (mkConst ``Nat) (mkApp2 (mkConst ``Nat.beq) a expected)
  let xs := mkApp (mkConst ``List.range) (mkRawNatLit 6)
  let e := mkLet `s (mkConst ``String) arg
    (mkApp3 (mkConst ``List.all [.zero]) (mkConst ``Nat) xs pred)
  let some p := compile env e 1024 | throwError "could not compile a loop over a shared sum"
  unless (Lean.Kernel.VM.run p.val 2500).answer == .true do throwError "lost sharing after the first iteration"

-- Each iteration has a different string of the same size, so neither
-- the slot nor the size check distinguishes consecutive frames.
open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let ty := mkConst ``String
  let xs := ['a','b','c','d','e','f'].foldr (fun c l =>
    mkApp3 (mkConst ``List.cons [.zero]) ty (mkStrLit (String.ofList (List.replicate 512 c))) l)
    (mkApp (mkConst ``List.nil [.zero]) ty)
  let mut a := mkApp (mkConst ``String.utf8ByteSize) (mkBVar 0)
  for _ in [:13] do a := mkApp2 (mkConst ``Nat.add) a a
  let pred := mkLambda `s .default ty (mkApp2 (mkConst ``Nat.beq) a (mkRawNatLit (512 * 8192)))
  let e := mkApp3 (mkConst ``List.all [.zero]) ty xs pred
  let some p := compile env e 1024 | throwError "could not compile a loop over equal-sized strings"
  unless (Lean.Kernel.VM.run p.val 2500).answer == .true do throwError "retired a reused entry"

def plusPair (x y : Nat) := Nat.add x y
def three (x y z : Nat) := Nat.add (Nat.add x y) z
def ignorePair (_ _ : Nat) := 42
opaque unavailable : Nat
noncomputable def slow (n : Nat) := Nat.rec (motive := fun _ => Nat) 0 (fun _ x => Nat.succ x) n

open Lean in
meta def checkShared (name : Name) (e : Expr) :
    Elab.Command.CommandElabM Unit := do
  let start ← IO.getNumHeartbeats
  let env := (← getEnv).toKernelEnv
  let some p := compile env e 1024 | throwError "could not compile shared {name}"
  let work := (← IO.getNumHeartbeats) - start
  if work > 30000 then throwError "expanded shared {name} ({work} heartbeats)"
  unless (Lean.Kernel.VM.run p.val 1800).answer == .true do throwError "recomputed shared {name}"

def addThunks (f g : Nat → Nat) := Nat.add (f 0) (g 0)

-- A shared expression can occur under lambdas, with or without metadata.
open Lean in
run_cmd do
  let nat := mkConst ``Nat
  for opened in [false,true] do
    for metadata in [false,true] do
      let mut a := if opened then mkBVar 0 else mkRawNatLit 1
      for _ in [:11] do
        let f := mkLambda `u .default nat (a.liftLooseBVars 0 1)
        let arg := if metadata then mkMData {} f else f
        a := mkApp2 (mkConst ``addThunks) arg arg
      let b := if opened then mkLet `x nat (mkRawNatLit 1) a else a
      checkShared ``addThunks (mkApp2 (mkConst ``Nat.beq) b (mkRawNatLit 2048))

-- The let-bound value and the body both contain the preceding expression.
open Lean in
run_cmd do
  let bool := mkConst ``Bool
  for shift in [false,true] do
    let mut a := mkBVar 0
    for _ in [:10] do
      let arg := if shift then a.liftLooseBVars 0 1 else a
      a := mkLet `y bool a (mkApp2 (mkConst ``Bool.and) (mkBVar 0) arg)
    checkShared ``Bool.and (mkLet `x bool (mkConst ``Bool.true) a)
  let env := (← getEnv).toKernelEnv
  let mut body := mkBVar 0
  for _ in [:64] do
    let step := mkApp (mkConst ``Bool.not) (mkBVar 0)
    body := mkLet `x bool step body
  let input := mkLet `x bool (mkConst ``Bool.true) body
  let some r := compile env input 1024 | throwError "could not compile a linear let chain"
  unless r.val.decls.size ≤ 8 && (Lean.Kernel.VM.run r.val 400).answer == .true do
    throwError "created per-node declarations on a linear let chain"

def mixedThunks (f : Nat → Nat) (g : Bool → Nat) := Nat.add (f 0) (g false)

-- Unused parameters need not have the same type at different occurrences.
open Lean in
run_cmd do
  let nat := mkConst ``Nat
  for metadata in [false,true] do
    let wrap := fun f => if metadata then mkMData {} f else f
    let mut a := mkBVar 0
    for _ in [:11] do
      let body := a.liftLooseBVars 0 1
      let f := mkLambda `u .default nat body
      let g := mkLambda `v .default (mkConst ``Bool) body
      a := mkApp2 (mkConst ``mixedThunks) (wrap f) (wrap g)
    let b := mkLet `x nat (mkRawNatLit 1) a
    checkShared ``mixedThunks (mkApp2 (mkConst ``Nat.beq) b (mkRawNatLit 2048))
  -- Reuse the same declaration with both parameters live.
  let f := mkLambda `u .default nat (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 1))
  let g := mkLambda `v .default (mkConst ``Bool)
    (mkApp4 (mkConst ``cond [1]) nat (mkBVar 0) (mkRawNatLit 9) (mkBVar 1))
  let c := mkLet `x nat (mkRawNatLit 1) (mkApp2 (mkConst ``mixedThunks) f g)
  checkShared ``mixedThunks (mkApp2 (mkConst ``Nat.beq) c (mkRawNatLit 2))

-- The two incoming edges of a shared expression can have different parents.
open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  for opened in [false,true] do
    for (name,offset) in [(``Nat.add,false),(``plusPair,false),(``Bool.and,false),(``Nat.add,true),
        (``three,true)] do
      let bool := name == ``Bool.and
      let leaf := if bool then mkConst ``Bool.true else mkRawNatLit 1
      let mut a := if opened then mkBVar 0 else leaf
      for _ in [:11] do
        let l := if offset then mkApp (mkConst ``Nat.succ) a else a
        let r := if offset then mkApp (mkConst ``Nat.pred) a else a
        a := if name == ``three then mkApp3 (mkConst name) l (mkRawNatLit 0) r
          else mkApp2 (mkConst name) l r
      let ty := if bool then mkConst ``Bool else mkConst ``Nat
      let b := if opened then mkLet `x ty leaf a else a
      let e := if bool then b else mkApp2 (mkConst ``Nat.beq) b (mkRawNatLit 2048)
      checkShared name e

    -- An open body must share the work when its argument is a string.
    let str := mkStrLit "x"
    let mut a := mkApp (mkConst ``String.utf8ByteSize) (if opened then mkBVar 0 else str)
    for _ in [:10] do a := mkApp2 (mkConst ``Nat.add) a a
    let b := if opened then mkLet `s (mkConst ``String) str a else a
    let e := mkApp2 (mkConst ``Nat.beq) b (mkRawNatLit 1024)
    checkShared ``String.utf8ByteSize e

  for left in [false,true] do
    let mut a := mkRawNatLit 1
    let one := mkRawNatLit 1
    for _ in [:64] do
      a := if left then mkApp2 (mkConst ``Nat.add) a one else mkApp2 (mkConst ``Nat.add) one a
    let e := mkApp2 (mkConst ``Nat.beq) a (mkRawNatLit 65)
    let some p := compile env e 1024 | throwError "could not compile a linear expression"
    unless p.val.decls.size ≤ 8 && (Lean.Kernel.VM.run p.val 200).answer == .true do
      throwError "created per-node declarations on a linear expression"

-- Naming a common operand must not force it before a conditional chooses an arm.
open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  for bad in [mkConst ``unavailable, mkApp (mkConst ``slow) (mkRawNatLit 5000)] do
    let mut hidden := bad
    for _ in [:4] do hidden := mkApp2 (mkConst ``Nat.add) hidden hidden
    let cond := mkApp2 (mkConst ``Nat.beq) hidden hidden
    let skip := mkApp2 (mkConst ``ignorePair) hidden hidden
    let test := mkApp2 (mkConst ``Bool.and) (mkConst ``Bool.false) cond
    unless evaluate env test 200 == .false &&
        evaluate env (mkApp2 (mkConst ``Nat.beq) skip (mkRawNatLit 42)) 200 == .true do
      throwError "forced an unused operand"

-- Each layer has 32 different expressions with the same hash. Compiling
-- them as a tree would duplicate code at every layer.
open Lean in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let add := mkApp2 (mkConst ``Nat.add)
  let bit (i : Nat) := if i % 2 == 0 then 54795 else 229944
  let mut terms := (Array.range 32).map fun i =>
    (List.range 5).foldl (fun e j => add (mkRawNatLit (bit (i >>> j))) e) (mkRawNatLit 0)
  let mut results := (Array.range 32).map fun i =>
    (List.range 5).foldl (fun e j => bit (i >>> j) + e) 0
  for i in [:14] do
    let shift := 2 ^ (i % 5)
    terms := terms.mapIdx fun j a => add a terms[(j + shift) % 32]!
    results := results.mapIdx fun j a => a + results[(j + shift) % 32]!
  unless terms.all (·.hash == terms[0]!.hash) do throwError "expected colliding terms"
  let e := mkApp2 (mkConst ``Nat.beq) terms[0]! (mkRawNatLit results[0]!)
  let some p := compile env e 1024 | throwError "could not compile shared sums"
  if p.val.decls.size > 1024 then throwError "duplicated shared declarations ({p.val.decls.size})"
  unless (Lean.Kernel.VM.run p.val 50000).answer == .true do throwError "incorrect shared sum"

end Lean.Kernel.VM.Core.SharedExprTests
