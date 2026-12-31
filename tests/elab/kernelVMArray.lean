module

meta import all Lean.Kernel.VM.Core.Array
meta import all Lean.Kernel.VM.Core.List
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Refinement
meta import all Lean.Kernel.VM.Refinement.Nat
meta import all Lean.Kernel.VM.Refinement.NatCode
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.CompilerBase
meta import all Lean.Kernel.VM.Refinement.Link
meta import all Lean.Kernel.VM.Scalar
meta import Lean.Elab.Command

/-! Compile closed array expressions using a literal-only recursive operand compiler. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

meta def arrays (env : Kernel.Environment) : Nat → Lower env
  | 0 => fun _ _ _ => none
  | d+1 => fun Γ e ds =>
    match e with
    | .lit (.natVal n) =>
      if h : Scalar.bounded n then some (.lit n h fun _ => .refl) else none
    | e => do (← selectArray (arrays env d) e) Γ ds

meta def checkArray (env : Kernel.Environment) (e : Expr) (expected : Nat) : IO Unit := do
  let some x := arrays env 20 [] e .empty | throw (IO.userError s!"not compiled: {e}")
  let some .nat := x.data? | throw (IO.userError "expected Nat")
  let p : Program := ⟨x.decls, x.code, Lean.Kernel.VM.fields, {}, fun _ _ _ _ tbl => tbl⟩
  let init : Store := { left := 10000, state := {p.state with decls := p.decls} }
  let (.nat n, _) := (eval p 10000 #[] p.main).run init | throw (IO.userError "expected number")
  unless n = expected do throw (IO.userError s!"expected {expected}, got {n}")

run_cmd do
  let env := (← getEnv).toKernelEnv
  for (ctx, expected) in [(env,true),((← mkEmptyEnvironment).toKernelEnv,false)] do
    let checks : ListChecks ctx := {}
    for answer in [checks.arraySize matches .isTrue _, checks.arrayDefault matches .isTrue _,
                   checks.arrayBang matches .isTrue _] do
      unless answer == expected do throwError "expected the size checks to use the current environment"
  let a := mkConst ``Nat
  let rep := mkApp3 (mkConst ``Array.replicate [0]) a (mkRawNatLit 2) (mkRawNatLit 4)
  let set := mkApp4 (mkConst ``Array.set! [0]) a rep (mkRawNatLit 1) (mkRawNatLit 7)
  let get (t : Expr) (n : Nat) :=
    mkApp4 (mkConst ``Array.getD [0]) a t (mkRawNatLit n) (mkRawNatLit 11)
  let size (t : Expr) := mkApp2 (mkConst ``Array.size [0]) a t
  let proof := mkApp (mkConst ``Nat.lt_succ_self) (mkRawNatLit 1)
  let written := mkApp5 (mkConst ``Array.set [0]) a rep (mkRawNatLit 1) (mkRawNatLit 8) proof
  checkArray env (mkApp4 (mkConst ``Array.getInternal [0]) a written (mkRawNatLit 1) proof) 8
  checkArray env (get set 0) 4
  checkArray env (get set 1) 7
  checkArray env (get set 2) 11
  let unchanged := mkApp4 (mkConst ``Array.setIfInBounds [0]) a set (mkRawNatLit 3) (mkRawNatLit 6)
  checkArray env (get unchanged 1) 7
  let push := mkApp3 (mkConst ``Array.push [0]) a rep (mkRawNatLit 5)
  checkArray env (get push 2) 5
  checkArray env (size (mkApp2 (mkConst ``Array.pop [0]) a push)) 2
  let items := mkApp2 (mkConst ``Array.toList [0]) a set
  for key in [``Array.mk, ``List.toArray] do
    checkArray env (get (mkApp2 (mkConst key [0]) a items) 1) 7
  let nested := mkApp3 (mkConst ``Array.replicate [0]) (mkApp (mkConst ``Array [0]) a) (mkRawNatLit 2) rep
  checkArray env (size nested) 2
  for bad in [size (mkRawNatLit 1), get (mkRawNatLit 0) 0, get nested 0,
      mkApp3 (mkConst ``Array.push [0]) a rep rep] do
    if (arrays env 20 [] bad .empty).isSome then throwError "accepted an operand with the wrong representation"

end Lean.Kernel.VM.Core
