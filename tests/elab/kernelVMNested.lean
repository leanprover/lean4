module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Mutual structural recursion through a list field. -/

namespace Lean.Kernel.VM.Core.NestedTests
open Lean Meta Elab Command

inductive Rose where
  | tip (x : Nat)
  | fork (xs : List Rose)

mutual
  def valid : Rose → Bool
    | .tip x => x != 0
    | .fork xs => checkAll xs

  def checkAll : List Rose → Bool
    | [] => true
    | a :: xs => valid a && checkAll xs
end

mutual
  def total : Rose → Nat
    | .tip x => x
    | .fork xs => sum xs

  def sum : List Rose → Nat
    | [] => 0
    | a :: xs => total a + sum xs
end

def input : Rose := .fork [.tip 1, .fork [.tip 2,.fork []], .tip 3]

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(valid (.fork [.fork [.tip 1, .tip 2], .fork [.tip 0]]))) none)
  let some r := compile env e 1024 | throwError "could not compile nested validation"
  let (result,state) := Lean.Kernel.VM.execute r.val defaultFuel false
  unless result.answer == .false && Spec.evalBool (.kernel env) e 30000 == .false do
    throwError "wrong result in a nested recursive hypothesis"
  for decl in state.decls do
    if let .body (.cases ``List _ _ arms) := decl.op then
      if arms.any (fun arm => arm matches .letE _ (.app (.lam ..) _)) then
        throwError "allocated a closure for a saturated list minor"

structure Label where
  key : Nat
  value : Rose

def lookup (xs : List Label) :=
  xs.foldlM (fun (n : Nat) (x : Label) =>
    if x.key == 0 then none else some (n + x.key)) 0

def dependentPair (m : Nat → Type) (f : ∀ i, Nat → m i) (x y : Nat) :
    PProd (m x) Nat := ⟨f x y, y⟩

run_cmd liftTermElabM do
  for (term, expected) in [
      (← `(valid (.tip 0)), LBool.false),
      (← `(valid (.fork [])), .true),
      (← `(valid (.fork [.tip 0,.tip 1])), .false),
      (← `(valid input), .true),
      (← `(valid (.fork [.tip 1,.tip 2,.tip 3,.tip 4])), .true),
      (← `(valid (.fork [.tip 1,.tip 0,.fork [.tip 3]])), .false),
      (← `(total (.fork [.fork [.tip 1,.tip 2],.fork [.tip 3,.tip 4]]) == 10), .true),
      (← `((lookup [⟨1,input⟩,⟨2,.tip 1⟩]).isSome), .true),
      (← `((lookup [⟨1,input⟩,⟨0,.fork []⟩]).isSome), .false),
      (← `(checkAll [.tip 2,input]), .true),
      (← `(checkAll [input,.tip 0]), .false),
      (← `(total input == 6), .true),
      (← `(sum [.tip 8,input] == 6), .false),
      (← `((dependentPair (fun _ => Nat) Nat.add 2 3).2 == 3), .true)] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"incorrect result {evaluate env e} for {e}"

  let term ← `(valid (.tip 1))
  let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
  let some p := compile (← getEnv).toKernelEnv e 512 | throwError "could not compile {e}"
  if p.val.decls.any (·.name == ``PProd.mk) then
    logError "allocated a history pair for a leaf"

mutual
  inductive Formula where
    | lit (n : Nat)
    | both (a b : Formula)
    | some (clauses : Clauses)
    | all (xs : List Formula)
  inductive Clauses where
    | nil
    | extra (test : Formula) (tail : Clauses)
end

mutual
  def ok : Formula → Bool
    | .lit n => n != 0
    | .both a b => ok a && ok b
    | .some cs => anyOK cs
    | .all xs => allOK xs

  def anyOK : Clauses → Bool
    | .nil => false
    | .extra a cs => ok a || anyOK cs

  def allOK : List Formula → Bool
    | [] => true
    | a :: xs => ok a && allOK xs
end

mutual
  def okWF : Formula → Bool
    | .lit n => n != 0
    | .both a b => okWF a && okWF b
    | .some cs => anyOKWF cs
    | .all xs => allOKWF xs
  termination_by t => sizeOf t

  def anyOKWF : Clauses → Bool
    | .nil => false
    | .extra a cs => okWF a || anyOKWF cs
  termination_by t => sizeOf t

  def allOKWF : List Formula → Bool
    | [] => true
    | a :: xs => okWF a && allOKWF xs
  termination_by t => sizeOf t
end

def tree : Formula :=
  .both (.some (.extra (.lit 0) (.extra (.lit 2) .nil))) (.all [.lit 2,.lit 3])

run_cmd liftTermElabM do
  for (term, expected) in [
      (← `(sizeOf tree == 0), LBool.false),
      (← `(sizeOf (Formula.both (.lit 1) (.lit 2)) == 6), .true),
      (← `(ok tree), .true),
      (← `(ok tree == (sizeOf tree == 0)), .false),
      (← `(okWF tree), .true),
      (← `(okWF (.both tree (.lit 0))), .false),
      (← `(okWF (.some (.extra (.lit 0) .nil))), .false),
      (← `(allOKWF [tree,.lit 0]), .false),
      (← `(ok (.both tree (.lit 0))), .false),
      (← `(ok (.some (.extra (.lit 0) .nil))), .false)] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let actual := evaluate env e
    let spec := Spec.evalBool (.kernel env) e 10000
    unless actual == expected && spec == expected do
      logError m!"expected {expected}, got {actual}, spec {spec} for {e}"

def split : Formula → Bool
  | .both _ _ => true
  | _ => false

run_cmd do
  let env := (← getEnv).toKernelEnv
  let mut term := mkApp (mkConst ``Formula.lit) (mkNatLit 2)
  for _ in [:10] do
    term := mkApp2 (mkConst ``Formula.both) term term
  let some r := compile env (mkApp (mkConst ``split) term) 512 | throwError "could not compile tree"
  let profile := Lean.Kernel.VM.run r.val defaultFuel true
  unless profile.answer == .true do throwError "wrong result for shared tree"
  let calls := ((profile.calls.zip r.val.decls).filter (·.2.name == ``Formula.both)).map (·.1)
  if calls.foldl (· + ·) 0 > 64 then throwError "recomputed shared constructors {calls}"

  let lib : Library env := {nums := numerals env, dec := decisions env}
  let some x := lower lib 512 [] (mkApp (mkConst ``ok) term) .empty | throwError "could not compile traversal"
  let n := x.decls.layouts.minors.size
  if n < 2 || n > 3 then throwError "expected one minor per constructor and recursor prefix, got {n}"

end Lean.Kernel.VM.Core.NestedTests
