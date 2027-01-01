module

meta import Lean
meta import all Lean.Kernel.VM.Refinement.Link
meta import all Lean.Kernel.VM.CompilerBase
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Deferred
meta import all Lean.Kernel.VM.InputSlot
meta import all Std.Data.TreeMap.Basic
meta import all Lean.Kernel.VM.Core

/-! Check declaration indices across shared prefixes and a long spine of primitive calls. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command

run_cmd do
  let env := (← getEnv).toKernelEnv
  -- Exercise the same cache key with different constructor metadata.
  let mark := fun (ds : DeclBuffer env) (arity tag params : Nat) =>
    let r := ds.intern (.ctor `item arity tag params) ⟨`item,arity,0,0,.ctor tag params,false⟩ rfl
    (r.table,r.id)
  let (base,i) := mark .empty 2 0 0
  let (same,j) := mark base 2 0 0
  unless i == j && same.size == 1 do throwError "constructor not reused"
  for (arity,tag,params) in [(2,1,0),(2,0,1),(3,0,0)] do
    let (other,k) := mark base arity tag params
    unless k != i && other.size == 2 do throwError "invalid constructor hit"
  let unknown := base.intern (.unknown `item) ⟨`item,0,0,0,.unknown,false⟩ rfl
  unless unknown.id != i do throwError "reused a constructor for an unknown declaration"
  let raw := base.internStatic (.builtin ``List.get?Internal)
  let hit := raw.table.internStatic (.builtin ``List.get?Internal)
  let typed := raw.table.internStatic (.typedBinary ``List.get?Internal)
  let typedHit := typed.table.internStatic (.typedBinary ``List.get?Internal)
  unless hit.id == raw.id && typed.id != raw.id && typedHit.id == typed.id &&
      typedHit.table.toArray[raw.id]!.arity == 3 && typedHit.table.toArray[typed.id]!.arity == 2 do
    throwError "confused erased and explicit type parameters in a primitive call"
  let common := (DeclBuffer.empty (env := env)).push (Refinement.boolDecl true)
  let a := common.push (Refinement.boolDecl false)
  let b := common.push (Refinement.boolDecl true)
  unless a.toArray.map (·.name) == #[``Bool.true,``Bool.false] &&
      b.toArray.map (·.name) == #[``Bool.true,``Bool.true] && common.size == 1 do
    throwError "incorrect indices after appending to a shared prefix"
  let env := (← getEnv).toKernelEnv
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  let mut n := 0
  for i in [:4096] do
    let x := mkApp2 (mkConst ``Nat.add) (mkRawNatLit i) (mkRawNatLit 2)
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) x e
    n := n+1
  let arr := mkApp2 (mkConst ``List.toArray [.zero]) (mkConst ``Nat) e
  let size := mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``Nat) arr
  let goal := mkApp2 (mkConst ``Nat.beq) size (mkRawNatLit n)
  let some p := compile env goal 32 | throwError "could not compile array"
  unless p.val.decls.size == 3 && (run p.val 500000).answer == .true do
    throwError "incorrect declaration table"

structure Tests where
  first : Nat → Bool
  second : Nat → Bool

def pairOfTests : Tests := ⟨fun n => n == 7, fun n => n == 9⟩
def otherTests : Tests := ⟨fun n => n == 8, fun n => n == 10⟩

run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let test (key dict : Name) (n : Nat) :=
    mkApp2 (mkConst key) (mkConst dict) (mkRawNatLit n)
  let a := test ``Tests.first ``pairOfTests 7
  let b := test ``Tests.first ``pairOfTests 8
  let c := test ``Tests.second ``pairOfTests 7
  let d := test ``Tests.first ``otherTests 7
  let projKey (dict : Name) (idx : UInt64 := 0) :=
    mixHash (mkConst dict).hash (mixHash (``Tests).hash idx)
  let some x := lower lib 1024 [] a .empty | throwError "failed to compile method"
  let some entry := x.decls.projections[projKey ``pairOfTests]? | throwError "missing method"
  let cache := {x.decls with projections := x.decls.projections.insert (projKey ``otherTests) entry}
  for (e,expected) in [(a,LBool.true),(b,.false),(c,.false),(d,.false)] do
    let some r := lower lib 1024 [] e cache | throwError "failed to compile {e}"
    let p : Program := ⟨r.decls,r.code,Lean.Kernel.VM.fields,{},fun _ _ _ _ s => s⟩
    unless (run p).answer == expected do throwError "wrong cached result for {e}"
  let some yc := lower lib 1024 [] c x.decls | throwError "failed to compile second method"
  unless yc.decls.projections.contains (projKey ``pairOfTests 0) &&
      yc.decls.projections.contains (projKey ``pairOfTests 1) do
    throwError "distinct field projections on same receiver collided in projections cache"

  let saved := x.decls.published
  let some item := saved.methods[projKey ``pairOfTests]? | throwError "method not exported"
  let collision := {saved with methods := saved.methods.insert (projKey ``otherTests) item}
  let fresh := Deferred.start env x.decls.toArray collision
  for (e,expected,reuse) in [(a,LBool.true,true),(b,.false,true),(c,.false,false),(d,.false,false)] do
    let some r := lower lib 1024 [] e fresh | throwError "failed after importing methods"
    unless r.decls.projections.isEmpty == reuse do throwError "wrong method cache hit for {e}"
    let p : Program := ⟨r.decls,r.code,Lean.Kernel.VM.fields,{},fun _ _ _ _ s => s⟩
    unless (run p).answer == expected do throwError "wrong imported method for {e}"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let test := mkLambda `x .default (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.beq) (.bvar 0) (.bvar 1))
  let a := mkApp test (.bvar 0)
  let b := mkApp test (.bvar 1)
  let some x := lower lib 512 [.value .nat] a .empty | throwError "could not compile open application"
  let cache := x.decls.layouts
  let some hit := cache.reductions[StepEntry.key a]? | throwError "missing open application"
  unless (cache.reuse a).isSome do throwError "missed repeated open application"
  let mixed := {cache with reductions := cache.reductions.insert (StepEntry.key b) hit}
  if (mixed.reuse b).isSome then throwError "confused two local variables"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let lib : Library env := {nums := numerals env, dec := decisions env}
  let lam (b : Expr) := mkLambda `x .default (mkConst ``Bool) b
  let nested (b x : Expr) := mkApp (lam (mkApp (lam b) (mkBVar 0))) x
  let yes := mkConst ``Bool.true
  let no := mkConst ``Bool.false
  for (body, arg, expected) in [(yes,no,LBool.true), (no,yes,.false)] do
    let e := nested body arg
    let some r := lower lib 2 [] e .empty | throwError "expected a direct constant result"
    unless r.decls.layouts.reductions.isEmpty && evaluate env e == expected do
      throwError "did not bypass the discarded arguments of {e}"
  let pair := lam (lam (mkApp (lam (mkApp (lam yes) (mkBVar 2))) (mkBVar 1)))
  let e := mkApp2 pair yes no
  unless (lower lib 2 [] e .empty).isSome && evaluate env e == .true do
    throwError "expected a direct result for grouped applications"
  unless evaluate env (mkApp2 (lam (lam (mkBVar 1))) no yes) == .false do
    throwError "dropped an observed argument of a grouped application"
  for body in [mkBVar 0,mkBVar 1,mkApp (mkConst ``Bool.not) (mkBVar 1)] do
    for arg in [yes,no] do
      let e := nested body arg
      let got := evaluate env e
      unless got != .undef && got == Kernel.VM.Spec.evalBool (.kernel env) e 4000 do
        throwError "dropped an observed argument of {e}"

end Lean.Kernel.VM.Core
