module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Fuse
meta import all Lean.Kernel.VM.Core.Deferred
meta import all Lean.Kernel.VM.Core.Environment
meta import all Lean.Kernel.VM.Core.Projection
meta import all Lean.Kernel.VM.Core.Primitive
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Run

/-! Combining arithmetic operations preserves argument order and closed subexpressions. -/

namespace Lean.Kernel.VM.Core.FuseTests
open Lean Elab Command Meta

def weighted (a b : Nat) := (3*a + b) / 5
def diff (a b : Nat) := (a + 9 - b) % 17
def affine (a b : Nat) := (a + 11)*(12 - b)
def reverse (a b : Nat) := (b - a) * (a + b)
def diagonal (x : Nat) := reverse x x
def unary (x : Nat) := (x + 2)*(3 + x)
def scaled (x : Nat) := affine x 10
def scale : Nat := 2^20 - 7
def base : Nat := 2^72 + 9
def offset (a b : Nat) := (a + b) % base
def bounded (a b : Nat) := (a % scale + b % scale) % scale
run_cmd do
  let env := (← getEnv).toKernelEnv
  let some ⟨_,info⟩ := definition? env ``reverse 0 | throwError "expected a binary definition"
  let next := lower (env := env) {nums := numerals env, dec := decisions env} 64
  let check := fun args => Fuse.named natOp (numerals env) info next [] args (Deferred.start env #[])
  let a := mkRawNatLit 7
  unless (check [a,a]).isSome && (check [a]).isNone && (check [a,a,a]).isNone do
    throwError "expected fusion only at the declared arity"


run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected, key) in [
      (← `(diagonal 33 = 0), LBool.true, ``diagonal),
      (← `(unary 4 = 42), .true, ``unary),
      (← `(unary 1 = 13), .false, ``unary),
      (← `(scaled 12 = 46), .true, ``scaled),
      (← `(affine 4 9 = 45), LBool.true, ``affine),
      (← `(affine 9 4 = 45), .false, ``affine),
      (← `(reverse 7 11 = 72), .true, ``reverse),
      (← `(reverse 11 7 = 72), .false, ``reverse),
      (← `(weighted 7 9 = 6), LBool.true, ``weighted),
      (← `(weighted 9 7 = 5), .false, ``weighted),
      (← `(diff 4 22 = 0), .true, ``diff),
      (← `(diff 22 4 = 0), .false, ``diff),
      (← `(offset (base - 3) 2 = base - 1), .true, ``offset),
      (← `(offset (base - 3) 3 = 0), .true, ``offset),
      (← `(offset base (base - 1) = base - 1), .true, ``offset),
      (← `(offset base base = base), .false, ``offset),
      (← `(offset (base * base) 5 = 5), .true, ``offset),
      (← `(bounded 1048576 1048576 = 14), .true, ``bounded)] do
    let x ← Term.elabTermAndSynthesize prop (some (mkSort .zero))
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some r := compile env e 1024 | throwError "failed to compile {e}"
    unless Spec.evalBool (.kernel env) e 3000 == expected && evaluate env e == expected do
      logError m!"incorrect arithmetic result for {e}"
    unless r.val.decls.any (fun d => match d.op with
      | .prim (.unary _) .. | .prim (.binary _) .. => d.name == key
      | _ => false) do logError m!"missing combined operation for {e}"

def strict {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | .succ i => k (i+1)

def altered {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | .succ i => k (i+2)

def dependent (x : Nat) := strict x fun y => (x + 2) * y
def nested (x : Nat) := strict x fun y => strict (y * 2) fun z => z + x
def other (x : Nat) := altered x fun y => y * 2

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected, fused) in [
      (← `(dependent 0 = 0), LBool.true, true),
      (← `(dependent 5 = 35), .true, true),
      (← `(nested 7 = 20), .false, true),
      (← `(other 2 = 4), .false, false)] do
    let x ← Term.elabTermAndSynthesize prop (some (mkSort .zero))
    let e ← instantiateMVars (← mkDecide (← instantiateMVars x))
    let some r := compile env e 1024 | throwError "failed to compile {e}"
    unless Spec.evalBool (.kernel env) e 3000 == expected && evaluate env e == expected do
      logError m!"incorrect result for {e}"
    let emitted := r.val.decls.any (fun d => d.op matches .body (.natLet ..))
    unless emitted == fused do logError m!"unexpected strict binding {emitted} for {e}"

end Lean.Kernel.VM.Core.FuseTests

namespace Lean.Kernel.VM.Core.Fuse
open Lean

run_cmd do
  let pair := fun a b => Value.ctor ``Prod.mk 0 #[a,b]
  for d in [0,1,2,17,2^72 + 9] do
    let m := Value.nat d
    let slow := fun x y => match x,y with
      | Value.nat n, Value.nat k => Value.nat (n % k)
      | _,_ => .stuck `expectedNat
    let fast := prepare ``Nat.mod slow .left (.constant m)
    for n in [0,1,d-1,d,d+1,2*d-1,2*d,2*d+1,d*d+5] do
      let .nat v := fast.compile (.nat n) m | throwError "expected Nat"
      unless v == n % d do throwError "wrong remainder for {n} mod {d}"
    unless fast.compile .erased m matches .stuck `expectedNat do throwError "bad operand"
  let forms := [Body.left, .right, .constant (.nat 17), .openFn 1 pair]
  let x := Value.nat 3
  let y := Value.nat 5
  for l in forms do
    for r in forms do
      let f := (combine pair l r).compile x y
      let .ctor _ _ #[a, b] := f | throwError "expected a pair"
      let shape := fun v => match v with
        | Value.nat n => n
        | .ctor _ _ #[.nat m, .nat n] => m * 10 + n
        | _ => 0
      unless shape a == shape (l.compile x y) && shape b == shape (r.compile x y) do
        throwError "fused operands out of order"

end Lean.Kernel.VM.Core.Fuse
