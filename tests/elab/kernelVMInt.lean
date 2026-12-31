module

meta import all Lean.Kernel.VM.Core.Int
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Refinement
meta import all Lean.Kernel.VM.Refinement.Nat
meta import all Lean.Kernel.VM.Refinement.IntegerEq
meta import all Lean.Kernel.VM.Refinement.IntegerArithmetic
meta import all Lean.Kernel.VM.Refinement.Order
meta import all Lean.Kernel.VM.Symbolic
meta import all Lean.Kernel.VM.Refinement.NatCode
meta import all Lean.Kernel.VM.Run
meta import all Lean.Kernel.VM.CompilerBase
meta import all Lean.Kernel.VM.Refinement.Link
meta import all Lean.Kernel.VM.Scalar
meta import Lean.Elab.Command

/-! Compile integer primitives over natural literals and check the returned values. -/

namespace Lean.Kernel.VM.Core.IntTests
open Lean Refinement

open Integer.Arithmetic in
run_cmd do
  let c := context (← getEnv).toKernelEnv
  for n in [``Int.decEq, ``Int.instDecidableEq] do
    unless (Rows.read c (mkConst n)).isSome && Integer.checkEq c n do
      throwError "expected equality by sign dispatch at {n}"
    let absent := ``Int.add.match_1
    let missing : Refinement.Context :=
      ⟨.custom (fun name => if name == absent then none else c.env.find? name) 0 0, c.limit, none⟩
    if Integer.checkEq missing n then throwError "accepted {n} without the sign matcher"
  if Integer.checkEq c ``Int.mul then throwError "accepted multiplication as equality"
  for op in [Binary.add, .mul, .tdiv, .tmod, .ediv] do
    let f := mkConst op.name
    unless (Rows.read c f).isSome && validate c op f do
      throwError "expected signed matcher for {op.name}"
    if validate c (if op matches .add then .mul else .add) f then
      throwError "accepted another arithmetic operation for {op.name}"
    let absent := match op with
      | .add | .mul => ``Int.add.match_1
      | .ediv => ``Int.ediv.match_1
      | _ => ``Int.tdiv.match_1
    let missing : Refinement.Context :=
      ⟨.custom (fun n => if n == absent then none else c.env.find? n) 0 0, c.limit, none⟩
    if validate missing op f then throwError "accepted {op.name} without its matcher"

run_cmd do
  let c := context (← getEnv).toKernelEnv
  for i in [2,3,7] do
    let x := Kernel.VM.Derive.Pattern.hole i
    for p in [x, .app (.const ``Nat.succ 0) x] do
      if Integer.Order.view c [] p ≠ Kernel.VM.Derive.run c.env c.limit [] p then
        throwError "incorrect symbolic result for slot {i}"

meta def lower (env : Kernel.Environment) (rules : IntRules env) : Nat → Lower env
  | 0 => fun _ _ _ => none
  | d+1 => fun Γ e ds =>
    match e with
    | .lit (.natVal n) =>
      if h : Scalar.bounded n then some (.lit n h fun _ => .refl) else none
    | e => do (← selectInt (lower env rules d) e rules) Γ ds

meta def check (env : Kernel.Environment) (e : Expr) (expected : Value) : IO Unit := do
  let some x := lower env {} 20 [] e .empty | throw (IO.userError s!"not compiled: {e}")
  let p : Program := ⟨x.decls, x.code, Lean.Kernel.VM.fields, {}, fun _ _ _ _ tbl => tbl⟩
  let init : Store := { left := 10000, state := {p.state with decls := p.decls} }
  let (actual, _) := (eval p 10000 #[] p.main).run init
  match actual, expected with
  | .int a, .int b => if a = b then return
  | .nat a, .nat b => if a = b then return
  | .ctor ``Decidable.intro 0 #[.ctor a .., .erased], .ctor ``Decidable.intro 0 #[.ctor b .., .erased] =>
    if a = b then return
  | _, _ => pure ()
  throw (IO.userError s!"wrong result: {e}")

run_cmd do
  let env := (← getEnv).toKernelEnv
  let unary (key : Name) (x : Expr) := mkApp (mkConst key) x
  let binary (key : Name) (x y : Expr) := mkApp2 (mkConst key) x y
  let pos := unary ``Int.ofNat (mkRawNatLit 3)
  let neg := unary ``Int.negSucc (mkRawNatLit 6)
  let zero := unary ``Int.ofNat (mkRawNatLit 0)
  let numeral := fun n =>
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Int) (mkRawNatLit n)
      (unary ``instOfNat (mkRawNatLit n))
  let absolute := fun x => unary ``Int.natAbs (unary ``Int.neg x)
  check env (binary ``Int.subNatNat (absolute (numeral 2)) (absolute (numeral 7))) (.int (-5))
  check env (unary ``Int.neg neg) (.int 7)
  check env (unary ``Int.natAbs neg) (.nat 7)
  check env (unary ``Int.toNat neg) (.nat 0)
  check env (unary ``Int.toNat pos) (.nat 3)
  for (key,n) in [(``Int.add, -4), (``Int.sub, -10), (``Int.mul, -21), (``Int.ediv, -3),
      (``Int.emod, 2), (``Int.tdiv, -2), (``Int.tmod, -1)] do
    check env (binary key neg pos) (.int n)
  check env (binary ``Int.mul neg neg) (.int 49)
  check env (binary ``Int.mul pos neg) (.int (-21))
  check env (binary ``Int.ediv neg neg) (.int 1)
  check env (binary ``Int.ediv pos neg) (.int 0)
  check env (binary ``Int.ediv pos pos) (.int 1)
  check env (binary ``Int.emod pos neg) (.int 3)
  for key in [``Int.ediv, ``Int.tdiv] do check env (binary key neg zero) (.int 0)
  for key in [``Int.emod, ``Int.tmod] do check env (binary key neg zero) (.int (-7))
  check env (binary ``Int.pow neg (mkRawNatLit 3)) (.int (-343))
  check env (binary ``Int.pow zero (mkRawNatLit 0)) (.int 1)
  check env (binary ``Int.instDecidableEq pos pos) (.dec true)
  check env (unary ``Int.negOfNat (mkRawNatLit 0)) (.int 0)
  check env (unary ``Int.negOfNat (mkRawNatLit 8)) (.int (-8))
  for (m,n,z) in [(2,5,-3), (0,0,0), (3,1,2), (7,7,0)] do
    check env (binary ``Int.subNatNat (mkRawNatLit m) (mkRawNatLit n)) (.int z)
  check env (binary ``Int.decEq pos pos) (.dec true)
  for key in [``Int.decEq,``Int.instDecidableEq] do
    let minusFour := unary ``Int.negSucc (mkRawNatLit 3)
    for (x,y,eq) in [(pos,neg,false), (neg,pos,false), (pos,minusFour,false),
        (minusFour,pos,false), (pos,zero,false), (minusFour,neg,false), (neg,neg,true)] do
      check env (binary key x y) (.dec eq)
    for x in [false,true] do
      let facts := Integer.signs x (!x) false
      unless facts.length == 2 do throwError "Unexpected field assumption for distinct constructors"
  check env (binary ``Int.decLt neg pos) (.dec true)
  check env (binary ``Int.decLt pos pos) (.dec false)
  check env (binary ``Int.decLe neg neg) (.dec true)
  check env (binary ``Int.decLe pos neg) (.dec false)
  let minusOne := unary ``Int.negSucc (mkRawNatLit 0)
  for (x,y,lt,le) in [(minusOne,zero,true,true), (minusOne,minusOne,false,true),
      (zero,minusOne,false,false), (neg,minusOne,true,true), (neg,neg,false,true),
      (zero,zero,false,true), (zero,pos,true,true)] do
    check env (binary ``Int.decLt x y) (.dec lt)
    check env (binary ``Int.decLe x y) (.dec le)
  -- Comparison may need a difference beyond the VM scalar limit.
  let edge := (1 <<< Scalar.maxBits) - 1
  let hi := unary ``Int.ofNat (mkRawNatLit edge)
  let lo := unary ``Int.negSucc (mkRawNatLit (edge-1))
  check env (binary ``Int.decLe hi lo) (.dec false)
  check env (binary ``Int.decLt hi hi) (.dec false)
  check env (binary ``Int.decLt lo hi) (.dec true)
  check env (binary ``Int.decLe lo hi) (.dec true)
  check env (binary ``Int.decLt lo lo) (.dec false)
  for bad in [unary ``Int.toNat (mkRawNatLit 0), unary ``Int.ofNat neg,
      binary ``Int.add pos (mkRawNatLit 1), binary ``Int.pow pos neg, binary ``Nat.add neg pos] do
    if (lower env {} 20 [] bad .empty).isSome then throwError "accepted invalid operands for {bad}"

end Lean.Kernel.VM.Core.IntTests
