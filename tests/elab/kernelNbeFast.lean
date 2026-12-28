module
import Lean
meta import Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe
import all Lean.Kernel.NbeProofs
import all Lean.Kernel.Nbe.Compiler
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Number

/-!
Compare the optimized evaluator with the abstract machine at exact fuel boundaries.
Exercise repeated calls, partial applications, compiled selectors, cache growth and collisions.
-/

open Lean Lean.Kernel.Nbe
open Lean.Kernel.Nbe.Machine hiding evalBool

example (env : Kernel.Environment) (e : Expr) (fuel bytes slots : Nat) :
    evalBool env e fuel bytes slots = Machine.evalBool env e fuel bytes slots :=
  evalBool_eq_machine env e fuel bytes slots

def digits : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n < 10 then 0 else digits k (n / 10) + 1

def digitTest (e : Nat) := decide (digits (e+1) (2^e) = 307)
def argOrder := ((fun a b c : Nat => a + b * c) 3 4 5) == 23
def shadow := let a := 8 + 1; let b := a * 2; let a := b - a; b + a == 27
def mixed := let f := (· + 1 : Nat → Nat); f (f 10) == 11
def projected := ((fun x : Nat => x + 3), true).1 1 == 4
def custom := @HAdd.hAdd Nat Nat Nat ⟨Nat.sub⟩ 10 3 == 7
def skipped := if 1 < 2 then true else decide (Nat.pow 3 4294967296 = 1)
def recycle (n : Nat) :=
  let v := (n+1)*(n+2)
  let a := v + 1
  let b := (List.range 90).foldl (· + ·) v
  a + b == 2*v + 4006

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let check := fun (e : Expr) (expected : LBool) => do
    let a := Action.eval (.mk e #[]) []
    let some (v, left, _) := Machine.eval ctx 250000 a emptyHeap | throwError "abstract machine stuck on {e}"
    unless observe (some (v, left, emptyHeap)) == expected do throwError "unexpected result {e}"
    let used := 250000 - left
    for n in [0, 1, 2, 3, 4, 5, used-1, used, used+1, used+1023, used+8192] do
      let r := evalBool ctx.env e n
      unless r == (if n < used then .undef else expected) do
        throwError "unexpected result {r} with {n} steps on {e} (needs {used})"
  for c in [``argOrder, ``shadow, ``projected, ``custom, ``skipped] do check (mkConst c) .true
  check (mkConst ``mixed) .false
  check (mkApp (mkConst ``recycle) (mkRawNatLit 17)) .true
  let e := mkApp (mkConst ``digitTest) (mkRawNatLit 1023)
  check e .true
  let measure := fun (f : Unit → LBool) => do
    let before ← IO.getNumHeartbeats
    let r ← IO.lazyPure f
    let allocs := (← IO.getNumHeartbeats) - before
    unless r == .true do throwError "decimal loop failed"
    return allocs
  let fast ← measure fun _ => evalBool ctx.env e
  let baseline ← measure fun _ => observe (run ctx 10000000 (.eval (.mk e #[]) []) [] emptyHeap)
  unless fast < baseline do
    throwError "expected fewer allocations than the unfused machine, got {fast} vs {baseline}"

  -- Populate every slot with the same valid entry to force a collision independently of the hash.
  let entry : Fast.Entry ctx := .entry ``argOrder 0 (Fast.compile ctx ``argOrder 0) rfl
  let table : Fast.Table ctx := Array.replicate (Fast.emptyTable ctx).size entry
  let .eval .. := (Fast.resolve table ``argOrder 0).1.run [] | throwError "missed definition"
  let .stuck := (Fast.resolve table ``argOrder 1).1.run [] | throwError "accepted wrong arity"
  let .done (.nat (.lit 0)) := (Fast.resolve table ``Nat.zero 0).1.run []
    | throwError "name collision"
  let .stuck := (Fast.resolve table ``Nat.zero 1).1.run [] | throwError "bad primitive arity"

inductive Color where
  | red | green | blue | white | orange | silver | black | pink | yellow | gold | gray | cyan

noncomputable def reordered (x : Color) : Nat :=
  Color.casesOn x (nat_lit 9) (nat_lit 5) (nat_lit 3) (nat_lit 4) (nat_lit 8) (nat_lit 0)
    (nat_lit 2) (nat_lit 6) (nat_lit 7) (nat_lit 10) (nat_lit 1) (nat_lit 11)

noncomputable def indirect (x : Color) := reordered x

inductive Mixed where
  | empty
  | payload (n : Nat)

noncomputable def withField (x : Mixed) : Nat :=
  Mixed.rec (motive := fun _ => Nat) (nat_lit 5) (fun n => n) x

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for c in [``Color.ctorIdx, ``reordered, ``indirect, ``withField] do
    let .builtin .. := Fast.compile ctx c 0 | throwError "expected compiled selector {c}"
  let x := mkApp (mkConst ``Mixed.payload) (mkRawNatLit 17)
  for (input, value) in [(x, 17), (mkConst ``Mixed.empty, 5)] do
    let e := mkApp2 (mkConst ``Nat.beq) (mkApp (mkConst ``withField) input) (mkRawNatLit value)
    unless evalBool ctx.env e == .true && Machine.evalBool ctx.env e == .true do
      throwError "unexpected result for {e}"
  let branch : Builtin.Branch := ⟨``Color.red, 0, Thunk.mk fun _ => some (.leaf (.ctor ``Color.red [])), none⟩
  let .stuck := Builtin.fire [] (Builtin.index Builtin.Branch.name [branch]) #[] [] ``Color.cyan []
    | throwError "branch cache returned an entry for a different constructor"
  for (i, ctor, branch) in [(0, ``Color.red, 9), (5, ``Color.silver, 0), (11, ``Color.cyan, 11)] do
    for (fn, v) in [(``Color.ctorIdx, i), (``reordered, branch), (``indirect, branch)] do
      let x := mkApp (mkConst fn) (mkConst ctor)
      for expected in [v, v+1] do
        let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit expected)
        let a := Action.eval (.mk e #[]) []
        let some (_, left, _) := Machine.eval ctx 1000 a emptyHeap | throwError "abstract machine stuck"
        let needed := 1000 - left
        for n in [needed-1, needed, needed+1, 2000] do
          unless evalBool ctx.env e n == Machine.evalBool ctx.env e n do
            throwError "selector disagrees at fuel {n} on {e}"

run_meta do
  for size in [0, 1, 7, 8192, 16384] do
    let cache : Cache := Array.replicate size .empty
    let cache := save cache (.fresh 91) (.nat (.lit 99))
    let cache := save cache (.fresh (91 + dynamicSlots size)) (.nat (.lit 33))
    unless (lookup cache (.fresh 91)).isNone do throwError "collision at {size} retained wrong key"
    if size != 0 then
      let some (.nat (.lit 33)) := lookup cache (.fresh (91 + dynamicSlots size))
        | throwError "failed save at {size}"
  let env := (← getEnv).toKernelEnv
  let e := mkApp (mkConst ``recycle) (mkRawNatLit 17)
  for size in [0, 1, 7, 8192, 32768] do
    for fuel in [0, 1000, 250000] do
      let v := evalBool env e fuel (cacheSize := size)
      unless v == Machine.evalBool env e fuel (cacheSize := size) do
        throwError "abstract machine disagreement with {size} cache slots and {fuel} steps"

run_meta do
  let mut small : Cache := Array.replicate 3 .empty
  let mut dense : Cache := Array.replicate 17 .empty
  for key in [16, 15, 32, 13, 0, 17, 33, 51, 52] do
    small := Fast.store 17 small (.fresh key) (.nat (.lit key))
    dense := save dense (.fresh key) (.nat (.lit key))
    for i in [:54] do
      let num := fun (v : Option Value) => match v with
        | some (.nat n) => some n.val
        | _ => none
      unless num (Fast.read 17 small (.fresh i)) == num (lookup dense (.fresh i)) do
        throwError "lazy cache mismatch after key {key} at {i}"
    unless small.size ≤ 17 && (key > 13 || key == 0 || small.size > 3) do
      throwError "unexpected allocation after key {key}"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let c := Closure.mk (mkRawNatLit 17) #[]
  let a := Action.delay c fun x => .force c fun _ => .delay c fun y =>
    .force x fun _ => .force y fun _ => bool true
  for fuel in [50, 500, 3000000] do
    let some (_, _, heap) := Machine.eval ctx fuel a emptyHeap | throwError "failed delay"
    unless heap.next == 3 do throwError "unexpected next key {heap.next}"
    for i in [1, 2] do
      let some (.nat (.lit 17)) := lookup heap.cells (.fresh i) | throwError "missing delay {i}"
  let size := kernelCacheSize
  -- A late binding can reuse the first dynamic slot without retaining the old value.
  let first := Key.fresh 1
  let late := Key.fresh (dynamicSlots size + 1)
  let cells := Fast.store size (Fast.initial size) first (.nat (.lit 10))
  let cells := Fast.store size cells late (.nat (.lit 11))
  let some (.nat (.lit 11)) := Fast.read size cells late | throwError "lost wrapped binding"
  unless (Fast.read size cells first).isNone do throwError "stale binding after wrap"
  let size := 8192
  let mut xs := Fast.initial size
  for i in [:900] do
    xs := Fast.store size xs (.fresh (i+1)) (.nat (.lit i))
  unless xs.size < size && xs.size < 5000 do throwError "eagerly allocated {xs.size} slots"
  xs := Fast.store size xs (.fresh (dynamicSlots size - 500)) (.nat (.lit 500))
  for i in [:900] do
    let some (.nat n) := Fast.read size xs (.fresh (i+1))
      | throwError "lost key {i} on growth to {xs.size}"
    unless n.val == i do throwError "corrupt cache entry {i}"
  let ys := Fast.store size xs (.fresh (dynamicSlots size + 7)) (.nat (.lit 9))
  unless (Fast.read size ys (.fresh 7)).isNone do throwError "stale cache hit after wrap"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let cache := save (Array.replicate 8 .empty) (.fresh 7) (.nat (.lit 25))
  let table := Fast.emptyTable ctx
  let c := Closure.shared 7 (.mk (mkRawNatLit 0) #[])
  let a := Action.force c fun
    | .nat n => bool (n.val == 25)
    | _ => .stuck
  for fuel in [:6] do
    let r := Fast.execute (m := Id) ctx (fun _ => true) 8 fuel fuel a .nil cache table 8
    unless observe r == (if fuel ≥ 4 then .true else .undef) do
      throwError "incorrect cost for a cached demand with {fuel} steps"
  let cache := save (Array.replicate 65536 .empty) (.fresh 7) (.nat (.lit 25))
  let some (_, _, cache') ← IO.lazyPure fun _ =>
    Fast.execute (m := Id) ctx (fun _ => true) 65536 4 4 a .nil cache table 8
    | throwError "missed a cached demand"
  unless ptrEq cache cache'.cells do throwError "copied the cache on a hit"

-- The budget covers one search plus the traversal of the keys.
def missingKeys := List.replicate 64 64
def inlineSearch := missingKeys.any (fun k => (List.range 64).contains k)
def partialSearch := missingKeys.any (List.range 64).contains
def lastHit := (missingKeys ++ [63]).any (List.range 64).contains
def repeatedStrings := (List.replicate 64 "x").all fun s => s.length == 1
def differentStrings := ["x", "λ", "x", "λλ"].all fun s => s.length == 1
def optionalStrings := (List.replicate 64 ["x"]).all fun row => row.head?.any (fun s => s.length == 1)

run_meta do
  let env := (← getEnv).toKernelEnv
  for (name, expected, fuel) in [(``inlineSearch, LBool.false, 50000), (``partialSearch, .false, 50000),
      (``lastHit, .true, 50000), (``repeatedStrings, .true, 3500), (``differentStrings, .false, 3500),
      (``optionalStrings, .true, 4000)] do
    let e := mkConst name
    unless evalBool env e fuel == expected && Machine.evalBool env e fuel == expected do
      throwError "expected shared predicate applications in {name}"

def repeatedClosed :=
  let n := 17 * 3
  let f x := if x < n then x + n else n
  let ys := [1, 2, n, 4, n, n].map f
  ys == [52, 53, 51, 55, 51, 51]

def repeatedOpen (n : Nat) :=
  let x := n * 3
  let y := x + x
  let z := y + y
  let a := z + z
  a + a == n * 48

run_meta do
  let env := (← getEnv).toKernelEnv
  for e in [mkConst ``repeatedClosed, mkApp (mkConst ``repeatedOpen) (mkRawNatLit 17)] do
    unless Spec.evalBool env e 10000 == .true do throwError "bad substitution result {e}"
    for size in [0, 1, 5, 271, 8192] do
      for n in [10, 200, 2000, 100000] do
        let r := evalBool env e n (cacheSize := size)
        unless r == Machine.evalBool env e n (cacheSize := size) && (n < 100000 || r == .true) do
          throwError "unexpected result with {n} steps and {size} slots on {e}"

inductive Payload where
  | zero
  | two (x y : Nat)
  | many (a b c d e f g h : Nat)

noncomputable def consume (p : Payload) (n : Nat) : Nat :=
  p.rec (fun k => k + 1) (fun x y k => x * k + y)
    (fun a b c d e f g h k => (a + c + e + g) * k + (b + d + f + h)) n

noncomputable def ruleArgs :=
  consume .zero 3 == 4 &&
  consume (.two 3 2) 5 == 17 &&
  consume (.many 1 2 3 4 5 6 7 8) 2 == 52

run_meta do
  let env := (← getEnv).toKernelEnv
  let e := mkConst ``ruleArgs
  unless Spec.evalBool env e 10000 == .true do throwError "bad recursor argument test"
  for slots in [0, 1, 16, 8192] do
    for fuel in [0, 5, 200, 2000, 100000] do
      let v := evalBool env e fuel (cacheSize := slots)
      unless v == Machine.evalBool env e fuel (cacheSize := slots) && (fuel < 100000 || v == .true) do
        throwError "recursor fields or residual arguments out of order"

structure Ops (α : Type) where
  seed : α
  apply : α → α → α

def receiver (f : Nat → Nat → Nat) : Ops Nat := ⟨7, f⟩
def directProjection := (receiver Nat.sub).apply 10 3 == (receiver Nat.add).seed
def localProjection :=
  let f := (receiver Nat.sub).apply 13
  f 8 == 5 && f 4 == 9
def earlierReceiver (x y : Ops Nat) := x.apply y.seed x.seed
def differentReceiver := earlierReceiver (receiver Nat.add) (receiver Nat.sub) == 14

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for name in [``directProjection, ``localProjection, ``differentReceiver] do
    let e := mkConst name
    unless Spec.evalBool ctx.env e 2000 == .true do throwError "invalid test {name}"
    for fuel in [:200] do
      let v := evalBool ctx.env e fuel (cacheSize := 5)
      unless v == Machine.evalBool ctx.env e fuel (cacheSize := 5) && (fuel < 199 || v == .true) do
        throwError "projection reduction mismatch on {name} with {fuel} steps"

run_meta do
  let env := (← getEnv).toKernelEnv
  for arity in [1, 2, 5, 6, 8, 24, 257, 1024] do
    for pos in [0, arity/2, arity-1] do
      let mut e := mkApp2 (mkConst ``Nat.beq) (mkBVar (arity-pos-1)) (mkRawNatLit pos)
      for _ in [:arity] do e := mkLambda `x .default (mkConst ``Nat) e
      for i in [:arity] do e := mkApp e (mkRawNatLit i)
      unless evalBool env e 100 == .true && Machine.evalBool env e 100 == .true do
        throwError "bad lookup of argument {pos} in a telescope of length {arity}"

run_meta do
  for size in [0, 1, 2, 17, 256] do
    let locals := (Array.range size).map fun i => Closure.nat (.lit i)
    for i in [0, 1, size/2, size-1, size, size+1, 2^80] do
      if i < size then
        let some (.nat n) := local? locals i | throwError "failed lookup {i} of {size}"
        unless n.val + i + 1 == size do throwError "wrong index in local environment"
      else
        unless (local? locals i).isNone do throwError "invalid index {i} into {size} locals"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let ignored := mkApp (mkConst ``Nat.succ) (mkRawNatLit 0)
  for len in [0, 1, 14, 15, 16, 17, 30, 31, 32, 63, 64, 65, 1024] do
    let mut e := mkConst ``Bool.true
    for _ in [:len] do e := mkLet `x (mkConst ``Nat) ignored e
    for n in [0, 1, len, len+1, len+2, len+3, len+16] do
      let a := Action.eval (.mk e #[]) []
      let r := Fast.execute (m := Id) ctx (fun _ => true) 0 n n a .nil #[] (Fast.emptyTable ctx) 1
      if n < len+2 then
        unless r.isNone do throwError "expected exhaustion on {len} lets with {n} steps"
      else
        let some (.ctor ``Bool.true [], m, heap) := r
          | throwError "failed on {len} lets with {n} steps"
        unless m + len + 2 == n && heap.next == len+1 do throwError "incorrect delay count"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let x := mkApp2 (mkConst ``Nat.add) (mkRawNatLit 2) (mkRawNatLit 3)
  let a := mkApp (mkConst ``Nat.succ) x
  let b := mkApp2 (mkConst ``Nat.add) x a
  let shared := mkLet `v (mkConst ``Nat) b
    (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 0))
  for (input, value) in [(a, 6), (b, 11), (shared, 22)] do
    let e := mkApp2 (mkConst ``Nat.beq) input (mkRawNatLit value)
    let some (_, left, _) := Machine.eval ctx 50 (.eval (.mk e #[]) []) emptyHeap
      | throwError "could not evaluate arithmetic expression"
    for fuel in [0, 49 - left, 50 - left, 51 - left] do
      for slots in [0, 1, 16] do
        let r := evalBool ctx.env e fuel (cacheSize := slots)
        unless r == Machine.evalBool ctx.env e fuel (cacheSize := slots) do
          throwError "incorrect demand count with {fuel} steps"
    unless evalBool ctx.env e 50 == .true do throwError "incorrect result for {e}"
    unless evalBool ctx.env e 50 7 == .undef do throwError "missed numeral size limit"

-- Ignored arguments need no traversal, even if they contain many distinct applications.
run_meta do
  let env := (← getEnv).toKernelEnv
  let f := mkLambda `x .default (mkConst ``Nat) (mkConst ``Bool.true)
  let mut x := mkRawNatLit 0
  for i in [:4096] do x := mkApp2 (mkConst ``Nat.add) x (mkRawNatLit i)
  let e := mkApp f x
  let start ← IO.getNumHeartbeats
  let r ← IO.lazyPure fun _ => evalBool env e 10
  let used := (← IO.getNumHeartbeats) - start
  unless r == .true && used < 1000 do
    throwError "expected a lazy reduction of an ignored argument, got {r} in {used} allocations"

-- Captured variables on both sides of the liveness mask retain their indices.
run_meta do
  let slots := (List.range 96).map fun i => Builtin.Slot.fixed (.mk (mkRawNatLit i) #[])
  for i in [3, 15, 16, 63, 64, 80] do
    let e := mkApp2 (mkConst ``Nat.beq) (mkBVar i) (mkBVar 1)
    let .mk _ ls := (Builtin.lower (Builtin.capture e slots)).build #[] []
      | throwError "expected a closure"
    for j in [1, i] do
      let some (.mk (.lit (.natVal n)) _) := local? ls j | throwError "lost variable {j}"
      unless n == j do throwError "expected variable {j}, got {n}"

-- A large matcher must still reach the code table after capturing its arguments.
def wide (x : Nat) (_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ : Nat) (y : Nat) : Bool := x == y

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let arg := mkApp (mkConst ``Nat.succ) (mkRawNatLit 0)
  let e := mkAppN (mkConst ``wide) (Array.replicate 17 arg)
  let b := Fast.dispatch ctx (Fast.emptyTable ctx) e #[] [] 100 1 (Nat.le_refl 100)
  unless b.table.any (fun entry => match entry with
      | .entry n .. => n == ``wide
      | .empty => false) do
    throwError "expected the wide application to cache its head"

-- Cross the dispatch boundary with both delayed and forwarded arguments.
run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for arity in [2, 3, 4, 5, 6, 8, 15, 16, 17, 33, 65, 256, 511, 512, 513, 800] do
    let mut body := mkApp2 (mkConst ``Nat.beq) (mkBVar (arity-1)) (mkBVar 0)
    for _ in [:arity] do body := mkLambda `x .default (mkConst ``Nat) body
    for i in [:arity] do
      body := mkApp body (if i%3 == 1 then mkBVar 0 else
        mkApp (mkConst ``Nat.succ) (mkRawNatLit (if i+1 == arity then 7 else i)))
    body := mkLet `a (mkConst ``Nat) (mkApp (mkConst ``Nat.succ) (mkRawNatLit 2)) body
    let a := Action.eval (.mk body #[]) []
    let budget := arity + 128
    let some (_, left, expected) := Machine.eval ctx budget a ⟨#[], 1⟩
      | throwError "reference failed on {arity} arguments"
    for fuel in [0, 1, budget-left-1, budget-left, budget-left+1, 2^80] do
      let r := Fast.execute (m := Id) ctx (fun _ => true) 0 fuel fuel a .nil #[] (Fast.emptyTable ctx) 1
      if fuel < budget-left then
        unless r.isNone do throwError "expected exhaustion on {arity} arguments"
      else
        let some (.ctor ``Bool.false [], m, heap) := r | throwError "bad arguments at {arity}"
        unless m + (budget-left) == fuel && heap.next == expected.next do
          throwError "incorrect binding count at {arity}"

def subtractThree (a b c : Nat) := (a - b) - c

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let a := Closure.nat (.lit 25)
  let b := Closure.nat (.lit 7)
  let c := Closure.nat (.lit 6)
  let fn := Fast.compile ctx ``subtractThree 0
  let .lambda _ 3 .. := fn | throwError "expected arity 3"
  let .enter 0 _ xs stack [.nat (.lit 11)] := Fast.invoke fn #[c, b, a] [.nat (.lit 11)]
    | throwError "lost trailing argument"
  let [.nat (.lit 25), .nat (.lit 7), .nat (.lit 6)] := xs.toList
    | throwError "reversed telescope"
  unless stack.isEmpty do throwError "consumed arguments still pending"
  let .enter 0 _ #[] pending [] := Fast.invoke fn #[b, a] []
    | throwError "unexpected partial application"
  unless pending.size == 2 do throwError "partial application discarded arguments"
  let ctor := Fast.compile ctx ``Prod.mk 2
  let .stop 0 (.done (.ctor ``Prod.mk [.nat (.lit 25), .nat (.lit 7)])) :=
      Fast.invoke ctor #[b, a, c, c] [] | throwError "incorrect constructor fields"
  for ys in [#[a], #[a, b, c], #[a, b, c, c, c]] do
    let .stop 0 .stuck := Fast.invoke ctor ys [] | throwError "accepted malformed constructor"
  let f := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
  let .eval (.nat (.lit 25)) [.nat (.lit 7), .nat (.lit 6)] :=
      Fast.bindSpine #[c, b, a] [c] 2 f [] | throwError "short rule telescope"

-- A single call can supply more arguments than the telescope binds.
-- The surplus goes before any arguments inherited from the caller.
run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let nat := fun n => Closure.nat (.lit n)
  let fn := Fast.compile ctx ``subtractThree 0
  let xs := #[nat 5, nat 4, nat 3, nat 2, nat 1]
  let .enter 0 _ locals #[] [.nat (.lit 4), .nat (.lit 5), .nat (.lit 6)] :=
      Fast.invoke fn xs [nat 6] | throwError "expected bulk binding with trailing arguments"
  let [.nat (.lit 1), .nat (.lit 2), .nat (.lit 3)] := locals.toList
    | throwError "bad telescope prefix"
  let .stop 1 (.force (.nat (.lit 2)) _) :=
      Fast.invoke (Fast.compile ctx ``Ops.apply 0) xs [nat 6] | throwError "bad projection major"
  let f := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
  let .eval (.nat (.lit 1)) [.nat (.lit 2), .nat (.lit 4), .nat (.lit 5), .nat (.lit 6)] :=
      Fast.bindSpine xs [nat 4, nat 5, nat 6] 2 f [] | throwError "bad rule fallback"

run_meta do
  let nat := fun n => Closure.nat (.lit n)
  for n in List.range 11 do
    let args := (List.range 10).map nat
    let stack := (args.take n).reverse.toArray
    let all := Fast.gather stack (args.drop n)
    let values := all.toList.filterMap fun c => match c with
      | .nat (.lit k) => some k
      | _ => none
    unless values == (List.range 10).reverse do throwError "incorrect spine order at split {n}"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let fn := Fast.compile ctx ``Nat.sub 0
  let .binary .. := fn | throwError "expected binary primitive"
  let a := Closure.nat (.lit 25)
  let b := Closure.nat (.lit 7)
  for (xs, args) in [(#[b, a], []), (#[a], [b]), (#[], [a, b])] do
    let .stop 0 (.done (.nat n)) := Fast.invoke fn xs args | throwError "failed arithmetic"
    unless n.val == 18 do throwError "reversed operands"
  for (xs, args) in [(#[a], []), (#[b, a], [b]), (#[a, b, a], [])] do
    let .stop 0 .stuck := Fast.invoke fn xs args | throwError "accepted malformed arithmetic"

namespace ResumeDecision

def sum := (List.range 32).foldl (· + ·) 0
def yes := decide (sum = 496)
def no := decide (sum = 495)

run_meta do
  let ctx : Machine.Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for (name, expected) in [(``yes, LBool.true), (``no, .false)] do
    let some e := (← getConstInfo name).value? | throwError "expected definition"
    for blocks in [1, 7, 64, 4096] do
      let mut p := Fast.start ctx e (Fast.emptyTable ctx)
      for _ in [:10000] do
        p := Fast.runSlice blocks p
        if let .done .. := p.val then break
      unless Fast.answer p == expected do
        throwError "incorrect result after resuming {name} every {blocks} blocks"

run_meta do
  let env := (← getEnv).toKernelEnv
  let ctx : Machine.Context := ⟨env, 134217728⟩
  let some e := (← getConstInfo ``yes).value? | throwError "expected definition"
  let p := Fast.runSlice 1 (Fast.start ctx e (Fast.emptyTable ctx))
  let r ← evalDecisionWith env e 134217728 (fun _ => pure false)
  unless r == .undef do throwError "ignored cancellation before the first block"
  -- Exhausting Graph's fuel resumes the machine at the next block.
  let r ← schedule 1 1 p (fun _ => pure true) (fun _ => pure ())
  unless r == .true do throwError "lost the suspended computation"
  let cancelled ← IO.mkRef 0
  let r ← schedule 32000000 8192 p (fun _ => do
    cancelled.modify (· + 1)
    return false) (fun _ => pure ())
  unless r == .undef && (← cancelled.get) == 1 do
    throwError "resumed a cancelled computation"
  let ref ← IO.mkRef (some p)
  let more ← Fast.interleave ref (fun _ => pure true) 256 10000
  let some q ← ref.get | throwError "lost the machine's answer"
  unless !more && Fast.answer q == .true do throwError "failed to stop graph evaluation"

end ResumeDecision
