module
import Lean
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Graph
import all Lean.Kernel.Nbe.Reduction
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Symbolic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Compiler
import all Lean.Kernel.Nbe.Machine

/-!
Exercise value caching and the table of compiled constants, including projections,
recursors and collisions. Two universe arities force a collision independently of the hash.
-/

open Lean Lean.Kernel.Nbe
open Lean.Kernel.Nbe.Machine hiding evalBool

inductive Tag where
  | left | right | middle

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let (selector, table) := Fast.resolve (Fast.emptyTable ctx) ``Tag.ctorIdx 0
  let .builtin .. := selector | throwError "expected a compiled selector"
  let (bad, table) := Fast.resolve table ``Tag.ctorIdx 1
  let .stuck := bad.run [] | throwError "invalid arity hit the selector"
  let (again, table) := Fast.resolve table ``Tag.ctorIdx 0
  unless ptrEq selector again do throwError "recompiled the selector on a two-way collision"
  let (bad', _) := Fast.resolve table ``Tag.ctorIdx 1
  let .stuck := bad'.run [] | throwError "wrong code after a collision"
  let (_, expanded) := Fast.resolve table ``Tag.ctorIdx 2
  unless expanded.size > table.size do throwError "third collision did not grow the table"
  let (kept, _) := Fast.resolve expanded ``Tag.ctorIdx 0
  unless ptrEq selector kept do throwError "table growth discarded the selector"
  let (_, expanded') := Fast.resolve expanded ``Tag.ctorIdx 3
  let (_, large) := Fast.resolve expanded' ``Tag.ctorIdx 4
  unless large.size > expanded.size do throwError "persistent collisions did not grow the table"
  let mut table := large
  for arity in [1, 2, 0, 3, 0, 1, 0] do
    let (code, newTable) := Fast.resolve table ``Tag.ctorIdx arity
    match code.run [] with
    | .eval .. => unless arity == 0 do throwError "invalid arity {arity}"
    | .stuck => unless arity != 0 do throwError "lost valid code"
    | _ => throwError "wrong head"
    table := newTable
  unless table.size == large.size do throwError "unbounded growth on identical hashes"

run_meta do
  let lit := mkNatLit 17
  let other := mkNatLit 18
  let openExpr := mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkRawNatLit 17)
  let a := Closure.shared 13 (.mk lit #[])
  let b := Closure.shared 27 (.mk (mkNatLit 17) #[])
  let c := Closure.shared 13 (.mk other #[])
  unless a.key == b.key && a.key != c.key do throwError "incorrect static key"
  let keyed := save (Array.replicate 1 .empty) a.key (.nat (.lit 17))
  let some (.nat (.lit 17)) := lookup keyed b.key | throwError "missed closed expression"
  unless (lookup keyed c.key).isNone do throwError "wrong expression at same slot"
  let x := Closure.shared 8 (.mk openExpr #[.nat (.lit 9)])
  let y := Closure.shared 9 (.mk openExpr #[.nat (.lit 7)])
  unless x.key != y.key && x.key != a.key do throwError "shared an open expression"

-- A fresh partial application of the same function can reuse a previous result.
run_meta do
  let e := mkApp (mkBVar 0) (mkApp (mkConst ``Nat.succ) (mkBVar 1))
  let partialFn := mkApp (mkConst ``Nat.add) (mkBVar 0)
  let key := fun id k m =>
    let arg := Closure.thunk k (mkApp (mkConst ``Nat.succ) (mkBVar 0)) #[.nat (.lit m)]
    let fn := Closure.thunk id partialFn #[.nat (.lit id), arg]
    bindingKey (id+1) e #[.nat (.lit 2), fn]
  let k := key 20 9 10
  let .projected _ := k | throwError "missing projected key"
  unless k == key 30 9 10 do throwError "included an unused binding"
  let cache := save (Array.replicate 1 .empty) k (.nat (.lit 14))
  let some (.nat (.lit 14)) := lookup cache (key 30 9 10) | throwError "missed a repeated call"
  unless (lookup cache (key 40 11 12)).isNone do throwError "ignored a captured binding"
  let huge := (List.range 512).foldl (fun x _ => mkApp (mkConst ``Nat.succ) x) (mkBVar 1)
  unless bindingKey 42 (mkApp (mkBVar 0) huge) #[.nat (.lit 0), .mk (mkConst ``Nat.succ) #[]] ==
      .fresh 42 do throwError "exceeded the key budget"

-- A cached field must not keep the older, unreachable part of its environment alive.
run_meta do
  let locals := (List.range 12).toArray.map fun i => Closure.nat (.lit i)
  let body := mkLambda `x .default (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.add) (mkBVar 2) (mkBVar 0))
  for e in [mkApp body (mkBVar 0), mkProj ``Prod 0 (mkBVar 1),
      mkLet `x (mkConst ``Nat) (mkBVar 1) (mkBVar 0)] do
    let (true, .thunk 42 _ xs) := Fast.capture none e locals 42
      | throwError "expected a delayed field"
    let .mk _ ys := close e locals | throwError "expected a closure"
    for ρ in [xs, ys] do
      unless ρ.size == 2 do throwError "retained {ρ.size} locals for {e}"
      let some (.nat (.lit 11)) := local? ρ 0 | throwError "lost innermost binder"
      let some (.nat (.lit 10)) := local? ρ 1 | throwError "shifted a binder"
      unless (local? ρ 2).isNone do throwError "retained an older binder"
  let (false, .mk _ xs) := Fast.capture none (mkConst ``Nat) locals 1
    | throwError "expected constant"
  unless xs.isEmpty do throwError "closed term captured locals"
  let (true, .thunk 42 _ xs) := Fast.capture none (mkApp body (mkBVar 30)) locals 42
    | throwError "expected a delayed application"
  unless (local? xs 30).isNone do throwError "invented a local for an out-of-scope index"

-- Small inputs can generate a large number of live bindings during reduction.
def generated :=
  let xs := (List.range 56).map fun i => (i * 13 + 7) % 97
  (xs.foldr (fun x ys => ys.insert x) []).head? == some 7

run_meta do
  let env := (← getEnv).toKernelEnv
  let e := mkConst ``generated
  unless evalBool env e kernelFuel (cacheSize := kernelCacheSize) == .true do
    throwError "failed on a collection generated by a small expression"
  for size in [0, 1, 5, 64, 127, 128, 129, 160, 255, 256, 511, 512, 8192,
      4 * initialSlots + fixedSlots, 4 * (initialSlots + fixedSlots), kernelCacheSize] do
    unless size * 3 ≤ 4 * dynamicSlots size do
      throwError "too little space left for fresh keys in {size} slots"

-- A stream of short-lived results should not displace a shared recursive result.
run_meta do
  let size := kernelCacheSize
  let first := initialSlots + 7
  let retained := Value.ctor ``List.cons [.nat (.lit 1), .mk (mkConst ``List.nil [0]) #[]]
  let v := Value.nat (.lit 23)
  let mut cells := Fast.initial size
  for i in [first, first + recentSlots, first + 2 * recentSlots] do
    let k := place (.fresh i) .other (i + 1) v
    unless k == .recent i do throwError "expected short-lived result"
    cells := Fast.store size cells k v
    let some (.nat (.lit 23)) := probeKey (Fast.read size cells) (.fresh i)
      | throwError "missed a recent binding"
    if i == first then
      let k := place (.fresh (i+1)) .fields (i+2) retained
      unless k == .fresh (i+1) do throwError "discarded a projected constructor"
      cells := Fast.store size cells k retained
  unless (probeKey (Fast.read size cells) (.fresh first)).isNone do throwError "stale binding"
  let some (.ctor ``List.cons _) := probeKey (Fast.read size cells) (.fresh (first+1))
    | throwError "recent bindings displaced a shared constructor"
  for n in [0, 1, 128, 8192, initialSlots, 4 * initialSlots, 4 * initialSlots + 1] do
    if n > 0 then
      unless slot n (.recent (n*2)) ≥ reservedSlots n do
        throwError "recent result displaced a closed application at size {n}"
    let xs := Fast.store n (Fast.initial n) (.recent first) v
    unless (Fast.read n xs (.fresh first)).isNone do throwError "mixed key spaces at {n}"
    unless (Fast.read n xs (.recent first)).isSome == (n > 0) do
      throwError "incorrect handling of a short cache of size {n}"

-- Returning a delayed constructor can promote a cached result to the longer-lived region.
run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let id := initialSlots + 42
  let size := 4 * (initialSlots + fixedSlots)
  let v := Value.ctor ``List.cons [.nat (.lit 1), .mk (mkConst ``List.nil [0]) #[]]
  let x := Closure.thunk id (mkApp (mkBVar 0) (mkBVar 0)) #[]
  let cells := Fast.store size (Fast.initial size) (.recent id) v
  let a := Action.force x fun _ => bool true
  for next in [id+1, id+4096] do
    let some (_, 0, out) := Fast.execute (m := Id) ctx (fun _ => true) size 4 4 a .nil
      cells (Fast.emptyTable ctx) next | throwError "missed a cached result"
    unless (Fast.read size out.cells (.fresh id)).isSome == (next > id+1) do
      throwError "unexpected placement after a hit"

-- A record and its expensive fields can be demanded again after another traversal.
run_meta do
  let i := initialSlots + 100
  let size := kernelCacheSize
  let v := Value.ctor ``Prod.mk [.nat (.lit 1), .nat (.lit 2)]
  let mut cells := Fast.initial size
  for (j, age, result) in [(i, 64, v), (i+1, 1024, .nat (.lit 42))] do
    cells := Fast.storeBinding size cells j .other (j + age) result
    cells := Fast.store size cells (.recent (j + recentSlots)) (.nat (.lit 0))
  let some (.ctor ``Prod.mk _) := probeKey (Fast.read size cells) (.fresh i)
    | throwError "lost a record with shared fields"
  let some (.nat (.lit 42)) := probeKey (Fast.read size cells) (.fresh (i+1))
    | throwError "lost an expensive field"

structure Box where
  data : Nat

-- Repeated projection of a shared record must also share its field.
def doubleField (n : Nat) : Bool :=
  let v := n.rec (motive := fun _ => Box) ⟨1⟩ (fun _ b => ⟨b.data + b.data⟩)
  v.data == 2^n

-- Separate applications of the identity forward the same delayed argument.
def forwarded (n : Nat) : Bool :=
  let v := n.rec (motive := fun _ => Nat) 1 (fun _ x => id x + id x)
  v == 2^n

-- Each of the 3^n calls demands its argument twice, through a higher-order recursor.
def thrice (f : Nat → Nat) (x : Nat) : Nat := (3 : Nat).rec x fun _ acc => f acc

def nested (n : Nat) : Nat → Nat :=
  n.rec (motive := fun _ => Nat → Nat) (fun x => if x < 7 then x+1 else x-2) fun _ f => thrice f

run_meta do
  let env ← getEnv
  for n in [3, 9] do
    let x := mkApp2 (mkConst ``nested) (mkRawNatLit n) (mkRawNatLit 100000)
    let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit (100000 - 2*3^n))
    unless (← evalBoolForKernel env.toKernelEnv e 134217728) == .true do
      throwError "failed to share nested applications at depth {n}"

def rotate (n : Nat) : Bool :=
  let v : UInt32 := n.rec (motive := fun _ => UInt32) 17 fun _ x => ((x <<< 4) ^^^ (x >>> 28)) + 211
  Nat.ble v.toNat 2147483647

run_meta do
  let env ← getEnv
  for (fn, n) in [(``doubleField, 32), (``forwarded, 32), (``rotate, 74)] do
    let e := mkApp (mkConst fn) (mkRawNatLit n)
    let result ← ofExceptKernelException (Kernel.whnf env {} e)
    let expected := if result.isConstOf ``Bool.true then LBool.true else .false
    unless result == toExpr (expected == .true) do throwError "expected Boolean result"
    unless evalBool env.toKernelEnv e 300000 (cacheSize := kernelCacheSize) == expected do
      throwError "recomputed a shared argument in {fn}"

def packed : Box := ⟨nat_lit 17⟩
def packedApp : Box := ⟨Nat.add (nat_lit 7) (nat_lit 10)⟩

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .ready _ (.ctor ``Box.mk [_]) _ := Fast.compile ctx ``packed 0
    | throwError "expected a precomputed constructor"
  for c in [``packed, ``packedApp, ``instAddNat] do
    let a := Action.force (.mk (mkConst c) #[]) fun v =>
      match v with
      | .ctor _ [_] => bool true
      | _ => .stuck
    for n in [:10] do
      let r := Fast.execute (m := Id) ctx (fun _ => true) 0 n n a .nil #[] (Fast.emptyTable ctx) 1
      let machineResult := Machine.eval ctx n a ⟨#[], 1, .empty⟩
      unless observe r == observe machineResult && (n < 9 || observe r == .true) do
        throwError "unexpected demand cost for {c} at fuel {n}"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .recursor r ind idx _ := Fast.compile ctx ``Nat.rec 1
    | throwError "expected a prechecked recursor"
  unless r.name == ``Nat.rec && ind.name == ``Nat && idx == 3 do
    throwError "bad recursor header"
  for (name, arity) in [(``Nat.rec, 0), (``Eq.rec, 1)] do
    let .stuck := (Fast.compile ctx name arity).run (List.replicate 6 (.nat (.lit 0)))
      | throwError "accepted {name} with universe arity {arity}"
  let empty := { ctx with env := (← mkEmptyEnvironment).toKernelEnv }
  let args := List.replicate 6 (Closure.nat (.lit 0))
  let .stuck := (Fast.compile empty ``Eq.rec 2).run args
    | throwError "recognized Eq.rec in an empty environment"
  let .force .. := (Fast.compile ctx ``Eq.rec 2).run args
    | throwError "expected comparison of the equality endpoints"
  for n in [:6] do
    let .stuck := (Fast.compile ctx ``Eq.rec 2).run (args.take n)
      | throwError "accepted a partial Eq.rec application"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let code := Fast.compile ctx ``Nat.rec 1
  let xs := (List.range 8).map (fun i => Closure.nat (.lit i))
  for i in [:4] do
    let .stuck := code.run (xs.take i) | throwError "expected a missing major premise"
  let .force (.nat (.lit 3)) k := code.run xs | throwError "selected the wrong major premise"
  let .eval (.nat (.lit 1)) [.nat (.lit 4), .nat (.lit 5), .nat (.lit 6), .nat (.lit 7)] :=
      k (.nat (.lit 0)) | throwError "lost arguments after the major premise"
  let ys := xs.take 3 ++ [.nat (.lit 0)]
  let .jump 3 (.eval (.nat (.lit 1)) []) := Fast.target code ys
    | throwError "expected a direct call to the zero branch"
  for n in [:10] do
    let a := Action.eval (.mk (mkConst ``Nat.rec [0]) #[]) ys
    let r := Fast.execute (m := Id) ctx (fun _ => true) 0 n n a .nil #[] (Fast.emptyTable ctx) 1
    unless (r.map (fun (_, m, _) => m)) == (if n < 6 then none else some (n-6)) do
      throwError "unexpected fuel cost for a direct recursor call with {n} steps"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .projection _ p ctor _ := Fast.compile ctx ``Box.data 0
    | throwError "expected a structure projection"
  let field := Closure.nat (.lit 42)
  let .eval (.nat (.lit 42)) [_] := ctor.project p.index [field] (.ctor ``Box.mk [field])
    | throwError "failed cached field selection"
  for v in [Value.ctor ``Box.mk [], .ctor ``Tag.middle [field]] do
    let .stuck := ctor.project p.index [] v | throwError "accepted an invalid record"

run_meta do
  for size in [1, 8, 513, 8192] do
    let i := min 3 (dynamicSlots size - 1)
    if i == 0 then continue
    let key := Key.fresh i
    let wrap := Key.fresh (i + dynamicSlots size)
    let v := Value.nat (.lit (i+17))
    let cache ← IO.lazyPure fun _ => save (Array.replicate size .empty) key v
    let some entry := cache[slot size key]? | throwError "expected in-bounds slot"
    unless ptrEq entry v do throwError "boxed the first value at {i}"
    unless (lookup cache wrap).isNone do throwError "wrong key on wrap"
    let cache := save cache wrap v
    unless (lookup cache key).isNone do throwError "stale key after wrap"
    let some (.nat n) := lookup cache wrap | throwError "lost wrapped value"
    unless n.val == i+17 do throwError "incorrect wrapped value"

run_meta do
  for width in [1, 2, 3, 5, 23, 80] do
    let args := (List.range (width+2)).map fun i => Closure.nat (.lit i)
    for i in [0, 1, width / 2, width - 1, width, width + 1] do
      let mut e := mkBVar i
      for _ in [:width] do e := mkLambda `x .default (mkConst ``Nat) e
      for extra in [[], [Closure.nat (.lit 17)]] do
        let a := bindRuleFast e width args [] extra
        if i < width then
          let .eval (.nat x) rest := a | throwError "failed on argument {i} of {width}"
          unless x.val+i+1 == width && rest.length == extra.length do
            throwError "incorrect rule argument or trailing arguments"
        else
          let .stuck := a | throwError "out-of-range argument {i} of {width}"
      let .stuck := bindRuleFast e width [] [] [] | throwError "accepted missing rule parameters"
      let .eval (.nat x) [] := bindRuleFast e (width-1) args [.nat (.lit 91)] []
        | if i < width then throwError "expected a field" else continue
      unless x.val == (if i == 0 then 91 else width-1-i) do throwError "wrong field"

-- Cache markers must survive a round trip as data, including after a collision.
run_meta do
  for size in [1, 5, 129, 512] do
    for i in [1, 5, 129, 512, 2^72] do
      let key := Key.fresh i
      let cache := save (Array.replicate size .empty) key .empty
      let some .empty := lookup cache key | throwError "empty value treated as an empty cell"
      let fixed := keyFor 1 (mkNatLit 17) true
      let app := bindingKey 7 (mkApp (mkConst ``Nat.succ) (mkBVar 0)) #[.mk (mkRawNatLit 17) #[]]
      for inner in [Key.fresh 12, .recent 12, fixed, app] do
        let v := box inner (.nat (.lit 10))
        for outer in [key, .recent i, fixed, app] do
          let cache := save cache outer v
          let some w := lookup cache outer | throwError "nested entry treated as a cache key"
          unless ptrEq v w do throwError "unwrapped a nested entry"
          unless (lookup cache (.fresh (i + dynamicSlots size))).isNone do
            throwError "read a colliding entry"

run_meta do
  for size in [0, 1, 8192] do
    for i in [0, 1, initialSlots - 1, initialSlots, 2^72] do
      for age in [0, 1, 64, 256, 4096] do
        let v := Value.nat (.lit 13)
        let xs := Fast.storeBinding size (Fast.initial size) i .other (i + age) v
        let k := place (.fresh i) .other (i + age) v
        let hit := Fast.read size xs k
        unless hit.isSome == (size > 0 && i != 0) do throwError "wrong binding at {size}, {i}"
        if let some w := hit then
          unless ptrEq v w do throwError "lost the stored value"

-- Two copies of f (g x) need only agree on the binding of x. The remaining
-- locals, the two intermediate bindings and their de Bruijn indices may differ.
run_meta do
  let root := fun i => Closure.thunk i (mkApp (mkConst ``Nat.succ) (mkBVar 0)) #[.nat (.lit i)]
  let call := fun id f i xs => Closure.thunk id (mkApp f (mkBVar i)) xs
  let f := mkConst ``Nat.succ
  let g := mkApp (mkConst ``Nat.add) (mkRawNatLit 2)
  let a := call 20 f 0 #[call 12 g 0 #[root 5]]
  let b := call 21 f 1 #[call 13 g 1 #[root 5, root 6], root 7]
  unless a.key == b.key do throwError "missed a repeated call under a binder"
  let cache := save (Array.replicate 1 .empty) a.key (.nat (.lit 9))
  let some (.nat (.lit 9)) := lookup cache b.key | throwError "failed to reuse a call"
  for c in [call 22 f 0 #[call 14 g 0 #[root 6]], call 22 g 0 #[call 12 g 0 #[root 5]],
      call 22 f 0 #[call 14 f 0 #[root 5]], call 22 f 0 #[root 5],
      call 22 f 1 #[root 5], call 22 (mkBVar 1) 0 #[root 5, root 6]] do
    unless (lookup cache c.key).isNone do throwError "aliased unrelated calls"
  let closed := fun id n => Closure.thunk id (mkApp f (mkRawNatLit n)) #[]
  let d := call 24 g 0 #[closed 18 42]
  let e := call 25 g 0 #[closed 19 42]
  let z := call 26 g 0 #[closed 19 43]
  unless d.key == e.key && d.key != z.key do throwError "bad closed argument key"
  let raw := fun i n => call i g 0 #[.mk (mkRawNatLit n) #[]]
  unless (raw 30 17).key == (raw 31 17).key && (raw 30 17).key != (raw 31 18).key do
    throwError "incorrect key for a literal argument"
  let localFn := fun id n => call id f 0 #[.mk (mkBVar 0) #[.nat (.lit n)]]
  unless (localFn 32 17).key != (localFn 33 18).key do throwError "forgot a captured local"

-- A stream of short-lived calls should not evict the earlier shared computation.
run_meta do
  let arg := fun i => Closure.thunk i (mkApp (mkConst ``Nat.succ) (mkBVar 0)) #[.nat (.lit i)]
  let ref := fun i x => Closure.thunk i (mkApp (mkConst ``Nat.succ) (mkBVar 0)) #[arg x]
  let x := ref 42 17
  let y := ref 20000 17
  let mut cache := save (Array.replicate 8192 .empty) x.key (.nat (.lit 19))
  for i in [2000:16000] do
    cache := save cache (ref (i+10) i).key (.nat (.lit (i+2)))
  let some (.nat (.lit 19)) := lookup cache y.key | throwError "evicted shared call"

def countSteps (n : Nat) := n.rec (motive := fun _ => Nat) 0 fun _ i => Nat.succ i

def repeated (x : Nat) : Bool :=
  let y := countSteps x
  Nat.beq y (countSteps x)

def distinct (x : Nat) : Bool :=
  let y := countSteps x
  Nat.beq y (countSteps (Nat.succ x))

-- The budget covers one traversal. The second call occurs under the binder for y.
run_meta do
  let env := (← getEnv).toKernelEnv
  let x := mkApp (mkConst ``Nat.succ) (mkRawNatLit 80)
  let e := mkApp (mkConst ``repeated) x
  unless evalBool env e 1200 (cacheSize := 0) == .undef do
    throwError "the test no longer needs sharing"
  for size in [1, 8192] do
    unless evalBool env e 1200 (cacheSize := size) == .true do
      throwError "recomputed a call under a binder"
    unless evalBool env (mkApp (mkConst ``distinct) x) 3000 (cacheSize := size) == .false do
      throwError "confused two inputs under a binder"

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let (code, empty) := Fast.resolve (ctx := ctx) #[] ``Bool.true 0
  let .done (.ctor ``Bool.true []) := code.run [] | throwError "expected uncached constructor"
  unless empty.isEmpty do throwError "unexpected write past end of table"
  let .stuck := Builtin.fire [] (Builtin.index Builtin.Branch.name []) #[] [] ``Tag.middle []
    | throwError "expected missing branch"
  let xs := [Builtin.Slot.fixed (.mk (mkConst ``Tag.left) #[]), .input 0]
  let .input 0 := Builtin.capture (mkBVar 1) xs | throwError "missing selector input"
  let .fixed (.mk (.const ``Tag.left _) _) := Builtin.capture (mkBVar 0) xs
    | throwError "missing fixed selector argument"
  for i in [2, 65535] do
    let .node (.bvar j) [] := Builtin.capture (mkBVar i) xs | throwError "bound missing variable"
    unless i == j do throwError "wrong variable index"

-- A byte from a literal can reuse a closed application, including one created
-- outside the byte array. A one-slot cache forces all distinct bytes to collide.
run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let bytes := ByteArray.mk #[0, 255, 0, 127, 255]
  let mut cache := Array.replicate 1 Value.empty
  for i in [:bytes.size] do
    let .done (.ctor ``List.cons [x, .byteList _ j]) := step ctx cache (.byteList bytes i) []
      | throwError "expected byte list"
    unless j == i + 1 do throwError "wrong tail"
    let n := bytes[i]!.toNat
    let e := mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit n)
    unless x.key == bindingKey 42 e #[] do throwError "missing closed byte key"
    unless (lookup cache x.key).isNone do throwError "aliased distinct bytes"
    cache := save cache x.key (.nat (.lit n))
    let .done (.nat (.lit k)) := step ctx cache x [] | throwError "byte cache miss"
    unless k == n do throwError "wrong byte"

-- Closed arguments may occur beneath different numbers of binders. Never
-- identify two open calls by their application syntax alone.
run_meta do
  let f := mkConst ``Nat.beq
  let arg := fun i n => Closure.thunk i (mkApp (mkConst ``Nat.succ) (mkRawNatLit n)) #[]
  let call := fun id a b xs => bindingKey id (mkApp2 f (mkBVar a) (mkBVar b)) xs
  let x := arg 11 4
  let y := arg 12 5
  let k := call 30 1 0 #[x, y]
  let k' := call 31 2 1 #[arg 13 4, arg 14 5, x]
  unless k == k' do throwError "missed closed binary application"
  let cache := save (Array.replicate 1 .empty) k (.nat (.lit 42))
  let openArg := Closure.thunk 17 (mkApp (mkConst ``Nat.succ) (mkBVar 0)) #[x]
  for k'' in [call 32 0 1 #[x, y], call 33 1 0 #[x, x], call 34 1 0 #[openArg, y],
      call 35 1 0 #[x, openArg], call 36 2 0 #[x, y]] do
    unless (lookup cache k'').isNone do throwError "confused binary applications"

-- A second traversal should see the same delayed fields after the recent window wraps.
run_meta do
  let size := kernelCacheSize
  let i := initialSlots + 47
  let x := Closure.nat (.lit 10)
  let c := Closure.loop i .map x x x
  let fields := Value.ctor ``List.cons [x, c]
  let cache := Fast.storeBinding size (Fast.initial size) i c.hint (i+2) fields
  let cache := Fast.storeBinding size cache (i+recentSlots) .other (i+recentSlots+1) (.nat (.lit 0))
  let some (.ctor ``List.cons [_,.loop id ..]) := Fast.readDynamic size cache i
    | throwError "discarded fields of a shared tail"
  unless id == i do throwError "wrong recursive key"

-- Exercise widely separated indices and a capture below a binder.
run_meta do
  for n in [7,15,32,63] do
    let body := mkLambda `x .default (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) (mkBVar 1) (mkBVar n))
    let inputs := (List.range n).map Builtin.Slot.input
    let .sparse _ capture := Builtin.lower (.node body inputs) | throwError "expected sparse captures"
    let xs := (Array.range n).map fun i => Closure.nat (.lit i)
    let ls := capture xs []
    unless ls.size == n do throwError "wrong capture size"
    for i in [:n] do
      if i == 0 || i == n - 1 then
        let some (.nat (.lit j)) := local? ls i | throwError "lost live variable"
        unless j == n-1-i do throwError "wrong variable"
      else
        let some (.mk (.bvar 0) #[]) := local? ls i | throwError "retained dead variable"

def localTruth : Bool := true
def localFlip : Bool := Bool.not localTruth

-- A query can survive unrelated declarations, but every definition it
-- unfolded must come from the same imports, including transitive lookups.
open Lean.Kernel.Nbe.Derive in
run_meta do
  let env := (← getEnv).toKernelEnv
  let r : Cache.Request := ⟨134217728, [], .const ``Bool.true 0⟩
  let some e := (Cache.fresh env r).insert | throwError "expected an imported result"
  let replay := Cache.answer env r (some e)
  unless replay.insert.isNone && ptrEq (replay.result.getD .successor) e.result do
    throwError "missed an imported result"
  let other := { r with p := .const ``Bool.false 0 }
  let some (.ctor ``Bool.false []) := (Cache.answer env other (some e)).result
    | throwError "reused a colliding entry"
  let bad := { r with p := .const ``Bool.true 1 }
  unless (Cache.answer env bad (some e)).result.isNone do throwError "ignored universe arity"
  for c in [``localTruth, ``localFlip] do
    let res := Cache.fresh env { r with p := .const c 0 }
    unless res.result.isSome && res.insert.isNone do throwError "cached local definition {c}"
  for _ in [:4] do
    let some (.ctor ``Bool.true []) := Derive.run env r.limit [] r.p
      | throwError "bad cached constructor"
    unless (Derive.run env bad.limit [] bad.p).isNone do throwError "wrong hit on collision"

-- Expressions spanning the mask boundary, including through a let and a lambda.
run_meta do
  for i in [0,1,7,61,62,63,64,65,123] do
    let body := mkLambda `x .default (mkConst ``Nat)
      (mkLet `y (mkConst ``Nat) (mkBVar 1) (mkApp (mkBVar 0) (mkBVar (i+2))))
    let inputs := (List.range (i+1)).map Builtin.Slot.input
    let .sparse _ capture := Builtin.lower (.node body inputs) | throwError "expected sparse capture"
    let xs := (Array.range (i+1)).map fun j => Closure.nat (.lit j)
    let ls := capture xs []
    for j in [0,i] do
      let some (.nat (.lit k)) := local? ls j | throwError "lost variable {j} at width {i+1}"
      unless k+j == i do throwError "shifted a binder"

run_meta do
  let f := Derive.Pattern.letE (.hole 4) (.lam (.app (.var 1) (.var 0)))
  let some (.call 4 [.hole 5]) := Derive.run (← getEnv).toKernelEnv 1024 [] (.app f (.hole 5))
    | throwError "incorrect symbolic substitution under a lambda"
  let a := Derive.Pattern.app (.const ``Bool.not 0) (.hole 5)
  unless Miss.onlyByte (.lam (.proj ``Prod 0 a)) do throwError "failed to recognize byte dependency"
  unless Miss.onlyByte (.letE a (.var 0)) do throwError "lost byte dependency under let"
  for i in [0,1,4,6,7,123] do
    if Miss.onlyByte (.app a (.lam (.hole i))) then throwError "lost a dependency on {i}"
    if Miss.onlyByte (.letE (.hole i) a) || Miss.onlyByte (.letE a (.hole i)) then
      throwError "lost a let dependency on {i}"

namespace RepeatedLookup

def hits (k : Nat) := (List.range 64).contains k
def keys := List.replicate 64 64
def bare := keys.any (fun k => hits k)
def wrapped := keys.any (fun k => id (hits k))
def eta := keys.any hits
def data := List.range 64
def findKey (xs : List Nat) (k : Nat) := xs.contains k
def partialApp := keys.any (findKey data)
def captured (xs : List Nat) := keys.any (fun k => findKey xs k)
def closed := captured data
def missing := 64
def ignoreKey (xs : List Nat) := keys.any (fun _ => findKey xs missing)
def ignoreKeyId (xs : List Nat) := keys.any (fun _ => id (findKey xs missing))
def constant := ignoreKey data
def constantId := ignoreKeyId data
def sameMiss (x y : Nat) := (x == y) && hits y
def anyPair (p : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => p x x || anyPair p xs
def binary := anyPair sameMiss keys
def different := (64 :: 63 :: keys).any (fun k => hits k)
def other := [64]
def differentList := captured data || captured other
def repeatAt (f : Nat → Bool) (x : Nat) := keys.any fun _ => id (f (Nat.succ x))
def withList (xs : List Nat) (x : Nat) := repeatAt (fun y => findKey xs y) x
def projected := withList data 63
def differentClosure := withList data 63 || withList other 63
def differentArg := withList data 63 || withList data 62

-- One traversal fits in the budget. Repeating it 64 times does not.
run_meta do
  let env := (← getEnv).toKernelEnv
  for (n, want) in [(``bare, LBool.false), (``wrapped, .false), (``eta, .false),
      (``partialApp, .false), (``closed, .false), (``constant, .false), (``constantId, .false),
      (``binary, .false), (``different, .true), (``differentList, .true),
      (``projected, .false), (``differentClosure, .true), (``differentArg, .true)] do
    let e := mkConst n
    for slots in [0, 1, 8192] do
      let v := evalBool env e 20000 (cacheSize := slots)
      let w := Machine.evalBool env e 20000 (cacheSize := slots)
      if v != w then throwError "disagreement for {n} with {slots} slots"
      if slots == 8192 && v != want then logError m!"failed to share {n} with {slots} slots"
      if slots == 0 && n == ``bare && v != .undef then throwError "too much fuel"
      if v != .undef && v != want then throwError "incorrect reuse for {n} with {slots} slots"

end RepeatedLookup

namespace GraphCache

def small := Array.replicate 4 9
def big := Array.replicate 8 7

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let size := fun a => Reduction.call ``Array.size 1 [.mk (mkConst ``Nat) #[], .mk (mkConst a) #[]]
  let entry := fun (s : Graph.S ctx) =>
    s.decls.pages.flatten.find? fun x => x matches .cached ``Array.size 1 ..
  let first := Graph.invoke ctx (size ``small) .empty 100000 .none
  let some (.nat n) := first.value | throwError "expected a size"
  unless n.val == 4 do throwError "wrong size"
  let some e := entry (Graph.resumeState ctx 100000 .none first.memo)
    | throwError "lost the compiled declaration"
  let second := Graph.invoke ctx (size ``big) first.memo 100000 .none
  let some (.nat n) := second.value | throwError "expected a second size"
  unless n.val == 8 do throwError "reused a size with different arguments"
  let some f := entry (Graph.resumeState ctx 100000 .none second.memo)
    | throwError "lost the second declaration"
  unless ptrEq e f do throwError "recompiled the declaration"

end GraphCache

namespace ArrayMiss

-- The graph cannot capture the machine's list cells. A failed size request
-- for a shared array should only pay for the attempt once.
run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let nat := mkConst ``Nat
  let size := fun id a => Reduction.call ``Array.size 1 [.mk nat #[], .thunk id a #[.nil]]
  let a := mkApp2 (mkConst ``List.toArray [.zero]) nat (mkBVar 0)
  let first := Graph.invoke ctx (size 1 a) .empty 100000 .none
  unless first.value.isNone && first.cost > 0 do throwError "expected a miss"
  let again := Graph.invoke ctx (size 1 a) first.memo 100000 .none
  unless again.value.isNone && again.cost == 0 do throwError "repeated an unsuccessful size request"
  let head := fun id a => Reduction.call ``Array.getInternal 1
    [.mk nat #[], .thunk id a #[.nil], .mk (mkRawNatLit 0) #[], .erased]
  let read := Graph.invoke ctx (head 1 a) again.memo 100000 .none
  unless read.value.isNone && read.cost == 0 do throwError "retried an inaccessible array"
  let other := Graph.invoke ctx (size 2 (mkConst ``GraphCache.small)) again.memo 100000 .none
  let some (.nat n) := other.value | throwError "skipped a different array"
  unless n.val == 4 do throwError "wrong size"

  -- A failed size request does not preclude reading a prefix.
  let xs := mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit 7) (mkBVar 0)
  let b := mkApp2 (mkConst ``List.toArray [.zero]) nat xs
  let partialSize := Graph.invoke ctx (size 3 b) other.memo 100000 .none
  unless partialSize.value.isNone do throwError "unexpected size"
  let partialRead := Graph.invoke ctx (head 3 b) partialSize.memo 100000 .none
  let some (.nat n) := partialRead.value | throwError "skipped a readable prefix"
  unless n.val == 7 do throwError "wrong element"

end ArrayMiss
