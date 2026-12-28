/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.Nbe.Light
import Init.Data.Array.Bootstrap
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Compiler
import all Lean.Kernel.Nbe.Reduction
import all Lean.Kernel.Nbe.Light
import all Lean.Kernel.Nbe.Machine

/-!
The main evaluator implements the reduction rules of `Lean.Kernel.Nbe.Machine`.
It fuses sequences of reductions, uses compiled constants from `Lean.Kernel.Nbe.Compiler`,
and allocates cache slots only as needed. For decisions, `Lean.Kernel.Nbe.Light`
selects ordinary reduction for simple literals and tries a bounded, cache-free
evaluation on selected comparisons. Compiled reductions can share results
across calls with the same code and relevant bindings. They return to the
same stack and debit the same fuel as the surrounding computation.
See `Lean.Kernel.Nbe.Soundness` for the refinement proofs.

By default, the elaborator tries the evaluator for `by decide`.
It respects the elaborator's transparency and numeral limits and falls back to
ordinary reduction on an inconclusive result. The kernel recognizes the existing
`@id (decide p = true) (Eq.refl true)` proof and the `nbeReduce` hint emitted by
`decide +kernel`. The decision must be closed, possibly after substituting
visible local let-definitions.

Set `LEAN_KERNEL_NBE=off` to disable NbE in the elaborator and kernel.
Set `LEAN_KERNEL_NBE=check` to compare results with ordinary reduction and
check the proof as usual. The standalone checker accepts `--no-nbe` to disable NbE.
-/

namespace Lean.Kernel.Nbe

open Machine hiding evalBool

namespace Fast

-- Preserve the machine's remaining fuel after each block, including all delayed arguments.
structure Block (ctx : Context) (limit : Nat) where
  left : Nat
  next : Nat
  action : Action
  table : Table ctx
  le : left ≤ limit

@[inline] def extend (locals : Array Closure) (x : Closure) :=
  if locals.size == 0 then (Array.emptyWithCapacity 6).push x else locals.push x

inductive Target where
  | next (a : Action)
  | jump (cost : Nat) (a : Action)

-- Demanding an already evaluated natural takes force, eval, and done.
@[inline] def advance (a : Action) : Target :=
  match a with
  | .force (.nat x) k => .jump 3 (k (.nat x))
  | _ => .next a

@[inline] def target {ctx : Context} (code : Code ctx) (args : Args) : Target :=
  match code with
  | .projection _ p c _ => .jump 1 (p.apply ctx args c)
  | _ => advance (code.run args)

-- Pending applications are stored right-to-left. Only materialize the list
-- when a machine operation needs it after the current block.
def spill (pending : Array Closure) (args : Args) : Args :=
  pending.foldl (fun xs x => x :: xs) args

-- Only arguments beyond the telescope must move to the caller's list.
@[inline] def trailing (pending : Array Closure) (used : Nat) (args : Args) : Args :=
  if used == pending.size then args
  else pending.foldl (fun xs x => x :: xs) args 0 (pending.size - used)

-- With no indices between the minor premises and the major, the pending
-- array already contains the rule's local environment in reverse order.
@[inline] def bindSpine (pending : Array Closure) (extra : Args) (n : Nat)
    (e : Expr) (fields : Args) : Action :=
  match skipBinders e n with
  | none => bindRuleFast e n (spill pending extra) fields extra
  | some body => beta body (pending.reverse.shrink n) (if extra.isEmpty then fields else fields ++ extra)

def runRule (r : RecursorVal) (ind : InductiveVal) (rules : Builtin.Index RecursorRule)
    (pending : Array Closure) (extra : Args)
    (v : Value) : Action :=
  selectWith (rules.get? RecursorRule.ctor) ind (bindSpine pending extra r.getFirstIndexIdx) v

inductive Transfer where
  | enter (extra : Nat) (e : Expr) (locals : Array Closure) (pending : Array Closure) (args : Args)
  | stop (cost : Nat) (a : Action)

@[inline] def transfer (t : Target) : Transfer :=
  match t with
  | .jump cost a => .stop cost a
  | .next (.eval (.mk f xs) ys) => .enter 0 f xs (Array.emptyWithCapacity 6) ys
  | .next a => .stop 0 a

-- Reuse the pending array when an elimination gets the rest of its inputs
-- from the caller. The combined spine must still be in de Bruijn order.
def gather (pending : Array Closure) (args : Args) : Array Closure :=
  (args.foldl (fun ar arg => ar.push arg) pending.reverse).reverse

@[inline] def invoke {ctx : Context} (code : Code ctx) (pending : Array Closure)
    (args : Args) : Transfer :=
  match code with
  | .compareNat plans =>
    if h : pending.size = 2 ∧ args.isEmpty then
      .stop 0 (Scalar.compare ctx plans pending[1] pending[0])
    else .stop 0 (code.run (spill pending args))
  | .binary checked op =>
    if h : pending.size = 2 ∧ args.isEmpty then
      .stop 0 (operand ctx checked pending[1] fun a => operand ctx checked pending[0] fun b => op a b)
    else .stop 0 (code.run (spill pending args))
  | .lambda f arity body _ =>
    if arity ≤ pending.size then
      .enter 0 body (pending.reverse.shrink arity) (Array.emptyWithCapacity 6)
        (trailing pending arity args)
    else .enter 0 f #[] pending args
  | .builtin e plan =>
    if plan.arity == pending.size then
      .stop 0 (plan.switch.run pending args)
    else if plan.arity == pending.size + args.length then
      .stop 0 (plan.switch.run (gather pending args) [])
    else transfer (target (.builtin (ctx := ctx) e plan) (spill pending args))
  | .body f => .enter 0 f #[] pending args
  | .recursor r ind idx rules =>
    if h : idx < pending.size ∧ r.getFirstIndexIdx = idx then
      let extra := trailing pending (idx+1) args
      .stop 0 (.force pending[pending.size - (idx+1)] (runRule r ind rules pending extra))
    else .stop 0 (code.run (spill pending args))
  | .projection _ p c _ =>
    if h : p.skip < pending.size then
      let extra := trailing pending (p.skip+1) args
      .stop 1 (projectWith p.typeName p.index extra pending[pending.size - (p.skip+1)]
        (c.project p.index extra))
    else transfer (target code (spill pending args))
  | .ctor name params fields =>
    if args.isEmpty && pending.size == params + fields then
      let cs := pending.foldl (fun xs x => x :: xs) [] 0 fields
      .stop 0 (.done (.ctor name cs))
    else .stop 0 (code.run (spill pending args))
  | _ => transfer (target code (spill pending args))

@[inline] def forward (c : Closure) (pending : Array Closure) (args : Args) : Transfer :=
  match c with
  | .mk f xs => .enter 0 f xs pending args
  | .thunk _ f xs =>
    if pending.isEmpty && args.isEmpty then .stop 0 (.force c .done)
    else .enter 1 f xs pending args
  | _ => .stop 0 (applyClosure c (spill pending args))

@[inline] def head (ctx : Context) (table : Table ctx) (e : Expr) (locals pending : Array Closure)
    (args : Args) : Transfer × Table ctx :=
  match e with
  | .const name us =>
    let (code, table) := resolve table name us.length
    (invoke code pending args, table)
  | .bvar i => match local? locals i with
    | some x => (forward x pending args, table)
    | none => (.stop 0 .stuck, table)
  | _ => (.stop 0 (enter ctx e locals (spill pending args)), table)

-- Allocate a delayed argument with its key in one step. A forwarded variable may
-- already name a shared thunk, in which case it must keep its original key.
@[inline] def capture (fn : Option Expr) (e : Expr) (locals : Array Closure) (key : Nat) : Bool × Closure :=
  match e with
  | .bvar .. =>
    let x := close e locals
    if delayArg fn e x then (true, .shared key x) else (false, x)
  | .app .. | .letE .. | .proj .. => (true, .thunk key e (trim e locals))
  | _ => (false, close e locals)

-- Falling back to `enter` partway through a wide matcher bypasses the code
-- table for its head. Leave room for hundreds of minor premises per block.
def blockSize := 512

-- Carry the pending spine through delta and beta steps. A transfer to
-- another expression consumes one eval step in addition to its extra cost.
def dispatchSpine (ctx : @& Context) (table : Table ctx) {limit : Nat}
    (e : @& Expr) (locals pending : Array Closure) (args : Args) (n next : Nat)
    (h : n ≤ limit) : Block ctx limit :=
  match e with
  | .app f a =>
    match shareApp? e locals (pending.isEmpty && args.isEmpty) with
    | some g => ⟨n, next, demandCall g, table, h⟩
    | none =>
      let (fresh, x) := capture (some f) a locals next
      if fresh then
        if limit - n ≥ blockSize then ⟨n, next, enter ctx e locals (spill pending args), table, h⟩ else
        match n with
        | 0 => ⟨0, next, .stuck, table, h⟩
        | n+1 => dispatchSpine ctx table f locals (pending.push x) args n (next+1) (Nat.le_of_succ_le h)
      else dispatchSpine ctx table f locals (pending.push x) args n next h
  | .letE _ _ v b _ =>
    let (fresh, x) := capture none v locals next
    if fresh then
      if limit - n ≥ blockSize then ⟨n, next, enter ctx e locals (spill pending args), table, h⟩ else
      match n with
      | 0 => ⟨0, next, .stuck, table, h⟩
      | n+1 => dispatchSpine ctx table b (extend locals x) pending args n (next+1) (Nat.le_of_succ_le h)
    else dispatchSpine ctx table b (extend locals x) pending args n next h
  | .lam _ _ b _ =>
    if hp : 0 < pending.size then
      dispatchSpine ctx table b (extend locals pending.back) pending.pop args n next h
    else match args with
      | [] => ⟨n, next, .stuck, table, h⟩
      | x :: xs => dispatchSpine ctx table b (extend locals x) pending xs n next h
  | .mdata _ b => dispatchSpine ctx table b locals pending args n next h
  | _ =>
    if limit - n ≥ blockSize then ⟨n, next, enter ctx e locals (spill pending args), table, h⟩ else
    let (t, table) := head ctx table e locals pending args
    match t with
    | .stop cost a => ⟨n - cost, next, a, table, Nat.le_trans (Nat.sub_le ..) h⟩
    | .enter extra f xs stack ys =>
      match n with
      | 0 => ⟨0, next, .stuck, table, h⟩
      | n+1 => dispatchSpine ctx table f xs stack ys (n-extra) next
          (Nat.le_trans (Nat.sub_le ..) (Nat.le_of_succ_le h))
termination_by (n, sizeOf e)
decreasing_by
  all_goals simp_wf <;> first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

@[inline] def dispatch (ctx : @& Context) (table : Table ctx) {limit : Nat}
    (e : @& Expr) (locals : Array Closure) (args : Args) (n next : Nat)
    (h : n ≤ limit) : Block ctx limit :=
  dispatchSpine ctx table e locals (Array.emptyWithCapacity 6) args n next h

inductive Frames where
  | nil
  | fresh (i : Nat) (p : Hint) (k : Value → Action) (rest : Frames)
  | other (key : Key) (p : Hint) (k : Value → Action) (rest : Frames)

@[inline] def Frames.push (key : Key) (p : Hint) (k : Value → Action) (rest : Frames) :=
  match key with
  | .fresh i => Frames.fresh i p k rest
  | _ => Frames.other key p k rest

-- Absent slots are empty. Materialize them on the first write outside the initial prefix.
def initial (size : Nat) : Cache := Array.replicate (min size (fixedSlots + 512)) .empty

-- Passing `read size xs` as `get` lets the machine steps use the partially allocated cache.
@[inline] def read (size : Nat) (xs : Cache) (key : Key) : Option Value := do
  Value.get (max size xs.size) key (← xs[slot (max size xs.size) key]?)

-- Specialize the probes by key kind once, outside the execution loop.
@[noinline] def readDynamic (size : Nat) (xs : Cache) (i : Nat) :=
  probeKey (read size xs) (.fresh i)

@[noinline] def readFixed (size : Nat) (xs : Cache) (e : Expr) (ok : small 6 e) :=
  read size xs (.fixed e ok)

@[inline] def readKey (size : Nat) (xs : Cache) (key : Key) :=
  match key with
  | .fresh i => readDynamic size xs i
  | .fixed e ok => readFixed size xs e ok
  | .app .. | .projected .. | .recent _ => read size xs key

-- Fill in place so the new slots do not require a separate temporary array.
def fill (xs : Cache) : Nat → Cache
  | 0 => xs
  | n+1 => fill (xs.push .empty) n

-- Grow geometrically, allowing a single large jump when many steps pass between writes.
def grow (size : Nat) (xs : Cache) (i : Nat) : Cache :=
  fill xs (min size (max (i+1) (2 * xs.size)) - xs.size)

def store (size : Nat) (xs : Cache) (key : Key) (v : Value) : Cache :=
  if key == .fresh 0 then xs else
  let i := slot (max size xs.size) key
  if h : i < xs.size then xs.set i (.entry (max size xs.size) key v)
  else (grow size xs i).setIfInBounds i (.entry (max size xs.size) key v)

-- Choose the destination before building the key, so each store can
-- specialize on the key constructor.
@[noinline] def storeBinding (size : Nat) (xs : Cache) (i : Nat) (p : Hint) (next : Nat)
    (v : Value) : Cache :=
  if i < initialSlots || retain p (next - i) v then
    inline <| store size xs (.fresh i) v
  else
    inline <| store size xs (.recent i) v

-- Only dynamic bindings outside the initial prefix can move on a hit.
-- Carry the index through the probe so we never reconstruct an application key.
@[inline] def refreshIndex : Key → Nat
  | .fresh i => i
  | _ => 0

@[inline] def storeHit (size : Nat) (xs : Cache) (i : Nat) (p : Hint) (next : Nat)
    (v : Value) : Cache :=
  if i < initialSlots then xs else storeBinding size xs i p next v

-- Bypass construction of the intermediate eval action on a miss.
@[inline] def resumeThunk (ctx : Context) (table : Table ctx) (e : Expr)
    (locals : Array Closure) (args : Args) (n next : Nat) : Block ctx n :=
  match n with
  | 0 => ⟨0, next, .stuck, table, Nat.le_refl 0⟩
  | n+1 => dispatch ctx table e locals args n next (Nat.le_succ n)

inductive Probe where
  | miss (fs : Frames)
  | hit (v : Value) (refresh : Nat)

@[inline] def probe (size : Nat) (cache : Cache) (id : Nat) (e : Expr) (locals : Array Closure)
    (k : Value → Action) (ks : Frames) : Probe :=
  withBindingKey id e locals apply
where
  @[inline] apply (key : Key) :=
    match readKey size cache key with
    | none => .miss (Frames.push key (hint e) k ks)
    | some v => .hit v (refreshIndex key)

@[inline] def fetch (ctx : Context) (table : Table ctx) (size : Nat) (xs : Cache)
    (key : Nat) (e : @& Expr) (locals : Array Closure) (args : Args) (n next : Nat) : Block ctx n :=
  if args.isEmpty then
    match readKey size xs (bindingKey key e locals) with
    | some v => ⟨n, next, .done v, table, Nat.le_refl n⟩
    | none => resumeThunk ctx table e locals args n next
  else resumeThunk ctx table e locals args n next

@[inline] def demandCode {ctx : Context} (table : Table ctx) (code : Code ctx)
    (n next : Nat) : Block ctx n :=
  match code with
  | .ready _ v _ => ⟨n-1, next, .done v, table, Nat.sub_le ..⟩
  | _ => ⟨n, next, code.run [], table, Nat.le_refl n⟩

@[inline] def demand (ctx : Context) (table : Table ctx) (get : Key → Option Value)
    (c : Closure) (n next : Nat) : Block ctx n :=
  match c with
  | .mk (.const name us) _ =>
    let p := resolve table name us.length
    demandCode p.2 p.1 n next
  | .mk e xs => dispatch ctx table e xs [] n next (Nat.le_refl n)
  | _ => ⟨n, next, stepWith ctx get c [], table, Nat.le_refl n⟩

-- Poll once per 256 blocks. Graph instructions poll inside their own loops.
@[inline] def pollBlock {m : Type → Type} [Monad m] (check : Nat → m Bool) (n : Nat) : m Bool :=
  if n.toUInt32 &&& 255 == 255 then check (n+1) else pure true

-- The recursion counter bounds the number of blocks. Keys and exhaustion use the exact
-- machine step count, which can decrease by several steps within a block.
@[specialize] def executeWith {m : Type → Type} [Monad m] (ctx : Context) (poll : Nat → m Bool)
    (invokeOp : Reduction → Memo ctx → Nat → m (Option (Reply ctx))) (finish : Table ctx → Result ctx → m (Result ctx))
    (size count fuel : Nat) (a : Action) (ks : Frames) (cache : Cache) (table : Table ctx)
    (next : Nat) (memo : Memo ctx) : m (Result ctx) :=
  match count, fuel with
  | 0, _ => pure none
  | _, 0 => pure none
  | count+1, fuel+1 => do
    unless ← pollBlock poll count do return none
    match a with
    | .stuck => return none
    | .reduce op slow =>
      let some r ← invokeOp op memo fuel | return none
      executeWith ctx poll invokeOp finish size count (fuel - r.cost) (r.resume slow) ks cache table next r.memo
    | .done v => match ks with
      | .nil => finish table (some (v, fuel, ⟨cache, next, memo⟩))
      | .fresh i p k ks =>
        executeWith ctx poll invokeOp finish size count fuel (k v) ks (storeBinding size cache i p next v) table next memo
      | .other key p k ks =>
        executeWith ctx poll invokeOp finish size count fuel (k v) ks
          (store size cache (place key p next v) v) table next memo
    | .eval (.mk e locals) args =>
      let b := dispatch ctx table e locals args fuel next (Nat.le_refl fuel)
      executeWith ctx poll invokeOp finish size count b.left b.action ks cache b.table b.next memo
    | .eval (.thunk key e locals) args =>
      let b := fetch ctx table size cache key e locals args fuel next
      executeWith ctx poll invokeOp finish size count b.left b.action ks cache b.table b.next memo
    | .eval c args =>
      executeWith ctx poll invokeOp finish size count fuel (stepWith ctx (read size cache) c args) ks cache table next memo
    | .delay c k => executeWith ctx poll invokeOp finish size count fuel (k (.shared next c)) ks cache table (next+1) memo
    | .force c k =>
      match fuel with
      | 0 => return none
      | n+1 =>
        let c := c.forDemand ctx
        if let .thunk id e locals := c then
          match probe size cache id e locals k ks with
          | .hit v i => match n with
            | 0 => return none
            | n+1 =>
              let xs := storeHit size cache i (hint e) next v
              executeWith ctx poll invokeOp finish size count n (k v) ks xs table next memo
          | .miss fs =>
            let b := resumeThunk ctx table e locals [] n next
            executeWith ctx poll invokeOp finish size count b.left b.action fs cache b.table b.next memo
        else
          let b := demand ctx table (read size cache) c n next
          match b.action with
          | .done v =>
            match b.left with
            | 0 => return none
            | n+1 =>
              executeWith ctx poll invokeOp finish size count n (k v) ks
                (store size cache (place c.key c.hint b.next v) v) b.table b.next memo
          | a => executeWith ctx poll invokeOp finish size count b.left a (.push c.key c.hint k ks) cache b.table b.next memo

def invokeChecked (ctx : Context) (poll : Nat → BaseIO Bool) (op : Reduction)
    (memo : Memo ctx) (n : Nat) : BaseIO (Option (Reply ctx)) :=
  fun world =>
    let r := Graph.invoke ctx op memo n (.active poll world)
    match r.watch with
    | .active _ w => ⟨some r, w⟩
    | .cancelled w => ⟨none, w⟩
    | .none => ⟨none, world⟩

@[inline] def execute {m : Type → Type} [Monad m] (ctx : Context) (poll : Nat → m Bool)
    (size count fuel : Nat) (a : Action) (ks : Frames) (cache : Cache) (table : Table ctx)
    (next : Nat) : m (Result ctx) :=
  executeWith ctx poll (fun op memo n => pure (some (Graph.invoke ctx op memo n .none)))
    (fun _ r => pure r) size count fuel a ks cache table next .empty

end Fast

/-- Evaluate a closed Boolean. Unsupported reductions and fuel exhaustion give `.undef`. -/
public def evalBool (env : Decls) (e : Expr) (fuel := 10000000)
    (maxBytes := 134217728) (cacheSize := 8192) : LBool :=
  if closed e then
    observe (Fast.execute (m := Id) ⟨env, maxBytes⟩ (fun _ => true) cacheSize fuel fuel
      (.eval (.mk e #[]) []) .nil (Fast.initial cacheSize) (Fast.emptyTable _) 1)
  else .undef

@[extern "lean_kernel_nbe_poll"]
opaque poll : BaseIO Bool

def checkSystem (n : Nat) : BaseIO Bool :=
  if (n.toUInt32 &&& 63) == 0 then poll else pure true

-- Whole-program checks can take hundreds of millions of steps. Keep the
-- cache bounded independently of fuel and allocate only the prefix in use.
def kernelFuel := 400000000
def kernelCacheSize := fixedSlots + recentSlots + 16000000 + 1

def evalShared (ctx : Context) (e : Expr) (check : Nat → BaseIO Bool)
    (load : BaseIO (Fast.Table ctx)) (save : Fast.Table ctx → BaseIO Unit) : BaseIO LBool := do
  unless closed e do return .undef
  let table ← load
  let r ← Fast.executeWith ctx check (Fast.invokeChecked ctx check) (fun table r => do save table; return r)
    kernelCacheSize kernelFuel kernelFuel (.eval (.mk e #[]) []) .nil (Fast.initial kernelCacheSize) table 1 .empty
  return observe r

/-- Poll for cancellation or exhaustion of the caller's resource budget during evaluation. -/
public def evalBoolWith (env : Decls) (e : Expr) (maxBytes : USize)
    (check : Nat → BaseIO Bool) : BaseIO LBool :=
  evalShared ⟨env, maxBytes.toNat⟩ e check (pure (Fast.emptyTable _)) (fun _ => pure ())

set_option compiler.exportBorrowAnnotation true in
@[export lean_kernel_nbe_eval_bool]
def evalBoolForKernel (env : @& Environment) (e : @& Expr) (maxBytes : USize) : BaseIO LBool :=
  evalBoolWith env e maxBytes checkSystem

-- A table is tied to one immutable environment and numeral limit. The binding
-- cache and fresh counter are local to each reduction.
abbrev CodeCache (env : Environment) (maxBytes : USize) :=
  IO.Ref (Fast.Table ⟨env, maxBytes.toNat⟩)

def evalBoolCached (env : @& Environment) (e : @& Expr) (maxBytes : USize)
    (ref : @& CodeCache env maxBytes) : BaseIO LBool :=
  evalShared ⟨env, maxBytes.toNat⟩ e checkSystem (do
    let t ← ref.swap #[]
    return if t.isEmpty then Fast.emptyTable _ else t) ref.set

@[inline] def evalDecision (env : Decls) (e : Expr) (maxBytes : USize)
    (check : Nat → BaseIO Bool) (load : BaseIO (Fast.Table ⟨env,maxBytes.toNat⟩))
    (save : Fast.Table ⟨env,maxBytes.toNat⟩ → BaseIO Unit) : BaseIO LBool :=
  match Light.route e with
  | .whnf => pure .undef
  | .light =>
    match evalBoolLight env e (Light.budget e) maxBytes.toNat with
    | .undef => evalShared ⟨env,maxBytes.toNat⟩ e check load save
    | r => pure r
  | .full => evalShared ⟨env,maxBytes.toNat⟩ e check load save

/-- Try NbE during elaboration. An inconclusive result requests ordinary reduction. -/
public def evalDecisionWith (env : Decls) (e : Expr) (maxBytes : USize)
    (check : Nat → BaseIO Bool) : BaseIO LBool :=
  evalDecision env e maxBytes check (pure (Fast.emptyTable _)) (fun _ => pure ())

set_option compiler.exportBorrowAnnotation true in
@[export lean_kernel_nbe_eval_cached]
def evalDecisionCached (env : @& Environment) (e : @& Expr) (maxBytes : USize)
    (ref : @& CodeCache env maxBytes) : BaseIO LBool :=
  evalDecision env e maxBytes checkSystem (do
    let t ← ref.swap #[]
    return if t.isEmpty then Fast.emptyTable _ else t) ref.set

end Lean.Kernel.Nbe
