/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.Nbe.Spec
public import Lean.Data.LBool
import Init.Data.UInt.Lemmas
import Init.Data.Sum.Basic
import Init.Data.String.TakeDrop
import Init.Data.String.Pattern.String
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Spec

/-!
Closures, literal operations and reduction rules for the closed Boolean evaluator.
A closure captures the substitution for its loose bound variables.
-/

namespace Lean.Kernel.Nbe.Machine

-- Small closed applications can share a result across dynamic bindings. Their
-- keys carry a structural check excluding variables, binders and metadata.
def baseLevels : List Level → Bool
  | [] => true
  | .zero :: us => baseLevels us
  | _ => false

def small : Nat → Expr → Bool
  | 0, _ => false
  | n+1, .app f a => small n f && small n a
  | _+1, .const _ us => baseLevels us
  | _+1, .lit (.natVal _) => true
  | _+1, .lit (.strVal s) => s.utf8ByteSize ≤ 64
  | _, _ => false

def same : Expr → Expr → Bool
  | .app f a, .app g b => same f g && same a b
  | .const n us, .const m vs => n == m && us.length == vs.length
  | .lit (.natVal a), .lit (.natVal b) => a == b
  | .lit (.strVal a), .lit (.strVal b) => a == b
  | _, _ => false

theorem same_refl {e : Expr} {n : Nat} (h : small n e) : same e e = true := by
  induction n generalizing e with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try contradiction
    case app =>
      simp only [small, Bool.and_eq_true] at h
      simp [same, ih h.1, ih h.2]
    case const => simp [same]
    case lit l => cases l <;> first | contradiction | simp [same]

@[inline] def matchesExpr (e f : Expr) (ok : small 6 e) : Bool :=
  withPtrEq e f (fun _ => same e f) fun h => h ▸ same_refl ok

def sameLevels : List Level → List Level → Bool
  | [], [] => true
  | .zero :: us, .zero :: vs => sameLevels us vs
  | _, _ => false

theorem sameLevels_eq {us vs : List Level} (h : sameLevels us vs) :
    baseLevels us ∧ us = vs := by
  induction us generalizing vs with
  | nil => cases vs <;> first | contradiction | exact ⟨rfl, rfl⟩
  | cons u us ih =>
    cases vs with
    | nil => cases u <;> contradiction
    | cons v vs =>
      cases u <;> cases v <;> try contradiction
      obtain ⟨hu, rfl⟩ := ih (vs := vs) h
      exact ⟨hu, rfl⟩

-- Compare and validate both inputs in one pass. The result is the remaining
-- node budget, or zero on failure. Limit work even on exponentially shared DAGs.
def checkTree (d n : UInt32) (e f : Expr) : UInt32 :=
  if d == 0 || n == 0 then 0 else
  match e, f with
  | .app g x, .app h y => checkTree (d-1) (checkTree (d-1) (n-1) g h) x y
  | .const a us, .const b vs =>
    if withPtrEq a b (fun _ => a == b) (fun he => by simp [he]) && sameLevels us vs then n else 0
  | .lit (.natVal a), .lit (.natVal b) => if a == b then n else 0
  | _, _ => 0
termination_by structural e

theorem checkTree_eq {d n : UInt32} {e f : Expr} (h : checkTree d n e f != 0) :
    small d.toNat e ∧ e = f := by
  induction e generalizing d n f <;> rw [checkTree.eq_def] at h <;> split at h <;> try contradiction
  all_goals
    rename_i hd
    have hd' : d.toNat = (d-1).toNat + 1 := by
      have h0 : d.toNat ≠ 0 := fun h => hd (by simp [show d = 0 from UInt32.toNat_inj.mp h])
      rw [UInt32.toNat_sub_of_le _ _ (by change 1 ≤ d.toNat; omega)]
      exact (Nat.sub_add_cancel (show 1 ≤ d.toNat by omega)).symm
    rw [hd']
  case app g x ihg ihx =>
    cases f <;> try contradiction
    case app j y =>
      have hg : checkTree (d-1) (n-1) g j != 0 := by
        apply bne_iff_ne.mpr
        intro he
        simp only at h
        rw [he, checkTree.eq_def] at h
        simp at h
      obtain ⟨hg', rfl⟩ := ihg hg
      obtain ⟨hx, rfl⟩ := ihx (d := d-1) (n := checkTree (d-1) (n-1) g g) (f := y) h
      exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨hg', hx⟩, rfl⟩
  case const =>
    cases f <;> try contradiction
    simp only at h
    split at h <;> try contradiction
    rename_i hc
    obtain ⟨hn, hu⟩ := Bool.and_eq_true _ _ |>.mp hc
    obtain ⟨hb, rfl⟩ := sameLevels_eq hu
    cases beq_iff_eq.mp hn
    exact ⟨hb, rfl⟩
  case lit l =>
    cases l <;> cases f <;> try contradiction
    case lit l =>
      cases l <;> try contradiction
      simp only at h
      split at h <;> try contradiction
      rename_i he
      cases beq_iff_eq.mp he
      exact ⟨rfl, rfl⟩

-- The logical key is the closed expression or, if validation fails, its
-- binding id. Keep the original pair at runtime to avoid a scan on misses.
structure TreeInput where
  id : Nat
  expr : Expr

def treeDepth : UInt32 := 32
def treeBudget : UInt32 := 16384

def treeKey (a : TreeInput) : Expr ⊕ Nat :=
  if checkTree treeDepth treeBudget a.expr a.expr != 0 then .inl a.expr else .inr a.id

def treeSetoid : Setoid TreeInput where
  Rel a b := a.expr.hash = b.expr.hash ∧ treeKey a = treeKey b
  equiv := {
    refl := fun _ => ⟨rfl, rfl⟩
    symm := fun h => ⟨h.1.symm, h.2.symm⟩
    trans := fun h g => ⟨h.1.trans g.1, h.2.trans g.2⟩ }

abbrev TreeArg := Quotient treeSetoid

def treeArg (k : Nat) (e : Expr) : TreeArg := Quotient.mk treeSetoid ⟨k, e⟩

def TreeArg.key (a : TreeArg) : Expr ⊕ Nat :=
  a.liftOn treeKey fun _ _ h => h.2

instance : Hashable TreeArg := ⟨fun a => a.liftOn (·.expr.hash) fun _ _ h => h.1⟩

def sameTree (a b : TreeInput) : Bool :=
  a.expr.hash == b.expr.hash &&
    (checkTree treeDepth treeBudget a.expr b.expr != 0 ||
      (a.id == b.id && checkTree treeDepth treeBudget a.expr a.expr == 0 &&
       checkTree treeDepth treeBudget b.expr b.expr == 0))

theorem sameTree_iff (a b : TreeInput) :
    sameTree a b ↔ a.expr.hash = b.expr.hash ∧ treeKey a = treeKey b := by
  simp only [sameTree, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, treeKey]
  apply and_congr_right
  intro _
  constructor
  · rintro (h | ⟨⟨he, ha⟩, hb⟩)
    · have he := (checkTree_eq h).2
      rw [he] at h ⊢
      simp only [h, ↓reduceIte]
    · simp [ha, hb, he]
  · split <;> split <;> simp_all

instance : BEq TreeArg where
  beq a b := Quotient.liftOn₂ a b sameTree fun x y x' y' hx hy => by
    rw [Bool.eq_iff_iff, sameTree_iff, sameTree_iff, hx.1, hx.2, hy.1, hy.2]

-- Keep a closed subexpression in the key without copying its tree.
structure ClosedArg where
  expr : Expr
  ok : small 8 expr

instance : Hashable ClosedArg := ⟨fun a => a.expr.hash⟩

instance : BEq ClosedArg where
  beq a b := withPtrEq a.expr b.expr (fun _ => same a.expr b.expr) fun h => h ▸ same_refl a.ok

-- A key for a call through a local function. A reference identifies a
-- delayed binding, even if its value has been evicted from the cache.
inductive CallTerm where
  | ref (id : Nat)
  | var (i : Nat)
  | app (f x : CallTerm)
  | lam (body : CallTerm)
  | const (name : Name) (arity : Nat)
  | nat (n : Nat)
  | closed (a : ClosedArg)
  | tree (a : TreeArg)
  deriving BEq, Hashable

inductive Key where
  | fresh (id : Nat)
  | recent (id : Nat)
  | fixed (e : Expr) (ok : small 6 e)
  | app (f : Expr) (ok : small 6 f) (arg : Key)
  | projected (t : CallTerm)

@[inline] def Key.sameBase : Key → Key → Bool
  | .fresh i, .fresh j | .recent i, .recent j => i == j
  | .fixed e ok, .fixed f _ => matchesExpr e f ok
  | .projected a, .projected b => a == b
  | _, _ => false

def Key.same : Key → Key → Bool
  | .app f ok x, .app g _ y => matchesExpr f g ok && x.same y
  | a, b => a.sameBase b

-- The hot dynamic probes can compare IDs without allocating keys.
@[inline] instance : BEq Key where
  beq
    | .app f ok x, .app g _ y => matchesExpr f g ok && x.same y
    | a, b => a.sameBase b

def Key.hash : Key → UInt64
  | .fresh i | .recent i => i.toUInt64
  | .fixed e _ => e.hash
  | .projected t => Hashable.hash t
  | .app f _ x => mixHash f.hash x.hash

@[inline] def keyFor (id : Nat) (e : Expr) (empty : Bool) : Key :=
  if empty && (e.isApp || e.isConst) then
    if h : small 6 e then .fixed e h else .fresh id
  else .fresh id

inductive Closure where
  | mk (e : Expr) (locals : Array Closure)
  | nat (n : Number)
  | known (n : Number)
  | byteList (b : ByteArray) (i : Nat)
  | thunk (key : Nat) (e : Expr) (locals : Array Closure)
  | selector (fn : Closure) (test : Expr → Option Name)
  | nil
  | cell (x xs : Closure)
  | cursor (x : Closure) (zs : List Closure)
  | record (name : Name) (fields : List Closure)
  | treeIH (key : Nat) (s : Derive.TreeRec) (f t : Closure)
  | listIH (key : Nat) (f xs : Closure)
  | merge (key : Nat) (pairs : Bool) (n : Nat) (xs ys : Closure)
  | loop (key : Nat) (op : Derive.Loop) (f init xs : Closure)
  -- A compiled decision may discard the proof field. Demanding it gets stuck.
  | erased

-- Each byte has a fixed key even at depth zero in callKey. No fresh
-- binding is needed for the closed UInt8.ofNat application.
def byteTable : Array Closure :=
  Array.ofFn fun i : Fin 256 => .thunk 0 (mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit i.val)) #[]

def byteHead (x : UInt8) : Closure :=
  byteTable[x.toNat]'(by simp [byteTable]; exact x.toFin.isLt)

@[inline] def Closure.shared (key : Nat) (c : Closure) : Closure :=
  match c with
  | .mk e locals => .thunk key e locals
  | .treeIH _ s f t => .treeIH key s f t
  | .listIH _ f xs => .listIH key f xs
  | .merge _ pairs n x y => .merge key pairs n x y
  | .loop _ op f z xs => .loop key op f z xs
  | _ => c

abbrev Args := List Closure

inductive Value where
  | nat (n : Number)
  | str (s : String)
  | bytes (b : ByteArray)
  | quot (x : Closure)
  | type (head : Option Name) (args : Args)
  | ctor (name : Name) (fields : Args)
  -- Cache markers. A result fitting its own slot can be stored there directly.
  | empty
  | saved (id : Nat) (v : Value)
  | recent (id : Nat) (v : Value)
  | fixed (e : Expr) (ok : small 6 e) (v : Value)
  | app (f : Expr) (ok : small 6 f) (arg : Key) (v : Value)
  | projected (t : CallTerm) (v : Value)

-- A compiled reduction can poll inside a long loop. Pure evaluation uses .none.
inductive Watch where
  | none
  | active (check : Nat → BaseIO Bool) (world : ST.Internal.Void IO.RealWorld)
  | cancelled (world : ST.Internal.Void IO.RealWorld)

inductive Reduction where
  | call (name : Name) (arity : Nat) (args : Args)
  | loop (prop inst : Expr)

inductive Action where
  | reduce (op : Reduction) (slow : Unit → Action)
  | stuck
  | done (v : Value)
  | eval (c : Closure) (args : Args)
  | force (c : Closure) (k : Value → Action)
  | delay (c : Closure) (k : Closure → Action)

structure Context where
  env : Decls
  maxBytes : Nat

@[inline] def local? {α : Type} (locals : Array α) (i : Nat) : Option α :=
  if h : i < locals.size then some (getElem locals (locals.size - 1 - i) (by omega)) else none

-- Unary operations on a loop variable often have a new input every iteration.
-- Give partially applied functions a shorter wait before sharing their results.
@[inline] def shareCall (id : Nat) (f : Expr) (k : Nat) (xs : Array Closure) : Bool :=
  k < 1024 || id - k ≥ (if f.isConst then 16 else 6) || xs.isEmpty

-- Look through two delayed arguments at most. A repeated call such as f (g x)
-- can have fresh bindings for both applications and still share the binding of x.
def callKey (id : Nat) (e : Expr) (locals : Array Closure) : Nat → Key
  | 0 => keyFor id e locals.isEmpty
  | n+1 =>
    match e with
    | .app f (.bvar i) =>
      if h : small 6 f then
        match local? locals i with
        | some (.thunk k g xs) =>
          if shareCall id f k xs then .app f h (callKey k g xs n)
          else .fresh id
        | some (.mk g _) =>
          if hg : small 6 g then .app f h (.fixed g hg) else .fresh id
        | _ => .fresh id
      else .fresh id
    | _ => keyFor id e locals.isEmpty

-- Recover a small closed application from the current substitution.
-- Only inspect the syntax of a captured argument, never its environment.
def closeSmall? (xs : Array Closure) : Nat → Expr → Option Expr
  | 0, _ => none
  | n+1, e =>
    match e with
    | .app f x => do
      let x ← closeSmall? xs n x
      let f ← closeSmall? xs n f
      return .app f x
    | .bvar i =>
      match local? xs i with
      | some (.mk x _) | some (.thunk _ x _) =>
        if small 6 x then some x else none
      | _ => none
    | .const .. | .lit .. => some e
    | _ => none

-- Look for repeated multi-argument calls only when the last argument
-- is a thunk with no captures, e.g. a byte from a literal.
@[inline] def closedCallKey (id : Nat) (e : Expr) (locals : Array Closure) : Key :=
  if let .app (.app ..) (.bvar i) := e then
    match local? locals i with
    | some (.thunk _ _ xs) =>
      if !xs.isEmpty then .fresh id else
      match closeSmall? locals 6 e with
      | some f => keyFor id f true
      | none => .fresh id
    | _ => .fresh id
  else .fresh id

-- This is a cache admission heuristic. The name is never used to reduce a term.
@[noinline] def recHead (e : @& Expr) : Bool :=
  e.approxDepth ≤ 64 && go e
where
  go (e : @& Expr) : Bool :=
    match e with
    | .app f _ => go f
    | .const (.str _ s) _ => s == "rec" || s.startsWith "rec_"
    | _ => false

-- Keep the motives and minor premises shared when forwarding them to a
-- recursive call. Their binding ids distinguish different captured inputs.
@[inline] def delays (x : Closure) (delayLambda : Unit → Bool := fun _ => false) : Bool :=
  match x with
  | .mk (.app ..) _ | .mk (.proj ..) _ | .mk (.letE ..) _ => true
  | .mk (.lam ..) _ => delayLambda ()
  | _ => false

@[inline] def delayArg (fn : Option Expr) (a : Expr) (x : Closure) : Bool :=
  match fn with
  | none => delays x
  | some f => delays x fun _ => a.isBVar && recHead f

@[inline] def isNatRec : Closure → Bool
  | .thunk _ f _ | .mk f _ => f.isAppOfArity ``Nat.rec 4
  | _ => false

-- Only project a recursive spine once its minor premise has survived many
-- bindings. Short traversals rarely recover the cost of constructing a key.
@[noinline] def shareRecCall (id : Nat) (f : Expr) (i : Nat) (xs : Array Closure) : Bool :=
  match f with
  | .app _ (.bvar j) =>
    match local? xs i with
    | some (.thunk _ e ys) =>
      if !ys.isEmpty || e.approxDepth > treeDepth then false else
      match local? xs j with
      | some (.thunk k ..) => id - k ≥ 512 && recHead f
      | _ => false
    | _ => false
  | .bvar 1 => i == 0 && (local? xs 1).any isNatRec
  | _ => false

-- A partial application can have a fresh binding each time it is passed
-- to a higher-order function. Follow it in function position. For arguments
-- with captures, use the binding id. Both branches share the node budget.
def projectCall (recCall : Bool) (xs : Array Closure) (d : Nat) (fnPos : Bool) :
    Nat → Expr → Option (CallTerm × Nat)
  | 0, _ => none
  | n+1, .const name us => some (.const name us.length, n)
  | n+1, .lit (.natVal m) => some (.nat m, n)
  | n+1, .lam _ _ b _ => do
    let (b, r) ← projectCall recCall xs (d+1) true n b
    return (.lam b, r)
  | n+1, e@(.app f x) =>
    if h : !e.hasLooseBVars && e.approxDepth < 8 && small 8 e then
      some (.closed ⟨e, (Bool.and_eq_true _ _ |>.mp h).2⟩, n)
    else if recCall && !e.hasLooseBVars && e.approxDepth > 8 then none
    else do
      let (f, r) ← projectCall recCall xs d true n f
      let (x, r) ← projectCall recCall xs d false (min n r) x
      return (.app f x, r)
  | n+1, .bvar i =>
    if i < d then some (.var i, n) else
    match local? xs (i-d) with
    | some (.mk x ys) => projectCall recCall ys 0 fnPos n x
    | some (.thunk k x ys) =>
      -- A fixed key need not have an entry in the world of fresh bindings.
      -- Use an id as a fallback only for arguments without a fixed key.
      if recCall && ys.isEmpty && x.isApp && !small 6 x then
        some (.tree (treeArg k x), n)
      else if fnPos || (ys.isEmpty && (x.isApp || x.isConst)) then
        projectCall recCall ys 0 fnPos n x
      else some (.ref k, n)
    | some (.nat m) => some (.nat m.val, n)
    | _ => none
  | _, _ => none
termination_by n _ => n
decreasing_by all_goals first | exact Nat.lt_succ_self _ | exact Nat.lt_succ_of_le (Nat.min_le_left ..)

@[noinline] def projectedKey (recCall : Bool) (id : Nat) (e : Expr) (locals : Array Closure) : Key :=
  match projectCall recCall locals 0 true 384 e with
  | some (t, _) => .projected t
  | none => .fresh id

@[inline] def withBindingKey {α : Type} (id : Nat) (e : Expr) (locals : Array Closure)
    (k : Key → α) : α :=
  match e with
  | .app f (.bvar i) =>
    if !f.hasLooseBVars then k (callKey id e locals 2)
    else if shareRecCall id f i locals then k (projectedKey true id e locals)
    else k (closedCallKey id e locals)
  | .app (.bvar _) (.app ..) => k (projectedKey false id e locals)
  | _ => k (keyFor id e locals.isEmpty)

@[inline] def bindingKey (i : Nat) (e : Expr) (locals : Array Closure) : Key :=
  withBindingKey i e locals id

-- Capturing the branches of a large match can copy a quadratic number of
-- bindings. Share the array unless a short suffix releases several references.
@[inline] def trim (e : Expr) (locals : Array Closure) : Array Closure :=
  let n := e.looseBVarRange
  if n == 0 then #[]
  else if n + 3 < locals.size ∧ n ≤ 16 then locals.extract (locals.size - n) locals.size
  else locals

@[inline] def close (e : Expr) (locals : Array Closure) : Closure :=
  match e with
  | .bvar i => (local? locals i).getD (.mk e locals)
  | _ => .mk e (trim e locals)

@[inline] def bool (b : Bool) : Action :=
  .done (.ctor (if b then ``Bool.true else ``Bool.false) [])

@[inline] def result (ctx : Context) (n : Number) : Action :=
  if n.fits ctx.maxBytes then .done (.nat n) else .stuck

@[inline] def numeral (ctx : Context) (n : Nat) : Action :=
  if numBytes n ≤ ctx.maxBytes then .done (.nat (.lit n)) else .stuck

@[inline] def forceNat (ctx : Context) (x : Closure) (k : Number → Action) : Action :=
  match x with
  | .nat n => k n
  | .mk (.lit (.natVal n)) _ => if numBytes n ≤ ctx.maxBytes then k (.lit n) else .stuck
  | _ => .force x fun
    | .nat n => k n
    | _ => .stuck

-- Check that the selected instance returns its argument even when the type
-- and the numeral index of OfNat.ofNat are arbitrary.
def literalPattern : Derive.Pattern :=
  .app (.app (.app (.const ``OfNat.ofNat 1) (.hole 0)) (.hole 1))
    (.app (.const ``instOfNatNat 0) (.hole 3))

def checkedNatLiteral (ctx : Context) : Bool :=
  decide (Derive.run ctx.env ctx.maxBytes [] literalPattern = some (.call 3 []))

@[inline] def operand (ctx : Context) (checked : Bool) (x : Closure) (k : Number → Action) : Action :=
  if !checked then forceNat ctx x k else
  match x with
  | .thunk _ (.app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``instOfNatNat []) (.lit (.natVal n)))) _
  | .mk (.app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``instOfNatNat []) (.lit (.natVal n)))) _ =>
    if numBytes n ≤ ctx.maxBytes then k (.lit n) else .stuck
  | _ => forceNat ctx x k

@[inline] def binary (ctx : Context) (checked : Bool) (args : Args) (op : Number → Number → Action) : Action :=
  match args with
  | [x, y] => operand ctx checked x fun a => operand ctx checked y fun b => op a b
  | _ => .stuck

def Context.allowShift (ctx : Context) (a : Number) (b : Nat) : Bool :=
  match ctx.env with
  | .kernel _ => true
  | .custom _ _ limit => b ≤ limit || a.val == 0

def Context.allowExponent (ctx : Context) (b : Nat) : Bool :=
  match ctx.env with
  | .kernel _ => true
  | .custom _ limit _ => b ≤ limit

-- Check the count and size before calling the runtime, as in type_checker::reduce_pow.
def pow (ctx : Context) (a b : Nat) : Action :=
  if b > 0xffffffff || (a > 1 && numBytes a * b > ctx.maxBytes) then .stuck
  else if ctx.allowExponent b then numeral ctx (a ^ b) else .stuck

def shiftLeft (ctx : Context) (a : Number) (b : Nat) : Action :=
  if b > 0xffffffff || a.shiftTooBig b ctx.maxBytes then .stuck
  else if ctx.allowShift a b then result ctx (a.shiftLeft b) else .stuck

def mapHead : Expr := .app (.bvar 1) (.bvar 0)

-- approxDepth counts edges. A fixed key admits six levels of nodes.
@[inline] def fitsCallback (e : Expr) : Bool := e.approxDepth < 6

-- A projected field or forwarded variable can be demanded along many paths.
-- Share the result only when no arguments remain to be applied.
@[inline] def applyClosure (c : Closure) (args : Args) : Action :=
  match c, args with
  | .thunk .., [] | .loop .., [] | .merge .., [] => .force c .done
  | _, _ => .eval c args

-- Bind the recursor parameters, motives, minor premises and fields before resuming the machine.
def beta (e : @& Expr) (locals : Array Closure) (args : Args) : Action :=
  match e with
  | .lam _ _ body _ => match args with
    | [] => .stuck
    | x :: xs => beta body (locals.push x) xs
  | .bvar i => match local? locals i with
    | some x => applyClosure x args
    | none => .stuck
  | _ => .eval (.mk e locals) args

noncomputable def bindRule (e : Expr) (n : Nat) (args fields extra : Args) : Action :=
  beta e #[] (args.take n ++ fields ++ extra)

-- Copy directly to the environment, without constructing the intermediate argument list.
def bindPrefix (e : @& Expr) (locals : Array Closure) (n : Nat)
    (args fields extra : Args) : Action :=
  match n, args, e with
  | 0, _, _ => beta e locals (if extra.isEmpty then fields else fields ++ extra)
  | n+1, x::xs, .lam _ _ body _ => bindPrefix body (locals.push x) n xs fields extra
  | _, _, _ => beta e locals (args.take n ++ fields ++ extra)
termination_by structural n

theorem bindPrefix_eq (e : Expr) (locals : Array Closure) (n : Nat) (args fields extra : Args) :
    bindPrefix e locals n args fields extra =
      beta e locals (args.take n ++ fields ++ extra) := by
  induction n generalizing e locals args with
  | zero => cases extra <;> simp [bindPrefix]
  | succ n ih =>
    cases args with
    | nil => rfl
    | cons x xs =>
      cases e <;> try rfl
      exact ih _ _ _

def bindRuleFast (e : Expr) (n : Nat) (args fields extra : Args) : Action :=
  bindPrefix e (Array.emptyWithCapacity 6) n args fields extra

@[local csimp] theorem bindRule_eq : bindRule = bindRuleFast := by
  funext e n args fields extra
  simp [bindRule, bindRuleFast, bindPrefix_eq]

def recInduct? (ctx : Context) (recVal : RecursorVal) : Option InductiveVal := do
  let some (.inductInfo ind) := ctx.env.find? recVal.getMajorInduct | none
  let .sort u := ind.type.getForallBody | none
  -- Only the separate Eq.rec primitive checks for K reduction.
  if Spec.canReduceRec recVal ind u then some ind else none

@[inline] def selectWith (lookup : Name → Option RecursorRule) (ind : InductiveVal)
    (bind : Expr → Args → Action) (v : Value) : Action := Id.run do
  let (ctor, fields) ← match v with
    | .ctor ctor fields => pure (ctor, fields)
    | .nat n =>
      if n.leFrom 1 then pure (``Nat.succ, [.nat n.pred]) else pure (``Nat.zero, [])
    | .str s =>
      unless ind.hasEta && ind.name == ``String do return .stuck
      let valid := Expr.proj ``String 1 (.lit (.strVal s))
      pure (``String.ofByteArray, [.mk (.lit (.byteArrayVal s.toUTF8)) #[], .mk valid #[]])
    | .bytes b =>
      unless ind.hasEta && ind.name == ``ByteArray do return .stuck
      pure (``ByteArray.mk, [.mk (.proj ``ByteArray 0 (.lit (.byteArrayVal b))) #[]])
    | _ => return .stuck
  let some rule := lookup ctor | return .stuck
  if rule.nfields != fields.length then return .stuck
  return bind rule.rhs fields

@[inline] def selectRule (r : RecursorVal) (ind : InductiveVal) :=
  selectWith (fun name => r.rules.find? (·.ctor == name)) ind

def applyRuleWith (recVal : RecursorVal) (ind : InductiveVal) (args extra : Args) (v : Value) :
    Action :=
  selectRule recVal ind (fun e fields => bindRule e recVal.getFirstIndexIdx args fields extra) v

def applyRule (r : RecursorVal) (ind : InductiveVal) (args : Args) : Value → Action :=
  applyRuleWith r ind args (args.drop (r.getMajorIdx + 1))

def reduceRec (ctx : Context) (r : RecursorVal) (args : Args) : Action := Id.run do
  let some major := args[r.getMajorIdx]? | return .stuck
  let some ind := recInduct? ctx r | return .stuck
  return .force major (applyRule r ind args)

-- Skip the small constructor applications the compiler already precomputes.
@[noinline] def shareGlobal (ctx : @& Context) (name : @& Name) : Bool :=
  match ctx.env.find? name with
  | some (.defnInfo d) =>
    if d.value.isApp && d.value.approxDepth ≤ 16 then
      match d.value.getAppFn with
      | .const head _ => !(ctx.env.find? head).any (·.isCtor)
      | _ => true
    else d.value.isLet || d.value.isApp || d.value.isProj
  | _ => false

@[inline] def Closure.forDemand (c : Closure) (ctx : Context) : Closure :=
  match c with
  | .mk e@(.const name []) _ => if shareGlobal ctx name then .thunk 0 e #[] else c
  | _ => c

set_option backward.match.sparseCases false in
def compareHead (ctx : Context) : Value → Value → Option (Args × Args)
  | .nat x, .nat y => if x.equal y then some ([], []) else none
  | .str x, .str y => if x == y then some ([], []) else none
  | .bytes x, .bytes y => if x == y then some ([], []) else none
  | .str text, .ctor c xs =>
    if xs.length == 2 && c == ``String.ofByteArray && Spec.literalLayout ctx.env ``String c 2 then
      some ([.mk (.lit (.byteArrayVal text.toUTF8)) #[]], xs.take 1)
    else none
  | .ctor c xs, .str text =>
    if xs.length == 2 && c == ``String.ofByteArray && Spec.literalLayout ctx.env ``String c 2 then
      some (xs.take 1, [.mk (.lit (.byteArrayVal text.toUTF8)) #[]])
    else none
  | .bytes bs, .ctor c xs =>
    if xs.length == 1 && c == ``ByteArray.mk && Spec.literalLayout ctx.env ``ByteArray c 1 then
      some ([.mk (.proj ``ByteArray 0 (.lit (.byteArrayVal bs))) #[]], xs.take 1)
    else none
  | .ctor c xs, .bytes bs =>
    if xs.length == 1 && c == ``ByteArray.mk && Spec.literalLayout ctx.env ``ByteArray c 1 then
      some (xs.take 1, [.mk (.proj ``ByteArray 0 (.lit (.byteArrayVal bs))) #[]])
    else none
  | .quot x, .quot y => some ([x], [y])
  | .type n xs, .type m ys => if n == m then some (xs, ys) else none
  | .ctor c xs, .ctor d ys =>
    if c == d && xs.length == ys.length then
      let n := Spec.dataFields ctx.env c xs.length
      some (xs.take n, ys.take n)
    else none
  | _, _ => none

namespace ByteData
open Derive

def byte (ctx : Context) (p : Pattern) (slot : Nat := 3) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes []
  let some (.op ``Nat.mod [x,m]) := eval p | return false
  let some (.op ``Nat.pow [a,b]) := eval m | return false
  return decide (eval x = some (.call slot [])) &&
    decide (eval a = some (.num 2)) && decide (eval b = some (.num 8)) &&
    64 ≤ ctx.maxBytes

-- Count one list cell, three wrappers and one numeral per byte.
def check (ctx : Context) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes []
  let some (.ctor x [a]) := eval (.app (.const ``UInt8.ofNat 0) (.hole 3)) | return false
  let some (.ctor y [b]) := eval a | return false
  let some (.ctor z [n,_]) := eval b | return false
  return byte ctx n && Spec.dataFields ctx.env ``List.cons 2 == 2 &&
    Spec.dataFields ctx.env x 1 == 1 && Spec.dataFields ctx.env y 1 == 1 &&
    Spec.dataFields ctx.env z 2 == 1

def same (n : Nat) : Args → Args → Bool
  | [.byteList b i], [.byteList c j] => i == j && 5*(b.size-i) ≤ n && decide (b = c)
  | _, _ => false

end ByteData

def checkData (ctx : Context) (packed : Bool) (ok : Action) : Nat → Args → Args → Action
  | _, [], [] => ok
  | n+1, x::xs, y::ys =>
    if packed && ByteData.same n (x::xs) (y::ys) then ok else
    .force x fun a => .force y fun b =>
      match compareHead ctx a b with
      | some (as, bs) => checkData ctx packed ok n (as ++ xs) (bs ++ ys)
      | none => .stuck
  | _, _, _ => .stuck

def Closure.isAppOfArity : Closure → Name → Nat → Bool
  | .mk e _, name, k | .thunk _ e _, name, k => e.isAppOfArity name k
  | _, _, _ => false

def propApp (env : Decls) : Expr → Nat → Bool
  | .const n _, k => Spec.propConst env n k
  | .app f _, k => propApp env f (k+1)
  | _, _ => false

def Closure.isProofType (env : Decls) : Closure → Bool
  | .mk e _ | .thunk _ e _ => propApp env e 0
  | _ => false

def eqRec (ctx : Context) (packed : Bool) : Args → Action
  | ty::x::_::refl::y::pf::extra =>
    if pf.isAppOfArity ``Eq.refl 2 || ty.isProofType ctx.env then .eval refl extra
    else if pf.isAppOfArity ``Quot.liftIndepPr1 6 && Spec.hasQuotTransport ctx.env then
      .force y fun
        | .quot _ => .eval refl extra
        | _ => .stuck
    else checkData ctx packed (.eval refl extra) Spec.maxDataChecks [x] [y]
  | _ => .stuck

def unfoldBytes (ctx : Context) (name : Name) (args : Args) : Action := Id.run do
  let some (.defnInfo d) := ctx.env.find? name | return .stuck
  unless d.safety == .safe && d.levelParams.isEmpty do return .stuck
  return .eval (.mk d.value #[]) args

inductive Primitive where
  | binary (op : Number → Number → Action)
  | other (op : Args → Action)
  | absent

def decode (ctx : Context) (n : Name) (arity : Nat) : Primitive :=
  match n, arity with
  | ``Nat.zero, 0 => .other fun args => if args.isEmpty then .done (.nat (.lit 0)) else .stuck
  | ``Nat.succ, 0 => .other fun args => match args with
    | [a] => .force a fun
      | .nat a => result ctx a.succ
      | _ => .stuck
    | _ => .stuck
  | ``Nat.beq, 0 => .binary fun a b => bool (a.equal b)
  | ``Nat.ble, 0 => .binary fun a b => bool (a.ble b)
  | ``Nat.add, 0 => .binary fun a b => result ctx (a.add b)
  | ``Nat.sub, 0 => .binary fun a b => result ctx (a.sub b.val)
  | ``Nat.mul, 0 => .binary fun a b => result ctx (a.mul b)
  | ``Nat.div, 0 => .binary fun a b => result ctx (a.div b.val)
  | ``Nat.mod, 0 => .binary fun a b => numeral ctx (a.mod b.val)
  | ``Nat.gcd, 0 => .binary fun a b => numeral ctx (a.val.gcd b.val)
  | ``Nat.land, 0 => .binary fun a b => numeral ctx (a.val &&& b.val)
  | ``Nat.lor, 0 => .binary fun a b => numeral ctx (a.val ||| b.val)
  | ``Nat.xor, 0 => .binary fun a b => numeral ctx (a.val ^^^ b.val)
  | ``Nat.pow, 0 => .binary fun a b => pow ctx a.val b.val
  | ``Nat.shiftLeft, 0 => .binary fun a b => shiftLeft ctx a b.val
  | ``Nat.shiftRight, 0 =>
    .binary fun a b => result ctx (a.shiftRight b.val)
  | ``Eq.rec, 2 => if Spec.hasEqRec ctx.env then .other (eqRec ctx (ByteData.check ctx)) else .absent
  | ``ByteArray.size, 0 => .other fun args => match args with
    | [a] => .force a fun
      | .bytes b => numeral ctx b.size
      | _ => unfoldBytes ctx n args
    | _ => .stuck
  | ``ByteArray.getAsNat!, 0 => .other fun args => match args with
    | [a, i] => .force a fun
      | .bytes b => .force i fun
        | .nat j => numeral ctx (if h : j.val < b.size then b[j.val].toNat else 0)
        | _ => .stuck
      | _ => unfoldBytes ctx n args
    | _ => .stuck
  | _, _ => .absent

def primitive? (ctx : Context) (n : Name) (arity : Nat) (specialize := true) : Option (Args → Action) :=
  match decode ctx n arity with
  | .binary op =>
    let checked := specialize && checkedNatLiteral ctx
    some fun args => binary ctx checked args op
  | .other op => some op
  | .absent => none

@[inline] def bindArg (x : Closure) (k : Closure → Action) : Action :=
  if delays x then .delay x k else k x

def skipBinders (e : @& Expr) (n : Nat) : Option Expr :=
  match n, e with
  | 0, _ => some e
  | n+1, .lam _ _ body _ => skipBinders body n
  | _, _ => none

-- The loop checker validates the constructor once. Expose a syntactic
-- cons without materializing its parameter, a cache entry or a force frame.
def forceList (xs : Closure) (k : Value → Action) : Action :=
  match xs with
  | .mk (.app (.app (.app (.const ``List.cons [_]) _) h) t) ls
  | .thunk _ (.app (.app (.app (.const ``List.cons [_]) _) h) t) ls =>
    k (.ctor ``List.cons [close h ls, close t ls])
  | _ => .force xs k

@[inline] def baseInstance (base : Name) : Closure → Bool
  | .mk (.const n []) _ | .thunk _ (.const n []) _ => base == n
  | _ => false

end Lean.Kernel.Nbe.Machine
