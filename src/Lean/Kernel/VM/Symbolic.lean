/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import Lean.Kernel.VM.Imports
import Init.Data.Option.Lemmas
import all Lean.Kernel.VM.Spec

/-!
Symbolic weak-head reduction for checking recursive shortcuts. A hole stands for
an arbitrary closed term. Each assumption records the head constructor
and fields of a scrutinee. In particular the computation cannot replace occurrences
of the scrutinee in the residual syntax by the constructor.
-/

namespace Lean.Kernel.VM.Derive

local instance : DecidableEq Literal := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

inductive Pattern where
  | hole (i : Nat)
  | var (i : Nat)
  | app (f x : Pattern)
  | lam (body : Pattern)
  | letE (value body : Pattern)
  | pi (dependent : Bool) (dom body : Pattern)
  | const (name : Name) (arity : Nat)
  | lit (v : Literal)
  | proj (s : Name) (i : Nat) (e : Pattern)
  | byteList (b : ByteArray) (i : Nat)
  | stuck
  deriving DecidableEq, Inhabited

def quoteTerm : Spec.Term → Pattern
  | .var i => .var i
  | .app f x => .app (quoteTerm f) (quoteTerm x)
  | .lam b => .lam (quoteTerm b)
  | .letE a b => .letE (quoteTerm a) (quoteTerm b)
  | .pi dep a b => .pi dep (quoteTerm a) (quoteTerm b)
  | .const n k => .const n k
  | .lit v => .lit v
  | .proj s i e => .proj s i (quoteTerm e)
  | .byteList b i => .byteList b i
  | .stuck => .stuck

def Pattern.subst (x : Pattern) (d : Nat) : Pattern → Pattern
  | .var i => if i == d then x else .var i
  | .app f a => .app (Pattern.subst x d f) (Pattern.subst x d a)
  | .lam b => .lam (Pattern.subst x (d+1) b)
  | .letE a b => .letE (Pattern.subst x d a) (Pattern.subst x (d+1) b)
  | .pi dep a b => .pi dep (Pattern.subst x d a) (Pattern.subst x (d+1) b)
  | .proj s i e => .proj s i (Pattern.subst x d e)
  | e => e

def Pattern.replace (f : Nat → Pattern) : Pattern → Pattern
  | .hole i => f i
  | .app g a => .app (g.replace f) (a.replace f)
  | .lam b => .lam (b.replace f)
  | .letE a b => .letE (a.replace f) (b.replace f)
  | .pi dep a b => .pi dep (a.replace f) (b.replace f)
  | .proj s i e => .proj s i (e.replace f)
  | e => e

inductive Head where
  | successor
  | apply (name : Name) (arity : Nat) (args : List Pattern)
  | op (name : Name) (args : List Pattern)
  | test (name : Name) (args : List Pattern)
  | binary (op : Name)
  | num (n : Nat)
  | inc (t : Pattern)
  | jump (t : Pattern)
  | call (i : Nat) (args : List Pattern)
  | ctor (name : Name) (fields : List Pattern)
  deriving DecidableEq

structure Assumption where
  head : Head
  name : Name
  fields : List Pattern
  deriving DecidableEq

abbrev Case := List Assumption

def expose (c : Case) (h : Head) : Option (Name × List Pattern) :=
  match h with
  | .ctor n fs => some (n, fs)
  | _ => (c.find? (fun a => decide (h = a.head))).map fun a => (a.name, a.fields)

-- Count occurrences, including shared subterms, before unfolding or substituting.
def measure (e : @& Expr) (n : UInt32) : UInt32 :=
  if n == 0 then 0 else
  match e with
  | .app f x | .letE _ _ f x _ | .forallE _ f x _ => measure x (measure f (n-1))
  | .lam _ _ b _ | .proj _ _ b | .mdata _ b => measure b (n-1)
  | _ => n - 1

def fits (n : UInt32) (es : List Expr) : Bool := es.foldl (fun m e => measure e m) (n+1) != 0

def Pattern.measure (p : @& Pattern) (n : UInt32) : UInt32 :=
  if n == 0 then 0 else
  match p with
  | .app f x | .letE f x | .pi _ f x => x.measure (f.measure (n-1))
  | .lam b | .proj _ _ b => b.measure (n-1)
  | _ => n - 1

def Pattern.fits (n : UInt32) (ps : List Pattern) : Bool := ps.foldl (fun m p => p.measure m) (n+1) != 0

def Pattern.bounded (d : Nat) : Pattern → Bool
  | .var i => i < d
  | .app f x => f.bounded d && x.bounded d
  | .lam b => b.bounded (d+1)
  | .letE a b | .pi _ a b => a.bounded d && b.bounded (d+1)
  | .proj _ _ b => b.bounded d
  | _ => true

-- Read the expression and instantiate free variables in a single traversal.
def quoteExpr (free : Nat → Pattern) (d : Nat) : Expr → Pattern
  | .bvar i => if i < d then .var i else free (i - d)
  | .app f x => .app (quoteExpr free d f) (quoteExpr free d x)
  | .lam _ _ b _ => .lam (quoteExpr free (d+1) b)
  | .forallE _ a b _ => .pi (b.hasLooseBVar 0) (quoteExpr free d a) (quoteExpr free (d+1) b)
  | .letE _ _ x b _ => .letE (quoteExpr free d x) (quoteExpr free (d+1) b)
  | .const n us => .const n us.length
  | .lit v => .lit v
  | .proj s i e => .proj s i (quoteExpr free d e)
  | .mdata _ e => quoteExpr free d e
  | _ => .stuck

def raw (xs : List Pattern) (d : Nat) : Expr → Pattern :=
  quoteExpr (fun i => (xs[i]?).getD .stuck) d

/-- The symbolic reducer reserves holes 4 and 5 for binary operations.
Slots 6 and above represent free variables in the operator expression. -/
def operator (d : Nat) : Expr → Pattern :=
  quoteExpr (fun i => .hole (i + 6)) d

-- Earlier arguments have to be closed under all subsequent substitutions.
def batch (xs : List Pattern) (e : Expr) (args : List Pattern) : Pattern × List Pattern :=
  match e, args with
  | .lam _ _ b _, x::ys =>
    if !b.isLambda || ys.isEmpty then (raw (x::xs) 0 b,ys) else
    if Pattern.fits 2048 [x] && x.bounded 0 then batch (x::xs) b ys else (raw xs 0 e,args)
  | _, _ => (raw xs 0 e,args)

-- Keep projections of neutral inputs and recursive results as residual syntax.
def suspended : Pattern → Bool
  | .app (.app (.const ``Int.instDecidableEq 0) (.hole _)) (.hole _) => true
  | .hole _ | .app _ (.hole 6) | .app _ (.hole 7) | .app (.hole _) (.hole _) => true
  | _ => false

-- Stop at a recursive call on a symbolic child, retaining any surrounding
-- projections through the recursor's tuple of earlier results.
def child : Pattern → Bool
  | .app _ (.hole 6) | .app _ (.hole 7) => true
  | _ => false

def splitArgs : List Pattern → Bool
  | [.app (.app (.const ``List.length 1) _) (.hole 4), _, _] => true
  | _ => false

def foldCond : List Pattern → Bool
  | [_,_,.app (.app (.hole 1) (.app (.hole _) _)) _,_,_] => true
  | _ => false

def literalCall : Pattern → Bool
  | .app (.app (.app (.app (.const ``BEq.beq 1) _) _) (.app _ (.lit _))) _ => true
  | .app (.const _ 0) (.app (.const _ 0) (.lit (.natVal _))) => true
  | _ => false

def foldOp (limit : Nat) (ground : Bool) (name : Name) (k : Nat) :
    Option (Nat → Nat → Option Spec.Value) :=
  if !ground || k != 0 then none else
  match name with
  | ``Nat.beq => some fun a b => Spec.bool (a == b)
  | ``Nat.ble => some fun a b => Spec.bool (a ≤ b)
  | ``Nat.mod => some fun a b => Spec.numeral limit (a % b)
  | ``Nat.land => some fun a b => Spec.numeral limit (a &&& b)
  | ``Nat.pow => some fun a b =>
    if b > 0xffffffff || (a > 1 && Spec.numBytes a * b > limit) then none else Spec.numeral limit (a ^ b)
  | _ => none

def groundHead : Spec.Value → Option Head
  | .nat n => some (.num n)
  | .ctor c [] => some (.ctor c [])
  | _ => none

structure Budget where
  left : Nat
  reads : List Name

-- The second counter limits total work across recursive calls on the major premise.
def reduceWith (logic : Bool) (env : Decls) (maxBytes : Nat) (c : Case) (ground : Bool) :
    Nat → Budget → Pattern → List Pattern → Option (Head × Budget)
  | 0, _, _, _ | _, ⟨0,_⟩, _, _ => none
  | _+1, ⟨left+1, reads⟩, .hole i, args => some (.call i args, ⟨left,reads⟩)
  | n+1, ⟨left+1, reads⟩, .app f x, args => reduceWith logic env maxBytes c ground n ⟨left,reads⟩ f (x :: args)
  | n+1, ⟨left+1, reads⟩, .lam b, x::args
  | n+1, ⟨left+1, reads⟩, .letE x b, args => do
    guard (Pattern.fits 2048 [b])
    reduceWith logic env maxBytes c ground n ⟨left,reads⟩ (Pattern.subst x 0 b) args
  | _+1, ⟨left+1, reads⟩, .lit (.natVal n), [] => some (.num n, ⟨left,reads⟩)
  | n+1, ⟨left+1, reads⟩, .proj s i e, args =>
    if suspended e then some (.jump (args.foldl .app (.proj s i e)), ⟨left,reads⟩) else do
      let (head, ⟨left,reads⟩) ← reduceWith logic env maxBytes c ground n ⟨left,reads⟩ e []
      match head with
      | .test op xs => return (.test op xs, ⟨left,reads⟩)
      | .jump p => return (.jump (args.foldl .app (.proj s i p)), ⟨left,reads⟩)
      | .ctor name fs =>
        let .ctorInfo info ← env.find? name | none
        let reads := name :: reads
        guard (info.induct == s)
        let x ← fs[i]?
        if child x then return (.jump (args.foldl .app x), ⟨left,reads⟩)
        reduceWith logic env maxBytes c ground n ⟨left,reads⟩ x args
      | _ => none
  | n+1, ⟨left+1, reads⟩, .const name k, args =>
    if ground && name == ``Nat.succ && k == 0 then do
      let [x] := args | none
      let (.num a,u) ← reduceWith logic env maxBytes c ground n ⟨left,reads⟩ x [] | none
      guard (a < 2^64 && Spec.numBytes (a+1) ≤ maxBytes)
      return (.num (a+1),u)
    else if let some op := foldOp maxBytes ground name k then do
      let [x,y] := args | none
      let (.num a,u) ← reduceWith logic env maxBytes c ground n ⟨left,reads⟩ x [] | none
      let (.num b,u) ← reduceWith logic env maxBytes c ground n u y [] | none
      guard (a < 2^64 && b < 2^64 && (name != ``Nat.pow || b ≤ 64))
      let h ← groundHead (← op a b)
      return (h,u)
    else if name == ``Nat.succ && k == 0 && decide (args = [.hole 7]) then some (.successor, ⟨left,reads⟩)
    else if name == ``Nat.zero && k == 0 && args.isEmpty then some (.num 0, ⟨left,reads⟩)
    else if name == ``Nat.rec && decide (args[3]? = some (.hole 7)) then
      some (.jump (args.foldl .app (.const name k)), ⟨left,reads⟩)
    else if (logic && (name == ``Bool.or || name == ``Bool.and)) ||
        (!ground && name == ``ByteArray.Internal.parseFirstByte) || splitArgs args ||
        (name == ``List.append && decide (args[1]? = some (.hole 5) ∨ args[1]? = some (.hole 0))) ||
        (name == ``Ord.compare && decide (args[1]? = some (.hole 4))) ||
        (name == ``BEq.beq && decide (args[1]? = some (.hole 1))) ||
        (name == ``ite && foldCond args) ||
        name == ``Eq.rec ||
        (name == ``List.compareLex && decide (args[2]? = some (.hole 0))) ||
        (name == ``List.beq && decide (args[2]? = some (.hole 10))) ||
        (name == ``List.foldl && decide (args[4]? ≠ some (.hole 4))) then
      some (.apply name k args, ⟨left,reads⟩)
    else if k == 0 && decide (args = [.hole 4, .hole 5]) then some (.binary name, ⟨left,reads⟩)
    else if name == ``Nat.add && k == 0 then do
      let [x,y] := args | none
      let (rhs, ⟨left,reads⟩) ← reduceWith logic env maxBytes c ground n ⟨left,reads⟩ y []
      match rhs with
      | .num 1 => return (.inc x, ⟨left,reads⟩)
      | _ => return (.op name args, ⟨left,reads⟩)
    else if k == 0 && (name == ``Nat.succ || name == ``Nat.ble || name == ``Nat.beq ||
        name == ``Nat.div || name == ``Nat.mul || name == ``Nat.sub ||
        name == ``Nat.pow || name == ``Nat.shiftRight || name == ``Nat.mod) then some (.op name args, ⟨left,reads⟩)
    else do
      guard (Spec.primitive? env maxBytes name k).isNone
      let reads := name :: reads
      let info ← env.find? name
      guard (info.levelParams.length == k)
      match info with
      | .defnInfo d =>
        guard (d.safety == .safe)
        guard (fits 1536 [d.value])
        let (p, ys) := batch [] d.value args
        reduceWith logic env maxBytes c ground n ⟨left,reads⟩ p ys
      | .ctorInfo info =>
        guard (info.numParams + info.numFields == args.length)
        return (.ctor name (args.drop info.numParams), ⟨left,reads⟩)
      | .recInfo r =>
        let major ← args[r.getMajorIdx]?
        let reads := r.getMajorInduct :: reads
        let .inductInfo ind ← env.find? r.getMajorInduct | none
        let .sort u := ind.type.getForallBody | none
        guard (Spec.canReduceRec r ind u)
        let (head, ⟨left,reads⟩) ← reduceWith logic env maxBytes c ground n ⟨left,reads⟩ major []
        let some (name, fs) := expose c head
          | match head with
            | .op op xs | .test op xs => some (.test op xs, ⟨left,reads⟩)
            | .jump t => some (.test name [t], ⟨left,reads⟩)
            | _ => none
        guard (name != ``String.ofByteArray || (ind.hasEta && ind.name == ``String))
        guard (name != ``ByteArray.mk || (ind.hasEta && ind.name == ``ByteArray))
        let rule ← r.rules.find? (·.ctor == name)
        guard (rule.nfields == fs.length)
        guard (fits 512 [rule.rhs])
        let (p, ys) := batch [] rule.rhs
          (args.take r.getFirstIndexIdx ++ fs ++ args.drop (r.getMajorIdx + 1))
        reduceWith logic env maxBytes c ground n ⟨left,reads⟩ p ys
      | _ => none
  | _, _, _, _ => none

abbrev reduce := reduceWith false

def trace (env : Decls) (limit : Nat) (c : Case) (p : Pattern) : Option (Head × Budget) := do
  let n := if literalCall p then 2048 else 256
  let (h, b) ← reduce env limit c (literalCall p) 256 ⟨n,[]⟩ p []
  match h with
  | .ctor _ fs | .call _ fs | .op _ fs | .test _ fs | .apply _ _ fs => guard (Pattern.fits 2048 fs)
  | .inc t | .jump t => guard (Pattern.fits 2048 [t])
  | .num _ | .successor | .binary _ => pure ()
  return (h,b)

namespace Cache

variable {env env' : Decls} {reads : List Name}

def Agree (env env' : Decls) (reads : List Name) :=
  ∀ n ∈ reads, env.find? n = env'.find? n

abbrev Output := Option (Head × Budget)

def Replay (env env' : Decls) (reads : List Name) (a b : Output) :=
  ∀ h d, a = some (h,d) → Agree env env' d.reads →
    Agree env env' reads ∧ b = some (h,d)

variable {a b : Output}

theorem Replay.done {v : Head} {n : Nat} :
    Replay env env' reads (some (v,⟨n,reads⟩)) (some (v,⟨n,reads⟩)) := by
  intro h d e g
  cases e
  exact ⟨g,rfl⟩

theorem Replay.fail : Replay env env' reads none b :=
  fun _ _ he => nomatch he

theorem Replay.bind {k l : Head × Budget → Output} (hs : Replay env env' reads a b)
    (hk : ∀ hd, Replay env env' hd.2.reads (k hd) (l hd)) :
    Replay env env' reads (a >>= k) (b >>= l) := by
  intro h d e g
  obtain ⟨⟨v,u⟩,ha,he⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨gu,hl⟩ := hk (v,u) h d he g
  obtain ⟨gr,hb⟩ := hs v u ha gu
  exact ⟨gr,Option.bind_eq_some_iff.mpr ⟨_,hb,hl⟩⟩

theorem Replay.fixed {α} {x : Option α} {k l : α → Output}
    (hk : ∀ v, Replay env env' reads (k v) (l v)) :
    Replay env env' reads (x >>= k) (x >>= l) := by
  cases x
  · exact .fail
  · exact hk _

theorem Replay.lookup {n : Name} {k l : ConstantInfo → Output}
    (hk : ∀ v, Replay env env' (n::reads) (k v) (l v)) :
    Replay env env' reads (env.find? n >>= k) (env'.find? n >>= l) := by
  intro h d e g
  obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨gr,hl⟩ := hk v h d he g
  exact ⟨fun x hx => gr x (List.mem_cons_of_mem _ hx),
    Option.bind_eq_some_iff.mpr ⟨_,(gr n (by simp)).symm.trans hv,hl⟩⟩

theorem primitive_eq (hs : Spec.hasEqRec env = Spec.hasEqRec env') (limit : Nat) (n : Name) (k : Nat) :
    (Spec.primitive? env limit n k).isNone = (Spec.primitive? env' limit n k).isNone := by
  unfold Spec.primitive?
  split <;> try rfl
  rw [hs]
  split <;> rfl

theorem reduce_replay (hs : Spec.hasEqRec env = Spec.hasEqRec env') (limit : Nat) (c : Case) (ground : Bool)
    (n : Nat) (b : Budget) (p : Pattern) (ps : List Pattern) :
    Replay env env' b.reads (reduce env limit c ground n b p ps) (reduce env' limit c ground n b p ps) := by
  induction n generalizing b p ps with
  | zero => simp only [reduce, reduceWith]; exact .fail
  | succ n ih =>
    obtain ⟨_|left,reads⟩ := b
    · simp only [reduce, reduceWith]; exact .fail
    cases p <;> try simp only [reduce, reduceWith]
    all_goals first | exact .done | exact .fail | exact ih _ _ _ | skip
    case lam =>
      cases ps <;> simp only [reduceWith]
      · exact .fail
      · apply Replay.fixed; intro; exact ih _ _ _
    case letE => apply Replay.fixed; intro; exact ih _ _ _
    case lit v => cases v <;> cases ps <;> simp only [reduceWith] <;> first | exact .fail | exact .done
    case proj =>
      split
      · exact .done
      apply Replay.bind (ih _ _ _)
      rintro ⟨v,u,rs⟩
      cases v <;> first | exact .fail | exact .done | skip
      apply Replay.lookup
      intro i
      cases i <;> try exact .fail
      apply Replay.fixed
      intro
      apply Replay.fixed
      intro
      split
      · exact .done
      · exact ih _ _ _
    case const =>
      split
      · split
        · apply Replay.bind (ih _ _ _)
          rintro ⟨a,u⟩
          cases a <;> try exact .fail
          apply Replay.fixed; intro; exact .done
        · exact .fail
      split
      · split
        · apply Replay.bind (ih _ _ _)
          rintro ⟨a,u⟩
          cases a <;> try exact .fail
          apply Replay.bind (ih _ _ _)
          rintro ⟨b,v⟩
          cases b <;> try exact .fail
          repeat' first | exact .done | apply Replay.fixed; intro
        · exact .fail
      repeat' first | exact .done | split
      · apply Replay.bind (ih _ _ _)
        rintro ⟨v,u,rs⟩
        split <;> exact .done
      · exact .fail
      · rw [primitive_eq hs]
        apply Replay.fixed
        intro
        apply Replay.lookup
        intro info
        apply Replay.fixed
        intro
        cases info <;> try exact .fail
        case defnInfo =>
          apply Replay.fixed
          intro
          apply Replay.fixed
          intro
          exact ih _ _ _
        case ctorInfo =>
          apply Replay.fixed
          intro
          exact .done
        case recInfo =>
          apply Replay.fixed
          intro
          apply Replay.lookup
          intro ind
          cases ind <;> try exact .fail
          dsimp only
          repeat' first | exact .fail | split
          apply Replay.fixed
          intro
          apply Replay.bind (ih _ _ _)
          rintro ⟨v,u,rs⟩
          split
          · repeat' first | exact ih _ _ _ | apply Replay.fixed; intro
          · cases v <;> first | exact .fail | exact .done

abbrev Imports := ImportedConsts ConstantInfo

def clear (env : Environment) (reads : List Name) : Bool :=
  reads.all (fun n => (env.constants.map₂.find? n).isNone)

theorem agree_of_clear {env env' : Environment} {names : List Name}
    (hb : env.constants.map₁ = env'.constants.map₁)
    (h : clear env names) (h' : clear env' names) : Agree env env' names := by
  intro n hn
  have he := List.all_eq_true.mp h n hn
  have he' := List.all_eq_true.mp h' n hn
  simp only [Option.isNone_iff_eq_none] at he he'
  exact find_eq_of_imports hb he he'

structure Request where
  limit : Nat
  c : Case
  p : Pattern
  deriving DecidableEq

def compute (env : Decls) (r : Request) : Option Head :=
  (trace env r.limit r.c r.p).map Prod.fst

-- An entry may outlive the local declaration map. It must not retain an
-- environment, including through a thunk or a partially applied function.
structure Entry (base : Imports) where
  request : Request
  result : Head
  reads : List Name
  ok : ∀ (env : Environment), env.constants.map₁ = base → clear env reads →
    compute env request = some result

structure Reply (env : Environment) (r : Request) where
  result : Option Head
  insert : Option (Entry env.constants.map₁)
  ok : compute env r = result

def fresh (env : Environment) (r : Request) : Reply env r :=
  match h : trace env r.limit r.c r.p with
  | none => ⟨none,none,by simp [compute,h]⟩
  | some (val,b) =>
    have hv : compute env r = some val := by simp [compute,h]
    let names := ``Quot :: ``Eq.rec :: b.reads
    if empty : clear env names then
      ⟨some val,some ⟨r,val,names,by
        intro env' base free
        have agree := agree_of_clear base.symm empty free
        have he : Spec.hasEqRec env = Spec.hasEqRec env' := by
          unfold Spec.hasEqRec
          rw [agree ``Quot (by simp [names]), agree ``Eq.rec (by simp [names])]
        unfold trace at h
        obtain ⟨⟨v,u⟩,hr,hres⟩ := Option.bind_eq_some_iff.mp h
        have eq : (v,u) = (val,b) := by
          cases v <;> simp [guard,bind,Option.bind] at hres <;> (try split at hres) <;> simp_all
        cases eq
        have step := (reduce_replay he _ _ _ _ _ _ _ _ _ hr
          (fun n hn => agree n (by simp [names,hn]))).2
        unfold compute trace
        dsimp only
        rw [step]
        exact congrArg (Option.map Prod.fst) hres⟩,hv⟩
    else ⟨some val,none,hv⟩

def answer (env : Environment) (r : Request) (hit : Option (Entry env.constants.map₁)) : Reply env r :=
  match hit with
  | some e =>
    if h : e.request = r ∧ clear env e.reads then
      ⟨some e.result,none,h.1 ▸ e.ok env rfl h.2⟩
    else fresh env r
  | none => fresh env r

def byteSampleHash (b : @& ByteArray) : UInt64 := Id.run do
  let n := b.size
  let mut h := mixHash 29 n.toUInt64
  for i in [:min 8 n] do
    h := mixHash h b[i]!.toUInt64
  for i in [max 8 (n - 8):n] do
    h := mixHash h b[i]!.toUInt64
  return h

def fingerprint : Nat → Pattern → UInt64
  | 0, _ => 13
  | n+1, .app f x => mixHash (fingerprint n f) (fingerprint n x)
  | _, .const name arity => mixHash name.hash arity.toUInt64
  | _, .lit (.natVal i) => mixHash 19 i.toUInt64
  | _, .lit (.strVal s) => mixHash 23 s.hash
  | _, .lit (.byteArrayVal b) => byteSampleHash b
  | _, .hole i => mixHash 31 i.toUInt64
  | _, .var i => mixHash 37 i.toUInt64
  | n+1, .proj s i e => mixHash s.hash (mixHash i.toUInt64 (fingerprint n e))
  | n+1, .lam b => mixHash 41 (fingerprint n b)
  | n+1, .letE a b => mixHash 43 (mixHash (fingerprint n a) (fingerprint n b))
  | n+1, .pi dep a b => mixHash (if dep then 47 else 53) (mixHash (fingerprint n a) (fingerprint n b))
  | _, .byteList b i => mixHash 59 (mixHash (byteSampleHash b) i.toUInt64)
  | _, .stuck => 61

def headHash : Head → UInt64
  | .successor => 3
  | .apply name arity args =>
    args.foldl (fun h p => mixHash h (fingerprint 8 p)) (mixHash name.hash arity.toUInt64)
  | .op name args =>
    args.foldl (fun h p => mixHash h (fingerprint 8 p)) (mixHash 5 name.hash)
  | .test name args =>
    args.foldl (fun h p => mixHash h (fingerprint 8 p)) (mixHash 7 name.hash)
  | .binary op => mixHash 11 op.hash
  | .num n => mixHash 13 n.toUInt64
  | .inc t => mixHash 17 (fingerprint 8 t)
  | .jump t => mixHash 19 (fingerprint 8 t)
  | .call i args =>
    args.foldl (fun h p => mixHash h (fingerprint 8 p)) (mixHash 23 i.toUInt64)
  | .ctor name fields =>
    fields.foldl (fun h p => mixHash h (fingerprint 8 p)) (mixHash 29 name.hash)

def assumptionHash (a : Assumption) : UInt64 :=
  a.fields.foldl (fun h p => mixHash h (fingerprint 8 p))
    (mixHash a.name.hash (headHash a.head))

def Request.hash (r : Request) : UInt64 :=
  r.c.foldl (fun h a => mixHash h (assumptionHash a)) (mixHash r.limit.toUInt64 (fingerprint 24 r.p))

-- The callback validates the proposed entry, including every local shadow.
-- Both hits and misses must go through it.
@[extern "lean_kernel_vm_query"]
opaque query (env : @& Environment) (r : @& Request) (base : @& Imports)
    (permanent : Bool) (hash : UInt64)
    (_he : env.constants.map₁ = base) (_hp : env.header.importsPermanent = permanent)
    (k : Option (Entry base) → Reply env r) : {v // compute env r = v} :=
  ⟨(k none).result,(k none).ok⟩

end Cache

def executeQuery (env : Decls) (r : Cache.Request) : {v // Cache.compute env r = v} :=
  match env with
  | .kernel k => Cache.query k r k.constants.map₁ k.header.importsPermanent r.hash rfl rfl (Cache.answer k r)
  | .custom f a b l => ⟨Cache.compute (.custom f a b l) r, rfl⟩

def run (env : Decls) (limit : Nat) (c : Case) (p : Pattern) : Option Head :=
  (executeQuery env ⟨limit,c,p⟩).val

theorem run_eq (env : Decls) (limit : Nat) (c : Case) (p : Pattern) :
    run env limit c p = (trace env limit c p).map Prod.fst :=
  (executeQuery env ⟨limit,c,p⟩).property.symm

end Lean.Kernel.VM.Derive
