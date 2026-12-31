/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ListItem
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecHead
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.Core.HistoryChainSource
import all Lean.Kernel.VM.Core.Jump

/-! A recursive hypothesis is a closure. A request encodes the number
of second projections and whether to read the result or just expose
the pair. Neither operation evaluates the steps it skips. -/

namespace Lean.Kernel.VM.Core.History
open Lean Refinement Derive
open Soundness (Closed)

namespace Below

def resume (Γ : List Slot) (again major depth : Nat) :=
  Code.jump again #[(Γ.length,major),(Γ.length+1,depth)]

def inspectOrSkip (Γ : List Slot) (k : Kind) (again : Nat) (stop : Code) :=
  Code.cases ``Nat (.var (Γ.length+2)) #[``Nat.zero,``Nat.succ]
    #[.cases k.ind (.var Γ.length) k.names #[.lit (.natVal 0),.lit (.natVal 0)],
      .cases k.ind (.var Γ.length) k.names #[stop, resume Γ again (Γ.length+3+k.index) (Γ.length+3)]]

def body (Γ : List Slot) (k : Kind) (head again : Nat) (stop : Code) :=
  Code.cases ``Nat (.var (Γ.length+1)) #[``Nat.zero,``Nat.succ]
    #[.jump head #[], inspectOrSkip Γ k again stop]

def child (Γ : List Slot) (offset again : Nat) :=
  Code.lam 1 (resume Γ again (Γ.length+offset) (Γ.length+1+offset))

structure Link (env : Decls) (p : Program) (Γ : List Slot) (k : Kind) (head again : Nat) (stop : Code) : Prop where
  bound : again < p.decls.size
  op : p.decls[again]!.op = .body (body Γ k head again stop)
  arity : p.decls[again]!.arity = Γ.length+2
  blocked : Unavailable p stop
  pair : ∃ info, env.find? ``PProd.mk = some (.ctorInfo info) ∧ info.induct = ``PProd

variable {env : Decls} {p : Program} {Γ : List Slot} {xs : Array Value}
  {k : Kind} {head again i d : Nat} {s : Store} {code stop : Code} {out : MethodResult}
  {t : Spec.Term} {v z : Value}

theorem slide (xs tail : Array Value) (x y v w : Value) :
    ((((xs.push x).push y ++ tail).set! xs.size v).set! (xs.size+1) w).shrink (xs.size+2)
      = (xs.push v).push w := by
  apply Array.toList_inj.mp
  simp only [Array.toList_shrink, Array.toList_set!, Array.toList_append,
    Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
  rw [List.set_append_right _ _ (by simp),List.set_append_right _ _ (by simp)]
  rw [← Array.length_toList (xs := xs), List.take_length_add_append]
  simp

def Ready (env : Decls) (p : Program) (xs : Array Value) (x : Value)
    (out : MethodResult) (code : Code) (t : Spec.Term) : Prop :=
  ∀ (q : HistoryQuery) i d (s : Store), Produced p s.constants s.memo →
    Realizes (Remember p ((q.result out).rep (contextAt env p) p)) s
      (eval p d ((xs.push x).push (.nat (q.index i))) code) (q.source (contextAt env p) i t)

theorem next {q : HistoryQuery} {ys tail : Array Value} {x y : Value} {a b : Nat}
    (size : xs.size = Γ.length) (link : Link env p Γ k head again stop)
    (shape : ys = (xs.push x).push y ++ tail) (deep : xs.size < b)
    (atMajor : ys[a]! = z) (atIndex : ys[b]! = .nat (q.index i))
    (prev : Ready env p xs z out (body Γ k head again stop) t)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((q.result out).rep (contextAt env p) p)) s
      (eval p d ys (resume Γ again a b)) (q.source (contextAt env p) i t) := by
  cases d with
  | zero => rw [resume,eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine jumpAt (ys := (xs.push z).push (.nat (q.index i))) link.bound link.op link.arity ?_ ?_
    · simp only [moveSlots, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
        pure_bind, Id.run_pure,atMajor,← size]
      rw [Array.getElem!_set!_ne _ _ _ _ (Nat.ne_of_lt deep),atIndex,shape]
      exact slide ..
    exact prev q i d _ (by rwa [countCall_constants,countCall_memo])

theorem shorter {tail : Array Value} (xs : Array Value) (x : Value) :
    (xs.push x ++ tail).shrink (xs.size+1) = xs.push x := by
  apply Array.toList_inj.mp
  simp only [Array.toList_shrink, Array.toList_append, Array.toList_push, List.append_assoc]
  rw [← Array.length_toList (xs := xs), List.take_length_add_append]
  simp

def Present (env : Decls) (p : Program) (k : Kind) (v : Value) (t : Spec.Term) :=
  (∃ (row : Row) (fs : Array Value), Shape p k.ind k.names v row fs ∧
    k.names[row.tag]? = some row.name ∧ row.tag < 2 ∧ HistoryPair (contextAt env p) t) ∨ ∃ why, v = .stuck why

def Step (env : Decls) (p : Program) (xs : Array Value) (v : Value)
    (out : MethodResult) (Γ : List Slot) (k : Kind) (again : Nat) (stop : Code) (t : Spec.Term) :=
  ∀ (q : HistoryQuery) i d (s : Store), Produced p s.constants s.memo →
    let n := q.index i
    Selected env p k.ind k.names #[stop, resume Γ again (Γ.length+3+k.index) (Γ.length+3)]
      (q.result out) d ((((xs.push v).push (.nat (n+2))).push (.nat (n+1))).push (.nat n))
      v s (q.source (contextAt env p) (i+1) t)

theorem nextIndex (q : HistoryQuery) (i : Nat) : q.index (i+1) = q.index i + 2 := by
  cases q <;> simp [HistoryQuery.index] <;> omega

theorem inspect {ys : Array Value} (view : HasFields p) (known : Present env p k v t)
    (idx : ys[Γ.length]! = v) (concrete : ∀ i, v ≠ .thunk i) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ScalarType.nat.rep (contextAt env p))) s
      (eval p d ys (.cases k.ind (.var Γ.length) k.names #[.lit (.natVal 0),.lit (.natVal 0)]))
      (checkedPair (contextAt env p) t) := by
  refine Accumulator.dispatchSlot (Γ := Γ) view idx concrete valid ?_
  intro n u live
  rcases known with ⟨row,fs,shape,found,tag,pair⟩ | why
  · refine .inl ⟨row,fs,shape,found,?_⟩
    have eq : #[Code.lit (.natVal 0),.lit (.natVal 0)][row.tag]! = .lit (.natVal 0) := by
      rcases (show row.tag = 0 ∨ row.tag = 1 by omega) with h | h <;> rw [h] <;> rfl
    rw [eq]
    simp only [checkedPair,ite_eq_left pair]
    cases n with
    | zero => rw [eval.eq_def]; exact fun ok => False.elim (ok rfl)
    | succ n =>
      rw [eval.eq_def]
      apply Realizes.tick
      exact fun _ => ⟨.inl ⟨0,rfl,by decide,1,rfl⟩,live⟩
  · exact .inr why

theorem ready (size : xs.size = Γ.length) (view : HasFields p)
    (entry : Loop.Link p head Γ code)
    (direct : Tree.Ready env p xs v out code (.proj ``PProd 0 t))
    (concrete : ∀ i, v ≠ .thunk i) (known : Present env p k v t)
    (step : Step env p xs v out Γ k again stop t) :
    Ready env p xs v out (body Γ k head again stop) t := by
  intro q i depth s valid
  have pos : ((xs.push v).push (.nat (q.index i)))[Γ.length+1]! = .nat (q.index i) := by
    rw [← size,getElem!_def,← Array.size_push (xs := xs) (v := v),Array.getElem?_push_size]
  refine Accumulator.dispatchMethod (Γ := .ignored :: Γ) (result := q.result out)
    view pos (by intro j h; cases h) valid ?_
  intro d u valid
  have branch (n : Nat) (eq : q.index i = n+1) :
      Selected env p ``Nat #[``Nat.zero,``Nat.succ]
        #[.jump head #[],inspectOrSkip Γ k again stop] (q.result out) d
        ((xs.push v).push (.nat (q.index i))) (.nat (q.index i)) u (q.source (contextAt env p) i t) := by
    rw [eq]
    refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat n],.nat rfl (by rw [view];rfl)
      (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
    rw [← Array.push_eq_append,show (q.result out).slot.rep (contextAt env p) p =
        (q.result out).rep (contextAt env p) p by cases q.result out <;> rfl]
    have atN : (((xs.push v).push (.nat (n+1))).push (.nat n))[Γ.length+2]! = .nat n := by
      rw [← size,getElem!_def,← show ((xs.push v).push (.nat (n+1))).size = xs.size+2 by simp,
        Array.getElem?_push_size]
    refine Accumulator.dispatchMethod (Γ := .ignored :: .ignored :: Γ) (result := q.result out)
      view atN (by intro i h; cases h) valid ?_
    intro d' u' valid'
    cases i with
    | zero =>
      cases q with
      | read => cases eq
      | inspect =>
        have en : n = 0 := by simp [HistoryQuery.index] at eq; omega
        subst n
        refine .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],.nat rfl (by rw [view];rfl)
          (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
        rw [Array.append_empty]
        refine inspect (Γ := Γ) view known ?_ concrete valid'
        rw [← size,getElem!_def,Array.getElem?_push_lt (by simp; omega),
          Array.getElem_push_lt (by simp),Array.getElem_push_eq]
    | succ j =>
      have en : n = q.index j + 1 := by rw [nextIndex] at eq; omega
      subst n
      refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat (q.index j)],.nat rfl (by rw [view];rfl)
        (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
      rw [← Array.push_eq_append,show (q.result out).slot.rep (contextAt env p) p =
        (q.result out).rep (contextAt env p) p by cases q.result out <;> rfl]
      refine Accumulator.dispatchMethod (Γ := Γ) (v := v) (result := q.result out) view ?_ concrete valid' (step q j)
      rw [← size,getElem!_def,Array.getElem?_push_lt (by simp; omega),Array.getElem_push_lt (by simp; omega),
        Array.getElem_push_lt (by simp),Array.getElem_push_eq]
  cases i with
  | succ j => exact branch (q.index j + 1) (nextIndex q j)
  | zero =>
    cases q with
    | inspect => exact branch 0 rfl
    | read =>
      refine .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],.nat rfl (by rw [view];rfl) (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
      rw [Array.append_empty,show (HistoryQuery.read.result out).slot.rep (contextAt env p) p =
          out.rep (contextAt env p) p by cases out <;> rfl]
      cases d with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ d =>
        refine jumpAt (ys := xs.push v) entry.bound entry.op entry.arity ?_ ?_
        · rw [← size]
          exact shorter (tail := #[.nat 0]) xs v
        exact direct _ _ (by rwa [countCall_constants,countCall_memo])

theorem follow {fields : Array Value} {a b : Spec.Term} {row : Row}
    (size : xs.size = Γ.length) (link : Link env p Γ k head again stop)
    (pair : Chain.PairFields (context env) t a b)
    (shape : Shape p k.ind k.names v row fields)
    (tag : row.tag = 1) (found : k.names[row.tag]? = some row.name)
    (pos : fields[k.index-1]? = some z)
    (prev : Ready env p xs z out (body Γ k head again stop) b) :
    Present env p k v t ∧ Step env p xs v out Γ k again stop t := by
  refine ⟨.inl ⟨row,fields,shape,found,by omega,_,_,pair.first,pair.second,pair.ret⟩,?_⟩
  intro q i depth s valid
  let j := q.index i
  refine .inl ⟨row,fields,shape,found,?_⟩
  rw [tag,show (q.result out).slot.rep (contextAt env p) p = (q.result out).rep (contextAt env p) p by
    cases q.result out <;> rfl]
  obtain ⟨ctor,lookup,parent⟩ := link.pair
  have red : Reduces (contextAt env p) (.proj ``PProd 1 t) b :=
    .proj pair.ret lookup parent rfl
  refine Realizes.expand ?_ (red.historyQuery q i)
  refine next (q := q) (i := i) (z := z) (x := v) (y := .nat (j+2)) size link
    (tail := #[.nat (j+1)] ++ #[.nat j] ++ fields) ?_ (by omega) ?_ ?_ prev valid
  · rw [Array.push_eq_append (as := ((xs.push v).push _).push _),Array.push_eq_append (as := (xs.push v).push _)]
    simp only [Array.append_assoc]
    rfl
  · have eq : Γ.length+3+k.index =
        (((xs.push v).push (.nat (j+2)) |>.push (.nat (j+1))).push (.nat j)).size + (k.index-1) := by
      cases k <;> simp [Kind.index,size]
    rw [eq,getElem!_def,Array.getElem?_append_right (by simp only [Array.size_push]; omega)]
    simp [pos]
  · rw [← size,getElem!_def,Array.getElem?_append_left (by simp),
        ← show (((xs.push v).push (.nat (j+2))).push (.nat (j+1))).size = xs.size+3 by simp,
        Array.getElem?_push_size]

theorem access {fields : Array Value} {offset : Nat}
    (size : xs.size = Γ.length) (link : Link env p Γ k head again stop)
    (positive : 0 < offset) (len : fields.size = offset) (pos : fields[offset-1]? = some z)
    (prev : Ready env p xs z out (body Γ k head again stop) t) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((Slot.below out 0).rep (contextAt env p) p)) s
      (eval p d (xs.push v ++ fields) (child Γ offset again)) t := by
  cases d with
  | zero => rw [child,eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [child,eval.eq_def]
    apply Realizes.tick
    intro live
    refine ⟨?_,valid⟩
    · intro q i d u valid
      rw [Nat.zero_add]
      refine Realizes.applySaturated (xs := #[.nat (q.index i)]) (by simp) ?_
      intro d
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w,ws,eq⟩ : ∃ w ws, fields = #[w] ++ ws := by
        cases he : fields.toList with
        | nil =>
          have := Array.toList_eq_nil_iff.mp he
          subst fields
          simp at len
          omega
        | cons a as => exact ⟨a,as.toArray,Array.toList_inj.mp (by simp [he])⟩
      refine next (q := q) (i := i) (z := z) size link (tail := ws ++ #[.nat (q.index i)]) (x := v) (y := w)
        ?_ (by omega) ?_ ?_ prev valid
      · rw [eq,Array.push_eq_append (as := xs.push v)]
        simp only [Array.append_assoc]
      · rw [← size,getElem!_def,Array.getElem?_append_left (by simp [len]),
          Array.getElem?_append_right (by simp; omega)]
        simp [show xs.size+offset-(xs.size+1) = offset-1 by omega,pos]
      · rw [← size,getElem!_def,Array.getElem?_append_right (by simp [len])]
        simp [len]

def Complete (env : Decls) (p : Program) (xs : Array Value) (x : Value)
    (out : MethodResult) (code : Code) (t h : Spec.Term)
    (k : Kind) (Γ : List Slot) (head : Nat) (go : Pattern) : Prop :=
  Tree.Ready env p xs x out code t ∧
  (t = .proj ``PProd 0 h → ∀ {again stop}, Link env p Γ k head again stop →
    Chain.Equations (context env) go k.scheme →
    Ready env p xs x out (body Γ k head again stop) h)

variable {h : Spec.Term} {go : Pattern}

theorem complete (size : xs.size = Γ.length) (view : HasFields p)
    (entry : Loop.Link p head Γ code) (concrete : ∀ i, v ≠ .thunk i)
    (step : ∀ {again stop}, Link env p Γ k head again stop →
      Chain.Equations (context env) go k.scheme → Present env p k v h ∧ Step env p xs v out Γ k again stop h)
    (direct : Tree.Ready env p xs v out code t) :
    Complete env p xs v out code t h k Γ head go := by
  refine ⟨direct,?_⟩
  intro eq i z l laws
  subst t
  exact ready size view entry direct concrete (step l laws).1 (step l laws).2

theorem last {row : Row} (size : xs.size = Γ.length) (view : HasFields p)
    (entry : Loop.Link p head Γ code) (concrete : ∀ i, v ≠ .thunk i)
    (shape : Shape p k.ind k.names v row #[])
    (tag : row.tag = 0) (found : k.names[row.tag]? = some row.name)
    (pair : Chain.Equations (context env) go k.scheme → HistoryPair (contextAt env p) h)
    (direct : Tree.Ready env p xs v out code t) :
    Complete env p xs v out code t h k Γ head go := by
  refine complete size view entry concrete ?_ direct
  intro again stop link laws
  refine ⟨.inl ⟨row,#[],shape,found,by omega,pair laws⟩,?_⟩
  intro q i d s ok
  let n := q.index i
  refine .inl ⟨row,#[],shape,found,?_⟩
  rw [tag]
  intro live
  have r := link.blocked (contextAt env p) .bottom _ .stuck _ _ ok live
  have st : ∃ why, (eval p d ((((xs.push v).push (.nat (n+2))).push (.nat (n+1))).push (.nat n) ++ #[]) stop s).1 = .stuck why := r.1
  obtain ⟨why,w⟩ := st
  refine ⟨?_,r.2⟩
  have blocked (r : Value × Store) (eq : r.1 = .stuck why) :
      ((q.result out).slot.rep (contextAt env p) p).holds r (q.source (contextAt env p) (i+1) h) := by
    rw [show (q.result out).slot.rep (contextAt env p) p = (q.result out).rep (contextAt env p) p by cases q.result out <;> rfl]
    cases r
    simp only at eq
    subst_vars
    exact Callback.blocked ..
  exact blocked _ w

end Below

def shareAt (id : Nat) (share : Bool) (x : Code) :=
  if share then Code.memo id x else x

def body (k : Kind) (Γ : List Slot) (id again : Nat) (share : Bool) (x y : Code) :=
  shareAt id share (.cases k.ind (.var Γ.length) k.names #[x,.letE (Below.child Γ k.index again) y])

def Supported (env : Decls) (p : Program) (Γ : List Slot) (k : Kind) (id : Nat)
    (go : Pattern) (again : Nat) : Prop :=
  ∃ stop, Below.Link env p Γ k id again stop ∧ Chain.Equations (context env) go k.scheme

structure Lookup (env : Decls) (Γ : List Slot) (k : Kind)
    (go : Pattern) (ds : DeclBuffer env) where
  table : DeclBuffer env
  index : Nat
  grows : Extends ds table
  valid : ∀ p : Program, Extends table (linked p) →
    Supported env p Γ k table.size go index

def lookup (Γ : List Slot) (k : Kind) (go : Pattern) (ds : DeclBuffer env) :
    Option (Lookup env Γ k go ds) := do
  let ⟨laws⟩ ← Chain.equations (context env) go k.scheme
  match h : env.find? ``PProd.mk with
  | some (.ctorInfo info) =>
    if eq : info.induct = ``PProd then
      let r := ds.intern (.unknown ``PProd) ⟨``PProd,0,0,0,.unknown,false⟩ rfl
      let i := r.table.size
      let seek := Below.body Γ k (i+1) i (.call r.id #[])
      let helper : Decl := ⟨.anonymous,Γ.length+2,0,0,.body seek,false⟩
      return ⟨r.table.push helper,i,r.grows.trans (.push _),fun p keep => by
        obtain ⟨lt,atIndex⟩ := keep.last
        obtain ⟨ub,atUnknown⟩ := r.atIndex ((Extends.push helper).trans keep)
        exact ⟨.call r.id #[],⟨lt,by rw [atIndex]; rfl,by rw [atIndex],
          Unavailable.unknown ⟨ub,by rw [atUnknown]⟩ (by rw [atUnknown]),info,h,eq⟩,laws⟩⟩
    else none
  | _ => none

variable {env : Decls} {p : Program} {Γ : List Slot} {xs : Array Value}
  {ρ : Locals} {k : Kind} {go : Pattern} {m f a b step : Expr} {out : ScalarType}
  {id d : Nat} {s : Store} {x y : Code} {t u : Spec.Term}

theorem shareReady {v : Value} {share : Bool}
    (entry : Loop.Link p id Γ (shareAt id share x))
    (direct : Tree.Ready env p xs v (.data out) x t) :
    Tree.Ready env p xs v (.data out) (shareAt id share x) t := by
  cases share with
  | false => exact direct
  | true =>
    intro d u valid
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d =>
      exact Realizes.memo (P := out.rep (contextAt env p)) valid ⟨entry.bound,entry.op⟩
        direct out.independent

theorem nextArm {v tl : Value} {code : Code} {fields : Array Value} {σ : Locals}
    {again : Nat}
    (limit : EnoughBytes (contextAt env p)) (slots : Slots (contextAt env p) p Γ xs ρ)
    (frame : Slots (contextAt env p) p (k.args Γ) (xs.push v ++ fields) σ)
    (pos : fields[k.index-1]? = some tl)
    (obs : Observes (context env) t (σ.read b))
    (red : ∀ σ : Locals, Reduces (context env) (σ.read b) ((σ.bind (.bvar k.index)).read step))
    (rhs : NatCode (contextAt env p) p (Slot.below (.data out) 0 :: k.args Γ) y step out)
    (child : Below.Complete env p xs tl (.data out) code (σ.read (previous k.index))
      (σ.subst k.index) k Γ id go)
    (can : Supported env p Γ k id go again)
    (len : fields.size = k.index)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (out.rep (contextAt env p))) s
      (eval p d (xs.push v ++ fields) (.letE (Below.child Γ k.index again) y)) t := by
  refine observe (c := contextAt env p) obs (Realizes.expand ?_ (red σ))
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE]
    apply Realizes.tick
    have result : Realizes (Remember p ((Slot.below (.data out) 0).rep (contextAt env p) p)) (debit s)
        (eval p d (xs.push v ++ fields) (Below.child Γ k.index again)) (σ.subst k.index) := by
      obtain ⟨stop,seek,laws⟩ := can
      exact Below.access slots.size seek (by cases k <;> simp [Kind.index]) len pos (child.2 rfl seek laws) valid
    refine Realizes.bind result (fun _ => NoRefuel.eval _ _ _ _) ?_
    intro z u rel
    exact rhs.sound limit (frame.pushParameter (s := u) (slot := Slot.below (.data out) 0)
      (σ.read_closed _) rfl rel.1) d u rel.2


end Lean.Kernel.VM.Core.History
