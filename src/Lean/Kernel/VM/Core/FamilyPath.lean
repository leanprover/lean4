/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.FamilySource
import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.TreeRun
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Core.Below
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Follow a history projection path in a family of recursive constructors.
Only the terminal child invokes the minor premise. -/

namespace Lean.Kernel.VM.Core.Tree.Wide
open Lean Refinement Derive

def splitPath (atPath next : Nat) (done left right check : Code) :=
  Code.cases ``List (.var atPath) #[``List.nil,``List.cons]
    #[done,.cases ``Nat (.var next) #[``Nat.zero,``Nat.succ]
      #[left,.cases ``Nat (.var (next+2)) #[``Nat.zero,``Nat.succ] #[right,check]]]

-- At a single child the pair contains its result and its history.
def leaf (test : Nat → Code) (dst head again : Nat) (stop : Code) (i pos next : Nat) :=
  splitPath pos next (.jump head #[(dst,i)]) stop
    (.jump again #[(dst,i),(dst+1,next+1)]) (test i)

-- For multiple children the pair contains the leftmost child and the
-- remaining children. A right branch also introduces Nat.succ's field.
def follow (test : Nat → Code) (dst head again : Nat) (stop : Code) (base : Nat) : List Nat → Nat → Nat → Code
  | [], _, _ => stop
  | [i], pos, next => leaf test dst head again stop (base+i) pos next
  | i::j::js, pos, next => splitPath pos next stop
    (leaf test dst head again stop (base+i) (next+1) (next+2))
    (follow test dst head again stop base (j::js) (next+1) (next+3)) (.lit (.natVal 0))

structure Link (env : Decls) (p : Program) (Γ : List Slot) (head again : Nat)
    (code search stop : Code) : Prop where
  entry : Loop.Link p head Γ code
  bound : again < p.decls.size
  op : p.decls[again]!.op = .body search
  arity : p.decls[again]!.arity = Γ.length+2
  blocked : Unavailable p stop
  pair : ∃ info, env.find? ``PProd.mk = some (.ctorInfo info) ∧ info.induct = ``PProd

structure Complete (env : Decls) (p : Program) (xs : Array Value) (out : MethodResult)
    (code search : Code) (test : Nat → Code) (v : Value) (t : Spec.Term) : Prop where
  first : Ready env p xs v out code (.proj ``PProd 0 t)
  check : ∀ {ys : Array Value} {i}, ys[i]! = v → ∀ d (s : Store), Produced p s.constants s.memo →
    Realizes (Remember p (ScalarType.nat.rep (contextAt env p))) s
      (eval p d ys (test i)) (checkedPair (contextAt env p) t)
  rest : ∀ (mode : HistoryQuery) bs d (s : Store), Produced p s.constants s.memo →
    Realizes (Remember p ((mode.result out).rep (contextAt env p) p)) s
      (eval p d ((xs.push v).push (treePath mode bs)) search) (mode.tree (contextAt env p) bs (.proj ``PProd 1 t))

variable {env : Decls} {p : Program} {Γ : List Slot} {xs ys : Array Value}
  {out : MethodResult} {head again i pos next d : Nat} {s : Store} {bs : List Bool}
  {code search stop x y z check : Code} {test : Nat → Code} {mode : HistoryQuery} {t : Spec.Term} {v : Value}

theorem unavailable {code : Code} {d : Nat} (blocked : Unavailable p code)
    (ok : Produced p s.constants s.memo) :
    Realizes (Remember p (out.rep (contextAt env p) p)) s (eval p d xs code) t := by
  intro live
  have r := blocked (contextAt env p) .bottom xs t d s ok live
  generalize eval p d xs code s = pair at r ⊢
  obtain ⟨v,u⟩ := pair
  obtain ⟨⟨why,eq⟩,valid⟩ := r
  change v = .stuck why at eq
  subst v
  exact ⟨Callback.blocked out _ p u why _,valid⟩

def Runs (env : Decls) (p : Program) (out : MethodResult)
    (ys : Array Value) (b : Code) (t : Spec.Term) : Prop :=
  ∀ d (s : Store), Produced p s.constants s.memo →
    Realizes (Remember p (out.rep (contextAt env p) p)) s (eval p d ys b) t

theorem slot {ind : Name} {names : Array Name} {arms : Array Code}
    (view : HasFields p) (index : ys[pos]! = v) (concrete : ∀ i, v ≠ .thunk i)
    (valid : Produced p s.constants s.memo)
    (arm : ∀ i w, Produced p w.constants w.memo → Selected env p ind names arms out i ys v w t) :
    Realizes (Remember p (out.rep (contextAt env p) p)) s
      (eval p d ys (.cases ind (.var pos) names arms)) t := by
  let ctx : List Slot := List.replicate pos (Slot.ignored)
  rw [← show ctx.length = pos by simp [ctx]] at index ⊢
  exact Accumulator.dispatchMethod (Γ := ctx) view index concrete valid arm

theorem checked (pair : HistoryPair (contextAt env p) t) :
    Runs env p (.data .nat) ys (.lit (.natVal 0)) (checkedPair (contextAt env p) t) := by
  intro d s live
  simp only [checkedPair,ite_eq_left pair]
  cases d with
  | zero => rw [eval.eq_def]; exact fun ok => False.elim (ok rfl)
  | succ d =>
    rw [eval.eq_def]
    apply Realizes.tick
    exact fun _ => ⟨.inl ⟨0,rfl,by decide,1,rfl⟩,live⟩

theorem splitAt (view : HasFields p) (val : ys[pos]! = treePath mode bs)
    (len : ys.size = next)
    (done : bs = [] → mode = .read → Runs env p out ys x t)
    (left : ∀ tail, bs = false::tail →
      Runs env p out (ys ++ #[.nat 0,treePath mode tail]) y t)
    (right : ∀ tail, bs = true::tail →
      Runs env p out (ys ++ #[.nat 1,treePath mode tail] ++ #[.nat 0]) z t)
    (inspect : bs = [] → mode = .inspect → ∀ ws, Runs env p out (ys ++ ws) check t) :
    Runs env p out ys (splitPath pos next x y z check) t := by
  intro d s valid
  refine slot view val (by cases bs <;> cases mode <;> simp [treePath]) valid ?_
  intro k u ok
  have one (a b : Value) : (ys ++ #[a,b])[next]! = a := by
    rw [← len,getElem!_def,Array.getElem?_append_right (by omega),Nat.sub_self]; rfl
  have two (a b c : Value) : (ys ++ #[a,b] ++ #[c])[next+2]! = c := by
    rw [← len,getElem!_def,Array.getElem?_append_right (by simp)]
    simp
  cases bs with
  | nil =>
    cases mode with
    | read =>
      refine .inl ⟨⟨``List.nil,0,.nil⟩,#[],.direct rfl,rfl,?_⟩
      rw [Array.append_empty,slotRep]
      exact done rfl rfl _ _ ok
    | inspect =>
      let endPath := treePath .read []
      refine .inl ⟨⟨``List.cons,1,.nil⟩,#[.nat 2,endPath],.direct rfl,rfl,?_⟩
      rw [slotRep]
      refine slot view (one (.nat 2) endPath) (by simp) ok ?_
      intro l w after
      refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat 1],.nat rfl (by rw [view];rfl)
        (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
      rw [slotRep]
      refine slot view (two (.nat 2) endPath (.nat 1)) (by simp) after ?_
      intro l w after
      refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat 0],.nat rfl (by rw [view];rfl)
        (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
      rw [slotRep,Array.append_assoc,Array.append_assoc]
      exact inspect rfl rfl _ _ _ after
  | cons b tail =>
    refine .inl ⟨⟨``List.cons,1,.nil⟩,#[.nat b.toNat,treePath mode tail],.direct rfl,rfl,?_⟩
    rw [slotRep]
    refine slot view (one (.nat b.toNat) (treePath mode tail)) (by simp) ok ?_
    intro l w after
    cases b
    · refine .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],.nat rfl (by rw [view];rfl)
        (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
      rw [Array.append_empty,slotRep]
      exact left tail rfl _ _ after
    · refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat 0],.nat rfl (by rw [view];rfl)
        (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
      rw [slotRep]
      refine slot view (two (.nat 1) (treePath mode tail) (.nat 0)) (by simp) after ?_
      intro l w next
      refine .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],.nat rfl (by rw [view];rfl)
        (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
      rw [Array.append_empty,slotRep]
      exact right tail rfl _ _ next

def Frame (xs ys : Array Value) : Prop := ∃ v tail, ys = xs.push v ++ tail

theorem Frame.more (h : Frame xs ys) (ws : Array Value) : Frame xs (ys ++ ws) := by
  obtain ⟨v,tail,rfl⟩ := h
  exact ⟨v,tail ++ ws,Array.append_assoc ..⟩

theorem readTail {n : Nat} {ws : Array Value} (len : ys.size = n)
    (a : Value) (tail : List Bool) :
    (ys ++ #[a, treePath mode tail] ++ ws)[n+1]! = treePath mode tail := by
  rw [← len,getElem!_def,Array.getElem?_append_left (by simp),
    Array.getElem?_append_right (by omega),show ys.size+1-ys.size=1 by omega]
  rfl

theorem leafReady (view : HasFields p) (size : xs.size = Γ.length)
    (link : Link env p Γ head again code search stop) (frame : Frame xs ys)
    (len : ys.size = next) (val : ys[pos]! = treePath mode bs) (read : ys[i]? = some v)
    (child : Complete env p xs out code search test v t) :
    Runs env p (mode.result out) ys (leaf test Γ.length head again stop i pos next)
      (mode.tree (contextAt env p) bs t) := by
  apply splitAt view val len
  · intro eq kind d s ok
    subst bs mode
    obtain ⟨a,ws,rfl⟩ := frame
    exact runJump size link.entry child.first (by simp [getElem!_def,read]) ok
  · intro _ _ _ _ ok
    exact unavailable link.blocked ok
  case inspect =>
    intro eq kind ws d s ok
    subst bs mode
    apply child.check _ d s ok
    rw [getElem!_def,Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp read).choose,read]
  intro tail eq d s ok
  subst bs
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine jumpAt (ys := (xs.push v).push (treePath mode tail)) link.bound link.op link.arity ?_ ?_
    · have old : (ys ++ #[Value.nat 1,treePath mode tail] ++ #[.nat 0])[i]! = v := by
        have lt := (Array.getElem?_eq_some_iff.mp read).choose
        rw [getElem!_def,Array.getElem?_append_left (by simp;omega),Array.getElem?_append_left lt,read]
      have deep : xs.size < next+1 := by
        obtain ⟨a,ws,rfl⟩ := frame
        simp at len
        omega
      simp only [moveSlots, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
        pure_bind, Id.run_pure,old,← size]
      rw [Array.getElem!_set!_ne _ _ _ _ (Nat.ne_of_lt deep),readTail len]
      obtain ⟨a,ws,rfl⟩ := frame
      obtain ⟨w,rest,he⟩ : ∃ w rest, ws ++ #[Value.nat 1,treePath mode tail] ++ #[.nat 0] = #[w] ++ rest := by
        generalize hb : ws ++ #[Value.nat 1,treePath mode tail] ++ #[.nat 0] = vs
        cases hh : vs.toList with
        | nil =>
          have := Array.toList_eq_nil_iff.mp hh
          rw [this] at hb
          simp at hb
        | cons z zs => exact ⟨z,zs.toArray,Array.toList_inj.mp (by simp [hh])⟩
      simp only [Array.append_assoc] at he ⊢
      rw [he,
        ← Array.append_assoc,← Array.push_eq_append]
      exact History.Below.slide ..
    exact child.rest mode tail _ _ (by rwa [countCall_constants,countCall_memo])

variable {q : Plan} {go h : Pattern} {start : Nat} {is : List Nat} {base : Nat} {σ : Nat → Spec.Term}

def Available (env : Decls) (p : Program) (xs : Array Value) (out : MethodResult)
    (code search : Code) (test : Nat → Code) (q : Plan) (go : Pattern) (σ : Nat → Spec.Term) (ys : Array Value)
    (base start : Nat) (is : List Nat) : Prop :=
  ∀ i ∈ is, ∃ v, ys[base+i]? = some v ∧
    ∀ j, q.ValidIndices j → Complete env p xs out code search test v
      (.app (apps (Soundness.fill σ go) j) (σ (start+i)))

theorem Available.more {js : List Nat}
    (avail : Available env p xs out code search test q go σ ys base start is)
    (sub : js ⊆ is) (ws : Array Value) :
    Available env p xs out code search test q go σ (ys ++ ws) base start js := by
  intro i hi
  obtain ⟨v,hv,ok⟩ := avail i (sub hi)
  exact ⟨v,by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hv).choose,hv],ok⟩

theorem following (view : HasFields p) (size : xs.size = Γ.length)
    (link : Link env p Γ head again code search stop) (frame : Frame xs ys)
    (len : ys.size = next) (val : ys[pos]! = treePath mode bs)
    (cl : ∀ i, Soundness.Closed (σ i)) (packed : Packed (context env) q go start is h)
    (avail : Available env p xs out code search test q go σ ys base start is) :
    Runs env p (mode.result out) ys (follow test Γ.length head again stop base is pos next)
      (mode.tree (contextAt env p) bs (Soundness.fill σ h)) := by
  induction packed generalizing ys bs pos next with
  | empty => exact fun _ _ ok => unavailable link.blocked ok
  | @one i j bound =>
    obtain ⟨_,read,child⟩ := avail i (by simp)
    have ready := child _ (bound.valid cl)
    rw [← Cases.fillApps] at ready
    exact leafReady view size link frame len val read ready
  | @more i j js h r a bound pair closed tail ih =>
    obtain ⟨_,lookup,parent⟩ := link.pair
    have ret := pair_ok cl pair
    rw [follow]
    apply splitAt view val len
    · exact fun _ _ _ _ ok => unavailable link.blocked ok
    · intro rest eq d s valid
      subst bs
      have red := Reduces.proj (c := contextAt env p) (i := 0) ret lookup parent
        (u := Soundness.fill σ (.app (a.foldl Pattern.app go) (.hole (start+i)))) rfl
      refine Realizes.expand ?_ (red.treeQuery mode rest)
      obtain ⟨_,read,child⟩ := (avail.more (js := [i]) (by simp) #[.nat 0,treePath mode rest]) i (by simp)
      have ready := child _ (bound.valid cl)
      rw [← Cases.fillApps] at ready
      apply leafReady view size link (frame.more _) (by simp [len]) _ read ready d s valid
      exact readTail (ys := ys) (ws := #[]) len (.nat 0) rest
    · intro rest eq d s valid
      subst bs
      have red := Reduces.proj (c := contextAt env p) (i := 1) ret lookup parent
        (u := Soundness.fill σ r) rfl
      refine Realizes.expand ?_ (red.treeQuery mode rest)
      have more := (avail.more (js := j::js) (by simp) #[.nat 1,treePath mode rest]).more
        (List.Subset.refl _) #[.nat 0]
      exact ih ((frame.more _).more _) (by simp [len])
        (readTail len (.nat 1) rest) more d s valid
    · intro eq kind ws
      subst bs mode
      exact checked ⟨_,_,Soundness.fill_closed cl closed.1,Soundness.fill_closed cl closed.2,ret⟩

end Lean.Kernel.VM.Core.Tree.Wide
