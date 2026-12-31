/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Walk
import all Lean.Kernel.VM.Core.Environment
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Branch
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.ListDispatch
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Short-circuit List.any and List.all on the first decisive result. -/

namespace Lean.Kernel.VM.Core.Walk
open Lean Derive Refinement
open Soundness (Closed slots slots_closed fill run_ok LoopSpec tailPattern tailPattern_eq)
open ArrayOps (Spine)

variable {c : Refinement.Context} {a b f z t u : Spec.Term} {v init fn : Value}
  {prog : Program} {s : Store} {ty elem : ScalarType} {Γ : List Slot}
  {args : FieldTypes} {frame : Array Value} {idx : Nat} {x y : Code}
  {env : Decls} {e : Expr}
def loop (stop : Bool) : Derive.Loop := if stop then .any else .all
def label (stop : Bool) := if stop then ``List.any else ``List.all

def pred (i no yes : Nat) (stop : Bool) :=
  let step := Code.jump i #[(1,3)]
  let done := Code.call yes #[]
  BRec.dispatchCode 1 #[.call no #[], .cases ``Bool (.app (.var 0) #[.var 2])
    #[``Bool.false, ``Bool.true] (if stop then #[step,done] else #[done,step])]

def Bit (c : Refinement.Context) (p : Program) (i : Nat) (b : Bool) :=
  CtorLink c p i (boolName b) 0 b.toNat 0 [] []

theorem result {b : Bool} (bit : Bit c prog idx b)
    (value : Returns c t [] (boolHead b)) :
    Ready c prog frame (.call idx #[]) .bool t := by
  intro d st valid live
  obtain ⟨⟨fs, _, vs, eq, rfl, rfl⟩, after⟩ := Realizes.nullaryCtor bit valid live
  exact ⟨.inl ⟨b,by cases b <;> exact eq,value⟩,after⟩

structure Rules (c : Refinement.Context) (stop : Bool) (p q : Pattern) : Prop where
  nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor (boolName !stop) [])
  cons : Derive.run c.env c.limit (Loop.predCase !stop) q = some (.jump (tailPattern (loop stop) p))
  done : Derive.run c.env c.limit (Loop.predCase stop) q = some (.ctor (boolName stop) [])

theorem predLoop {p q : Pattern} {xs : List Value} {r : Option Value} {stop : Bool}
    {no yes : Nat}
    (view : HasFields prog) (bound : idx < prog.decls.size)
    (op : prog.decls[idx]!.op = .body (pred idx no yes stop)) (len : prog.decls[idx]!.arity = 2)
    (neg : Bit c prog no !stop) (pos : Bit c prog yes stop)
    (spec : LoopSpec c.model (loop stop) p)
    (cb : (CallbackRep c prog (.cons elem .nil) .bool).holds (fn,s) f)
    (ca : Closed a) (cf : Closed f) (ct : Closed t)
    (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (elem.rep c).holds (x,s) z) xs r t)
    (rule : Rules c stop p q)
    (fresh : ∀ x y, fill (slots a a f a t x y) q = fill (slots a a f a t) q) :
    Ready c prog #[fn,v] (pred idx no yes stop) .bool (fill (slots a a f a t) q) := by
  have more : Rules c stop p p := by
    cases stop <;> exact ⟨spec.nil,spec.cons,spec.other rfl⟩
  induction layout generalizing t q with
  | blocked why =>
    exact dispatch view rfl (.inr (.inr ⟨why,rfl⟩)) (by nofun) (by intro x y h; contradiction)
  | nil =>
    cases sp with
    | nil g =>
      refine dispatch (v := .ctor ``List.nil 0 #[]) view rfl (.inl rfl) (fun _ => ?_) ?_
      · exact result neg (.of_gives (TraversalRule.readNil ct ca ca cf g rule.nil))
      · intro x y h
        change Value.ctor ``List.nil 0 #[] = _ at h
        cases h
  | @cons x xs v tail r head suffix ih =>
    cases sp with
    | @cons _ _ _ _ u w hv hu hw hg rest =>
      refine dispatch (v := v) view rfl (.inr (.inl ⟨x,tail,head⟩)) ?_ ?_
      · intro hv
        subst v
        change Value.ctor ``List.nil 0 #[] = _ at head
        cases head
      intro x' tail' eq
      rw [head] at eq
      cases eq
      have test : Ready c prog #[fn,v,x,tail] (.app (.var 0) #[.var 2]) .bool (.app f u) := by
        refine invoke (xs := #[x]) (us := [u]) rfl cb ?_ (.cons hu (ScalarType.restate hv) .nil)
        intro k st
        rw [evalArgs.eq_def]
        rfl
      rw [← fresh u w]
      change Ready c prog #[fn,v,x,tail] (.cases ``Bool (.app (.var 0) #[.var 2])
        #[``Bool.false, ``Bool.true] (if stop then #[.jump idx #[(1,3)],.call yes #[]]
          else #[.call yes #[],.jump idx #[(1,3)]])) .bool _
      refine Branch.dispatchWith (ScalarType.bool.stuck c) (stuckFields view _)
        (fun _ _ ok => Realizes.demandOfEval (ty := .bool) ok test) ?_
      intro b predValue
      have known := TraversalRule.predFacts a hg predValue
      have use := slots_closed ca ca cf ca ct hu hw
      by_cases endHere : b = stop
      · subst b
        have answer : Returns c (fill (slots a a f a t u w) q) [] (boolHead stop) :=
          .of_gives (run_ok use known rule.done ⟨0,fun _ _ => rfl⟩)
        cases stop <;> exact result pos answer
      · have go : b = !stop := by cases b <;> cases stop <;> first | rfl | contradiction
        subst b
        have next := ih hw rest more (fun _ _ => spec.fresh ..)
        have cont : Ready c prog #[fn,v,x,tail] (.jump idx #[(1,3)]) .bool
            (fill (slots a a f a t u w) q) := by
          refine observe (jump bound op len ?_ next) ?_
          · simp [moveSlots]
          intro value ret
          refine Returns.of_gives (run_ok use known rule.cons ?_)
          rw [Soundness.job, tailPattern_eq spec]
          cases stop <;> exact ret.gives
        cases stop <;> exact cont


-- Cache the result at entry. The jump in the loop bypasses the cache so
-- traversing a list does not hash and retain all its suffixes.
def entry (i : Nat) (save : Bool) (body : Code) :=
  if save then Code.memo i body else body

theorem enter {i : Nat} {save : Bool} {body : Code}
    (lt : i < prog.decls.size)
    (link : prog.decls[i]!.op = .body (entry i save body))
    (ok : Ready c prog frame body .bool t) :
    Ready c prog frame (entry i save body) .bool t := by
  cases save with
  | false => exact ok
  | true =>
    intro d st valid
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d => exact Realizes.memo valid ⟨lt,link⟩ ok ScalarType.bool.independent

theorem predCode {stop save : Bool} {start : Nat} {no yes : Nat} {α step src : Expr} {univ : Level}
    (view : HasFields prog)
    (ok : Loop.detect? c.env c.limit (label stop) 1 = some (loop stop))
    (bound : idx < prog.decls.size)
    (op : prog.decls[idx]!.op = .body (pred idx no yes stop)) (len : prog.decls[idx]!.arity = 2)
    (lt : start < prog.decls.size)
    (link : prog.decls[start]!.op = .body (entry start save (pred idx no yes stop)))
    (arity : prog.decls[start]!.arity = 2)
    (neg : Bit c prog no !stop) (pos : Bit c prog yes stop)
    (update : Callback c prog Γ x step (.cons elem .nil) .bool)
    (input : NatCode c prog Γ y src (.chunk elem)) :
    NatCode c prog Γ (.call start #[x,y])
      (.app (.app (.app (.const (label stop) [univ]) α) src) step) .bool := by
  apply NatCode.ofSucc
  intro frame ρ limit bindings d st valid
  refine Realizes.evalBody lt link (by omega) ?_
  refine Arguments.cons (R := Remember prog (CallbackRep c prog (.cons elem .nil) .bool))
    (term := ρ.read step) ?_ ?_
  · intro s' d eq
    exact update.sound limit bindings d s' (by
      change Produced prog s'.toMemory.constants s'.toMemory.memo
      rw [eq]
      exact valid)
  intro fn s' hf
  apply Arguments.scalar (input.ready limit bindings) hf.2 (Strict.empty.push hf.1.1)
  intro v t after _ hv
  refine Arguments.nil ⟨arity.symm,?_⟩
  intro k
  obtain ⟨xs,r,layout,sp⟩ := Chunk.expose hv
  obtain ⟨_,p,spec,nil,cons,_,done,_⟩ := Soundness.detect_ok (ctx := c.model) ok
  have rules : Rules c stop p (loop stop).start := by
    cases stop <;> exact ⟨nil,cons,done rfl⟩
  have fresh : ∀ a f t u w, fill (slots a a f a t u w) (loop stop).start =
      fill (slots a a f a t) (loop stop).start := by cases stop <;> intros <;> rfl
  have step := predLoop view bound op len neg pos spec hf.1 (ρ.read_closed α)
    (ρ.read_closed step) (ρ.read_closed src) layout (sp s') rules (fresh _ _ _)
  have run := enter lt link step k (countCall t start)
    (by rw [countCall_constants, countCall_memo]; exact after)
  cases stop <;> exact run

theorem bit {b : Bool} {info : ConstructorVal} (layout : BoolLayout env b info)
    (bound : idx < prog.decls.size) (decl : prog.decls[idx]! = boolDecl b) :
    Bit (contextAt env prog) prog idx b :=
  ⟨bound,by rw [decl]; rfl,by rw [decl]; rfl,by rw [decl]; rfl,rfl,
    by cases b <;> rfl,info,layout.lookup,layout.arity,layout.params,layout.fields⟩

def lower (next : Lower env) (stop : Bool)
    (check : CheckLoop env (label stop) 1 (loop stop)) (u : Level) (α xs fn : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.app (.const (label stop) [u]) α) xs) fn) ds) := do
  if let .isTrue ok := check.get then
    let x ← next Γ xs ds
    let ⟨elem,input⟩ ← x.list?
    let f ← immediate (Γ := Γ) next fn (.cons elem .nil) x.decls
    let ⟨.bool,cb⟩ ← step? f (.cons elem .nil) | none
    let ⟨_,hn⟩ ← boolLayout env (!stop)
    let ⟨_,hp⟩ ← boolLayout env stop
    let ds₁ := f.decls.push (boolDecl !stop)
    let ds₂ := ds₁.push (boolDecl stop)
    let body := pred ds₂.size f.decls.size ds₁.size stop
    let decl : Decl := ⟨label stop,2,3,0,.body body,false⟩
    let ds₃ := ds₂.push decl
    let save := f.code matches .lam _ _ true
    let i := if save then ds₃.size else ds₂.size
    let target := if save then ds₃.push {decl with op := .body (.memo i body)} else ds₃
    have grow : Extends ds₃ target := by unfold target; split <;> first | exact .push _ | exact .refl
    return .scalar target (.call i #[f.code,x.code]) .bool
      (x.grows.trans (f.grows.trans ((Extends.push _).trans ((Extends.push _).trans
        ((Extends.push decl).trans grow)))))
      fun p view keep => by
        have base := grow.trans keep
        have first : i < p.decls.size ∧ p.decls[i]!.op = .body (entry i save body) ∧
            p.decls[i]!.arity = 2 := by
          by_cases h : save
          · simp only [target,h,↓reduceIte] at keep
            simp only [i,h,↓reduceIte,keep.last.2]
            exact ⟨keep.last.1,rfl,rfl⟩
          · simp only [i,entry,ite_eq_right h,base.last.2]
            exact ⟨base.last.1,rfl,rfl⟩
        obtain ⟨lt,atIndex⟩ := base.last
        have end₂ := (Extends.push decl).trans base
        have end₁ := (Extends.push (boolDecl stop)).trans end₂
        have end₀ := (Extends.push (boolDecl !stop)).trans end₁
        exact predCode (idx := ds₂.size) (save := save) view ok lt (by rw [atIndex]) (by rw [atIndex])
          first.1 first.2.1 first.2.2
          (bit hn end₁.last.1 end₁.last.2) (bit hp end₂.last.1 end₂.last.2)
          (cb p view end₀) (input p view (f.grows.trans end₀))
  else none

def lowerPred (checks : ListChecks env) (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.const ``List.any [u]) α) xs) fn => lower (Γ := Γ) next true checks.any u α xs fn ds
  | .app (.app (.app (.const ``List.all [u]) α) xs) fn => lower (Γ := Γ) next false checks.all u α xs fn ds
  | _ => none

end Lean.Kernel.VM.Core.Walk
