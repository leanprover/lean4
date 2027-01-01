/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Environment
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Definition
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Branch
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Refinement.Symbolic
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
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Compile list traversals (`foldl`, `any`, `all`, `map`, `pmap`) as tail-recursive VM loops. -/

namespace Lean.Kernel.VM.Core.Walk
open Lean Derive Refinement
open Soundness (Closed slots slots_closed fill fill_closed run_ok LoopSpec tailPattern tailPattern_eq)
open ArrayOps (Spine)

variable {c : Refinement.Context} {a b f z t u : Spec.Term} {v init fn : Value}
  {prog : Program} {s : Store} {ty elem : ScalarType} {Γ : List Slot}
  {args : FieldTypes} {frame : Array Value} {idx : Nat} {x y : Code}
  {env : Decls} {e : Expr}

theorem dispatch {arms : Array Code} (view : HasFields prog)
    (get : frame[idx]! = v)
    (major : v = .ctor ``List.nil 0 #[] ∨ (∃ x y, v.consView = .ctor ``List.cons 1 #[x,y]) ∨ ∃ e, v = .stuck e)
    (nil : v = .ctor ``List.nil 0 #[] → Ready c prog frame arms[0]! ty t)
    (cons : ∀ x y, v.consView = .ctor ``List.cons 1 #[x,y] →
      Ready c prog ((frame.push x).push y) arms[1]! ty t) :
    Ready c prog frame (BRec.dispatchCode idx arms) ty t := by
  refine BRec.dispatchList ?_ ?_ get major nil cons
  · exact stuckFields view
  · intro vs i tail n fs eq
    rw [view]
    simp only [Lean.Kernel.VM.fields,eq]
    rfl

theorem observe (h : Ready c prog frame x ty t) (head : Observes c u t) :
    Ready c prog frame x ty u := by
  intro d st valid live
  obtain ⟨res,ok⟩ := h d st valid live
  exact ⟨ScalarType.observes res head,ok⟩

theorem read (get : frame[idx]! = v) (h : (ty.rep c).holds (v,s) t) :
    Ready c prog frame (.var idx) ty t := by
  intro d st valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.var
    rw [get]
    exact ⟨ScalarType.restate h _,valid⟩

theorem bind {ret : ScalarType} (rhs : Ready c prog frame x ty t)
    (body : ∀ v w, (ty.rep c).holds (v,w) t → Ready c prog (frame.push v) y ret u) :
    Ready c prog frame (.letE x y) ret u := by
  intro d st valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE]
    apply Realizes.tick
    refine Realizes.bind (rhs d (debit st) valid) (fun _ => .eval _ _ _ _) ?_
    intro v w h
    exact body v w h.1 d w h.2

theorem invoke {codes : Array Code} {xs : Array Value} {us : List Spec.Term}
    (get : frame[0]! = fn) (cb : (CallbackRep c prog args ty).holds (fn,s) f)
    (inputs : ∀ k s, evalArgs prog (k+1) frame codes s = (xs,s))
    (values : RecordFields c (args.reps c) xs.toList us) :
    Ready c prog frame (.app (.var 0) codes) ty (apps f us) := by
  intro d st valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_app]
    apply Realizes.tick
    intro live
    cases d with
    | zero =>
      have dead : (eval prog 0 frame (.var 0) (debit st)).2.left ≠ 0 :=
        (NoRefuel.bind (x := evalArgs prog 0 frame codes) (k := Lean.Kernel.VM.apply prog 0 (eval prog 0 frame (.var 0) (debit st)).1)
          (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)).start live
      rw [eval.eq_def] at dead
      exact False.elim (dead rfl)
    | succ d =>
      have hn := (NoRefuel.bind (.eval _ _ _ _)
        (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _))).start live
      simp only [bind_eq,eval.eq_def,tick_pos _ hn,ite_true,get,inputs] at live ⊢
      exact cb.2 xs us values (debit (debit st)) valid (d+1) live

theorem invoke1 {j : Nat} (getFn : frame[0]! = fn) (getArg : frame[j]! = v)
    (cb : (CallbackRep c prog (.cons elem .nil) ty).holds (fn,s) f)
    (hu : Closed u) (hv : (elem.rep c).holds (v,s) u) :
    Ready c prog frame (.app (.var 0) #[.var j]) ty (.app f u) := by
  refine invoke (xs := #[v]) (us := [u]) getFn cb ?_ (.cons hu (ScalarType.restate hv) .nil)
  intro k st
  rw [evalArgs.eq_def, ← getArg]
  rfl

theorem jump {body : Code} {arity : Nat} {moves : Array (Nat × Nat)} {ys : Array Value}
    (bound : idx < prog.decls.size) (op : prog.decls[idx]!.op = .body body)
    (len : prog.decls[idx]!.arity = arity)
    (move : (moveSlots frame moves).shrink arity = ys) (ih : Ready c prog ys body ty t) :
    Ready c prog frame (.jump idx moves) ty t := by
  intro d st valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine jumpAt bound op len move (ih d _ ?_)
    rw [countCall_constants, countCall_memo]
    exact valid

theorem walkSpine {α : Type} {arms : Array Code} {xs : List Value} {r : Option Value}
    {frameOf : α → Value → Array Value} {target : α → Spec.Term → Spec.Term}
    {Inv : α → Spec.Term → Prop}
    (view : HasFields prog)
    (slot : ∀ σ w, (frameOf σ w)[idx]! = w)
    (onNil : ∀ {σ t}, Closed t → Inv σ t →
      Soundness.Gives (Soundness.call c.model t []) (.ctor ``List.nil []) →
      Ready c prog (frameOf σ (.ctor ``List.nil 0 #[])) arms[0]! ty (target σ t))
    (onCons : ∀ {σ w x tail t u tl}, Closed t → Closed u → Closed tl → Inv σ t →
      (elem.rep c).holds (x,s) u →
      Soundness.Gives (Soundness.call c.model t []) (.ctor ``List.cons [u,tl]) →
      (∀ σ', Inv σ' tl → Ready c prog (frameOf σ' tail) (BRec.dispatchCode idx arms) ty (target σ' tl)) →
      Ready c prog (((frameOf σ w).push x).push tail) arms[1]! ty (target σ t))
    {σ : α} (ct : Closed t) (inv : Inv σ t)
    (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (elem.rep c).holds (x,s) z) xs r t) :
    Ready c prog (frameOf σ v) (BRec.dispatchCode idx arms) ty (target σ t) := by
  induction layout generalizing σ t with
  | blocked why =>
    exact dispatch view (slot σ _) (.inr (.inr ⟨why,rfl⟩)) (by nofun) (by intro _ _ h; contradiction)
  | nil =>
    cases sp with
    | nil g =>
      exact dispatch (v := .ctor ``List.nil 0 #[]) view (slot σ _) (.inl rfl)
        (fun _ => onNil ct inv g) (by intro _ _ h; cases h)
  | @cons x xs w tail r head _ ih =>
    cases sp with
    | @cons _ _ _ _ u tl hv hu htl hg rest =>
      refine dispatch (v := w) view (slot σ w) (.inr (.inl ⟨x,tail,head⟩))
        (by rintro rfl; cases head) fun _ _ eq => ?_
      rw [head] at eq; cases eq
      exact onCons ct hu htl inv hv hg fun σ' inv' => ih htl inv' rest

/-! ## Left folds (`List.foldl`) -/

abbrev params (ty elem : ScalarType) : FieldTypes := .cons ty (.cons elem .nil)

def fold (i : Nat) :=
  BRec.dispatchCode 2 #[.var 1,
    .letE (.app (.var 0) #[.var 1,.var 3]) (.jump i #[(1,5),(2,4)])]

structure FoldState where
  q : Pattern
  z : Spec.Term
  init : Value
  w : Store

theorem foldLoop {p q : Pattern} {xs : List Value} {r : Option Value} {w : Store}
    (view : HasFields prog) (bound : idx < prog.decls.size)
    (op : prog.decls[idx]!.op = .body (fold idx)) (len : prog.decls[idx]!.arity = 3)
    (spec : LoopSpec c.model .foldl p)
    (cb : (CallbackRep c prog (params ty elem) ty).holds (fn,s) f)
    (ca : Closed a) (cb' : Closed b) (cf : Closed f) (cz : Closed z) (ct : Closed t)
    (acc : (ty.rep c).holds (init,w) z) (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (elem.rep c).holds (x,s) z) xs r t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.call 3 []))
    (cons : Derive.run c.env c.limit [Loop.consInput] q = some (.jump (tailPattern .foldl p)))
    (fresh : ∀ x y, fill (slots a b f z t x y) q = fill (slots a b f z t) q) :
    Ready c prog #[fn,init,v] (fold idx) ty (fill (slots a b f z t) q) := by
  have cs : Closed .stuck := fun _ _ => rfl
  let Inv : FoldState → Spec.Term → Prop := fun st t' =>
    Closed st.z ∧ (ty.rep c).holds (st.init,st.w) st.z ∧
    Derive.run c.env c.limit [Loop.nilInput] st.q = some (.call 3 []) ∧
    Derive.run c.env c.limit [Loop.consInput] st.q = some (.jump (tailPattern .foldl p)) ∧
    ∀ x y, fill (slots a b f st.z t' x y) st.q = fill (slots a b f st.z t') st.q
  refine walkSpine (idx := 2) (frameOf := fun (st : FoldState) v' => #[fn,st.init,v'])
    (target := fun (st : FoldState) t' => fill (slots a b f st.z t') st.q)
    (Inv := Inv) view (fun _ _ => rfl) ?_ ?_ (σ := ⟨q,z,init,w⟩) ct ⟨cz,acc,nil,cons,fresh⟩ layout sp
  · intro st t' ct' ⟨cz',acc',nil',_,_⟩ g
    refine observe (read (idx := 1) rfl acc') ?_
    intro value ret
    refine Returns.of_gives (run_ok (slots_closed ca cb' cf cz' ct' cs cs) ?_ nil' ret.gives)
    intro i hi; obtain rfl := List.mem_singleton.mp hi; exact ⟨_,g,fun _ => rfl⟩
  · intro st _ x tail t' u tl ct' hu htl ⟨cz',acc',_,cons',fresh'⟩ hv hg ih
    have updated : Closed (.app (.app f st.z) u) := fun y i => by
      simp only [Spec.subst,cf y i,cz' y i,hu y i]
    rw [← fresh' u tl]
    refine bind (invoke (xs := #[st.init,x]) (us := [st.z,u]) rfl cb
      (fun k st' => by rw [evalArgs.eq_def]; rfl)
      (.cons cz' (ScalarType.restate acc') (.cons hu (ScalarType.restate hv) .nil))) ?_
    intro new st' h
    have next := ih ⟨p,.app (.app f st.z) u,new,st'⟩
      ⟨updated,h,spec.nil,spec.cons,fun _ _ => spec.fresh ..⟩
    refine observe (jump bound op len (by simp [moveSlots]) next) ?_
    intro value ret
    refine Returns.of_gives (run_ok (slots_closed ca cb' cf cz' ct' hu htl) ?_ cons' ?_)
    · intro i hi; obtain rfl := List.mem_singleton.mp hi; exact ⟨_,hg,fun _ => rfl⟩
    · rw [Soundness.job, tailPattern_eq spec]; exact ret.gives

theorem foldCode {g : Code} {α β step acc src : Expr} {univ other : Level}
    (view : HasFields prog)
    (ok : Loop.detect? c.env c.limit ``List.foldl 2 = some .foldl)
    (bound : idx < prog.decls.size)
    (op : prog.decls[idx]!.op = .body (fold idx)) (len : prog.decls[idx]!.arity = 3)
    (update : Callback c prog Γ g step (params ty elem) ty)
    (initial : NatCode c prog Γ x acc ty) (input : NatCode c prog Γ y src (.chunk elem)) :
    NatCode c prog Γ (.call idx #[g,x,y])
      (.app (.app (.app (.app (.app (.const ``List.foldl [univ,other]) α) β) step) acc) src) ty := by
  apply NatCode.ofSucc
  intro frame ρ limit bindings d st valid
  refine Realizes.evalBody bound op (by omega) ?_
  refine Arguments.cons (R := Remember prog (CallbackRep c prog (params ty elem) ty))
    (term := ρ.read step) ?_ ?_
  · intro s' d eq
    exact update.sound limit bindings d s' (by
      change Produced prog s'.toMemory.constants s'.toMemory.memo
      rw [eq]; exact valid)
  intro fn s' hf
  apply Arguments.scalar (initial.ready limit bindings) hf.2 (Strict.empty.push hf.1.1)
  intro init w after strict ha
  apply Arguments.scalar (input.ready limit bindings) after strict
  intro v t ok' _ hv
  refine Arguments.nil ⟨len.symm,?_⟩
  intro k
  obtain ⟨xs,r,layout,sp⟩ := Chunk.expose hv
  obtain ⟨_,_,spec,nil,cons,_⟩ := Soundness.detect_ok (ctx := c.model) ok
  exact foldLoop view bound op len spec hf.1 (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed step)
    (ρ.read_closed acc) (ρ.read_closed src) ha layout (sp s') nil cons (fun _ _ => rfl) k _
    (by rw [countCall_constants, countCall_memo]; exact ok')

def selectFold (u v : Level) (α β fn : Expr) {acc src : Expr} {ds : DeclBuffer env}
    (ok : Loop.detect? (context env).env (context env).limit ``List.foldl 2 = some .foldl)
    (next : Lower env) (y : Output env Γ src ds) (x : Output env Γ acc y.decls) :
    Option (Unit → Option (Output env Γ
      (.app (.app (.app (.app (.app (.const ``List.foldl [u,v]) α) β) fn) acc) src) ds)) := do
  let ⟨elem, input⟩ ← y.list?
  let ⟨ty, init⟩ ← evidence x.data?
  return fun _ => do
    let f ← immediate (Γ := Γ) next fn (params ty elem) x.decls
    let ⟨ret, cb⟩ ← f.step? (params ty elem)
    let ⟨cast⟩ ← Widen.into ret ty
    let decl : Decl := ⟨``List.foldl,3,7,0,.body (fold f.decls.size),false⟩
    return .scalar (f.decls.push decl) (.call f.decls.size #[f.code,x.code,y.code]) ty
      (y.grows.trans (x.grows.trans (f.grows.trans (.push decl)))) fun p view hp => by
        obtain ⟨lt,atIndex⟩ := hp.last
        have before := (Extends.push decl).trans hp
        exact foldCode view ok lt (by rw [atIndex]) (by rw [atIndex]) (cast.callback (cb p view before))
          (x.data init p view (f.grows.trans before)) (input p view (x.grows.trans (f.grows.trans before)))

/-! ## Short-circuiting predicates (`List.any` and `List.all`) -/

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
  let Inv : Pattern → Spec.Term → Prop := fun q' t' =>
    Rules c stop p q' ∧ ∀ x y, fill (slots a a f a t' x y) q' = fill (slots a a f a t') q'
  refine walkSpine (idx := 1) (frameOf := fun (_ : Pattern) v' => #[fn,v'])
    (target := fun q' t' => fill (slots a a f a t') q') (Inv := Inv)
    view (fun _ _ => rfl) ?_ ?_ (σ := q) ct ⟨rule,fresh⟩ layout sp
  · intro q' t' ct' ⟨rule',_⟩ g
    exact result neg (.of_gives (TraversalRule.readNil ct' ca ca cf g rule'.nil))
  · intro q' v' x tail t' u tl ct' hu htl ⟨rule',fresh'⟩ hv hg ih
    have test := invoke1 (frame := #[fn,v',x,tail]) (j := 2) rfl rfl cb hu hv
    rw [← fresh' u tl]
    change Ready c prog #[fn,v',x,tail] (.cases ``Bool (.app (.var 0) #[.var 2])
      #[``Bool.false, ``Bool.true] (if stop then #[.jump idx #[(1,3)],.call yes #[]]
        else #[.call yes #[],.jump idx #[(1,3)]])) .bool _
    refine Branch.dispatchWith (ScalarType.bool.stuck c) (stuckFields view _)
      (fun _ _ ok => Realizes.demandOfEval (ty := .bool) ok test) ?_
    intro b predValue
    have known := TraversalRule.predFacts a hg predValue
    have use := slots_closed ca ca cf ca ct' hu htl
    by_cases endHere : b = stop
    · subst b
      have answer : Returns c (fill (slots a a f a t' u tl) q') [] (boolHead stop) :=
        .of_gives (run_ok use known rule'.done ⟨0,fun _ _ => rfl⟩)
      cases stop <;> exact result pos answer
    · have go : b = !stop := by cases b <;> cases stop <;> first | rfl | contradiction
      subst b
      have next := ih p ⟨more,fun _ _ => spec.fresh ..⟩
      have cont : Ready c prog #[fn,v',x,tail] (.jump idx #[(1,3)]) .bool
          (fill (slots a a f a t' u tl) q') := by
        refine observe (jump bound op len (by simp [moveSlots]) next) ?_
        intro value ret
        refine Returns.of_gives (run_ok use known rule'.cons ?_)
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
      rw [eq]; exact valid)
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
    let ⟨.bool,cb⟩ ← f.step? (.cons elem .nil) | none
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

/-! ## Reversed-accumulator maps (`List.map` and `List.pmap`) -/

namespace Map

namespace PMapRule

-- `operator` assigns holes 6, 7 and 8 to the last three binders.
-- Holes 4 and 5 hold the head and tail of the list; hole 1 holds the major premise.
def subject (e : Expr) := (operator 0 e).replace (fun i => if i = 7 then .hole 1 else .hole i)

def empty : Case := [⟨.call 1 [], ``List.nil, []⟩]
def full : Case := [⟨.call 1 [], ``List.cons, [.hole 4,.hole 5]⟩]

def recur (g l h : Pattern) := Pattern.app (.proj ``PProd 0 (.app g l)) h
def child (g : Pattern) := recur g (.hole 1) (.hole 6)

def next (g h k : Pattern) :=
  Head.ctor ``List.cons [.app (.app (.hole 8) (.hole 4)) h, recur g (.hole 5) k]

def keep (i : Nat) : Pattern := if i < 8 then .stuck else .hole i

structure Rule (c : Refinement.Context) (g pat : Pattern) : Prop where
  nil : Derive.run c.env c.limit empty pat = some (.ctor ``List.nil [])
  cons : ∃ h k, h.bounded 0 ∧ k.bounded 0 ∧
    Derive.run c.env c.limit full pat = some (next g h k)
  fixed : g.replace keep = g
  closed : g.bounded 0

def check (c : Refinement.Context) (pat : Pattern) :
    Option {g : Pattern // Rule c g pat ∧ Rule c g (child g)} := do
  let some (.ctor _ [.app _ h,.app (.proj _ _ (.app g _)) k]) := Derive.run c.env c.limit full pat
    | none
  let ok := fun p => Derive.run c.env c.limit empty p = some (.ctor ``List.nil []) ∧
    Derive.run c.env c.limit full p = some (next g h k)
  if eq : ok pat ∧ ok (child g) ∧ h.bounded 0 ∧ k.bounded 0 ∧ g.replace keep = g ∧ g.bounded 0 then
    return ⟨g,by
      obtain ⟨⟨an,ac⟩,⟨bn,bc⟩,ch,ck,f,b⟩ := eq
      exact ⟨⟨an,⟨h,k,ch,ck,ac⟩,f,b⟩,⟨bn,⟨h,k,ch,ck,bc⟩,f,b⟩⟩⟩
  else none

def inputs (ρ : Locals) (xs pr x t : Spec.Term) : Nat → Spec.Term
  | 4 => x
  | 5 => t
  | 6 => pr
  | 1 => xs
  | i => ρ.subst (i-6)

def task (ρ : Locals) (pat : Pattern) (xs pr : Spec.Term) :=
  fill (inputs ρ xs pr .stuck .stuck) pat

section
variable {ρ : Locals} {g pat : Pattern} {xs x tl pr : Spec.Term}

theorem inputs_closed (a : Closed xs) (b : Closed pr) (d : Closed x) (f : Closed tl) :
    ∀ i, Closed (inputs ρ xs pr x tl i) := by
  intro i; unfold inputs; split <;> first | assumption | exact ρ.closed _

theorem Rule.stable (r : Rule c g pat) (ρ : Locals) (xs pr x tl : Spec.Term) :
    fill (inputs ρ xs pr x tl) g = fill (fun i => ρ.subst (i-6)) g := by
  rw [← r.fixed, Soundness.fill_replace, Soundness.fill_replace]
  congr 1; funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem read (ρ : Locals) (e : Expr) (x tl : Spec.Term) :
    fill (inputs ρ (ρ.subst 1) (ρ.subst 0) x tl) (subject e) = ρ.read e := by
  rw [subject,Soundness.fill_replace]
  unfold Locals.read
  let σ := inputs ρ (ρ.subst 1) (ρ.subst 0) x tl
  suffices lemma : ∀ d, fill (fun i => fill σ (if i = 7 then .hole 1 else .hole i))
      (operator d e) = Spec.read e d ρ.subst from lemma 0
  intro d
  induction e generalizing d <;> simp_all only [Spec.read, operator, fill]
  split
  · rfl
  · simp only [fill]
    generalize _ - d = i
    match i with
    | 0 | 1 | _+2 => rfl

theorem task_closed (ρ : Locals) (rule : Rule c g pat) (cx : Closed xs) (ch : Closed pr) :
    Closed (task ρ (child g) xs pr) := by
  have cl := fill_closed (inputs_closed (ρ := ρ) cx ch
    (x := .stuck) (tl := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)) rule.closed
  intro a d
  simp only [task,child,recur,fill,Spec.subst,cl a d]
  change ((Spec.Term.proj _ _ (.app _ (Spec.subst xs a d))).app (Spec.subst pr a d)) = _
  rw [cx a d,ch a d]; rfl

theorem Rule.observeNil (r : Rule c g pat) (a : Closed xs) (b : Closed pr)
    (ret : Returns c xs [] (.ctor ``List.nil [])) :
    Returns c (task ρ pat xs pr) [] (.ctor ``List.nil []) := by
  refine Returns.of_gives (run_ok (inputs_closed a b (by intro _ _; rfl) (by intro _ _; rfl)) ?_
    r.nil ⟨0,fun _ _ => rfl⟩)
  intro z hz; obtain rfl := List.mem_singleton.mp hz; exact ⟨_,ret.gives,fun _ => rfl⟩

theorem Rule.observeCons (r : Rule c g pat) (a : Closed xs) (b : Closed pr) (d : Closed x)
    (f : Closed tl) (ret : Returns c xs [] (.ctor ``List.cons [x,tl]))
    (shape : pat = subject e ∧ xs = ρ.subst 1 ∧ pr = ρ.subst 0 ∨ pat = child g) :
    ∃ h k, Closed h ∧ Closed k ∧ Returns c (task ρ pat xs pr) []
      (.ctor ``List.cons [.app (.app (ρ.subst 2) x) h, task ρ (child g) tl k]) := by
  let σ := inputs ρ xs pr x tl
  have eq : task ρ pat xs pr = fill σ pat := by
    rcases shape with ⟨rfl,rfl,rfl⟩ | rfl
    · exact (read ρ e _ _).trans (read ρ e x tl).symm
    · unfold task child recur σ
      simp only [fill,r.stable]; rfl
  obtain ⟨h,k,ch,ck,hk⟩ := r.cons
  have cl := inputs_closed (ρ := ρ) a b d f
  refine ⟨fill σ h,fill σ k,fill_closed cl ch,fill_closed cl ck,?_⟩
  rw [eq]
  refine Returns.of_gives (run_ok cl ?_ hk ?_)
  · intro z hz; obtain rfl := List.mem_singleton.mp hz; exact ⟨_,ret.gives,fun _ => rfl⟩
  · unfold next task child recur
    simp only [Soundness.job,List.map_cons,List.map_nil,fill,σ,r.stable]
    exact ⟨0,fun _ _ => rfl⟩

end
end PMapRule

def push (x xs : Value) := Value.ctor ``List.cons 1 #[x,xs]

-- The empty accumulator occupies an erased slot.
def finish : Nat → Value → Value → Value
  | 0, _, _ => .stuck ``List.map
  | _+1, .erased, ys => ys
  | k+1, .ctor ``List.cons _ xs, ys => finish k xs[1]! (push xs[0]! ys)
  | _, _, _ => .stuck ``List.map

def close (xs : Value) := finish (maxItems+1) xs (.ctor ``List.nil 0 #[])

def Acc (c : Refinement.Context) (ty : ScalarType) (goal tail : Spec.Term)
    (xs : Value) : Prop :=
  (∀ i, xs ≠ .thunk i) ∧ ∀ k s w, (ChunkRep (ty.rep c)).holds (w,s) tail →
    (ChunkRep (ty.rep c)).holds (finish k xs w,s) goal

def pred (c : Refinement.Context) (P : Value → Prop) : ValueRep c where
  holds x _ := P x.1
  expand _ _ _ _ h := h

variable {goal tail : Spec.Term} {acc : Value}

theorem nil : Acc c ty goal goal .erased := by
  refine ⟨by nofun,?_⟩
  intro k s w h; cases k with | zero => exact .inr ⟨_,rfl⟩ | succ _ => exact h

theorem dead (why : Name) : Acc c ty goal t (.stuck why) := by
  refine ⟨by nofun,?_⟩
  intro k _ _ _; cases k <;> exact .inr ⟨_,rfl⟩

theorem cons (ok : Acc c ty goal t acc)
    (hu : Closed u) (ht : Closed tail)
    (cell : Returns c t [] (.ctor ``List.cons [u,tail])) (head : (ty.rep c).holds (v,s) u) :
    Acc c ty goal tail (binaryResult push v acc) := by
  unfold binaryResult
  split
  · exact dead _
  · split
    · exact dead _
    · refine ⟨by intro i; unfold push; nofun,?_⟩
      intro k st w h
      cases k with
      | zero => exact .inr ⟨_,rfl⟩
      | succ k =>
        obtain ⟨xs,r,layout,sp⟩ := Chunk.expose h
        exact ok.2 k st (push v w)
          (.inl ⟨_,r,.cons rfl layout,fun s => .cons (ScalarType.restate head s) hu ht cell.gives (sp s)⟩)

theorem get (slot : frame[idx]! = acc) (ok : Acc c ty goal t acc)
    {d : Nat} (valid : Produced prog s.constants s.memo) :
    Realizes (Remember prog (pred c (Acc c ty goal t))) s
      (demand prog d frame (.var idx)) .stuck := by
  cases d with
  | zero => rw [demand.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [demand.eq_def]; simp only [slot]
    cases acc <;> try exact fun _ => ⟨ok,valid⟩
    exact False.elim (ok.1 _ rfl)

theorem done (bound : idx < prog.decls.size)
    (op : Implements prog.decls[idx]!.op (.unary close))
    (slot : frame[2]! = acc) (ok : Acc c ty goal t acc) (empty : Returns c t [] (.ctor ``List.nil [])) :
    Ready c prog frame (.call idx #[.var 2]) (.chunk ty) goal := by
  intro d st valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine Realizes.unaryPrim valid bound op (fun _ h => get slot ok h) ?_
    intro v _ h
    change Acc c ty goal t v at h
    unfold unaryResult; split
    · exact .inr ⟨_,rfl⟩
    · exact h.2 _ _ _ (.inl ⟨_,_,.nil,fun _ => .nil empty.gives⟩)

theorem store (bound : idx < prog.decls.size)
    (op : Implements prog.decls[idx]!.op (.binary push))
    (slot : frame[2]! = acc) (ok : Acc c ty goal t acc)
    (hu : Closed u) (ht : Closed tail)
    (cell : Returns c t [] (.ctor ``List.cons [u,tail])) (head : Ready c prog frame x ty u)
    (ih : ∀ a, Acc c ty goal tail a → Ready c prog (frame.push a) y (.chunk ty) goal) :
    Ready c prog frame (.letE (.call idx #[x,.var 2]) y) (.chunk ty) goal := by
  intro d st valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE]; apply Realizes.tick
    have rhs : Realizes (Remember prog (pred c (Acc c ty goal tail))) (debit st)
        (eval prog d frame (.call idx #[x,.var 2])) .stuck := by
      cases d with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ d =>
        exact Realizes.binaryPrim valid bound op
          (fun _ h => Realizes.demandOfEval (ty := ty) h head)
          (fun _ h => get slot ok h) (fun _ _ _ _ val h => cons h hu ht cell val)
    refine Realizes.bind rhs (fun _ => .eval _ _ _ _) ?_
    intro v w h; exact ih v h.1 d w h.2

def body (i ins rev : Nat) (callArgs : Array Code := #[.var 3]) :=
  BRec.dispatchCode 1 #[.call rev #[.var 2],
    .letE (.call ins #[.app (.var 0) callArgs,.var 2]) (.jump i #[(1,4),(2,5)])]

theorem genericLoop {xs : List Value} {r : Option Value} {ins rev : Nat} {callArgs : Array Code}
    {R : Spec.Term → Spec.Term → Prop} {rem : Spec.Term}
    (view : HasFields prog) (bound : idx < prog.decls.size)
    (op : prog.decls[idx]!.op = .body (body idx ins rev callArgs)) (len : prog.decls[idx]!.arity = 3)
    (ib : ins < prog.decls.size) (io : Implements prog.decls[ins]!.op (.binary push))
    (rb : rev < prog.decls.size) (ro : Implements prog.decls[rev]!.op (.unary close))
    (onNil : ∀ {t rem}, Closed t → R t rem →
      Soundness.Gives (Soundness.call c.model t []) (.ctor ``List.nil []) →
      Returns c rem [] (.ctor ``List.nil []))
    (onCons : ∀ {t rem x tail v acc u w}, Closed t → Closed u → Closed w → R t rem →
      (elem.rep c).holds (x,s) u →
      Soundness.Gives (Soundness.call c.model t []) (.ctor ``List.cons [u,w]) →
      ∃ headTerm nextRem, Closed headTerm ∧ Closed nextRem ∧
        Returns c rem [] (.ctor ``List.cons [headTerm,nextRem]) ∧
        Ready c prog #[fn,v,acc,x,tail] (.app (.var 0) callArgs) ty headTerm ∧
        R w nextRem)
    (ct : Closed t) (hR : R t rem)
    (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (elem.rep c).holds (x,s) z) xs r t)
    (ok : Acc c ty goal rem acc) :
    Ready c prog #[fn,v,acc] (body idx ins rev callArgs) (.chunk ty) goal := by
  let Inv : Spec.Term × Value → Spec.Term → Prop := fun st t' => R t' st.1 ∧ Acc c ty goal st.1 st.2
  refine walkSpine (idx := 1) (frameOf := fun (st : Spec.Term × Value) v' => #[fn,v',st.2])
    (target := fun _ _ => goal) (Inv := Inv)
    view (fun _ _ => rfl) ?_ ?_ (σ := (rem,acc)) ct ⟨hR,ok⟩ layout sp
  · intro st t' ct' ⟨hR',ok'⟩ g
    exact done rb ro rfl ok' (onNil ct' hR' g)
  · intro st _ x tail t' u tl ct' hu htl ⟨hR',ok'⟩ hv hg ih
    obtain ⟨headTerm,nextRem,cHead,cNext,cell,step,hNext⟩ := onCons ct' hu htl hR' hv hg
    refine store ib io rfl ok' cHead cNext cell step fun a ha => ?_
    exact jump bound op len (by simp [moveSlots]) (ih (nextRem,a) ⟨hNext,ha⟩)

theorem loop {p q : Pattern} {xs : List Value} {r : Option Value} {ins rev : Nat}
    (view : HasFields prog) (bound : idx < prog.decls.size)
    (op : prog.decls[idx]!.op = .body (body idx ins rev)) (len : prog.decls[idx]!.arity = 3)
    (ib : ins < prog.decls.size) (io : Implements prog.decls[ins]!.op (.binary push))
    (rb : rev < prog.decls.size) (ro : Implements prog.decls[rev]!.op (.unary close))
    (spec : LoopSpec c.model .map p)
    (cb : (CallbackRep c prog (.cons elem .nil) ty).holds (fn,s) f)
    (ca : Closed a) (cb' : Closed b) (cf : Closed f) (ct : Closed t)
    (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (elem.rep c).holds (x,s) z) xs r t)
    (hn : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``List.nil []))
    (hc : Derive.run c.env c.limit [Loop.consInput] q =
      some (.ctor ``List.cons [.app (.hole 2) (.hole 5),tailPattern .map p]))
    (fresh : ∀ x y, fill (slots a b f a t x y) q = fill (slots a b f a t) q)
    (ok : Acc c ty goal (fill (slots a b f a t) q) acc) :
    Ready c prog #[fn,v,acc] (body idx ins rev) (.chunk ty) goal := by
  let R : Spec.Term → Spec.Term → Prop := fun t' rem' =>
    ∃ q', Derive.run c.env c.limit [Loop.nilInput] q' = some (.ctor ``List.nil []) ∧
      Derive.run c.env c.limit [Loop.consInput] q' =
        some (.ctor ``List.cons [.app (.hole 2) (.hole 5),tailPattern .map p]) ∧
      (∀ x y, fill (slots a b f a t' x y) q' = fill (slots a b f a t') q') ∧
      rem' = fill (slots a b f a t') q'
  refine genericLoop (R := R) view bound op len ib io rb ro ?_ ?_ ct ⟨q,hn,hc,fresh,rfl⟩ layout sp ok
  · rintro t' _ ct' ⟨q',hn',_,_,rfl⟩ g
    exact .of_gives (TraversalRule.readNil ct' ca cb' cf g hn')
  · rintro t' _ x tail v' acc' u w ct' hu hw ⟨q',_,hc',fresh',rfl⟩ hv hg
    refine ⟨.app f u, fill (slots a b f a w) p, fun x d => by rw [Spec.subst,cf,hu],
      fill_closed (TraversalRule.closedSlots ca cb' cf hw) spec.closed, ?_,
      invoke1 (frame := #[fn,v',acc',x,tail]) (j := 3) rfl rfl cb hu hv,
      ⟨p, spec.nil, spec.cons, fun _ _ => spec.fresh .., rfl⟩⟩
    have cell := run_ok (slots_closed ca cb' cf ca ct' hu hw) (ctx := c.model)
      (v := .ctor ``List.cons [.app f u,fill (slots a b f a t' u w) (tailPattern .map p)])
      (by intro i hi; obtain rfl := List.mem_singleton.mp hi; exact ⟨_,hg,fun _ => rfl⟩)
      hc' ⟨0,fun _ _ => rfl⟩
    rw [tailPattern_eq spec,fresh' u w] at cell
    exact .of_gives cell

theorem code {α β src step : Expr} {univ other : Level} {ins rev : Nat}
    (view : HasFields prog)
    (ok : Loop.detect? c.env c.limit ``List.map 2 = some .map)
    (bound : idx < prog.decls.size)
    (op : prog.decls[idx]!.op = .body (body idx ins rev)) (len : prog.decls[idx]!.arity = 3)
    (ib : ins < prog.decls.size) (io : Implements prog.decls[ins]!.op (.binary push))
    (rb : rev < prog.decls.size) (ro : Implements prog.decls[rev]!.op (.unary close))
    (update : Callback c prog Γ x step (.cons elem .nil) ty)
    (input : NatCode c prog Γ y src (.chunk elem)) :
    NatCode c prog Γ (.call idx #[x,y,.erased])
      (.app (.app (.app (.app (.const ``List.map [univ,other]) α) β) step) src) (.chunk ty) := by
  apply NatCode.ofSucc
  intro frame ρ limit bindings d st valid
  refine Realizes.evalBody bound op (by omega) ?_
  refine Arguments.cons (R := Remember prog (CallbackRep c prog (.cons elem .nil) ty))
    (term := ρ.read step) ?_ ?_
  · intro s' d eq
    exact update.sound limit bindings d s' (by
      change Produced prog s'.toMemory.constants s'.toMemory.memo
      rw [eq]; exact valid)
  intro fn s' hf
  apply Arguments.scalar (input.ready limit bindings) hf.2 (Strict.empty.push hf.1.1)
  intro v t after strict hv
  apply Arguments.erased c after strict
  intro u prev _
  refine Arguments.nil ⟨len.symm,?_⟩
  intro k
  obtain ⟨xs,r,layout,sp⟩ := Chunk.expose hv
  obtain ⟨_,p,spec,hn,hc,_⟩ := Soundness.detect_ok (ctx := c.model) ok
  exact loop view bound op len ib io rb ro spec hf.1 (ρ.read_closed α)
    (ρ.read_closed β) (ρ.read_closed step) (ρ.read_closed src) layout (sp s') hn hc
    (fun _ _ => rfl) nil k _ (by rw [countCall_constants, countCall_memo]; exact prev)

def pmapSig (elem : ScalarType) := FieldTypes.cons elem (.cons .erased .nil)

def PMapCallable (c : Refinement.Context) (p : Program) (slot : Slot) (elem ty : ScalarType) :=
  ∀ v t, (slot.rep c p).holds v t → (CallbackRep c p (pmapSig elem) ty).holds v t

theorem pmapCode {src : ScalarType} {hf fnSlot s₀ s₁ s₂ : Slot} {g : Pattern} {ins rev : Nat}
    (view : HasFields prog) (bound : idx < prog.decls.size)
    (op : prog.decls[idx]!.op = .body (body idx ins rev #[.var 3,.erased])) (len : prog.decls[idx]!.arity = 3)
    (ib : ins < prog.decls.size) (io : Implements prog.decls[ins]!.op (.binary push))
    (rb : rev < prog.decls.size) (ro : Implements prog.decls[rev]!.op (.unary close))
    (kind : src = .list elem ∨ src = .chunk elem) (cb : PMapCallable c prog fnSlot elem ty)
    (initial : PMapRule.Rule c g (PMapRule.subject e)) (childOk : PMapRule.Rule c g (PMapRule.child g)) :
    NatCode c prog [hf,.value src,fnSlot,s₀,s₁,s₂] (.call idx #[.var 3,.var 4,.erased]) e (.chunk ty) := by
  constructor
  intro frame ρ _ slots depth st valid
  have source : (src.rep c).holds (frame[4]!,st) (ρ.subst 1) := slots.valid 1 _ rfl st
  have values : (ChunkRep (elem.rep c)).holds (frame[4]!,st) (ρ.subst 1) := by
    rcases kind with rfl|rfl
    · exact source.imp_left fun ⟨xs,eq,cells⟩ => ⟨xs,none,eq.symm ▸ Chunk.Layout.plain xs,cells⟩
    · exact source
  obtain ⟨vs,r,layout,cells⟩ := Chunk.expose values
  have fnOk : (CallbackRep c prog (pmapSig elem) ty).holds (frame[3]!,st) (ρ.subst 2) :=
    cb _ _ (slots.valid 2 fnSlot rfl st)
  cases depth with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.evalBody bound op (by simp [len])
    apply BRec.forward (s := debit st) c (by simp [BRec.simple]) valid
    intro u prev
    have copy : ([Code.var 3, .var 4, .erased].map (BRec.value frame)).toArray =
        #[frame[3]!, frame[4]!, .erased] := rfl
    rw [Array.empty_append, copy, len]
    refine ⟨rfl, fun k => ?_⟩
    let R : Spec.Term → Spec.Term → Prop := fun xs' rem' =>
      ∃ pat pr, Closed pr ∧ PMapRule.Rule c g pat ∧
        (pat = PMapRule.subject e ∧ xs' = ρ.subst 1 ∧ pr = ρ.subst 0 ∨ pat = PMapRule.child g) ∧
        rem' = PMapRule.task ρ pat xs' pr
    have initR : R (ρ.subst 1) (ρ.read e) :=
      ⟨PMapRule.subject e, ρ.subst 0, ρ.closed 0, initial, .inl ⟨rfl,rfl,rfl⟩,
        (PMapRule.read ρ e .stuck .stuck).symm⟩
    refine genericLoop (R := R) view bound op len ib io rb ro ?_ ?_
      (ρ.closed 1) initR layout (cells st) nil k _
      (by rw [countCall_constants, countCall_memo]; exact prev)
    · rintro t' _ ct' ⟨pat,pr,cpr,rule,_,rfl⟩ g'
      exact rule.observeNil ct' cpr (.of_gives g')
    · rintro t' _ x tail v' acc' u' w ct' hu hw ⟨pat,pr,cpr,rule,shape,rfl⟩ hv hg
      obtain ⟨pf,pr',cpf,cpr',ret⟩ := rule.observeCons ct' cpr hu hw (.of_gives hg) shape
      refine ⟨.app (.app (ρ.subst 2) u') pf, PMapRule.task ρ (PMapRule.child g) w pr',
        fun a d => by simp only [Spec.subst,ρ.closed 2 a d,hu a d,cpf a d],
        PMapRule.task_closed ρ rule hw cpr', ret, ?_,
        ⟨_, pr', cpr', childOk, .inr rfl, rfl⟩⟩
      refine invoke (xs := #[x,.erased]) (us := [u',pf]) rfl fnOk ?_
        (.cons hu (ScalarType.restate hv) (.cons cpf (fun _ => .inl rfl) .nil))
      intro k' st'; rw [evalArgs.eq_def]; rfl

theorem mapNil {α β src step : Expr} {univ other : Level}
    (hn : Derive.run c.env c.limit [Loop.nilInput] Loop.map.start = some (.ctor ``List.nil []))
    (input : NatCode c prog Γ y src (.emptyList elem)) :
    NatCode c prog Γ y
      (.app (.app (.app (.app (.const ``List.map [univ,other]) α) β) step) src) (.emptyList ty) := by
  apply NatCode.retype _ input
  intro ρ v h
  rcases h with ⟨vs,hv,us,ret,fields⟩ | why
  · have eq : vs = #[] ∧ us = [] := by cases fields with | nil => simp_all
    obtain ⟨rfl,rfl⟩ := eq
    exact .inl ⟨#[],hv,[],.of_gives (TraversalRule.readNil (ρ.read_closed src)
      (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed step) ret.gives hn),.nil⟩
  · exact .inr why

structure Mapper (env : Decls) (Γ : List Slot) (fn : Expr)
    (elem : ScalarType) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  code : Code
  ty : ScalarType
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Callback (contextAt env p) p Γ code fn (.cons elem .nil) ty

def mapper (next : Lower env) (fn : Expr) (elem : ScalarType) (ds : DeclBuffer env)
    (direct : Option (Output env Γ fn ds)) :
    Option (Mapper env Γ fn elem ds) := do
  if let some f := direct then
    let ⟨ty,cb⟩ ← f.step? (.cons elem .nil)
    return ⟨f.decls,f.code,ty,f.grows,cb⟩
  let f ← maker (Γ := Γ) (e := fn) next ds
  match hf : f.slot with
  | .maker n tag 1 =>
    return ⟨f.decls,f.code,.record n tag (.cons elem .nil),f.grows,fun p view h => by
      have src := f.sound p view h
      rw [hf] at src
      constructor
      intro frame ρ limit bindings d st valid live
      obtain ⟨ok,prev⟩ := src.sound limit bindings d st valid live
      exact ⟨ok _ rfl,prev⟩⟩
  | _ => none

structure LoopDecls (env : Decls) (ds : DeclBuffer env) (callArgs : Array Code) where
  decls : DeclBuffer env
  idx : Nat
  ins : Nat
  rev : Nat
  grows : Extends ds decls
  linkedOk : ∀ p : Program, Extends decls (linked p) →
    idx < p.decls.size ∧ p.decls[idx]!.op = .body (body idx ins rev callArgs) ∧
    p.decls[idx]!.arity = 3 ∧
    ins < p.decls.size ∧ Implements p.decls[ins]!.op (.binary push) ∧
    rev < p.decls.size ∧ Implements p.decls[rev]!.op (.unary close) ∧
    Extends ds (linked p)

def pushDecls (name : Name) (callArgs : Array Code) (ds : DeclBuffer env) :
    LoopDecls env ds callArgs :=
  let add : Decl := ⟨``List.cons,2,3,0,.prim (.binary push),false⟩
  let rev : Decl := ⟨``List.reverse,1,1,0,.prim (.unary close),false⟩
  let ds₁ := ds.push add
  let ds₂ := ds₁.push rev
  let decl : Decl := ⟨name,3,7,0,.body (body ds₂.size ds.size ds₁.size callArgs),false⟩
  let grow := (Extends.push add).trans ((Extends.push rev).trans (.push decl))
  ⟨ds₂.push decl, ds₂.size, ds.size, ds₁.size, grow, fun _ keep => by
    obtain ⟨lt,atIndex⟩ := keep.last
    have end₂ := (Extends.push decl).trans keep
    have end₁ := (Extends.push rev).trans end₂
    exact ⟨lt, by rw [atIndex], by rw [atIndex],
      end₁.last.1, ⟨_,_,by rw [end₁.last.2]⟩,
      end₂.last.1, ⟨_,_,by rw [end₂.last.2]⟩,
      (Extends.push add).trans end₁⟩⟩

def lower (checks : ListChecks env) (next fallback : Lower env)
    (fuse : ∀ {Γ : List Slot} {ds : DeclBuffer env} (u v : Level) (α β fn xs : Expr)
      (_ : Output env Γ xs ds),
      Option (Output env Γ (.app (.app (.app (.app (.const ``List.map [u,v]) α) β) fn) xs) ds)) :
    Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.const ``List.map [u,v]) α) β) fn) src => do
    let x ← next Γ src ds
    if let some y := fuse u v α β fn src x then return y
    let general := fun _ : Unit =>
      x.bindLast fallback (.app (.app (.app (.const ``List.map [u,v]) α) β) fn)
    match hx : x.result with
    | .data (.emptyList elem) =>
      let (layouts,ty) := cachedLiteral env Γ β x.decls.layouts
      if let some (.data out) := ty then
        if nil : Derive.run (context env).env (context env).limit [Loop.nilInput] Loop.map.start =
            some (.ctor ``List.nil []) then
          return .scalar {x.decls with layouts} x.code (.emptyList out) x.grows fun p view keep =>
            mapNil nil (x.raw hx p view keep)
    | _ => pure ()
    if let .isTrue ok := checks.map.get then
      let some ⟨elem,input⟩ := x.list? | general ()
      let direct := immediate (Γ := Γ) next fn (.cons elem .nil) x.decls
      if direct.isNone && fn.isLambda && compatible fn (.cons elem .nil) &&
          !(x.result matches .data (.emptyList _)) then failure
      let some f := mapper next fn elem x.decls direct | general ()
      let lp := pushDecls ``List.map #[.var 3] f.decls
      return .scalar lp.decls (.call lp.idx #[f.code,x.code,.erased]) (.chunk f.ty)
        (x.grows.trans (f.grows.trans lp.grows)) fun p view keep => by
          obtain ⟨lt,op,len,ib,io,rb,ro,end₀⟩ := lp.linkedOk p keep
          exact code view ok lt op len ib io rb ro
            (f.valid p view end₀) (input p view (f.grows.trans end₀))
    else general ()
  | _ => fallback Γ _ ds

def pmapResult (elem : ScalarType) (fn : Slot) :
    Option {ty : ScalarType // ∀ c p, PMapCallable c p fn elem ty} := do
  match (dependent := true) fn with
  | .method first out _ =>
    let ⟨⟨actual,.data ty⟩,call⟩ ← invokeTypes (.more first out) 2 | none
    if ok : actual = pmapSig elem then
      return ⟨ty,fun _ _ _ _ cb => by
        subst actual
        exact ⟨cb.1.1,fun _ _ fields _ ok _ => call cb fields ok⟩⟩
    else none
  | .maker n tag 2 =>
    return ⟨.record n tag (pmapSig elem),fun _ _ _ _ h => h _ rfl⟩
  | _ => none

def lowerPMap (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  guard (e.isAppOfArity ``List.brecOn 5)
  match (dependent := true) Γ with
  | [_,.value src,fn,_,_,_] =>
    let ⟨elem,kind⟩ ← (show Option {ty // src = .list ty ∨ src = .chunk ty} from
      match src with
      | .list ty => some ⟨ty,.inl rfl⟩
      | .chunk ty => some ⟨ty,.inr rfl⟩
      | _ => none)
    let ⟨ty,cb⟩ ← pmapResult elem fn
    let ⟨g,initial,child⟩ ← PMapRule.check (context env) (PMapRule.subject e)
    let lp := pushDecls ``List.pmap #[.var 3,.erased] ds
    return .scalar lp.decls (.call lp.idx #[.var 3,.var 4,.erased]) (.chunk ty)
      lp.grows fun p view keep => by
        obtain ⟨lt,op,len,ib,io,rb,ro,_⟩ := lp.linkedOk p keep
        exact pmapCode (g := g) view lt op len ib io rb ro kind (cb _ _)
          ⟨initial.nil,initial.cons,initial.fixed,initial.closed⟩
          ⟨child.nil,child.cons,child.fixed,child.closed⟩
  | _ => none

end Map
end Lean.Kernel.VM.Core.Walk
