/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Walk
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Definition
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Constants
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

/-! Compile `List.map` and `List.pmap` as tail-recursive loops with a reversed accumulator. -/

namespace Lean.Kernel.VM.Core.Walk.Map
open Lean Derive Refinement
open Soundness (Closed slots slots_closed fill fill_closed run_ok LoopSpec tailPattern tailPattern_eq)
open ArrayOps (Spine)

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

variable {c : Refinement.Context} {ρ : Locals} {g pat : Pattern} {e : Expr} {xs x t pr : Spec.Term}

theorem inputs_closed (a : Closed xs) (b : Closed pr) (d : Closed x) (f : Closed t) :
    ∀ i, Closed (inputs ρ xs pr x t i) := by
  intro i
  unfold inputs
  split <;> first | assumption | exact ρ.closed _

theorem Rule.stable (r : Rule c g pat) (ρ : Locals) (xs pr x t : Spec.Term) :
    fill (inputs ρ xs pr x t) g = fill (fun i => ρ.subst (i-6)) g := by
  rw [← r.fixed, Soundness.fill_replace, Soundness.fill_replace]
  congr 1; funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem read (ρ : Locals) (e : Expr) (x t : Spec.Term) :
    fill (inputs ρ (ρ.subst 1) (ρ.subst 0) x t) (subject e) = ρ.read e := by
  rw [subject,Soundness.fill_replace]
  unfold Locals.read
  let σ := inputs ρ (ρ.subst 1) (ρ.subst 0) x t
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
    (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)) rule.closed
  intro a d
  simp only [task,child,recur,fill,Spec.subst,cl a d]
  change ((Spec.Term.proj _ _ (.app _ (Spec.subst xs a d))).app (Spec.subst pr a d)) = _
  rw [cx a d,ch a d]; rfl

theorem Rule.observeNil (r : Rule c g pat) (a : Closed xs) (b : Closed pr)
    (ret : Returns c xs [] (.ctor ``List.nil [])) :
    Returns c (task ρ pat xs pr) [] (.ctor ``List.nil []) := by
  refine Returns.of_gives (run_ok (inputs_closed a b (by intro _ _; rfl) (by intro _ _; rfl)) ?_
    r.nil ⟨0,fun _ _ => rfl⟩)
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact ⟨_,ret.gives,fun _ => rfl⟩

theorem Rule.observeCons (r : Rule c g pat) (a : Closed xs) (b : Closed pr) (d : Closed x)
    (f : Closed t) (ret : Returns c xs [] (.ctor ``List.cons [x,t]))
    (shape : pat = subject e ∧ xs = ρ.subst 1 ∧ pr = ρ.subst 0 ∨ pat = child g) :
    ∃ h k, Closed h ∧ Closed k ∧ Returns c (task ρ pat xs pr) []
      (.ctor ``List.cons [.app (.app (ρ.subst 2) x) h, task ρ (child g) t k]) := by
  let σ := inputs ρ xs pr x t
  have eq : task ρ pat xs pr = fill σ pat := by
    rcases shape with ⟨rfl,rfl,rfl⟩ | rfl
    · exact (read ρ e _ _).trans (read ρ e x t).symm
    · unfold task child recur σ
      simp only [fill,r.stable]; rfl
  obtain ⟨h,k,ch,ck,hk⟩ := r.cons
  have cl := inputs_closed (ρ := ρ) a b d f
  refine ⟨fill σ h,fill σ k,fill_closed cl ch,fill_closed cl ck,?_⟩
  rw [eq]
  refine Returns.of_gives (run_ok cl ?_ hk ?_)
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · unfold next task child recur
    simp only [Soundness.job,List.map_cons,List.map_nil,fill,σ,r.stable]
    exact ⟨0,fun _ _ => rfl⟩

end PMapRule

variable {c : Refinement.Context} {a b f z t u : Spec.Term} {v init fn : Value}
  {prog : Program} {s : Store} {ty elem : ScalarType} {Γ : List Slot}
  {args : FieldTypes} {frame : Array Value} {idx : Nat} {x y : Code}
  {env : Decls} {e : Expr}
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
  intro k s w h
  cases k with
  | zero => exact .inr ⟨_,rfl⟩
  | succ k => exact h

theorem dead (why : Name) : Acc c ty goal t (.stuck why) := by
  refine ⟨by nofun,?_⟩
  intro k s w h
  cases k <;> exact .inr ⟨_,rfl⟩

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
        have hcell : (ChunkRep (ty.rep c)).holds (push v w,st) t :=
          .inl ⟨_,r,.cons rfl layout,fun s => .cons (ScalarType.restate head s) hu ht cell.gives (sp s)⟩
        exact ok.2 k st (push v w) hcell

theorem get (slot : frame[idx]! = acc) (ok : Acc c ty goal t acc)
    {d : Nat} (valid : Produced prog s.constants s.memo) :
    Realizes (Remember prog (pred c (Acc c ty goal t))) s
      (demand prog d frame (.var idx)) .stuck := by
  cases d with
  | zero => rw [demand.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [demand.eq_def]
    simp only [slot]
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
    intro v s' h
    change Acc c ty goal t v at h
    unfold unaryResult
    split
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
    rw [eval_letE]
    apply Realizes.tick
    have rhs : Realizes (Remember prog (pred c (Acc c ty goal tail))) (debit st)
        (eval prog d frame (.call idx #[x,.var 2])) .stuck := by
      cases d with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ d =>
        exact Realizes.binaryPrim valid bound op
          (fun _ h => Realizes.demandOfEval (ty := ty) h head)
          (fun _ h => get slot ok h) (fun _ _ _ _ val h => cons h hu ht cell val)
    refine Realizes.bind rhs (fun _ => .eval _ _ _ _) ?_
    intro v w h
    exact ih v h.1 d w h.2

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
  induction layout generalizing t rem acc with
  | blocked why =>
    exact dispatch view rfl (.inr (.inr ⟨why,rfl⟩)) (by nofun) (by intro x y h; contradiction)
  | nil =>
    cases sp with
    | nil g =>
      refine dispatch (v := .ctor ``List.nil 0 #[]) view rfl (.inl rfl) (fun _ => ?_) ?_
      · exact done rb ro rfl ok (onNil ct hR g)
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
      obtain ⟨headTerm,nextRem,cHead,cNext,cell,step,hNext⟩ := onCons ct hu hw hR hv hg
      refine store ib io rfl ok cHead cNext cell step ?_
      intro a ha
      exact jump bound op len (by simp [moveSlots]) (ih hw hNext rest ha)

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
  · rintro t' _ x tail v acc u w ct' hu hw ⟨q',_,hc',fresh',rfl⟩ hv hg
    refine ⟨.app f u, fill (slots a b f a w) p, fun x d => by rw [Spec.subst,cf,hu],
      fill_closed (TraversalRule.closedSlots ca cb' cf hw) spec.closed, ?_, ?_,
      ⟨p, spec.nil, spec.cons, fun _ _ => spec.fresh .., rfl⟩⟩
    · have cell := run_ok (slots_closed ca cb' cf ca ct' hu hw) (ctx := c.model)
        (v := .ctor ``List.cons [.app f u,fill (slots a b f a t' u w) (tailPattern .map p)])
        (by
          intro i hi
          obtain rfl := List.mem_singleton.mp hi
          exact ⟨_,hg,fun _ => rfl⟩) hc' ⟨0,fun _ _ => rfl⟩
      rw [tailPattern_eq spec,fresh' u w] at cell
      exact .of_gives cell
    · refine invoke (xs := #[x]) (us := [u]) rfl cb ?_ (.cons hu (ScalarType.restate hv) .nil)
      intro k st
      rw [evalArgs.eq_def]
      rfl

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
      rw [eq]
      exact valid)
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
    · rintro t' _ x tail v acc u' w ct' hu hw ⟨pat,pr,cpr,rule,shape,rfl⟩ hv hg
      obtain ⟨pf,pr',cpf,cpr',ret⟩ := rule.observeCons ct' cpr hu hw (.of_gives hg) shape
      refine ⟨.app (.app (ρ.subst 2) u') pf, PMapRule.task ρ (PMapRule.child g) w pr',
        fun a d => by simp only [Spec.subst,ρ.closed 2 a d,hu a d,cpf a d],
        PMapRule.task_closed ρ rule hw cpr', ret, ?_,
        ⟨_, pr', cpr', childOk, .inr rfl, rfl⟩⟩
      refine invoke (xs := #[x,.erased]) (us := [u',pf]) rfl fnOk ?_
        (.cons hu (ScalarType.restate hv) (.cons cpf (fun _ => .inl rfl) .nil))
      intro k' st'
      rw [evalArgs.eq_def]
      rfl

theorem mapNil {α β src step : Expr} {univ other : Level}
    (hn : Derive.run c.env c.limit [Loop.nilInput] Loop.map.start = some (.ctor ``List.nil []))
    (input : NatCode c prog Γ y src (.emptyList elem)) :
    NatCode c prog Γ y
      (.app (.app (.app (.app (.const ``List.map [univ,other]) α) β) step) src) (.emptyList ty) := by
  apply NatCode.retype _ input
  intro ρ v h
  rcases h with ⟨vs,hv,us,ret,fields⟩ | why
  · have eq : vs = #[] ∧ us = [] := by
      cases fields with
      | nil => simp_all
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
    let ⟨ty,cb⟩ ← step? f (.cons elem .nil)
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
      -- A compatible lambda has already attempted its body at the required
      -- element layout. An empty input can still discard the callback.
      if direct.isNone && fn.isLambda && compatible fn (.cons elem .nil) &&
          !(x.result matches .data (.emptyList _)) then failure
      let some f := mapper next fn elem x.decls direct | general ()
      let add : Decl := ⟨``List.cons,2,3,0,.prim (.binary push),false⟩
      let rev : Decl := ⟨``List.reverse,1,1,0,.prim (.unary close),false⟩
      let ds₁ := f.decls.push add
      let ds₂ := ds₁.push rev
      let decl : Decl := ⟨``List.map,3,7,0,.body (body ds₂.size f.decls.size ds₁.size),false⟩
      return .scalar (ds₂.push decl) (.call ds₂.size #[f.code,x.code,.erased]) (.chunk f.ty)
        (x.grows.trans (f.grows.trans ((Extends.push _).trans ((Extends.push _).trans (.push decl)))))
        fun p view keep => by
          obtain ⟨lt,atIndex⟩ := keep.last
          have end₂ := (Extends.push decl).trans keep
          have end₁ := (Extends.push rev).trans end₂
          have end₀ := (Extends.push add).trans end₁
          exact code view ok lt (by rw [atIndex]) (by rw [atIndex])
            end₁.last.1 ⟨_,_,by rw [end₁.last.2]⟩ end₂.last.1 ⟨_,_,by rw [end₂.last.2]⟩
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
    let add : Decl := ⟨``List.cons,2,3,0,.prim (.binary push),false⟩
    let rev : Decl := ⟨``List.reverse,1,1,0,.prim (.unary close),false⟩
    let ds₁ := ds.push add
    let ds₂ := ds₁.push rev
    let decl : Decl := ⟨``List.pmap,3,7,0,.body (body ds₂.size ds.size ds₁.size #[.var 3,.erased]),false⟩
    return .scalar (ds₂.push decl) (.call ds₂.size #[.var 3,.var 4,.erased]) (.chunk ty)
      ((Extends.push _).trans ((Extends.push _).trans (.push decl))) fun p view keep => by
        obtain ⟨lt,atIndex⟩ := keep.last
        have end₂ := (Extends.push decl).trans keep
        have end₁ := (Extends.push rev).trans end₂
        exact pmapCode (g := g) view lt (by rw [atIndex]) (by rw [atIndex])
          end₁.last.1 ⟨_,_,by rw [end₁.last.2]⟩ end₂.last.1 ⟨_,_,by rw [end₂.last.2]⟩
          kind (cb _ _)
          ⟨initial.nil,initial.cons,initial.fixed,initial.closed⟩
          ⟨child.nil,child.cons,child.fixed,child.closed⟩
  | _ => none

end Lean.Kernel.VM.Core.Walk.Map
