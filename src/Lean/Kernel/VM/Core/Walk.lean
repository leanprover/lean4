/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.CompilerBase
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
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Compile list traversals as loops over a captured function and the remaining list. -/

namespace Lean.Kernel.VM.Core.Walk
open Lean Derive Refinement
open Soundness (Closed slots slots_closed fill run_ok LoopSpec tailPattern tailPattern_eq)
open ArrayOps (Spine)

variable {c : Refinement.Context} {a b f z t u : Spec.Term} {v init fn : Value}
  {prog : Program} {s : Store} {ty elem : ScalarType} {Γ : List Slot}
  {args : FieldTypes} {frame : Array Value} {idx : Nat} {x y : Code}
  {env : Decls} {e : Expr}

theorem callback {first : FieldTypes} {out : MethodResult}
    (h : Parameter c prog Γ x e (.method first out))
    (invoke : Invokes args (.more first out) (.data ty)) :
    Callback c prog Γ x e args ty := by
  constructor
  intro frame ρ limit bindings d st valid live
  obtain ⟨cb,hv⟩ := h.sound limit bindings d st valid live
  exact ⟨⟨cb.1.1,fun _ _ fields _ ok _ => invoke cb fields ok⟩,hv⟩

def step? {ds : DeclBuffer env} (x : Output env Γ e ds) (types : FieldTypes) :
    Option { ty // ∀ p : Program, HasFields p → Extends x.decls (linked p) →
      Callback (contextAt env p) p Γ x.code e types ty } := do
  match hf : x.result with
  | .data _ => none
  | .more first out =>
    let ⟨⟨actual,.data ty⟩,call⟩ ← invokeTypes (.more first out) (Cases.count types) | none
    let ⟨joined,_,w⟩ ← Widen.commonFields actual types
    if ok : joined = actual then
      return ⟨ty,fun p view h => by
        have cb := x.sound p view h
        rw [hf] at cb
        subst joined
        exact callback cb fun fn fields valid => call fn (w _ _ _ fields) valid⟩
    else none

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

abbrev params (ty elem : ScalarType) : FieldTypes := .cons ty (.cons elem .nil)

def fold (i : Nat) :=
  BRec.dispatchCode 2 #[.var 1,
    .letE (.app (.var 0) #[.var 1,.var 3]) (.jump i #[(1,5),(2,4)])]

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
  induction layout generalizing t q z init w with
  | blocked why =>
    exact dispatch view rfl (.inr (.inr ⟨why,rfl⟩)) (by nofun) (by intro x y h; contradiction)
  | nil =>
    cases sp with
    | nil g =>
      refine dispatch (v := .ctor ``List.nil 0 #[]) view rfl (.inl rfl) (fun _ => ?_) ?_
      case refine_2 =>
        intro x y h
        change Value.ctor ``List.nil 0 #[] = _ at h
        cases h
      refine observe (read (idx := 1) rfl acc) ?_
      intro value ret
      refine Returns.of_gives (run_ok (slots_closed ca cb' cf cz ct cs cs) ?_ nil ret.gives)
      intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact ⟨_,g,fun _ => rfl⟩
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
      have updated : Closed (.app (.app f z) u) := by
        intro y i
        simp only [Spec.subst,cf y i,cz y i,hu y i]
      rw [← fresh u w]
      refine bind (invoke (xs := #[init,x]) (us := [z,u]) rfl cb ?_
        (.cons cz (ScalarType.restate acc) (.cons hu (ScalarType.restate hv) .nil))) ?_
      · intro k st
        rw [evalArgs.eq_def]
        rfl
      intro new st h
      have next := ih updated hw h rest spec.nil spec.cons (fun _ _ => spec.fresh ..)
      refine observe (jump bound op len ?_ next) ?_
      · simp [moveSlots]
      intro value ret
      refine Returns.of_gives (run_ok (slots_closed ca cb' cf cz ct hu hw) ?_ cons ?_)
      · intro i hi
        obtain rfl := List.mem_singleton.mp hi
        exact ⟨_,hg,fun _ => rfl⟩
      · rw [Soundness.job, tailPattern_eq spec]
        exact ret.gives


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
      rw [eq]
      exact valid)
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

-- Only invoking the returned function compiles the callback.
def selectFold (u v : Level) (α β fn : Expr) {acc src : Expr} {ds : DeclBuffer env}
    (ok : Loop.detect? (context env).env (context env).limit ``List.foldl 2 = some .foldl)
    (next : Lower env) (y : Output env Γ src ds) (x : Output env Γ acc y.decls) :
    Option (Unit → Option (Output env Γ
      (.app (.app (.app (.app (.app (.const ``List.foldl [u,v]) α) β) fn) acc) src) ds)) := do
  let ⟨elem, input⟩ ← y.list?
  let ⟨ty, init⟩ ← evidence x.data?
  return fun _ => do
    let f ← immediate (Γ := Γ) next fn (params ty elem) x.decls
    let ⟨ret, cb⟩ ← step? f (params ty elem)
    let ⟨cast⟩ ← Widen.into ret ty
    let decl : Decl := ⟨``List.foldl,3,7,0,.body (fold f.decls.size),false⟩
    return .scalar (f.decls.push decl) (.call f.decls.size #[f.code,x.code,y.code]) ty
      (y.grows.trans (x.grows.trans (f.grows.trans (.push decl)))) fun p view hp => by
        obtain ⟨lt,atIndex⟩ := hp.last
        have before := (Extends.push decl).trans hp
        exact foldCode view ok lt (by rw [atIndex]) (by rw [atIndex]) (cast.callback (cb p view before))
          (x.data init p view (f.grows.trans before)) (input p view (x.grows.trans (f.grows.trans before)))

end Lean.Kernel.VM.Core.Walk
