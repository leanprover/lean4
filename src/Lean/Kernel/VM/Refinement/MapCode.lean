/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.BRecRun
import all Lean.Kernel.VM.Refinement.ListDispatch
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.MapRule
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Symbolic

import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.Refinement.Symbolic
/-! Induction on the source spine for a map over an ordinary or packed list. -/
namespace Lean.Kernel.VM.Refinement.MapRule
open Lean Derive
open Soundness (Closed)
open ArrayOps (Spine)

variable {c : Context} {p : Program} {s : Store} {ρ : Locals} {t x xs h f : Spec.Term}
  {env : Array Value} {elem ty : ScalarType} {i j : Nat} {n : Name} {k tag skip len : Nat}
  {args : Array Code} {a b : Code} {v w : Value}

theorem weaken {P Q : Array Value → Store → Prop} {vs : Array Value} {as : List Code}
    (h : Arguments p env P s vs as) (imp : ∀ vs u, P vs u → Q vs u) :
    Arguments p env Q s vs as := by
  induction h with
  | nil result => exact .nil (imp _ _ result)
  | cons head _ ih => exact .cons head ih

theorem ctor (link : RecordLayout c p i n k tag skip len) (ne : len ≠ 0)
    (items : ∀ s : Store, Produced p s.constants s.memo →
      Arguments p env (fun vs u => vs.size = len ∧ Strict vs ∧ Produced p u.constants u.memo ∧
        ∀ z, (ty.rep c).holds (.ctor n tag (vs.extract skip vs.size),z) t) s #[] args.toList) :
    Ready c p env (.call i args) ty t := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    let us := List.replicate len Spec.Term.stuck
    have layout : RecordLayout c p i n k tag skip us.length := by simpa [us]
    have eq : (us.take skip).length + (us.drop skip).length = len := by
      rw [← List.length_append, List.take_append_drop]
      simp [us]
    let fields : Fields := fun vs z _ => Strict vs ∧ Produced p z.constants z.memo ∧
      (ty.rep c).holds (.ctor n tag vs,z) t
    have result := Realizes.ctor (d := d) (s := s) (args := args) (env := env)
      (fields := fields) layout.link (by rw [eq]; exact ne) (by
        rw [eq]
        apply weaken (items (debit s) valid)
        intro vs u h
        exact ⟨h.1,h.2.1.extract _,by rw [countCall_constants,countCall_memo]; exact h.2.2.1,
          h.2.2.2 _⟩) (by
        intro vs u i j d init thunk
        exact False.elim (init.1 i j thunk))
    intro live
    obtain ⟨_,_,vs,eq,_,prev,ret⟩ := result live
    rw [← eq] at ret
    exact ⟨ret,prev⟩

theorem nil (link : RecordLayout c p i ``List.nil 1 0 1 1)
    (ret : Returns c t [] (.ctor ``List.nil [])) :
    Ready c p env (.call i #[.erased]) (.chunk ty) t := by
  apply ctor link (by decide)
  intro s valid
  apply Arguments.erased c valid Strict.empty
  intro u prev strict
  exact .nil ⟨rfl,strict,prev,fun _ => .inl ⟨[],none,.nil,fun _ => .nil ret.gives⟩⟩

theorem cons (link : RecordLayout c p i ``List.cons 1 1 1 3)
    (cx : Closed x) (ct : Closed xs) (ret : Returns c t [] (.ctor ``List.cons [x,xs]))
    (head : Ready c p env a ty x) (tail : Ready c p env b (.chunk ty) xs) :
    Ready c p env (.call i #[.erased,a,b]) (.chunk ty) t := by
  apply ctor link (by decide)
  intro s valid
  apply Arguments.erased c valid Strict.empty
  intro u pu su
  apply Arguments.scalar head pu su
  intro v z pz sz hv
  apply Arguments.scalar tail pz sz
  intro w y py sy hw
  obtain ⟨vs,r,layout,cells⟩ := Chunk.expose hw
  exact .nil ⟨rfl,sy,py,fun _ => .inl ⟨v::vs,r,.cons rfl layout,fun s =>
    .cons (ScalarType.restate hv s) cx ct ret.gives (cells s)⟩⟩

def signature (elem : ScalarType) := FieldTypes.cons elem (.cons .erased .nil)

def Omitted (p : Program) (a : Code) := a = .erased ∨ Unavailable p a

theorem Omitted.ready (er : Omitted p a) : Ready c p env a .erased t := by
  rcases er with rfl | unk
  · intro d s valid
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d => rw [eval.eq_def]; apply Realizes.tick; exact fun _ => ⟨.inl rfl,valid⟩
  · exact unk c .erased env t

theorem callback (er : Omitted p a) (fn : ∀ s, (CallbackRep c p (signature elem) ty).holds (env[i]!,s) f)
    (head : ∀ s, (elem.rep c).holds (env[j]!,s) x) (cx : Closed x) (ch : Closed h) :
    Ready c p env (.app (.var i) #[.var j,a]) ty (.app (.app f x) h) := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_app]
    apply Realizes.tick
    have function : Realizes (Remember p (CallbackRep c p (signature elem) ty))
        (debit s) (eval p d env (.var i)) f := by
      cases d with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ d => exact Realizes.var ⟨fn _,valid⟩
    refine Realizes.bind function (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
    intro v u hv live
    rw [bind_eq] at live ⊢
    let args : Array Code := #[.var j,a]
    have values : Arguments p env (fun vs t => Produced p t.constants t.memo ∧
        RecordFields c ((signature elem).reps c) vs.toList [x,h]) u #[] args.toList := by
      have arg : Ready c p env (.var j) elem x := by
        intro k t prev
        cases k with
        | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
        | succ k => exact Realizes.var ⟨head _,prev⟩
      apply Arguments.scalar arg hv.2 .empty
      intro y a₁ prev hs hy
      apply Arguments.scalar (er.ready (t := h)) prev hs
      intro z a₂ prev _ hz
      exact .nil ⟨prev,.cons cx (ScalarType.restate hy) (.cons ch (ScalarType.restate hz) .nil)⟩
    obtain ⟨prev,fields⟩ := Realizes.evalArgs (d := d) (args := args) values
      ((NoRefuel.apply _ _ _ _).start live)
    exact hv.1.2 _ _ fields _ prev d live

variable {fn pr : Value}

def frame (fn v pr : Value) := #[Value.erased,.erased,.erased,fn,v,.erased,pr]
def body (no yes : Code) := BRec.dispatchCode 4 #[no,yes]

theorem invoke (bound : i < p.decls.size) (entry : p.decls[i]!.op = .body a)
    (arity : p.decls[i]!.arity = 7) (simple : ∀ x ∈ args.toList, BRec.simple x)
    (copies : (args.toList.map (BRec.value env)).toArray = frame fn v pr)
    (call : Ready c p (frame fn v pr) a ty t) :
    Ready c p env (.call i args) ty t := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.evalBody bound entry (by simp [arity])
    apply BRec.forward (s := debit s) c simple valid
    intro u prev
    rw [Array.empty_append,copies,arity]
    exact ⟨rfl,fun k => call k _ (by rwa [countCall_constants,countCall_memo])⟩

def start (i : Nat) := Code.call i #[.erased,.erased,.erased,.var 3,.var 4,.erased,.var 5]
def step (i : Nat) (pr : Code) := Code.call i #[.var 0,.var 1,.var 2,.var 3,.var 8,.erased,pr]
def map (i n k : Nat) (a b : Code) := body (.call n #[.erased])
  (.call k #[.erased,.app (.var 3) #[.var 7,a],step i b])

structure Link (c : Context) (p : Program) (i n k : Nat) (a b : Code) : Prop where
  left : Omitted p a
  right : Omitted p b
  bound : i < p.decls.size
  op : p.decls[i]!.op = .body (map i n k a b)
  arity : p.decls[i]!.arity = 7
  empty : RecordLayout c p n ``List.nil 1 0 1 1
  full : RecordLayout c p k ``List.cons 1 1 1 3

variable {vs : List Value} {r : Option Value} {pat g : Pattern} {e : Expr}

theorem task_closed (ρ : Locals) (rule : Rule c g pat) (cx : Closed xs) (ch : Closed h) :
    Closed (task ρ (child g) xs h) := by
  have cl := Soundness.fill_closed (inputs_closed (ρ := ρ) cx ch
    (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)) rule.closed
  intro a d
  simp only [task,child,recur,Soundness.fill,Spec.subst,cl a d]
  change ((Spec.Term.proj _ _ (.app _ (Spec.subst xs a d))).app (Spec.subst h a d)) = _
  rw [cx a d,ch a d]
  rfl

theorem loop (fields : FieldRules p) (link : Link c p i j k a b)
    (callbackOk : ∀ z, (CallbackRep c p (signature elem) ty).holds (fn,z) (ρ.subst 2))
    (recurse : Rule c g (child g)) (layout : Chunk.Layout v vs r)
    (read : Spine c.model (fun x u => (elem.rep c).holds (x,s) u) vs r xs)
    (rule : Rule c g pat) (cx : Closed xs) (ch : Closed h)
    (shape : pat = MapRule.subject e ∧ xs = ρ.subst 1 ∧ h = ρ.subst 0 ∨ pat = child g) :
    Ready c p (frame fn v pr) (map i j k a b) (.chunk ty) (task ρ pat xs h) := by
  induction layout generalizing pat xs h pr with
  | nil =>
    cases read with
    | nil hg =>
      apply BRec.dispatchList fields.stuck fields.chunk (x := .ctor ``List.nil 0 #[]) rfl (.inl rfl)
      · intro _
        exact nil link.empty (rule.observeNil cx ch (.of_gives hg))
      · intro _ _ eq; cases eq
  | blocked why =>
    exact BRec.dispatchList fields.stuck fields.chunk (x := .stuck why) rfl (.inr (.inr ⟨_,rfl⟩)) (by intro eq; cases eq)
      (by intro _ _ eq; cases eq)
  | @cons hd vs w tail r view _ ih =>
    cases read with
    | @cons _ _ _ _ x t hx c1 c2 hg rest =>
      apply BRec.dispatchList fields.stuck fields.chunk (x := w) rfl (.inr (.inl ⟨hd,tail,view⟩))
      · intro eq; subst w; cases view
      · intro head last eq
        have both : #[hd,tail] = #[head,last] := (Value.ctor.inj (view.symm.trans eq)).2.2
        simp at both
        obtain ⟨rfl,rfl⟩ := both
        obtain ⟨pf,pr',cp,cr,ret⟩ := rule.observeCons cx ch c1 c2 (.of_gives hg) shape
        refine cons link.full ?_ (task_closed ρ rule c2 cr) ret ?_ ?_
        · intro a d
          simp only [Spec.subst,ρ.closed _ a d,c1 a d,cp a d]
        · refine callback (elem := elem) link.left ?_ ?_ c1 cp
          · exact callbackOk
          · exact ScalarType.restate hx
        · intro d u valid
          cases d with
          | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
          | succ d =>
            apply Realizes.evalBody link.bound link.op (by simp [link.arity])
            refine BRec.forwardPrefix (s := debit u) (args := [.var 0,.var 1,.var 2,.var 3,.var 8,.erased])
              (tail := [b]) c (by simp [BRec.simple]) valid ?_
            intro z prev
            apply Arguments.cons (R := Remember p (ScalarType.erased.rep c)) (term := pr')
            · intro y l eq
              apply link.right.ready
              change Produced p y.toMemory.constants y.toMemory.memo
              rwa [eq]
            · intro pr'' y hy
              exact .nil ⟨link.arity.symm,fun l => ih (pr := pr'') rest recurse c2 cr (.inr rfl) l _
                (by rw [countCall_constants,countCall_memo]; exact hy.2)⟩

def Callable (c : Context) (p : Program) (slot : Slot) (elem ty : ScalarType) :=
  ∀ v t, (slot.rep c p).holds v t → (CallbackRep c p (signature elem) ty).holds v t

theorem direct {src : ScalarType} {hf fn s₀ s₁ s₂ : Slot}
    (fields : FieldRules p) (link : Link c p i j k a b)
    (kind : src = .list elem ∨ src = .chunk elem) (cb : Callable c p fn elem ty)
    (initial : Rule c g (MapRule.subject e)) (childOk : Rule c g (child g)) :
    NatCode c p [hf,.value src,fn,s₀,s₁,s₂] (start i) e (.chunk ty) := by
  constructor
  intro env ρ _ slots depth s valid
  have source : (src.rep c).holds (env[4]!,s) (ρ.subst 1) := slots.valid 1 _ rfl s
  have values : (ChunkRep (elem.rep c)).holds (env[4]!,s) (ρ.subst 1) := by
    rcases kind with rfl|rfl
    · exact source.imp_left fun ⟨xs,eq,cells⟩ => ⟨xs,none,eq.symm ▸ Chunk.Layout.plain xs,cells⟩
    · exact source
  obtain ⟨vs,r,layout,cells⟩ := Chunk.expose values
  have fnOk : ∀ z, (CallbackRep c p (signature elem) ty).holds (env[3]!,z) (ρ.subst 2) :=
    fun z => cb _ _ (slots.valid 2 fn rfl z)
  have ready := loop (pr := env[5]!) fields link fnOk childOk layout (cells s) initial
    (ρ.closed 1) (ρ.closed 0) (.inl ⟨rfl,rfl,rfl⟩)
  have eq : task ρ (MapRule.subject e) (ρ.subst 1) (ρ.subst 0) = ρ.read e := read ρ e _ _
  rw [← eq]
  exact invoke (args := #[.erased,.erased,.erased,.var 3,.var 4,.erased,.var 5]) (env := env)
    link.bound link.op link.arity (by simp [BRec.simple]) rfl ready depth s valid

end Lean.Kernel.VM.Refinement.MapRule
