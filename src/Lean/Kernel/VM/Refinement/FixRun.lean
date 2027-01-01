/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.FixRules
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Refinement.Partial
import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Symbolic

/-!
Run the body once per unit of fuel, retaining the recursive hypothesis
as a callback. At zero the callback is stuck and can only be ignored.
-/

namespace Lean.Kernel.VM.Refinement.Fix
open Lean
open Soundness (Closed)

def domain (α : ScalarType) := FieldTypes.cons α .nil
def recursive (α : ScalarType) := FieldTypes.cons α (.cons .erased .nil)
def signature (α β : ScalarType) := FieldTypes.cons α (.callback (recursive α) β .nil)

structure Link (p : Program) (i j : Nat) : Prop where
  bound : i < p.decls.size
  op : p.decls[i]!.op = .body (fixLoop i j) ∨ p.decls[i]!.op = .body (.memo i (fixLoop i j))
  arity : p.decls[i]!.arity = 3
  stop : Unavailable p (.call j #[])

def Accept {c : Context} (p : Program) (env : Array Value) (x : Code) (P : ValueRep c) (u : Spec.Term) :=
  ∀ d s, Produced p s.constants s.memo → Realizes (Remember p P) s (eval p d env x) u

variable {c : Context} {p : Program} {s : Store} {env xs : Array Value}
  {α β : ScalarType} {t u x f h a b : Spec.Term} {P : ValueRep c}
  {i j k : Nat} {e : Code} {v fn : Value} {go : Derive.Pattern}

theorem Link.expose (link : Link p i j) :
    ∃ body, p.decls[i]!.op = .body body ∧
      ∀ {c : Context} {env β t}, Ready c p env (fixLoop i j) β t → Ready c p env body β t := by
  rcases link.op with direct | cached
  · exact ⟨_,direct,fun x => x⟩
  refine ⟨_,cached,?_⟩
  intro c env β t ok d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d => exact Realizes.memo valid ⟨link.bound,cached⟩ ok β.independent

theorem Accept.push {cs : List Code} {post : Array Value → Store → Prop}
    (arg : Accept p env e P t) (valid : Produced p s.constants s.memo)
    (tail : ∀ v w, P.holds (v,w) t → Produced p w.constants w.memo →
      Arguments p env post w (xs.push v) cs) : Arguments p env post s xs (e::cs) := by
  refine Arguments.cons (R := Remember p P) (term := t) ?_ (fun _ _ h => tail _ _ h.1 h.2)
  intro w d eq
  apply arg
  change Produced p w.toMemory.constants w.toMemory.memo
  rwa [eq]

theorem slot {n : Nat} (ok : ∀ s, P.holds (env[n]!,s) t) :
    Accept p env (.var n) P t := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ _ => exact Realizes.var ⟨ok _,valid⟩

def field (c : Context) (α β : ScalarType) :=
  FunctionRep c ((recursive α).reps c) ((MethodResult.data β).rep c)

theorem arm
    (step : ∀ s, (CallbackRep c p (signature α β) β).holds (env[0]!,s) f)
    (cx : Closed x) (input : ∀ s, (α.rep c).holds (env[2]!,s) x)
    (ct : Closed t) (cb : Accept p env e (field c α β) t) :
    Ready c p env (.app (.var 0) #[.var 2,e]) β (.app (.app f x) t) := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_app]
    apply Realizes.tick
    refine Realizes.bind (slot step d _ valid)
      (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
    intro fn u hf live
    rw [bind_eq] at live ⊢
    have vals : Arguments p env (fun vs t' => Produced p t'.constants t'.memo ∧
        RecordFields c ((signature α β).reps c) vs.toList [x,t]) u #[] [.var 2,e] := by
      refine (slot input).push hf.2 ?_
      intro v w hx prev
      refine cb.push prev ?_
      intro a z ha valid
      exact .nil ⟨valid,.cons cx (ScalarType.restate hx) (.cons ct (fun _ => ha) .nil)⟩
    obtain ⟨prev,args⟩ := Realizes.evalArgs (d := d) (args := #[.var 2,e]) vals
      ((NoRefuel.apply _ _ _ _).start live)
    exact hf.1.2 _ _ args _ prev d live

theorem last (link : Link p i j) :
    Accept p env (.call j #[]) (field c α β) t := by
  intro d s valid live
  have res := link.stop c .bottom env t d s valid live
  refine ⟨?_,res.2⟩
  obtain ⟨reason,eq⟩ := res.1
  generalize eval p d env (.call j #[]) s = pair at eq ⊢
  obtain ⟨v,u⟩ := pair
  change v = .stuck reason at eq
  subst v
  exact ⟨fun _ h => by contradiction,fun _ _ => ⟨Callback.stuck,.stuck _⟩⟩

theorem recursiveArg {g : Spec.Term} (cg : Closed g) (program : c.program = some p)
    (link : Link p i j)
    (ih : ∀ v y, Closed y → (∀ s, (α.rep c).holds (v,s) y) →
      Ready c p #[fn,.nat k,v] (fixLoop i j) β (.app (.app g (lit (k+1))) y)) :
    Accept p #[fn,.nat (k+1),v,.nat k] (.lam 2 (.call i #[.var 0,.var 3,.var 4]))
      (field c α β) (continuation g (k+1)) := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval.eq_def]
    apply Realizes.tick
    intro _
    refine ⟨⟨fun _ h => by contradiction,?_⟩,valid⟩
    intro p' program'
    obtain rfl := Option.some.inj (program.symm.trans program')
    refine ⟨⟨fun _ h => by contradiction,?_⟩,.fn _ _⟩
    rintro ⟨ys⟩ us args w prev d
    change RecordFields c [α.rep c,ScalarType.erased.rep c] ys us at args
    cases args with
    | @cons _ yv _ y _ _ cy item rest =>
      cases rest with
      | @cons _ hv _ prf _ _ _ _ endArgs =>
        cases endArgs
        refine Realizes.expand ?_ (continuation_beta cg cy)
        refine Realizes.applySaturated (p := p) (xs := #[yv,hv]) (env := #[fn,.nat (k+1),v,.nat k]) (body := .call i #[.var 0,.var 3,.var 4]) ?_ ?_
        · intro h; contradiction
        intro l
        obtain ⟨body,op,wrap⟩ := link.expose
        refine Realizes.evalBody link.bound op (by simp [link.arity]) ?_
        refine BRec.forwardPrefix (args := [.var 0,.var 3,.var 4]) (tail := []) c ?_ prev ?_
        · intro a ha
          simp at ha
          rcases ha with rfl|rfl|rfl <;> rfl
        intro z done
        refine .nil ⟨by simp [link.arity],fun _ => wrap (ih _ _ cy item) _ _ ?_⟩
        rwa [countCall_constants, countCall_memo]

theorem loop
    (fields : FieldRules p) (program : c.program = some p)
    (link : Link p i j) (rules : Rules c go)
    (ca : Closed a) (cb : Closed b) (ch : Closed h) (cf : Closed f)
    (step : ∀ s, (CallbackRep c p (signature α β) β).holds (fn,s) f)
    (cx : Closed x) (input : ∀ s, (α.rep c).holds (v,s) x) :
    Ready c p #[fn,.nat k,v] (fixLoop i j) β
      (.app (.app f x) (continuation (fixed go a b h f) k)) := by
  have cg := rules.closed ca cb ch cf
  induction k generalizing x v with
  | zero =>
    unfold fixLoop
    refine BRec.casesNatAt (x := .nat 0) fields rfl (.inl ⟨0,rfl⟩) ?_ ?_
    · intro _
      exact arm step cx input (continuation_closed cg) (last link)
    · intro i eq; cases eq
  | succ k ih =>
    unfold fixLoop
    refine BRec.casesNatAt (x := .nat (k+1)) fields rfl (.inl ⟨_,rfl⟩) ?_ ?_
    · intro eq; cases eq
    · intro j eq
      obtain rfl := Nat.succ.inj (Value.nat.inj eq)
      apply arm step cx input (continuation_closed cg)
      apply recursiveArg cg program link
      intro v y cy val
      exact BRec.observes (ih cy val) (rules.next ca cb ch cf cy)

theorem measure
    (arg : ∀ s, (CallbackRep c p (domain α) .nat).holds (env[2]!,s) h)
    (cx : Closed x) (input : ∀ s, (α.rep c).holds (env[4]!,s) x) :
    Accept p env (.app (.var 2) #[.var 4]) (NatRep c) (.app h x) := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_app]
    apply Realizes.tick
    refine Realizes.bind (slot arg d _ valid)
      (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
    intro fn u hf live
    rw [bind_eq] at live ⊢
    have vals : Arguments p env (fun vs t' => Produced p t'.constants t'.memo ∧
        RecordFields c ((domain α).reps c) vs.toList [x]) u #[] [.var 4] := by
      refine (slot input).push hf.2 ?_
      intro v w hx prev
      exact .nil ⟨prev,.cons cx (ScalarType.restate hx) .nil⟩
    obtain ⟨prev,args⟩ := Realizes.evalArgs (d := d) (args := #[.var 4]) vals
      ((NoRefuel.apply _ _ _ _).start live)
    exact hf.1.2 _ _ args _ prev d live

theorem run {δ : ScalarType} (limit : EnoughBytes c)
    (fields : FieldRules p) (program : c.program = some p)
    (link : Link p i j) (rules : Rules c go)
    (ca : Closed a) (cb : Closed b) (ch : Closed h) (cf : Closed f)
    (size : ∀ s, (CallbackRep c p (domain α) .nat).holds (env[2]!,s) h)
    (step : ∀ s, (CallbackRep c p (signature δ β) β).holds (env[3]!,s) f)
    (widen : ∀ v t, (α.rep c).holds v t → (δ.rep c).holds v t)
    (cx : Closed x) (input : ∀ s, (α.rep c).holds (env[4]!,s) x) :
    Ready c p env (fixBody i) β (apps (.const ``WellFounded.Nat.fix 2) [a,b,h,f,x]) := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    obtain ⟨body,op,wrap⟩ := link.expose
    refine Realizes.evalBody link.bound op (by simp [link.arity]) ?_
    refine (slot step).push valid ?_
    intro fn s hf prev
    refine (measure size cx input).push prev ?_
    intro n u hn prev
    refine (slot input).push prev ?_
    intro v z hv prev
    refine .nil ⟨link.arity.symm,fun d => wrap ?_ _ _ ?_⟩
    · intro depth state valid
      rcases hn with ⟨k,eq,bound,ret⟩|⟨why,eq⟩
      · change n = .nat k at eq
        subst n
        have out := loop (k := k) (v := v) (fn := fn) fields program link rules ca cb ch cf
          (fun _ => hf) cx (fun s => widen _ _ (ScalarType.restate hv s))
        exact BRec.observes out (rules.initial limit ca cb ch cf cx bound ret) _ _ valid
      · change n = .stuck why at eq
        subst n
        unfold fixLoop
        exact BRec.casesNatAt (x := .stuck why) fields rfl (.inr ⟨_,rfl⟩)
          (by intro eq; cases eq) (by intro _ eq; cases eq) _ _ valid
    · rwa [countCall_constants, countCall_memo]

structure Layout (p : Program) (id : Nat) where
  loop : Nat
  stop : Nat
  body : Code
  bound : id < p.decls.size
  op : p.decls[id]!.op = .body body
  arity : p.decls[id]!.arity = 5
  entry : body = fixBody loop ∨ body = .memo id (fixBody loop)
  link : Link p loop stop

theorem Layout.invoke {id : Nat} {δ : ScalarType}
    (layout : Layout p id) (limit : EnoughBytes c)
    (fields : FieldRules p) (program : c.program = some p)
    (rules : Rules c go) (ca : Closed a) (cb : Closed b) (ch : Closed h) (cf : Closed f)
    (size : ∀ s, (CallbackRep c p (domain α) .nat).holds (env[2]!,s) h)
    (step : ∀ s, (CallbackRep c p (signature δ β) β).holds (env[3]!,s) f)
    (widen : ∀ v t, (α.rep c).holds v t → (δ.rep c).holds v t)
    (cx : Closed x) (input : ∀ s, (α.rep c).holds (env[4]!,s) x) :
    Ready c p env layout.body β (apps (.const ``WellFounded.Nat.fix 2) [a,b,h,f,x]) := by
  have out := run limit fields program layout.link rules ca cb ch cf size step widen cx input
  rcases layout.entry with eq|eq
  · rw [eq]; exact out
  rw [eq]
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d => exact Realizes.memo valid ⟨layout.bound,eq ▸ layout.op⟩ out β.independent

def term (a b h f : Expr) (us : List Level) :=
  mkApp4 (.const ``WellFounded.Nat.fix us) a b h f

theorem source {A B H F : Expr} {us : List Level} (len : us.length = 2) (ρ : Locals) :
    ρ.read (term A B H F us) = apps (.const ``WellFounded.Nat.fix 2)
      [ρ.read A,ρ.read B,ρ.read H,ρ.read F] := by
  simp only [term,Locals.read,mkApp4,Spec.read,len]; rfl

theorem pap {id : Nat} {m g : Code} {Γ : List Slot} {A B H F : Expr} {us : List Level}
    (layout : Layout p id) (fields : FieldRules p)
    (program : c.program = some p) (rules : Rules c go) (len : us.length = 2)
    (size : Callback c p Γ m H (domain α) .nat)
    (step : Callback c p Γ g F (signature α β) β) :
    Callback c p Γ (.call id #[.erased,.erased,m,g]) (term A B H F us) (domain α) β := by
  constructor
  intro env ρ limit slots d s valid
  rw [source len]
  refine Callback.captureTo layout.bound (by rw [layout.arity]; change 4 < 5; decide)
    (by rw [layout.op]; rfl) (by change 1 ≠ 0; decide) ?_
  refine BRec.forwardPrefix (args := [.erased,.erased]) (tail := [m,g]) c ?_ valid ?_
  · intro a ha; simp at ha; subst a; rfl
  intro z prev
  have mh : Accept p env m (CallbackRep c p (domain α) .nat) (ρ.read H) := size.sound limit slots
  have fg : Accept p env g (CallbackRep c p (signature α β) β) (ρ.read F) := step.sound limit slots
  refine mh.push prev ?_
  intro v w ok after
  refine fg.push after ?_
  intro fn s body before
  refine .nil ⟨rfl,before,?_⟩
  rintro ⟨ys⟩ us args w prev k
  change RecordFields c [α.rep c] ys us at args
  cases args with
  | cons cx input tail =>
    cases tail
    refine Realizes.callBody layout.bound layout.op layout.arity.symm (by rw [layout.arity]; decide) ?_
    intro d
    exact layout.invoke limit fields program rules (ρ.read_closed A) (ρ.read_closed B)
      (ρ.read_closed H) (ρ.read_closed F) (fun _ => ok) (fun _ => body) (fun _ _ h => h) cx input d _
      (by rwa [countCall_constants,countCall_memo])

theorem saturatedWith {id : Nat} {m g : Code} {Γ : List Slot} {A B H F X : Expr}
    {us : List Level} {δ : ScalarType}
    (layout : Layout p id) (fields : FieldRules p)
    (program : c.program = some p) (rules : Rules c go) (len : us.length = 2)
    (size : Callback c p Γ m H (domain α) .nat)
    (step : Callback c p Γ g F (signature δ β) β) (arg : NatCode c p Γ e X α)
    (widen : ∀ v t, (α.rep c).holds v t → (δ.rep c).holds v t) :
    NatCode c p Γ (.call id #[.erased,.erased,m,g,e]) (.app (term A B H F us) X) β := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  have eq : ρ.read (.app (term A B H F us) X) =
      apps (.const ``WellFounded.Nat.fix 2) [ρ.read A,ρ.read B,ρ.read H,ρ.read F,ρ.read X] := by
    change Spec.Term.app (ρ.read (term A B H F us)) (ρ.read X) = _
    rw [source len]
    rfl
  rw [eq]
  refine Realizes.evalBody layout.bound layout.op (by simp [layout.arity]) ?_
  refine BRec.forwardPrefix (args := [.erased,.erased]) (tail := [m,g,e]) c ?_ valid ?_
  · intro a ha; simp at ha; subst a; rfl
  intro z prev
  have mh : Accept p env m (CallbackRep c p (domain α) .nat) (ρ.read H) := size.sound limit slots
  have fg : Accept p env g (CallbackRep c p (signature δ β) β) (ρ.read F) := step.sound limit slots
  have xe : Accept p env e (α.rep c) (ρ.read X) := arg.sound limit slots
  refine mh.push prev ?_
  intro v w ok after
  refine fg.push after ?_
  intro fn s body before
  refine xe.push before ?_
  intro y u val latest
  refine .nil ⟨layout.arity.symm,fun d => ?_⟩
  exact layout.invoke (env := #[.erased,.erased,v,fn,y]) limit fields program rules
    (ρ.read_closed A) (ρ.read_closed B) (ρ.read_closed H) (ρ.read_closed F) (fun _ => ok) (fun _ => body) widen (ρ.read_closed X)
    (ScalarType.restate val) d _ (by rwa [countCall_constants,countCall_memo])

end Lean.Kernel.VM.Refinement.Fix
