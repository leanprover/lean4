/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.DecisionResult
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.RangeScan
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Symbolic

/-! Relate the VM's short-circuit range traversal to a prefix of predicate decisions. -/

namespace Lean.Kernel.VM.Refinement.ForallFin
open Soundness (Closed fill)

variable {c : Context} {σ : Nat → Spec.Term} {p : Program} {s : Store} {n i d : Nat}
  {t f : Spec.Term} {v fn : Value}

abbrev finTy := ScalarType.wrap Wrapper.fin .nat

abbrev finArgs := FieldTypes.cons finTy .nil
abbrev natArgs := FieldTypes.cons .nat (.cons .erased .nil)

-- The VM predicate receives a bare number. The instance may apply its
-- predicate to any source term represented by that number.
structure Argument (c : Context) (ty : ScalarType) (f : Spec.Term) (i : Nat) (test : Bool → Prop) : Prop where
  witness : ∃ x, Closed x ∧ ∀ s, (ty.rep c).holds (.nat i,s) x
  check : ∀ b, (∀ x, Closed x → (∀ s, (ty.rep c).holds (.nat i,s) x) →
    Decides c (.app f x) b) → test b

theorem Valid.input (ok : Valid c) (cl : ∀ j, Closed (σ j))
    (small : Scalar.bounded i) : Argument c finTy (σ 2) i (Ranges.Test c (fill σ pred) i) := by
  have rep (x h : Spec.Term) (cx : Closed x) (ch : Closed h) (ret : Returns c x [] (.nat i)) :
      Closed (index (σ 0) x h) ∧ ∀ s, (finTy.rep c).holds (.nat i,s) (index (σ 0) x h) := by
    constructor
    · intro z k
      simp only [index,Spec.subst,cl 0 z k,cx z k,ch z k]
    intro s
    obtain ⟨info,lookup,arity,_,hp,hf⟩ := ok.fin
    exact .inl ⟨x,[h],Returns.ctor (params := [σ 0]) (fields := [x,h])
      rfl lookup arity hp.symm hf.symm,.mkFin cx ch,.inl ⟨_,rfl,small,ret⟩⟩
  refine ⟨⟨_,rep (.lit (.natVal i)) .stuck (fun _ _ => rfl) (fun _ _ => rfl) ⟨1,rfl⟩⟩,?_⟩
  intro b hit
  apply ok.test cl
  intro x h cx ch ret
  obtain ⟨closed,arg⟩ := rep x h cx ch ret
  exact hit _ closed arg

theorem Argument.callback {test : Bool → Prop} {ty : ScalarType} (ok : Argument c ty f i test)
    (arg : (CallbackRep c p (.cons ty .nil) Integer.decision).holds (fn,s) f)
    (valid : Produced p s.constants s.memo)
    (live : (apply p d fn #[.nat i] s).2.left ≠ 0) :
    let out := apply p d fn #[.nat i] s
    Produced p out.2.constants out.2.memo ∧
      ((∃ e, out.1 = .stuck e) ∨
       (∃ e h, out.1 = .ctor ``Decidable.intro 0 #[.stuck e,h]) ∨
       (∃ b h, out.1 = .ctor ``Decidable.intro 0 #[.bool b,h] ∧ test b)) := by
  let out := apply p d fn #[.nat i] s
  have call (x : Spec.Term) (cx : Closed x) (rep : ∀ s, (ty.rep c).holds (.nat i,s) x) :
      (Remember p (Integer.decision.rep c)).holds out (.app f x) :=
    arg.2 #[.nat i] [x] (.cons cx rep .nil) _ valid d live
  obtain ⟨z,cz,rep⟩ := ok.witness
  have base := call z cz rep
  refine ⟨base.2,?_⟩
  rcases read base.1 with bad | ⟨x,h,eq,⟨e,rfl⟩|⟨b,rfl,_⟩⟩
  · exact .inl bad
  · exact .inr (.inl ⟨e,h,eq⟩)
  refine .inr (.inr ⟨b,h,eq,ok.check b ?_⟩)
  intro x cx rep
  rcases read (call x cx rep).1 with ⟨e,bad⟩ | ⟨y,g,he,⟨e,rfl⟩|⟨b',rfl,hb⟩⟩
  · cases eq.symm.trans bad
  · have conflict := eq.symm.trans he
    cases b <;> simp [Value.bool] at conflict
  · have same := eq.symm.trans he
    cases b <;> cases b' <;> first | exact hb | simp [Value.bool] at same

abbrev State := Option Value × Unit

inductive Iteration (halt : Bool) (mk : Bool → Value) (test : Nat → Bool → Prop) (i : Nat) : ForInStep State → Prop where
  | dead (e : Name) : Iteration halt mk test i (.done (some (.stuck e), ()))
  | stop (h : test i halt) : Iteration halt mk test i (.done (some (mk halt), ()))
  | more (h : test i (!halt)) : Iteration halt mk test i (.yield (none, ()))

def ScanResult (halt : Bool) (mk : Bool → Value) (test : Nat → Bool → Prop) (i n : Nat) (out : State) :=
  (∃ e, out.1 = some (.stuck e)) ∨
  ∃ b, out.1 = (if b == halt then some (mk halt) else none) ∧ Ranges.ScanOf halt test i n b

theorem traverse {halt : Bool} {test : Nat → Bool → Prop} {stop : Nat}
    {mk : Bool → Value} {step : Nat → State → EvalM (ForInStep State)}
    (spent : ∀ i st, NoRefuel (step i st))
    (good : ∀ i (s : Store), i < stop → Produced p s.constants s.memo →
      let next := step i (none,()) s
      next.2.left ≠ 0 → Produced p next.2.constants next.2.memo ∧ Iteration halt mk test i next.1)
    (valid : Produced p s.constants s.memo) (small : i+n ≤ stop) :
    let out := forIn (List.range' i n) (none,()) step s
    out.2.left ≠ 0 → Produced p out.2.constants out.2.memo ∧ ScanResult halt mk test i n out.1 := by
  induction n generalizing i s with
  | zero => exact fun _ => ⟨valid,.inr ⟨!halt,by cases halt <;> rfl,.done⟩⟩
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
    simp only [bind_eq]
    have it := good i s (by omega) valid
    generalize step i (none,()) s = pair at it ⊢
    obtain ⟨a,u⟩ := pair
    intro live
    have hu : u.left ≠ 0 := by
      cases a with
      | done => exact live
      | yield => exact (NoRefuel.forInList spent).start live
    obtain ⟨post,choice⟩ := it hu
    cases choice with
    | dead e => exact ⟨post,.inl ⟨e,rfl⟩⟩
    | stop h => exact ⟨post,.inr ⟨halt,by cases halt <;> rfl,.stop h⟩⟩
    | more h =>
      have bound : i+1+n ≤ stop := by omega
      obtain ⟨prev,rest⟩ := ih post bound live
      refine ⟨prev,?_⟩
      rcases rest with bad | ⟨b,eq,scan⟩
      · exact .inl bad
      · exact .inr ⟨b,eq,.more h scan⟩

theorem scanned {halt : Bool} {test : Nat → Bool → Prop} {mk : Bool → Value} {ty : ScalarType}
    {finish : State → EvalM Value} {step : Nat → State → EvalM (ForInStep State)}
    (sound : ∀ b, Ranges.ScanOf halt test 0 n b → ∀ s, (ty.rep c).holds (mk b,s) t)
    (valid : Produced p s.constants s.memo)
    (last : ∀ v, finish (v,()) = pure (v.getD (mk (!halt))))
    (spent : ∀ i st, NoRefuel (step i st))
    (good : ∀ i (s : Store), i < n → Produced p s.constants s.memo →
      let next := step i (none,()) s
      next.2.left ≠ 0 → Produced p next.2.constants next.2.memo ∧ Iteration halt mk test i next.1) :
    Realizes (Remember p (ty.rep c)) s
      (forIn [:n] (none,()) step >>= finish) t := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have len : [:n].size = n := by simp [Std.Legacy.Range.size]
  rw [len]
  intro live
  rw [bind_eq] at live ⊢
  have work := traverse (n := n) (i := 0) spent good valid (by omega)
  generalize forIn (List.range' 0 n) (none,()) step s = pair at live work ⊢
  obtain ⟨⟨o,⟨⟩⟩,s'⟩ := pair
  simp only [last] at live ⊢
  obtain ⟨post,choice⟩ := work live
  rcases choice with ⟨e,he⟩ | ⟨b,hb,trace⟩
  · change o = _ at he
    subst o
    exact ⟨ty.stuck _ _ _ _,post⟩
  · change o = _ at hb
    subst o
    have result := sound b trace s'
    cases halt <;> cases b <;> exact ⟨result, post⟩

theorem Argument.iteration {step : Value → EvalM (ForInStep State)}
    {ty : ScalarType} {test : Nat → Bool → Prop} {j : Nat} (ok : Argument c ty f j (test i))
    (arg : (CallbackRep c p (.cons ty .nil) Integer.decision).holds (fn,s) f)
    (spent : ∀ v, NoRefuel (step v))
    (outer : ∀ e, step (.stuck e) = pure (.done (some (.stuck e),())))
    (inner : ∀ e h, step (.ctor ``Decidable.intro 0 #[.stuck e,h]) =
      pure (.done (some (.stuck e),())))
    (bit : ∀ b h, step (.ctor ``Decidable.intro 0 #[.bool b,h]) =
      pure (if b then .yield (none,()) else .done (some (.dec false),())))
    (valid : Produced p s.constants s.memo) :
    let run : EvalM (ForInStep State) := do
      unless ← tick do return .done (some (.stuck `fuel), ())
      step (← apply p d fn #[.nat j])
    let out := run s
    out.2.left ≠ 0 → Produced p out.2.constants out.2.memo ∧ Iteration false Value.dec test i out.1 := by
  dsimp only
  intro live
  by_cases dead : s.left = 0
  · rw [bind_eq,tick_zero s dead] at live
    exact False.elim (live dead)
  simp only [bind_eq, tick_pos s dead, ite_true] at live ⊢
  have active := (spent _).start live
  have fn' : (CallbackRep c p (.cons ty .nil) Integer.decision).holds (fn, debit s) f := arg
  obtain ⟨post,choice⟩ := ok.callback fn' valid active
  rw [← show debit s = {s with left := s.left - 1} from rfl]
  rcases choice with ⟨e,he⟩ | ⟨e,h,he⟩ | ⟨b,h,he,ht⟩
  · rw [he,outer]; exact ⟨post,.dead _⟩
  · rw [he,inner]; exact ⟨post,.dead _⟩
  · rw [he,bit]
    cases b
    · exact ⟨post,.stop ht⟩
    · exact ⟨post,.more ht⟩

theorem fetch (p : Program) (d : Nat) (env : Array Value) (j : Nat)
    (strict : ∀ i, env[j]! ≠ .thunk i) : demand p (d+1) env (.var j) = pure env[j]! := by
  rw [demand_step]
  simp only [pure_bind]

def size (mode : RangeMode) (n : Nat) := if mode == .bitvec then 1 <<< n else n

def position (mode : RangeMode) (n i : Nat) := if mode == .bitvec then size mode n - 1 - i else i

theorem allDecision {ty : ScalarType} {mode : RangeMode} (dec : mode.natural = false)
    (all : (mode == .natAny) = false)
    (proof : ∀ n, Scalar.bounded n → Returns c (σ 0) [] (.nat n) →
      ¬ ((mode == .bitvec) && n > 1048576) →
      ∃ test, (∀ i, i < size mode n → Argument c ty f (position mode n i) (test i)) ∧
        ∀ b, Ranges.ScanOf false test 0 (size mode n) b → Decides c t b)
    (bound : (NatRep c).holds (v,s) (σ 0))
    (arg : (CallbackRep c p (.cons ty .nil) Integer.decision).holds (fn,s) f)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (Integer.decision.rep c)) s
      (eval p d #[v,.erased,fn] (.all mode (.var 0) (.var 2))) t := by
  rw [eval.eq_def]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.tick
    cases d with
    | zero =>
      intro live
      simp only [bind_eq, demand_step, exhausted] at live
      exact False.elim (live rfl)
    | succ d =>
      have read : demand p (d+1) #[v,.erased,fn] (.var 0) = pure v :=
        fetch p d #[v,.erased,fn] 0 (ScalarType.notThunk (ty := .nat) bound)
      have readFn : demand p (d+1) #[v,.erased,fn] (.var 2) = pure fn :=
        fetch p d #[v,.erased,fn] 2 arg.1
      rcases bound with ⟨n,e,small,value⟩ | ⟨e,he⟩
      · change v = .nat n at e
        subst v
        simp only [read,readFn,pure_bind,dec,all,Bool.false_eq_true,ite_false]
        split
        · exact fun _ => ⟨Integer.decision.stuck _ _ _ _,valid⟩
        rename_i cap
        obtain ⟨test,inputs,summary⟩ := proof n small value cap
        refine scanned (s := debit s) (halt := false) (mk := Value.dec) (test := test)
          (fun b scan => (summary b scan).rep) valid (by intro v; cases v <;> rfl) ?_ ?_
        · intro i st s h
          rw [bind_eq,tick_zero s h]
          exact h
        · intro i u h valid
          have fn' : (CallbackRep c p (.cons ty .nil) Integer.decision).holds (fn,u) f := arg
          refine Argument.iteration (test := test) (inputs i h) fn' ?_ ?_ ?_ ?_ valid
          · intro v
            repeat' first
              | exact NoRefuel.pure _
              | exact NoRefuel.force _ _ _
              | refine NoRefuel.bind ?_ (fun _ => ?_)
              | dsimp only
              | split
          · intro e; rw [force.eq_def]; rfl
          · intro e h; rw [force.eq_def]; simp only [pure_bind]; rw [force.eq_def]; rfl
          · intro b h; rw [force.eq_def]; simp only [pure_bind]; rw [force.eq_def]; cases b <;> rfl
      · change v = .stuck e at he
        subst v
        simp only [read,pure_bind]
        exact fun _ => ⟨Integer.decision.stuck _ _ _ _,valid⟩


theorem Valid.all (ok : Valid c) (limit : EnoughBytes c) (cl : ∀ j, Closed (σ j))
    (bound : (NatRep c).holds (v,s) (σ 0))
    (arg : (CallbackRep c p finArgs Integer.decision).holds (fn,s) (σ 2))
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (Integer.decision.rep c)) s
      (eval p d #[v,.erased,fn] (.all .fin (.var 0) (.var 2))) (fill σ root) := by
  refine allDecision (σ := σ) rfl rfl ?_ bound arg valid
  intro n small ret _
  refine ⟨Ranges.Test c (fill σ pred),fun i hi => ok.input cl
    (bounded_of_le small (Nat.le_of_lt hi)),fun _ => ok.quantify limit cl ret small⟩

theorem natIteration {halt : Bool} {step : Value → EvalM (ForInStep State)}
    (arg : (CallbackRep c p natArgs .bool).holds (fn,s) f)
    (spent : ∀ v, NoRefuel (step v))
    (bad : ∀ e, step (.stuck e) = pure (.done (some (.stuck e),())))
    (bit : ∀ b, step (.bool b) =
      pure (if b == halt then .done (some (.bool halt),()) else .yield (none,())))
    (small : Scalar.bounded i) (valid : Produced p s.constants s.memo) :
    let run : EvalM (ForInStep State) := do
      unless ← tick do return .done (some (.stuck `fuel), ())
      step (← apply p d fn #[.nat i,.erased])
    let out := run s
    out.2.left ≠ 0 → Produced p out.2.constants out.2.memo ∧ Iteration halt Value.bool (Ranges.Test c f) i out.1 := by
  dsimp only
  intro live
  by_cases dead : s.left = 0
  · rw [bind_eq,tick_zero s dead] at live
    exact False.elim (live dead)
  simp only [bind_eq, tick_pos s dead, ite_true] at live ⊢
  have active := (spent _).start live
  let out := apply p d fn #[.nat i,.erased] (debit s)
  have call (x h : Spec.Term) (cx : Closed x) (ch : Closed h) (ret : Returns c x [] (.nat i)) :
      (Remember p (BoolRep c)).holds out (.app (.app f x) h) :=
    arg.2 #[.nat i,.erased] [x,h] (.cons cx (fun _ => .inl ⟨_,rfl,small,ret⟩)
      (.cons ch (fun _ => .inl rfl) .nil)) (debit s) valid d active
  obtain ⟨res,post⟩ := call (.lit (.natVal i)) .stuck (by intro _ _; rfl) (by intro _ _; rfl) ⟨1,rfl⟩
  change Produced p (step out.1 out.2).2.constants (step out.1 out.2).2.memo ∧
    Iteration halt Value.bool (Ranges.Test c f) i (step out.1 out.2).1
  rcases res with ⟨b,eq,_⟩ | ⟨e,he⟩
  · have test : Ranges.Test c f i b := by
      intro x h cx ch ret
      rcases (call x h cx ch ret).1 with ⟨b',he,hb⟩ | ⟨_,he⟩
      · have same := eq.symm.trans he
        cases b <;> cases b' <;> first | exact hb | simp [Value.bool] at same
      · have conflict := eq.symm.trans he
        cases b <;> simp [Value.bool] at conflict
    rw [eq,bit]
    cases halt <;> cases b <;>
      first | exact ⟨post,.stop test⟩ | exact ⟨post,.more test⟩
  · rw [he,bad]; exact ⟨post,.dead _⟩

def natMode (halt : Bool) := if halt then RangeMode.natAny else .nat

theorem Loop.allLT {halt : Bool} (ok : Loop c halt) (limit : EnoughBytes c) (ht : Closed t) (hf : Closed f)
    (bound : (NatRep c).holds (v,s) t)
    (arg : (CallbackRep c p natArgs .bool).holds (fn,s) f)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ScalarType.bool.rep c)) s
      (eval p d #[v,fn] (.all (natMode halt) (.var 0) (.var 1))) (bin (Ranges.source halt) t f) := by
  rw [eval.eq_def]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.tick
    cases d with
    | zero =>
      intro live
      simp only [bind_eq, demand_step, exhausted] at live
      exact False.elim (live rfl)
    | succ d =>
      have read : demand p (d+1) #[v,fn] (.var 0) = pure v :=
        fetch p d #[v,fn] 0 (ScalarType.notThunk (ty := .nat) bound)
      have readFn : demand p (d+1) #[v,fn] (.var 1) = pure fn := fetch p d #[v,fn] 1 arg.1
      rcases bound with ⟨n,e,small,value⟩ | ⟨e,he⟩
      · change v = .nat n at e
        subst v
        simp only [read,readFn,pure_bind,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,
          show (natMode halt == .bitvec) = false by cases halt <;> rfl,
          show (natMode halt).natural = true by cases halt <;> rfl,
          show (natMode halt == .natAny) = halt by cases halt <;> rfl]
        refine scanned (s := debit s) (halt := halt) (mk := Value.bool) (test := Ranges.Test c f) (fun b scan _ =>
          .inl ⟨b,rfl,ok.loop limit ht hf value small scan⟩) valid (by intro v; cases v <;> rfl) ?_ ?_
        · intro i st s h
          rw [bind_eq,tick_zero s h]
          exact h
        · intro i u h valid
          have fn' : (CallbackRep c p natArgs .bool).holds (fn,u) f := arg
          refine natIteration fn' ?_ ?_ ?_ (bounded_of_le small (Nat.le_of_lt h)) valid
          · intro v
            repeat' first
              | exact NoRefuel.pure _
              | exact NoRefuel.force _ _ _
              | refine NoRefuel.bind ?_ (fun _ => ?_)
              | dsimp only
              | split
          · intro e; rw [force.eq_def]; rfl
          · intro b; rw [force.eq_def]; cases halt <;> cases b <;> rfl
      · change v = .stuck e at he
        subst v
        simp only [read,pure_bind]
        exact fun _ => ⟨ScalarType.bool.stuck _ _ _ _,valid⟩

end Lean.Kernel.VM.Refinement.ForallFin
