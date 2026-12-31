/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs


/-! Check a saturated callback against its lambda binders, including lifted declarations. -/

namespace Lean.Kernel.VM.Refinement
open Lean

structure Callback (c : Context) (p : Program) (Γ : List Slot) (x : Code) (e : Expr)
    (args : FieldTypes) (ret : ScalarType) : Prop where
  sound : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
    Realizes (Remember p (CallbackRep c p args ret)) s (eval p d env x) (ρ.read e)

namespace Callback
variable {c : Context} {p : Program} {Γ : List Slot} {args : FieldTypes} {ret : ScalarType}
  {body : Code} {e b : Expr} {n : Nat}

def strip : Nat → Expr → Option Expr
  | 0, e => some e
  | n+1, .lam _ _ b _ => strip n b
  | _, _ => none

theorem stuckTo {P : ValueRep c} {why : Name} {s : Store} {t : Spec.Term}
    (accept : ∀ s why t, P.holds (.stuck why,s) t) :
    (Takes c p args P).holds (.stuck why,s) t := by
  refine ⟨fun _ h => by contradiction, ?_⟩
  intro vs us _ u ok d
  cases d with
  | zero => rw [apply.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [apply.eq_def]
    dsimp only
    by_cases h : vs.isEmpty
    · rw [ite_eq_left h]
      exact fun _ => ⟨accept _ _ _, ok⟩
    rw [ite_eq_right h]
    cases d with
    | zero =>
      rw [force.eq_def]
      exact fun live => False.elim (live rfl)
    | succ d =>
      rw [force.eq_def]
      exact fun _ => ⟨accept _ _ _,ok⟩

theorem stuck {why : Name} {s : Store} {t : Spec.Term} :
    (CallbackRep c p args ret).holds (.stuck why,s) t :=
  stuckTo (P := ret.rep c) (ret.stuck c)

theorem blocked (out : MethodResult) (c : Context) (p : Program) (s : Store)
    (why : Name) (t : Spec.Term) : (out.rep c p).holds (.stuck why,s) t := by
  induction out using MethodResult.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True)
      generalizing s why t with
  | data ty _ => exact ty.stuck c s why t
  | more _ _ _ ih => exact ⟨stuckTo ih,.stuck _⟩
  | _ => trivial

theorem ofField {out : MethodResult} {v : Value} {s : Store} {t : Spec.Term}
    (program : c.program = some p)
    (field : (FunctionRep c (args.reps c) (out.rep c)).holds (v,s) t) :
    ((Slot.method args out).rep c p).holds (v,s) t := by
  have h := field.2 p program
  rw [reps_length] at h
  exact h

theorem bindWith {methods : Bool} (allow : methods → c.program = some p)
    {vs : List Value} {us : List Spec.Term} {ρ : Locals} {env : Array Value}
    (s : Store) (slots : Slots c p Γ env ρ) (items : RecordFields c (args.reps c) vs us)
    (body : strip (Cases.count args) e = some b) :
    vs.length = Cases.count args ∧ ∃ σ, Beta ρ e us (σ.read b) ∧
      Slots c p (Cases.frame Γ args methods) (env ++ vs.toArray) σ := by
  induction vs generalizing Γ env ρ args us e with
  | nil =>
    cases args <;> cases items
    simp only [Cases.count,strip,Option.some.injEq] at body
    subst b
    exact ⟨rfl,ρ,.nil,by simpa [Cases.frame] using slots⟩
  | cons v vs ih =>
    cases args with
    | nil => cases items
    | cons ty args =>
      cases items with
      | cons closed value rest =>
        cases e <;> try contradiction
        obtain ⟨len,σ,red,frm⟩ := ih (slots.pushTerm closed (value s)) rest body
        exact ⟨congrArg Nat.succ len,σ,.cons closed red,by
          rw [List.toArray_cons, ← Array.append_assoc]; exact frm⟩

    | saturated as ty args =>
      cases items with
      | cons closed value rest =>
        cases e <;> try contradiction
        let slot : Slot := if methods then .saturated as ty else .ignored
        have pushed : Slots c p (slot :: Γ) (env.push v) (ρ.push _ closed) := by
          unfold slot
          split
          · rename_i h
            exact slots.pushParameter closed rfl ((value s).2 p (allow h))
          · exact slots.pushParameter (s := s) closed rfl trivial
        obtain ⟨len,σ,red,frm⟩ := ih pushed rest body
        exact ⟨congrArg Nat.succ len,σ,.cons closed red,by
          rw [List.toArray_cons, ← Array.append_assoc]; exact frm⟩
    | method as out args =>
      cases items with
      | cons closed value rest =>
        cases e <;> try contradiction
        let slot : Slot := if methods then .method as out else .ignored
        have pushed : Slots c p (slot :: Γ) (env.push v) (ρ.push _ closed) := by
          unfold slot
          split
          · rename_i h
            exact slots.pushParameter closed rfl (ofField (allow h) (value s))
          · exact slots.pushParameter (s := s) closed rfl trivial
        obtain ⟨len,σ,red,frm⟩ := ih pushed rest body
        exact ⟨congrArg Nat.succ len,σ,.cons closed red,by
          rw [List.toArray_cons, ← Array.append_assoc]; exact frm⟩

theorem bind {vs : List Value} {us : List Spec.Term} {ρ : Locals} {env : Array Value}
    (s : Store) (slots : Slots c p Γ env ρ) (items : RecordFields c (args.reps c) vs us)
    (body : strip (Cases.count args) e = some b) :
    vs.length = Cases.count args ∧ ∃ σ, Beta ρ e us (σ.read b) ∧
      Slots c p (Cases.frame Γ args) (env ++ vs.toArray) σ :=
  bindWith (methods := false) (by simp) s slots items body

theorem lambdaTo {methods : Bool} (allow : methods → c.program = some p)
    (arity : n = Cases.count args) (ne : n ≠ 0) (front : strip n e = some b)
    {out : ValueRep c}
    (src : ∀ {env ρ}, EnoughBytes c → Slots c p (Cases.frame Γ args methods) env ρ →
      ∀ d s, Produced p s.constants s.memo → Realizes (Remember p out) s (eval p d env body) (ρ.read b))
    {env ρ} (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) :
    ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p (Takes c p args out)) s (eval p d env (.lam n body)) (ρ.read e) := by
  subst n
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval.eq_def]
    apply Realizes.tick
    intro _
    refine ⟨⟨(fun _ h => by cases h),?_⟩,valid⟩
    intro vs us items s' after k
    obtain ⟨len,σ,red,frm⟩ := bindWith allow s' slots items front
    simp only [Array.length_toList,Array.toArray_toList] at len frm
    change Realizes _ s' (apply p k (.fn (Cases.count args) body env) vs) _
    rw [← len]
    exact (Realizes.applySaturated (len ▸ ne) fun _ => src limit frm _ s' after).expand
      (Reduces.betaMany red)

theorem lambda (arity : n = Cases.count args) (ne : n ≠ 0) (front : strip n e = some b)
    (src : NatCode c p (Cases.frame Γ args) body b ret) :
    Callback c p Γ (.lam n body) e args ret :=
  ⟨fun limit slots => lambdaTo (methods := false) (by simp) arity ne front
    (out := ret.rep c) src.sound limit slots⟩

theorem method {out : MethodResult} (program : c.program = some p)
    (arity : n = Cases.count args) (ne : n ≠ 0) (front : strip n e = some b)
    (src : ∀ {env ρ}, EnoughBytes c → Slots c p (Cases.frame Γ args true) env ρ →
      ∀ d s, Produced p s.constants s.memo →
        Realizes (Remember p (out.rep c p)) s (eval p d env body) (ρ.read b)) :
    Parameter c p Γ (.lam n body) e (.method args out) := by
  refine ⟨rfl, ?_⟩
  intro env ρ limit slots d s valid live
  have h := lambdaTo (methods := true) (fun _ => program) arity ne front
    (out := out.rep c p) src limit slots d s valid live
  refine ⟨⟨h.1,?_⟩,h.2⟩
  cases d with
  | zero => rw [eval.eq_def] at live; exact False.elim (live rfl)
  | succ d =>
    have pos := (NoRefuel.eval _ _ _ _).start live
    rw [eval.eq_def]
    simp only [bind_eq,tick_pos s pos,ite_true]
    subst n
    exact .fn _ _

theorem var {i : Nat} (slot : Γ[i]? = some (.callback args ret)) :
    Callback c p Γ (.var (Γ.length-1-i)) (.bvar i) args ret := by
  constructor
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.var
    simp only [Locals.read, Spec.read, Nat.not_lt_zero, ite_false, Nat.sub_zero]
    exact ⟨(slots.valid _ _ slot _).1,valid⟩

theorem maker {i tag count : Nat} {n : Name} (slot : Γ[i]? = some (.maker n tag count))
    (len : Cases.count args = count) :
    Callback c p Γ (.var (Γ.length-1-i)) (.bvar i) args (.record n tag args) := by
  constructor
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.var
    simp only [Locals.read, Spec.read, Nat.not_lt_zero, ite_false, Nat.sub_zero]
    exact ⟨slots.valid _ _ slot _ args len,valid⟩

theorem projectTo {P R : ValueRep c}
    {ind n : Name} {info : ConstructorVal} {i tag : Nat} {types : FieldTypes}
    {x : Code} {field : Expr}
    (fields : ∀ reason, p.fields? ind (.stuck reason) = none)
    (lookup : c.env.find? n = some (.ctorInfo info)) (htype : info.induct = ind)
    (slot : (types.reps c)[i]? = some P)
    (red : ∀ ρ : Locals, Reduces c (ρ.read field) (.proj ind i (ρ.read e)))
    (obj : NatCode c p Γ x e (.record n tag types))
    (accept : ∀ {v : Value} {s : Store} {t}, P.holds (v,s) t → R.holds (v,s) t)
    (absent : ∀ s why t, R.holds (.stuck why,s) t) :
    ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p R) s (eval p d env (.proj ind i x)) (ρ.read field) := by
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval.eq_def]
    simp only [exposeSlot_demand]
    apply Realizes.tick
    refine Realizes.bind (Realizes.demandOfEval (ty := .record n tag types) valid
      (obj.ready limit slots)) ?_ ?_
    · intro v
      split
      · exact .pure _
      · split <;> exact .pure _
    intro v u hv _
    obtain ⟨h, prev⟩ := hv
    rcases h with ⟨vs, eq, ts, result, cells⟩ | ⟨why, eq⟩
    · change v = .ctor n tag vs at eq
      subst v
      obtain ⟨w, a, value, term, rep⟩ := cells.get slot
      rw [Array.getElem?_toList] at value
      simp only [value, Option.getD_some]
      exact ⟨R.expand
        ((red ρ).trans (Reduces.proj result lookup htype term)) (accept (rep _)), prev⟩
    · change v = .stuck why at eq
      subst v
      simp only [fields]
      exact ⟨absent _ _ _,prev⟩

theorem project {out : MethodResult} {ind n : Name} {info : ConstructorVal} {i tag : Nat} {types : FieldTypes}
    {x : Code} {field : Expr} (program : c.program = some p)
    (fields : ∀ reason, p.fields? ind (.stuck reason) = none)
    (lookup : c.env.find? n = some (.ctorInfo info)) (htype : info.induct = ind)
    (slot : types.method? i = some (args, out))
    (red : ∀ ρ : Locals, Reduces c (ρ.read field) (.proj ind i (ρ.read e)))
    (obj : NatCode c p Γ x e (.record n tag types)) :
    Parameter c p Γ (.proj ind i x) field (.method args out) := by
  refine ⟨rfl, ?_⟩
  exact projectTo fields lookup htype (FieldTypes.reps_method slot) red obj
    (ofField program) (blocked (.more args out) c p)

theorem saturatedField {ind n : Name} {info : ConstructorVal} {i tag : Nat} {types : FieldTypes}
    {x : Code} {field : Expr} (program : c.program = some p)
    (fields : ∀ reason, p.fields? ind (.stuck reason) = none)
    (lookup : c.env.find? n = some (.ctorInfo info)) (htype : info.induct = ind)
    (slot : types.saturated? i = some (args, ret))
    (red : ∀ ρ : Locals, Reduces c (ρ.read field) (.proj ind i (ρ.read e)))
    (obj : NatCode c p Γ x e (.record n tag types)) :
    Callback c p Γ (.proj ind i x) field args ret := by
  constructor
  exact projectTo fields lookup htype (FieldTypes.reps_saturated slot) red obj
    (fun h => h.2 p program) (fun _ _ _ => stuck)

theorem invoke {x : Code} {xs : Array Code} {ys : List Expr} {fn : Expr}
    (src : ∀ ρ : Locals, ρ.read e = apps (ρ.read fn) (ys.map ρ.read))
    (cb : Callback c p Γ x fn args ret) (items : Components c p Γ args xs.toList ys) :
    NatCode c p Γ (.app x xs) e ret := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval_app,src ρ]
  apply Realizes.tick
  refine Realizes.bind (cb.sound limit slots d _ valid)
    (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
  intro v u hv live
  rw [bind_eq] at live ⊢
  have values : Arguments p env (fun vs t => Produced p t.constants t.memo ∧
      RecordFields c (args.reps c) vs.toList (ys.map ρ.read)) u #[] xs.toList := by
    apply items.arguments limit slots hv.2 Strict.empty
    exact fun _ _ prev _ _ fields => ⟨prev,fields⟩
  obtain ⟨prev,fields⟩ := Realizes.evalArgs (d := d) (args := xs) values
    ((NoRefuel.apply _ _ _ _).start live)
  exact hv.1.2 _ _ fields _ prev d live

end Callback
end Lean.Kernel.VM.Refinement
