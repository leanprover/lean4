/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Symbolic

/-! Relate the running total of a natural number list to the right fold in List.sum. -/

namespace Lean.Kernel.VM.Refinement.Sum
open Lean Derive Soundness
open ArrayOps (Spine)

variable {c : Context} {s : Store} {t : Spec.Term} {p q : Pattern} {v : Value}
  {xs : List Value} {r : Option Value}

def start : Pattern :=
  .app (.app (.app (.app (.const ``List.sum 1) (.const ``Nat 0)) (.const ``instAddNat 0))
    (.app (.app (.const ``Zero.ofOfNat0 1) (.const ``Nat 0))
      (.app (.const ``instOfNatNat 0) (.lit (.natVal 0))))) (.hole 4)

def rename (n i : Nat) : Pattern := if i == 6 then .hole n else .stuck

def body (p : Pattern) := p.replace (rename 4)
def tail (p : Pattern) := p.replace (rename 6)

def Step (c : Context) (p q : Pattern) : Prop :=
  Derive.run c.env c.limit [Loop.nilInput] q = some (.num 0) ∧
  Derive.run c.env c.limit [Loop.consInput] q = some (.op ``Nat.add [.hole 5, tail p])

instance (c : Context) (p q : Pattern) : Decidable (Step c p q) := by
  unfold Step
  infer_instance

def check (c : Context) : Bool :=
  match Derive.run c.env c.limit [Loop.consInput] start with
  | some (.op ``Nat.add [_, p]) => decide (Step c p start ∧ Step c p (body p))
  | _ => false

abbrev inputs (t : Spec.Term) (x y : Spec.Term := .stuck) :=
  slots .stuck .stuck .stuck .stuck t x y

theorem fresh (p : Pattern) (t x y : Spec.Term) :
    fill (inputs t x y) (body p) = fill (inputs t) (body p) := by
  rw [body, fill_replace, fill_replace]
  congr 1
  funext i
  unfold rename
  split <;> rfl

theorem advance (p : Pattern) (t x y : Spec.Term) :
    fill (inputs t x y) (tail p) = fill (inputs y) (body p) := by
  rw [body, tail, fill_replace, fill_replace]
  congr 1
  funext i
  unfold rename
  split <;> rfl

theorem scan (lim : EnoughBytes c) (spec : Step c p (body p)) (step : Step c p q)
    (ct : Closed t) (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (NatRep c).holds (x,s) z) xs r t)
    (freshQ : ∀ x y, fill (inputs t x y) q = fill (inputs t) q)
    (fuel acc : Nat) (hacc : Scalar.bounded acc) :
    (∃ n, Traversal.fold Traversal.addNat fuel (.nat acc) v = .nat (acc+n) ∧
      Scalar.bounded (acc+n) ∧ Returns c (fill (inputs t) q) [] (.nat n)) ∨
    ∃ why, Traversal.fold Traversal.addNat fuel (.nat acc) v = .stuck why := by
  have cs : Closed .stuck := fun _ _ => rfl
  let Inv : Pattern × Nat → Value → Spec.Term → Prop := fun st val t' =>
    val = .nat st.2 ∧ Scalar.bounded st.2 ∧ Step c p st.1 ∧
      ∀ x y, fill (inputs t' x y) st.1 = fill (inputs t') st.1
  let Post : Pattern × Nat → Value → Spec.Term → Prop := fun st res t' =>
    (∃ n, res = .nat (st.2+n) ∧ Scalar.bounded (st.2+n) ∧
      Returns c (fill (inputs t') st.1) [] (.nat n)) ∨
    ∃ why, res = .stuck why
  refine TraversalRule.foldAux (Inv := Inv) (Post := Post)
    (fun _ why _ => .inr ⟨why,rfl⟩) ?_ ?_ (σ := (q,acc)) ct ⟨rfl,hacc,step,freshQ⟩ layout sp fuel
  · rintro ⟨q',n'⟩ val t' ct' ⟨rfl,hb,step',_⟩ g
    refine .inl ⟨0,by simp,by simpa,Returns.of_gives
      (run_ok (slots_closed cs cs cs cs ct' cs cs) ?_ step'.1 ⟨0,fun _ _ => rfl⟩)⟩
    intro i hi; obtain rfl := List.mem_singleton.mp hi; exact ⟨_,g,fun _ => rfl⟩
  · rintro ⟨q',n'⟩ val x t' u w ct' hu hw ⟨rfl,_,step',fresh'⟩ hv hg
    rcases hv with ⟨m,eq,_,rx⟩ | ⟨why,eq⟩
    · change x = .nat m at eq; subst x
      by_cases fit : Scalar.bounded (n' + m)
      · refine .inr ⟨(body p, n' + m),
          ⟨by simp [Traversal.combineStep,Traversal.addNat,fit], fit, spec, fresh p w⟩,
          fun res hres => hres.imp_left ?_⟩
        rintro ⟨n,heq,hfit,rn⟩
        have small : Scalar.bounded (m + n) := bounded_of_le hfit (by omega)
        have add : Returns c (bin ``Nat.add u (fill (inputs w) (body p))) [] (.nat (m+n)) :=
          .binary (op := fun a b => Spec.numeral c.limit (a+b)) rfl rx rn (numeral_ok lim small)
        refine ⟨m+n, by rwa [← Nat.add_assoc], by rwa [← Nat.add_assoc], ?_⟩
        rw [← fresh' u w]
        refine Returns.of_gives (run_ok (slots_closed cs cs cs cs ct' hu hw) ?_ step'.2 ?_)
        · intro i hi; obtain rfl := List.mem_singleton.mp hi; exact ⟨_,hg,fun _ => rfl⟩
        · simp only [job,List.map,fill]; rw [advance]; exact add.unapp.unapp.gives
      · exact .inl ⟨`scalarLimit, by simp [Traversal.combineStep,Traversal.addNat,fit]⟩
    · change x = .stuck why at eq; subst x
      exact .inl ⟨why, rfl⟩

def expr (src : Expr) (u w : Level) : Expr :=
  .app (.app (.app (.app (.const ``List.sum [u]) (.const ``Nat [])) (.const ``instAddNat []))
    (.app (.app (.const ``Zero.ofOfNat0 [w]) (.const ``Nat []))
      (.app (.const ``instOfNatNat []) (.lit (.natVal 0))))) src

theorem code {p : Program} {Γ : List Slot} {i : Nat} {x : Code} {e : Expr} {u w : Level}
    (ok : check c) (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op Traversal.sumPrim)
    (arg : NatCode c p Γ x e (.chunk .nat)) :
    NatCode c p Γ (.call i #[x]) (expr e u w) .nat := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .chunk .nat) h (arg.ready limit bindings)) ?_
  intro v s' hv
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := hv
  · unfold check at ok
    split at ok
    · obtain ⟨step,spec⟩ := of_decide_eq_true ok
      have total := scan (v := v) limit spec step (ρ.read_closed e) layout (sp s')
        (fun _ _ => rfl) 1048577 0 (by decide)
      unfold unaryResult
      split
      · exact .inr ⟨_,rfl⟩
      · dsimp only [Traversal.sumPrim]
        obtain ⟨n,h,fit,res⟩|⟨why,h⟩ := total
        · rw [Nat.zero_add] at h fit
          exact .inl ⟨n,h,fit,res⟩
        · exact .inr ⟨why,h⟩
    · contradiction
  · change v = .stuck why at h
    subst v
    exact .inr ⟨_,rfl⟩

-- The element and count may both be open in the current frame.
def Uniform (c : Context) (src count elem : Expr) : Prop :=
  ∀ (ρ : Locals) (n : Nat), Spec.numBytes n ≤ c.limit →
    Returns c (ρ.read count) [] (.nat n) →
    Spine c.model (fun _ z => z = ρ.read elem) (List.replicate n ()) none (ρ.read src)

theorem Uniform.replicate {u a n x} (ok : ArrayOps.check c.model .replicate) :
    Uniform c (.app (.app (.app (.const ``List.replicate [u]) a) n) x) n x := by
  intro ρ k fit count
  obtain ⟨p,bd,eq,inv,_⟩ := ArrayOps.checked ok
  exact Spine.replicate (R := fun _ z => z = ρ.read x)
    (ρ.read_closed a) (ρ.read_closed n) (ρ.read_closed x)
    rfl count.gives fit bd inv eq (by intro _ _ _ _ _ _ _ _; rfl)

theorem mapCopies {a b f u : Spec.Term} {n : Nat}
    (spec : LoopSpec c.model .map p) (ca : Closed a) (cb : Closed b) (cf : Closed f)
    (ct : Closed t) (sp : Spine c.model (fun _ z => z = u) (List.replicate n ()) none t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``List.nil []))
    (cons : Derive.run c.env c.limit [Loop.consInput] q =
      some (.ctor ``List.cons [.app (.hole 2) (.hole 5),tailPattern .map p]))
    (unchanged : ∀ x y, fill (slots a b f a t x y) q = fill (slots a b f a t) q) :
    Spine c.model (fun _ z => z = .app f u) (List.replicate n ()) none
      (fill (slots a b f a t) q) := by
  induction n generalizing t q with
  | zero =>
    cases sp with
    | nil g => exact .nil (TraversalRule.readNil ct ca cb cf g nil)
  | succ k ih =>
    rw [List.replicate_succ] at sp ⊢
    cases sp with
    | @cons _ _ _ _ v w same hv hw hg rest =>
      subst v
      have h := run_ok (slots_closed ca cb cf ca ct hv hw)
        (ctx := c.model)
        (v := .ctor ``List.cons [.app f u,fill (slots a b f a t u w) (tailPattern .map p)])
        (by
          intro i hi
          obtain rfl := List.mem_singleton.mp hi
          exact ⟨_,hg,fun _ => rfl⟩) cons ⟨0,fun _ _ => rfl⟩
      rw [tailPattern_eq spec, unchanged] at h
      have app : Closed (.app f u) := fun x d => by rw [Spec.subst,cf,hv]
      exact .cons rfl app (fill_closed (TraversalRule.closedSlots ca cb cf hw) spec.closed) h
        (ih hw rest spec.nil spec.cons (fun _ _ => spec.fresh ..))

theorem Uniform.map {u v a b f src n x} (h : Uniform c src n x)
    (det : Loop.detect? c.env c.limit ``List.map 2 = some .map) :
    Uniform c (.app (.app (.app (.app (.const ``List.map [u,v]) a) b) f) src) n (.app f x) := by
  intro ρ k fit count
  obtain ⟨_,p,spec,nil,cons,_⟩ := detect_ok (ctx := c.model) det
  exact mapCopies spec (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed f)
    (ρ.read_closed src) (h ρ k fit count) nil cons (fun _ _ => rfl)

theorem total {n m : Nat} {u : Spec.Term}
    (limit : EnoughBytes c) (spec : Step c p (body p)) (step : Step c p q)
    (ct : Closed t) (sp : Spine c.model (fun _ z => z = u) (List.replicate n ()) none t)
    (item : 0 < n → Returns c u [] (.nat m)) (fit : Scalar.bounded (n * m))
    (freshQ : ∀ x y, fill (inputs t x y) q = fill (inputs t) q) :
    Returns c (fill (inputs t) q) [] (.nat (n * m)) := by
  have cs : Closed .stuck := fun _ _ => rfl
  induction n generalizing t q with
  | zero =>
    rw [Nat.zero_mul]
    cases sp with
    | nil g =>
      refine Returns.of_gives (run_ok (slots_closed cs cs cs cs ct cs cs) ?_ step.1
        ⟨0,fun _ _ => rfl⟩)
      intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact ⟨_,g,fun _ => rfl⟩
  | succ k ih =>
    rw [List.replicate_succ] at sp
    rw [Nat.succ_mul,Nat.add_comm] at fit ⊢
    cases sp with
    | @cons _ _ _ _ v w same hv hw hg rest =>
      subst v
      have head := item (Nat.zero_lt_succ _)
      have tail := ih spec hw rest (fun _ => head) (bounded_of_le fit (Nat.le_add_left _ _)) (fresh p w)
      have add : Returns c (bin ``Nat.add u (fill (inputs w) (body p))) [] (.nat (m+k*m)) :=
        .binary (op := fun a b => Spec.numeral c.limit (a+b)) rfl head tail (numeral_ok limit fit)
      rw [← freshQ u w]
      refine Returns.of_gives (run_ok (slots_closed cs cs cs cs ct hv hw) ?_ step.2 ?_)
      · intro i hi
        obtain rfl := List.mem_singleton.mp hi
        exact ⟨_,hg,fun _ => rfl⟩
      · simp only [job,List.map,fill]
        rw [advance]
        exact add.unapp.unapp.gives

theorem Uniform.returns {ρ : Locals} {e n a : Expr} {k m : Nat} {u w : Level}
    (shape : Uniform c e n a) (ok : check c) (limit : EnoughBytes c)
    (hk : Scalar.bounded k) (count : Returns c (ρ.read n) [] (.nat k))
    (item : 0 < k → Returns c (ρ.read a) [] (.nat m)) (fit : Scalar.bounded (k*m)) :
    Returns c (ρ.read (expr e u w)) [] (.nat (k*m)) := by
  unfold check at ok
  split at ok
  · obtain ⟨step,spec⟩ := of_decide_eq_true ok
    exact total limit spec step (ρ.read_closed e)
      (shape ρ k (limit.bound hk) count) item fit (fun _ _ => rfl)
  · contradiction

theorem multiply {p : Program} {ρ : Locals} {env : Array Value}
    {i : Nat} {x y : Code} {e n a : Expr} {u w : Level}
    (ok : check c) (shape : Uniform c e n a) (limit : EnoughBytes c) (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (Scalar.binary fun x y => Scalar.num (x*y)))
    (count : Ready c p env x .nat (ρ.read n)) (elem : Ready c p env y .nat (ρ.read a)) :
    Ready c p env (.call i #[x,y]) .nat (ρ.read (expr e u w)) := by
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine Realizes.binaryPrim valid bound impl
      (fun _ h => Realizes.demandOfEval (ty := .nat) h count)
      (fun _ h => Realizes.demandOfEval (ty := .nat) h elem) ?_
    intro v z s' s'' hv hz
    obtain ⟨k,eq,hk,rk⟩|⟨why,eq⟩ := hv
    · change v = .nat k at eq
      subst v
      obtain ⟨m,eq,_,rm⟩|⟨why,eq⟩ := hz
      · change z = .nat m at eq
        subst z
        by_cases fit : Scalar.bounded (k*m)
        · exact .inl ⟨k*m,ite_eq_left fit,fit,shape.returns ok limit hk rk (fun _ => rm) fit⟩
        · exact .inr ⟨`scalarLimit,ite_eq_right fit⟩
      · change z = .stuck why at eq
        subst z
        exact .inr ⟨_,rfl⟩
    · change v = .stuck why at eq
      subst v
      exact .inr ⟨_,rfl⟩

-- Bind the count once. For an empty spine even an expensive mapper is unused.
def guarded (slot i : Nat) (x y : Code) :=
  Code.letE x (BRec.body slot #[.lit (.natVal 0),.call i #[.var slot,y]])

theorem product {p : Program} {Γ : List Slot} {i : Nat} {x y : Code} {e n a : Expr} {u w : Level}
    (ok : check c) (shape : Uniform c e n a) (fields : FieldRules p) (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (Scalar.binary fun x y => Scalar.num (x*y)))
    (count : NatCode c p Γ x n .nat) (shift : Inline.Translation (Cases.drop 2) 0 a 0)
    (elem : NatCode c p (.ignored :: .value .nat :: Γ) y shift.expr .nat) :
    NatCode c p Γ (guarded Γ.length i x y) (expr e u w) .nat := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  rw [guarded,eval_letE]
  apply Realizes.tick
  refine Realizes.bind (count.sound limit bindings d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
  intro v s' hv
  have get : (env.push v)[Γ.length]! = v := by
    rw [← bindings.size,getElem!_def,Array.getElem?_push_size]
  obtain ⟨k,eq,hk,rk⟩|⟨why,eq⟩ := hv.1
  case inr =>
    change v = .stuck why at eq
    subst v
    exact BRec.casesNatAt fields get (.inr ⟨_,rfl⟩) (by intro h; cases h)
      (by intro _ h; cases h) d s' hv.2
  change v = .nat k at eq
  subst v
  refine BRec.casesNatAt fields get (.inl ⟨k,rfl⟩) ?_ ?_ d s' hv.2
  · intro eq
    obtain rfl := Value.nat.inj eq
    have zero := shape.returns (u := u) (w := w) (m := 0) ok limit hk rk
      (fun h => False.elim (Nat.lt_irrefl _ h)) hk
    change Ready _ _ _ (.lit (.natVal 0)) .nat _
    intro d' t good
    cases d' with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ _ =>
      rw [eval.eq_def]
      apply Realizes.tick
      exact fun _ => ⟨.inl ⟨0,rfl,hk,zero⟩,good⟩
  · intro j _
    have pre := (bindings.push (ty := .nat) hv.1).pushParameter
      (slot := .ignored) (v := .nat j) (s := s') (ρ.read_closed n) rfl trivial
    have read : NatCode c p (.ignored :: .value .nat :: Γ) (.var Γ.length) (.bvar 1) .nat := by
      simpa using NatCode.var (c := c) (p := p) (Γ := .ignored :: .value .nat :: Γ)
        (ty := .nat) (i := 1) (by rfl)
    have rhs := elem.ready limit pre
    have eq : ((ρ.bind n).push (ρ.read n) (ρ.read_closed n)).read shift.expr = ρ.read a := shift.valid _
    rw [eq] at rhs
    exact multiply ok shape limit bound impl (read.ready limit pre) rhs

end Lean.Kernel.VM.Refinement.Sum
