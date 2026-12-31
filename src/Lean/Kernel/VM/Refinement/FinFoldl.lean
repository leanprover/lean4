/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.FinFoldr
import all Lean.Kernel.VM.Refinement.FinFoldrRun
import all Lean.Kernel.VM.Refinement.FinSucc
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic

/-!
The source passes `fun x i => f x i.succ` to each recursive call. After
`i` steps this closure passes index `i + j` to the original callback.
-/

namespace Lean.Kernel.VM.Refinement.FinFoldl
open Derive
open Soundness (Closed slots slots_closed fill run_ok)
open FinFoldr (zero succ Steps)
open ForallFin (finTy)

def root : Pattern :=
  .app (.app (.app (.app (.const ``Fin.foldl 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)

def loop (go n f x : Pattern) := Pattern.app (.app (.proj ``PProd 0 (.app go n)) f) x

def child (go : Pattern) := loop go (.hole 1) (.hole 2) (.hole 3)

def step (go z : Pattern) : Head :=
  let f := Pattern.lam (.lam (.app (.app (.hole 2) (.var 1))
    (.app (.app (.const ``Fin.succ 0) (.hole 7)) (.var 0))))
  .jump (loop go (.hole 7) f (.app (.app (.hole 2) (.hole 3)) z))

def keep : Nat → Pattern
  | 0 => .hole 0
  | _ => .stuck

structure ZeroIndex (c : Context) (z : Pattern) : Prop where
  closed : z.bounded 0
  fields : ∃ v h a b : Pattern, Derive.run c.env c.limit [] z = some (.ctor ``Fin.mk [v,h]) ∧
    v.bounded 0 ∧ h.bounded 0 ∧ Derive.run c.env c.limit [] v = some (.op ``Nat.mod [a,b]) ∧
    Derive.run c.env c.limit [] a = some (.num 0) ∧ Derive.run c.env c.limit [] b = some (.inc (.hole 7))

def checkZero (c : Context) (z : Pattern) : Option (PLift (ZeroIndex c z)) := do
  let some (.ctor ``Fin.mk [v,h]) := Derive.run c.env c.limit [] z | none
  let some (.op ``Nat.mod [a,b]) := Derive.run c.env c.limit [] v | none
  if e : z.bounded 0 ∧ Derive.run c.env c.limit [] z = some (.ctor ``Fin.mk [v,h]) ∧
      v.bounded 0 ∧ h.bounded 0 ∧ Derive.run c.env c.limit [] v = some (.op ``Nat.mod [a,b]) ∧
      Derive.run c.env c.limit [] a = some (.num 0) ∧ Derive.run c.env c.limit [] b = some (.inc (.hole 7)) then
    return ⟨e.1,v,h,a,b,e.2⟩
  else none

def Equations (c : Context) (go pat z : Pattern) :=
  Derive.run c.env c.limit (zero 1) pat = some (.call 3 []) ∧
  Derive.run c.env c.limit (succ 1) pat = some (step go z)

structure Rules (c : Context) (go z : Pattern) : Prop where
  start : Equations c go root z
  loop : Equations c go (child go) z
  fresh : go.replace keep = go
  zero : ZeroIndex c z
  succ : FinSucc.Rules c

def check (c : Context) : Option {p : Pattern × Pattern // Rules c p.1 p.2} := do
  let some (.jump (.app (.app (.proj _ _ (.app go _)) _) (.app _ z))) :=
    Derive.run c.env c.limit (succ 1) root | none
  let zero ← checkZero c z
  let inc ← FinSucc.check c
  if e : go.replace keep = go ∧ Derive.run c.env c.limit (FinFoldr.zero 1) root = some (.call 3 []) ∧
      Derive.run c.env c.limit (succ 1) root = some (step go z) ∧
      Derive.run c.env c.limit (FinFoldr.zero 1) (child go) = some (.call 3 []) ∧
      Derive.run c.env c.limit (succ 1) (child go) = some (step go z) then
    return ⟨(go,z),⟨e.2.1,e.2.2.1⟩,e.2.2.2,e.1,zero.down,inc.down⟩
  else none

variable {c : Context} {go z : Pattern} {a n f x : Spec.Term} {k : Nat}

theorem ZeroIndex.ok (ok : ZeroIndex c z) (limit : EnoughBytes c)
    {σ : Nat → Spec.Term} (cl : ∀ i, Closed (σ i)) (small : Scalar.bounded (k+1))
    (lit : σ 7 = .lit (.natVal k)) (s : Store) :
    (finTy.rep c).holds (.nat 0,s) (fill σ z) := by
  obtain ⟨v,h,a,b,out,cv,ch,mod,num,inc⟩ := ok.fields
  have vac : Soundness.holds c.model σ [] := by simp [Soundness.holds]
  have ha : Returns c (fill σ a) [] (.nat 0) :=
    .of_gives (run_ok cl vac num ⟨0,fun _ _ => rfl⟩)
  have hb : Returns c (fill σ b) [] (.nat (k+1)) := by
    refine .of_gives (run_ok cl vac inc ⟨1,?_⟩)
    rintro (_|m) hm
    · contradiction
    simp only [Soundness.job,Soundness.call,fill,lit,Spec.eval,Spec.step]
    exact numeral_ok limit small
  have hm : Returns c (bin ``Nat.mod (fill σ a) (fill σ b)) [] (.nat 0) := by
    apply Returns.binary (op := fun x y => Spec.numeral c.limit (x%y)) rfl ha hb
    rw [Nat.zero_mod]
    exact numeral_ok limit (bounded_of_le small (Nat.zero_le _))
  refine .inl ⟨fill σ v,[fill σ h],?_,.mkFin (Soundness.fill_closed cl cv) (Soundness.fill_closed cl ch),
    .inl ⟨_,rfl,bounded_of_le small (Nat.zero_le _),?_⟩⟩
  · exact .of_gives (run_ok cl vac out ⟨0,fun _ _ => rfl⟩)
  · exact .of_gives (run_ok cl vac mod hm.unapp.unapp.gives)

def shift (fn k : Spec.Term) :=
  Spec.Term.lam (.lam (.app (.app fn (.var 1)) (.app (.app (.const ``Fin.succ 0) k) (.var 0))))

def Aligned (c : Context) (f g : Spec.Term) (i n : Nat) :=
  ∀ j, j < n → ∀ u, Closed u → (∀ s, (finTy.rep c).holds (.nat j,s) u) →
    ∃ v, Closed v ∧ (∀ s, (finTy.rep c).holds (.nat (i+j),s) v) ∧
      ∀ a, Closed a → Observes c (.app (.app g a) u) (.app (.app f a) v)

theorem Aligned.next {g : Spec.Term} {i : Nat} (h : Aligned c f g i (k+1))
    (ok : FinSucc.Rules c) (limit : EnoughBytes c)
    (small : Scalar.bounded (k+1)) (cg : Closed g) :
    Aligned c f (shift g (.lit (.natVal k))) (i+1) k := by
  intro j hj u cu hu
  let t := Spec.Term.lit (.natVal k)
  let v := Spec.Term.app (.app (.const ``Fin.succ 0) t) u
  have cv : Closed v := by
    intro x d; simp only [v,t,Spec.subst,cu x d]
  have hv : ∀ s, (finTy.rep c).holds (.nat (j+1),s) v := by
    intro s
    have r := FinSucc.ok (v := .erased) (n := t) ok limit (by intro _ _; rfl) cu (hu s)
    simpa only [binaryResult,FinSucc.op,Scalar.num,ite_eq_left (bounded_of_le small (Nat.succ_le_succ (Nat.le_of_lt hj)))] using r
  obtain ⟨y,cy,hy,step⟩ := h (j+1) (by omega) v cv hv
  refine ⟨y,cy,by rw [show i+1+j = i+(j+1) by omega]; exact hy,?_⟩
  intro a ca w hw
  obtain ⟨m,ret⟩ := (step a ca hw)
  refine Returns.app (Returns.app ⟨m+2,?_⟩)
  simp only [shift,Spec.eval,Spec.step,Spec.subst,beq_self_eq_true,ite_true,cg a 1,cg u 0,
    ca u 0,show (0 == 0+1) = false by rfl,Bool.false_eq_true,ite_false]
  exact ret

def task (go : Pattern) (start : Bool) (a n f x : Spec.Term) : Spec.Term :=
  if start then .app (.app (.app (.app (.const ``Fin.foldl 1) a) n) f) x
  else .app (.app (.proj ``PProd 0 (.app (fill (slots a .stuck .stuck .stuck .stuck) go) n)) f) x

theorem Rules.filled (r : Rules c go z) (a n f x k : Spec.Term) :
    fill (slots a n f x .stuck .stuck .stuck k) go = fill (slots a .stuck .stuck .stuck .stuck) go := by
  conv => lhs; arg 2; rw [← r.fresh]
  rw [Soundness.fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem Rules.equations (r : Rules c go z) (b : Bool) (a n f x k : Spec.Term) :
    ∃ pat, Equations c go pat z ∧ task go b a n f x = fill (slots a n f x .stuck .stuck .stuck k) pat := by
  cases b with
  | true => exact ⟨root,r.start,rfl⟩
  | false =>
    refine ⟨child go,r.loop,?_⟩
    simp only [task,child,FinFoldl.loop,fill,Bool.false_eq_true,ite_false,r.filled]
    rfl

theorem sequence {g : Spec.Term} {i : Nat} {b : Bool} (ok : Rules c go z) (limit : EnoughBytes c)
    (ca : Closed a) (cn : Closed n) (cg : Closed g) (cx : Closed x)
    (aligned : Aligned c f g i k) (small : Scalar.bounded k) (value : Returns c n [] (.nat k)) :
    Steps c finTy f false i k x (task go b a n g x) := by
  have cs : Closed .stuck := fun _ _ => rfl
  induction k generalizing n x i g b with
  | zero =>
    obtain ⟨pat,rules,eq⟩ := ok.equations b a n g x .stuck
    apply Steps.zero
    rw [eq]
    intro v hv
    refine Returns.of_gives (run_ok (slots_closed ca cn cg cx cs cs cs) ?_ rules.1 hv.gives)
    intro w hw
    simp only [zero,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_,value.gives,fun _ => rfl⟩
    · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | succ k ih =>
    let j := Spec.Term.lit (.natVal k)
    have cj : Closed j := fun _ _ => rfl
    let σ := slots a n g x .stuck .stuck .stuck j
    have cl : ∀ i, Closed (σ i) := slots_closed ca cn cg cx cs cs cs j cj
    let arg := fill σ z
    have cz : Closed arg := Soundness.fill_closed cl ok.zero.closed
    obtain ⟨u,cu,hu,act⟩ := aligned 0 (Nat.zero_lt_succ k) arg cz (ok.zero.ok limit cl small rfl)
    let next := Spec.Term.app (.app g x) arg
    have cnext : Closed next := by
      intro y d; simp only [next,Spec.subst,cg y d,cx y d,cz y d]
    have cf : Closed (shift g j) := by
      intro y d; simp [shift,Spec.subst,cg y (d+1+1),cj y (d+1+1),
        show (1 == d+1+1) = false from by simp, show (0 == d+1+1) = false from by simp]
    have lit : Returns c j [] (.nat k) := ⟨1,rfl⟩
    refine .succ cu hu cnext (act x cx) ?_ (ih (b := false) cj cf cnext
      (aligned.next ok.succ limit small cg) (bounded_of_le small (by omega)) lit)
    obtain ⟨pat,rules,eq⟩ := ok.equations b a n g x j
    rw [eq]
    intro v hv
    refine Returns.of_gives (run_ok cl ?_ rules.2 ?_)
    · intro w hw
      simp only [succ,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨_,value.gives,fun _ => rfl⟩
      · exact ⟨_,(lit.succ limit small).unapp.gives,fun _ => rfl⟩
    · change Soundness.Gives (Soundness.call c.model (.app (.app
        (.proj ``PProd 0 (.app (fill σ go) j)) (shift g j)) next) []) v
      rw [ok.filled]
      exact hv.gives

end Lean.Kernel.VM.Refinement.FinFoldl
