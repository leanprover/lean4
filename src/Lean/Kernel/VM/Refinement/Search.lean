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
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Validate first-match list searches (`List.find?` and `List.brecOn` pair lookups). -/

namespace Lean.Kernel.VM.Refinement.SearchRule
open Lean Derive Soundness
open ArrayOps (Spine)

structure Keys where
  read : Option Name := none
  needle : Option Name := none

def project (name : Option Name) (t : Spec.Term) : Spec.Term :=
  match name with
  | none => t
  | some n => .app (.const n 0) t

def projected (name : Option Name) (i : Nat) : Pattern :=
  match name with
  | none => .hole i
  | some n => .app (.const n 0) (.hole i)

theorem fill_projected (σ : Nat → Spec.Term) (n i) :
    fill σ (projected n i) = project n (σ i) := by cases n <;> rfl

def Projection (c : Context) (name : Option Name) (α : ScalarType) (f : Value → Value) : Prop :=
  ∀ {s x t}, EnoughBytes c → Closed t → (α.rep c).holds (x,s) t →
    (NatRep c).holds (f x,s) (project name t)

def pairType (α β : ScalarType) : ScalarType :=
  .record ``Prod.mk 0 (.cons α (.cons β .nil))

-- Holes 0–2 are the element type, motive and captured key. Hole 3 is the
-- first component of a pair. Holes 4–7 contain the list, head, tail and
-- second component of a pair. Higher holes carry free variables of the step.
def start (f : Expr) : Pattern :=
  let step := (operator 0 f).replace fun i => .hole (i+8)
  let loop := Pattern.app (.app (.app (.const ``List.brecOn 2) (.hole 0)) (.hole 1)) (.hole 4)
  .app loop (.app step (.hole 2))

def inputs (ρ : Locals) (a b k z xs : Spec.Term) (x t y : Spec.Term := .stuck) : Nat → Spec.Term
  | i+8 => holeValues ρ (.sort .zero) (.sort .zero) i
  | i => slots a b k z xs x t y i

theorem inputs_closed (ρ : Locals) {a b k z xs x t : Spec.Term}
    (ca : Closed a) (cb : Closed b) (ck : Closed k) (cz : Closed z) (ct : Closed xs)
    (cx : Closed x) (cu : Closed t) (y : Spec.Term := .stuck) (cy : Closed y := by intro _ _; rfl) :
    ∀ i, Closed (inputs ρ a b k z xs x t y i) := by
  intro i
  unfold inputs
  split
  · exact holeValues_closed ρ _ _ _
  · exact slots_closed ca cb ck cz ct cx cu y cy _

theorem step_eq (ρ : Locals) (f : Expr) (a b k z xs x t y : Spec.Term) :
    fill (inputs ρ a b k z xs x t y) ((operator 0 f).replace fun i => .hole (i+8)) = ρ.read f := by
  rw [fill_replace]
  exact operator_fill ρ (.sort .zero) (.sort .zero) f 0

def rename (n : Nat) : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 2
  | 6 => .hole n
  | i+8 => .hole (i+8)
  | _ => .stuck

def body (h : Pattern) : Pattern := h.replace (rename 4)
def tail (h : Pattern) : Pattern := h.replace (rename 6)

def test (keys : Keys) (flip b : Bool) : Case :=
  let here := projected keys.read 3
  let needle := projected keys.needle 2
  let args := if flip then [needle,here] else [here,needle]
  [⟨.op ``Nat.beq args, if b then ``Bool.true else ``Bool.false, []⟩,
   Loop.consInput,
   ⟨.call 5 [], ``Prod.mk, [.hole 3,.hole 7]⟩]

def Step (c : Context) (keys : Keys) (flip : Bool) (next p : Pattern) :=
  Derive.run c.env c.limit [Loop.nilInput] p = some (.ctor ``Option.none []) ∧
  Derive.run c.env c.limit (test keys flip true) p = some (.ctor ``Option.some [.hole 7]) ∧
  Derive.run c.env c.limit (test keys flip false) p = some (.jump next)

instance (c : Context) (keys : Keys) (flip : Bool) (next p : Pattern) :
    Decidable (Step c keys flip next p) := by
  unfold Step
  infer_instance

structure Rules (c : Context) (keys : Keys) (p : Pattern) where
  hist : Pattern
  flip : Bool
  first : Step c keys flip (tail hist) p
  rest : Step c keys flip (tail hist) (body hist)

def detect (c : Context) (keys : Keys) (p : Pattern) (flip : Bool) : Option (Rules c keys p) := do
  let jump := Derive.run c.env c.limit (test keys flip false) p
  let some (.jump h) := jump | none
  letI : Decidable (Step c keys flip (tail h) p) := by
    unfold Step
    change Decidable (_ ∧ _ ∧ jump = _)
    infer_instance
  if ok : Step c keys flip (tail h) p ∧ Step c keys flip (tail h) (body h) then
    return ⟨h, flip, ok.1, ok.2⟩
  else none

def check (c : Context) (keys : Keys) (p : Pattern) : Option (Rules c keys p) :=
  detect c keys p false <|> detect c keys p true

section
variable {c : Context} {s : Store} {α β : ScalarType} {keys : Keys} {select : Value → Value}
  {cap x v tl : Value} {a b k z hd t : Spec.Term} {ρ : Locals}

def Fresh (ρ : Locals) (p : Pattern) : Prop :=
  ∀ a b k z xs x t y v, fill (inputs ρ a b k v xs x t y) p = fill (inputs ρ a b k z xs) p

theorem start_fresh (f : Expr) : Fresh ρ (start f) := by
  intro _ _ _ _ _ _ _ _ _
  simp only [start, fill, step_eq]
  rfl

theorem body_fresh (h : Pattern) : Fresh ρ (body h) := by
  intro _ _ _ _ _ _ _ _ _
  simp only [body, fill_replace]
  congr 1; funext i; unfold rename; split <;> rfl

theorem next_eq (h : Pattern) {xs x t y : Spec.Term} :
    fill (inputs ρ a b k z xs x t y) (tail h) =
      fill (inputs ρ a b k z t) (body h) := by
  simp only [body, tail, fill_replace]
  congr 1; funext i; unfold rename; split <;> rfl

theorem facts {σ : Nat → Spec.Term} {i j : Nat} {flip : Bool}
    (needle : Returns c (project keys.needle (σ 2)) [] (.nat i))
    (key : Returns c (project keys.read (σ 3)) [] (.nat j))
    (cons : Gives (Soundness.call c.model (σ 4) []) (.ctor ``List.cons [σ 5,σ 6]))
    (prod : Returns c (σ 5) [] (.ctor ``Prod.mk [σ 3,σ 7])) :
    holds c.model σ (test keys flip (j == i)) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · have eq : ∀ {a b : Nat} {t u : Spec.Term}, Returns c t [] (.nat a) → Returns c u [] (.nat b) →
        Returns c (bin ``Nat.beq t u) [] (boolHead (a == b)) := fun hx hy =>
      Returns.binary (op := fun x y => Spec.bool (x == y)) rfl hx hy rfl
    refine ⟨boolHead (j == i),?_,fun _ => rfl⟩
    cases flip <;>
      simp only [job, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil, fill_projected]
    · exact (eq key needle).unapp.unapp.gives
    · rw [show (j == i) = (i == j) by simp [Bool.beq_eq_decide_eq,eq_comm]]
      exact (eq needle key).unapp.unapp.gives
  rcases List.mem_cons.mp hr with rfl|hr
  · exact ⟨_,cons,fun _ => rfl⟩
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨_,prod.gives,fun _ => rfl⟩

theorem advance {σ : Nat → Spec.Term} {cs : Case} {inc u : Pattern} {n : Value}
    (limit : EnoughBytes c) (closed : ∀ i, Closed (σ i))
    (facts : holds c.model σ cs)
    (run : Derive.run c.env c.limit cs inc = some (.inc u))
    (h : (NatRep c).holds (n,s) (fill σ u)) :
    (NatRep c).holds (Find.advance n,s) (fill σ inc) := by
  rcases h with ⟨i,h,_,ret⟩|⟨why,h⟩
  · change n = .nat i at h
    subst n
    by_cases q : Scalar.bounded (i+1)
    · refine .inl ⟨i+1,ite_eq_left q,q,Returns.of_gives ?_⟩
      apply run_ok closed facts run
      obtain ⟨d,hd⟩ := ret.gives
      refine ⟨d,fun j hj => ?_⟩
      simp only [job,hd j hj]
      exact numeral_ok limit q
    · exact .inr ⟨``Nat.add,ite_eq_right q⟩
  · change n = .stuck why at h
    subst n
    exact .inr ⟨_,rfl⟩

def pairSecond : Value → Value
  | .ctor ``Prod.mk 0 fields => Find.answer (some fields[1]!)
  | _ => .stuck ``Prod.mk

theorem readPairs {n : Nat} (view : v.consView = .ctor ``List.cons 1 #[x,tl]) :
    Find.scanPairs select cap (n+1) v =
      match Find.pairKey select x, cap with
      | .nat i, .nat j =>
        if i == j then pairSecond x
        else Find.scanPairs select cap n tl
      | .stuck why, _ | _, .stuck why => .stuck why
      | _, _ => .stuck ``Nat.beq := by
  rw [Find.scanPairs, Find.scan, view]
  simp only [show #[x,tl][0]! = x by rfl, show #[x,tl][1]! = tl by rfl]
  cases Find.pairKey select x <;> cases cap <;> try rfl
  rename_i i j
  cases cmp : (i == j) <;> simp only [cmp, Bool.false_eq_true, ite_false, ite_true] <;> rfl

structure PairCell (c : Context) (s : Store) (α β : ScalarType)
    (name : Option Name) (select : Value → Value) (x : Value) (hd : Spec.Term) where
  left : Spec.Term
  right : Spec.Term
  n : Nat
  xv : Value
  out : Value
  cl : Closed left
  cr : Closed right
  eq : x = .ctor ``Prod.mk 0 #[xv,out]
  prod : Returns c hd [] (.ctor ``Prod.mk [left,right])
  code : Find.pairKey select x = .nat n
  get : Returns c (project name left) [] (.nat n)
  rep : ∀ s, (β.rep c).holds (out,s) right

theorem pairCell (proj : Projection c keys.read α select) (limit : EnoughBytes c)
    (data : ((pairType α β).rep c).holds (x,s) hd) :
    Nonempty (PairCell c s α β keys.read select x hd) ∨ ∃ why, Find.pairKey select x = .stuck why := by
  change (RecordRep c ``Prod.mk 0 [α.rep c,β.rep c]).holds (x,s) hd at data
  rcases data with ⟨⟨vs⟩,eq,us,ret,fields⟩|⟨why,eq⟩
  · change x = .ctor ``Prod.mk 0 _ at eq
    subst x
    change RecordFields _ _ vs _ at fields
    cases fields with
    | @cons _ xv _ left _ _ cl a rest =>
      cases rest with
      | @cons _ yv _ right _ _ cr b rest =>
        cases rest
        rcases proj limit cl (a s) with ⟨i,heq,_,read⟩|⟨why,heq⟩
        · exact .inl ⟨⟨left,right,i,xv,yv,cl,cr,rfl,ret,heq,read,b⟩⟩
        · exact .inr ⟨why,heq⟩
  · change x = .stuck why at eq
    subst x
    exact .inr ⟨why,rfl⟩

theorem loop {p q : Pattern} {xs : List Value} {r : Option Value}
    (rules : Rules c keys p) (step : Step c keys rules.flip (tail rules.hist) q)
    (fresh : Fresh ρ q) (limit : EnoughBytes c)
    (ca : Closed a) (cb : Closed b) (ck : Closed k) (cz : Closed z) (ct : Closed t)
    (proj : Projection c keys.read α select)
    (needle : (NatRep c).holds (cap,s) (project keys.needle k))
    (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x u => ((pairType α β).rep c).holds (x,s) u) xs r t)
    (fuel : Nat) :
    (OptionRep (β.rep c)).holds (Find.scanPairs select cap fuel v,s)
      (fill (inputs ρ a b k z t) q) := by
  induction fuel generalizing q t v xs r with
  | zero => exact .inr ⟨_,rfl⟩
  | succ n ih =>
    cases layout with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      cases sp with
      | nil g =>
        have use := inputs_closed ρ ca cb ck cz ct (show Closed .stuck from fun _ _ => rfl)
          (show Closed .stuck from fun _ _ => rfl)
        have fact : holds c.model (inputs ρ a b k z t) [Loop.nilInput] := by
          intro r hr
          obtain rfl := List.mem_singleton.mp hr
          exact ⟨_,g,fun _ => rfl⟩
        exact .inl ⟨_,_,_,rfl,_,Returns.of_gives (run_ok use fact step.1 ⟨0,fun _ _ => rfl⟩),.none⟩
    | @cons hd xs v tl r view suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        rw [readPairs view]
        obtain ⟨⟨row⟩⟩|⟨why,no⟩ := pairCell (keys := keys) proj limit hv
        case inr =>
          rw [no]
          cases cap <;> exact .inr ⟨_,rfl⟩
        rw [row.code]
        obtain ⟨i,eq,_,ret⟩|⟨why,eq⟩ := needle
        case inr =>
          change cap = .stuck why at eq
          rw [eq]
          exact .inr ⟨_,rfl⟩
        change cap = .nat i at eq
        subst cap
        let σ := inputs ρ a b k row.left t u w row.right
        have closed : ∀ j, Closed (σ j) := inputs_closed ρ ca cb ck row.cl ct hu hw row.right row.cr
        have known := facts (keys := keys) (flip := rules.flip) (σ := σ) ret row.get hg row.prod
        rw [← fresh a b k z t u w row.right row.left]
        change (OptionRep _).holds _ (fill σ q)
        cases cmp : (row.n == i) with
        | true =>
          rw [cmp] at known
          simp only [cmp, ite_true, row.eq, pairSecond, show #[row.xv,row.out][1]! = row.out from rfl]
          exact .inl ⟨_,_,_,rfl,_,Returns.of_gives
            (run_ok closed known step.2.1 ⟨0,fun _ _ => rfl⟩),.some (closed 7) row.rep⟩
        | false =>
          rw [cmp] at known
          simp only [cmp, Bool.false_eq_true, ite_false]
          have recOK := ih rules.rest (body_fresh _) hw suffix rest
          refine recOK.imp_left ?_
          rintro ⟨nm,tag,fields,eq,args,ret,shape⟩
          refine ⟨nm,tag,fields,eq,args,Returns.of_gives ?_,shape⟩
          apply run_ok closed known step.2.2
          simp only [job,σ,next_eq,body_fresh rules.hist a b k z w .stuck .stuck .stuck row.left]
          exact ret.gives

theorem correct {f : Expr} (rules : Rules c keys (start f))
    (limit : EnoughBytes c) (ca : Closed a) (cb : Closed b) (ck : Closed k) (cz : Closed z) (ct : Closed t)
    (proj : Projection c keys.read α select)
    (needle : (NatRep c).holds (cap,s) (project keys.needle k))
    (input : (ChunkRep ((pairType α β).rep c)).holds (v,s) t) (fuel : Nat) :
    (OptionRep (β.rep c)).holds (Find.scanPairs select cap fuel v,s)
      (fill (inputs ρ a b k z t) (start f)) := by
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := input
  · exact loop rules rules.first (start_fresh f) limit ca cb ck cz ct proj needle layout (sp s) fuel
  · change v = .stuck why at h
    subst v
    cases fuel <;> exact .inr ⟨_,rfl⟩

end

namespace FindRule

variable {c : Context} {s : Store} {ty : ScalarType}
  {a f t : Spec.Term} {p q : Pattern} {v cap : Value}
  {xs : List Value} {r : Option Value} {select : Value → Value}

def start : Pattern := .app (.app (.app (.const ``List.find? 1) (.hole 0)) (.hole 2)) (.hole 4)

def rename (n : Nat) : Nat → Pattern
  | 2 => .hole 2
  | 6 => .hole n
  | _ => .hole 0

def body (p : Pattern) := p.replace (rename 4)
def tail (p : Pattern) := p.replace (rename 6)

def Step (c : Context) (p q : Pattern) : Prop :=
  Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``Option.none []) ∧
  Derive.run c.env c.limit (Loop.predCase true) q = some (.ctor ``Option.some [.hole 5]) ∧
  Derive.run c.env c.limit (Loop.predCase false) q = some (.jump (tail p))

instance (c : Context) (p q : Pattern) : Decidable (Step c p q) := by
  unfold Step
  infer_instance

def check (c : Context) : Bool :=
  match Derive.run c.env c.limit (Loop.predCase false) start with
  | some (.jump p) => decide (Step c p start ∧ Step c p (body p))
  | _ => false

theorem fresh (p : Pattern) (a f t x y : Spec.Term) :
    fill (slots a a f a t x y) (body p) = fill (slots a a f a t) (body p) := by
  rw [body, fill_replace, fill_replace]
  congr 1; funext i; unfold rename; split <;> rfl

theorem advance (p : Pattern) (a f t x y : Spec.Term) :
    fill (slots a a f a t x y) (tail p) = fill (slots a a f a y) (body p) := by
  rw [body, tail, fill_replace, fill_replace]
  congr 1; funext i; unfold rename; split <;> rfl

def equal (a b : Value) : Value :=
  match a, b with
  | .nat x, .nat y => .bool (x == y)
  | _, _ => .stuck `expectedNat

def test (select : Value → Value) (cap x : Value) : Value :=
  equal (select x) cap

theorem equal_bool {x y : Value} {b : Bool} (h : equal x y = .bool b) :
    ∃ a d, x = .nat a ∧ y = .nat d ∧ (a == d) = b := by
  unfold equal at h
  split at h
  · rename_i a d
    refine ⟨a,d,rfl,rfl,?_⟩
    cases b <;> cases h' : (a == d) <;> simp [h',Value.bool] at *
  · cases b <;> cases h

theorem scan (spec : Step c p (body p)) (step : Step c p q)
    (ca : Closed a) (cf : Closed f) (ct : Closed t)
    (ok : TraversalRule.Callback (ty.rep c) (BoolRep c) s (test select cap) f)
    (layout : Chunk.Layout v xs r) (sp : Spine c.model (fun x z => (ty.rep c).holds (x,s) z) xs r t)
    (freshQ : ∀ x y, fill (slots a a f a t x y) q = fill (slots a a f a t) q)
    (fuel : Nat) :
    (OptionRep (ty.rep c)).holds (Find.scan select cap fuel v,s) (fill (slots a a f a t) q) := by
  induction fuel generalizing t v xs r q with
  | zero => exact .inr ⟨_,rfl⟩
  | succ k ih =>
    cases layout with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      cases sp with
      | nil g => exact .inl ⟨_,_,_,rfl,_,Returns.of_gives (TraversalRule.readNil ct ca ca cf g step.1),.none⟩
    | @cons x xs v tl r head suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        rw [← freshQ u w, Find.scan, head]
        simp only [show #[x,tl][0]! = x from rfl,show #[x,tl][1]! = tl from rfl]
        obtain ⟨b,eq,ret⟩|⟨why,eq⟩ := ok x u hu hv s
        case inr =>
          change equal (select x) cap = .stuck why at eq
          split
          · rename_i heq
            rw [heq] at eq
            simp [equal,Value.bool] at eq
            split at eq <;> contradiction
          all_goals exact .inr ⟨_,rfl⟩
        change equal (select x) cap = .bool b at eq
        obtain ⟨m,n,hm,hn,cmp⟩ := equal_bool eq
        rw [hm, hn]
        have known := TraversalRule.predFacts a hg ret
        have use := slots_closed ca ca cf ca ct hu hw
        cases b with
        | true =>
          simp only [cmp, ite_true]
          exact .inl ⟨_,_,_,rfl,_,Returns.of_gives
            (run_ok use known step.2.1 ⟨0,fun _ _ => rfl⟩),.some hu (ScalarType.restate hv)⟩
        | false =>
          have recOK := ih spec hw suffix rest (fresh p a f w)
          rw [hn] at recOK
          simp only [cmp, Bool.false_eq_true, ite_false]
          refine recOK.imp_left ?_
          rintro ⟨nm,tag,fields,eq,args,ret,shape⟩
          refine ⟨nm,tag,fields,eq,args,Returns.of_gives ?_,shape⟩
          apply run_ok use known step.2.2
          simp only [job,advance]
          exact ret.gives

theorem correct (det : check c) (ca : Closed a) (cf : Closed f) (ct : Closed t)
    (ok : TraversalRule.Callback (ty.rep c) (BoolRep c) s (test select cap) f)
    (src : (ChunkRep (ty.rep c)).holds (v,s) t) (fuel : Nat) :
    (OptionRep (ty.rep c)).holds (Find.scan select cap fuel v,s)
      (apps (.const ``List.find? 1) [a,f,t]) := by
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := src
  · unfold check at det
    split at det
    · obtain ⟨step,spec⟩ := of_decide_eq_true det
      exact scan spec step ca cf ct ok layout (sp s) (fun _ _ => rfl) fuel
    · contradiction
  · change v = .stuck why at h
    subst v
    cases fuel <;> exact .inr ⟨_,rfl⟩

end FindRule
end Lean.Kernel.VM.Refinement.SearchRule
