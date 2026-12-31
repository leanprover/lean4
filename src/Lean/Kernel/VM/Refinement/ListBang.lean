/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Number

import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ListSlice
import all Lean.Kernel.VM.Symbolic

import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Refinement.BRecListAccRules

/-!
Validate indexed list reads and updates by checking the step function on nil,
zero and successor. List.brecOn has the same equations in the initial call
and in the recursive history.
-/

namespace Lean.Kernel.VM.Refinement.ListIndex
open Lean Derive BRec Accumulator
open Soundness (fill run_ok slots slots_closed Closed fill_closed holds fill_replace)
open ArrayOps (Spine)

inductive Mode where
  | optional
  | total
  | update

def Mode.name : Mode → Name
  | .optional => ``List.get?Internal
  | .total => ``List.get!Internal
  | .update => ``List.set

def Mode.args : Mode → List Pattern
  | .optional => [.hole 0, .hole 4, .hole 2]
  | .total => [.hole 0, .hole 3, .hole 4, .hole 2]
  | .update => [.hole 0, .hole 4, .hole 2, .hole 3]

def Mode.arity : Mode → Nat
  | .update => 2
  | _ => 1

def Mode.extra {α : Type} (op : Mode) (b z : α) : List α :=
  match op with
  | .update => [b,z]
  | _ => [b]

def Mode.apply (op : Mode) (p : Pattern) :=
  (op.extra (.hole 2) (.hole 3)).foldl Pattern.app p

def Mode.base (op : Mode) (p : Pattern) :=
  match op, p with
  | .update, .app (.app q _) _ => q
  | _, .app q _ => q
  | _, _ => .stuck

def Mode.miss : Mode → Head
  | .optional => .ctor ``Option.none []
  | .total => .jump (.proj ``Inhabited 0 (.hole 3))
  | .update => .ctor ``List.nil []

def Mode.hit : Mode → Head
  | .optional => .ctor ``Option.some [.hole 5]
  | .total => .call 5 []
  | .update => .ctor ``List.cons [.hole 3,.hole 6]

def Mode.advance (op : Mode) : Head :=
  let next : Pattern := .app (.proj ``PProd 0 (.hole 1)) (.hole 7)
  match op with
  | .update => .ctor ``List.cons [.hole 5,.app next (.hole 3)]
  | _ => .jump next

def optional : List Value → Value
  | [] => .ctor ``Option.none 0 #[]
  | x :: _ => .ctor ``Option.some 1 #[x]

def total (z : Value) : List Value → Value
  | [] => z
  | x :: _ => x

def Result (op : Mode) (c : Context) (ty : ScalarType) (s : Store)
    (xs : List Value) (rest : Option Value) (n : Nat) (z : Value) (t : Spec.Term) : Prop :=
  match op with
  | .optional => ((ScalarType.option ty).rep c).holds (optional (xs.drop n),s) t
  | .total => (ty.rep c).holds (total z (xs.drop n),s) t
  | .update => Spine c.model (fun x u => (ty.rep c).holds (x,s) u) (xs.set n z) rest t

-- The method may retain the element type and the fixed dictionary or replacement.
def fixed : Nat → Pattern
  | 0 => .hole 0
  | 3 => .hole 3
  | _ => .stuck

def empty (f : Pattern) : Pattern :=
  .app (.app f (.app (.const ``List.nil 1) (.hole 0))) (.const ``PUnit.unit 1)

def step (f : Pattern) : Pattern :=
  .app (.app f (.app (.app (.app (.const ``List.cons 1) (.hole 0)) (.hole 5)) (.hole 6)))
    (.hole 1)

def root (m f : Pattern) : Pattern :=
  .app (.app (.app (.app (.const ``List.brecOn 2) (.hole 0)) m) (.hole 4)) f

def equations (c : Context) (op : Mode) (f : Pattern) : Prop :=
  f.bounded 0 ∧ f.replace fixed = f ∧
  Derive.run c.env c.limit [] (op.apply (empty f)) = some op.miss ∧
  Derive.run c.env c.limit Loop.zeroCase (op.apply (step f)) = some op.hit ∧
  Derive.run c.env c.limit Loop.succCase (op.apply (step f)) = some op.advance

instance (c : Context) (op : Mode) (f : Pattern) : Decidable (equations c op f) := by
  unfold equations
  infer_instance

def check (raw : Context) (op : Mode) : Bool :=
  let c : Context := ⟨raw.env,raw.limit,none⟩
  match c.env.find? op.name with
  | some (.defnInfo d) =>
    d.levelParams.length == 1 && d.safety == .safe && fits 1536 [d.value] &&
    match batch [] d.value op.args with
    | (p,[]) =>
      match op.base p with
      | .app (.app (.app (.app (.const ``List.brecOn 2) (.hole 0)) m) (.hole 4)) f =>
        decide (p = op.apply (root m f)) && m.bounded 0 && decide (equations c op f) &&
          (Accumulator.check c op.arity list).isSome
      | _ => false
    | _ => false
  | _ => false

variable {c : Context} {ty : ScalarType} {s : Store} {xs : List Value} {rest : Option Value}
  {a t b z : Spec.Term} {deflt : Value} {f go : Pattern} {n : Nat} {op : Mode}

def fn (f : Pattern) (a z : Spec.Term) := fill (slots a a a z a) f

theorem fixedAt {f : Pattern} (ok : f.replace fixed = f)
    (a h b z t x y k : Spec.Term) : fill (slots a h b z t x y k) f = fn f a z := by
  unfold fn
  rw [← ok, fill_replace, fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem liftResult {u : Spec.Term}
    (h : Observes c t u) (hv : Result op c ty s xs rest n deflt u) : Result op c ty s xs rest n deflt t := by
  have red : ArrayOps.Reduces c.model t u := fun _ r => (h (.of_gives r)).gives
  cases op with
  | optional => exact ArrayGet.AtHead.scalar (.option ty) red hv
  | total => exact ArrayGet.AtHead.scalar ty red hv
  | update => exact Spine.lift hv red

theorem loop {m : Spec.Term}
    (ok : equations c op f) (law : Laws c go op.arity list) (cm : Closed m)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (src : Spine c.model (fun x u => (ty.rep c).holds (x,s) u) xs rest t)
    (available : xs.drop n = [] → rest = none)
    (item : op = .update → (ty.rep c).holds (deflt,s) z)
    (fallback : op = .total → xs.drop n = [] → (ty.rep c).holds (deflt,s) (.proj ``Inhabited 0 z))
    (hn : Returns c b [] (.nat n)) (small : numBytes n ≤ c.limit) (initial : Bool) :
    Result op c ty s xs rest n deflt
      (apps (recur go initial m (fn f a z) t list a) (op.extra b z)) := by
  have cf : Closed (fn f a z) := fill_closed (ArrayOps.slots_default ca ca cz ca) ok.1
  have hcl (b : Spec.Term) (hb : Closed b) : ∀ t ∈ op.extra b z, Closed t := by
    cases op <;> simp [Mode.extra,hb,cz]
  have len (b : Spec.Term) : (op.extra b z).length = op.arity := by cases op <;> rfl
  induction xs generalizing n t b initial with
  | nil =>
    have hr := available List.drop_nil
    subst rest
    cases src with
    | nil hg =>
      apply liftResult (law.nil initial cm cf ct (hcl b cb) (len b) ca (.of_gives hg))
      have cl := ArrayOps.slots_default ca cb cz ct
      rw [← fixedAt ok.2.1 a a b z t .stuck .stuck .stuck]
      have ret := fun {v : Spec.Value} => run_ok (v := v) (ctx := c.model) cl (by intro i hi; contradiction) ok.2.2.1
      cases op with
      | update => exact .nil (ret ⟨0,fun _ _ => rfl⟩)
      | optional =>
        simp only [Result,List.drop_nil]
        exact .inl ⟨_,_,_,rfl,_,.of_gives (ret ⟨0,fun _ _ => rfl⟩),.none⟩
      | total =>
        simp only [Result,List.drop_nil]
        exact ArrayGet.AtHead.scalar ty (fun _ => ret) (fallback rfl List.drop_nil)
  | cons x xs ih =>
    cases src with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      apply liftResult (law.cons initial cm cf ct (hcl b cb) (len b) ca cv cw (.of_gives hg))
      let h := history go m (fn f a z) w a
      have ch : Closed h := law.start.history_closed cm cf cw a ca
      cases n with
      | zero =>
        rw (occs := .pos [1]) [← fixedAt ok.2.1 a h b z t v w .stuck]
        have cl := slots_closed ca ch cb cz ct cv cw
        have hc : holds c.model (slots a h b z t v w) Loop.zeroCase := by
          intro k hk
          simp [Loop.zeroCase] at hk
          rcases hk with rfl|rfl
          · exact ⟨_,hn.gives,fun _ => rfl⟩
          · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
        have ret := fun {v : Spec.Value} => run_ok (v := v) cl hc ok.2.2.2.1
        cases op with
        | update => exact .cons (item rfl) cz cw (ret ⟨0,fun _ _ => rfl⟩) hr
        | optional =>
          exact .inl ⟨_,_,_,rfl,_,.of_gives (ret ⟨0,fun _ _ => rfl⟩),.some cv (ScalarType.restate hv)⟩
        | total => exact ArrayGet.AtHead.scalar ty (fun _ => ret) hv
      | succ n =>
        let k := Spec.Term.lit (.natVal n)
        have ck : Closed k := fun _ _ => rfl
        have cl := slots_closed ca ch cb cz ct cv cw k ck
        have tail := ih cw ck hr (fun e => available e) (fun p e => fallback p e)
          (.of_gives (.step ⟨0,fun _ _ => rfl⟩))
          (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) small) false
        rw (occs := .pos [1]) [← fixedAt ok.2.1 a h b z t v w k]
        have ret := fun {v : Spec.Value} => run_ok (v := v) cl (Spine.succ hn.gives small rfl) ok.2.2.2.2
        cases op with
        | optional => exact ArrayGet.AtHead.scalar (.option ty) (fun _ => ret) tail
        | total => exact ArrayGet.AtHead.scalar ty (fun _ => ret) tail
        | update =>
          have closed : Closed (.app (.app (.proj ``PProd 0 h) k) z) := by
            intro u d; simp only [Spec.subst,ch u d,ck u d,cz u d]
          exact .cons hv cv closed (ret ⟨0,fun _ _ => rfl⟩) tail

theorem lookup (ok : check c op) (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (src : Spine c.model (fun x u => (ty.rep c).holds (x,s) u) xs rest t)
    (available : xs.drop n = [] → rest = none)
    (item : op = .update → (ty.rep c).holds (deflt,s) z)
    (fallback : op = .total → xs.drop n = [] → (ty.rep c).holds (deflt,s) (.proj ``Inhabited 0 z))
    (hn : Returns c b [] (.nat n)) (small : numBytes n ≤ c.limit) :
    Result op c ty s xs rest n deflt
      (apps (.const op.name 1) (op.args.map (fill (slots a a b z t)))) := by
  unfold check at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i d hd
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨arity,safe⟩,_⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i p he
  split at ok <;> try contradiction
  rename_i m f hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨rfl,bd⟩,eqs⟩,⟨go,law⟩,_⟩ := ok
  have cl := ArrayOps.slots_default ca cb cz ct
  have rules : Laws c go op.arity list :=
    ⟨⟨law.start.base,law.start.step,law.start.fresh,law.start.bounded⟩,
      ⟨law.step.base,law.step.step,law.step.fresh,law.step.bounded⟩⟩
  have ret := loop (c := c) eqs rules (fill_closed cl bd) ca ct cb cz src available item fallback hn small true
  refine liftResult ?_ ret
  intro v hv
  apply (Returns.apps_iff _).mpr
  apply Reduces.delta (show Spec.primitive? c.env c.limit op.name 1 = none by cases op <;> rfl) hd arity (by
    cases e : d.safety <;> rw [e] at safe <;> first | contradiction | rfl)
  rw [List.append_nil]
  refine Returns.of_gives (Soundness.batch_nil cl d.value op.args ?_)
  rw [he]
  rw [← fixedAt eqs.2.1 a a b z t .stuck .stuck .stuck] at hv
  cases op <;> exact hv.gives

end Lean.Kernel.VM.Refinement.ListIndex

namespace Lean.Kernel.VM.Refinement.ListBang
open Lean Derive
open Soundness (Closed)
open ArrayOps (Spine)

def check (c : Context) := ListIndex.check c .total

def value := ListIndex.total

variable {c : Context} {ty : ScalarType} {s : Store} {xs : List Value} {rest : Option Value}
  {a t b z : Spec.Term} {deflt : Value} {n : Nat}

theorem lookup (ok : check c) (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (src : Spine c.model (fun x u => (ty.rep c).holds (x,s) u) xs rest t)
    (available : xs.drop n = [] → rest = none)
    (fallback : xs.drop n = [] → (ty.rep c).holds (deflt,s) (.proj ``Inhabited 0 z))
    (hn : Returns c b [] (.nat n)) (small : numBytes n ≤ c.limit) :
    (ty.rep c).holds (value deflt (xs.drop n),s) (apps (.const ``List.get!Internal 1) [a,z,t,b]) := by
  exact ListIndex.lookup (op := .total) ok ca ct cb cz src available
    (by intro h; contradiction) (fun _ => fallback) hn small

end Lean.Kernel.VM.Refinement.ListBang
