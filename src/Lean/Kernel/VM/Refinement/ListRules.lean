/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs

/-! List equality, prefix comparison and membership use the element comparator supplied by the source term. -/

namespace Lean.Kernel.VM.Refinement.ListComparison
open Lean Derive Refinement
open Soundness (Closed slots slots_closed fill fill_replace run_ok)
open ArrayOps (Spine)

abbrev applied (n : Name) (a b x y : Spec.Term) :=
  Spec.Term.app (.app (.app (.app (.const n 1) a) b) x) y

def Compares (c : Refinement.Context) (ty : ScalarType) (cmp : Binary)
    (a b : Spec.Term) : Prop :=
  ∀ ⦃x y l r s⦄, Closed l → Closed r →
    (ty.rep c).holds (x,s) l → (ty.rep c).holds (y,s) r →
    (BoolRep c).holds (cmp x y,s) (applied ``BEq.beq a b l r)

open BRec Accumulator

def method (name : Name) (k : Nat) (a b : Pattern) : Pattern :=
  .app (.app (.const name k) a) b

def step (f xs hist : Pattern) : Pattern :=
  .app (.app (.app f xs) hist) (.hole 3)

-- Use the same step function for the first row and all recursive rows.
-- The history takes the place of the left list in slot 2.
open Equal in
def compareStep (allowSuffix : Bool) (c : Refinement.Context) (f : Pattern) : Bool :=
  let run := Derive.run c.env c.limit
  let nil := step f (.app (.const ``List.nil 1) (.hole 0)) (.const ``PUnit.unit 1)
  let cons := step f (.app (.app (.app (.const ``List.cons 1) (.hole 0)) (.hole 4)) (.hole 6)) (.hole 2)
  decide (run [rightNil] nil = some (.ctor ``Bool.true [])) &&
  decide (run [rightCons] nil = some (.ctor (if allowSuffix then ``Bool.true else ``Bool.false) [])) &&
  decide (run [rightNil] cons = some (.ctor ``Bool.false [])) &&
  decide (run (both false).tail cons = some (.ctor ``Bool.false [])) &&
  decide (run (both true).tail cons = some (.jump (.app (.proj ``PProd 0 (.hole 2)) (.hole 7))))

def args : List Pattern := [.hole 0,.hole 1,.hole 2,.hole 3]

def compareCheck (allowSuffix : Bool) (raw : Refinement.Context) (name : Name) : Bool :=
  let c : Refinement.Context := ⟨raw.env,raw.limit,none⟩
  match c.env.find? name with
  | some (.defnInfo d) =>
    (Spec.primitive? c.env c.limit name 1).isNone && d.levelParams.length == 1 &&
    d.safety == .safe && fits 1536 [d.value] &&
    match batch [] d.value args with
    | (.app (.app (.app (.app (.app (.const ``List.brecOn 2) (.hole 0)) m) (.hole 2))
          (.app (.app (.const g k) (.hole 0)) (.hole 1))) (.hole 3),[]) =>
      m.bounded 0 && compareStep allowSuffix c (method g k (.hole 0) (.hole 1)) &&
        (Accumulator.check c 1 list).isSome
    | _ => false
  | _ => false

def compareLists (allowSuffix : Bool) (cmp : Binary) : Nat → Value → Value → Value
  | 0, _, _ => .stuck (if allowSuffix then ``List.isPrefixOf else ``List.beq)
  | k+1, l, r =>
    match l.consView, r.consView with
    | .ctor ``List.nil _ _, .ctor ``List.nil _ _ => .bool true
    | .ctor ``List.nil _ _, .ctor ``List.cons _ _ => .bool allowSuffix
    | .ctor ``List.cons _ _, .ctor ``List.nil _ _ => .bool false
    | .ctor ``List.cons _ xs, .ctor ``List.cons _ ys =>
      match cmp xs[0]! ys[0]! with
      | .ctor ``Bool.true _ _ => compareLists allowSuffix cmp k xs[1]! ys[1]!
      | .ctor ``Bool.false _ _ => .bool false
      | _ => .stuck (if allowSuffix then ``List.isPrefixOf else ``List.beq)
    | _, _ => .stuck (if allowSuffix then ``List.isPrefixOf else ``List.beq)

def equal := compareLists false

def contains (cmp : Binary) (key : Value) : Nat → Value → Value
  | 0, _ => .stuck ``List.elem
  | k+1, l =>
    match l.consView with
    | .ctor ``List.nil _ _ => .bool false
    | .ctor ``List.cons _ xs =>
      match cmp key xs[0]! with
      | .ctor ``Bool.true _ _ => .bool true
      | .ctor ``Bool.false _ _ => contains cmp key k xs[1]!
      | _ => .stuck ``List.elem
    | _ => .stuck ``List.elem

variable {c : Refinement.Context} {a b l r : Spec.Term} {ty : ScalarType} {s : Store}
  {cmp : Binary} {v w : Value} {p q : Pattern}

theorem lift {x : Value} {t u : Spec.Term}
    (h : Observes c t u) (hv : (BoolRep c).holds (x,s) u) : (BoolRep c).holds (x,s) t :=
  hv.imp_left fun ⟨b,e,r⟩ => ⟨b,e,h r⟩

theorem holds_one {σ : Nat → Spec.Term} (x : Assumption) {fs : List Spec.Term}
    (g : Soundness.Gives (Soundness.job c.model σ x.head) (.ctor x.name fs))
    (hfs : fs = x.fields.map (fill σ) := by rfl) :
    Soundness.holds c.model σ [x] := by
  intro i hi
  rw [List.mem_singleton.mp hi]
  exact ⟨_, g, fun _ => congrArg (fun xs => some (x.name, xs)) hfs⟩

theorem run_one {σ : Nat → Spec.Term} {x : Assumption} {fs : List Spec.Term} {v : Spec.Value} {h : Head}
    (hs : ∀ i, Closed (σ i)) (he : Derive.run c.env c.limit [x] p = some h)
    (gx : Soundness.Gives (Soundness.job c.model σ x.head) (.ctor x.name fs))
    (ok : Soundness.Gives (Soundness.job c.model σ h) v)
    (hfs : fs = x.fields.map (fill σ) := by rfl) :
    Returns c (fill σ p) [] v :=
  .of_gives (run_ok (ctx := c.model) hs (holds_one x gx hfs) he ok)

theorem holds_two {σ : Nat → Spec.Term} (x y : Assumption) {fx fy : List Spec.Term}
    (gx : Soundness.Gives (Soundness.job c.model σ x.head) (.ctor x.name fx))
    (gy : Soundness.Gives (Soundness.job c.model σ y.head) (.ctor y.name fy))
    (hfx : fx = x.fields.map (fill σ) := by rfl)
    (hfy : fy = y.fields.map (fill σ) := by rfl) :
    Soundness.holds c.model σ [x, y] := by
  intro i hi
  rcases List.mem_cons.mp hi with h | hi
  · rw [h]; exact ⟨_, gx, fun _ => congrArg (fun xs => some (x.name, xs)) hfx⟩
  · exact holds_one y gy hfy i hi

theorem same {allowSuffix : Bool} {xs ys : List Value} {h k : Option Value}
    {g : Name} {u : Nat} {m : Spec.Term} {go : Pattern}
    (law : Laws c go 1 list) (cm : Closed m)
    (ca : Closed a) (cb : Closed b) (test : Compares c ty cmp a b)
    (checks : compareStep allowSuffix c (method g u (.hole 0) (.hole 1)))
    (cl : Closed l) (cr : Closed r)
    (left : Chunk.Layout v xs h) (right : Chunk.Layout w ys k)
    (ls : Spine c.model (fun x z => (ty.rep c).holds (x,s) z) xs h l)
    (rs : Spine c.model (fun x z => (ty.rep c).holds (x,s) z) ys k r)
    (initial : Bool) (fuel : Nat) :
    (BoolRep c).holds (compareLists allowSuffix cmp fuel v w,s)
      (apps (recur go initial m (.app (.app (.const g u) a) b) l list a) [r]) := by
  have cs : Closed .stuck := fun _ _ => rfl
  have cf : Closed (.app (.app (.const g u) a) b) := by
    intro x j; simp only [Spec.subst,ca x j,cb x j]
  induction fuel generalizing l r v w xs ys h k initial with
  | zero => exact .inr ⟨_,rfl⟩
  | succ n ih =>
    simp only [compareStep, Bool.and_eq_true, decide_eq_true_eq] at checks
    obtain ⟨⟨⟨⟨nn,nc⟩,cn⟩,ne⟩,eq⟩ := checks
    cases left with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      cases ls with
      | nil gl =>
        apply lift (law.nil initial cm cf cl (by simpa) rfl ca (.of_gives gl))
        cases right with
        | blocked why => exact .inr ⟨_,rfl⟩
        | nil =>
          cases rs with
          | nil gr =>
            exact .inl ⟨true,rfl,run_one (slots_closed ca cb cs cr cs cs cs) nn gr ⟨0,fun _ _ => rfl⟩⟩
        | cons hw _ =>
          cases rs with
          | @cons _ _ _ _ y t _ cy ct gr _ =>
            rw [compareLists,hw]
            exact .inl ⟨allowSuffix,rfl,run_one (slots_closed ca cb cs cr cs cy cs t ct) nc gr
              ⟨0,fun _ _ => by cases allowSuffix <;> rfl⟩⟩
    | @cons x _ _ tail _ hv rem =>
      cases ls with
      | @cons _ _ _ _ j t hx cj ct gl tl =>
        apply lift (law.cons initial cm cf cl (by simpa) rfl ca cj ct (.of_gives gl))
        let h := history go m (.app (.app (.const g u) a) b) t a
        have ch : Closed h := law.start.history_closed cm cf ct a ca
        rw [compareLists,hv]
        cases right with
        | blocked why => exact .inr ⟨_,rfl⟩
        | nil =>
          cases rs with
          | nil gr =>
            exact .inl ⟨false,rfl,run_one (slots_closed ca cb ch cr cj cs ct) cn gr ⟨0,fun _ _ => rfl⟩⟩
        | @cons y _ _ rest _ hw suffix =>
          cases rs with
          | @cons _ _ _ _ z a' hy cz cu gr tr =>
            rw [hw]
            simp only [show #[x,tail][0]! = x from rfl,show #[y,rest][0]! = y from rfl]
            rcases test cj cz hx hy with ⟨bit,hb,ret⟩|⟨why,hb⟩
            case inr =>
              change cmp x y = .stuck why at hb
              rw [hb]
              exact .inr ⟨_,rfl⟩
            change cmp x y = .bool bit at hb
            rw [hb]
            have known : Soundness.holds c.model (slots a b h r j z t a') (Equal.both bit).tail :=
              holds_two _ _ gr ret.unapp.unapp.unapp.unapp.gives
            have use := slots_closed ca cb ch cr cj cz ct a' cu
            cases bit with
            | false =>
              have ret := run_ok (v := boolHead false) use known ne ⟨0,fun _ _ => rfl⟩
              exact .inl ⟨false,rfl,.of_gives ret⟩
            | true =>
              refine (ih ct cu rem suffix tl tr false).imp_left ?_
              rintro ⟨value,hv,out⟩
              have ret := run_ok (v := boolHead value) use known eq out.gives
              exact ⟨value,hv,.of_gives ret⟩

theorem compare_ok {allowSuffix : Bool} {name : Name}
    (ok : compareCheck allowSuffix c name)
    (ca : Closed a) (cb : Closed b) (test : Compares c ty cmp a b)
    (cl : Closed l) (cr : Closed r)
    (left : (ChunkRep (ty.rep c)).holds (v,s) l)
    (right : (ChunkRep (ty.rep c)).holds (w,s) r) (fuel : Nat) :
    (BoolRep c).holds (compareLists allowSuffix cmp fuel v w,s) (applied name a b l r) := by
  obtain ⟨xs,h,left,ls⟩ := Chunk.expose left
  obtain ⟨ys,k,right,rs⟩ := Chunk.expose right
  unfold compareCheck at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i d hd
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨prim,arity⟩,safe⟩,_⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i m g u he
  simp only [Bool.and_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨⟨bd,steps⟩,⟨go,law⟩,_⟩ := ok
  have rules : Laws c go 1 list :=
    ⟨⟨law.start.base,law.start.step,law.start.fresh,law.start.bounded⟩,
      ⟨law.step.base,law.step.step,law.step.fresh,law.step.bounded⟩⟩
  have st : Closed .stuck := fun _ _ => rfl
  have closed := slots_closed ca cb cl cr st st st
  refine lift ?_ (same rules (Soundness.fill_closed closed bd) ca cb test steps cl cr left right
    (ls s) (rs s) true fuel)
  intro x hx
  apply Returns.app
  apply Returns.app
  apply Returns.app
  apply Returns.app
  apply Reduces.delta prim hd arity (by
    cases e : d.safety <;> rw [e] at safe <;> first | contradiction | rfl)
  refine Returns.of_gives (Soundness.batch_nil closed d.value args ?_)
  rw [he]
  exact hx.gives

theorem equal_ok (ok : compareCheck false c ``List.beq)
    (ca : Closed a) (cb : Closed b) (test : Compares c ty cmp a b)
    (cl : Closed l) (cr : Closed r)
    (left : (ChunkRep (ty.rep c)).holds (v,s) l)
    (right : (ChunkRep (ty.rep c)).holds (w,s) r) (fuel : Nat) :
    (BoolRep c).holds (equal cmp fuel v w,s) (applied ``List.beq a b l r) := by
  exact compare_ok (c := c) (allowSuffix := false) (name := ``List.beq) ok
    ca cb test cl cr left right fuel

def testMask (i : Nat) : Pattern := if i < 5 then .hole i else .stuck

structure Member (c : Refinement.Context) (q : Pattern) where
  body : Pattern
  fixed : q.replace testMask = q
  stable : body.replace testMask = body
  first : Elem.step c.env c.limit q (body.replace DecideList.update)
  step : Elem.step c.env c.limit body (body.replace DecideList.update)

def member (c : Refinement.Context) (q : Pattern) : Option (Member c q) := do
  let some (.jump t) := Derive.run c.env c.limit (Elem.test false) q | none
  let body := t.replace DecideList.rename
  let tail := body.replace DecideList.update
  if ok : q.replace testMask = q ∧ body.replace testMask = body ∧
      Elem.step c.env c.limit q tail ∧ Elem.step c.env c.limit body tail then
    return ⟨body,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  else none

theorem fixed {q : Pattern} (stable : q.replace testMask = q)
    (a b l law r x t : Spec.Term) :
    fill (slots a b l law r x t) q = fill (slots a b l law r) q := by
  rw [← stable,fill_replace,fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | i+5 => simp [testMask,show ¬ i + 5 < 5 by omega,fill]

theorem update (p : Pattern) (a b l law r x t : Spec.Term) :
    fill (slots a b l law r x t) (p.replace DecideList.update) =
      fill (slots a b l .stuck t) p := by
  rw [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem member_ok {law : Spec.Term} (ok : Member c q)
    (ca : Closed a) (cb : Closed b) (test : Compares c ty cmp a b)
    (cl : Closed l) (cw : Closed law) (cr : Closed r)
    (key : (ty.rep c).holds (v,s) l) (list : (ChunkRep (ty.rep c)).holds (w,s) r)
    (fuel : Nat) :
    (BoolRep c).holds (contains cmp v fuel w,s) (fill (slots a b l law r) q) := by
  obtain ⟨xs,h,layout,sp⟩ := Chunk.expose list
  clear list
  have rs := sp s
  clear sp
  have cs : Closed .stuck := fun _ _ => rfl
  obtain ⟨p,hq,hp,first,step⟩ := ok
  induction fuel generalizing law r w xs h q with
  | zero => exact .inr ⟨_,rfl⟩
  | succ n ih =>
    simp only [Elem.step,Bool.and_eq_true,decide_eq_true_eq] at first
    obtain ⟨⟨nil,done⟩,cons⟩ := first
    cases layout with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      cases rs with
      | nil g =>
        exact .inl ⟨false,rfl,run_one (slots_closed ca cb cl cw cr cs cs) nil g ⟨0,fun _ _ => rfl⟩⟩
    | @cons x _ _ tail _ head suffix =>
      cases rs with
      | @cons _ _ _ _ u t hv hu ht hg rest =>
        rw [← fixed hq a b l law r u t,contains,head]
        simp only [show #[x,tail][0]! = x from rfl]
        rcases test cl hu key hv with ⟨bit,hb,ret⟩|⟨why,hb⟩
        case inr =>
          change cmp v x = .stuck why at hb
          rw [hb]
          exact .inr ⟨_,rfl⟩
        change cmp v x = .bool bit at hb
        rw [hb]
        have known : Soundness.holds c.model (slots a b l law r u t) (Elem.test bit) :=
          holds_two _ _ hg ret.unapp.unapp.unapp.unapp.gives
        have use := slots_closed ca cb cl cw cr hu ht
        cases bit with
        | true => exact .inl ⟨true,rfl,.of_gives (run_ok use known done ⟨0,fun _ _ => rfl⟩)⟩
        | false =>
          refine (ih cs ht _ _ suffix rest hp step).imp_left ?_
          rintro ⟨value,hv,out⟩
          refine ⟨value,hv,.of_gives (run_ok use known cons ?_)⟩
          rw [Soundness.job,update]
          exact out.gives

end Lean.Kernel.VM.Refinement.ListComparison
