/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Expr
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Check the two fields for equality only when the signs agree. -/

namespace Lean.Kernel.VM.Refinement.Integer
open Lean Derive
open Soundness (Closed Gives fill run_ok holds slots slots_closed)

namespace Arithmetic

def signs (x y : Bool) : Case :=
  [⟨.call 0 [],ctor x,[.hole 2]⟩,⟨.call 1 [],ctor y,[.hole 3]⟩]

def expr (f : Expr) := Pattern.app (.app (operator 0 f) (.hole 0)) (.hole 1)

-- Query a matcher with symbolic rows. Arithmetic and equality can then
-- share its dispatch tests, even when their return types differ.
structure Rows where
  table : Pattern
  args : List Expr

def Rows.scope := [Pattern.hole 1,.hole 0]

-- Slots 0–3 describe the operands and their payloads. The motive and
-- the matcher alternatives occupy the remaining slots.
def Rows.assign (args : List Expr) (σ : Nat → Spec.Term) : Nat → Spec.Term
  | i+4 => fill σ (raw scope 0 (args[i]?.getD (.sort .zero)))
  | i => σ i

def Rows.append (base : Pattern) (i : Nat) : List Expr → Pattern
  | [] => base
  | _::xs => append (.app base (.hole (i+4))) (i+1) xs

theorem Rows.fillAppend (all : List Expr) (σ : Nat → Spec.Term) (i : Nat)
    (xs : List Expr) (base : Expr) (q : Pattern)
    (start : fill σ (raw scope 0 base) = fill (assign all σ) q)
    (index : ∀ j, xs[j]? = all[i+j]?) :
    fill σ (raw scope 0 (xs.foldl Expr.app base)) = fill (assign all σ) (append q i xs) := by
  induction xs generalizing base q i with
  | nil => exact start
  | cons x xs ih =>
    refine ih (i+1) (.app base x) (.app q (.hole (i+4))) ?_ ?_
    · have h : all[i]? = some x := by simpa using (index 0).symm
      rw [show raw scope 0 (.app base x) = .app (raw scope 0 base) (raw scope 0 x) from rfl]
      simp only [Soundness.fill, start, assign, h, Option.getD_some]
    · intro j
      simpa only [List.getElem?_cons_succ,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1] using index (j+1)

def Rows.peel (f : Expr) (xs : List Expr) :
    Option {r : Rows // ∀ σ, fill σ (raw scope 0 (xs.foldl Expr.app f)) =
      fill (assign r.args σ) r.table} :=
  match f with
  | .app (.app (.app (.const m [_]) motive) (.bvar 1)) (.bvar 0) =>
    let q := Pattern.app (.app (.app (.const m 1) (.hole 4)) (.hole 0)) (.hole 1)
    some ⟨⟨append q 1 xs, motive::xs⟩,fun σ =>
      fillAppend _ σ 1 xs _ q rfl (by intro j; rw [Nat.add_comm]; rfl)⟩
  | .app g a => peel g (a::xs)
  | _ => none

def Rows.openDef (c : @& Context) (n : Name) :
    Option {f : Expr // Reduces c (.const n 0) (Spec.term f)} := do
  match h : c.env.find? n with
  | some (.defnInfo d) =>
    if ok : (Spec.primitive? c.env c.limit n 0).isNone ∧ d.levelParams.length = 0 ∧
        (d.safety == .safe) then
      return ⟨d.value, Reduces.delta (Option.isNone_iff_eq_none.mp ok.1) h ok.2.1 (by
        have safe := ok.2.2
        cases e : d.safety <;> rw [e] at safe <;> first | contradiction | rfl)⟩
    else none
  | _ => none

abbrev Rows.Prepared (c : Context) (f : Expr) :=
  Option {r : Rows // ∀ σ, (∀ i, Closed (σ i)) →
    Observes c (fill σ (expr f)) (fill (assign r.args σ) r.table)}

def Rows.read (c : @& Context) (f : @& Expr) : Prepared c f := do
  match (dependent := true) f with
  | .const n [] =>
    let source ← openDef c n
    let ⟨body,step⟩ : {f : Expr // Reduces c (.const n 0) (Spec.term f)} ← match h : source.val with
      | .const m [] => do
        let ⟨b,alias⟩ ← openDef c m
        pure ⟨b,source.property.trans (by rw [h]; exact alias)⟩
      | _ => some source
    match eq : body with
    | .lam _ _ (.lam _ _ b _) _ =>
      guard (Derive.fits 1536 [b])
      let ⟨r,proof⟩ ← peel b []
      return ⟨r,by
        intro σ closed v out
        apply Returns.app
        apply Returns.app
        apply step
        refine Returns.of_gives (Soundness.batch_nil closed body [.hole 0,.hole 1] ?_)
        have split : ∀ a t i r s j,
            batch [] (.lam a t (.lam r s b j) i) [.hole 0,.hole 1] = (raw scope 0 b,[]) := by
          intro a t i r s j
          cases b <;> rfl
        rw [eq,split]
        change Gives (Soundness.call c.model (fill σ (raw scope 0 b)) []) v
        rw [show fill σ (raw scope 0 b) = _ from proof σ]
        exact out.gives⟩
    | _ => none
  | _ => none

abbrev Rows.Selected (c : Context) (f : Expr) (x y : Bool) :=
  {p : Pattern // ∀ σ, (∀ i, Closed (σ i)) → holds c.model σ (signs x y) →
    Observes c (fill σ (expr f)) (fill σ p)}

-- The sign may not determine the row when the matcher also inspects a
-- magnitude. Keep the full expression so the plan can add more facts.
def Rows.select {c : Context} {f : Expr} (prepared : Prepared c f)
    (x y : Bool) : Selected c f x y := Id.run do
  let fallback : Selected c f x y := ⟨expr f, fun _ _ _ _ h => h⟩
  let some ⟨r,reduce⟩ := prepared | return fallback
  match dispatch : Derive.run c.env c.limit (signs x y) r.table with
  | some (.call (i+4) [.hole 2,.hole 3]) =>
    match row : r.args[i]? with
    | some branch =>
      match selected : batch scope branch [.hole 2,.hole 3] with
      | (p,[]) =>
        return ⟨p,by
          intro σ hc facts v ret
          apply reduce σ hc
          have bound : ∀ i, Closed (Soundness.binding σ scope i) := by
            rintro (_|_|k)
            · exact hc 1
            · exact hc 0
            · exact fun _ _ => rfl
          have assigned : ∀ i, Closed (assign r.args σ i) := by
            intro i
            unfold assign
            split
            · rw [Soundness.fill_raw]
              exact Soundness.read_closed _ _ bound
            · exact hc _
          refine Returns.of_gives (run_ok assigned ?_ dispatch ?_)
          · intro z hz
            specialize facts z hz
            simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at hz
            rcases hz with rfl | rfl <;> exact facts
          · have give := Soundness.batch_ok (ctx := c.model) (v := v)
              hc bound branch [.hole 2,.hole 3] (by rw [selected]; exact ret.gives)
            change Gives (Soundness.call c.model (assign r.args σ (i+4)) [σ 2,σ 3]) v
            rw [assign,row,Option.getD_some,Soundness.fill_raw]
            exact give⟩
      | _ => return fallback
    | _ => return fallback
  | _ => return fallback

end Arithmetic

def decision : ScalarType := .record ``Decidable.intro 0 (.cons .bool (.cons .erased .nil))

def signs (x y b : Bool) : Case :=
  ⟨.call 0 [],ctor x,[.hole 2]⟩ :: ⟨.call 1 [],ctor y,[.hole 3]⟩ ::
    (if x = y then [⟨.op ``Nat.beq [.hole 2,.hole 3],boolName b,[]⟩] else [])

def equal (n : Name) : Pattern := .app (.app (.const n 0) (.hole 0)) (.hole 1)

def checkSigns (c : Context) (p : Pattern) (x y b : Bool) : Bool :=
  match Derive.run c.env c.limit (signs x y b) p with
  | some (.ctor ``Decidable.intro [v,pf]) =>
    v.bounded 0 && pf.bounded 0 && decide (Derive.run c.env c.limit (signs x y b) v =
      some (.ctor (boolName ((x == y) && b)) []))
  | _ => false

def checkEq (c : Context) (n : Name) :=
  let rows := Arithmetic.Rows.read {c with program := none} (.const n [])
  [false,true].all fun x =>
    [false,true].all fun y =>
      let p := (Arithmetic.Rows.select rows x y).val
      checkSigns c p x y false && (x != y || checkSigns c p x y true)

def sign : Int → Bool
  | .ofNat _ => false
  | .negSucc _ => true

theorem eq_signs (x y : Int) :
    (x == y) = ((sign x == sign y) && (intField x == intField y)) := by
  apply Bool.eq_iff_iff.mpr
  cases x <;> cases y <;> simp [sign, intField]
  exact Int.ofNat.injEq _ _ |>.to_iff

variable {c : Context} {n : Name} {s : Store} {u t : Spec.Term}

theorem signs_hold {x y : Int} {a b : Spec.Term}
    (hx : Returns c t [] (.ctor (intCtor x) [a])) (fx : Returns c a [] (.nat (intField x)))
    (hy : Returns c u [] (.ctor (intCtor y) [b])) (fy : Returns c b [] (.nat (intField y))) :
    holds c.model (slots t u a b t t t) (signs (sign x) (sign y) (intField x == intField y)) := by
  intro z hz
  simp only [signs, List.mem_cons] at hz
  rcases hz with rfl | rfl | hz
  · exact ⟨_, hx.gives, fun _ => by cases x <;> rfl⟩
  · exact ⟨_, hy.gives, fun _ => by cases y <;> rfl⟩
  · split at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst z
    have ret : Returns c (bin ``Nat.beq a b) [] (boolHead (intField x == intField y)) :=
      Returns.binary (op := fun x y => Spec.bool (x == y)) rfl fx fy rfl
    exact ⟨_,ret.unapp.unapp.gives, fun _ => rfl⟩

theorem eq_ok (checked : checkEq c n) (ct : Closed t) (cu : Closed u)
    {x y : Int} {a b : Spec.Term} (ca : Closed a) (cb : Closed b)
    (hx : Returns c t [] (.ctor (intCtor x) [a])) (fx : Returns c a [] (.nat (intField x)))
    (hy : Returns c u [] (.ctor (intCtor y) [b])) (fy : Returns c b [] (.nat (intField y))) :
    (decision.rep c).holds (.dec (x == y), s) (bin n t u) := by
  simp only [checkEq, List.all_eq_true,Bool.and_eq_true] at checked
  have mem : ∀ b : Bool, b ∈ [false,true] := by intro b; cases b <;> simp
  have checks := checked _ (mem (sign x)) _ (mem (sign y))
  let rows := Arithmetic.Rows.read {c with program := none} (.const n [])
  let row := Arithmetic.Rows.select rows (sign x) (sign y)
  have checked : checkSigns c row.val (sign x) (sign y) (intField x == intField y) := by
    cases (intField x == intField y)
    · exact checks.1
    · by_cases eq : sign x = sign y
      · simpa [rows,row,eq] using checks.2
      · simpa [checkSigns, signs, eq, beq_eq_false_iff_ne.mpr eq] using checks.1
  have facts := signs_hold hx fx hy fy
  have hc := slots_closed ct cu ca cb ct ct ct
  let σ := slots t u a b t t t
  unfold checkSigns at checked
  split at checked
  · rename_i v pf view
    simp only [Bool.and_eq_true] at checked
    have obj : Returns c (bin n t u) [] (.ctor ``Decidable.intro [fill σ v,fill σ pf]) :=
      row.property _ hc (by
        intro a ha
        apply facts
        simp only [Arithmetic.signs, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> simp [signs])
        (.of_gives (run_ok hc facts view ⟨0,fun _ _ => rfl⟩))
    have field : Returns c (fill σ v) [] (boolHead (x == y)) := by
      rw [eq_signs]
      exact .of_gives (run_ok hc facts (of_decide_eq_true checked.2) ⟨0,fun _ _ => rfl⟩)
    refine .inl ⟨#[.bool (x == y),.erased], ?_, _, obj, ?_⟩
    · cases h : (x == y) <;> rfl
    · exact .cons (Soundness.fill_closed hc checked.1.1) (fun _ => .inl ⟨_,rfl,field⟩)
        (.cons (Soundness.fill_closed hc checked.1.2) (fun _ => .inl rfl) .nil)
  · contradiction

def compare (test : Int → Int → Bool) (v w : Value) :=
  match v,w with
  | .int x, .int y => Value.dec (test x y)
  | _, _ => .stuck `expectedInt

def Relation (c : Context) (n : Name) (test : Int → Int → Bool) : Prop :=
  ∀ {i j : Int} {t u a b : Spec.Term} {s : Store}, EnoughBytes c →
      Closed t → Closed u → Closed a → Closed b → Scalar.bounded i.natAbs → Scalar.bounded j.natAbs →
      Returns c t [] (.ctor (intCtor i) [a]) → Returns c a [] (.nat (intField i)) →
      Returns c u [] (.ctor (intCtor j) [b]) → Returns c b [] (.nat (intField j)) →
      (decision.rep c).holds (.dec (test i j),s) (bin n t u)

theorem binaryRelation {test : Int → Int → Bool} (checked : Relation c n test) :
    Fusion.Binary c n (compare test) .int decision := by
  intro s v w t u limit ct cu hv hw
  rcases hv with ⟨i, e, bi, _, ca, hi, fi⟩ | ⟨r,e⟩
  · change v = .int i at e
    subst v
    rcases hw with ⟨j, e, bj, _, cb, hj, fj⟩ | ⟨r,e⟩
    · change w = .int j at e
      subst w
      exact checked limit ct cu ca cb bi bj hi fi hj fj
    · change w = .stuck r at e
      subst w
      exact decision.stuck _ _ _ _
  · change v = .stuck r at e
    subst v
    exact decision.stuck _ _ _ _

theorem codeRelation {test : Int → Int → Bool} {p : Program} {Γ : List Slot}
    {i : Nat} {x y : Code} {a b : Expr}
    (checked : Relation c n test)
    (bound : i < p.decls.size) (impl : Implements p.decls[i]!.op (.binary (compare test)))
    (lhs : DemandCode c p Γ x a .int) (rhs : DemandCode c p Γ y b .int) :
    NatCode c p Γ (.call i #[x,y]) (.app (.app (.const n []) a) b) decision := by
  exact Fusion.code (binaryRelation checked) bound impl lhs rhs

end Lean.Kernel.VM.Refinement.Integer
