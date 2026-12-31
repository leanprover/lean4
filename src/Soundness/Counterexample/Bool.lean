/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Counterexample.Box
import all Init.Prelude

/-! A model of the two inductive declarations `Bool` and `Box` and the projection `Box.b`. -/

@[expose] public section

namespace Projection
open Lean.Semantics Lean.Semantics.SetTheory

universe u
variable {V : Type u} [SetTheory V]

noncomputable section

def fval : V := empty
def tval : V := sing empty
def bval : V := upair fval tval

theorem bool_ne : (fval : V) ≠ tval :=
  fun h => ne_empty_of_mem (mem_sing.mpr rfl : (empty : V) ∈ˢ tval) h.symm

theorem bool_mem (z : V) : z ∈ˢ bval ↔ z = fval ∨ z = tval := mem_upair

theorem b_type : (bval : V) ∈ˢ univ 1 := by
  have h : (univChain 1 : V) ∈ˢ univChain 2 := univChain_mem _
  have sub := (univChain_tg (V := V) 2).2.1
  have hf : (fval : V) ∈ˢ power (univChain 1) :=
    mem_power.mpr fun z hz => (not_mem_empty z hz).elim
  have h1 : (fval : V) ∈ˢ univChain 1 :=
    (univChain_tg 1).2.1 _ _ (univChain_mem 0) fun z hz => (not_mem_empty z hz).elim
  have ht : (tval : V) ∈ˢ power (univChain 1) := by
    refine mem_power.mpr (fun z hz => ?_)
    rw [mem_sing.mp hz]
    exact h1
  have hp : (bval : V) ∈ˢ univChain 2 := by
    refine sub _ _ (power_mem h) fun z hz => ?_
    rcases (bool_mem z).mp hz with rfl | rfl <;> assumption
  have he : (empty : V) ≠ ptTag := fun h =>
    not_mem_empty empty (h.symm ▸ empty_mem_ptTag)
  have he' : (fval : V) ≠ pt := fun h =>
    not_mem_empty ptTag (h.symm ▸ ptTag_mem_pt)
  refine mem_sep.mpr ⟨hp, .inr ⟨?_, ?_⟩⟩
  · intro h
    exact he (mem_pt.mp (h ▸ ((bool_mem _).mpr (Or.inl rfl) : (fval : V) ∈ˢ bval)))
  · intro h
    rcases (bool_mem _).mp h with h | h
    · exact he' h.symm
    · exact he (sing_inj h.symm)

def boolMotive : Expr := .forallE boolE (.sort (.param `u))
def falseMinor : Expr := .app (.bvar 0) (.const ``Bool.false [])
def trueMinor : Expr := .app (.bvar 1) (.const ``Bool.true [])
def boolCV : ConstantVal :=
  ⟨``Bool.rec, [`u], .forallE boolMotive (.forallE falseMinor (.forallE trueMinor
    (.forallE boolE (.app (.bvar 3) (.bvar 0)))))⟩

def boolRule (n : Lean.Name) (i : Nat) : RecRule :=
  ⟨n, 0, .lam boolMotive (.lam falseMinor (.lam trueMinor (.bvar i)))⟩

def ruleF := boolRule ``Bool.false 1
def ruleT := boolRule ``Bool.true 0
def boolRecDecl : ConstantInfo := .recInfo boolCV 3 3 [ruleF, ruleT]
def boolDecls (c : ConstantInfo) : Prop :=
  c = boolDecl ∨ c = falseDecl ∨ c = trueDecl ∨ c = boolRecDecl

def boolMot (l : Nat) : V := piV bval fun _ => univ l
open Classical in
def branch (x y b : V) := if b = fval then x else y
def bRec (l : Nat) : V :=
  lamV (boolMot l) fun m => lamV (app m fval) fun x => lamV (app m tval) fun y =>
    lamV bval (branch x y)

theorem b_rec_type (l : Nat) :
    (bRec l : V) ∈ˢ piV (boolMot l) (fun m => piV (app m fval) fun _ =>
      piV (app m tval) fun _ => piV bval (app m)) := by
  refine lam_mem (fun m hm => ?_) (fun _ _ => pi_type _ _)
  refine lam_mem (fun x hx => ?_) (fun _ _ => pi_type _ _)
  refine lam_mem (fun y hy => ?_) (fun _ _ => pi_type _ _)
  refine lam_mem (fun b hb => ?_) (fun b hb => is_type (app_mem hm hb))
  rcases (bool_mem b).mp hb with rfl | rfl
  · simpa [branch] using hx
  · simpa [branch, (bool_ne (V := V)).symm] using hy

def base (n : Lean.Name) (us : List Nat) : V :=
  if n == ``Bool then bval
  else if n == ``Bool.false then fval
  else if n == ``Bool.true then tval
  else bRec (us.headD 0)

def boolEq (r : RecRule) : IotaEqn :=
  ⟨[boolMotive, falseMinor, trueMinor],
    .app (.app (.app (.app (.const ``Bool.rec [.param `u]) (.bvar 2)) (.bvar 1)) (.bvar 0))
      (.const r.ctor []),
    .app (.app (.app r.rhs (.bvar 2)) (.bvar 1)) (.bvar 0)⟩

theorem b_ruleF (l : Nat) :
    RuleHolds V base (Level.assign [`u] [l]) boolCV 3 3 0 ruleF := by
  intro e he
  have h : boolEq ruleF = e := Option.some.inj he
  subst e
  let k := Level.assign [`u] [l] `u
  change ∀ m : V, m ∈ˢ boolMot k → ∀ x, x ∈ˢ app m fval → ∀ y, y ∈ˢ app m tval →
    app (app (app (app (bRec k) m) x) y) fval =
      app (app (app (lamV (boolMot k) (fun m => lamV (app m fval) fun x =>
        lamV (app m tval) (fun _ => x))) m) x) y
  intro m hm x hx y hy
  have h : (fval : V) ∈ˢ bval := mem_upair_left _ _
  rw [bRec, beta hm, beta hx, beta hy, beta h, beta hm, beta hx, beta hy]
  simp [branch]

theorem b_ruleT (l : Nat) :
    RuleHolds V base (Level.assign [`u] [l]) boolCV 3 3 1 ruleT := by
  intro e he
  have h : boolEq ruleT = e := Option.some.inj he
  subst e
  let k := Level.assign [`u] [l] `u
  change ∀ m : V, m ∈ˢ boolMot k → ∀ x, x ∈ˢ app m fval → ∀ y, y ∈ˢ app m tval →
    app (app (app (app (bRec k) m) x) y) tval =
      app (app (app (lamV (boolMot k) (fun m => lamV (app m fval) fun _ =>
        lamV (app m tval) (fun y => y))) m) x) y
  intro m hm x hx y hy
  have h : (tval : V) ∈ˢ bval := mem_upair_right _ _
  rw [bRec, beta hm, beta hx, beta hy, beta h, beta hm, beta hx, beta hy]
  simp [branch, (bool_ne (V := V)).symm]

theorem bool_model : IsModel V base boolDecls := by
  rintro c (rfl | rfl | rfl | rfl)
  · rintro (_ | ⟨_, _⟩) h <;> try contradiction
    exact ⟨b_type, trivial⟩
  · rintro (_ | ⟨_, _⟩) h <;> try contradiction
    exact ⟨mem_upair_left _ _, trivial⟩
  · rintro (_ | ⟨_, _⟩) h <;> try contradiction
    exact ⟨mem_upair_right _ _, trivial⟩
  · rintro (_ | ⟨l, _ | ⟨_, _⟩⟩) h <;> change _ = 1 at h <;> try simp at h
    constructor
    · have lu : Level.assign [`u] [l] `u = l := by simp [Level.assign]
      change (bRec l : V) ∈ˢ piV (boolMot (Level.assign [`u] [l] `u)) (fun m =>
        piV (app m fval) fun _ => piV (app m tval) fun _ => piV bval (app m))
      rw [lu]
      exact b_rec_type l
    · change ∀ i r, [ruleF, ruleT][i]? = some r →
        RuleHolds V base (Level.assign [`u] [l]) boolCV 3 3 i r
      rintro (_ | _ | i) r hr
      · have h : ruleF = r := Option.some.inj hr
        exact h ▸ b_ruleF l
      · have h : ruleT = r := Option.some.inj hr
        exact h ▸ b_ruleT l
      · simp at hr

theorem bool_fresh : ∀ c, boolDecls c → fresh c := by
  have b : old ``Bool := by simp [old]
  have f : old ``Bool.false := by simp [old]
  have t : old ``Bool.true := by simp [old]
  have r : old ``Bool.rec := by simp [old]
  rintro c (rfl | rfl | rfl | rfl)
  · exact ⟨b, trivial, trivial⟩
  · exact ⟨f, b, trivial⟩
  · exact ⟨t, b, trivial⟩
  · refine ⟨r, ?_, ?_⟩
    · simp [boolRecDecl, ConstantInfo.toConstantVal, boolCV, boolMotive, falseMinor, trueMinor,
        oldExpr, boolE, b, f, t]
    · change ∀ i a, [ruleF,ruleT][i]? = some a → ∀ e, iotaEqOf boolCV 3 3 i a = some e →
        (∀ x ∈ e.binders, oldExpr x) ∧ oldExpr e.lhs ∧ oldExpr e.rhs
      rintro (_ | _ | i) a ha e he
      · have eq : ruleF = a := Option.some.inj ha
        subst a
        have eq : boolEq ruleF = e := Option.some.inj he
        subst e
        simp [boolEq, ruleF, boolRule, boolMotive, falseMinor, trueMinor, oldExpr, boolE, b, f, t, r]
      · have eq : ruleT = a := Option.some.inj ha
        subst a
        have eq : boolEq ruleT = e := Option.some.inj he
        subst e
        simp [boolEq, ruleT, boolRule, boolMotive, falseMinor, trueMinor, oldExpr, boolE, b, f, t, r]
      · simp at ha

/-- The eight constants satisfy `IsModel`, but `(Box.mk true).b` denotes `false`. -/
theorem witness :
    ∃ N : Model V, IsModel V N (fun c => boolDecls c ∨ decls c) ∧
      ∀ φ, Expr.eval N φ σ₀ ρ₀ inputE = N ``Bool.false [] ∧
        Expr.eval N φ σ₀ ρ₀ inputE ≠ N ``Bool.true [] := by
  have h := bool_model (V := V)
  refine ⟨extend base, extend_model base h bool_fresh (Or.inl rfl) (Or.inr (Or.inl rfl)), ?_⟩
  intro φ
  rw [input_false base (h _ (Or.inr (Or.inr (Or.inl rfl))) [] rfl).1]
  exact ⟨rfl, bool_ne⟩

def boxField : ProjectionInfo := ⟨``Box, ``Box.mk, 0, 0, 1, 0⟩
def constants (c : ConstantInfo) := boolDecls c ∨ decls c
def table (p : ProjectionInfo) := p = boxField

/-- The original model satisfies the stronger condition when we store
the constructor argument in the component read by projections. -/
theorem good_model : ReductionModel (V := V) (install base id) constants table := by
  refine ⟨install_model base id bool_model bool_fresh (.inl rfl) (fun _ h => h), ?_⟩
  rintro _ rfl
  refine ⟨Nat.zero_lt_succ _, ?_⟩
  rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) (_ | ⟨b, _ | ⟨_, _⟩⟩) hu hp hf hs _ hn <;>
    simp [boxField] at hu hp hf
  change field 1 (app (ctor bval id) b) = b
  have hb : b ∈ˢ (bval : V) := applies_lam hs.1 (by
    intro he
    change field 1 (app (ctor bval id) b) ≠ pt at hn
    rw [show ctor bval id = (pt : V) from he, app_pt, field_pt] at hn
    exact hn rfl)
  rw [ctor, beta hb, proj_pack]
  rfl

theorem box_typed {M : Model V} (ok : IsModel V M constants)
    {b : V} (hb : b ∈ˢ M ``Bool []) :
    AppliesTo (M ``Box.mk []) b ∧ field 1 (app (M ``Box.mk []) b) ∈ˢ M ``Bool [] := by
  have hc : M ``Box.mk [] ∈ˢ piV (M ``Bool []) (fun _ => M ``Box []) :=
    (ok _ (.inr (.inr (.inl rfl))) [] rfl).1
  have hp : M ``Box.b [] ∈ˢ piV (M ``Box []) (fun _ => M ``Bool []) ∧
      M ``Box.b [] = lamV (M ``Box []) (field 1) :=
    ok _ (.inr (.inr (.inr (.inr rfl)))) [] rfl
  have hx : app (M ``Box.b []) (app (M ``Box.mk []) b) ∈ˢ M ``Bool [] :=
    app_mem hp.1 (app_mem hc hb)
  rw [hp.2, beta (app_mem hc hb)] at hx
  have hB : M ``Bool [] ∈ˢ univ 1 := (ok _ (.inl (.inl rfl)) [] rfl).1
  exact ⟨applies_of_mem hc (is_type hB) hb, hx⟩

/-- The projection recovers its argument in every reduction model. -/
theorem box_beta {M : Model V} (ok : ReductionModel M constants table)
    {b : V} (hb : b ∈ˢ M ``Bool []) :
    field 1 (app (M ``Box.mk []) b) = b := by
  obtain ⟨ha, hx⟩ := box_typed ok.model hb
  have hB : M ``Bool [] ∈ˢ univ 1 := (ok.model _ (.inl (.inl rfl)) [] rfl).1
  obtain hp | hs := is_type hB
  · exact (mem_pt_only hp hx).trans (mem_pt_only hp hb).symm
  exact (ok.projection boxField rfl).2 [] [] [b] rfl rfl rfl
    ⟨ha, trivial⟩ (fun he => hs.2 (he ▸ hx))

private theorem univ_one_type : IsTy (univ 1 : V) := by
  refine Or.inr ⟨?_, ?_⟩
  · have he : (empty : V) ∈ˢ univ 1 := by
      refine mem_sep.mpr ⟨(univChain_tg 2).2.1 _ _ (univChain_mem 1) ?_, .inl (mem_power.mpr ?_)⟩ <;>
        exact fun x hx => (not_mem_empty x hx).elim
    intro h
    exact not_mem_empty empty ((mem_pt.mp (h ▸ he : (empty : V) ∈ˢ pt)).symm ▸ empty_mem_ptTag)
  · intro hp
    obtain h | h := is_type hp
    · exact ptTag_ne_sing _ (mem_pt_only h ptTag_mem_pt)
    · exact h.1 rfl

/-- `Box.rec (motive := fun _ => Bool) (fun b => b)` computes by the
recursor equation in `IsModel` alone. -/
theorem box_iota {M : Model V} (ok : IsModel V M constants)
    {b : V} (hb : b ∈ˢ M ``Bool []) :
    appList (M ``Box.rec [1])
      [lamV (M ``Box []) (fun _ => M ``Bool []), lamV (M ``Bool []) id, app (M ``Box.mk []) b] = b := by
  have hB : M ``Bool [] ∈ˢ univ 1 := (ok _ (.inl (.inl rfl)) [] rfl).1
  have hc : M ``Box.mk [] ∈ˢ piV (M ``Bool []) (fun _ => M ``Box []) :=
    (ok _ (.inr (.inr (.inl rfl))) [] rfl).1
  have law : RuleHolds V M (Level.assign [`u] [1]) recCV 2 2 0 recRule :=
    (ok _ (.inr (.inr (.inr (.inl rfl)))) [1] rfl).2 0 recRule rfl
  let motives := piV (M ``Box []) fun _ => univ 1
  let minors := fun m => piV (M ``Bool []) fun x => app m (app (M ``Box.mk []) x)
  let m := lamV (M ``Box []) fun _ => M ``Bool []
  let k := lamV (M ``Bool []) id
  have hm : m ∈ˢ motives := lam_mem (fun _ _ => hB) (fun _ _ => univ_one_type)
  have hk : k ∈ˢ minors m := by
    refine lam_mem (fun x hx => ?_) (fun x hx => ?_) <;>
      rw [show m = lamV (M ``Box []) (fun _ => M ``Bool []) from rfl, beta (app_mem hc hx)]
    · exact hx
    · exact is_type hB
  have h := law eqn rec_eq
  change ∀ g, g ∈ˢ motives → ∀ f, f ∈ˢ minors g → ∀ x, x ∈ˢ M ``Bool [] →
    appList (M ``Box.rec [1]) [g, f, app (M ``Box.mk []) x] =
      app (app (app (lamV motives fun g => lamV (minors g) fun f =>
        lamV (M ``Bool []) (app f)) g) f) x at h
  have eq := h m hm k hk b hb
  rw [beta hm, beta hk, beta hb, show k = lamV (M ``Bool []) id from rfl, beta hb] at eq
  exact eq

theorem projection_eq_rec {M : Model V} (ok : ReductionModel M constants table)
    {b : V} (hb : b ∈ˢ M ``Bool []) :
    app (M ``Box.b []) (app (M ``Box.mk []) b) =
      appList (M ``Box.rec [1])
        [lamV (M ``Box []) (fun _ => M ``Bool []), lamV (M ``Bool []) id, app (M ``Box.mk []) b] := by
  have hc : M ``Box.mk [] ∈ˢ piV (M ``Bool []) (fun _ => M ``Box []) :=
    (ok.model _ (.inr (.inr (.inl rfl))) [] rfl).1
  have hp : M ``Box.b [] = lamV (M ``Box []) (field 1) :=
    (ok.model _ (.inr (.inr (.inr (.inr rfl)))) [] rfl).2
  rw [box_iota ok.model hb, hp, beta (app_mem hc hb), box_beta ok hb]

theorem bad_model : ¬ ReductionModel (V := V) (extend base) constants table := by
  intro h
  have ht : base ``Bool.true [] ∈ˢ base ``Bool [] (V := V) := mem_upair_right _ _
  have hx := box_beta h (b := base ``Bool.true []) ht
  exact bool_ne ((input_false base ht (fun _ => 0)).symm.trans hx)

end
end Projection
