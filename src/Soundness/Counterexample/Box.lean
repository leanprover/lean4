/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Semantics.Reduction
import all Init.Prelude

/-!
The interpretation of `Box.mk` is injective. The recursor uses its inverse.
The projection reads a different component, which stores `f b`. Both the identity
and the constant `false` function satisfy `IsModel`.
-/

@[expose] public section

namespace Projection
open Lean.Semantics Lean.Semantics.SetTheory

universe u
variable {V : Type u} [SetTheory V]

structure Box where
  b : Bool

noncomputable section

/- Encode b as ((b,b),(f b,b)). The recursor reads the last component.
The projection reads the first component of the second pair. -/
def pack (f : V → V) (b : V) := kpair (kpair b b) (kpair (f b) b)
def unpack (x : V) := ssnd (ssnd x)
def box (B : V) (f : V → V) := image (pack f) B
def ctor (B : V) (f : V → V) := lamV B (pack f)

theorem unpack_pack (f : V → V) (b : V) : unpack (pack f b) = b := by
  rw [unpack, pack, ssnd_kpair, ssnd_kpair]

theorem proj_pack (f : V → V) (b : V) : field 1 (pack f b) = f b := by
  change sfst (ssnd (kpair _ _)) = _
  rw [ssnd_kpair, sfst_kpair]

theorem box_strict (B : V) (f : V → V) : Strict (box B f) := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := mem_image.mp (show (ptTag : V) ∈ˢ box B f from h.symm ▸ ptTag_mem_pt)
    exact ptTag_ne_kpair _ _ hx
  · intro h
    obtain ⟨x, _, hx⟩ := mem_image.mp h
    exact pt_ne_kpair _ _ hx

variable {B : V} {f : V → V}

theorem box_type (hB : B ∈ˢ univ 1) (hf : ∀ b, b ∈ˢ B → f b ∈ˢ B) : box B f ∈ˢ univ 1 := by
  have h : B ∈ˢ univChain 2 := (mem_sep.mp hB).1
  have hp := power_mem (power_mem (power_mem (power_mem h)))
  refine mem_sep.mpr ⟨(univChain_tg 2).2.1 _ _ hp ?_, .inr (box_strict B f)⟩
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
  exact pair_power (pair_power hb hb) (pair_power (hf b hb) hb)

theorem ctor_type (B : V) (f : V → V) : ctor B f ∈ˢ piV B (fun _ => box B f) :=
  lam_mem (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) (fun _ _ => .inr (box_strict B f))

def motives (B : V) (f : V → V) (l : Nat) := piV (box B f) fun _ => univ l
def minors (B : V) (f : V → V) (m : V) := piV B fun b => app m (app (ctor B f) b)
def recVal (B : V) (f : V → V) (l : Nat) :=
  lamV (motives B f l) fun m =>
    lamV (minors B f m) fun k =>
      lamV (box B f) fun x => app k (unpack x)

theorem rec_type (B : V) (f : V → V) (l : Nat) :
    recVal B f l ∈ˢ piV (motives B f l) (fun m =>
      piV (minors B f m) (fun _ => piV (box B f) (app m))) := by
  refine lam_mem (fun m hm => ?_) (fun _ _ => pi_type _ _)
  refine lam_mem (fun k hk => ?_) (fun _ _ => pi_type _ _)
  refine lam_mem (fun x hx => ?_) (fun x hx => is_type (app_mem hm hx))
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  have h : app k b ∈ˢ app m (app (ctor B f) b) := app_mem hk hb
  rw [ctor, beta hb] at h
  rwa [unpack_pack]

theorem rec_beta {l : Nat} {m k b : V} (hm : m ∈ˢ motives B f l)
    (hk : k ∈ˢ minors B f m) (hb : b ∈ˢ B) :
    app (app (app (recVal B f l) m) k) (app (ctor B f) b) = app k b := by
  have ht := app_mem (ctor_type B f) hb
  rw [recVal, beta hm, beta hk, beta ht, ctor, beta hb, unpack_pack]

def boolE : Expr := .const ``Bool []
def boxE : Expr := .const ``Box []
def ctorE : Expr := .const ``Box.mk []
def motiveE : Expr := .forallE boxE (.sort (.param `u))
def minorE : Expr := .forallE boolE (.app (.bvar 1) (.app ctorE (.bvar 0)))
def recCV : ConstantVal :=
  ⟨``Box.rec, [`u], .forallE motiveE (.forallE minorE
    (.forallE boxE (.app (.bvar 2) (.bvar 0))))⟩
def recRule : RecRule :=
  ⟨``Box.mk, 1, .lam motiveE (.lam minorE (.lam boolE (.app (.bvar 1) (.bvar 0))))⟩

def boxDecl : ConstantInfo := .statement ⟨``Box, [], .sort (.succ .zero)⟩
def ctorDecl : ConstantInfo := .statement ⟨``Box.mk, [], .forallE boolE boxE⟩
def recDecl : ConstantInfo := .recInfo recCV 2 2 [recRule]
def projDecl : ConstantInfo :=
  .defnInfo ⟨``Box.b, [], .forallE boxE boolE⟩ (.lam boxE (.proj ``Box 0 (.bvar 0)))

def decls (c : ConstantInfo) : Prop :=
  c = boxDecl ∨ c = ctorDecl ∨ c = recDecl ∨ c = projDecl

def eqn : IotaEqn :=
  ⟨[motiveE, minorE, boolE],
    .app (.app (.app (.const ``Box.rec [.param `u]) (.bvar 2)) (.bvar 1)) (.app ctorE (.bvar 0)),
    .app (.app (.app recRule.rhs (.bvar 2)) (.bvar 1)) (.bvar 0)⟩

theorem rec_eq : iotaEqOf recCV 2 2 0 recRule = some eqn := rfl

abbrev Model (V : Type u) := Lean.Name → List Nat → V

/-- Interpret the new constants and preserve the interpretation of every other name. -/
def install (M : Model V) (f : V → V) (n : Lean.Name) (us : List Nat) : V :=
  let B := M ``Bool []
  if n == ``Box then box B f
  else if n == ``Box.mk then ctor B f
  else if n == ``Box.rec then recVal B f (us.headD 0)
  else if n == ``Box.b then lamV (box B f) (field 1)
  else M n us

variable (M : Model V) (f : V → V)

theorem rec_holds (l : Nat) :
    RuleHolds V (install M f) (Level.assign [`u] [l]) recCV 2 2 0 recRule := by
  intro e he
  rw [rec_eq, Option.some.injEq] at he
  subst e
  have lu : Level.assign [`u] [l] `u = l := by simp [Level.assign]
  let B := M ``Bool []
  change ∀ m, m ∈ˢ motives B f (Level.assign [`u] [l] `u) →
    ∀ k, k ∈ˢ minors B f m → ∀ b, b ∈ˢ B →
    app (app (app (recVal B f (Level.assign [`u] [l] `u)) m) k) (app (ctor B f) b) =
      app (app (app (lamV (motives B f (Level.assign [`u] [l] `u)) (fun m =>
        lamV (minors B f m) fun k => lamV B (app k))) m) k) b
  rw [lu]
  intro m hm k hk b hb
  rw [rec_beta hm hk hb, beta hm, beta hk, beta hb]

theorem rec_model : ModelOf (install M f) recDecl := by
  rintro (_ | ⟨l, _ | ⟨_, _⟩⟩) h <;> change _ = 1 at h <;> try simp at h
  constructor
  · have lu : Level.assign [`u] [l] `u = l := by simp [Level.assign]
    let B := M ``Bool []
    change recVal B f l ∈ˢ piV (motives B f (Level.assign [`u] [l] `u)) (fun m =>
      piV (minors B f m) (fun _ => piV (box B f) (app m)))
    rw [lu]
    exact rec_type B f l
  · change ∀ i r, [recRule][i]? = some r →
      RuleHolds V (install M f) (Level.assign [`u] [l]) recCV 2 2 i r
    rintro (_ | i) r hr
    · have h : recRule = r := Option.some.inj hr
      exact h ▸ rec_holds M f l
    · simp at hr

theorem box_model (hB : M ``Bool [] ∈ˢ univ 1) (hf : ∀ b, b ∈ˢ M ``Bool [] → f b ∈ˢ M ``Bool []) :
    IsModel V (install M f) decls := by
  rintro c (rfl | rfl | rfl | rfl)
  · rintro (_ | ⟨_, _⟩) h <;> try contradiction
    exact ⟨box_type hB hf, trivial⟩
  · rintro (_ | ⟨_, _⟩) h <;> try contradiction
    exact ⟨ctor_type (M ``Bool []) f, trivial⟩
  · exact rec_model M f
  · rintro (_ | ⟨_, _⟩) h <;> try contradiction
    refine ⟨?_, rfl⟩
    let B := M ``Bool []
    change lamV (box B f) (field 1) ∈ˢ piV (box B f) (fun _ => B)
    refine lam_mem ?_ (fun _ _ => is_type hB)
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    rw [proj_pack]
    exact hf b hb

/-- A name outside the new block. -/
def old (n : Lean.Name) : Prop :=
  n ≠ ``Box ∧ n ≠ ``Box.mk ∧ n ≠ ``Box.rec ∧ n ≠ ``Box.b

def oldExpr : Expr → Prop
  | .const n _ => old n
  | .app a b | .lam a b | .forallE a b => oldExpr a ∧ oldExpr b
  | .letE _ v b => oldExpr v ∧ oldExpr b
  | .proj _ _ x => oldExpr x
  | _ => True

/-- The constant and its semantic clauses do not mention the four new names. -/
def fresh (c : ConstantInfo) : Prop :=
  old c.name ∧ oldExpr c.toConstantVal.type ∧
  match c with
  | .statement _ => True
  | .defnInfo _ e => oldExpr e
  | .recInfo cv m p rs => ∀ i r, rs[i]? = some r →
      ∀ e, iotaEqOf cv m p i r = some e →
        (∀ x ∈ e.binders, oldExpr x) ∧ oldExpr e.lhs ∧ oldExpr e.rhs

theorem same {n} (hn : old n) (us) : install M f n us = M n us := by
  obtain ⟨a,b,c,d⟩ := hn
  simp [install, a,b,c,d]

theorem sameNat (i) : natLitVal (install M f) i = natLitVal M i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [natLitVal, natLitVal, ih]; rfl

theorem sameBytes (b) : byteLitVal (install M f) b = byteLitVal M b := by
  simp only [byteLitVal, sameNat]
  rfl

theorem eval_same (φ ρ) (e : Expr) (h : oldExpr e) :
    Expr.eval (install M f) φ σ₀ ρ e = Expr.eval M φ σ₀ ρ e := by
  induction e generalizing ρ with
  | const _ _ => exact same M f h _
  | lit l =>
    cases l with
    | natVal => exact sameNat M f _
    | byteArrayVal => exact sameBytes M f _
    | strVal => simp only [Expr.eval, strLitVal, sameBytes]; rfl
  | lam _ _ i j | forallE _ _ i j =>
    rw [Expr.eval, Expr.eval, i ρ h.1]
    exact congrArg _ (funext fun x => j (push x ρ) h.2)
  | letE _ _ _ _ i j =>
    rw [Expr.eval, Expr.eval, i ρ h.1, j _ h.2]
  | app _ _ i j => rw [Expr.eval, Expr.eval, i ρ h.1, j ρ h.2]
  | proj _ _ _ ih => rw [Expr.eval, Expr.eval, ih ρ h]
  | _ => rfl

theorem binders_same (φ ρ) (ds : List Expr) (h : ∀ x ∈ ds, oldExpr x) (P : (Nat → V) → Prop) :
    ForallBinders V (install M f) φ ds ρ P ↔ ForallBinders V M φ ds ρ P := by
  induction ds generalizing ρ with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forall_mem_cons] at h
    simp only [ForallBinders, eval_same M f φ ρ d h.1, ih _ h.2]

theorem preserve {c : ConstantInfo} (hc : fresh c) (h : ModelOf M c) :
    ModelOf (install M f) c := by
  intro us hu
  obtain ⟨hm, he⟩ := h us hu
  obtain ⟨hn, ht, hv⟩ := hc
  dsimp only
  rw [same M f hn, eval_same M f _ _ _ ht]
  refine ⟨hm, ?_⟩
  cases c with
  | statement => trivial
  | defnInfo cv e =>
    change M cv.name us = Expr.eval (install M f) _ _ _ e
    rw [eval_same M f _ _ _ hv]
    exact he
  | recInfo cv m p rs =>
    intro i r hr eq hq
    have oldEq := hv i r hr eq hq
    simp only [binders_same M f _ _ _ oldEq.1, eval_same M f _ _ _ oldEq.2.1,
      eval_same M f _ _ _ oldEq.2.2]
    exact he i r hr eq hq

def extend := install M (fun _ => M ``Bool.false [])

def inputE : Expr := .proj ``Box 0 (.app ctorE (.const ``Bool.true []))

theorem input_false (ht : M ``Bool.true [] ∈ˢ M ``Bool []) (φ : Lean.Name → Nat) :
    Expr.eval (extend M) φ σ₀ ρ₀ inputE = extend M ``Bool.false [] := by
  change field 1 (app (ctor (M ``Bool []) (fun _ => M ``Bool.false [])) (M ``Bool.true [])) =
    M ``Bool.false []
  rw [ctor, beta ht, proj_pack]

def boolDecl : ConstantInfo := .statement ⟨``Bool, [], .sort (.succ .zero)⟩
def falseDecl : ConstantInfo := .statement ⟨``Bool.false, [], boolE⟩
def trueDecl : ConstantInfo := .statement ⟨``Bool.true, [], boolE⟩

/-- Extend an arbitrary model that already interprets `Bool`. -/
theorem install_model {C : ConstantInfo → Prop} (h : IsModel V M C)
    (fr : ∀ c, C c → fresh c) (hb : C boolDecl) (hf : ∀ b, b ∈ˢ M ``Bool [] → f b ∈ˢ M ``Bool []) :
    IsModel V (install M f) (fun c => C c ∨ decls c) := by
  rintro c (hc | hc)
  · exact preserve M f (fr c hc) (h c hc)
  · exact box_model M f (h _ hb [] rfl).1 hf c hc

theorem extend_model {C : ConstantInfo → Prop} (h : IsModel V M C)
    (fr : ∀ c, C c → fresh c) (hb : C boolDecl) (hf : C falseDecl) :
    IsModel V (extend M) (fun c => C c ∨ decls c) :=
  install_model M _ h fr hb (fun _ _ => (h _ hf [] rfl).1)

end
end Projection
