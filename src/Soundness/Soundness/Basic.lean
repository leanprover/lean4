/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Semantics.Reduction
public import Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Spec
import all Lean.Declaration
import all Init.Prelude

/-! Interpretation of the specification in a model satisfying the reduction laws. -/

namespace Soundness

open Lean.Kernel.VM Lean.Semantics Lean.Semantics.SetTheory
open Lean (Name)
universe u

@[expose] public section

structure Scope where
  decl : Name → Nat → Prop
  proj : Name → Nat → Prop := fun _ _ => False

variable {V : Type u} [SetTheory V]

noncomputable def locals (Γ : List V) (i : Nat) : V := Γ.getD i empty

theorem locals_cons (x : V) (Γ : List V) : locals (x :: Γ) = push x (locals Γ) := by
  funext i; cases i <;> rfl

noncomputable def denote (M : Interpretation V) (φ : Name → Nat) (Γ : List V) :=
  Expr.eval M φ σ₀ (locals Γ)

/-- Application must stay in the domain of the function. Under a lambda
we check the body for every member of its domain. Only the computational
parts of an expression need this invariant. -/
def Valid (s : Scope) (M : Interpretation V) (φ : Name → Nat) : List V → Expr → Prop
  | Γ, .bvar i => i < Γ.length
  | _, .const n us => s.decl n us.length
  | Γ, .app f a => Valid s M φ Γ f ∧ Valid s M φ Γ a ∧
      AppliesTo (denote M φ Γ f) (denote M φ Γ a)
  | Γ, .lam d b => ∀ x, x ∈ˢ denote M φ Γ d → Valid s M φ (x :: Γ) b
  | Γ, .letE _ a b => Valid s M φ Γ a ∧ Valid s M φ (denote M φ Γ a :: Γ) b
  | Γ, .proj n i e => s.proj n i ∧ Valid s M φ Γ e
  | _, _ => True

def level : Lean.Level → Option Level
  | .zero => some .zero
  | .succ u => .succ <$> level u
  | .max u v => .max <$> level u <*> level v
  | .imax u v => .imax <$> level u <*> level v
  | .param n => some (.param n)
  | .mvar _ => none

def translate : Lean.Expr → Option Expr
  | .bvar i => some (.bvar i)
  | .const n us => Expr.const n <$> us.mapM level
  | .sort u => Expr.sort <$> level u
  | .app f a => Expr.app <$> translate f <*> translate a
  | .lam _ ty b _ => Expr.lam <$> translate ty <*> translate b
  | .forallE _ ty b _ => Expr.forallE <$> translate ty <*> translate b
  | .letE _ ty v b _ => Expr.letE <$> translate ty <*> translate v <*> translate b
  | .proj n i e => Expr.proj n i <$> translate e
  | .lit (.natVal n) => some (.lit (.natVal n))
  | .lit (.strVal s) => some (.lit (.strVal s))
  | .lit (.byteArrayVal bs) => some (.lit (.byteArrayVal bs))
  | .mdata _ e => translate e
  | .fvar _ | .mvar _ => none

end

variable {V : Type u} [SetTheory V]

noncomputable def literal (M : Interpretation V) : Lean.Literal → V
  | .natVal n => natLitVal M n
  | .strVal s => strLitVal M s
  | .byteArrayVal b => byteLitVal M b

@[expose] public noncomputable def bytes (M : Interpretation V) (xs : List UInt8) : V :=
  xs.foldr (init := app (M ``List.nil [0]) (M ``UInt8 [])) fun x acc =>
    app (app (app (M ``List.cons [0]) (M ``UInt8 []))
      (app (M ``UInt8.ofNat []) (natLitVal M x.toNat))) acc

/-- `Rep s M Γ t v` relates an erased term to a semantic value, keeping
the denotations of the variables in `Γ`. Erased proofs and stuck terms
cannot supply computational information. -/
inductive Rep (s : Scope) (M : Interpretation V) : List V → Spec.Term → V → Prop where
  | var {Γ i x} : Γ[i]? = some x → Rep s M Γ (.var i) x
  | const {Γ n} {us : List Nat} : s.decl n us.length → Rep s M Γ (.const n us.length) (M n us)
  | lit {Γ l} : Rep s M Γ (.lit l) (literal M l)
  | bytes {Γ b i} : s.proj ``ByteArray 0 →
      Rep s M Γ (.byteList b i) (bytes M (b.data.toList.drop i))
  | stuck {Γ x} : Rep s M Γ .stuck x
  | proof {Γ e} : Rep s M Γ e pt
  | pi {Γ d a b x} : Rep s M Γ (.pi d a b) x
  | proj {Γ n i t x} : s.proj n i → Rep s M Γ t x →
      Rep s M Γ (.proj n i t) (field (i+1) x)
  | app {Γ f a F A} : Rep s M Γ f F → Rep s M Γ a A → AppliesTo F A →
      Rep s M Γ (.app f a) (SetTheory.app F A)
  | lam {Γ b A F} : (∀ x, x ∈ˢ A → Rep s M (x :: Γ) b (F x)) →
      Rep s M Γ (.lam b) (lamV A F)
  | letE {Γ a b x y} : Rep s M Γ a x → Rep s M (x :: Γ) b y → Rep s M Γ (.letE a b) y

variable {s : Scope} {M : Interpretation V} {Γ : List V} {t : Spec.Term} {x : V}

theorem Rep.weaken (h : Rep s M Γ t x) (Δ : List V) : Rep s M (Γ ++ Δ) t x := by
  induction h with
  | var hi =>
    exact .var (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose, hi])
  | const hc => exact .const hc
  | lit => exact .lit
  | bytes hp => exact .bytes hp
  | stuck => exact .stuck
  | proof => exact .proof
  | pi => exact .pi
  | proj hp _ ih => exact .proj hp ih
  | app _ _ ha ih₁ ih₂ => exact .app ih₁ ih₂ ha
  | lam _ ih => exact .lam ih
  | letE _ _ ih₁ ih₂ => exact .letE ih₁ ih₂

theorem Rep.subst {a y} (h : Rep s M (Γ ++ [y]) t x) (ha : Rep s M [] a y) :
    Rep s M Γ (Spec.subst t a Γ.length) x := by
  generalize he : Γ ++ [y] = Δ at h
  induction h generalizing Γ with
  | @var _ i v hi =>
    subst_vars
    have := (List.getElem?_eq_some_iff.mp hi).choose
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    by_cases eq : i = Γ.length
    · subst i; simp at hi
      subst_vars; simp only [Spec.subst, BEq.rfl, ite_true]
      exact ha.weaken Γ
    · simp [Spec.subst, eq]
      exact .var (by rwa [List.getElem?_append_left (by omega)] at hi)
  | const hc => exact .const hc
  | lit => exact .lit
  | bytes hp => exact .bytes hp
  | stuck => exact .stuck
  | proof => exact .proof
  | pi => exact .pi
  | proj hp _ ih => rw [Spec.subst]; exact .proj hp (ih he)
  | app _ _ h ih₁ ih₂ => rw [Spec.subst]; exact .app (ih₁ he) (ih₂ he) h
  | lam _ ih =>
    rw [Spec.subst]
    exact .lam fun x hx => ih x hx (congrArg (x :: ·) he)
  | @letE _ _ _ a _ _ _ ih₁ ih₂ =>
    rw [Spec.subst]; exact .letE (ih₁ he) (ih₂ (congrArg (a :: ·) he))

theorem levels_length {us vs} (h : List.mapM level us = some vs) : us.length = vs.length := by
  induction us generalizing vs with
  | nil => simp_all
  | cons u us ih =>
    cases hu : level u <;> cases hv : List.mapM level us <;> simp [hu, hv] at h
    subst vs
    exact congrArg Nat.succ (ih hv)

theorem read {e E} {φ : Name → Nat} (ht : translate e = some E) (hv : Valid s M φ Γ E) :
    Rep s M Γ (Spec.read e Γ.length (fun _ => .stuck)) (denote M φ Γ E) := by
  induction e generalizing Γ E with
  | bvar i =>
    simp [translate] at ht
    subst E; simp [Valid] at hv
    simp [Spec.read, hv]
    exact .var (by simp [denote, Expr.eval, locals, List.getD, hv])
  | const n us =>
    cases hu : List.mapM level us <;> simp [translate, hu] at ht
    subst E
    simp only [Spec.read, denote, Expr.eval, levels_length hu]
    rw [← List.length_map (f := Level.eval φ)]
    exact .const (by simpa [Valid] using hv)
  | lit l => cases l <;> simp [translate] at ht <;> subst E <;> exact .lit
  | sort => exact .stuck
  | forallE => exact .pi
  | proj n i a ih =>
    cases ha : translate a <;> simp [translate, ha] at ht
    subst E; exact .proj hv.1 (ih ha hv.2)
  | app f a i j =>
    cases hf : translate f <;> cases ha : translate a <;> simp [translate, Seq.seq, hf, ha] at ht
    subst E; exact .app (i hf hv.1) (j ha hv.2.1) hv.2.2
  | lam _ d b _ _ ih =>
    cases hd : translate d <;> cases hb : translate b <;> simp [translate, Seq.seq, hd, hb] at ht
    subst E
    refine Rep.lam (F := fun x => Expr.eval M φ σ₀ (push x (locals Γ)) _) ?_
    intro x hx
    simpa only [denote, locals_cons, List.length_cons] using ih hb (hv x hx)
  | letE _ d a b _ _ i j =>
    cases hd : translate d <;> cases ha : translate a <;> cases hb : translate b <;>
      simp [translate, Seq.seq, hd, ha, hb] at ht
    subst E
    refine .letE (i ha hv.1) ?_
    simpa only [denote, locals_cons, List.length_cons, Expr.eval] using j hb hv.2
  | mdata _ _ ih => exact ih ht hv
  | _ => contradiction

@[expose] public section

def tag (b : Bool) : Name := if b then ``Bool.true else ``Bool.false

def bit (b : Bool) : Lean.LBool := if b then .true else .false

end

public def lookup (env : Decls) (n : Name) := env.find? n

@[expose] public section

/-- A constructor application retains its parameters and universes in the
model, even though the interpreter only returns the fields. -/
def Layout (env : Decls) (n : Name) (levels params fields : Nat) : Prop :=
  (∀ b, n = tag b → levels = 0 ∧ params = 0) ∧
  ∀ c, lookup env n = some (.ctorInfo c) →
    levels = c.levelParams.length ∧ params = c.numParams ∧ fields = c.numFields

def Constructed (env : Decls) (M : Interpretation V) (n : Name) (fs : List V) (x : V) : Prop :=
  ∃ (us : List Nat) (ps : List V), Layout env n us.length ps.length fs.length ∧
    SpineOk (M n us) (ps ++ fs) ∧ x = appList (M n us) (ps ++ fs)

def QuotientOf (M : Interpretation V) (x a : V) : Prop :=
  x ≠ pt ∧ ∃ us A r, us.length = 1 ∧ SpineOk (M ``Quot.mk us) [A, r, a] ∧ x = appList (M ``Quot.mk us) [A, r, a]

end

abbrev Args (V : Type u) := List (Spec.Term × V)

def Related (s : Scope) (M : Interpretation V) (args : Args V) :=
  ∀ a ∈ args, Rep s M [] a.1 a.2

inductive Form (s : Scope) (env : Decls) (M : Interpretation V) : Spec.Value → V → Prop where
  | nat {n} : Form s env M (.nat n) (natLitVal M n)
  | str {str} : Form s env M (.str str) (strLitVal M str)
  | bytes {b} : Form s env M (.bytes b) (byteLitVal M b)
  | quot {a x y} : Rep s M [] a y → QuotientOf M x y → Form s env M (.quot a) x
  | type {n ts x} : Form s env M (.type n ts) x
  | ctor {c x} (fs : Args V) : Related s M fs → Constructed env M c (fs.map Prod.snd) x →
      Form s env M (.ctor c (fs.map Prod.fst)) x

variable {env : Decls} {ev : Spec.Eval} {args : Args V} {v : Spec.Value}

theorem Form.bool {b} (h : Form s env M (.ctor (tag b) []) x) : x = M (tag b) [] := by
  generalize he : ([] : List Spec.Term) = ts at h
  cases h with
  | ctor fs _ hc =>
    obtain ⟨us, ps, hl, _, rfl⟩ := hc
    obtain ⟨hu, hp⟩ := hl.1 b rfl
    simp at he
    rw [List.length_eq_zero_iff.mp hu, List.length_eq_zero_iff.mp hp, he]
    rfl

theorem Related.cons {t x} (h : Related s M args) (h₁ : Rep s M [] t x) :
    Related s M ((t,x) :: args) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact h₁
  · exact h _ ha

theorem Related.nil : Related s M [] := by simp [Related]

theorem Related.drop (h : Related s M args) (n) : Related s M (args.drop n) :=
  fun _ ha => h _ (List.mem_of_mem_drop ha)

theorem Related.take (h : Related s M args) (n) : Related s M (args.take n) :=
  fun _ ha => h _ (List.mem_of_mem_take ha)

theorem Related.append {as : Args V} (h : Related s M args) (h' : Related s M as) :
    Related s M (args ++ as) := fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

def Simulates (s : Scope) (env : Decls) (M : Interpretation V) (ev : Spec.Eval) : Prop :=
  ∀ {t x}, Rep s M [] t x → ∀ args : Args V, Related s M args →
    SpineOk x (args.map Prod.snd) → appList x (args.map Prod.snd) ≠ pt →
    ∀ {v}, ev t (args.map Prod.fst) = some v → Form s env M v (appList x (args.map Prod.snd))

theorem not_point {xs : List V} (h : appList x xs ≠ pt) : x ≠ pt := by
  rintro rfl
  exact h (appList_pt _)

theorem field_data {i} (h : field i x ≠ pt) : x ≠ pt := by
  rintro rfl
  exact h (field_pt _)

/-- The table used by the interpreter must be covered by the model's laws. -/
public def Covered (s : Scope) (env : Decls) (P : ProjectionInfo → Prop) : Prop :=
  ∀ {n i c} {d : Lean.ConstructorVal}, s.proj n i → lookup env c = some (.ctorInfo d) →
    d.induct = n → i < d.numFields →
    P ⟨n, c, d.levelParams.length, d.numParams, d.numFields, i⟩

theorem projectCtor {P C} (m : ReductionModel M C P) (cov : Covered s env P)
    {n i c} {fs : Args V} (hp : s.proj n i) (ih : Simulates s env M ev)
    (ha : Related s M args) (hs : SpineOk (field (i+1) x) (args.map Prod.snd))
    (hne : appList (field (i+1) x) (args.map Prod.snd) ≠ pt)
    (hf : Related s M fs) (hc : Constructed env M c (fs.map Prod.snd) x)
    (h : Spec.project env ev n i (args.map Prod.fst) (.ctor c (fs.map Prod.fst)) = some v) :
    Form s env M v (appList (field (i+1) x) (args.map Prod.snd)) := by
  cases hd : env.find? c with
  | none => simp [Spec.project, hd] at h
  | some info =>
    cases info <;> simp [Spec.project, hd] at h
    case ctorInfo d =>
      by_cases hn : d.induct = n
      · cases hi : fs[i]? with
        | none => simp [hn, hi, guard] at h
        | some a =>
          simp [hn, hi, guard] at h
          obtain ⟨us, ps, hl, hsp, rfl⟩ := hc
          obtain ⟨hu, hnp, hnf⟩ := hl.2 d hd
          have lt := (List.getElem?_eq_some_iff.mp hi).choose
          have pr := (m.projection _ (cov hp hd hn
            (by simpa [← hnf] using lt))).2 us ps _ hu hnp hnf hsp (not_point hne)
          change field (i+1) _ = (fs.map Prod.snd).getD i empty at pr
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hi] at pr
          rw [pr] at hs hne ⊢
          exact ih (hf a (List.mem_of_getElem? hi)) args ha hs hne h
      · simp [hn, guard, failure] at h

/-- Values of the constructors in the expansion of a byte array literal. -/
@[expose] public noncomputable def byte (M : Interpretation V) (b : UInt8) :=
  app (M ``UInt8.ofNat []) (natLitVal M b.toNat)

@[expose] public noncomputable def array (M : Interpretation V) (b : ByteArray) :=
  app (app (M ``Array.mk [0]) (M ``UInt8 [])) (bytes M b.data.toList)

public structure LiteralLaws (s : Scope) (env : Decls) (M : Interpretation V)
    (P : ProjectionInfo → Prop) : Prop where
  string : s.proj ``String 0 →
    P ⟨``String, ``String.ofByteArray, 0, 0, 2, 0⟩ ∧
    ∀ t : String, SpineOk (M ``String.ofByteArray []) [byteLitVal M t.toUTF8, pt]
  byteArray : s.proj ``ByteArray 0 →
    P ⟨``ByteArray, ``ByteArray.mk, 0, 0, 1, 0⟩ ∧
    ∀ b, SpineOk (M ``ByteArray.mk []) [array M b] ∧
      Constructed env M ``Array.mk [bytes M b.data.toList] (array M b)
  ofNat : s.proj ``ByteArray 0 → s.decl ``UInt8.ofNat 0 ∧
    ∀ b : UInt8, AppliesTo (M ``UInt8.ofNat []) (natLitVal M b.toNat)
  nil : s.proj ``ByteArray 0 → Constructed env M ``List.nil [] (bytes M [])
  cons : s.proj ``ByteArray 0 → ∀ b bs,
    Constructed env M ``List.cons [byte M b, bytes M bs] (bytes M (b :: bs))

theorem byteList_result {P} (laws : LiteralLaws s env M P) (hp : s.proj ``ByteArray 0)
    {b : ByteArray} {i limit fuel}
    (h : Spec.step env limit fuel ev (.byteList b i) (args.map Prod.fst) = some v) :
    Form s env M v (appList (bytes M (b.data.toList.drop i)) (args.map Prod.snd)) := by
  cases args with
  | cons => contradiction
  | nil =>
    by_cases hi : i < b.size
    · simp [Spec.step, hi] at h
      subst v
      have hl : i < b.data.toList.length := by simpa using hi
      rw [List.drop_eq_getElem_cons hl]
      simp only [Array.getElem_toList, ByteArray.getElem_eq_getElem_data]
      have hrep : Rep s M [] (.app (.const ``UInt8.ofNat 0) (.lit (.natVal b.data[i].toNat)))
          (byte M b.data[i]) :=
        .app (.const (us := []) (laws.ofNat hp).1) .lit ((laws.ofNat hp).2 _)
      exact .ctor [(_, byte M b.data[i]), (.byteList b (i+1), bytes M (b.data.toList.drop (i+1)))]
        ((Related.nil.cons (.bytes hp)).cons hrep) (laws.cons hp _ _)
    · simp [Spec.step, hi] at h
      subst v
      rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)]
      exact .ctor [] .nil (laws.nil hp)

theorem projection {P C} (m : ReductionModel M C P) (cov : Covered s env P)
    (laws : LiteralLaws s env M P) {n i} (hp : s.proj n i) (ih : Simulates s env M ev)
    (ha : Related s M args) (hs : SpineOk (field (i+1) x) (args.map Prod.snd))
    (hne : appList (field (i+1) x) (args.map Prod.snd) ≠ pt)
    (ht : Rep s M [] t x)
    (h : (ev t []).bind (Spec.project env ev n i (args.map Prod.fst)) = some v) :
    Form s env M v (appList (field (i+1) x) (args.map Prod.snd)) := by
  obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.mp h
  have hn := not_point hne
  have res : Form s env M w x := ih ht [] .nil trivial (field_data hn) hw
  cases res with
  | nat | type | quot => contradiction
  | ctor fs hf hc => exact projectCtor m cov hp ih ha hs hne hf hc hv
  | @str str =>
    simp [Spec.project] at hv
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hv
    obtain ⟨row, spine⟩ := laws.string hp
    have eq := (m.projection _ row).2 [] [] _ rfl rfl rfl (spine _) hn
    simp only [List.map_nil, appList]
    change field 1 (strLitVal M str) = byteLitVal M str.toUTF8 at eq
    rw [eq]
    exact .bytes
  | @bytes b =>
    simp [Spec.project] at hv
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hv
    obtain ⟨row, spine⟩ := laws.byteArray hp
    have eq := (m.projection _ row).2 [] [] _ rfl rfl rfl (spine _).1 hn
    simp only [List.map_nil, appList]
    change field 1 (byteLitVal M b) = array M b at eq
    rw [eq]
    exact .ctor [(.byteList b 0, bytes M b.data.toList)] (Related.nil.cons (.bytes hp)) (spine _).2

end Soundness
