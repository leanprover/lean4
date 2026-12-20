/-!
Regression test for #10838: functional induction failed on a function whose `decreasing_by`
proof used `grind`, because the auxiliary theorem holding `grind`'s proof was unfolded into a
beta-redex applied to the recursive call.
-/

set_option warn.sorry false

inductive Ty where
  | unit : Ty
  | arrow (t₁ t₂ : Ty) : Ty

def Env (n : Nat) := Fin n → Ty

def Env.add (Γ : Env n) (t : Ty) : Env (n + 1) :=
  Fin.cases t Γ

inductive Term : Env n → Ty → Type where
  | var (i : Fin n) : Term Γ (Γ i)
  | app (e₁ : Term Γ (.arrow t₁ t₂)) (e₂ : Term Γ t₁) : Term Γ t₂
  | lam (e : Term (Γ.add t₁) t₂) : Term Γ (.arrow t₁ t₂)

def Subst (Γ : Env n) (Δ : Env m) := (i : Fin n) → Term Δ (Γ i)

def Subst.id {Γ : Env n} : Subst Γ Γ :=
  fun i => .var i

def Subst.shift {Γ : Env n} : Subst Γ (Γ.add t) :=
  fun i => .var i.succ

def IsVar : Term Γ t → Bool
  | .var _ => true
  | .app _ _ => false
  | .lam _ => false

attribute [simp] IsVar.eq_1 IsVar.eq_2 IsVar.eq_3

def IsRenaming (σ : Subst Γ Δ) : Bool := ∀ i, IsVar (σ i)

@[simp] theorem IsRenaming_shift: IsRenaming (@Subst.shift n t Γ) := by
  simp [IsRenaming, Subst.shift, IsVar]

def Term.subst' (e : Term Γ t) (σ : Subst Γ Δ) :
    {r : Term Δ t // IsVar e → IsRenaming σ → IsVar r } :=
  match e with
  | .var i => ⟨σ i, by grind [IsRenaming]⟩
  | .app e₁ e₂ => ⟨.app (e₁.subst' σ).val (e₂.subst' σ).val, by simp⟩
  | .lam e₁ =>
    let r := .lam (e₁.subst' (Fin.cases (.var 0) (fun i => ((σ i).subst' .shift).1))).1
    ⟨r, by simp⟩
termination_by (if IsVar e then 0 else 1, if IsRenaming σ then 0 else 1, sizeOf e)
decreasing_by
  · apply Prod.Lex.right'
    · grind [IsVar]
    apply Prod.Lex.right
    · decreasing_trivial
  · apply Prod.Lex.right'
    · grind [IsVar]
    apply Prod.Lex.right
    · decreasing_trivial
  · simp
    by_cases h : IsRenaming σ
    · apply Prod.Lex.left
      simp_all [IsRenaming]
    · apply Prod.Lex.right'
      · grind
      apply Prod.Lex.left
      simp [*]
  · simp
    by_cases h : IsRenaming σ
    · apply Prod.Lex.left
      simp_all [IsRenaming]
    · apply Prod.Lex.right'
      · grind
      apply Prod.Lex.left
      simp [*]
  · simp [*]
    apply Prod.Lex.right'
    · grind [IsVar]
    apply Prod.Lex.right'
    · by_cases h : IsRenaming σ
      · sorry
      · simp [*]; grind
    · decreasing_trivial

/--
info: Term.subst'.induct : ∀
  (motive : (n : Nat) → (Γ : Env n) → (t : Ty) → (n_1 : Nat) → (Δ : Env n_1) → Term Γ t → Subst Γ Δ → Prop),
  (∀ (n : Nat) (Γ : Env n) (n_1 : Nat) (Δ : Env n_1) (σ : Subst Γ Δ) (i : Fin n),
      motive n Γ (Γ i) n_1 Δ (Term.var i) σ) →
    (∀ (n : Nat) (Γ : Env n) (n_1 : Nat) (Δ : Env n_1) (σ : Subst Γ Δ) (t t₁ : Ty) (e₁ : Term Γ (t₁.arrow t))
        (e₂ : Term Γ t₁),
        motive n Γ (t₁.arrow t) n_1 Δ e₁ σ → motive n Γ t₁ n_1 Δ e₂ σ → motive n Γ t n_1 Δ (e₁.app e₂) σ) →
      (∀ (n : Nat) (Γ : Env n) (n_1 : Nat) (Δ : Env n_1) (σ : Subst Γ Δ) (t₂ t₁ : Ty) (e : Term (Γ.add t₁) t₂),
          (∀ (i : Fin n), motive n_1 Δ (Γ i) (n_1 + 1) (Δ.add t₁) (σ i) Subst.shift) →
            (motive (n + 1) (Γ.add t₁) t₂ (n_1 + 1) (Δ.add t₁) e fun i =>
                Fin.cases (Term.var 0) (fun i => ((σ i).subst' Subst.shift).val) i) →
              motive n Γ (t₁.arrow t₂) n_1 Δ e.lam σ) →
        ∀ (n : Nat) (Γ : Env n) (t : Ty) (n_1 : Nat) (Δ : Env n_1) (e : Term Γ t) (σ : Subst Γ Δ),
          motive n Γ t n_1 Δ e σ
-/
#guard_msgs in
#check @Term.subst'.induct

#guard_msgs (drop info) in
#check @Term.subst'.induct_unfolding
