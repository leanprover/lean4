module

public import Verif.VerifiedLcnfImpure.Base.Internalize
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
import all Lean.Compiler.LCNF.Basic

/-!
Specification of `Decl.internalize` on impure code: the result is a consistent renaming of the input
in which every parameter and binder gets a new, pairwise distinct variable (`Decl.Renames`).

`Decl.internalize` threads its substitution through the code in traversal order instead of scoping
it, so it renames consistently only if no variable occurs free after a binder for it that does not
enclose the occurrence was traversed. `Code.Safe` states this; it holds for code whose binders are
unique and distinct from its free variables, but it also allows the same variable to be bound in
different alternatives of a `cases`, which is what passes that duplicate code (such as `pushProj`)
produce before they internalize it.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InternalizeSpec

open Sem AlphaEqv

/-! ## Renamings -/

/-- Maps the variables in scope in the original code to their names in the renamed code. -/
abbrev Ren := FVarId → FVarId

def Ren.set (σ : Ren) (x y : FVarId) : Ren := fun z => if z = x then y else σ z

@[simp]
theorem Ren.set_same (σ : Ren) (x y : FVarId) : σ.set x y x = y := by simp [Ren.set]

theorem Ren.set_ne (σ : Ren) {x z : FVarId} (y : FVarId) (h : z ≠ x) : σ.set x y z = σ z := by
  simp [Ren.set, h]

/-- Binds the parameters `ps₁` to `ps₂`, from left to right. -/
def Ren.setParams (σ : Ren) : List (Param .impure) → List (Param .impure) → Ren
  | p₁ :: ps₁, p₂ :: ps₂ => Ren.setParams (σ.set p₁.fvarId p₂.fvarId) ps₁ ps₂
  | _, _ => σ

def Arg.rename (σ : Ren) : Arg pu → Arg pu
  | .fvar x => .fvar (σ x)
  | .erased => .erased
  | .type e h => .type e h

def LetValue.rename (σ : Ren) : LetValue pu → LetValue pu
  | .erased => .erased
  | .lit v => .lit v
  | .proj s i x h => .proj s i (σ x) h
  | .const n us args h => .const n us (args.map (Arg.rename σ)) h
  | .fvar f args => .fvar (σ f) (args.map (Arg.rename σ))
  | .fap n args h => .fap n (args.map (Arg.rename σ)) h
  | .pap n args h => .pap n (args.map (Arg.rename σ)) h
  | .ctor i args h => .ctor i (args.map (Arg.rename σ)) h
  | .oproj i x h => .oproj i (σ x) h
  | .uproj i x h => .uproj i (σ x) h
  | .sproj i off x h => .sproj i off (σ x) h
  | .reset n x h => .reset n (σ x) h
  | .reuse x i u args h => .reuse (σ x) i u (args.map (Arg.rename σ)) h
  | .box ty x h => .box ty (σ x) h
  | .unbox x h => .unbox (σ x) h
  | .isShared x h => .isShared (σ x) h

theorem Arg.rename_congr {f g : Ren} {a : Arg .impure} (h : ∀ y, a = .fvar y → f y = g y)
    : Arg.rename f a = Arg.rename g a := by
  cases a <;> simp_all [Arg.rename]

theorem Args.rename_congr
    {f g : Ren} {as : Array (Arg .impure)} (h : ∀ y, Arg.fvar y ∈ as → f y = g y)
    : as.map (Arg.rename f) = as.map (Arg.rename g) :=
  Array.map_congr_left fun _ ha => Arg.rename_congr fun y hy => h y (hy ▸ ha)

theorem LetValue.rename_congr
    {f g : Ren} {v : LetValue .impure} (h : ∀ y, LetValue.fv v y → f y = g y)
    : LetValue.rename f v = LetValue.rename g v := by
  cases v <;> simp only [LetValue.rename, LetValue.fv] at * <;> (try rename_i h'; cases h')
    <;> simp_all
  all_goals
    intro a ha
    exact Arg.rename_congr fun y hy => by subst hy; first | exact h y ha | exact h.2 y ha

/--
The new binder name: `internalize` renumbers names of the form `.num p i` with fresh numbers and
keeps all other names.
-/
def BinderName (n₁ n₂ : Name) : Prop :=
  match n₁ with
  | .num p _ => ∃ i, n₂ = .num p i
  | _ => n₂ = n₁

/-- A renamed parameter keeps its type and borrow annotation. -/
def Param.Renames (p₁ p₂ : Param .impure) : Prop :=
  BinderName p₁.binderName p₂.binderName ∧ p₂.type = p₁.type ∧ p₂.borrow = p₁.borrow

def Params.Renames (ps₁ ps₂ : List (Param .impure)) : Prop := ListRel Param.Renames ps₁ ps₂

mutual

/--
`Code.Renames σ c₁ c₂`: `c₂` is `c₁` with each binder replaced by a new variable, the uses of
variables renamed accordingly (by `σ` for the variables bound outside of `c₁`), and everything else
unchanged.
-/
def Code.Renames : Ren → Code .impure → Code .impure → Prop
  | σ, .let d₁ k₁, .let d₂ k₂ =>
    BinderName d₁.binderName d₂.binderName ∧ d₂.type = d₁.type
      ∧ d₂.value = LetValue.rename σ d₁.value ∧ Code.Renames (σ.set d₁.fvarId d₂.fvarId) k₁ k₂
  | σ, .letValues ps₁ f₁ as₁ k₁ _, .letValues ps₂ f₂ as₂ k₂ _ =>
    f₂ = f₁ ∧ as₂ = as₁.map (Arg.rename σ) ∧ Params.Renames ps₁.toList ps₂.toList
      ∧ Code.Renames (σ.setParams ps₁.toList ps₂.toList) k₁ k₂
  | σ, .jp ⟨j₁, n₁, ps₁, t₁, b₁⟩ k₁, .jp ⟨j₂, n₂, ps₂, t₂, b₂⟩ k₂ =>
    BinderName n₁ n₂ ∧ t₂ = t₁ ∧ Params.Renames ps₁.toList ps₂.toList
      ∧ Code.Renames (σ.setParams ps₁.toList ps₂.toList) b₁ b₂ ∧ Code.Renames (σ.set j₁ j₂) k₁ k₂
  | σ, .cases ⟨tn₁, rt₁, d₁, ⟨alts₁⟩⟩, .cases ⟨tn₂, rt₂, d₂, ⟨alts₂⟩⟩ =>
    tn₂ = tn₁ ∧ rt₂ = rt₁ ∧ d₂ = σ d₁ ∧ Alts.Renames σ alts₁ alts₂
  | σ, .return x₁, .return x₂ =>
    x₂ = σ x₁
  | σ, .returnValues as₁ _, .returnValues as₂ _ =>
    as₂ = as₁.map (Arg.rename σ)
  | σ, .jmp j₁ as₁, .jmp j₂ as₂ =>
    j₂ = σ j₁ ∧ as₂ = as₁.map (Arg.rename σ)
  | _, .unreach t₁, .unreach t₂ =>
    t₂ = t₁
  | σ, .oset x₁ i₁ y₁ k₁ _, .oset x₂ i₂ y₂ k₂ _ =>
    x₂ = σ x₁ ∧ i₂ = i₁ ∧ y₂ = Arg.rename σ y₁ ∧ Code.Renames σ k₁ k₂
  | σ, .uset x₁ i₁ y₁ k₁ _, .uset x₂ i₂ y₂ k₂ _ =>
    x₂ = σ x₁ ∧ i₂ = i₁ ∧ y₂ = σ y₁ ∧ Code.Renames σ k₁ k₂
  | σ, .sset x₁ i₁ o₁ y₁ t₁ k₁ _, .sset x₂ i₂ o₂ y₂ t₂ k₂ _ =>
    x₂ = σ x₁ ∧ i₂ = i₁ ∧ o₂ = o₁ ∧ y₂ = σ y₁ ∧ t₂ = t₁ ∧ Code.Renames σ k₁ k₂
  | σ, .setTag x₁ c₁ k₁ _, .setTag x₂ c₂ k₂ _ =>
    x₂ = σ x₁ ∧ c₂ = c₁ ∧ Code.Renames σ k₁ k₂
  | σ, .inc x₁ n₁ c₁ p₁ k₁ _, .inc x₂ n₂ c₂ p₂ k₂ _ =>
    x₂ = σ x₁ ∧ n₂ = n₁ ∧ c₂ = c₁ ∧ p₂ = p₁ ∧ Code.Renames σ k₁ k₂
  | σ, .dec x₁ n₁ c₁ p₁ o₁ k₁ _, .dec x₂ n₂ c₂ p₂ o₂ k₂ _ =>
    x₂ = σ x₁ ∧ n₂ = n₁ ∧ c₂ = c₁ ∧ p₂ = p₁ ∧ o₂ = o₁ ∧ Code.Renames σ k₁ k₂
  | σ, .del x₁ k₁ _, .del x₂ k₂ _ => x₂ = σ x₁ ∧ Code.Renames σ k₁ k₂
  | _, _, _ => False

def Alts.Renames : Ren → List (Alt .impure) → List (Alt .impure) → Prop
  | _, [], [] => True
  | σ, .ctorAlt i₁ k₁ _ :: as₁, .ctorAlt i₂ k₂ _ :: as₂ =>
    i₂ = i₁ ∧ Code.Renames σ k₁ k₂ ∧ Alts.Renames σ as₁ as₂
  | σ, .default k₁ :: as₁, .default k₂ :: as₂ => Code.Renames σ k₁ k₂ ∧ Alts.Renames σ as₁ as₂
  | _, _, _ => False

end

def DeclValue.Renames (σ : Ren) : DeclValue .impure → DeclValue .impure → Prop
  | .code c₁, .code c₂ => Code.Renames σ c₁ c₂
  | .extern e₁, .extern e₂ => e₂ = e₁
  | _, _ => False

/--
`d₂` is `d₁` with its parameters and the binders of its body renamed consistently to pairwise
distinct new variables, and everything else unchanged.
-/
structure Decl.Renames (d₁ d₂ : Decl .impure) : Prop where
  eq : d₂ = { d₁ with params := d₂.params, value := d₂.value }
  params : Params.Renames d₁.params.toList d₂.params.toList
  value : DeclValue.Renames (Ren.setParams id d₁.params.toList d₂.params.toList) d₁.value d₂.value
  fresh : Decl.UniqueBinders d₂

/-! ## Precondition -/

mutual

/--
No variable occurs free after a binder for it was traversed that does not enclose the occurrence:
neither in the continuation of a join point that binds it as a parameter or in its body, nor in a
later alternative of a `cases` that binds it in an earlier alternative.
-/
def Code.Safe : Code .impure → Prop
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.Safe k
  | .jp ⟨_, _, ps, _, body⟩ k =>
    Code.Safe body ∧ Code.Safe k
      ∧ ∀ y, FV k y → y ∉ ps.toList.map (·.fvarId) ∧ y ∉ Code.binders body
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.Safe alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.Safe : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.Safe k ∧ Alts.Safe alts ∧ ∀ y ∈ Code.binders k, ¬(Alts.fv alts y ∨ Alts.jfv alts y)

end

def Decl.Safe (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.Safe c
  | .extern .. => True

end Lean.Compiler.LCNF.InternalizeSpec
