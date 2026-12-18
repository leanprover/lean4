module

public import LAsm.MemCfg.Impl.Semantics

@[expose] public section

namespace LAsm.MemCfg.Impl

open LAsm.Impl

section
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {F₁ F₂ : List Ty → Ty → Type}

def Vars.Forall₂ (RV : ∀ t, V₁ t → V₂ t → Prop) :
    ∀ l : List Ty, vars V₁ l → vars V₂ l → Prop
  | [], (), () => True
  | t :: ts, (a, la), (b, lb) => RV t a b ∧ Vars.Forall₂ RV ts la lb

inductive Body.Forall₂
    (RV : ∀ t, V₁ t → V₂ t → Prop)
    (RL : ∀ ts, L₁ ts → L₂ ts → Prop)
    (RF : ∀ as t, F₁ as t → F₂ as t → Prop)
    {t : Ty} : Body ⟨V₁, L₁, F₁⟩ t → Body ⟨V₂, L₂, F₂⟩ t → Prop
  | ret {v₁ : V₁ t} {v₂ : V₂ t} :
      RV t v₁ v₂ → Forall₂ RV RL RF (.ret v₁) (.ret v₂)
  | call {l_d : List Ty} {t' : Ty} {f₁ : F₁ l_d t'} {f₂ : F₂ l_d t'}
      {x₁ : vars V₁ l_d} {x₂ : vars V₂ l_d}
      {k₁ : V₁ t' → Body ⟨V₁, L₁, F₁⟩ t} {k₂ : V₂ t' → Body ⟨V₂, L₂, F₂⟩ t} :
      RF l_d t' f₁ f₂ → Vars.Forall₂ RV l_d x₁ x₂ →
      (∀ r₁ r₂, RV t' r₁ r₂ → Forall₂ RV RL RF (k₁ r₁) (k₂ r₂)) →
      Forall₂ RV RL RF (.call f₁ x₁ k₁) (.call f₂ x₂ k₂)
  | letin {t' : List Ty} {l : List Ty}
      {args₁ : vars V₁ l} {args₂ : vars V₂ l} {op : Op l t'}
      {k₁ : vars V₁ t' → Body ⟨V₁, L₁, F₁⟩ t} {k₂ : vars V₂ t' → Body ⟨V₂, L₂, F₂⟩ t} :
      Vars.Forall₂ RV l args₁ args₂ →
      (∀ r₁ r₂, Vars.Forall₂ RV t' r₁ r₂ → Forall₂ RV RL RF (k₁ r₁) (k₂ r₂)) →
      Forall₂ RV RL RF (.letin args₁ op k₁) (.letin args₂ op k₂)
  | memop {t' l} {args₁ : vars V₁ l} {args₂ : vars V₂ l} {op : MemOp l t'} {k₁ k₂} :
      Vars.Forall₂ RV l args₁ args₂ →
      (∀ r₁ r₂, Vars.Forall₂ RV t' r₁ r₂ → Forall₂ RV RL RF (k₁ r₁) (k₂ r₂)) →
      Forall₂ RV RL RF (.memop args₁ op k₁) (.memop args₂ op k₂)
  | ite {c₁ : V₁ .bool} {c₂ : V₂ .bool}
      {a₁ b₁ : Body ⟨V₁, L₁, F₁⟩ t} {a₂ b₂ : Body ⟨V₂, L₂, F₂⟩ t} :
      RV .bool c₁ c₂ → Forall₂ RV RL RF a₁ a₂ → Forall₂ RV RL RF b₁ b₂ →
      Forall₂ RV RL RF (.ite c₁ a₁ b₁) (.ite c₂ a₂ b₂)
  | goto {ts : List Ty} {arg₁ : vars V₁ ts} {arg₂ : vars V₂ ts} {l₁ : L₁ ts} {l₂ : L₂ ts} :
      Vars.Forall₂ RV ts arg₁ arg₂ → RL ts l₁ l₂ →
      Forall₂ RV RL RF (.goto arg₁ l₁) (.goto arg₂ l₂)
  | loop {t_c t_b : List Ty} {init₁ : vars V₁ t_c} {init₂ : vars V₂ t_c}
      {body₁ : L₁ t_c → L₁ t_b → vars V₁ t_c → Body ⟨V₁, L₁, F₁⟩ t}
      {body₂ : L₂ t_c → L₂ t_b → vars V₂ t_c → Body ⟨V₂, L₂, F₂⟩ t}
      {after₁ : vars V₁ t_b → Body ⟨V₁, L₁, F₁⟩ t} {after₂ : vars V₂ t_b → Body ⟨V₂, L₂, F₂⟩ t} :
      Vars.Forall₂ RV t_c init₁ init₂ →
      (∀ c₁ c₂ b₁ b₂, RL t_c c₁ c₂ → RL t_b b₁ b₂ →
        ∀ a₁ a₂, Vars.Forall₂ RV t_c a₁ a₂ →
          Forall₂ RV RL RF (body₁ c₁ b₁ a₁) (body₂ c₂ b₂ a₂)) →
      (∀ a₁ a₂, Vars.Forall₂ RV t_b a₁ a₂ → Forall₂ RV RL RF (after₁ a₁) (after₂ a₂)) →
      Forall₂ RV RL RF (.loop init₁ body₁ after₁) (.loop init₂ body₂ after₂)
  | unreach : Forall₂ RV RL RF .unreach .unreach

inductive FuncDef.Forall₂
    (RV : ∀ t, V₁ t → V₂ t → Prop)
    (RF : ∀ as t, F₁ as t → F₂ as t → Prop)
    {argts : List Ty} {t_r : Ty} :
    FuncDef ⟨V₁, L₁, F₁⟩ argts t_r → FuncDef ⟨V₂, L₂, F₂⟩ argts t_r → Prop
  | stackalloc {size₁ size₂ alignment k₁ k₂} :
      RV AluWidth.W64 size₁ size₂ →
      (∀ a₁ a₂, RV AluWidth.W64 a₁ a₂ → FuncDef.Forall₂ RV RF (k₁ a₁) (k₂ a₂)) →
      FuncDef.Forall₂ RV RF (.stackalloc size₁ alignment k₁) (.stackalloc size₂ alignment k₂)
  | body {b₁ : vars V₁ argts → Body ⟨V₁, L₁, F₁⟩ t_r}
      {b₂ : vars V₂ argts → Body ⟨V₂, L₂, F₂⟩ t_r} :
      (∀ (RL : ∀ ts, L₁ ts → L₂ ts → Prop) args₁ args₂,
        Vars.Forall₂ RV argts args₁ args₂ →
        Body.Forall₂ RV RL RF (b₁ args₁) (b₂ args₂)) →
      FuncDef.Forall₂ RV RF (.body b₁) (.body b₂)

inductive Fns.Forall₂ (RF : ∀ as t, F₁ as t → F₂ as t → Prop) :
    ∀ sig : List FnTy, fns F₁ sig → fns F₂ sig → Prop
  | nil : Fns.Forall₂ RF [] () ()
  | cons {as : List Ty} {r : Ty} {ts : List FnTy} {a : F₁ as r} {b : F₂ as r}
      {la : fns F₁ ts} {lb : fns F₂ ts} :
      RF as r a b → Fns.Forall₂ RF ts la lb → Fns.Forall₂ RF ((as, r) :: ts) (a, la) (b, lb)

inductive Module.Forall₂
    (RV : ∀ t, V₁ t → V₂ t → Prop)
    (RF : ∀ as t, F₁ as t → F₂ as t → Prop) {sig : List FnTy} :
    Module ⟨V₁, L₁, F₁⟩ sig → Module ⟨V₂, L₂, F₂⟩ sig → Prop
  | letconst {t' : List Ty} {argts : List Ty}
      {args₁ : vars V₁ argts} {args₂ : vars V₂ argts} {op : Op argts t'}
      {k₁ : vars V₁ t' → Module ⟨V₁, L₁, F₁⟩ sig} {k₂ : vars V₂ t' → Module ⟨V₂, L₂, F₂⟩ sig} :
      Vars.Forall₂ RV argts args₁ args₂ →
      (∀ r₁ r₂, Vars.Forall₂ RV t' r₁ r₂ → Forall₂ RV RF (k₁ r₁) (k₂ r₂)) →
      Forall₂ RV RF (.letconst argts args₁ op k₁) (.letconst argts args₂ op k₂)
  | letmemUninit {size₁ size₂ alignment k₁ k₂} :
      RV AluWidth.W64 size₁ size₂ →
      (∀ a₁ a₂, RV AluWidth.W64 a₁ a₂ → Forall₂ RV RF (k₁ a₁) (k₂ a₂)) →
      Forall₂ RV RF (.letmemUninit size₁ alignment k₁) (.letmemUninit size₂ alignment k₂)
  | letmemLiteral {alignment bs k₁ k₂} :
      (∀ a₁ a₂, RV AluWidth.W64 a₁ a₂ → Forall₂ RV RF (k₁ a₁) (k₂ a₂)) →
      Forall₂ RV RF (.letmemLiteral alignment bs k₁) (.letmemLiteral alignment bs k₂)
  | letromem {alignment bs k₁ k₂} :
      (∀ a₁ a₂, RV AluWidth.W64 a₁ a₂ → Forall₂ RV RF (k₁ a₁) (k₂ a₂)) →
      Forall₂ RV RF (.letromem alignment bs k₁) (.letromem alignment bs k₂)
  | letfn {t_r : Ty} {argts : List Ty}
      {f₁ : FuncDef ⟨V₁, L₁, F₁⟩ argts t_r} {f₂ : FuncDef ⟨V₂, L₂, F₂⟩ argts t_r}
      {k₁ : F₁ argts t_r → Module ⟨V₁, L₁, F₁⟩ sig} {k₂ : F₂ argts t_r → Module ⟨V₂, L₂, F₂⟩ sig} :
      FuncDef.Forall₂ RV RF f₁ f₂ →
      (∀ g₁ g₂, RF argts t_r g₁ g₂ → Forall₂ RV RF (k₁ g₁) (k₂ g₂)) →
      Forall₂ RV RF (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)
  | ret {fs₁ : fns F₁ sig} {fs₂ : fns F₂ sig} :
      Fns.Forall₂ RF sig fs₁ fs₂ → Forall₂ RV RF (.ret fs₁) (.ret fs₂)

end

theorem Vars.Forall₂_eq_iff {V : Ty → Type} :
    ∀ {l : List Ty} {xs ys : vars V l},
      Vars.Forall₂ (fun _ a b => a = b) l xs ys ↔ xs = ys
  | [], (), () => by simp [Vars.Forall₂]
  | _ :: _, (_, _), (_, _) => by
      simp only [Vars.Forall₂, Prod.mk.injEq, Vars.Forall₂_eq_iff]

def Body.Wf {t} (b : PBodyTy t) : Prop :=
  ∀ V₁ V₂ L₁ L₂ F₁ F₂ RV RL RF,
    Body.Forall₂ RV RL RF (b ⟨V₁, L₁, F₁⟩) (b ⟨V₂, L₂, F₂⟩)

def Module.Wf {sig} (mod : PModuleTy sig) : Prop :=
  ∀ V₁ V₂ L₁ L₂ F₁ F₂ RV RF,
    Module.Forall₂ RV RF (mod ⟨V₁, L₁, F₁⟩) (mod ⟨V₂, L₂, F₂⟩)

end LAsm.MemCfg.Impl
