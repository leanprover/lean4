module

public import Simple.Semantics

@[expose] public section

variable {var : type → Type} {L₁ L₂ : List type → Type} {F₁ F₂ : List type → type → Type}

inductive Body.Forall₂ (RL : ∀ ts, L₁ ts → L₂ ts → Prop) (RF : ∀ as t, F₁ as t → F₂ as t → Prop)
    {t : type} : Body ⟨var, L₁, F₁⟩ t → Body ⟨var, L₂, F₂⟩ t → Prop
  | ret {v : var t} : Forall₂ RL RF (.ret v) (.ret v)
  | call {l_d : List type} {t' : type} {f₁ : F₁ l_d t'} {f₂ : F₂ l_d t'} {x : vars var l_d}
      {k₁ : var t' → Body ⟨var, L₁, F₁⟩ t} {k₂ : var t' → Body ⟨var, L₂, F₂⟩ t} :
      RF l_d t' f₁ f₂ → (∀ r, Forall₂ RL RF (k₁ r) (k₂ r)) → Forall₂ RL RF (.call f₁ x k₁) (.call f₂ x k₂)
  | letin {t' : List type} {l : List type} {args : vars var l} {op : Op l t'}
      {k₁ : vars var t' → Body ⟨var, L₁, F₁⟩ t} {k₂ : vars var t' → Body ⟨var, L₂, F₂⟩ t} :
      (∀ r, Forall₂ RL RF (k₁ r) (k₂ r)) → Forall₂ RL RF (.letin l args op k₁) (.letin l args op k₂)
  | memop {t' l args} {op : MemOp l t'} {k₁ k₂} :
      (∀ r, Forall₂ RL RF (k₁ r) (k₂ r)) → Forall₂ RL RF (.memop l args op k₁) (.memop l args op k₂)
  | ite {c : var .bool} {a₁ b₁ : Body ⟨var, L₁, F₁⟩ t} {a₂ b₂ : Body ⟨var, L₂, F₂⟩ t} :
      Forall₂ RL RF a₁ a₂ → Forall₂ RL RF b₁ b₂ → Forall₂ RL RF (.ite c a₁ b₁) (.ite c a₂ b₂)
  | goto {ts : List type} {arg : vars var ts} {l₁ : L₁ ts} {l₂ : L₂ ts} :
      RL ts l₁ l₂ → Forall₂ RL RF (.goto arg l₁) (.goto arg l₂)
  | loop {t_c t_b : List type} {init : vars var t_c}
      {body₁ : L₁ t_c → L₁ t_b → vars var t_c → Body ⟨var, L₁, F₁⟩ t}
      {body₂ : L₂ t_c → L₂ t_b → vars var t_c → Body ⟨var, L₂, F₂⟩ t}
      {after₁ : vars var t_b → Body ⟨var, L₁, F₁⟩ t} {after₂ : vars var t_b → Body ⟨var, L₂, F₂⟩ t} :
      (∀ c₁ c₂ b₁ b₂, RL t_c c₁ c₂ → RL t_b b₁ b₂ →
        ∀ a, Forall₂ RL RF (body₁ c₁ b₁ a) (body₂ c₂ b₂ a)) →
      (∀ a, Forall₂ RL RF (after₁ a) (after₂ a)) →
      Forall₂ RL RF (.loop init body₁ after₁) (.loop init body₂ after₂)
  | unreach : Forall₂ RL RF .unreach .unreach

inductive FuncDef.Forall₂ (RF : ∀ as t, F₁ as t → F₂ as t → Prop)
    {argts : List type} {t_r : type} :
    FuncDef ⟨var, L₁, F₁⟩ argts t_r → FuncDef ⟨var, L₂, F₂⟩ argts t_r → Prop
  | body {b₁ : vars var argts → Body ⟨var, L₁, F₁⟩ t_r}
      {b₂ : vars var argts → Body ⟨var, L₂, F₂⟩ t_r} :
      (∀ (RL : ∀ ts, L₁ ts → L₂ ts → Prop) args, Body.Forall₂ RL RF (b₁ args) (b₂ args)) →
      FuncDef.Forall₂ RF (.body b₁) (.body b₂)

inductive Fns.Forall₂ (RF : ∀ as t, F₁ as t → F₂ as t → Prop) :
    ∀ sig : List FnTy, fns F₁ sig → fns F₂ sig → Prop
  | nil : Fns.Forall₂ RF [] () ()
  | cons {as : List type} {r : type} {ts : List FnTy} {a : F₁ as r} {b : F₂ as r}
      {la : fns F₁ ts} {lb : fns F₂ ts} :
      RF as r a b → Fns.Forall₂ RF ts la lb → Fns.Forall₂ RF ((as, r) :: ts) (a, la) (b, lb)

inductive Module.Forall₂ (RF : ∀ as t, F₁ as t → F₂ as t → Prop) {sig : List FnTy} :
    Module ⟨var, L₁, F₁⟩ sig → Module ⟨var, L₂, F₂⟩ sig → Prop
  | letconst {t' : List type} {argts : List type} {args : vars var argts} {op : Op argts t'}
      {k₁ : vars var t' → Module ⟨var, L₁, F₁⟩ sig} {k₂ : vars var t' → Module ⟨var, L₂, F₂⟩ sig} :
      (∀ r, Forall₂ RF (k₁ r) (k₂ r)) →
      Forall₂ RF (.letconst argts args op k₁) (.letconst argts args op k₂)
  | letmemUninit {size alignment k₁ k₂} :
      (∀ a, Forall₂ RF (k₁ a) (k₂ a)) →
      Forall₂ RF (.letmemUninit size alignment k₁) (.letmemUninit size alignment k₂)
  | letmemLiteral {alignment bs k₁ k₂} :
      (∀ a, Forall₂ RF (k₁ a) (k₂ a)) →
      Forall₂ RF (.letmemLiteral alignment bs k₁) (.letmemLiteral alignment bs k₂)
  | letromem {alignment bs k₁ k₂} :
      (∀ a, Forall₂ RF (k₁ a) (k₂ a)) →
      Forall₂ RF (.letromem alignment bs k₁) (.letromem alignment bs k₂)
  | letfn {t_r : type} {argts : List type}
      {f₁ : FuncDef ⟨var, L₁, F₁⟩ argts t_r} {f₂ : FuncDef ⟨var, L₂, F₂⟩ argts t_r}
      {k₁ : F₁ argts t_r → Module ⟨var, L₁, F₁⟩ sig} {k₂ : F₂ argts t_r → Module ⟨var, L₂, F₂⟩ sig} :
      FuncDef.Forall₂ RF f₁ f₂ →
      (∀ g₁ g₂, RF argts t_r g₁ g₂ → Forall₂ RF (k₁ g₁) (k₂ g₂)) →
      Forall₂ RF (.letfn argts f₁ k₁) (.letfn argts f₂ k₂)
  | export_ {fs₁ : fns F₁ sig} {fs₂ : fns F₂ sig} :
      Fns.Forall₂ RF sig fs₁ fs₂ → Forall₂ RF (.export_ fs₁) (.export_ fs₂)

def Body.Wf {t} (b : PBodyTy t) : Prop :=
  ∀ L₁ L₂ F₁ F₂ RL RF,
    Body.Forall₂ RL RF (b ⟨type.Interp, L₁, F₁⟩) (b ⟨type.Interp, L₂, F₂⟩)

def Module.Wf {sig} (mod : PModuleTy sig) : Prop :=
  ∀ L₁ L₂ F₁ F₂ RF,
    Module.Forall₂ RF (mod ⟨type.Interp, L₁, F₁⟩) (mod ⟨type.Interp, L₂, F₂⟩)
