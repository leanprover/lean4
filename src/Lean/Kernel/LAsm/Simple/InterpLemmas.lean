module

public import Simple.Semantics
public import Simple.Interp
public import Simple.SyntaxRelations

@[expose] public section

theorem Op.Wp_interp {t : type} {argts : List type} (op : Op argts t)
    (args : vars type.Interp argts) (Q : type.Interp t → Prop) (h : op.Wp argts args Q) :
    Q (op.interp argts args) := by
  cases op with
  | const | add | ceq => exact h
  | shl => exact h _ (fun _ => rfl)

def Res.Sat {α : Type} (Q : α → Prop) : Res α → Prop
  | .ok v => Q v
  | .stuck => False
  | .outOfFuel => True

def LabelSound {t : type} (Q : t.Interp → Prop) : ∀ ts, Pre ts → LabelVal ts → Prop :=
  fun _ P l => ∀ a, P a → (l a).Sat fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v

def FnSound : ∀ as t, FnWp as t → FnVal as t → Prop :=
  fun _ _ F f => ∀ args Q, F args Q → (f args).Sat Q

theorem Res.Sat.bind {α β : Type} {x : Res α} {f : α → Res β} {P : α → Prop} {Q : β → Prop}
    (hx : x.Sat P) (hf : ∀ v, P v → (f v).Sat Q) : (x.bind f).Sat Q := by
  cases x with
  | ok v => exact hf v hx
  | stuck => exact hx
  | outOfFuel => exact hx

theorem Body.sound (fuel : Nat) {t : type} {Q : t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body type.Interp LabelVal FnVal t}
    (h : Body.Forall₂ (LabelSound Q) FnSound b₁ b₂) (hw : Body.Wp b₁ Q) :
    (Body.interp fuel b₂).Sat fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v := by
  induction h with
  | ret =>
    cases hw with | ret hq =>
    exact ⟨_, rfl, hq⟩
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact (hf _ _ hfx).bind fun v hv => ih v (hk v hv)
  | letin _ ih =>
    cases hw with | letin hop hk =>
    exact ih _ (hk _ (Op.Wp_interp _ _ _ hop))
  | @ifnz c _ _ a₂ b₂ _ _ iha ihb =>
    cases hw with | ifnz ht hf =>
    by_cases hc : c = 0
    · rw [show Body.interp fuel (.ifnz c a₂ b₂) = Body.interp fuel b₂ from ite_eq_left hc]
      exact ihb (hf hc)
    · rw [show Body.interp fuel (.ifnz c a₂ b₂) = Body.interp fuel a₂ from ite_eq_right hc]
      exact iha (ht hc)
  | goto hl =>
    cases hw with | goto hp =>
    exact hl _ hp
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    have hrounds : ∀ n a, Body.Wp (.loop a body₁ after₁) Q →
       (Body.interp.runLoop (fun continue_ a =>
          Body.interp fuel (body₂ continue_ (fun b => Body.interp fuel (after₂ b)) a)) n a).Sat
          fun r => ∃ v, r = ⟨t, v⟩ ∧ Q v := by
      intro n
      induction n with
      | zero => exact fun _ _ => trivial
      | succ n ihn =>
        intro a hw
        cases hw with | loop P_c P_b hbody hcontinue hafter =>
        exact ihbody _ _ _ _ (fun a' ha' => ihn a' (hcontinue a' ha'))
          (fun b hb => ihafter b (hafter b hb)) a hbody
    exact hrounds fuel init hw
  | unreach => cases hw

theorem FnsRel.of_forall₂ {sig : List FnTy} {specs fs₁ : fns FnWp sig} {fs₂ : fns FnVal sig}
    (hw : Forall₂ (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs fs₁)
    (hs : Fns.Forall₂ FnSound sig fs₁ fs₂) : Fns.Forall₂ FnSound sig specs fs₂ := by
  induction hs with
  | nil => cases hw; exact .nil
  | cons hf _ ih =>
    cases hw with | cons hab hrest =>
    exact .cons (fun args Q hq => hf args Q (hab args Q hq)) (ih hrest)

theorem Module.sound (fuel : Nat) {sig : List FnTy}
    {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module type.Interp LabelVal FnVal sig}
    {specs : fns FnWp sig} (h : Module.Forall₂ FnSound m₁ m₂) (hw : Module.Wp m₁ specs) :
    Fns.Forall₂ FnSound sig specs (Module.interp fuel m₂) := by
  induction h with
  | letconst _ ih =>
    obtain ⟨Q', hop, hk⟩ := hw
    exact ih _ (hk _ (Op.Wp_interp _ _ _ hop))
  | letfn hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    refine ih F _ (fun args Q hq => ?_) hk
    refine (Body.sound fuel (hf (LabelSound Q) args) (hF args Q hq)).bind ?_
    intro _ ⟨v, hr, hv⟩
    rw [hr, AnyVal.get_mk]
    exact hv
  | export_ hfs => exact FnsRel.of_forall₂ hw hfs
