module

public import Simple.Semantics
public import Simple.Interp
public import Simple.SyntaxRelations

@[expose] public section

theorem Op.Wp_interp {t : List type} {argts : List type} (op : Op argts t)
    (args : vars type.Interp argts) (Q : vars type.Interp t → Prop) (h : op.Wp argts args Q) :
    Q (op.interp argts args) := by
  cases op with
  | const | add | sub | div | mul | ceqw | ceql | cnew | cnel => sorry
  | shl => exact h _ (fun _ => rfl)

def Res.Sat {α : Type} (Q : Mem 64 → α → Prop) (mem: Mem 64) : Res α → Prop
  | .ok v => Q mem v
  | .stuck => False
  | .outOfFuel => True

def LabelSound {t : type} (mem: Mem 64) (Q : Mem 64 → t.Interp → Prop) : ∀ ts, Pre ts → LabelVal ts → Prop :=
  fun _ P l => ∀ a, P a → Res.Sat (fun mem (r: AnyVal) => ∃ (v: t.Interp), r = ⟨mem, t, v⟩ ∧ Q mem v) mem (l mem a)

def FnSound (mem: Mem 64): ∀ as t, FnWp as t → FnValRes as t → Prop :=
  fun _ _ F f => ∀ args Q, F mem args Q → Res.Sat Q (f mem args).1 (f mem args).2

theorem Res.Sat.bind {α β : Type} {x : Res α} {f : Mem 64 → α → Res β} {P : Mem 64 → α → Prop} {Q : Mem 64 → β → Prop}
    (hx : x.Sat P mem) (hf : ∀ v, P mem v → (f mem v).Sat Q mem) : (x.bind mem f).Sat Q mem := by
  cases x with
  | ok v => exact hf v hx
  | stuck => exact hx
  | outOfFuel => exact hx

theorem Body.sound (mem: Mem 64) (fuel : Nat) {t : type} {Q : Mem 64 → t.Interp → Prop}
    {b₁ : Body type.Interp Pre FnWp t} {b₂ : Body type.Interp LabelVal FnValRes t}
    (h : Body.Forall₂ (LabelSound mem Q) (FnSound mem) b₁ b₂) (hw : Body.Wp mem b₁ Q) :
    Res.Sat (fun mem r => ∃ v, r = ⟨mem, t, v⟩ ∧ Q mem v) mem (Body.interp fuel mem b₂) := by
    sorry
  -- induction h with
  -- | ret =>
  --   cases hw with | ret hq =>
  --   exact ⟨_, rfl, hq⟩
  -- | call hf _ ih =>
  --   cases hw with | call hfx hk =>
  --   sorry
  --   -- exact (hf _ _ hfx).bind fun v hv => ih v (hk v hv)
  -- | letin _ ih =>
  --   cases hw with | letin hop hk =>
  --   exact ih _ (hk _ (Op.Wp_interp _ _ _ hop))
  -- | @ifnz c _ _ a₂ b₂ _ _ iha ihb =>
  --   cases hw with | ifnz ht hf =>
  --   by_cases hc : c = 0
  --   · rw [show Body.interp fuel mem (.ifnz c a₂ b₂) = Body.interp fuel mem b₂ from ite_eq_left hc]
  --     exact ihb (hf hc)
  --   · rw [show Body.interp fuel mem (.ifnz c a₂ b₂) = Body.interp fuel mem a₂ from ite_eq_right hc]
  --     exact iha (ht hc)
  -- | goto hl =>
  --   cases hw with | goto hp =>
  --   exact hl _ hp
  -- | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter => sorry
    -- have hrounds : ∀ n a, Body.Wp mem (.loop a body₁ after₁) Q →
    --    (Body.interp.runLoop (fun continue_ mem a =>
    --       Body.interp fuel mem (body₂ continue_ (fun mem b => Body.interp fuel mem (after₂ b)) a)) n mem a).Sat
    --       fun mem r => ∃ (v : t.Interp), r = ⟨mem, t, v⟩ ∧ Q mem v := by
    --   intro n
    --   induction n with
    --   | zero => exact fun _ _ => trivial
    --   | succ n ihn =>
    --     intro a hw
    --     cases hw with | loop P_c P_b hbody hcontinue hafter =>
    --     exact ihbody _ _ _ _ (fun a' ha' => ihn a' (hcontinue a' ha'))
    --       (fun b hb => ihafter b (hafter b hb)) a hbody
    -- exact hrounds fuel init hw
  -- | unreach => cases hw

-- theorem FnsRel.of_forall₂ {sig : List FnTy} {specs fs₁ : fns FnWp sig} {fs₂ : fns FnValRes sig}
--     (hw : Forall₂ (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs fs₁)
--     (hs : Fns.Forall₂ FnSound sig fs₁ fs₂) : Fns.Forall₂ FnSound sig specs fs₂ := by
--   induction hs with
--   | nil => cases hw; exact .nil
--   | cons hf _ ih =>
--     cases hw with | cons hab hrest =>
--     exact .cons (fun args Q hq => hf args Q (hab args Q hq)) (ih hrest)

-- theorem Module.sound (fuel : Nat) {mem: Mem 64} {sig : List FnTy}
--     {m₁ : Module type.Interp Pre FnWp sig} {m₂ : Module type.Interp LabelVal FnValRes sig}
--     (h : Module.Forall₂ (FnSound mem) m₁ m₂) (hw : Module.Wp mem m₁ specs) :
--     Fns.Forall₂ (FnSound mem) sig (Module.interp fuel mem 0 m₂) := by
--   induction h with
--   | letconst _ ih =>
--     obtain ⟨Q', hop, hk⟩ := hw
--     exact ih _ (hk _ (Op.Wp_interp _ _ _ hop))
--   | letfn hf _ ih =>
--     obtain ⟨F, hF, hk⟩ := hw
--     refine ih F _ (fun args Q hq => ?_) hk
--     refine (Body.sound fuel (hf (LabelSound Q) args) (hF args Q hq)).bind ?_
--     intro _ ⟨v, hr, hv⟩
--     rw [hr, AnyVal.get_mk]
--     exact hv
--   | export_ hfs => exact FnsRel.of_forall₂ hw hfs


def BodyInterpTy :=
  (t: type) → (mem: Mem 64) → (b : PBodyTy t) → (Q: Mem 64 → t.Interp → Prop) →
  Body.Wp mem (b type.Interp Pre FnWp) Q
  --(∃ (mem' : Mem 64) (y : t.Interp), Body.Wp mem (b type.Interp Pre FnWp) (fun m r => m = mem' ∧ r = y))
  → Mem 64 × type.Interp t

def bodyInterpSound
  (interp : BodyInterpTy)
  : Prop :=
  ∀ {mem: Mem 64} {t: type} {b: PBodyTy t} {Q: Mem 64 → t.Interp → Prop},
  (h : Body.Forall₂ (LabelSound mem Q) (FnSound mem) (b type.Interp Pre FnWp) (b type.Interp LabelVal FnValRes))
  → (wp: Body.Wp mem (b type.Interp Pre FnWp) Q) →
    let (mem', y):= interp t mem b Q wp
    Q mem' y

theorem interpDeterministic (b: PBodyTy t)
  (interp₁ interp₂ : BodyInterpTy)
  (h₁: bodyInterpSound interp₁) (h₂: bodyInterpSound interp₂)
  : ∃ (mem' : Mem 64) (y : t.Interp),
    let (Q' : Mem 64 → t.Interp → Prop) := (fun m r => m = mem' ∧ r = y)
    (h: Body.Wp mem (b type.Interp Pre FnWp) Q) →
    interp₁ t mem b Q h = interp₂ t mem b Q h := by sorry
