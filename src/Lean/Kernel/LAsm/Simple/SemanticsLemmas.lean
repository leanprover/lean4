module

public import Simple.Semantics
public import Simple.SyntaxRelations

@[expose] public section


theorem Body.Wp.letin_cps {t t' argts args} {op : Op argts t'} {k} {Q : Mem 64 → type.Interp t → Prop} {mem: Mem 64}:
  op.Wp argts args (fun x => Body.Wp mem (k x) Q) →
  Body.Wp mem (.letin argts args op k) Q :=
  fun h =>
    @Body.Wp.letin t mem t' k Q (fun mem x => Body.Wp mem (k x) Q) argts args op h (fun _ hx => hx)

theorem Body.Wp.loop_measure {mem t t_c t_b body after} {Q : Mem 64 → type.Interp t → Prop}
    (I : Nat → Pre t_c) (P_b : Pre t_b) {n arg} (hinit : I n mem arg)
    (hbody : ∀ n mem' a, I n mem' a →
      Body.Wp mem' (body (fun mem'' a' => ∃ m, m < n ∧ I m mem'' a') P_b a) Q)
    (hafter : ∀ mem' b, P_b mem' b → Body.Wp mem' (after b) Q) :
    Body.Wp mem (.loop arg body after) Q :=
  .loop _ P_b (hbody n mem arg hinit) (fun _ _ ⟨_, _, ha⟩ => loop_measure I P_b ha hbody hafter)
    hafter
  termination_by n

-- def CallInterpTy := (mem : Mem 64) → (mod : PModuleTy byteArraySig) → (wp : Module.Wp mem (mod type.Interp Pre FnWp) (fun _ _ => True)) → (bs₁ bs₂ bs₃ : ByteArray)
--   → (∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)) → ByteArrayRetTy

-- def CallInterpSound (interp : CallInterpTy): Prop :=
--   ∀ (Q: ByteArrayRetTy → Prop) (mem : Mem 64) (mod : PModuleTy byteArraySig)
--   (wp : Module.Wp mem (mod type.Interp Pre FnWp) (fun _ _ => True))
--   (bs₁ bs₂ bs₃ : ByteArray)
--   (h : ∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)),
--   Q (interp mem mod wp bs₁ bs₂ bs₃ h)

-- theorem module_call_deterministic (mem : Mem 64)
--   (mod : PModuleTy byteArraySig)
--   (bs₁ bs₂ bs₃ : ByteArray) (wp : (mod type.Interp Pre FnWp).Wp mem (fun _ _ => True))
--   (callWp : (∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)))
--   (interp₁ interp₂: CallInterpTy)
--   (h₁: CallInterpSound interp₁) (h₂: CallInterpSound interp₂)
--   : interp₁ mem mod wp bs₁ bs₂ bs₃ callWp = interp₂ mem mod wp bs₁ bs₂ bs₃ callWp
--   := by
--     rcases callWp with ⟨ y, callWp ⟩
--     rw [← h₁ (Eq y) mem mod wp bs₁ bs₂ bs₃ (Exists.intro y callWp)]
--     rw [← h₂ (Eq y) mem mod wp bs₁ bs₂ bs₃ (Exists.intro y callWp)]

def CallInterpTy :=
  (mod : PModuleTy byteArraySig) → Module.Wf mod → (bs₁ bs₂ bs₃ : ByteArray) →
  (∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)) → ByteArrayRetTy

def CallInterpSound (interp : CallInterpTy) : Prop :=
  ∀ Q mod hwf bs₁ bs₂ bs₃ h,
    CallWp mod bs₁ bs₂ bs₃ Q →
    Q (interp mod hwf bs₁ bs₂ bs₃ h)

theorem module_call_deterministic
    mod hwf bs₁ bs₂ bs₃ callWp
    (interp₁ interp₂ : CallInterpTy)
    (h₁ : CallInterpSound interp₁) (h₂ : CallInterpSound interp₂) :
    interp₁ mod hwf bs₁ bs₂ bs₃ callWp = interp₂ mod hwf bs₁ bs₂ bs₃ callWp := by
  rcases callWp with ⟨y, hy⟩
  rw [← h₁ (Eq y) mod hwf bs₁ bs₂ bs₃ ⟨y, hy⟩ hy]
  rw [← h₂ (Eq y) mod hwf bs₁ bs₂ bs₃ ⟨y, hy⟩ hy]
