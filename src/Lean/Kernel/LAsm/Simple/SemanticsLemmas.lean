module

public import Simple.Semantics

@[expose] public section


theorem Body.Wp.letin_cps {t t' argts args} {op : Op argts t'} {k} {Q : Mem 64 → type.Interp t → Prop} {mem: Mem 64}:
  op.Wp argts args (fun x => Body.Wp mem (k x) Q) →
  Body.Wp mem (.letin argts args op k) Q :=
  fun h =>
    @Body.Wp.letin t mem t' k Q (fun mem x => Body.Wp mem (k x) Q) argts args op h (fun _ hx => hx)

theorem Body.Wp.loop_measure {mem t t_c t_b body after} {Q : Mem 64 → type.Interp t → Prop}
    (I : Nat → Pre t_c) (P_b : Pre t_b) {n : Nat} {arg : vars type.Interp t_c} (hinit : I n arg)
    (hbody : ∀ n a, I n a → Body.Wp mem (body (fun a' => ∃ m, m < n ∧ I m a') P_b a) Q)
    (hafter : ∀ b, P_b b → Body.Wp mem (after b) Q) : Body.Wp mem (.loop arg body after) Q :=
  .loop _ P_b (hbody n arg hinit) (fun _ ⟨_, _, ha⟩ => loop_measure I P_b ha hbody hafter) hafter
termination_by n
