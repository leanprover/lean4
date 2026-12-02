module

public import Simple.Semantics

@[expose] public section

theorem Body.Wp.letin_cps {t t' argts args} {op : Op argts t'} {k} {Q : type.Interp t → Prop} :
  op.Wp _ args (fun x => Body.Wp (k x) Q) →
  Body.Wp (.letin _ args op k) Q :=
  fun h => .letin h (fun _ hx => hx)

theorem Body.Wp.loop_measure {t t_c t_b body after} {Q : type.Interp t → Prop}
    (I : Nat → Pre t_c) (P_b : Pre t_b) {n : Nat} {arg : vars type.Interp t_c} (hinit : I n arg)
    (hbody : ∀ n a, I n a → Body.Wp (body (fun a' => ∃ m, m < n ∧ I m a') P_b a) Q)
    (hafter : ∀ b, P_b b → Body.Wp (after b) Q) : Body.Wp (.loop arg body after) Q :=
  .loop _ P_b (hbody n arg hinit) (fun _ ⟨_, _, ha⟩ => loop_measure I P_b ha hbody hafter) hafter
termination_by n
