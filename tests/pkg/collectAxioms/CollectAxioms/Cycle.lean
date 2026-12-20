module

/-!
Private mutual inductives whose axioms are only reachable through a dependency cycle, for
`CollectAxioms.CycleUse` (#15226).
-/

noncomputable def pick : Nat := Classical.choice ⟨0⟩

mutual
inductive A where
  | mk : Fin (pick + 1) → B → A
  | nil : A
inductive B where
  | mk : A → B
end

public theorem cycleThm1 : True := (fun (_ : A) => trivial) .nil
public theorem cycleThm2 : True := (fun (_ : B → True) => trivial) (fun _ => trivial)
