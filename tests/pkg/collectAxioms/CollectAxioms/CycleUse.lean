module

import CollectAxioms.Cycle

/-!
Axioms reached through a dependency cycle are not lost when `lake collect-axioms` collects several
imported constants in one request and the result for one of them is reused later (#15226).
Collecting `cycleThm1` first enters `A`, which reaches `B` while `A` is still in progress.
-/

public theorem bothCycleThms : True ∧ True := ⟨cycleThm1, cycleThm2⟩

/-- info: 'bothCycleThms' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms bothCycleThms

/-- info: 'cycleThm2' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms cycleThm2
