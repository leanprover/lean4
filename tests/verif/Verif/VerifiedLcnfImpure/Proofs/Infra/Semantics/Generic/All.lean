module

public import Lean.Compiler.LCNF.Semantics.Generic.All
public import Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Basic

/-!
The `AllH` predicate on alternatives and the lemmas about `Code.AllH` that are not basic facts of
its definition (`Semantics/Generic/All.lean`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-! ## Conditions on the first instruction -/

abbrev Alts.AllH (H : Head → Prop) : List (Alt .impure) → Prop := Alts.All (Head.lift H)

section
variable {H : Head → Prop}

/-- A `cases` with other alternatives for the same constructors. -/
theorem Code.AllH.updateAlts
    {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (hinfo : alts'.toList.map Alt.info? = cs.alts.toList.map Alt.info?)
    (hcorr : ∀ b ∈ alts', ∃ a ∈ cs.alts, Code.AllH H a.getCode → Code.AllH H b.getCode)
    (h : Code.AllH H (.cases cs))
    : Code.AllH H (.cases (cs.updateAlts alts')) := by
  obtain ⟨tn, rt, d, alts⟩ := cs
  replace h := (Code.all_cases _).1 h
  refine (Code.all_cases _).2 ⟨?_, fun b hb => ?_⟩
  · simpa only [Head.lift_cases, Cases.updateAlts, Cases.alts, Cases.typeName, Cases.resultType,
        Cases.discr, hinfo]
      using h.1
  · obtain ⟨a, ha, himp⟩ := hcorr b hb
    exact himp (h.2 a ha)

theorem Alts.AllH.mono {H' : Head → Prop} (h : ∀ i, H i → H' i) {alts : List (Alt .impure)}
    : Alts.AllH H alts → Alts.AllH H' alts :=
  Alts.All.mono fun _ => h _

end

end Lean.Compiler.LCNF.Sem
