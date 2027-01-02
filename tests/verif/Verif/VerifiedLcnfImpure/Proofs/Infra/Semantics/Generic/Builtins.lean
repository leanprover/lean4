module

public import Lean.Compiler.LCNF.Semantics.Builtins
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Lemmas
public import Lean.Compiler.ExternAttr
import all Lean.Compiler.LCNF.Basic

/-!
Lemmas about the compiler-known builtins (`Semantics/Builtins.lean`): uniqueness of names,
borrowing variants, derived arguments, and the facts that `BuiltinSigsAgree` gives about their
signatures in the store.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem Builtin.name_mem_names (b : Builtin) : b.name ∈ b.names := by
  unfold Builtin.names
  cases b.borrowed? <;> simp

theorem Builtin.borrowed_mem_names {b : Builtin} {bv : BorrowedVariant}
    (h : b.borrowed? = some bv) : bv.name ∈ b.names := by
  simp [Builtin.names, h]

theorem Builtin.mem_builtinNames {b : Builtin} {f : Name}
    (hb : b ∈ builtins) (hf : f ∈ b.names) : f ∈ builtinNames :=
  List.mem_flatMap.2 ⟨b, hb, hf⟩

theorem builtins_find?_eq_some {b : Builtin} (hb : b ∈ builtins)
    : builtins.find? (·.name == b.name) = some b := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [builtins]

/-- The builtins have distinct names. -/
theorem Builtin.eq_of_name_eq {b b' : Builtin} (hb : b ∈ builtins) (hb' : b' ∈ builtins)
    (h : b.name = b'.name) : b = b' := by
  have h1 := builtins_find?_eq_some hb
  have h2 := builtins_find?_eq_some hb'
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

theorem BuiltinSigsAgree.congr {sigs sigs' : Std.HashMap Name (Signature .impure)}
    (h : BuiltinSigsAgree sigs) (hs : ∀ f ∈ builtinNames, sigs'[f]? = sigs[f]?) :
    BuiltinSigsAgree sigs' := fun b hb f hf => by
  rw [hs f (Builtin.mem_builtinNames hb hf)]
  exact h b hb f hf

theorem mem_borrowedVariants {f fB : Name}
    : (f, fB) ∈ borrowedVariants
      ↔ ∃ b ∈ builtins, ∃ bv, b.borrowed? = some bv ∧ b.name = f ∧ bv.name = fB := by
  simp only [borrowedVariants, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]

theorem borrowedDerived_builtin {b : Builtin} {bv : BorrowedVariant}
    (hb : b ∈ builtins) (hbv : b.borrowed? = some bv)
    : borrowedDerived bv.name = some bv.derived := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbv <;> simp [borrowedDerived, builtins]

theorem borrowedDerived_none {n : Name} (h : ∀ f fB, (f, fB) ∈ borrowedVariants → n ≠ fB)
    : borrowedDerived n = none := by
  unfold borrowedDerived
  rw [List.findSome?_eq_none_iff]
  intro b hb
  cases hbv : b.borrowed? with
  | none => rfl
  | some bv =>
    simp only [Option.bind_some]
    have hne : bv.name ≠ n := fun he =>
      h b.name bv.name (mem_borrowedVariants.2 ⟨b, hb, bv, hbv, rfl, rfl⟩) he.symm
    simp [hne]

theorem borrowed_mem_builtinNames {f fB : Name} (h : (f, fB) ∈ borrowedVariants)
    : fB ∈ builtinNames := by
  obtain ⟨b, hb, bv, hbv, -, rfl⟩ := mem_borrowedVariants.1 h
  exact Builtin.mem_builtinNames hb (Builtin.borrowed_mem_names hbv)

theorem fapDerivedArgs?_builtin {b : Builtin} {bv : BorrowedVariant}
    (hb : b ∈ builtins) (hbv : b.borrowed? = some bv) (as : Array (Arg .impure))
    : fapDerivedArgs? b.name as = some (bv.derived.filterMap fun k => argFVar? as[k]!) := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbv <;> simp [fapDerivedArgs?, builtins]

theorem fapDerivedArgs?_none {f : Name} (h : ¬ DerivableName f) (as : Array (Arg .impure))
    : fapDerivedArgs? f as = none := by
  unfold fapDerivedArgs?
  rw [Option.map_eq_none_iff, List.findSome?_eq_none_iff]
  intro b hb
  by_cases he : b.name = f
  · cases hbv : b.borrowed? with
    | none => simp [he]
    | some bv => exact absurd ⟨b, hb, he, by simp [hbv]⟩ h
  · simp [he]

theorem fapDerivedArgs?_isSome {f : Name} (h : DerivableName f) (as : Array (Arg .impure))
    : (fapDerivedArgs? f as).isSome := by
  obtain ⟨b, hb, rfl, hbv⟩ := h
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.1 hbv
  rw [fapDerivedArgs?_builtin hb hbv]
  rfl

/-- The arguments that `explicitRc` records as parents of the result of a builtin `f as`. -/
theorem mem_fapDerivedArgs_builtin {b : Builtin} {bv : BorrowedVariant}
    (hb : b ∈ builtins) (hbv : b.borrowed? = some bv) {as : Array (Arg .impure)}
    : y ∈ (fapDerivedArgs? b.name as).getD [] ↔ ∃ k ∈ bv.derived, as[k]? = some (.fvar y) := by
  rw [fapDerivedArgs?_builtin hb hbv, Option.getD_some, List.mem_filterMap]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [← getElem!_fvar]
  cases as[k]! <;> simp [argFVar?, eq_comm]

theorem mem_fapDerivedArgs {f : Name} {as : Array (Arg .impure)}
    : y ∈ (fapDerivedArgs? f as).getD []
      ↔ ∃ k, (∃ b ∈ builtins, ∃ bv, b.borrowed? = some bv ∧ b.name = f ∧ k ∈ bv.derived)
        ∧ as[k]? = some (.fvar y) := by
  by_cases hf : DerivableName f
  · obtain ⟨b, hb, rfl, hbv⟩ := hf
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.1 hbv
    rw [mem_fapDerivedArgs_builtin hb hbv]
    constructor
    · rintro ⟨k, hk, ha⟩
      exact ⟨k, ⟨b, hb, bv, hbv, rfl, hk⟩, ha⟩
    · rintro ⟨k, ⟨b', hb', bv', hbv', he, hk⟩, ha⟩
      obtain rfl := Builtin.eq_of_name_eq hb' hb he
      rw [hbv] at hbv'; cases hbv'
      exact ⟨k, hk, ha⟩
  · simp only [fapDerivedArgs?_none hf, Option.getD_none, List.not_mem_nil, false_iff]
    rintro ⟨k, ⟨b, hb, bv, hbv, rfl, -⟩, -⟩
    exact hf ⟨b, hb, rfl, by simp [hbv]⟩

theorem BuiltinSigsAgree.borrowedSigsAgree
    {sigs : Std.HashMap Name (Signature .impure)} (h : BuiltinSigsAgree sigs)
    : BorrowedSigsAgree sigs := by
  intro f fB hf
  obtain ⟨b, hb, bv, hbv, rfl, rfl⟩ := mem_borrowedVariants.1 hf
  obtain ⟨sig, hs, hty, hps⟩ := h b hb b.name (Builtin.name_mem_names b)
  obtain ⟨sigB, hsB, htyB, hpsB⟩ := h b hb bv.name (Builtin.borrowed_mem_names hbv)
  exact ⟨sig, sigB, hs, hsB, htyB.trans hty.symm, hpsB.trans hps.symm⟩

/--
The parameters of the array accesses at the positions that the results of their borrowing variants
are derived from have object types, so boxing never casts the arguments there.
-/
def DerivedParamsObj (sigs : Std.HashMap Name (Signature .impure)) : Prop :=
  ∀ f fB,
    (f, fB) ∈ borrowedVariants
      → ∀ sig,
        sigs[f]? = some sig
          → ∀ k ∈ (borrowedDerived fB).getD [], ∀ h : k < sig.params.size,
            IsObjTy sig.params[k].type ∧ ¬ IsIgnoredTy sig.params[k].type

theorem BuiltinSigsAgree.derivedParamsObj
    {sigs : Std.HashMap Name (Signature .impure)} (h : BuiltinSigsAgree sigs)
    : DerivedParamsObj sigs := by
  intro f fB hf sig hs k hk hlt
  obtain ⟨b, hb, bv, hbv, rfl, rfl⟩ := mem_borrowedVariants.1 hf
  obtain ⟨sig', hs', -, hps⟩ := h b hb b.name (Builtin.name_mem_names b)
  obtain rfl : sig = sig' := Option.some.inj (hs.symm.trans hs')
  rw [borrowedDerived_builtin hb hbv, Option.getD_some] at hk
  have hk'
      : (sig.params.toList.map (fun p => (p.borrow, p.type)))[k]?
        = some (sig.params[k].borrow, sig.params[k].type) := by
    simp [hlt]
  rw [hps] at hk'
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbv <;> simp at hk <;> rcases hk with rfl | rfl <;> simp at hk'
    <;> rw [← hk'.2]
    <;> simp [IsObjTy, IsIgnoredTy, ImpureType.object, ImpureType.tobject, ImpureType.erased,
      ImpureType.void]

/-- `S` holds the signatures of the table for `builtins`. -/
def Sigs.BuiltinsAgree (S : Sigs) : Prop :=
  ∀ b ∈ builtins, ∃ sig, S b.name = some sig ∧ b.SigOk sig.signature

theorem BuiltinSigsAgree.builtinsAgree
    {s : CompilerM.State} (h : BuiltinSigsAgree s.impureSigs)
    : Sigs.BuiltinsAgree s.sigs := fun b hb => by
  obtain ⟨sig, hs, hok⟩ := h b hb b.name (Builtin.name_mem_names b)
  exact ⟨{ signature := sig, resultLayout := s.resultLayouts[b.name]? },
    by simp [CompilerM.StateModel.sigs, hs], hok⟩

theorem Sigs.BuiltinsAgree.getElem?
    {S : Sigs} (h : S.BuiltinsAgree)
    {b : Builtin} (hb : b ∈ builtins)
    {ps : Array (Param .impure)} (hps : S.params b.name = some ps)
    (k : Nat)
    : (ps[k]?).map (fun p => (p.borrow, p.type)) = b.params[k]? := by
  obtain ⟨sig, hs, -, hp⟩ := h b hb
  simp only [Sigs.params, hs, Option.map_some, Option.some.injEq] at hps
  subst hps
  rw [← hp]
  simp

/-- Every builtin with a borrowing variant has a borrowed `object` parameter among its derived positions. -/
theorem Builtin.exists_derived_object {b : Builtin} {bv : BorrowedVariant}
    (hb : b ∈ builtins) (hbv : b.borrowed? = some bv)
    : ∃ k ∈ bv.derived, b.params[k]? = some (true, ImpureType.object) := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbv
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨2, by simp, rfl⟩
  · exact ⟨1, by simp, rfl⟩

end Lean.Compiler.LCNF.Sem
