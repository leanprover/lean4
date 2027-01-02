module

public import Lean.Compiler.LCNF.Semantics.Builtins
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Builtins
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Heap.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.HeapExtra
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Vals
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Metatheory for the builtin contracts (`Semantics/Builtins.lean`): basic properties of
`Impure.Env.withBuiltins` and `Heap.Env.withBuiltins`, preservation of builtin contracts under
`Impure.Env.boxCloTransport`, the Builtin Refinement Theorem (`BuiltinContract.refines`) showing that
every value-level builtin contract lifted via `Heap.ofImpure` refines its heap-level builtin contract,
and the module-level lifting corollary (`Heap.ModuleOk.withBuiltins`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Heap (DecRef DecAll)

/-! ## Basic `withBuiltins` lemmas -/

theorem Impure.Env.withBuiltins_borrowedVariants (Δ : Impure.Env) :
    ∀ f fB, (f, fB) ∈ borrowedVariants →
      Impure.Env.withBuiltins Δ fB = Impure.Env.withBuiltins Δ f := by
  intro f fB h
  obtain ⟨b, hb, bv, hbv, rfl, rfl⟩ := mem_borrowedVariants.1 h
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbv <;> simp [Impure.Env.withBuiltins, builtins, Builtin.impureSpec?, Builtin.names]

theorem builtin_not_isBoxedName :
    ∀ b ∈ builtins, ∀ f ∈ b.names, ¬ IsBoxedName f := by
  intro b hb f hf
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> simp only [Builtin.names, List.mem_cons, List.not_mem_nil, or_false] at hf
    <;> rcases hf with rfl | rfl
    <;> rintro ⟨g, h⟩ <;> simp [mkBoxedName] at h

theorem builtins_impureSpec?_none_of_not_mem {f : Name} (h : f ∉ builtinNames) :
    builtins.findSome? (·.impureSpec? f) = none := by
  rw [List.findSome?_eq_none_iff]
  intro b hb
  unfold Builtin.impureSpec?
  have hnc : b.names.contains f = false := by
    rw [Bool.eq_false_iff]
    intro hc
    exact h (Builtin.mem_builtinNames hb (List.contains_iff_mem.1 hc))
  rw [hnc]; rfl

theorem builtins_heapSpec?_none_of_not_mem (Δ : Heap.Env) {f : Name} (h : f ∉ builtinNames) :
    builtins.findSome? (·.heapSpec? Δ f) = none := by
  rw [List.findSome?_eq_none_iff]
  intro b hb
  unfold Builtin.heapSpec?
  have h1 : (b.name == f) = false := by
    simp only [beq_eq_false_iff_ne]
    exact fun he => h (he ▸ Builtin.mem_builtinNames hb (Builtin.name_mem_names b))
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  cases hbv : b.borrowed? with
  | none => rfl
  | some bv =>
    have h2 : (bv.name == f) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun he => h (he ▸ Builtin.mem_builtinNames hb (Builtin.borrowed_mem_names hbv))
    simp only [Option.bind_some, h2, Bool.false_eq_true, ↓reduceIte]

theorem Impure.Env.withBuiltins_of_not_mem (Δ : Impure.Env) {f : Name} (h : f ∉ builtinNames) :
    Impure.Env.withBuiltins Δ f = Δ f := by
  simp [Impure.Env.withBuiltins, builtins_impureSpec?_none_of_not_mem h]

theorem Impure.Env.withBuiltins_eq (Δ : Impure.Env) {b : Builtin} (hb : b ∈ builtins)
    {f : Name} (hf : f ∈ b.names) {bs : BuiltinSpec} (hbs : b.spec? = some bs) :
    Impure.Env.withBuiltins Δ f = bs.impure := by
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbs
    <;> simp only [Builtin.names, List.mem_cons, List.not_mem_nil, or_false] at hf
    <;> rcases hf with rfl | rfl
    <;> simp [Impure.Env.withBuiltins, builtins, Builtin.impureSpec?, Builtin.names]

theorem Heap.Env.withBuiltins_of_not_mem (Δ : Heap.Env) {f : Name} (h : f ∉ builtinNames) :
    Heap.Env.withBuiltins Δ f = Δ f := by
  simp [Heap.Env.withBuiltins, builtins_heapSpec?_none_of_not_mem Δ h]

/-! ## Elimination helpers for Impure builtin specs -/

private theorem arrayGetNatImpure_elim {args : List Impure.Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : arrayGetNatImpure args t Q) :
    ∃ xs idx, args = [.erased, .arr xs, .nat idx, .erased] ∧
      idx ≤ maxSmallNat ∧ ∃ hlt : idx < xs.length, Q [] xs[idx] := by
  unfold arrayGetNatImpure at h
  split at h
  · obtain ⟨hle, h'⟩ := h
    split at h'
    · exact ⟨_, _, rfl, hle, ‹_›, h'⟩
    · exact h'.elim
  · exact h.elim

private theorem arrayUgetImpure_elim {args : List Impure.Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : arrayUgetImpure args t Q) :
    ∃ (xs : List Impure.Val) (idx : USizeVal), args = [.erased, .arr xs, .scalar ⟨.usize, idx⟩, .erased] ∧
      ∃ hlt : idx.toNat < xs.length, Q [] xs[idx.toNat] := by
  unfold arrayUgetImpure at h
  split at h
  · split at h
    · exact ⟨_, _, rfl, ‹_›, h⟩
    · exact h.elim
  · exact h.elim

private theorem arrayGetBangImpure_elim {args : List Impure.Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : arrayGetBangImpure args t Q) :
    ∃ defVal xs idx, args = [.erased, defVal, .arr xs, .nat idx] ∧
      if hlt : idx < xs.length ∧ idx ≤ maxSmallNat then Q [] xs[idx]
      else Q [{ f := internalPanicName, args := [], result := .erased }] defVal := by
  unfold arrayGetBangImpure at h
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · exact h.elim

private theorem arraySetNatImpure_elim {args : List Impure.Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : arraySetNatImpure args t Q) :
    ∃ xs idx v, args = [.erased, .arr xs, .nat idx, v, .erased] ∧
      idx ≤ maxSmallNat ∧ idx < xs.length ∧ Q [] (.arr (xs.set idx v)) := by
  unfold arraySetNatImpure at h
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · exact h.elim

private theorem arrayUsetImpure_elim {args : List Impure.Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : arrayUsetImpure args t Q) :
    ∃ (xs : List Impure.Val) (idx : USizeVal) (v : Impure.Val),
      args = [.erased, .arr xs, .scalar ⟨.usize, idx⟩, v, .erased] ∧
      idx.toNat < xs.length ∧ Q [] (.arr (xs.set idx.toNat v)) := by
  unfold arrayUsetImpure at h
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · exact h.elim

private theorem arrayEnsureExclusiveImpure_elim {args : List Impure.Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : arrayEnsureExclusiveImpure args t Q) :
    ∃ xs, args = [.erased, .arr xs] ∧ Q [] (.arr xs) := by
  unfold arrayEnsureExclusiveImpure at h
  split at h
  · exact ⟨_, rfl, h⟩
  · exact h.elim

/-! ## Signature helpers from `BuiltinSigsAgree` -/

private theorem BuiltinSigsAgree.sig_getInternal
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap)
    {f : Name} (hf : f = ``Array.getInternal ∨ f = ``Array.getInternalBorrowed) :
    ∃ sig, sigsMap[f]? = some sig ∧ sig.type = tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, erased), (true, object), (true, tobject), (false, erased)] :=
  hS builtins[0] (by simp) f (by simp [builtins, Builtin.names, hf])

private theorem BuiltinSigsAgree.sig_getBang
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap)
    {f : Name} (hf : f = ``Array.get!Internal ∨ f = ``Array.get!InternalBorrowed) :
    ∃ sig, sigsMap[f]? = some sig ∧ sig.type = tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, erased), (true, tobject), (true, object), (true, tobject)] :=
  hS builtins[1] (by simp) f (by simp [builtins, Builtin.names, hf])

private theorem BuiltinSigsAgree.sig_uget
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap)
    {f : Name} (hf : f = ``Array.uget ∨ f = ``Array.ugetBorrowed) :
    ∃ sig, sigsMap[f]? = some sig ∧ sig.type = tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, erased), (true, object), (false, usize), (false, erased)] :=
  hS builtins[2] (by simp) f (by simp [builtins, Builtin.names, hf])

private theorem BuiltinSigsAgree.sig_set
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.set]? = some sig ∧ sig.type = object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, erased), (false, object), (true, tobject), (false, tobject), (false, erased)] :=
  hS builtins[3] (by simp) ``Array.set (by simp [builtins, Builtin.names])

private theorem BuiltinSigsAgree.sig_uset
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.uset]? = some sig ∧ sig.type = object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, erased), (false, object), (false, usize), (false, tobject), (false, erased)] :=
  hS builtins[4] (by simp) ``Array.uset (by simp [builtins, Builtin.names])

private theorem BuiltinSigsAgree.sig_ensureExclusive
    {sigsMap : Std.HashMap Name (Signature .impure)} (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.ensureExclusive]? = some sig ∧ sig.type = object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, erased), (false, object)] :=
  hS builtins[5] (by simp) ``Array.ensureExclusive (by simp [builtins, Builtin.names])

/-! ## `boxCloTransport` preservation for builtins -/

private theorem unboxedName_of_not {env : Environment} {sigs : Sigs} {f : Name}
    (h : ¬ IsBoxedName f) : unboxedName env sigs f = f := by
  unfold unboxedName
  rw [dite_eq_right]
  rintro ⟨g, -, rfl⟩
  exact h ⟨g, rfl⟩

private theorem Impure.Vals.BoxedClos.length_eq {env : Environment} {sigs : Sigs}
    : ∀ {xs ys : List Impure.Val}, Impure.Vals.BoxedClos env sigs xs ys → ys.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg Nat.succ h.length_eq

private theorem Impure.Vals.BoxedClos.getElem? {env : Environment} {sigs : Sigs}
    : ∀ {xs ys : List Impure.Val}, Impure.Vals.BoxedClos env sigs xs ys →
      ∀ (i : Nat), Option.Rel (Impure.Val.BoxedClos env sigs) xs[i]? ys[i]?
  | _, _, .nil, _ => .none
  | _, _, .cons h _, 0 => .some h
  | _, _, .cons _ hs, i + 1 => hs.getElem? i

private theorem Impure.Vals.BoxedClos.set {env : Environment} {sigs : Sigs}
    : ∀ {xs ys : List Impure.Val} (i : Nat) {v₁ v₂ : Impure.Val},
      Impure.Vals.BoxedClos env sigs xs ys →
      Impure.Val.BoxedClos env sigs v₁ v₂ →
      Impure.Vals.BoxedClos env sigs (xs.set i v₁) (ys.set i v₂)
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, 0, _, _, .cons _ hs, hv => .cons hv hs
  | _, _, i + 1, _, _, .cons h hs, hv => .cons h (hs.set i hv)

private theorem Impure.Vals.BoxedClos.getElem_rel
    {env : Environment} {sigs : Sigs} {xs₁ xs₂ : List Impure.Val}
    (h : Impure.Vals.BoxedClos env sigs xs₁ xs₂) {i : Nat} (hi : i < xs₁.length) :
    Impure.Val.BoxedClos env sigs xs₁[i] (xs₂[i]'(by rw [h.length_eq]; exact hi)) := by
  have hrel := h.getElem? i
  have hi₂ : i < xs₂.length := by rw [h.length_eq]; exact hi
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₂] at hrel
  cases hrel
  assumption

private theorem boxClo_arrayGetNat
    {env : Environment} {sigs : Sigs} {f : Name}
    {args₁ args₂ : List Impure.Val} {t : Impure.Trace} {P₁ P : Impure.Post}
    (hret : sigs.ret f = some tobject)
    (hrl : sigs.resultLayout f = none)
    (hargs : Impure.Vals.BoxedClos env sigs args₁ args₂)
    (hΔ : arrayGetNatImpure args₁ t P₁)
    (hP : ∀ t' r₁, P₁ t' r₁ → (∀ rt, sigs.ret f = some rt → r₁.HasTy rt) →
      (∀ rl, sigs.resultLayout f = some rl → r₁.HasResultLayout rl) →
      ∀ r₂, Impure.Val.BoxedClos env sigs r₁ r₂ → P t' r₂) :
    arrayGetNatImpure args₂ t P := by
  obtain ⟨xs₁, idx, rfl, hle, hlt, hP₁⟩ := arrayGetNatImpure_elim hΔ
  cases hargs with | cons h0 hargs =>
  cases hargs with | cons h1 hargs =>
  cases hargs with | cons h2 hargs =>
  cases hargs with | cons h3 hargs =>
  cases hargs
  cases h0; cases h1 with | @arr _ xs₂ hxs =>
  cases h2; cases h3
  have hlt₂ : idx < xs₂.length := by rw [hxs.length_eq]; exact hlt
  refine ⟨hle, ?_⟩
  rw [dite_eq_left hlt₂]
  exact hP [] _ hP₁ (fun rt hrt => by rw [hret] at hrt; cases hrt; trivial)
    (fun _ h => by rw [hrl] at h; cases h) _ (hxs.getElem_rel hlt)

private theorem boxClo_arrayGetBang
    {env : Environment} {sigs : Sigs} {f : Name}
    {args₁ args₂ : List Impure.Val} {t : Impure.Trace} {P₁ P : Impure.Post}
    (hret : sigs.ret f = some tobject)
    (hrl : sigs.resultLayout f = none)
    (hargs : Impure.Vals.BoxedClos env sigs args₁ args₂)
    (hΔ : arrayGetBangImpure args₁ t P₁)
    (hP : ∀ t' r₁, P₁ t' r₁ → (∀ rt, sigs.ret f = some rt → r₁.HasTy rt) →
      (∀ rl, sigs.resultLayout f = some rl → r₁.HasResultLayout rl) →
      ∀ r₂, Impure.Val.BoxedClos env sigs r₁ r₂ → P t' r₂) :
    arrayGetBangImpure args₂ t P := by
  obtain ⟨def₁, xs₁, idx, rfl, hP₁⟩ := arrayGetBangImpure_elim hΔ
  cases hargs with | cons h0 hargs =>
  cases hargs with | cons h1 hargs =>
  cases hargs with | cons h2 hargs =>
  cases hargs with | cons h3 hargs =>
  cases hargs
  cases h0; cases h2 with | @arr _ xs₂ hxs =>
  cases h3
  simp only [arrayGetBangImpure]
  by_cases hc : idx < xs₂.length ∧ idx ≤ maxSmallNat
  · have hc₁ : idx < xs₁.length ∧ idx ≤ maxSmallNat := ⟨by rw [← hxs.length_eq]; exact hc.1, hc.2⟩
    rw [dite_eq_left hc₁] at hP₁
    rw [dite_eq_left hc]
    exact hP [] _ hP₁ (fun rt hrt => by rw [hret] at hrt; cases hrt; trivial)
      (fun _ h => by rw [hrl] at h; cases h) _ (hxs.getElem_rel hc₁.1)
  · have hc₁ : ¬ (idx < xs₁.length ∧ idx ≤ maxSmallNat) :=
      fun h => hc ⟨by rw [hxs.length_eq]; exact h.1, h.2⟩
    rw [dite_eq_right hc₁] at hP₁
    rw [dite_eq_right hc]
    exact hP [{ f := internalPanicName, args := [], result := .erased }] _ hP₁
      (fun rt hrt => by rw [hret] at hrt; cases hrt; trivial)
      (fun _ h => by rw [hrl] at h; cases h) _ h1

private theorem boxClo_arrayUget
    {env : Environment} {sigs : Sigs} {f : Name}
    {args₁ args₂ : List Impure.Val} {t : Impure.Trace} {P₁ P : Impure.Post}
    (hret : sigs.ret f = some tobject)
    (hrl : sigs.resultLayout f = none)
    (hargs : Impure.Vals.BoxedClos env sigs args₁ args₂)
    (hΔ : arrayUgetImpure args₁ t P₁)
    (hP : ∀ t' r₁, P₁ t' r₁ → (∀ rt, sigs.ret f = some rt → r₁.HasTy rt) →
      (∀ rl, sigs.resultLayout f = some rl → r₁.HasResultLayout rl) →
      ∀ r₂, Impure.Val.BoxedClos env sigs r₁ r₂ → P t' r₂) :
    arrayUgetImpure args₂ t P := by
  obtain ⟨xs₁, idx, rfl, hlt, hP₁⟩ := arrayUgetImpure_elim hΔ
  cases hargs with | cons h0 hargs =>
  cases hargs with | cons h1 hargs =>
  cases hargs with | cons h2 hargs =>
  cases hargs with | cons h3 hargs =>
  cases hargs
  cases h0; cases h1 with | @arr _ xs₂ hxs =>
  cases h2; cases h3
  have hlt₂ : idx.toNat < xs₂.length := by rw [hxs.length_eq]; exact hlt
  show if h : idx.toNat < xs₂.length then P [] xs₂[idx.toNat] else False
  simp only [hlt₂, ↓reduceDIte]
  exact hP [] _ hP₁ (fun rt hrt => by rw [hret] at hrt; cases hrt; trivial)
    (fun _ h => by rw [hrl] at h; cases h) _ (hxs.getElem_rel hlt)

theorem Impure.Env.boxCloTransport_withBuiltins_le
    {env : Environment} {sigs : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    {Δ : Impure.Env}
    (hS : BuiltinSigsAgree sigsMap)
    (hmap : ∀ f ∈ builtinNames, sigs f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {b : Builtin} (hb : b ∈ builtins) {f : Name} (hf : f ∈ b.names)
    {bs : BuiltinSpec} (hbs : b.spec? = some bs) :
    ∀ args t P,
      Impure.Env.boxCloTransport env sigs (Impure.Env.withBuiltins Δ) f args t P →
      bs.impure args t P := by
  intro args t P ⟨args₁, P₁, hargs, hΔ, hP⟩
  have hmem : f ∈ builtinNames := Builtin.mem_builtinNames hb hf
  rw [unboxedName_of_not (builtin_not_isBoxedName b hb f hf)] at hΔ hP
  rw [Impure.Env.withBuiltins_eq Δ hb hf hbs] at hΔ
  have hsig_eq := hmap f hmem
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbs
    <;> simp only [Builtin.names, List.mem_cons, List.not_mem_nil, or_false] at hf
    <;> rcases hf with rfl | rfl
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_getInternal (.inl rfl)
    exact boxClo_arrayGetNat (t := t)
      (by simp [Sigs.ret, hsig_eq, hsig, hret]) (by simp [Sigs.resultLayout, hsig_eq, hsig]) hargs hΔ hP
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_getInternal (.inr rfl)
    exact boxClo_arrayGetNat (t := t)
      (by simp [Sigs.ret, hsig_eq, hsig, hret]) (by simp [Sigs.resultLayout, hsig_eq, hsig]) hargs hΔ hP
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_getBang (.inl rfl)
    exact boxClo_arrayGetBang (t := t)
      (by simp [Sigs.ret, hsig_eq, hsig, hret]) (by simp [Sigs.resultLayout, hsig_eq, hsig]) hargs hΔ hP
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_getBang (.inr rfl)
    exact boxClo_arrayGetBang (t := t)
      (by simp [Sigs.ret, hsig_eq, hsig, hret]) (by simp [Sigs.resultLayout, hsig_eq, hsig]) hargs hΔ hP
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_uget (.inl rfl)
    exact boxClo_arrayUget (t := t)
      (by simp [Sigs.ret, hsig_eq, hsig, hret]) (by simp [Sigs.resultLayout, hsig_eq, hsig]) hargs hΔ hP
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_uget (.inr rfl)
    exact boxClo_arrayUget (t := t)
      (by simp [Sigs.ret, hsig_eq, hsig, hret]) (by simp [Sigs.resultLayout, hsig_eq, hsig]) hargs hΔ hP
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_set
    have hret' : sigs.ret ``Array.set = some object := by simp [Sigs.ret, hsig_eq, hsig, hret]
    have hrl' : sigs.resultLayout ``Array.set = none := by simp [Sigs.resultLayout, hsig_eq, hsig]
    obtain ⟨xs₁, idx, v₁, rfl, hle, hlt, hP₁⟩ := arraySetNatImpure_elim (t := t) hΔ
    cases hargs with | cons h0 hargs =>
    cases hargs with | cons h1 hargs =>
    cases hargs with | cons h2 hargs =>
    cases hargs with | cons h3 hargs =>
    cases hargs with | cons h4 hargs =>
    cases hargs
    cases h0; cases h1 with | arr hxs =>
    cases h2; cases h4
    exact ⟨hle, by rw [hxs.length_eq]; exact hlt,
      hP [] _ hP₁ (fun rt hrt => by rw [hret'] at hrt; cases hrt; trivial)
        (fun _ h => by rw [hrl'] at h; cases h) _ (.arr (hxs.set idx h3))⟩
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_uset
    have hret' : sigs.ret ``Array.uset = some object := by simp [Sigs.ret, hsig_eq, hsig, hret]
    have hrl' : sigs.resultLayout ``Array.uset = none := by simp [Sigs.resultLayout, hsig_eq, hsig]
    obtain ⟨xs₁, idx, v₁, rfl, hlt, hP₁⟩ := arrayUsetImpure_elim (t := t) hΔ
    cases hargs with | cons h0 hargs =>
    cases hargs with | cons h1 hargs =>
    cases hargs with | cons h2 hargs =>
    cases hargs with | cons h3 hargs =>
    cases hargs with | cons h4 hargs =>
    cases hargs
    cases h0; cases h1 with | arr hxs =>
    cases h2; cases h4
    exact ⟨by rw [hxs.length_eq]; exact hlt,
      hP [] _ hP₁ (fun rt hrt => by rw [hret'] at hrt; cases hrt; trivial)
        (fun _ h => by rw [hrl'] at h; cases h) _ (.arr (hxs.set idx.toNat h3))⟩
  · obtain ⟨sig, hsig, hret, -⟩ := hS.sig_ensureExclusive
    have hret' : sigs.ret ``Array.ensureExclusive = some object := by
      simp [Sigs.ret, hsig_eq, hsig, hret]
    have hrl' : sigs.resultLayout ``Array.ensureExclusive = none := by
      simp [Sigs.resultLayout, hsig_eq, hsig]
    obtain ⟨xs₁, rfl, hP₁⟩ := arrayEnsureExclusiveImpure_elim (t := t) hΔ
    cases hargs with | cons h0 hargs =>
    cases hargs with | cons h1 hargs =>
    cases hargs
    cases h0; cases h1 with | arr hxs =>
    exact hP [] _ hP₁ (fun rt hrt => by rw [hret'] at hrt; cases hrt; trivial)
      (fun _ h => by rw [hrl'] at h; cases h) _ (.arr hxs)
  · exact hΔ.elim
  · exact hΔ.elim
  · exact hΔ.elim

/-! ## Heap helpers for the Builtin Refinement Theorem -/

private theorem erased_isPossibleRef : ImpureType.erased.isPossibleRef = false := by
  simp [Lean.Expr.isPossibleRef, ImpureType.erased]

private theorem object_isPossibleRef : ImpureType.object.isPossibleRef = true := by
  simp [Lean.Expr.isPossibleRef, ImpureType.object]

private theorem usize_isPossibleRef : ImpureType.usize.isPossibleRef = false := by
  simp [Lean.Expr.isPossibleRef, ImpureType.usize]

private theorem erased_isIgnored : IsIgnoredTy ImpureType.erased := Or.inl rfl

private theorem object_not_isIgnored : ¬ IsIgnoredTy ImpureType.object := by
  simp [IsIgnoredTy, ImpureType.object, ImpureType.erased, ImpureType.void]

private theorem tobject_not_isIgnored : ¬ IsIgnoredTy ImpureType.tobject := by
  simp [IsIgnoredTy, ImpureType.tobject, ImpureType.erased, ImpureType.void]

private theorem usize_not_isIgnored : ¬ IsIgnoredTy ImpureType.usize := by
  simp [IsIgnoredTy, ImpureType.usize, ImpureType.erased, ImpureType.void]

private theorem ValRep.eq_erased {σ : Heap.State} {v : Heap.Val} (h : ValRep σ .erased v) :
    v = .erased := by
  rcases h with ⟨_, h, _⟩ | h
  · cases h
  · exact h

private theorem ValRep.arr_elim {σ : Heap.State} {xs : List Impure.Val} {v : Heap.Val}
    (h : ValRep σ (.arr xs) v) :
    ∃ a rc ys, v = .ptr a ∧ σ.heap a = some ⟨rc, .arr ys⟩ ∧ ObjsRep σ xs ys := by
  rcases h with ⟨_, h, _⟩ | ⟨ys, ⟨a, rc, rfl, ha⟩, hrep⟩
  · cases h
  · exact ⟨a, rc, ys, rfl, ha, hrep⟩

private theorem ValRep.nat_small {σ : Heap.State} {n : Nat} {v : Heap.Val}
    (h : ValRep σ (.nat n) v) (hle : n ≤ maxSmallNat) :
    v = .box n := by
  rcases h with ⟨_, h, _⟩ | h
  · cases h
  · simp [ObjRep, hle] at h; exact h

private theorem ValRep.nat_large {σ : Heap.State} {n : Nat} {v : Heap.Val}
    (h : ValRep σ (.nat n) v) (hgt : ¬ n ≤ maxSmallNat) :
    ∃ a rc, v = .ptr a ∧ σ.heap a = some ⟨rc, .bignum n⟩ := by
  rcases h with ⟨_, h, _⟩ | h
  · cases h
  · simp only [ObjRep, hgt, ↓reduceIte] at h
    obtain ⟨a, rc, rfl, ha⟩ := h
    exact ⟨a, rc, rfl, ha⟩

private theorem ValRep.usize_unboxed {σ : Heap.State} {idx : USizeVal} {v : Heap.Val}
    (h : ValRep σ (.scalar ⟨.usize, idx⟩) v) (hk : v.HasTy ImpureType.usize) :
    v = .scalar ⟨.usize, idx⟩ := by
  rcases h with ⟨sv, h1, rfl⟩ | h
  · cases h1; rfl
  · have hobj : v.isObj = true := by
      cases v with
      | scalar _ => exact h.not_scalar.elim
      | box _ => rfl
      | ptr _ => rfl
    have := hk.kindOk.1 hobj
    simp [IsObjTy, ImpureType.usize, ImpureType.object, ImpureType.tobject,
      ImpureType.tagged, ImpureType.erased, ImpureType.void] at this

private theorem ObjsRep.set {σ : Heap.State} :
    ∀ {xs : List Impure.Val} {ys : List Heap.Val} (i : Nat) {p : Impure.Val} {v : Heap.Val},
      ObjsRep σ xs ys → ObjRep σ p v → ObjsRep σ (xs.set i p) (ys.set i v)
  | [], [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, 0, _, _, h, hp => ⟨hp, h.2⟩
  | _ :: _, _ :: _, i + 1, _, _, h, hp => ⟨h.1, ObjsRep.set i h.2 hp⟩
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim

private theorem ObjsRep.frame_fresh {σ : Heap.State} {a : Addr} {o : Heap.Obj}
    (ha : σ.heap a = none) {xs : List Impure.Val} {ys : List Heap.Val} (h : ObjsRep σ xs ys) :
    ObjsRep (σ.set a o) xs ys :=
  ObjsRep.frame xs ys h fun _ _ b ob _ hb => by
    have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb
    exact ⟨ob, by simp [hba, hb], rfl⟩

/--
Any path reaching `a` either starts at `a` or has a first incoming edge into `a` from some `b ≠ a`.
-/
private theorem Heap.State.Reaches.first_hit {σ : Heap.State} {v : Heap.Val} {a : Addr}
    (hr : σ.Reaches v a) :
    v = .ptr a ∨
    ∃ b o, b ≠ a ∧ σ.Reaches v b ∧ σ.heap b = some o ∧ Heap.Val.ptr a ∈ o.data.children := by
  induction hr with
  | refl _ => exact .inl rfl
  | @child x ox w a' hx hw hr' ih =>
    by_cases hxa : x = a'
    · exact .inl (by simp [hxa])
    · rcases ih with rfl | ⟨b, o, hba, hwb, hb, hc⟩
      · exact .inr ⟨x, ox, hxa, .refl hx, hx, hw⟩
      · exact .inr ⟨b, o, hba, .child hx hw hwb, hb, hc⟩

/--
Under `HeapOk sigs σ H`, a protected object with reference count `1` cannot contain a self-pointer:
it is already kept alive by either a handle in `H` or a distinct live object `b ≠ a`, so a
self-pointer would force its reference count to be at least `2`.
-/
private theorem HeapOk.not_self_of_prot_rc_one
    {S : Sigs} {σ : Heap.State} {H : List Addr} {a : Addr} {d : Heap.ObjData}
    (hok : HeapOk S σ H)
    (ha : σ.heap a = some ⟨1, d⟩)
    (hprot : σ.Prot H a) :
    Heap.Val.ptr a ∉ d.children := by
  intro hmem
  have hlive : σ.LiveFrom H a := hprot.resolve_left fun hp => by
    have := hp.rc ha; simp at this
  obtain ⟨r, hrH, hreach⟩ := hlive
  obtain ⟨D, hD, hc⟩ := hok.counts
  have hbound : σ.liveRefs H D a + H.count a ≤ 1 := hc a ⟨1, d⟩ ha Nat.one_pos
  have haD : a ∈ D := (hD.2 a).2 (by simp [ha])
  have hterm_a : 1 ≤ σ.liveTerm H a a := by
    rw [Heap.State.liveTerm_of_live ha Nat.one_pos ⟨r, hrH, hreach⟩ a]
    exact List.count_pos_iff.2 (Heap.Val.mem_flatMap_addrs.2 hmem)
  rw [Heap.State.liveRefs_erase haD a] at hbound
  rcases hreach.first_hit with hEq | ⟨b, o, hba, hrb, hb, hchild⟩
  · cases hEq
    have : 1 ≤ H.count a := List.count_pos_iff.2 hrH
    omega
  · by_cases hrc : o.rc = 0
    · obtain ⟨d', hd'⟩ := hok.persistent b o a hb hrc hchild
      simp [ha] at hd'
    · have hbD : b ∈ D := (hD.2 b).2 (by simp [hb])
      have hbDerase : b ∈ D.erase a := hD.1.mem_erase_iff.2 ⟨hba, hbD⟩
      have hterm_b : 1 ≤ σ.liveTerm H a b := by
        rw [Heap.State.liveTerm_of_live hb (Nat.pos_of_ne_zero hrc) ⟨r, hrH, hrb⟩ a]
        exact List.count_pos_iff.2 (Heap.Val.mem_flatMap_addrs.2 hchild)
      have hle := Heap.State.liveTerm_le_liveRefs (σ := σ) (H := H) hbDerase a
      omega

/--
Incrementing a single protected object value `v` by 1 (`inc? v 1 true false`) succeeds and preserves
`HeapOk`, `Preserve`, `FootOk`, and footprint/persistence of `v`.
-/
private theorem inc_one_spec
    {sigs : Sigs} {σ : Heap.State} {E : List Addr} {R : List Heap.Val} {v : Heap.Val}
    (hok : HeapOk sigs σ E)
    (hv : v.isObj = true)
    (hprot : ∀ b, v = .ptr b → σ.Prot E b)
    (hfp : ∀ b, v = .ptr b → Footprint σ R b ∨ σ.Persistent b) :
    ∃ σ₁, σ.inc? v 1 true false = some σ₁ ∧
      HeapOk sigs σ₁ (E ++ v.addrs) ∧
      Preserve σ σ₁ E ∧
      FootOk σ σ₁ R ∧
      (∀ b, v = .ptr b → Footprint σ R b ∨ σ₁.Persistent b) := by
  cases v with
  | scalar _ => simp [Heap.Val.isObj] at hv
  | box n =>
    exact ⟨σ, rfl, by simpa [Heap.Val.addrs] using hok, .refl _ _, .refl _ _,
      fun _ h => by cases h⟩
  | ptr b =>
    have hpb := hprot b rfl
    obtain ⟨⟨rc, d⟩, hb⟩ := Option.isSome_iff_exists.1 hpb.isSome
    cases rc with
    | zero =>
      exact ⟨σ, by simp [Heap.State.inc?, hb], hok.add_persistent hb, .refl _ _, .refl _ _,
        fun x hx => by cases hx; exact .inr ⟨d, hb⟩⟩
    | succ rc =>
      have hlb : σ.LiveFrom E b := hpb.resolve_left fun hp => by
        have := hp.rc hb; simp at this
      have hok₁ : HeapOk sigs (σ.set b ⟨rc + 1 + 1, d⟩) (E ++ [b]) := by
        simpa [List.replicate_one] using hok.inc hb hlb (n := 1)
      have hpres₁ : Preserve σ (σ.set b ⟨rc + 1 + 1, d⟩) E := Preserve.inc hb
      have hchg : σ.Changes (σ.set b ⟨rc + 1 + 1, d⟩) (· = b) :=
        Heap.State.Changes.set hb (by simp) fun _ h => h
      have hfoot₁ : FootOk σ (σ.set b ⟨rc + 1 + 1, d⟩) R :=
        (FootOk.refl σ R).changes (fun x hx => by subst hx; exact hfp x rfl) hchg
      refine ⟨σ.set b ⟨rc + 1 + 1, d⟩, by simp [Heap.State.inc?, hb], hok₁, hpres₁, hfoot₁, ?_⟩
      intro x hx; cases hx
      exact (hfp b rfl).imp id fun ⟨d', hd'⟩ => ⟨d', hpres₁.2.1 b d' hd'⟩

/--
Array element reachability and protection from a protected array object.
-/
private theorem array_elem_facts
    {sigs : Sigs} {σ : Heap.State} {E : List Addr} {R : List Heap.Val}
    {a : Addr} {rc : Nat} {ys : List Heap.Val} {v : Heap.Val}
    (hok : HeapOk sigs σ E)
    (ha : σ.heap a = some ⟨rc, .arr ys⟩)
    (hprot : σ.Prot E a)
    (haR : Heap.Val.ptr a ∈ R)
    (hv : v ∈ ys) :
    v.isObj = true ∧
    (∀ b, v = .ptr b → σ.Reaches (.ptr a) b) ∧
    (∀ b, v = .ptr b → σ.Prot E b) ∧
    (∀ b, v = .ptr b → Footprint σ R b ∨ σ.Persistent b) := by
  have hl : σ.LiveFrom E a ∨ (⟨rc, .arr ys⟩ : Heap.Obj).rc = 0 :=
    match hprot with
    | .inl hp => .inr (hp.rc ha)
    | .inr h => .inl h
  obtain ⟨hobj, hsome⟩ := hok.children a ⟨rc, .arr ys⟩ v ha hl hv
  have hreach : ∀ b, v = .ptr b → σ.Reaches (.ptr a) b := by
    intro b hb
    obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 (hsome b hb)
    exact .child ha (hb ▸ hv) (.refl hob)
  refine ⟨hobj, hreach, fun b hb => hprot.reaches hok (hreach b hb),
    fun b hb => .inl (.inl ⟨.ptr a, haR, hreach b hb⟩)⟩

/--
Refinement of `Heap.EnsureExclusiveArray`: given an owned array handle `a` with `HeapOk sigs σ (H ++ [a])`,
executes `EnsureExclusiveArray` and provides an exclusive array handle `a'` with all invariants preserved.
-/
private theorem ensureExclusive_spec
    {sigs : Sigs} {σ : Heap.State} {H : List Addr} {R : List Heap.Val}
    {a : Addr} {rc : Nat} {xs : List Impure.Val} {ys : List Heap.Val}
    {K : Addr → List Heap.Val → Heap.State → Prop}
    (hok : HeapOk sigs σ (H ++ [a]))
    (ha : σ.heap a = some ⟨rc, .arr ys⟩)
    (hrep : ObjsRep σ xs ys)
    (hfp : Footprint σ R a)
    (hK : ∀ a' σ',
      σ'.heap a' = some ⟨1, .arr ys⟩ →
      HeapOk sigs σ' (H ++ [a']) →
      Preserve σ σ' H →
      FootOk σ σ' R →
      ObjsRep σ' xs ys →
      Footprint σ R a' →
      K a' ys σ') :
    Heap.EnsureExclusiveArray a σ K := by
  have hla : σ.LiveFrom (H ++ [a]) a := .of_mem (by simp) ha
  have hnot_self : rc = 1 → Heap.Val.ptr a ∉ ys := by
    intro hrc hmem
    subst hrc
    exact (hok.unique (by simp) ha).2 a ⟨1, .arr ys⟩ (.ptr a) ha Nat.one_pos hla hmem rfl
  have hall : ys.all (·.isObj) = true :=
    List.all_eq_true.2 fun y hy => (hok.children a ⟨rc, .arr ys⟩ y ha (.inl hla) hy).1
  simp only [Heap.EnsureExclusiveArray, ha, Option.Holds_bind, Option.some.injEq, exists_eq_left']
  split
  · next hrc =>
    subst hrc
    simp only [Option.Holds_some]
    exact ⟨hnot_self rfl, hK a σ ha hok (.refl _ _) (.refl _ _) hrep hfp⟩
  · next hrc =>
    have hy_reach : ∀ y ∈ ys, ∀ b, y = .ptr b → σ.Reaches (.ptr a) b := by
      intro y hy b hb
      obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 ((hok.children a _ y ha (.inl hla) hy).2 b hb)
      exact .child ha (hb ▸ hy) (.refl hob)
    have hy_fp : ∀ y ∈ ys, ∀ b, y = .ptr b → Footprint σ R b ∨ σ.Persistent b := by
      intro y hy b hb
      rcases hfp with ⟨v, hv, hr⟩ | hn
      · exact .inl (.inl ⟨v, hv, hr.trans (hy_reach y hy b hb)⟩)
      · simp [hn] at ha
    have hys_prot : ∀ y ∈ ys, y.isObj ∧ ∀ b, y = .ptr b → σ.Prot (H ++ [a]) b := by
      intro y hy
      exact ⟨(hok.children a _ y ha (.inl hla) hy).1,
        fun b hb => .inr ⟨a, by simp, hy_reach y hy b hb⟩⟩
    obtain ⟨σ₁, hinc, hok₁, hpres₁, -⟩ := hok.incAll hys_prot
    have hfoot₁ : FootOk σ σ₁ R := (FootOk.refl σ R).incAll hy_fp hinc
    have hrep₁ : ObjsRep σ₁ xs ys :=
      ObjsRep.frame xs ys hrep fun _ _ b ob _ hb => (Heap.State.incAll?_changes hinc).2 b ob hb
    simp only [hinc, Option.Holds_bind, Option.some.injEq, exists_eq_left', Option.Holds_some]
    refine ⟨hok₁.exists_free, fun a' ha' => ?_⟩
    simp only [Option.Holds_some]
    let σ₂ := σ₁.set a' ⟨1, .arr ys⟩
    have hok₂ : HeapOk sigs σ₂ ((H ++ [a]) ++ [a']) :=
      hok₁.alloc (d := .arr ys) (fun y hy => List.all_eq_true.1 hall y hy) ha' trivial
    have hok₂' : HeapOk sigs σ₂ ((H ++ [a']) ++ [a]) :=
      hok₂.perm (by
        simp only [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm)
    have hfp_a' : Footprint σ R a' := hfoot₁.fresh ha'
    have hfoot₂ : FootOk σ σ₂ R :=
      hfoot₁.of_set (o := ⟨1, .arr ys⟩) hfp_a' fun b hb =>
        (hy_fp (.ptr b) hb b rfl).imp id fun ⟨d, hd⟩ => ⟨d, hpres₁.2.1 b d hd⟩
    have hrep₂ : ObjsRep σ₂ xs ys := ObjsRep.frame_fresh ha' hrep₁
    obtain ⟨σ₃, hdec⟩ := DecRef.exists hok₂'
    obtain ⟨hok₃, hpres₃, hrc₃⟩ := DecRef.spec hok₂' hdec
    have ha'₃ : σ₃.heap a' = some ⟨1, .arr ys⟩ := hrc₃ a' (.arr ys) (by simp) (by simp [σ₂])
    have hfoot₃ : FootOk σ σ₃ R := hfoot₂.decRef hok₂' (.inl hfp) hdec
    have hpres' : Preserve σ σ₃ H :=
      ((hpres₁.mono fun _ h => List.mem_append_left _ h).trans (Preserve.alloc ha')).trans
        (hpres₃.mono fun _ h => List.mem_append_left _ h)
    have hrep₃ : ObjsRep σ₃ xs ys := by
      refine ObjsRep.frame xs ys hrep₂ fun y hy => ?_
      cases y with
      | ptr b =>
        have ha'₂ : σ₂.heap a' = some ⟨1, .arr ys⟩ := by simp [σ₂]
        have hba : σ₂.Reaches (.ptr a') b := by
          have hla' : σ₂.LiveFrom ((H ++ [a']) ++ [a]) a' :=
            .of_mem (List.mem_append_left _ (by simp)) ha'₂
          obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1
            ((hok₂'.children a' _ (.ptr b) ha'₂ (.inl hla') hy).2 b rfl)
          exact .child ha'₂ hy (.refl hob)
        obtain ⟨r, hr, hreach⟩ := Heap.State.LiveFrom.of_mem (H := H ++ [a']) (by simp) ha'₂
        exact Preserve.keeps hok₂'.of_append hpres₃ (.inr ⟨r, hr, hreach.trans hba⟩)
      | _ => exact Heap.State.Keeps.of_not_ptr (by simp)
    exact ⟨σ₃, hdec, hK a' σ₃ ha'₃ hok₃ hpres' hfoot₃ hrep₃ hfp_a'⟩

/--
Overwriting slot `idx` of an exclusive array `a` with an owned value `v` preserves `HeapOk` while
handing over the reference to the overwritten element `ys[idx]`.
-/
private theorem HeapOk.set_arr_slot
    {S : Sigs} {σ : Heap.State} {E : List Addr} {a : Addr} {ys : List Heap.Val}
    {idx : Nat} {v : Heap.Val}
    (hok : HeapOk S σ (E ++ [a] ++ v.addrs))
    (ha : σ.heap a = some ⟨1, .arr ys⟩)
    (hi : idx < ys.length)
    (hv : v.isObj = true) :
    HeapOk S (σ.set a ⟨1, .arr (ys.set idx v)⟩) (E ++ [a] ++ ys[idx].addrs) := by
  have hla : σ.LiveFrom (E ++ [a] ++ v.addrs) a :=
    .of_mem (List.mem_append_left _ (by simp)) ha
  have hold := hok.children a ⟨1, .arr ys⟩ ys[idx] ha (.inl hla) (List.getElem_mem hi)
  refine hok.set ha Nat.one_pos Nat.one_pos hla
    (fun x ⟨r, hr, hx⟩ => ?_)
    (fun b => ?_)
    (fun w hw => ?_)
    (fun b hb => ?_)
    trivial
  · rcases hx.of_set with rfl | hx' | ⟨w, hw, hx'⟩
    · exact hla
    · rcases List.mem_append.1 hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, hx'⟩
      · have hysr : ys[idx] = .ptr r := by
          cases h : ys[idx] <;> simp_all [Heap.Val.addrs]
        exact ⟨a, List.mem_append_left _ (by simp), .child ha (hysr ▸ List.getElem_mem hi) hx'⟩
    · rcases List.mem_or_eq_of_mem_set hw with hw | rfl
      · exact ⟨a, List.mem_append_left _ (by simp), .child ha hw hx'⟩
      · obtain ⟨b, hvb⟩ := hx'.isPtr
        exact ⟨b, List.mem_append_right _ (by simp [hvb, Heap.Val.addrs]), hvb ▸ hx'⟩
  · simp only [Heap.ObjData.children, Heap.Val.count_flatMap_addrs, List.countP_set hi,
      List.count_append]
    have hle := List.boole_getElem_le_countP (p := (·.isPtrTo b)) hi
    cases h1 : ys[idx] <;> cases h2 : v
      <;> simp_all [Heap.Val.addrs, Heap.Val.isPtrTo, List.count_singleton]
      <;> omega
  · rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact hok.children a ⟨1, .arr ys⟩ w ha (.inl hla) hw
    · exact ⟨hv, fun b hb => hok.handles b (List.mem_append_right _ (by simp [hb, Heap.Val.addrs]))⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact hok.handles b (List.mem_append_left _ hb)
    · cases h : ys[idx] <;> simp [h, Heap.Val.addrs] at hb
      subst hb
      exact hold.2 _ h

/--
No object reachable from a child of an exclusive object `a`, nor from an owned value `v` disjoint
from `a`, can reach `a` itself.
-/
private theorem HeapOk.not_reaches_excl_child
    {S : Sigs} {σ : Heap.State} {H : List Addr} {a : Addr} {d : Heap.ObjData} {w : Heap.Val}
    (hok : HeapOk S σ (H ++ [a]))
    (ha : σ.heap a = some ⟨1, d⟩)
    (hw : w ∈ d.children) :
    ¬ σ.Reaches w a := by
  intro hr
  have hu := hok.unique (by simp) ha
  have hla : σ.LiveFrom (H ++ [a]) a := .of_mem (by simp) ha
  rcases hr.last' with rfl | ⟨b, o, hrb, hb, hc⟩
  · exact hu.2 a ⟨1, d⟩ (.ptr a) ha Nat.one_pos hla hw rfl
  · by_cases hrc : o.rc = 0
    · obtain ⟨d', hd'⟩ := hok.persistent b o a hb hrc hc; simp [ha] at hd'
    · exact hu.2 b o (.ptr a) hb (Nat.pos_of_ne_zero hrc)
        ⟨a, by simp, .child ha hw hrb⟩ hc rfl

private theorem HeapOk.not_reaches_excl_other
    {S : Sigs} {σ : Heap.State} {H : List Addr} {a : Addr} {d : Heap.ObjData} {v : Heap.Val}
    (hok : HeapOk S σ (H ++ [a]))
    (ha : σ.heap a = some ⟨1, d⟩)
    (hv : ∀ b, v = .ptr b → b ∈ H) :
    ¬ σ.Reaches v a := by
  intro hr
  have hu := hok.unique (by simp) ha
  have haH := hok.not_mem ha
  rcases hr.last' with rfl | ⟨b, o, hrb, hb, hc⟩
  · exact haH (hv a rfl)
  · obtain ⟨x, rfl⟩ := hrb.isPtr
    by_cases hrc : o.rc = 0
    · obtain ⟨d', hd'⟩ := hok.persistent b o a hb hrc hc; simp [ha] at hd'
    · exact hu.2 b o (.ptr a) hb (Nat.pos_of_ne_zero hrc)
        ⟨x, List.mem_append_left _ (hv x rfl), hrb⟩ hc rfl

private theorem Heap.State.Keeps.of_set_not_reaches
    {σ : Heap.State} {a : Addr} {o : Heap.Obj} {v : Heap.Val} (h : ¬ σ.Reaches v a) :
    σ.Keeps (σ.set a o) v := fun b ob hrb hb => by
  have hba : b ≠ a := by rintro rfl; exact h hrb
  exact ⟨ob, by simp [hba, hb], rfl⟩

/--
Shared refinement proof for `Array.set` and `Array.uset`.
-/
private theorem arraySet_refines
    {sigs : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
    {f : Name} {sig : Signature .impure} {args : List Heap.Val} {E : List Addr}
    {Qp : Impure.Trace → Impure.Val → Prop} {σ : Heap.State} {Q : Heap.Post}
    {a : Addr} {rc idx : Nat} {xs : List Impure.Val} {ys : List Heap.Val} {pv : Impure.Val} {v : Heap.Val}
    (hsig : sigs f = some ⟨sig, none⟩)
    (hret : sig.type = object)
    (hbd : borrowedDerived f = none)
    (hne : args ≠ [])
    (haR : Heap.Val.ptr a ∈ sigs.relevantArgs f args)
    (hvR : v ∈ sigs.relevantArgs f args)
    (hok : HeapOk sigs σ (E ++ ([a] ++ v.addrs)))
    (hg : GlobalsOk σ sigs consts G Init)
    (ha : σ.heap a = some ⟨rc, .arr ys⟩)
    (hxs : ObjsRep σ xs ys)
    (hidx : idx < xs.length)
    (hv_obj : v.isObj = true)
    (hv_rep : ObjRep σ pv v)
    (hQp : Qp [] (.arr (xs.set idx pv)))
    (hQ : ∀ t' r σ', ResultOk sigs consts G Init f args E (Qp t') σ r σ' → Q t' r σ') :
    Heap.ArraySet a idx v σ Q := by
  let R := sigs.relevantArgs f args
  have hok_perm : HeapOk sigs σ ((E ++ v.addrs) ++ [a]) :=
    hok.perm (by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm)
  have hok_E : HeapOk sigs σ E := hok.of_append
  have hfp_a : Footprint σ R a := .inl ⟨.ptr a, haR, .refl ha⟩
  have hfp_v : ∀ b, v = .ptr b → Footprint σ R b := fun b hb => by
    have hsome := hok.handles b (List.mem_append_right _ (by simp [hb, Heap.Val.addrs]))
    obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 hsome
    exact .inl ⟨v, hvR, hb ▸ .refl hob⟩
  have hla : σ.LiveFrom (E ++ ([a] ++ v.addrs)) a :=
    .of_mem (List.mem_append_right _ (by simp)) ha
  have hys_fp : ∀ w ∈ ys, ∀ b, w = .ptr b → Footprint σ R b := fun w hw b hb => by
    obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 ((hok.children a _ w ha (.inl hla) hw).2 b hb)
    exact .inl ⟨.ptr a, haR, .child ha (hb ▸ hw) (.refl hob)⟩
  refine ensureExclusive_spec hok_perm ha hxs hfp_a fun a' σ₁ ha' hok₁ hpres₁ hfoot₁ hxs₁ hfp₁ => ?_
  have hi_ys : idx < ys.length := by rw [← hxs.length]; exact hidx
  have hv_rep₁ : ObjRep σ₁ pv v := by
    have hval := ValRep.preserve hok_perm.of_append (.inr hv_rep)
      (fun b hb => .of_mem (List.mem_append_right _ (by simp [hb, Heap.Val.addrs]))
        (hok_perm.of_append.handles b (List.mem_append_right _ (by simp [hb, Heap.Val.addrs]))))
      hpres₁
    exact hval.objRep hv_obj
  have hok₁_ea : HeapOk sigs σ₁ (E ++ [a'] ++ v.addrs) :=
    hok₁.perm (by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm)
  let old := ys[idx]
  let σ₂ := σ₁.set a' ⟨1, .arr (ys.set idx v)⟩
  have hok₂ : HeapOk sigs σ₂ (E ++ [a'] ++ old.addrs) :=
    hok₁_ea.set_arr_slot ha' hi_ys hv_obj
  have hpres₂ : Preserve σ₁ σ₂ E :=
    Preserve.set ha' Nat.one_pos fun hp => absurd hp (hok₁_ea.of_append.not_prot ha')
  have hfoot₂ : FootOk σ σ₂ R := by
    refine hfoot₁.of_set (o := ⟨1, .arr (ys.set idx v)⟩) hfp₁ fun b hb => ?_
    rcases List.mem_or_eq_of_mem_set hb with hb | hb
    · exact .inl (hys_fp (.ptr b) hb b rfl)
    · exact .inl (hfp_v b hb.symm)
  have hxs₂ : ObjsRep σ₂ xs ys :=
    ObjsRep.frame xs ys hxs₁ fun w hw =>
      Heap.State.Keeps.of_set_not_reaches (hok₁.not_reaches_excl_child ha' hw)
  have hv_rep₂ : ObjRep σ₂ pv v :=
    ObjRep.frame pv v hv_rep₁
      (Heap.State.Keeps.of_set_not_reaches
        (hok₁.not_reaches_excl_other ha' fun b hb =>
          List.mem_append_right _ (by simp [hb, Heap.Val.addrs])))
  have hset_rep₂ : ObjsRep σ₂ (xs.set idx pv) (ys.set idx v) :=
    ObjsRep.set idx hxs₂ hv_rep₂
  have hold_obj : old.isObj = true := by
    have hla' : σ₁.LiveFrom ((E ++ v.addrs) ++ [a']) a' := .of_mem (by simp) ha'
    exact (hok₁.children a' _ old ha' (.inl hla') (List.getElem_mem hi_ys)).1
  have hok₂' : HeapOk sigs σ₂ ((E ++ [a']) ++ [old].flatMap Heap.Val.addrs) := by
    simpa [List.flatMap_singleton] using hok₂
  obtain ⟨σ₃, hdec⟩ := DecAll.exists hok₂' (by simp [hold_obj])
  obtain ⟨hok₃, hpres₃, -⟩ := DecAll.spec hok₂' hdec
  have hpres_tot : Preserve σ σ₃ E :=
    ((hpres₁.mono fun _ h => List.mem_append_left _ h).trans hpres₂).trans
      (hpres₃.mono fun _ h => List.mem_append_left _ h)
  have hfoot₃ : FootOk σ σ₃ R := by
    refine hfoot₂.changes (fun b hb => ?_) (DecAll.changes hdec)
    obtain ⟨w, hw, hrb⟩ := hb
    simp only [List.mem_singleton] at hw; subst hw
    obtain ⟨c, hrc⟩ := hrb.isPtr
    have hfc : Footprint σ R c := hys_fp old (List.getElem_mem hi_ys) c hrc
    exact hfoot₂.reaches hok₂ (.inl hfc) (hrc ▸ hrb)
  have hrep_arr₂ : ValRep σ₂ (.arr (xs.set idx pv)) (.ptr a') :=
    .inr ⟨ys.set idx v, ⟨a', 1, rfl, by simp [σ₂]⟩, hset_rep₂⟩
  have hrep_arr₃ : ValRep σ₃ (.arr (xs.set idx pv)) (.ptr a') :=
    ValRep.preserve hok₂.of_append hrep_arr₂
      (fun x hx => by cases hx; exact .of_mem (by simp) (by simp [σ₂]))
      hpres₃
  simp only [Option.Holds_bind, List.getElem?_eq_getElem hi_ys, Option.some.injEq,
    exists_eq_left', Option.Holds_some]
  refine ⟨σ₃, hdec, hQ [] (.single (.ptr a')) σ₃ ?_⟩
  refine ⟨hpres_tot, hfoot₃, GlobalsOk.preserve hok_E hg hpres_tot,
    ⟨sig, none⟩, .arr (xs.set idx pv), hsig,
    ⟨.ptr a', rfl, by rw [hret]; exact ⟨a', rfl⟩⟩, hQp,
    (by rw [hret]; trivial), (fun _ h => nomatch h), hrep_arr₃,
    (fun x hx => by simp [Heap.RetVal.addrs, Heap.Val.addrs] at hx; subst hx; exact .inl hfp₁), ?_⟩
  rw [hbd]
  exact ⟨hok₃, fun h => (hne h).elim⟩

/-! ## The Builtin Refinement Theorem -/

private theorem params_eq_of_map2 {ps : List (Param .impure)} {b0 b1 : Bool} {t0 t1 : Expr}
    (h : ps.map (fun p => (p.borrow, p.type)) = [(b0, t0), (b1, t1)]) :
    ∃ p0 p1, ps = [p0, p1] ∧
      p0.borrow = b0 ∧ p0.type = t0 ∧ p1.borrow = b1 ∧ p1.type = t1 := by
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at h
  exact ⟨p0, p1, rfl, h.1.1, h.1.2, h.2.1, h.2.2⟩

private theorem params_eq_of_map4 {ps : List (Param .impure)}
    {b0 b1 b2 b3 : Bool} {t0 t1 t2 t3 : Expr}
    (h : ps.map (fun p => (p.borrow, p.type)) = [(b0, t0), (b1, t1), (b2, t2), (b3, t3)]) :
    ∃ p0 p1 p2 p3, ps = [p0, p1, p2, p3] ∧
      p0.borrow = b0 ∧ p0.type = t0 ∧ p1.borrow = b1 ∧ p1.type = t1 ∧
      p2.borrow = b2 ∧ p2.type = t2 ∧ p3.borrow = b3 ∧ p3.type = t3 := by
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨p0, p1, p2, p3, rfl, h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2.1, h.2.2.2.2⟩

private theorem params_eq_of_map5 {ps : List (Param .impure)}
    {b0 b1 b2 b3 b4 : Bool} {t0 t1 t2 t3 t4 : Expr}
    (h : ps.map (fun p => (p.borrow, p.type)) = [(b0, t0), (b1, t1), (b2, t2), (b3, t3), (b4, t4)]) :
    ∃ p0 p1 p2 p3 p4, ps = [p0, p1, p2, p3, p4] ∧
      p0.borrow = b0 ∧ p0.type = t0 ∧ p1.borrow = b1 ∧ p1.type = t1 ∧
      p2.borrow = b2 ∧ p2.type = t2 ∧ p3.borrow = b3 ∧ p3.type = t3 ∧
      p4.borrow = b4 ∧ p4.type = t4 := by
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨p0, p1, p2, p3, p4, rfl, h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2,
    h.2.2.2.1.1, h.2.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem ArgsOk.elim2 {σ : Heap.State} {E : List Addr}
    {p0 p1 : Param .impure} {pv0 pv1 : Impure.Val} {vs : List Heap.Val}
    (h : ArgsOk σ E [p0, p1] [pv0, pv1] vs) :
    ∃ v0 v1, vs = [v0, v1] ∧
      ValRep σ pv0 v0 ∧ v0.HasTy p0.type ∧
        (p0.borrow = true → p0.type.isPossibleRef = true → ∀ a, v0 = .ptr a → σ.Prot E a) ∧
      ValRep σ pv1 v1 ∧ v1.HasTy p1.type ∧
        (p1.borrow = true → p1.type.isPossibleRef = true → ∀ a, v1 = .ptr a → σ.Prot E a) := by
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> simp [ArgsOk] at h
  exact ⟨v0, v1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem ArgsOk.elim4 {σ : Heap.State} {E : List Addr}
    {p0 p1 p2 p3 : Param .impure} {pv0 pv1 pv2 pv3 : Impure.Val} {vs : List Heap.Val}
    (h : ArgsOk σ E [p0, p1, p2, p3] [pv0, pv1, pv2, pv3] vs) :
    ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] ∧
      ValRep σ pv0 v0 ∧ v0.HasTy p0.type ∧
        (p0.borrow = true → p0.type.isPossibleRef = true → ∀ a, v0 = .ptr a → σ.Prot E a) ∧
      ValRep σ pv1 v1 ∧ v1.HasTy p1.type ∧
        (p1.borrow = true → p1.type.isPossibleRef = true → ∀ a, v1 = .ptr a → σ.Prot E a) ∧
      ValRep σ pv2 v2 ∧ v2.HasTy p2.type ∧
        (p2.borrow = true → p2.type.isPossibleRef = true → ∀ a, v2 = .ptr a → σ.Prot E a) ∧
      ValRep σ pv3 v3 ∧ v3.HasTy p3.type ∧
        (p3.borrow = true → p3.type.isPossibleRef = true → ∀ a, v3 = .ptr a → σ.Prot E a) := by
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp [ArgsOk] at h
  exact ⟨v0, v1, v2, v3, rfl,
    h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem ArgsOk.elim5 {σ : Heap.State} {E : List Addr}
    {p0 p1 p2 p3 p4 : Param .impure} {pv0 pv1 pv2 pv3 pv4 : Impure.Val} {vs : List Heap.Val}
    (h : ArgsOk σ E [p0, p1, p2, p3, p4] [pv0, pv1, pv2, pv3, pv4] vs) :
    ∃ v0 v1 v2 v3 v4, vs = [v0, v1, v2, v3, v4] ∧
      ValRep σ pv0 v0 ∧ v0.HasTy p0.type ∧
        (p0.borrow = true → p0.type.isPossibleRef = true → ∀ a, v0 = .ptr a → σ.Prot E a) ∧
      ValRep σ pv1 v1 ∧ v1.HasTy p1.type ∧
        (p1.borrow = true → p1.type.isPossibleRef = true → ∀ a, v1 = .ptr a → σ.Prot E a) ∧
      ValRep σ pv2 v2 ∧ v2.HasTy p2.type ∧
        (p2.borrow = true → p2.type.isPossibleRef = true → ∀ a, v2 = .ptr a → σ.Prot E a) ∧
      ValRep σ pv3 v3 ∧ v3.HasTy p3.type ∧
        (p3.borrow = true → p3.type.isPossibleRef = true → ∀ a, v3 = .ptr a → σ.Prot E a) ∧
      ValRep σ pv4 v4 ∧ v4.HasTy p4.type ∧
        (p4.borrow = true → p4.type.isPossibleRef = true → ∀ a, v4 = .ptr a → σ.Prot E a) := by
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> simp [ArgsOk] at h
  exact ⟨v0, v1, v2, v3, v4, rfl,
    h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/--
**The Builtin Refinement Theorem**: if the Impure-level contract environment `Δp` is at most
`bs.impure` at builtin name `f`, then its Heap-level lifting `Heap.ofImpure` refines `hspec`.
-/
theorem Builtin.refines
    {sigs : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
    {Δp : Impure.Env} {Δh : Heap.Env} {b : Builtin} {f : Name}
    {bs : BuiltinSpec} {hspec : Heap.Spec}
    (hS : BuiltinSigsAgree sigsMap)
    (hmap : ∀ g ∈ builtinNames, sigs g = (sigsMap[g]?).map fun signature => ⟨signature, none⟩)
    (hb : b ∈ builtins) (hf : f ∈ b.names) (hbs : b.spec? = some bs)
    (hhs : b.heapSpec? Δh f = some hspec)
    (hΔp : ∀ args t P, Δp f args t P → bs.impure args t P) :
    ∀ args t σ Q,
      Heap.ofImpure sigs consts G Init Δp f args t σ Q →
      hspec args t σ Q := by
  intro args t σ Q ⟨_, ps, pargs, Qp, E, hps, hΔ, _, hargs, hok, hg, hQ⟩
  have hispec := hΔp pargs t Qp hΔ
  have hmem : f ∈ builtinNames := Builtin.mem_builtinNames hb hf
  have hsig_eq := hmap f hmem
  have hmem_addrs : ∀ {v : Heap.Val} {x : Addr}, x ∈ (Heap.RetVal.single v).addrs → v = .ptr x := by
    intro v x hx
    cases v with
    | ptr b => simp [Heap.RetVal.addrs, Heap.Val.addrs] at hx; subst hx; rfl
    | _ => simp [Heap.RetVal.addrs, Heap.Val.addrs] at hx
  simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> cases hbs
    <;> simp only [Builtin.names, List.mem_cons, List.not_mem_nil, or_false] at hf
    <;> rcases hf with rfl | rfl
    <;> simp only [Builtin.heapSpec?, Option.map_some, Option.bind_some] at hhs
    <;> (split at hhs <;> first
         | (rename_i hne; rw [beq_iff_eq] at hne; simp at hne; done)
         | (simp only [Option.some.injEq] at hhs; subst hhs)
         | (simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at hhs; subst hhs))
  · -- 1. Array.getInternal
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_getInternal (.inl rfl)
    have hsf : sigs ``Array.getInternal = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, p2, p3, hplist, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3⟩ := params_eq_of_map4 hpmap
    obtain ⟨xs, idx, rfl, hle, hlt, hQp⟩ := arrayGetNatImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, v1, v2, v3, rfl, hr0, -, -, hr1, -, hp1, hr2, -, -, hr3, -, -⟩ := hargs.elim4
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr1.arr_elim
    obtain rfl := hr2.nat_small hle
    obtain rfl := hr3.eq_erased
    have hown : ownedArgs [p0, p1, p2, p3] [.erased, .ptr a, .box idx, .erased] = [] := by
      simp [ownedArgs, hb0, ht0, hb1, hb2, hb3, ht3, erased_isPossibleRef]
    rw [hown, List.append_nil] at hok
    have hprot_a : σ.Prot E a := hp1 hb1 (by rw [ht1]; exact object_isPossibleRef) a rfl
    have hnot_self : rc = 1 → Heap.Val.ptr a ∉ ys := fun hrc =>
      hok.not_self_of_prot_rc_one (d := .arr ys) (hrc ▸ ha) hprot_a
    have hrel_args : sigs.relevantArgs ``Array.getInternal [.erased, .ptr a, .box idx, .erased] =
        [.ptr a, .box idx] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1, ht2, ht3,
        erased_isIgnored, object_not_isIgnored, tobject_not_isIgnored]
    obtain ⟨v, hv_get, hv_rep⟩ := ObjsRep.get hys (List.getElem?_eq_getElem hlt)
    obtain ⟨hv_obj, _, hv_prot, hv_fp⟩ :=
      array_elem_facts (R := sigs.relevantArgs ``Array.getInternal [.erased, .ptr a, .box idx, .erased])
        hok ha hprot_a (by rw [hrel_args]; simp) (List.mem_of_getElem? hv_get)
    obtain ⟨σ₁, hinc, hok₁, hpres₁, hfoot₁, hfp₁⟩ := inc_one_spec hok hv_obj hv_prot hv_fp
    simp only [arrayGetNatHeap, Heap.Val.erased, ha, hv_get, hinc, Option.Holds_bind,
      Option.some.injEq, exists_eq_left', Option.Holds_some]
    refine ⟨hnot_self, hQ [] (.single v) σ₁ ?_⟩
    have hbd : borrowedDerived ``Array.getInternal = none := by simp [borrowedDerived, builtins]
    refine ⟨hpres₁, hfoot₁, GlobalsOk.preserve hok hg hpres₁,
      ⟨sig, none⟩, xs[idx], hsf, ⟨v, rfl, by rw [hret]; exact hv_obj⟩, hQp,
      (by rw [hret]; trivial), (fun _ h => nomatch h),
      ValRep.preserve hok (.inr hv_rep) hv_prot hpres₁,
      (fun b hb => hfp₁ b (hmem_addrs hb)), ?_⟩
    rw [hbd]; exact ⟨hok₁, by simp⟩
  · -- 2. Array.getInternalBorrowed
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_getInternal (.inr rfl)
    have hsf : sigs ``Array.getInternalBorrowed = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, p2, p3, hplist, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3⟩ := params_eq_of_map4 hpmap
    obtain ⟨xs, idx, rfl, hle, hlt, hQp⟩ := arrayGetNatImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, v1, v2, v3, rfl, hr0, -, -, hr1, -, hp1, hr2, -, -, hr3, -, -⟩ := hargs.elim4
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr1.arr_elim
    obtain rfl := hr2.nat_small hle
    obtain rfl := hr3.eq_erased
    have hown : ownedArgs [p0, p1, p2, p3] [.erased, .ptr a, .box idx, .erased] = [] := by
      simp [ownedArgs, hb0, ht0, hb1, hb2, hb3, ht3, erased_isPossibleRef]
    rw [hown, List.append_nil] at hok
    have hprot_a : σ.Prot E a := hp1 hb1 (by rw [ht1]; exact object_isPossibleRef) a rfl
    have hrel_args : sigs.relevantArgs ``Array.getInternalBorrowed [.erased, .ptr a, .box idx, .erased] =
        [.ptr a, .box idx] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1, ht2, ht3,
        erased_isIgnored, object_not_isIgnored, tobject_not_isIgnored]
    obtain ⟨v, hv_get, hv_rep⟩ := ObjsRep.get hys (List.getElem?_eq_getElem hlt)
    obtain ⟨hv_obj, hv_reach, _, hv_fp⟩ :=
      array_elem_facts (R := sigs.relevantArgs ``Array.getInternalBorrowed [.erased, .ptr a, .box idx, .erased])
        hok ha hprot_a (by rw [hrel_args]; simp) (List.mem_of_getElem? hv_get)
    simp only [arrayGetNatBorrowedHeap, Heap.Val.erased, ha, hv_get, Option.Holds_bind,
      Option.some.injEq, exists_eq_left', Option.Holds_some]
    refine hQ [] (.single v) σ ?_
    have hbd : borrowedDerived ``Array.getInternalBorrowed = some [1] := by
      simp [borrowedDerived, builtins]
    refine ⟨.refl _ _, .refl _ _, hg,
      ⟨sig, none⟩, xs[idx], hsf, ⟨v, rfl, by rw [hret]; exact hv_obj⟩, hQp,
      (by rw [hret]; trivial), (fun _ h => nomatch h), .inr hv_rep,
      (fun b hb => hv_fp b (hmem_addrs hb)), ?_⟩
    rw [hbd]
    exact ⟨hok, fun b hb => .inr ⟨1, by simp, a, rfl, hv_reach b (hmem_addrs hb)⟩⟩
  · -- 3. Array.get!Internal
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_getBang (.inl rfl)
    have hsf : sigs ``Array.get!Internal = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, p2, p3, hplist, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3⟩ := params_eq_of_map4 hpmap
    obtain ⟨pdef, xs, idx, rfl, hbang⟩ := arrayGetBangImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, defVal, v2, idxVal, rfl, hr0, -, -, hr_def, hk_def, hp_def, hr2, -, hp2, hr3, -, -⟩ :=
      hargs.elim4
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr2.arr_elim
    have hdef_obj : defVal.isObj = true := by rw [ht1] at hk_def; exact hk_def
    have hown : ownedArgs [p0, p1, p2, p3] [.erased, defVal, .ptr a, idxVal] = [] := by
      simp [ownedArgs, hb0, ht0, hb1, hb2, hb3, erased_isPossibleRef]
    rw [hown, List.append_nil] at hok
    have hprot_a : σ.Prot E a := hp2 hb2 (by rw [ht2]; exact object_isPossibleRef) a rfl
    have hprot_def : ∀ b, defVal = .ptr b → σ.Prot E b :=
      hp_def hb1 (by rw [ht1]; exact tobject_isPossibleRef)
    have hrel_args : sigs.relevantArgs ``Array.get!Internal [.erased, defVal, .ptr a, idxVal] =
        [defVal, .ptr a, idxVal] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1, ht2, ht3,
        erased_isIgnored, object_not_isIgnored, tobject_not_isIgnored]
    have hfp_def : ∀ b, defVal = .ptr b → Footprint σ [defVal, .ptr a, idxVal] b ∨ σ.Persistent b := by
      intro b hb
      obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 (hprot_def b hb).isSome
      exact .inl (.inl ⟨defVal, by simp, hb ▸ .refl hob⟩)
    have hbd : borrowedDerived ``Array.get!Internal = none := by simp [borrowedDerived, builtins]
    let panicEv : Impure.Trace := [{ f := internalPanicName, args := [], result := .erased }]
    have hdef_branch : Qp panicEv pdef →
        Option.Holds (do
          let σ₁ ← σ.inc? defVal 1 true false
          some (internalPanicHeap [defVal] t σ₁ Q)) := by
      intro hQp
      obtain ⟨σ₁, hinc, hok₁, hpres₁, hfoot₁, hfp₁⟩ :=
        inc_one_spec (R := sigs.relevantArgs ``Array.get!Internal [.erased, defVal, .ptr a, idxVal])
          hok hdef_obj hprot_def (by rw [hrel_args]; exact hfp_def)
      simp only [hinc, Option.Holds_bind, Option.some.injEq, exists_eq_left', Option.Holds_some,
        internalPanicHeap]
      refine hQ panicEv (.single defVal) σ₁ ?_
      refine ⟨hpres₁, hfoot₁, GlobalsOk.preserve hok hg hpres₁,
        ⟨sig, none⟩, pdef, hsf, ⟨defVal, rfl, by rw [hret]; exact hdef_obj⟩, hQp,
        (by rw [hret]; trivial), (fun _ h => nomatch h),
        ValRep.preserve hok hr_def hprot_def hpres₁,
        (fun b hb => hfp₁ b (hmem_addrs hb)), ?_⟩
      rw [hbd]; exact ⟨hok₁, by simp⟩
    simp only [arrayGetBangHeap, Heap.Val.erased, ha, Option.Holds_bind, Option.some.injEq,
      exists_eq_left']
    by_cases hle : idx ≤ maxSmallNat
    · obtain rfl := hr3.nat_small hle
      by_cases hlt : idx < xs.length
      · have hQp : Qp [] xs[idx] := by
          simp only [hlt, hle, and_self, ↓reduceDIte] at hbang; exact hbang
        have hlt_ys : idx < ys.length := by rw [← hys.length]; exact hlt
        obtain ⟨v, hv_get, hv_rep⟩ := ObjsRep.get hys (List.getElem?_eq_getElem hlt)
        have hv_eq : ys[idx] = v := by
          rw [List.getElem?_eq_getElem hlt_ys] at hv_get; cases hv_get; rfl
        obtain ⟨hv_obj, _, hv_prot, hv_fp⟩ :=
          array_elem_facts (R := sigs.relevantArgs ``Array.get!Internal [.erased, defVal, .ptr a, .box idx])
            hok ha hprot_a (by rw [hrel_args]; simp) (List.mem_of_getElem? hv_get)
        obtain ⟨σ₁, hinc, hok₁, hpres₁, hfoot₁, hfp₁⟩ := inc_one_spec hok hv_obj hv_prot hv_fp
        simp only [hlt_ys, ↓reduceDIte, hv_eq, hinc, Option.Holds_bind, Option.some.injEq,
          exists_eq_left', Option.Holds_pure]
        refine hQ [] (.single v) σ₁ ?_
        refine ⟨hpres₁, hfoot₁, GlobalsOk.preserve hok hg hpres₁,
          ⟨sig, none⟩, xs[idx], hsf, ⟨v, rfl, by rw [hret]; exact hv_obj⟩, hQp,
          (by rw [hret]; trivial), (fun _ h => nomatch h),
          ValRep.preserve hok (.inr hv_rep) hv_prot hpres₁,
          (fun b hb => hfp₁ b (hmem_addrs hb)), ?_⟩
        rw [hbd]; exact ⟨hok₁, by simp⟩
      · have hQp : Qp panicEv pdef := by
          simp only [hlt, false_and, ↓reduceDIte] at hbang; exact hbang
        have hge : ¬ idx < ys.length := by rw [← hys.length]; exact hlt
        simp only [hge, ↓reduceDIte]
        exact hdef_branch hQp
    · obtain ⟨a_idx, rc_idx, rfl, -⟩ := hr3.nat_large hle
      have hQp : Qp panicEv pdef := by
        simp only [hle, and_false, ↓reduceDIte] at hbang; exact hbang
      exact hdef_branch hQp
  · -- 4. Array.get!InternalBorrowed
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_getBang (.inr rfl)
    have hsf : sigs ``Array.get!InternalBorrowed = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, p2, p3, hplist, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3⟩ := params_eq_of_map4 hpmap
    obtain ⟨pdef, xs, idx, rfl, hbang⟩ := arrayGetBangImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, defVal, v2, idxVal, rfl, hr0, -, -, hr_def, hk_def, hp_def, hr2, -, hp2, hr3, -, -⟩ :=
      hargs.elim4
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr2.arr_elim
    have hdef_obj : defVal.isObj = true := by rw [ht1] at hk_def; exact hk_def
    have hown : ownedArgs [p0, p1, p2, p3] [.erased, defVal, .ptr a, idxVal] = [] := by
      simp [ownedArgs, hb0, ht0, hb1, hb2, hb3, erased_isPossibleRef]
    rw [hown, List.append_nil] at hok
    have hprot_a : σ.Prot E a := hp2 hb2 (by rw [ht2]; exact object_isPossibleRef) a rfl
    have hprot_def : ∀ b, defVal = .ptr b → σ.Prot E b :=
      hp_def hb1 (by rw [ht1]; exact tobject_isPossibleRef)
    have hrel_args : sigs.relevantArgs ``Array.get!InternalBorrowed [.erased, defVal, .ptr a, idxVal] =
        [defVal, .ptr a, idxVal] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1, ht2, ht3,
        erased_isIgnored, object_not_isIgnored, tobject_not_isIgnored]
    have hbd : borrowedDerived ``Array.get!InternalBorrowed = some [1, 2] := by
      simp [borrowedDerived, builtins]
    let panicEv : Impure.Trace := [{ f := internalPanicName, args := [], result := .erased }]
    have hdef_branch : Qp panicEv pdef → internalPanicHeap [defVal] t σ Q := by
      intro hQp
      refine hQ panicEv (.single defVal) σ ⟨.refl _ _, .refl _ _, hg,
        ⟨sig, none⟩, pdef, hsf, ⟨defVal, rfl, by rw [hret]; exact hdef_obj⟩, hQp,
        (by rw [hret]; trivial), (fun _ h => nomatch h), hr_def, ?_, ?_⟩
      · intro b hb
        have hb' := hmem_addrs hb
        obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 (hprot_def b hb').isSome
        exact .inl (.inl ⟨defVal, by rw [hrel_args]; simp, hb' ▸ .refl hob⟩)
      · rw [hbd]
        refine ⟨hok, fun b hb => ?_⟩
        have hb' := hmem_addrs hb
        obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 (hprot_def b hb').isSome
        exact .inr ⟨1, by simp, b, by simp [hb'], .refl hob⟩
    simp only [arrayGetBangBorrowedHeap, Heap.Val.erased, ha, Option.Holds_bind, Option.some.injEq,
      exists_eq_left']
    by_cases hle : idx ≤ maxSmallNat
    · obtain rfl := hr3.nat_small hle
      by_cases hlt : idx < xs.length
      · have hQp : Qp [] xs[idx] := by
          simp only [hlt, hle, and_self, ↓reduceDIte] at hbang; exact hbang
        have hlt_ys : idx < ys.length := by rw [← hys.length]; exact hlt
        obtain ⟨v, hv_get, hv_rep⟩ := ObjsRep.get hys (List.getElem?_eq_getElem hlt)
        have hv_eq : ys[idx] = v := by
          rw [List.getElem?_eq_getElem hlt_ys] at hv_get; cases hv_get; rfl
        obtain ⟨hv_obj, hv_reach, _, hv_fp⟩ :=
          array_elem_facts (R := sigs.relevantArgs ``Array.get!InternalBorrowed [.erased, defVal, .ptr a, .box idx])
            hok ha hprot_a (by rw [hrel_args]; simp) (List.mem_of_getElem? hv_get)
        simp only [hlt_ys, ↓reduceDIte, hv_eq, Option.Holds_pure]
        refine hQ [] (.single v) σ ?_
        refine ⟨.refl _ _, .refl _ _, hg,
          ⟨sig, none⟩, xs[idx], hsf, ⟨v, rfl, by rw [hret]; exact hv_obj⟩, hQp,
          (by rw [hret]; trivial), (fun _ h => nomatch h), .inr hv_rep,
          (fun b hb => hv_fp b (hmem_addrs hb)), ?_⟩
        rw [hbd]
        exact ⟨hok, fun b hb => .inr ⟨2, by simp, a, rfl, hv_reach b (hmem_addrs hb)⟩⟩
      · have hQp : Qp panicEv pdef := by
          simp only [hlt, false_and, ↓reduceDIte] at hbang; exact hbang
        have hge : ¬ idx < ys.length := by rw [← hys.length]; exact hlt
        simp only [hge, ↓reduceDIte, Option.Holds_some]
        exact hdef_branch hQp
    · obtain ⟨a_idx, rc_idx, rfl, -⟩ := hr3.nat_large hle
      have hQp : Qp panicEv pdef := by
        simp only [hle, and_false, ↓reduceDIte] at hbang; exact hbang
      simp only [Option.Holds_some]
      exact hdef_branch hQp
  · -- 5. Array.uget
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_uget (.inl rfl)
    have hsf : sigs ``Array.uget = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, p2, p3, hplist, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3⟩ := params_eq_of_map4 hpmap
    obtain ⟨xs, idx, rfl, hlt, hQp⟩ := arrayUgetImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, v1, v2, v3, rfl, hr0, -, -, hr1, -, hp1, hr2, hk2, -, hr3, -, -⟩ := hargs.elim4
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr1.arr_elim
    obtain rfl := hr2.usize_unboxed (ht2 ▸ hk2)
    obtain rfl := hr3.eq_erased
    have hown : ownedArgs [p0, p1, p2, p3] [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased] = [] := by
      simp [ownedArgs, hb0, ht0, hb1, hb2, ht2, hb3, ht3, erased_isPossibleRef, usize_isPossibleRef]
    rw [hown, List.append_nil] at hok
    have hprot_a : σ.Prot E a := hp1 hb1 (by rw [ht1]; exact object_isPossibleRef) a rfl
    have hnot_self : rc = 1 → Heap.Val.ptr a ∉ ys := fun hrc =>
      hok.not_self_of_prot_rc_one (d := .arr ys) (hrc ▸ ha) hprot_a
    have hrel_args : sigs.relevantArgs ``Array.uget [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased] =
        [.ptr a, .scalar ⟨.usize, idx⟩] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1, ht2, ht3,
        erased_isIgnored, object_not_isIgnored, usize_not_isIgnored]
    obtain ⟨v, hv_get, hv_rep⟩ := ObjsRep.get hys (List.getElem?_eq_getElem hlt)
    obtain ⟨hv_obj, _, hv_prot, hv_fp⟩ :=
      array_elem_facts (R := sigs.relevantArgs ``Array.uget [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased])
        hok ha hprot_a (by rw [hrel_args]; simp) (List.mem_of_getElem? hv_get)
    obtain ⟨σ₁, hinc, hok₁, hpres₁, hfoot₁, hfp₁⟩ := inc_one_spec hok hv_obj hv_prot hv_fp
    change Option.Holds (do
      let ⟨rc, .arr ys⟩ ← σ.heap a | none
      let v ← ys[idx.toNat]?
      let σ ← σ.inc? v 1 true false
      (rc = 1 → Heap.Val.ptr a ∉ ys) ∧ Q [] (.single v) σ)
    simp only [ha, hv_get, hinc, Option.Holds_bind, Option.some.injEq, exists_eq_left',
      Option.Holds_some]
    refine ⟨hnot_self, hQ [] (.single v) σ₁ ?_⟩
    have hbd : borrowedDerived ``Array.uget = none := by simp [borrowedDerived, builtins]
    refine ⟨hpres₁, hfoot₁, GlobalsOk.preserve hok hg hpres₁,
      ⟨sig, none⟩, xs[idx.toNat], hsf, ⟨v, rfl, by rw [hret]; exact hv_obj⟩, hQp,
      (by rw [hret]; trivial), (fun _ h => nomatch h),
      ValRep.preserve hok (.inr hv_rep) hv_prot hpres₁,
      (fun b hb => hfp₁ b (hmem_addrs hb)), ?_⟩
    rw [hbd]; exact ⟨hok₁, by simp⟩
  · -- 6. Array.ugetBorrowed
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_uget (.inr rfl)
    have hsf : sigs ``Array.ugetBorrowed = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, p2, p3, hplist, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3⟩ := params_eq_of_map4 hpmap
    obtain ⟨xs, idx, rfl, hlt, hQp⟩ := arrayUgetImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, v1, v2, v3, rfl, hr0, -, -, hr1, -, hp1, hr2, hk2, -, hr3, -, -⟩ := hargs.elim4
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr1.arr_elim
    obtain rfl := hr2.usize_unboxed (ht2 ▸ hk2)
    obtain rfl := hr3.eq_erased
    have hown : ownedArgs [p0, p1, p2, p3] [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased] = [] := by
      simp [ownedArgs, hb0, ht0, hb1, hb2, ht2, hb3, ht3, erased_isPossibleRef, usize_isPossibleRef]
    rw [hown, List.append_nil] at hok
    have hprot_a : σ.Prot E a := hp1 hb1 (by rw [ht1]; exact object_isPossibleRef) a rfl
    have hrel_args : sigs.relevantArgs ``Array.ugetBorrowed [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased] =
        [.ptr a, .scalar ⟨.usize, idx⟩] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1, ht2, ht3,
        erased_isIgnored, object_not_isIgnored, usize_not_isIgnored]
    obtain ⟨v, hv_get, hv_rep⟩ := ObjsRep.get hys (List.getElem?_eq_getElem hlt)
    obtain ⟨hv_obj, hv_reach, _, hv_fp⟩ :=
      array_elem_facts (R := sigs.relevantArgs ``Array.ugetBorrowed [.erased, .ptr a, .scalar ⟨.usize, idx⟩, .erased])
        hok ha hprot_a (by rw [hrel_args]; simp) (List.mem_of_getElem? hv_get)
    change Option.Holds (do
      let ⟨_, .arr ys⟩ ← σ.heap a | none
      let v ← ys[idx.toNat]?
      Q [] (.single v) σ)
    simp only [ha, hv_get, Option.Holds_bind, Option.some.injEq, exists_eq_left', Option.Holds_some]
    refine hQ [] (.single v) σ ?_
    have hbd : borrowedDerived ``Array.ugetBorrowed = some [1] := by
      simp [borrowedDerived, builtins]
    refine ⟨.refl _ _, .refl _ _, hg,
      ⟨sig, none⟩, xs[idx.toNat], hsf, ⟨v, rfl, by rw [hret]; exact hv_obj⟩, hQp,
      (by rw [hret]; trivial), (fun _ h => nomatch h), .inr hv_rep,
      (fun b hb => hv_fp b (hmem_addrs hb)), ?_⟩
    rw [hbd]
    exact ⟨hok, fun b hb => .inr ⟨1, by simp, a, rfl, hv_reach b (hmem_addrs hb)⟩⟩
  · -- 7. Array.set
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_set
    have hsf : sigs ``Array.set = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, p2, p3, p4, hplist, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3, hb4, ht4⟩ :=
      params_eq_of_map5 hpmap
    obtain ⟨xs, idx, pv, rfl, hle, hlt, hQp⟩ := arraySetNatImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, v1, v2, v, v4, rfl, hr0, -, -, hr1, -, -, hr2, -, -, hr3, hk3, -, hr4, -, -⟩ :=
      hargs.elim5
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr1.arr_elim
    obtain rfl := hr2.nat_small hle
    obtain rfl := hr4.eq_erased
    have hv_obj : v.isObj = true := by rw [ht3] at hk3; exact hk3
    have hown : ownedArgs [p0, p1, p2, p3, p4] [.erased, .ptr a, .box idx, v, .erased] =
        [a] ++ v.addrs := by
      simp [ownedArgs, hb0, ht0, hb1, ht1, hb2, hb3, ht3, hb4, ht4,
        erased_isPossibleRef, object_isPossibleRef, tobject_isPossibleRef, Heap.Val.addrs]
    rw [hown] at hok
    have hrel_args : sigs.relevantArgs ``Array.set [.erased, .ptr a, .box idx, v, .erased] =
        [.ptr a, .box idx, v] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1, ht2, ht3, ht4,
        erased_isIgnored, object_not_isIgnored, tobject_not_isIgnored]
    exact arraySet_refines hsf hret (by simp [borrowedDerived, builtins]) (by simp)
      (by rw [hrel_args]; simp) (by rw [hrel_args]; simp)
      hok hg ha hys hlt hv_obj (hr3.objRep hv_obj) hQp hQ
  · -- 8. Array.uset
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_uset
    have hsf : sigs ``Array.uset = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, p2, p3, p4, hplist, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3, hb4, ht4⟩ :=
      params_eq_of_map5 hpmap
    obtain ⟨xs, idx, pv, rfl, hlt, hQp⟩ := arrayUsetImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, v1, v2, v, v4, rfl, hr0, -, -, hr1, -, -, hr2, hk2, -, hr3, hk3, -, hr4, -, -⟩ :=
      hargs.elim5
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr1.arr_elim
    obtain rfl := hr2.usize_unboxed (ht2 ▸ hk2)
    obtain rfl := hr4.eq_erased
    have hv_obj : v.isObj = true := by rw [ht3] at hk3; exact hk3
    have hown : ownedArgs [p0, p1, p2, p3, p4] [.erased, .ptr a, .scalar ⟨.usize, idx⟩, v, .erased] =
        [a] ++ v.addrs := by
      simp [ownedArgs, hb0, ht0, hb1, ht1, hb2, ht2, hb3, ht3, hb4, ht4,
        erased_isPossibleRef, object_isPossibleRef, usize_isPossibleRef, tobject_isPossibleRef,
        Heap.Val.addrs]
    rw [hown] at hok
    have hrel_args : sigs.relevantArgs ``Array.uset [.erased, .ptr a, .scalar ⟨.usize, idx⟩, v, .erased] =
        [.ptr a, .scalar ⟨.usize, idx⟩, v] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1, ht2, ht3, ht4,
        erased_isIgnored, object_not_isIgnored, usize_not_isIgnored, tobject_not_isIgnored]
    exact arraySet_refines hsf hret (by simp [borrowedDerived, builtins]) (by simp)
      (by rw [hrel_args]; simp) (by rw [hrel_args]; simp)
      hok hg ha hys hlt hv_obj (hr3.objRep hv_obj) hQp hQ
  · -- 9. Array.ensureExclusive
    obtain ⟨sig, hsig, hret, hpmap⟩ := hS.sig_ensureExclusive
    have hsf : sigs ``Array.ensureExclusive = some ⟨sig, none⟩ := by simp [hsig_eq, hsig]
    have hps_eq : ps = sig.params := by simp [Sigs.params, hsf] at hps; exact hps.symm
    subst hps_eq
    obtain ⟨p0, p1, hplist, hb0, ht0, hb1, ht1⟩ := params_eq_of_map2 hpmap
    obtain ⟨xs, rfl, hQp⟩ := arrayEnsureExclusiveImpure_elim (t := t) hispec
    rw [hplist] at hargs hok
    obtain ⟨v0, v1, rfl, hr0, -, -, hr1, -, -⟩ := hargs.elim2
    obtain rfl := hr0.eq_erased
    obtain ⟨a, rc, ys, rfl, ha, hys⟩ := hr1.arr_elim
    have hown : ownedArgs [p0, p1] [.erased, .ptr a] = [a] := by
      simp [ownedArgs, hb0, ht0, hb1, ht1, erased_isPossibleRef, object_isPossibleRef, Heap.Val.addrs]
    rw [hown] at hok
    have hrel_args : sigs.relevantArgs ``Array.ensureExclusive [.erased, .ptr a] = [.ptr a] := by
      simp [Sigs.relevantArgs, Sigs.params, hsf, hplist, relevantArgs, ht0, ht1,
        erased_isIgnored, object_not_isIgnored]
    have hfp_a : Footprint σ (sigs.relevantArgs ``Array.ensureExclusive [.erased, .ptr a]) a :=
      .inl ⟨.ptr a, by rw [hrel_args]; simp, .refl ha⟩
    refine ensureExclusive_spec hok ha hys hfp_a fun a' σ' ha' hok' hpres' hfoot' hys' hfp' => ?_
    refine hQ [] (.single (.ptr a')) σ' ⟨hpres', hfoot', GlobalsOk.preserve hok.of_append hg hpres',
      ⟨sig, none⟩, .arr xs, hsf, ⟨.ptr a', rfl, by rw [hret]; exact ⟨a', rfl⟩⟩, hQp,
      (by rw [hret]; trivial), (fun _ h => nomatch h), .inr ⟨ys, ⟨a', 1, rfl, ha'⟩, hys'⟩,
      (fun x hx => by simp [Heap.RetVal.addrs, Heap.Val.addrs] at hx; subst hx; exact .inl hfp'), ?_⟩
    have hbd : borrowedDerived ``Array.ensureExclusive = none := by
      simp [borrowedDerived, builtins]
    rw [hbd]; exact ⟨hok', by simp⟩
  · -- 10. Array.setExclusiveNoDec
    exact False.elim hispec
  · -- 11. Array.usetExclusiveNoDec
    exact False.elim hispec
  · -- 12. ST.Prim.Ref.getField
    exact False.elim hispec

/-! ## Module-level lifting corollary -/

theorem Heap.Decl.wp_mono
    {S : Sigs} {Δ₁ Δ₂ : Heap.Env} (hΔ : Δ₁.Le Δ₂)
    {decl : Decl .impure} {args : List Heap.Val} {t : Impure.Trace} {σ : Heap.State} {Q : Heap.Post}
    (h : Heap.Decl.wp S Δ₁ decl args t σ Q) :
    Heap.Decl.wp S Δ₂ decl args t σ Q := by
  refine ⟨h.1, ?_⟩
  cases hval : decl.value with
  | code c =>
    simp only [Heap.Decl.wp, hval] at h
    exact h.2.weaken hΔ (fun _ _ _ _ _ => id) (fun _ _ _ => id) (fun _ _ => rfl)
  | extern _ =>
    simp only [Heap.Decl.wp, hval] at h
    exact Heap.Call.mono hΔ (fun _ _ _ => id) h.2

private theorem withDecls_of_not_mem
    {sigs : Sigs} {Δ : Impure.Env} {ds : List (Decl .impure)} {f : Name}
    (h : ∀ d ∈ ds, d.name ≠ f) :
    Impure.Env.withDecls sigs Δ ds f = Δ f := by
  have hfind : ds.find? (·.name == f) = none :=
    List.find?_eq_none.2 fun d hd => by simp [beq_iff_eq, h d hd]
  simp [Impure.Env.withDecls, hfind]

private theorem builtin_heapSpec?_some
    {b : Builtin} {Δ : Heap.Env} {f : Name} {hspec : Heap.Spec}
    (hb : b ∈ builtins) (hhs : b.heapSpec? Δ f = some hspec) :
    f ∈ b.names ∧ ∃ bs, b.spec? = some bs := by
  unfold Builtin.heapSpec? at hhs
  split at hhs
  · rename_i he
    have he' : b.name = f := by simpa using he
    obtain ⟨bs, hbs, -⟩ := Option.map_eq_some_iff.1 hhs
    exact ⟨he' ▸ Builtin.name_mem_names b, bs, hbs⟩
  · cases hbv : b.borrowed? with
    | none => simp [hbv] at hhs
    | some bv =>
      simp only [hbv, Option.bind_some] at hhs
      split at hhs
      · rename_i he
        have he' : bv.name = f := by simpa using he
        refine ⟨he' ▸ Builtin.borrowed_mem_names hbv, ?_⟩
        simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> cases hbv <;> exact ⟨_, rfl⟩
      · cases hhs

theorem Heap.Env.ofImpure_le_withBuiltins
    {env : Environment} {s : CompilerM.State} {auxs : List (List (Decl .impure))}
    {Δ : Impure.Env} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
    (hS : BuiltinSigsAgree s.impureSigs)
    (hRL : ∀ f ∈ builtinNames, s.resultLayouts[f]? = none)
    (haux : ∀ d ∈ auxs.flatten, d.name ∉ builtinNames) :
    (Heap.ofImpure s.sigs consts G Init (boxingContracts env s auxs (Impure.Env.withBuiltins Δ))).Le
      (Heap.Env.withBuiltins
        (Heap.ofImpure s.sigs consts G Init (boxingContracts env s auxs (Impure.Env.withBuiltins Δ)))) := by
  have hmap : ∀ f ∈ builtinNames,
      s.sigs f = (s.impureSigs[f]?).map fun signature => ⟨signature, none⟩ := by
    intro f hf
    simp only [CompilerM.StateModel.sigs, hRL f hf]
    cases s.impureSigs[f]? <;> rfl
  intro f args t σ Q h
  unfold Heap.Env.withBuiltins
  cases hfind : builtins.findSome? (·.heapSpec?
      (Heap.ofImpure s.sigs consts G Init (boxingContracts env s auxs (Impure.Env.withBuiltins Δ))) f) with
  | none => exact h
  | some hspec =>
    obtain ⟨b, hb, hhs⟩ := List.exists_of_findSome?_eq_some hfind
    obtain ⟨hf, bs, hbs⟩ := builtin_heapSpec?_some hb hhs
    refine Builtin.refines hS hmap hb hf hbs hhs (fun pargs pt P hP => ?_) args t σ Q h
    unfold boxingContracts at hP
    rw [withDecls_of_not_mem fun d hd he =>
      haux d hd (he ▸ Builtin.mem_builtinNames hb hf)] at hP
    exact Impure.Env.boxCloTransport_withBuiltins_le hS hmap hb hf hbs pargs pt P hP

theorem Heap.ModuleOk.withBuiltins
    {env : Environment} {s : CompilerM.State} {auxs : List (List (Decl .impure))}
    {Δ : Impure.Env} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
    {decls : Array (Decl .impure)}
    (hS : BuiltinSigsAgree s.impureSigs)
    (hRL : ∀ f ∈ builtinNames, s.resultLayouts[f]? = none)
    (hno : ∀ decl ∈ decls, decl.name ∉ builtinNames)
    (haux : ∀ d ∈ auxs.flatten, d.name ∉ builtinNames)
    (hM : Heap.ModuleOk s.sigs
      (Heap.ofImpure s.sigs consts G Init (boxingContracts env s auxs (Impure.Env.withBuiltins Δ)))
      decls) :
    Heap.ModuleOk s.sigs
      (Heap.Env.withBuiltins
        (Heap.ofImpure s.sigs consts G Init (boxingContracts env s auxs (Impure.Env.withBuiltins Δ))))
      decls := by
  have hLe := Heap.Env.ofImpure_le_withBuiltins (env := env) (s := s) (auxs := auxs)
    (Δ := Δ) (consts := consts) (G := G) (Init := Init) hS hRL haux
  refine ⟨fun decl hdecl args t σ Q h => ?_, hM.2⟩
  rw [Heap.Env.withBuiltins_of_not_mem _ (hno decl hdecl)] at h
  exact Heap.Decl.wp_mono hLe (hM.1 decl hdecl args t σ Q h)

end Lean.Compiler.LCNF.Sem
