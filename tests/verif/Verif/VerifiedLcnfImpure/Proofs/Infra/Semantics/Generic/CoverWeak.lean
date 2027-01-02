module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
The coverage of the fields of a `reuse` by later sets, allowing `let`s that do not read the result
and reference counting instructions between the sets (`Code.ReuseCoveredW`). `insertResetReuse` may
place a `reset` of another variable before the sets, `explicitBoxing` may cast the stored value of
a set right before the set, and `explicitRc` may release the source of such a cast after it, so the
sets that directly follow a `reuse` (`Code.setsAfter`) need not cover its fields.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/--
`let _ := v` may stand between a `reuse` of `r` and its sets: it neither reads `r` nor reuses.
-/
def LetValue.SkipsSets (r : FVarId) (v : LetValue .impure) : Prop :=
  ¬ LetValue.fv v r ∧ ∀ w info u as h, v ≠ .reuse w info u as h

open Classical in
/--
The sets on `r` in `c` before the first instruction other than a set on `r`, a `let` that skips the
sets of `r` (`LetValue.SkipsSets`), or an `inc` or `dec` of another variable: the indices of the
`oset`s and `uset`s, and the byte ranges `(offset, size)` of the `sset`s, as in `Code.setsAfter`.
-/
noncomputable def Code.setsAfterW (r : FVarId) : Code .impure → List Nat × List (Nat × Nat)
  | .let decl k => if LetValue.SkipsSets r decl.value then Code.setsAfterW r k else ([], [])
  | .oset x i _ k _ | .uset x i _ k _ =>
    if x = r then ((Code.setsAfterW r k).1.cons i, (Code.setsAfterW r k).2) else ([], [])
  | .sset x _ off _ ty k _ =>
    if x = r then (
      (Code.setsAfterW r k).1,
      (Code.setsAfterW r k).2.cons (off, (ScalarTy.ofExpr? ty).elim 0 (·.bytes))
    )
    else
      ([], [])
  | .inc x _ _ _ k _ | .dec x _ _ _ _ k _ => if x = r then ([], []) else Code.setsAfterW r k
  | _ => ([], [])

/--
The sets on `r` in `c` (`Code.setsAfterW`) write pairwise disjoint parts of the object and
initialize all `usize` slots and all scalar bytes of `info`.
-/
def ObjSetsCoverW (r : FVarId) (info : CtorInfo) (k : Code .impure) : Prop :=
  (Code.setsAfterW r k).1.Nodup ∧ (∀ s < info.usize, info.size + s ∈ (Code.setsAfterW r k).1)
    ∧ (Code.setsAfterW r k).2.Pairwise (fun b₁ b₂ => b₁.1 + b₁.2 ≤ b₂.1 ∨ b₂.1 + b₂.2 ≤ b₁.1)
    ∧ ∀ b < info.ssize, ∃ o ∈ (Code.setsAfterW r k).2, o.1 ≤ b ∧ b < o.1 + o.2

mutual

/-- Every `reuse` in `c` is followed by sets that cover its fields (`ObjSetsCoverW`). -/
def Code.ReuseCoveredW : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
        | .reuse _ info _ _ _ => ObjSetsCoverW decl.fvarId info k
        | _ => True)
      ∧ Code.ReuseCoveredW k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ReuseCoveredW b ∧ Code.ReuseCoveredW k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ReuseCoveredW alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ReuseCoveredW k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ReuseCoveredW : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReuseCoveredW k ∧ Alts.ReuseCoveredW alts

end

def Decl.ReuseCoveredW (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ReuseCoveredW c
  | .extern .. => True

/-- The sets directly after `r` are a prefix of the sets on `r`. -/
theorem Code.setsAfter_prefix (r : FVarId)
    : ∀ c : Code .impure,
      (Code.setsAfter r c).1 <+: (Code.setsAfterW r c).1
        ∧ (Code.setsAfter r c).2 <+: (Code.setsAfterW r c).2
  | .oset x i _ k _ | .uset x i _ k _ => by
    have ih := Code.setsAfter_prefix r k
    simp only [Code.setsAfter, Code.setsAfterW]
    split
    · exact ⟨List.cons_prefix_cons.2 ⟨rfl, ih.1⟩, ih.2⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | .sset x _ off _ ty k _ => by
    have ih := Code.setsAfter_prefix r k
    simp only [Code.setsAfter, Code.setsAfterW]
    split
    · exact ⟨ih.1, List.cons_prefix_cons.2 ⟨rfl, ih.2⟩⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | .let ..
  | .inc ..
  | .dec ..
  | .jp ..
  | .jmp ..
  | .cases ..
  | .return ..
  | .unreach ..
  | .setTag ..
  | .del ..
  | .letValues ..
  | .returnValues ..
  | .fun .. => by
    simp only [Code.setsAfter]; exact ⟨List.nil_prefix, List.nil_prefix⟩

/-- The sets directly after a weakly covered `reuse` are pairwise disjoint. -/
theorem ObjSetsCoverW.after
    {r : FVarId} {info : CtorInfo} {k : Code .impure} (h : ObjSetsCoverW r info k)
    : (Code.setsAfter r k).1.Nodup
      ∧ (Code.setsAfter r k).2.Pairwise (fun b₁ b₂ => b₁.1 + b₁.2 ≤ b₂.1 ∨ b₂.1 + b₂.2 ≤ b₁.1) := ⟨
  (Code.setsAfter_prefix r k).1.sublist.nodup h.1,
  h.2.2.1.sublist (Code.setsAfter_prefix r k).2.sublist
⟩

end Lean.Compiler.LCNF.Sem
