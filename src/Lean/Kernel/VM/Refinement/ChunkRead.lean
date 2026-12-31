/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Chunk
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Materialized lists and their chunked prefixes have the same head after a drop.
A blocked tail cannot produce a default or an element. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {ty : ScalarType}
  {Γ : List Slot} {e : Expr} {x : Code} {s : Store} {v : Value} {t : Spec.Term}

theorem NatCode.asChunk (src : NatCode c p Γ x e (.list ty)) : NatCode c p Γ x e (.chunk ty) := by
  constructor
  intro env ρ limit slots d s valid live
  obtain ⟨h, prev⟩ := src.ready limit slots d s valid live
  refine ⟨?_,prev⟩
  rcases h with ⟨vs,eq,sp⟩|stuck
  · exact .inl ⟨vs,none,eq.symm ▸ Chunk.Layout.plain vs,sp⟩
  · exact .inr stuck

namespace Chunk

theorem exposeFor {P : ValueRep c} (blocked : ∀ s why t, P.holds (.stuck why,s) t)
    (h : (ChunkRep P).holds (v,s) t) :
    ∃ vs rest, Layout v vs rest ∧ ∀ s,
      ArrayOps.Spine c.model (fun x u => P.holds (x,s) u) vs rest t := by
  rcases h with h|⟨why,eq⟩
  · exact h
  · change v = .stuck why at eq
    subst v
    exact ⟨[],_,.blocked why,fun _ => .more (blocked _ _ _) (fun _ x => x)⟩

theorem expose (h : (ChunkRep (ty.rep c)).holds (v,s) t) :
    ∃ vs rest, Layout v vs rest ∧ ∀ s,
      ArrayOps.Spine c.model (fun x u => (ty.rep c).holds (x,s) u) vs rest t :=
  exposeFor (ty.stuck c) h

theorem Layout.slice {tail : Value} {ys rest} (suffix : Layout tail ys rest)
    (vs : Array Value) (i : Nat) :
    Layout (Chunk.slice vs i tail) (vs.toList.drop i ++ ys) rest := by
  by_cases h : i < vs.size
  · have lt : i < vs.toList.length := by simpa
    rw [List.drop_eq_getElem_cons lt,List.cons_append,Array.getElem_toList]
    exact .cons (Chunk.view vs i tail h) (suffix.slice vs (i+1))
  · have le : vs.toList.length ≤ i := by simpa using Nat.le_of_not_gt h
    simpa [Chunk.slice,h,List.drop_eq_nil_of_le le] using suffix
termination_by vs.size - i
decreasing_by omega

theorem Layout.prepend {vs : Array Value} {tail : Value} {ys rest}
    (h : 0 < vs.size) (suffix : Layout tail ys rest) :
    Layout (.chunk vs 0 tail) (vs.toList ++ ys) rest := by
  simpa [Chunk.slice,h] using suffix.slice vs 0

theorem drop_cons {x tail : Value} (h : v.consView = .ctor ``List.cons 1 #[x,tail])
    (n : Nat) : dropList v (n+1) = dropList tail n := by
  cases v <;> try contradiction
  case ctor =>
    simp only [Value.consView,Value.ctor.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rw [dropList]
    rfl
  case chunk xs i suffix =>
    by_cases hi : i < xs.size
    · have eq : slice xs i suffix = .chunk xs i suffix := by simp [slice,hi]
      rw [← eq,view _ _ _ hi] at h
      have ht : slice xs (i+1) suffix = tail :=
        congrArg (fun vs : Array Value => vs[1]!) (Value.ctor.inj h).2.2
      rw [← eq,← ht,Chunk.drop,Chunk.drop]
      rw [show i+(n+1) = i+1+n by omega,
        show n+1-(xs.size-i) = n-(xs.size-(i+1)) by omega]
    · simp [Value.consView,hi] at h

inductive View : List Value → Option Value → Value → Prop where
  | nil : View [] none (.ctor ``List.nil 0 #[])
  | cons {x xs rest tail} : View (x::xs) rest (.ctor ``List.cons 1 #[x,tail])
  | stuck {why rest} : View [] rest (.stuck why)

theorem Layout.read {xs r} (layout : Layout v xs r) (n : Nat) :
    View (xs.drop n) r (dropList v n).consView := by
  induction layout generalizing n with
  | nil => cases n <;> rw [dropList,List.drop_nil] <;> exact .nil
  | blocked why =>
    cases n <;> simp only [List.drop_nil,dropList,Value.consView] <;> exact .stuck
  | cons head _ ih =>
    cases n with
    | zero => rw [dropList,head]; exact .cons
    | succ k => rw [drop_cons head,List.drop_succ_cons]; exact ih k

end Chunk
end Lean.Kernel.VM.Refinement
