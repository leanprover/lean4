/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs

/-! A validated prefix may be prepended to any certified list, including a partial one. -/

namespace Lean.Kernel.VM.Refinement.Chunk
open Lean
open ArrayOps (Spine)

variable {c : Context} {p : Program} {ty : ScalarType} {Γ : List Slot} {i : Nat}
  {e a x t u : Expr} {v : Value} {vs : List Value} {xs : Array Value} {tail : Code}

/-- Attach the suffix without assuming that evaluating it succeeds. -/
def Prefix (c : Context) (ty : ScalarType) (vs : List Value) (e t : Expr) :=
  ∀ (ρ : Locals) (s : Store) ⦃xs r⦄,
    Spine c.model (fun x u => (ty.rep c).holds (x,s) u) xs r (ρ.read t) →
    Spine c.model (fun x u => (ty.rep c).holds (x,s) u) (vs ++ xs) r (ρ.read e)

theorem Prefix.empty : Prefix c ty [] e e :=
  fun _ _ _ _ h => h

theorem Prefix.cons {level : Level} (ok : Packed.checkList c)
    (head : Packed.Cell c ty v x) (rest : Prefix c ty vs e t) :
    Prefix c ty (v::vs) (.app (.app (.app (.const ``List.cons [level]) a) x) e) t := by
  intro ρ s xs r src
  simp only [Packed.checkList,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine .cons (head ρ s) (ρ.read_closed x) (ρ.read_closed e) ?_ (rest ρ s src)
  exact Soundness.run_ok (ctx := c.model) (c := []) (Packed.closed ρ a x e)
    (by simp [Soundness.holds]) ok.2 ⟨0,fun _ _ => rfl⟩

theorem Prefix.expand (red : ∀ ρ : Locals, Reduces c (ρ.read e) (ρ.read u))
    (rest : Prefix c ty vs u t) : Prefix c ty vs e t :=
  fun ρ s _ _ src => (rest ρ s src).lift fun _ h => (red ρ (Returns.of_gives h)).gives

/-- The compiler also emits individual constructor calls between packed segments. -/
theorem cons {code : Code} {item tail : ScalarType}
    (cell : ∀ v w, (item.rep c).holds v w → (ty.rep c).holds v w)
    (convert : ∀ v w, (tail.rep c).holds v w → (ChunkRep (ty.rep c)).holds v w)
    (src : NatCode c p Γ code e (.record ``List.cons 1 (.cons item (.cons tail .nil)))) :
    NatCode c p Γ code e (.chunk ty) := by
  apply NatCode.retype _ src
  intro ρ result h
  rcases h with ⟨⟨values⟩,eq,us,ret,fields⟩ | stuck
  · change RecordFields c [item.rep c,tail.rep c] values us at fields
    cases fields with
    | cons cx head rest =>
      cases rest with
      | cons ct suffix done =>
        cases done
        obtain ⟨vs,r,layout,cells⟩ := expose (convert _ _ (suffix result.2))
        exact .inl ⟨_,r,eq.symm ▸ Layout.cons rfl layout,fun s => .cons (cell _ _ (head s)) cx ct ret.gives (cells s)⟩
  · exact .inr stuck

theorem code (bound : i < p.decls.size) (len : p.decls[i]!.arity = 1)
    (entry : Implements p.decls[i]!.op (.chunk xs))
    (nonempty : 0 < xs.size) (pre : Prefix c ty xs.toList e t)
    (suffix : NatCode c p Γ tail t (.chunk ty)) :
    NatCode c p Γ (.call i #[tail]) e (.chunk ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  let post := fun (vs : Array Value) (u : Store) =>
    vs.size = 1 ∧ Strict vs ∧ Produced p u.constants u.memo ∧
    ((ScalarType.chunk ty).rep c).holds ((Prim.chunk xs).run vs,u) (ρ.read e)
  have values : Arguments p env post (debit s) #[] #[tail].toList := by
    refine Arguments.scalar (suffix.ready limit slots) valid .empty ?_
    intro v u prev hs hv
    obtain ⟨ys,r,layout,cells⟩ := expose hv
    exact .nil ⟨rfl,hs,prev,.inl ⟨_,r,.prepend nonempty layout,fun s => pre ρ s (cells s)⟩⟩
  have op := entry
  obtain ⟨key,cert,hop⟩ := op
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound,hop,len,beq_iff_eq,Bool.and_eq_true,ite_self,bind_eq,
    show ∀ u, (get : EvalM Store) u = (u,u) from fun _ => rfl] at live ⊢
  obtain ⟨sz,strict,prev,result⟩ :=
    Realizes.evalArgs (d := d) values ((NoRefuel.call _ _ _ _).start live)
  exact Realizes.callSaturated bound (len.trans sz.symm) (by rw [sz]; decide)
    (fun _ => Realizes.invokePrim bound entry strict result prev) live

end Lean.Kernel.VM.Refinement.Chunk
