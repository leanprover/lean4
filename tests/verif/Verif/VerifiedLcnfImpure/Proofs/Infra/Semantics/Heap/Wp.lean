module

public import Lean.Compiler.LCNF.Semantics.Heap.Wp
public import Lean.Compiler.LCNF.Semantics.Heap.Value
import all Lean.Compiler.LCNF.Basic

/-!
Marking a heap object as persistent (`Heap.State.markPersistent`) and the initial heap of a module
(`Heap.Init`), for the Heap-level semantics of `Semantics/Heap/Wp.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Heap

namespace Heap.State

open Classical in
/-- `lean_mark_persistent`: every object reachable from `v` gets reference count zero. -/
noncomputable def markPersistent (σ : State) (v : Val) : State := {
  σ with
  heap := fun a => (σ.heap a).map fun o => if σ.Reaches v a then { o with rc := 0 } else o
}

end Heap.State

/--
Module initialization: the body of each constant runs in turn, and its result is marked persistent
and stored as the value of the constant. Declarations with parameters and external declarations are
skipped.
-/
protected noncomputable def Heap.Init (S : Sigs) (Δ : Env)
    : List (Decl .impure) → Impure.Trace → Heap.State → (Impure.Trace → Heap.State → Prop) → Prop
  | [], t, σ, K => K t σ
  | decl :: decls, t, σ, K =>
    match decl.value with
    | .code c =>
      if decl.params.isEmpty then
        Code.Wp S Δ none JEnv.empty ValEnv.empty t
          (fun t' rv σ' =>
            ∃ v, rv = .single v ∧ v.HasTy decl.type ∧
            Heap.Init S Δ decls t'
              {
                σ'.markPersistent v with
                globals := fun g => if g = decl.name then some v else σ'.globals g
              }
              K)
          c σ
      else
        Heap.Init S Δ decls t σ K
    | .extern .. => Heap.Init S Δ decls t σ K

end Lean.Compiler.LCNF.Sem
