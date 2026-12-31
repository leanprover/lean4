/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Spec

/-!
A dependent pair can hold another pair of proofs that a recursor unpacks.
Keep the constructor when visible from the syntax or the theorem's type.
Neither its fields nor the theorem's arguments need to be evaluated.
-/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def proofFields : Nat → FieldTypes
  | 0 => .nil
  | n+1 => .cons .erased (proofFields n)

theorem erasedFields (c : Refinement.Context) {us : List Spec.Term}
    (closed : ∀ t ∈ us, Soundness.Closed t) :
    RecordFields c ((proofFields us.length).reps c) (List.replicate us.length .erased) us := by
  induction us with
  | nil => exact .nil
  | cons a us ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .cons (closed a (by simp)) (fun _ => .inl rfl) (ih (fun _ h => closed _ (.tail _ h)))

variable {env : Decls} {Γ : List Slot} {e : Expr}

def proofRecord (ds : DeclBuffer env) (n : Name) (tag size : Nat)
    (source : ∀ ρ : Locals, ∃ us, Returns (context env) (ρ.read e) [] (.ctor n us) ∧
      us.length = size ∧ ∀ t ∈ us, Soundness.Closed t) : Output env Γ e ds :=
  let ty := ScalarType.record n tag (proofFields size)
  let result := Value.ctor n tag (Array.replicate size .erased)
  let decl : Decl := ⟨n,0,0,0,.prim (.general 0 0 fun _ => result),false⟩
  .scalar (ds.push decl) (.call ds.size #[]) ty (.push decl) fun p _ h => by
    obtain ⟨lt,atIndex⟩ := h.last
    constructor
    intro vs ρ _ _ d s valid
    refine Realizes.constant valid ⟨lt,by rw [atIndex]⟩ ?_ ty.independent
    intro k s' ok
    apply Realizes.invokeGeneral (f := fun _ => result) (arity := 0) (mask := 0)
      lt ⟨_,_,by rw [atIndex]⟩ Strict.empty _ ok
    obtain ⟨us,ret,len,closed⟩ := source ρ
    refine .inl ⟨_,rfl,us,ret,?_⟩
    rw [Array.toList_replicate,← len]
    exact erasedFields _ closed

theorem proofHead {c : Refinement.Context} {n : Name} {k : Nat} {t : TheoremVal}
    {ctor : ConstructorVal} {args : List Spec.Term}
    (prim : Spec.primitive? c.env c.limit n k = none)
    (lookup : c.env.find? n = some (.thmInfo t)) (arity : t.levelParams.length = k)
    (head : Spec.proofConstructor? c.env t.type args.length = some ctor) :
    Returns c (apps (.const n k) args) [] (.ctor ctor.name (List.replicate ctor.numFields .stuck)) := by
  apply (Returns.apps_iff _).mpr
  refine ⟨1, ?_⟩
  simp [Spec.eval, Spec.step, Spec.constant, prim, lookup, ConstantInfo.levelParams,
    ConstantInfo.toConstantVal, arity, guard, head]

def proofField (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  let ⟨.const n us,args,source⟩ := site e [] | none
  match hp : Spec.primitive? (context env).env (context env).limit n us.length with
  | some _ => none
  | none =>
    match lookup : (context env).env.find? n with
    | some (.thmInfo t) =>
      if h : t.levelParams.length = us.length then
        match head : Spec.proofConstructor? (context env).env t.type args.length with
        | none => none
        | some ctor => return proofRecord ds ctor.name ctor.cidx ctor.numFields (by
            intro ρ
            have shape : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
            rw [shape]
            refine ⟨_,proofHead (ctor := ctor) hp lookup h (by rw [List.length_map]; exact head),List.length_replicate ..,?_⟩
            intro t mem
            have eq : t = .stuck := (List.mem_replicate.mp mem).2
            subst t
            exact fun _ _ => rfl)
      else none
    | some (.ctorInfo info) => do
      let some (.inductInfo ind) := env.find? info.induct | none
      guard ind.hasEta
      if h : info.levelParams.length = us.length ∧ args.length = info.numParams + info.numFields then
        return proofRecord ds n info.cidx info.numFields (by
          intro ρ
          have shape : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
          rw [shape,← List.take_append_drop info.numParams (args.map ρ.read)]
          have len : ((args.map ρ.read).drop info.numParams).length = info.numFields := by simp [h.2]
          refine ⟨_,Returns.ctor hp lookup h.1 (by simp [h.2]) len,len,?_⟩
          intro t mem
          obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop mem)
          exact ρ.read_closed a)
      else none
    | _ => none

end Lean.Kernel.VM.Core
