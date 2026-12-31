/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Variant
import all Lean.Kernel.VM.Core.Environment
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Boolean
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Boolean builtins. The declaration checks use holes for the operands. -/

namespace Lean.Kernel.VM.Core
open Lean Derive Refinement
variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}

def boolNot (next : Lower env) (a : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.const ``Bool.not []) a) ds) := do
  let x ← next.expect .bool Γ a ds
  let pat := Pattern.app (.const ``Bool.not 0) (.hole 0)
  match impl : builtin? ``Bool.not with
  | some (.unary f) =>
    if h : x.data? = some .bool ∧ validateUnary (context env) pat f then
      return .call ``Bool.not (.unary f) impl #[x.code] .bool x.decls x.grows fun p view keep ok =>
        .checkedUnary (a := a) (fun ρ => ⟨_, inst_closed ρ a a a, rfl, rfl, rfl⟩)
          h.2 ok.bound (implements ok) (x.data h.1 p view keep)
    else none
  | _ => none

-- A Boolean used as the condition of an if-expression is compared with true.
def withTrue (pat : Pattern) := pat.replace fun i =>
  if i = 1 then .const ``Bool.true 0 else .hole i

theorem identity {c p x e a pat}
    (site : InstanceOf e a (.const ``Bool.true []) pat)
    (ok : checkUnary c (withTrue pat) id) (arg : NatCode c p Γ x a .bool) :
    NatCode c p Γ x e .bool := by
  refine NatCode.retype ?_ arg
  intro ρ v value
  obtain ⟨σ,closed,left,right,eq⟩ := site ρ
  have changed : Soundness.fill σ (withTrue pat) = ρ.read e := by
    rw [eq,withTrue,Soundness.fill_replace]
    congr 1
    funext i
    by_cases h : i = 1
    · subst i; exact right.symm
    rw [ite_eq_right h]
    rfl
  rcases value with ⟨b,eq,ret⟩|stuck
  · rw [← left] at ret
    exact .inl ⟨b,eq,changed ▸ checkUnary_sound ok closed ret⟩
  · exact .inr stuck

abbrev WithTrueCheck (env : Decls) (pat : Pattern) :=
  Thunk (Decidable (checkUnary (context env) (withTrue pat) id = true))

def decisionPattern (n : Name) : Pattern :=
  .app (.app (.const ``Decidable.decide 0) (.hole 2))
    (.app (.app (.const n 0) (.hole 0)) (.hole 1))

abbrev BoolEqCheck (env : Decls) (n : Name) := WithTrueCheck env (decisionPattern n)

abbrev BoolShortCheck (env : Decls) (n : Name) (stop : Bool) :=
  Thunk (Decidable (checkShort (context env)
    (.app (.app (.const n 0) (.hole 0)) (.hole 1)) stop stop = true))

def boolEq (next : Lower env) (e a b : Expr) (pat : Pattern) (site : InstanceOf e a b pat)
    (ds : DeclBuffer env) (check : WithTrueCheck env pat := Thunk.mk fun _ => inferInstance) : Option (Output env Γ e ds) := do
  let x ← next.expect .bool Γ a ds
  match hb : b with
  | .const ``Bool.true [] =>
    if let .isTrue valid := check.get then
      if h : x.data? = some .bool then
        return .scalar x.decls x.code .bool x.grows fun p view keep =>
          identity (hb ▸ site) valid (x.data h p view keep)
  | _ => pure ()
  let y ← next.expect .bool Γ b x.decls
  match impl : builtin? ``Bool.beq with
  | some (.binary f) =>
    if h : x.data? = some .bool ∧ y.data? = some .bool ∧ validateBinary (context env) pat f then
      return .call ``Bool.beq (.binary f) impl #[x.code, y.code] .bool y.decls
        (x.grows.trans y.grows) fun p view keep ok =>
          .checkedBinary site h.2.2 ok.bound (implements ok)
            (x.data h.1 p view (y.grows.trans keep)) (y.data h.2.1 p view keep)
    else none
  | _ => none

def boolDecide (next : Lower env) (n : Name) (check : BoolEqCheck env n) (prop a b : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.const ``Decidable.decide []) prop)
      (.app (.app (.const n []) a) b)) ds) :=
  boolEq next _ a b (decisionPattern n)
    (fun ρ => ⟨_, inst_closed ρ a b prop, rfl, rfl, rfl⟩) ds check

def boolBEq (next : Lower env) (a b : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.const ``Bool.beq []) a) b) ds) :=
  boolEq next _ a b (.app (.app (.const ``Bool.beq 0) (.hole 0)) (.hole 1))
    (fun ρ => ⟨_, inst_closed ρ a b a, rfl, rfl, rfl⟩) ds

def boolShort (next : Lower env) (n : Name) (a b : Expr) (stop : Bool)
    (check : BoolShortCheck env n stop) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.const n []) a) b) ds) := do
  let x ← next.expect .bool Γ a ds
  -- Only the non-stopping arm demands the second operand.
  let y := (next.expect .bool Γ b x.decls).getD (blockedCall Γ b x.decls .bool)
  let ⟨info,layout⟩ ← boolLayout env stop
  let pat := Pattern.app (.app (.const n 0) (.hole 0)) (.hole 1)
  let .isTrue valid := check.get | none
  if ok : x.data? = some .bool ∧ y.data? = some .bool then
    let r := y.decls.boolean stop
    let arm := Code.call r.id #[]
    let alts := if stop then #[y.code,arm] else #[arm,y.code]
    return .scalar r.table
      (.cases ``Bool x.code #[``Bool.false, ``Bool.true] alts) .bool
      ((x.grows.trans y.grows).trans r.grows) fun p fields keep => by
        obtain ⟨lt,atIndex⟩ := r.atIndex keep
        have tail := r.grows.trans keep
        have lh := x.data ok.1 p fields (y.grows.trans tail)
        have rh := y.data ok.2 p fields tail
        apply NatCode.short (c := contextAt env p) (e := .app (.app (.const n []) a) b) (a := a) (b := b) (pat := pat) (stop := stop) (out := stop)
          (i := r.id) (fun ρ => ⟨_, inst_closed ρ a b a, rfl, rfl, rfl⟩) valid _ _ _ lh
        · cases stop <;> exact rh
        · intro reason; rw [fields]; rfl
        · exact ⟨lt,by rw [atIndex]; rfl,by rw [atIndex]; rfl,by rw [atIndex]; rfl,rfl,
            by cases stop <;> rfl,info,layout.lookup,layout.arity,layout.params,layout.fields⟩
        · cases stop <;> rfl
  else none

end Lean.Kernel.VM.Core
