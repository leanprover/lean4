/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.BRecRun
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.FixRules
import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Refinement.FixRun
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Partial

/-! A fixed point may be called directly or returned as a partial application. -/

namespace Lean.Kernel.VM.Refinement.Fix
open Lean
open Soundness (Closed)

variable {c : Context} {p : Program} {env : Array Value}
  {α β : ScalarType} {x f h a b : Spec.Term}
  {id : Nat} {e m g : Code} {Γ : List Slot} {A B H F X : Expr}
  {go : Derive.Pattern}

structure Layout (p : Program) (id : Nat) where
  loop : Nat
  stop : Nat
  body : Code
  bound : id < p.decls.size
  op : p.decls[id]!.op = .body body
  arity : p.decls[id]!.arity = 5
  entry : body = fixBody loop ∨ body = .memo id (fixBody loop)
  link : Link p loop stop

theorem Layout.invoke {δ : ScalarType}
    (layout : Layout p id) (limit : EnoughBytes c)
    (fields : FieldRules p) (program : c.program = some p)
    (rules : Rules c go) (ca : Closed a) (cb : Closed b) (ch : Closed h) (cf : Closed f)
    (size : ∀ s, (CallbackRep c p (domain α) .nat).holds (env[2]!,s) h)
    (step : ∀ s, (CallbackRep c p (signature δ β) β).holds (env[3]!,s) f)
    (widen : ∀ v t, (α.rep c).holds v t → (δ.rep c).holds v t)
    (cx : Closed x) (input : ∀ s, (α.rep c).holds (env[4]!,s) x) :
    Ready c p env layout.body β (apps (.const ``WellFounded.Nat.fix 2) [a,b,h,f,x]) := by
  have out := run limit fields program layout.link rules ca cb ch cf size step widen cx input
  rcases layout.entry with eq|eq
  · rw [eq]; exact out
  rw [eq]
  intro d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d => exact Realizes.memo valid ⟨layout.bound,eq ▸ layout.op⟩ out β.independent

def term (a b h f : Expr) (us : List Level) :=
  mkApp4 (.const ``WellFounded.Nat.fix us) a b h f

variable {us : List Level}

theorem source (len : us.length = 2) (ρ : Locals) :
    ρ.read (term A B H F us) = apps (.const ``WellFounded.Nat.fix 2)
      [ρ.read A,ρ.read B,ρ.read H,ρ.read F] := by
  simp only [term,Locals.read,mkApp4,Spec.read,len]; rfl

theorem pap (layout : Layout p id) (fields : FieldRules p)
    (program : c.program = some p) (rules : Rules c go) (len : us.length = 2)
    (size : Callback c p Γ m H (domain α) .nat)
    (step : Callback c p Γ g F (signature α β) β) :
    Callback c p Γ (.call id #[.erased,.erased,m,g]) (term A B H F us) (domain α) β := by
  constructor
  intro env ρ limit slots d s valid
  rw [source len]
  refine Callback.captureTo layout.bound (by rw [layout.arity]; change 4 < 5; decide)
    (by rw [layout.op]; rfl) (by change 1 ≠ 0; decide) ?_
  refine BRec.forwardPrefix (args := [.erased,.erased]) (tail := [m,g]) c ?_ valid ?_
  · intro a ha; simp at ha; subst a; rfl
  intro z prev
  have mh : Accept p env m (CallbackRep c p (domain α) .nat) (ρ.read H) := size.sound limit slots
  have fg : Accept p env g (CallbackRep c p (signature α β) β) (ρ.read F) := step.sound limit slots
  refine mh.push prev ?_
  intro v w ok after
  refine fg.push after ?_
  intro fn s body before
  refine .nil ⟨rfl,before,?_⟩
  rintro ⟨ys⟩ us args w prev k
  change RecordFields c [α.rep c] ys us at args
  cases args with
  | cons cx input tail =>
    cases tail
    refine Realizes.callBody layout.bound layout.op layout.arity.symm (by rw [layout.arity]; decide) ?_
    intro d
    exact layout.invoke limit fields program rules (ρ.read_closed A) (ρ.read_closed B)
      (ρ.read_closed H) (ρ.read_closed F) (fun _ => ok) (fun _ => body) (fun _ _ h => h) cx input d _
      (by rwa [countCall_constants,countCall_memo])

theorem saturatedWith {δ : ScalarType} (layout : Layout p id) (fields : FieldRules p)
    (program : c.program = some p) (rules : Rules c go) (len : us.length = 2)
    (size : Callback c p Γ m H (domain α) .nat)
    (step : Callback c p Γ g F (signature δ β) β) (arg : NatCode c p Γ e X α)
    (widen : ∀ v t, (α.rep c).holds v t → (δ.rep c).holds v t) :
    NatCode c p Γ (.call id #[.erased,.erased,m,g,e]) (.app (term A B H F us) X) β := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  have eq : ρ.read (.app (term A B H F us) X) =
      apps (.const ``WellFounded.Nat.fix 2) [ρ.read A,ρ.read B,ρ.read H,ρ.read F,ρ.read X] := by
    change Spec.Term.app (ρ.read (term A B H F us)) (ρ.read X) = _
    rw [source len]
    rfl
  rw [eq]
  refine Realizes.evalBody layout.bound layout.op (by simp [layout.arity]) ?_
  refine BRec.forwardPrefix (args := [.erased,.erased]) (tail := [m,g,e]) c ?_ valid ?_
  · intro a ha; simp at ha; subst a; rfl
  intro z prev
  have mh : Accept p env m (CallbackRep c p (domain α) .nat) (ρ.read H) := size.sound limit slots
  have fg : Accept p env g (CallbackRep c p (signature δ β) β) (ρ.read F) := step.sound limit slots
  have xe : Accept p env e (α.rep c) (ρ.read X) := arg.sound limit slots
  refine mh.push prev ?_
  intro v w ok after
  refine fg.push after ?_
  intro fn s body before
  refine xe.push before ?_
  intro y u val latest
  refine .nil ⟨layout.arity.symm,fun d => ?_⟩
  exact layout.invoke (env := #[.erased,.erased,v,fn,y]) limit fields program rules
    (ρ.read_closed A) (ρ.read_closed B) (ρ.read_closed H) (ρ.read_closed F) (fun _ => ok) (fun _ => body) widen (ρ.read_closed X)
    (ScalarType.restate val) d _ (by rwa [countCall_constants,countCall_memo])

theorem saturated (layout : Layout p id) (fields : FieldRules p)
    (program : c.program = some p) (rules : Rules c go) (len : us.length = 2)
    (size : Callback c p Γ m H (domain α) .nat)
    (step : Callback c p Γ g F (signature α β) β) (arg : NatCode c p Γ e X α) :
    NatCode c p Γ (.call id #[.erased,.erased,m,g,e]) (.app (term A B H F us) X) β :=
  saturatedWith layout fields program rules len size step arg (fun _ _ h => h)

end Lean.Kernel.VM.Refinement.Fix
