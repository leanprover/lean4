/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Reads
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.AccumulatorSource
import all Lean.Kernel.VM.Core.Accumulator
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Core.HistoryRun
import all Lean.Kernel.VM.Core.Below
import all Lean.Kernel.VM.Core.Unavailable
import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.HistoryChainSource
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecHead
import all Lean.Kernel.VM.Spec

/-! Compile structural recursions. Store the history only for later predecessors. -/

namespace Lean.Kernel.VM.Core.History
open Lean Refinement Derive

variable {env : Decls} {p : Program} {Γ : List Slot} {ds : DeclBuffer env}
  {e a b m f n step : Expr} {id : Nat} {k : Kind} {go : Pattern} {ty : ScalarType}
  {x y major : Code}

-- A recursion step with no changing arguments has the same source
-- equations as an accumulator step with an empty argument vector.
theorem method (x : Accumulator.Step env k f 0) :
    Method (context env) f x.start x.body k := by
  cases k with
  | nat => exact ⟨fun ρ h cl => x.init (ρ.push h cl), fun ρ h cl => x.update (ρ.push h cl)⟩
  | list => exact ⟨fun ρ h cl => x.init (ρ.push h cl), fun ρ h a t cl => x.update (ρ.push h cl) a t⟩

theorem sound {again : Nat} {share : Bool} (view : HasFields p)
    (link : Loop.Link p id Γ (body k Γ id again share x y))
    (can : Supported env p Γ k id go again)
    (start : BRec.Rules (context env) go k.scheme.root k.scheme)
    (recur : BRec.Rules (context env) go (BRec.child go) k.scheme)
    (meth : Method (context env) f a b k)
    (shape : ∀ ρ : Locals, ρ.read e = task k go m f ρ true (ρ.read n))
    (red : ∀ σ : Locals, Reduces (context env) (σ.read b) ((σ.bind (.bvar k.index)).read step))
    (arg : NatCode (contextAt env p) p Γ major n k.type)
    (base : NatCode (contextAt env p) p (.ignored :: Γ) x a ty)
    (rhs : NatCode (contextAt env p) p (Slot.below (.data ty) 0 :: k.args Γ) y step ty) :
    NatCode (contextAt env p) p Γ (.letE major (body k Γ id again share x y)) e ty := by
  apply NatCode.ofSucc
  intro xs ρ limit slots d s valid
  rw [eval_letE,shape]
  apply Realizes.tick
  refine Realizes.bind (arg.sound limit slots d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
  intro v u h
  exact (run view limit slots link can start recur meth red base rhs true (ρ.read_closed n) h.1).1 d u h.2

-- A list-valued recursion may return part of the original spine.
-- Include the input's representation even for fields of the elements.
def includeTail (k : Kind) (m : Expr) (x : Output env Γ a ds) : Output env Γ a ds := Id.run do
  let .list α _ _ := k | return x
  let .lam _ _ (.app (.const ``List _) β) _ := m | return x
  unless α.liftLooseBVars 0 1 == β do return x
  match eq : x.data? with
  | none => return x
  | some t =>
    let some ⟨ty,w,_⟩ := Widen.common t k.type | return x
    return .scalar x.decls x.code ty x.grows fun p view h =>
      w.code (x.data eq p view h)

def lower (next : Lower env) (name : Name) (k : Kind) (m f : Expr)
    (arg : Output env Γ n ds) (value : arg.data? = some k.type)
    (makeStep : (n : Nat) → Option (Accumulator.Step env k f n))
    (shape : ∀ (go : Pattern) (ρ : Locals), ρ.read e = task k go m f ρ true (ρ.read n)) :
    Option (Output env Γ e ds) := do
  let baseStep ← makeStep 0
  let a := baseStep.start
  let b := baseStep.body
  let meth := method baseStep
  let ⟨go,start,recur⟩ ← BRec.check (context env) k.scheme
  let ⟨source,red⟩ ← bindResult env k.index b
  let ⟨fn,args,shape'⟩ := site a []
  let first ← beta fn args
  let base := lowerArm next (.ignored :: Γ) first.expr arg.decls
  let startValue : Output env (.ignored :: Γ) a arg.decls := base.expand fun ρ => by
    have eq : ρ.read a = apps (ρ.read fn) (args.map ρ.read) := shape' ρ
    rw [eq]
    exact first.valid ρ
  -- An erased element type can still be recovered from the input list.
  let hints : List Slot := match k with
    | .list (.bvar i) elem _ =>
      if Γ[i]? matches some (.typeHint _) then Γ else Γ.set i (.typeHint elem)
    | _ => Γ
  let empty := arg.result matches .data (.emptyList _)
  let init := if empty && (startValue.result matches .data (.emptyList _)) then startValue
    else includeTail k m (startValue.withMotive m 0 (.ignored :: hints))
  match kind : init.result with
  | .more .. =>
    -- The seed reveals the arguments needed by the recursive result.
    -- Verify the two arms again with those arguments on the source stack.
    Accumulator.lower (fn := e) next name k {} m f arg value (fun size _ => makeStep size)
      (shape go) [] (fun _ => rfl) (Accumulator.arguments init.result)
  | .data initial =>
    let ctx := fun t => Slot.below (.data t) 0 :: k.args Γ
    let step := if empty then blockedCall (ctx initial) source init.decls .bottom
      else lowerArm next (ctx initial) source init.decls
    let ⟨out,step,_,ok,widen,cast⟩ ← checkLoopStep next ctx initial step
    let seek ← lookup Γ k go step.decls
    let share := decide (1 < reads step.decls (k.args Γ).length step.code .possible)
    let code := body k Γ seek.table.size seek.index share init.code step.code
    let decl : Decl := ⟨name,Γ.length+1,0,0,.body code,false⟩
    return .scalar (seek.table.push decl) (.letE arg.code code) out
      (((arg.grows.trans init.grows).trans step.grows).trans
        (seek.grows.trans (.push _))) fun p view last => by
        obtain ⟨bound,index⟩ := last.last
        have mid := (Extends.push decl).trans last
        have keep := seek.grows.trans mid
        exact sound (id := seek.table.size) (again := seek.index) (share := share) view
          ⟨bound,by rw [index],by rw [index]⟩ (seek.valid p mid) start recur meth (shape go) red
          (arg.data value p view (init.grows.trans (step.grows.trans keep)))
          (widen.code (init.raw kind p view (step.grows.trans keep)))
          (cast.code (step.data ok p view keep))

def natural (selectMinor : Bool) (next : Lower env) (u : Level) (m : @& Expr) (n f : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.app (.const ``Nat.brecOn [u]) m) n) f) ds) := do
  let arg ← next Γ n ds
  if value : arg.data? = some .nat then
    lower next ``Nat.brecOn .nat m f arg value
      (fun size => Accumulator.natMethod env f size {} selectMinor) (fun _ _ => rfl)
  else none

def list (selectMinor : Bool) (next : Lower env) (v u : Level) (α : Expr)
    (m : @& Expr) (n f : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.app (.app (.const ``List.brecOn [v,u]) α) m) n) f) ds) := do
  let arg ← next Γ n ds
  let ⟨ty,h⟩ ← evidence arg.data?
  let ⟨⟨elem,packed⟩,eq⟩ ← asList ty
  lower next ``List.brecOn (.list α elem packed) m f arg (h.trans (congrArg some eq))
    (fun size => Accumulator.listMethod env α f elem packed u size {} selectMinor) (fun _ _ => rfl)

end Lean.Kernel.VM.Core.History
