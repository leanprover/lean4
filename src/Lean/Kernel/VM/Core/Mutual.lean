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
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Core.HistoryRun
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

import all Lean.Kernel.VM.Core.MutualRun
import all Lean.Kernel.VM.Core.History
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.Predecessor

/-! Compile each component of a mutual recursion with its own result layout. -/

namespace Lean.Kernel.VM.Core.History.Mutual
open Lean Refinement Derive

variable {env : Decls} {p : Program} {Γ : List Slot} {ds : DeclBuffer env}
  {e a b m f n step : Expr} {id : Nat} {k : Kind} {go : Pattern} {ty : ScalarType}
  {major : Code} {pair : Pair}

theorem sound (view : HasFields p)
    (start : BRec.Rules (context env) go k.scheme.root k.scheme)
    (recur : BRec.Rules (context env) go (BRec.child go) k.scheme)
    (meth : Method (context env) f a b k)
    (shape : ∀ ρ : Locals, ρ.read e = task k go m f ρ true (ρ.read n))
    (red : ∀ σ : Locals, Reduces (context env) (σ.read b) ((σ.bind (.bvar k.index)).read step))
    (arg : NatCode (contextAt env p) p Γ major n k.type)
    (checked : ∀ j, j < 2 → Checked env p Γ k id pair a step j)
    (i : Nat) (hi : i < 2) :
    Parameter (contextAt env p) p Γ (.letE major (pair.body k Γ id i))
      (.proj ``PProd i e) (pair.get i).ty.slot := by
  refine ⟨by cases (pair.get i).ty <;> rfl,?_⟩
  intro xs ρ limit slots d s valid
  rw [show (pair.get i).ty.slot.rep (contextAt env p) p =
    (pair.get i).ty.rep (contextAt env p) p by cases (pair.get i).ty <;> rfl]
  cases d
  · rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  rename_i d
  rw [eval_letE]
  apply Realizes.tick
  refine Realizes.bind (arg.sound limit slots d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
  intro v u h
  change Realizes _ _ _ (.proj ``PProd i (ρ.read e))
  rw [shape]
  exact run view limit slots start recur meth red checked true (ρ.read_closed n) h.1 i hi d u h.2

-- Reduce the projection before compiling the chosen component.
def component (next : Lower env) (i : Nat) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.proj ``PProd i e) ds) := do
  let ⟨fn,args,source⟩ := site e []
  let raw ← beta fn args
  let field ← (fieldOf env ``PProd i 1 raw.expr).run' 1
  let value ← next Γ field.expr ds
  return value.expand fun ρ => by
    have eq : ρ.read e = apps (ρ.read fn) (args.map ρ.read) := source ρ
    change Reduces _ (.proj ``PProd i (ρ.read e)) _
    rw [eq]
    exact ((raw.valid ρ).project _ _).trans (field.valid ρ)

theorem widen {p : Program} {x : Code} {a b : MethodResult}
    (w : Widen.Into a b) (src : Parameter (contextAt env p) p Γ x e a.slot) :
    Parameter (contextAt env p) p Γ x e b.slot := by
  refine ⟨by cases b <;> rfl,?_⟩
  intro xs ρ limit slots d s valid live
  have result := src.sound limit slots d s valid live
  exact ⟨w _ _ _ _ result.1,result.2⟩

def startComponent (x : Output env Γ e ds) (dom : Expr) : Output env Γ e ds := Id.run do
  if let .data ty := x.result then
    unless ty matches .record ``PProd.mk .. do return x.initial dom true
  let some target := signatureOf? env Γ dom true | return x
  let some ⟨ty,_,w⟩ := Widen.combine target x.result | return x
  return ⟨x.decls,x.code,ty,x.grows,fun p view h => widen w (x.sound p view h)⟩

def into (x : Output env Γ e ds) (ty : MethodResult) :
    Option (PLift (Widen.Into x.result ty)) := do
  let ⟨joined,_,w⟩ ← Widen.combine ty x.result
  if eq : joined = ty then return ⟨eq ▸ w⟩ else none

-- A function component only requests its predecessor when called.
def suspended (ds : DeclBuffer env) : Code → Bool
  | .lam .. => true
  | .call i #[x,y] =>
    (ds.rev[ds.size-(i+1)]?).any (fun d => d.name == ``PProd.mk && d.op matches .ctor _ 0) &&
      suspended ds x && suspended ds y
  | _ => false

def lower (next : Lower env) (name : Name) (k : Kind) (m f : Expr)
    (arg : Output env Γ n ds) (value : arg.data? = some k.type)
    (meth : Method (context env) f a b k)
    (shape : ∀ (go : Pattern) (ρ : Locals), ρ.read e = task k go m f ρ true (ρ.read n))
    (i : Nat) (hi : i < 2) : Option (Output env Γ (.proj ``PProd i e) ds) := do
  let .lam _ _ (.app (.app (.const ``PProd _) left) right) _ := m | none
  let ⟨go,start,recur⟩ ← BRec.check (context env) k.scheme
  let ⟨source,red⟩ ← bindResult env k.index b
  let l := startComponent (← component (Γ := .ignored :: Γ) next 0 a arg.decls) left
  let r := startComponent (← component (Γ := .ignored :: Γ) next 1 a l.decls) right
  let inputs := Slot.siblings l.result r.result :: k.args Γ
  let x ← component (Γ := inputs) next 0 source r.decls
  let y ← component (Γ := inputs) next 1 source x.decls
  guard ((suspended x.decls x.code || reads x.decls (k.args Γ).length x.code ≤ 1) &&
    (suspended y.decls y.code || reads y.decls (k.args Γ).length y.code ≤ 1))
  let ⟨wx⟩ ← into x l.result
  let ⟨wy⟩ ← into y r.result
  let pair : Pair := ⟨⟨l.result,l.code,x.code⟩,⟨r.result,r.code,y.code⟩⟩
  let id := y.decls.size
  let decl := fun j => (⟨name,Γ.length+1,0,0,.body (pair.body k Γ id j),false⟩ : Decl)
  let decls := (y.decls.push (decl 0)).push (decl 1)
  return ⟨decls,.letE arg.code (pair.body k Γ id i),(pair.get i).ty,
    ((((((arg.grows.trans l.grows).trans r.grows).trans x.grows).trans y.grows).trans
      (.push (decl 0))).trans (.push (decl 1))),fun p view h => by
      obtain ⟨rb,ri⟩ := h.last
      have mid := (Extends.push (decl 1)).trans h
      obtain ⟨lb,li⟩ := mid.last
      have hy := (Extends.push (decl 0)).trans mid
      have hx := y.grows.trans hy
      have hr := x.grows.trans hx
      have hl := r.grows.trans hr
      have ha := l.grows.trans hl
      refine sound (id := id) (pair := pair) view start recur meth (shape go) red
        (arg.data value p view ha) ?_ i hi
      intro j hj
      match j with
      | 0 => exact ⟨⟨lb,congrArg Decl.op li,congrArg Decl.arity li⟩,l.sound p view hl,
        widen wx (x.sound p view hx)⟩
      | 1 => exact ⟨⟨rb,congrArg Decl.op ri,congrArg Decl.arity ri⟩,r.sound p view hr,
        widen wy (y.sound p view hy)⟩
      | _+2 => omega⟩

def project (selectMinor : Bool) (next : Lower env) (i : Nat) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.proj ``PProd i e) ds) := do
  if hi : i < 2 then
    match (dependent := true) e with
    | .app (.app (.app (.const ``Nat.brecOn [_]) m) n) f =>
      let arg ← next Γ n ds
      if value : arg.data? = some .nat then
        let x ← Accumulator.natMethod env f 0 {} selectMinor
        lower next ``Nat.brecOn .nat m f arg value (a := x.start) (b := x.body)
          (method x) (fun _ _ => rfl) i hi
      else none
    | .app (.app (.app (.app (.const ``List.brecOn [_,u]) α) m) n) f =>
      let arg ← next Γ n ds
      let ⟨ty,h⟩ ← evidence arg.data?
      let ⟨⟨elem,packed⟩,eq⟩ ← asList ty
      let x ← Accumulator.listMethod env α f elem packed u 0 {} selectMinor
      lower next ``List.brecOn (.list α elem packed) m f arg (h.trans (congrArg some eq))
        (a := x.start) (b := x.body) (method x) (fun _ _ => rfl) i hi
    | _ => none
  else none

end Lean.Kernel.VM.Core.History.Mutual
