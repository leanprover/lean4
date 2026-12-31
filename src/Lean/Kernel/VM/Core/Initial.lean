/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude

import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode

/-!
Choose the result layout before compiling a recursive step. The initial
value can occupy a single constructor of a sum. The step must preserve
the layout chosen for the whole loop.
-/

namespace Lean.Kernel.VM.Core
open Lean Refinement

-- A declared sum lists constructors in tag order. Index it once when
-- checking a subset inferred from a collection in a different order.
def Widen.index {dst : ScalarType} : (ty : ScalarType) → Widen ty dst →
    Array {x // Widen x dst} → Array {x // Widen x dst}
  | .choice a b, w, rows =>
    index b (fun c v t h => w c v t (.inr h))
      (rows.push ⟨a, fun c v t h => w c v t (.inl h)⟩)
  | t, w, rows => rows.push ⟨t, w⟩

def Widen.subset {dst : ScalarType} (rows : Array {x // Widen x dst}) :
    (src : ScalarType) → Option (PLift (Widen src dst))
  | .choice a b => do
    guard (a matches .record ..)
    let ⟨l⟩ ← subset rows a
    let ⟨r⟩ ← subset rows b
    return ⟨fun c v t h => Or.elim h (l c v t) (r c v t)⟩
  | .record n tag fs => do
    let ⟨ty, w⟩ ← rows[tag]?
    if eq : ty = .record n tag fs then return ⟨eq ▸ w⟩ else none
  | _ => none

def Widen.into (src dst : ScalarType) : Option (PLift (Widen src dst)) := do
  if let .choice (.record _ 0 _) (.choice _ (.choice _ _)) := dst then
    if let .choice .. := src then
      if eq : src = dst then return ⟨eq ▸ Widen.refl⟩
      if let some ok := Widen.subset (Widen.index dst .refl #[]) src then return ok
  let ⟨ty,_,w⟩ ← Widen.common dst src
  if eq : ty = dst then return ⟨eq ▸ w⟩ else none

theorem Widen.callback {c p Γ x e args src dst} (w : Widen src dst)
    (cb : Callback c p Γ x e args src) : Callback c p Γ x e args dst := by
  constructor
  intro frame ρ limit bindings d st valid live
  obtain ⟨⟨plain,hold⟩,pv⟩ := cb.sound limit bindings d st valid live
  refine ⟨⟨plain,fun vs us fields s ok k h => ?_⟩,pv⟩
  have result := hold vs us fields s ok k h
  exact ⟨w c _ _ result.1,result.2⟩

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {e : Expr}

def Output.joined (x : Output env Γ e ds) (ty : MethodResult) (w : Widen.Into x.result ty) :
    Output env Γ e ds :=
  ⟨x.decls,x.code,ty,x.grows,fun p view h => by
    refine ⟨by cases ty <;> rfl,?_⟩
    intro xs ρ limit slots d s valid live
    have result := (x.sound p view h).sound limit slots d s valid live
    exact ⟨w _ _ _ _ result.1,result.2⟩⟩

structure LoopStep (env : Decls) (ctx : ScalarType → List Slot)
    (e : Expr) (ds : DeclBuffer env) (initial : ScalarType) where
  out : ScalarType
  step : Output env (ctx out) e ds
  ty : ScalarType
  result : step.data? = some ty
  start : Widen initial out
  finish : Widen ty out

-- A layout change can propagate through a different field each iteration.
-- Reuse emitted declarations and check the whole step at the widened layout.
def checkLoopStep (next : Lower env) (ctx : ScalarType → List Slot) (initial : ScalarType)
    (step : Output env (ctx initial) e ds) : Option (LoopStep env ctx e ds initial) :=
  -- Each pass can duplicate the previous layout in several fields.
  go 8 initial Widen.refl step
where
  go (fuel : Nat) (current : ScalarType) (start : Widen initial current)
      (step : Output env (ctx current) e ds) : Option (LoopStep env ctx e ds initial) := do
    let ⟨ty,ok⟩ ← evidence step.data?
    let ⟨out,w,finish⟩ ← Widen.common current ty
    if eq : out = current then
      return ⟨current,step,ty,ok,start,eq ▸ finish⟩
    let remaining+1 := fuel | none
    let budget+1 := step.decls.layouts.loopRetries | none
    let retry ← next (ctx out) e { step.decls with layouts.loopRetries := budget }
    go remaining out (start.trans w)
      ⟨retry.decls,retry.code,retry.result,step.grows.trans retry.grows,retry.sound⟩

def Output.initial (x : Output env Γ e ds) (dom : Expr)
    (packLists := false) (hints : List Slot := Γ) : Output env Γ e ds := Id.run do
  match eq : x.data? with
  | none => return x
  | some ty =>
    unless ty == .bottom || (ty matches .record ..) || (packLists && (ty matches .choice ..)) do return x
    -- A partial motive cannot describe all recursive results. Keep the
    -- concrete seed and let the step widen it on the next pass.
    let (layouts,layout) := if packLists then
      cachedSignature env hints dom x.decls.layouts (complete := ty != .bottom)
      else cachedLiteral env hints dom x.decls.layouts
    let x := { x with decls := { x.decls with layouts } }
    let some (.data target) := layout | return x
    let some ⟨out,_,w⟩ := Widen.common target ty | return x
    return .scalar x.decls x.code out x.grows fun p view keep =>
      w.code (x.data eq p view keep)

-- A step can map over any level of a nested list.
def pack : (t : ScalarType) → {u // Widen t u}
  | .emptyList t => let ⟨u,h⟩ := pack t; ⟨.chunk u,Widen.empty.trans h.packed⟩
  | .list t => let ⟨u,h⟩ := pack t; ⟨.chunk u,h.packed⟩
  | .chunk t => let ⟨u,h⟩ := pack t; ⟨.chunk u,h.chunk⟩
  | .quot t => let ⟨u,h⟩ := pack t; ⟨.quot u,h.quot⟩
  | t => ⟨t,Widen.refl⟩

def Output.foldInput (x : Output env Γ e ds) (dom : Expr) : Output env Γ e ds :=
  match eq : x.data? with
  | some t =>
    if t matches .list _ | .chunk _ | .quot _ then
      let ⟨u,h⟩ := pack t
      .scalar x.decls x.code u x.grows fun p view keep => h.code (x.data eq p view keep)
    else x.initial dom
  | _ => x.initial dom

def Output.withMotive (x : Output env Γ e ds) (m : Expr) (size : Nat)
    (hints : List Slot := Γ) : Output env Γ e ds :=
  match x.data?, m with
  | some (.list _), _ | some (.chunk _), _ | some (.quot _), _ => x.foldInput m
  -- A step can map a callback over a list stored in the recursive result.
  | _, .lam _ _ fn _ => x.initial (fn.getForallBodyMaxDepth size) (packLists := true) (hints := hints)
  | _, _ => x

end Lean.Kernel.VM.Core
