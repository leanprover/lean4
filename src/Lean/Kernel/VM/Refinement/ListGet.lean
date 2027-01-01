/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Number

import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ListBang
import all Lean.Kernel.VM.Refinement.ListSlice
import all Lean.Kernel.VM.Symbolic

/-! List lookup on a finite spine. The active equations determine both Option constructors. -/

namespace Lean.Kernel.VM.Refinement.ListGet
open Lean Derive
open Soundness (fill slots Closed fill_replace)
open ArrayOps (Spine)

def rename : Nat → Pattern
  | 1 => .hole 1
  | 3 => .hole 3
  | 6 => .hole 4
  | 7 => .hole 2
  | _ => .hole 0

def update := Loop.drop.update

def check (c : Context) := ListIndex.check c .optional

def value : List Value → Value
  | [] => .ctor ``Option.none 0 #[]
  | x :: _ => .ctor ``Option.some 1 #[x]

variable {c : Context} {ty : ScalarType} {s : Store} {xs : List Value} {rest : Option Value}
  {a t b m u : Spec.Term} {n : Nat}

theorem freshAt (p : Pattern) (a t b m u x y k : Spec.Term) :
    fill (slots a m b u t x y k) (p.replace rename) = fill (slots a m b u t) (p.replace rename) := by
  simp only [fill_replace]
  congr 1
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem fresh (p : Pattern) (a t b x y k : Spec.Term) :
    fill (slots a a b a t x y k) (p.replace rename) = fill (slots a a b a t) (p.replace rename) :=
  freshAt p a t b a a x y k

theorem next (p : Pattern) (a t b x y k : Spec.Term) :
    fill (slots a m b u t x y k) ((p.replace rename).replace update) =
      fill (slots a m k u y) (p.replace rename) := by
  simp only [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem lookup (ok : check c) (ca : Closed a) (ct : Closed t) (cb : Closed b)
    (src : Spine c.model (fun x u => (ty.rep c).holds (x,s) u) xs rest t)
    (available : xs.drop n = [] → rest = none)
    (hn : Returns c b [] (.nat n)) (small : numBytes n ≤ c.limit) :
    (OptionRep (ty.rep c)).holds (value (xs.drop n),s) (apps (.const ``List.get?Internal 1) [a,t,b]) := by
  rw [show value (xs.drop n) = ListIndex.optional (xs.drop n) by
    cases xs.drop n <;> rfl]
  exact ListIndex.lookup (op := .optional) (deflt := .erased) ok ca ct cb ca src available
    (by intro h; contradiction) (by intro h; contradiction) hn small

end Lean.Kernel.VM.Refinement.ListGet
