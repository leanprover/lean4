/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.LCNF.CompilerM
import Lean.Compiler.LCNF.DependsOn

namespace Lean.Compiler.LCNF

/--
All paths must reach an explicit release of the temporary. In between, only direct calls may
read it. They must borrow it because it stays live and there is no increment. In particular,
exclude projections whose release could be fused with a field transfer by the emitter.
-/
def releasedHere (x : FVarId) (code : Code .impure) : Nat → Bool
  | 0 => false
  | n + 1 =>
    match code with
    | .dec y count _ persistent _ k =>
      if y == x then count == 1 && !persistent else releasedHere x k n
    | .inc y _ _ _ k => y != x && releasedHere x k n
    | .sset (k := k) .. | .uset (k := k) .. => releasedHere x k n
    | .let d k =>
      ((d.value matches .fap ..) || !d.value.dependsOn {x}) && releasedHere x k n
    | .cases c => c.discr != x && c.alts.all fun alt => releasedHere x alt.getCode n
    | _ => false

/--
Recognize fields acquired for a fresh temporary from a borrowed parameter. The parameter
keeps them alive until the temporary is released, including across calls that retain it.
The C emitter acquires the marked slots at release only if a reference escaped.
-/
public partial def borrowedFields? (ps : Array (Param .impure)) (code : Code .impure) :
    CompilerM (Option (FVarId × Nat × Nat × Code .impure)) := go code []
where
  go (c : Code .impure) (incs : List FVarId) :
      CompilerM (Option (FVarId × Nat × Nat × Code .impure)) := do
    match c with
    | .inc x 1 _ false k => if incs.length == 8 then return none else go k (x :: incs)
    | .let d k =>
      let .ctor info args := d.value | return none
      if args.size != info.size || args.size > 8 || incs.isEmpty || !releasedHere d.fvarId k 32 then return none
      let mut mask := 0
      for x in incs do
        let some i := args.idxOf? (.fvar x) | return none
        let bit := 1 <<< i
        if mask &&& bit != 0 then return none
        let root := match ← findLetValue? (pu := .impure) x with
          | some (.oproj _ p) => p
          | _ => x
        unless ps.any (fun p => p.borrow && p.fvarId == root) do return none
        mask := mask ||| bit
      return some (d.fvarId, args.size, mask, c)
    | _ => return none

end Lean.Compiler.LCNF
