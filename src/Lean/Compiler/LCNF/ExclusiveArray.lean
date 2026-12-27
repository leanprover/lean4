/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.LCNF.Basic

namespace Lean.Compiler.LCNF

def returnsExclusiveArray (fn : Name) : Bool :=
  fn == ``Array.push || fn == ``Array.set || fn == ``Array.uset ||
  fn == ``Array.emptyWithCapacity || fn == ``Array.mkEmpty ||
  fn == ``Array.ensureExclusive || fn == ``Array.pop || fn == ``Array.swap ||
  fn == ``Array.setExclusiveNoDec || fn == ``Array.usetExclusiveNoDec

/--
Find array writes whose input is exclusive after explicit RC insertion. An owned use
that leaves another reference requires an explicit increment. A borrowed call can
also retain an alias without an increment at the call site, so forget its arguments.
Join point bodies start with no facts about their incoming references.
-/
public partial def findExclusiveArrayWrites (code : Code .impure) : FVarIdHashSet :=
  go code [] {}
where
  go (code : Code .impure) (unique : List FVarId) (writes : FVarIdHashSet) : FVarIdHashSet :=
    match code with
    | .let d k => Id.run do
      let .fap fn args := d.value | return go k unique writes
      if fn == ``Array.size || fn == ``Array.getInternalBorrowed || fn == ``Array.ugetBorrowed then
        return go k unique writes
      else
        let writes := Id.run do
          if fn == ``Array.push || fn == ``Array.set || fn == ``Array.uset then
            if let .fvar xs := args[1]! then
              if unique.contains xs then return writes.insert d.fvarId
          return writes
        let unique := unique.filter fun x => !args.contains (.fvar x)
        let unique := if returnsExclusiveArray fn then d.fvarId :: unique else unique
        return go k unique writes
    | .inc x _ _ _ k | .dec x _ _ _ _ k => go k (unique.erase x) writes
    | .jp d k => go k unique (go d.value [] writes)
    | .cases c => c.alts.foldl (init := writes) fun acc alt => go alt.getCode unique acc
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) ..
    | .del (k := k) .. => go k unique writes
    | .return .. | .jmp .. | .unreach .. => writes

end Lean.Compiler.LCNF
