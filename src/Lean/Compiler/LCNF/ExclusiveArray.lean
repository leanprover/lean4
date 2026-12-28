/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.LCNF.Basic

namespace Lean.Compiler.LCNF

/-- A placeholder whose evaluation and removal cannot affect reference counts. -/
public def LetValue.isScalarPlaceholder : LetValue .impure → Bool
  | .ctor info #[] => info.isScalar
  | .lit (.nat n) => !Nat.isPossibleRef n
  | _ => false

def returnsExclusiveArray (fn : Name) : Bool :=
  fn == ``Array.push || fn == ``Array.set || fn == ``Array.uset ||
  fn == ``Array.emptyWithCapacity || fn == ``Array.mkEmpty ||
  fn == ``Array.ensureExclusive || fn == ``Array.pop || fn == ``Array.swap ||
  fn == ``Array.setExclusiveNoDec || fn == ``Array.usetExclusiveNoDec

public structure ExclusiveArrayWrites where
  always : FVarIdHashSet := {}
  noDec : FVarIdHashSet := {}
  afterEntry : FVarIdHashSet := {}

structure Facts where
  writes : FVarIdHashSet := {}
  noDec : FVarIdHashSet := {}
  /-- A scalar written by the read-and-clear sequence of Array.modify. -/
  cleared : FVarIdMap (Name × FVarId) := {}
  /-- Captured arrays still exclusive at every incoming jump seen so far. -/
  captures : FVarIdMap (List FVarId) := {}
  /-- Parameters supplied with an exclusive value on every back edge so far. -/
  backEdge? : Option (List FVarId) := none

def Facts.addBackEdge (s : Facts) (ps : Array (Param .impure)) (args : Array (Arg .impure))
    (unique : List FVarId) : Facts := Id.run do
  let mut params := []
  for p in ps, arg in args do
    if let .fvar x := arg then
      if unique.contains x && s.backEdge?.all (·.contains p.fvarId) then
        params := p.fvarId :: params
  return { s with backEdge? := some params }

/--
Find array writes whose input is exclusive after explicit RC insertion. An owned use
that leaves another reference requires an explicit increment. A borrowed call can
also retain an alias without an increment at the call site, so forget its arguments.
A join point can use a captured array exclusively only if all jumps preserve that fact.
-/
public partial def findExclusiveArrayWrites (fnName : Name) (ps : Array (Param .impure))
    (code : Code .impure) : ExclusiveArrayWrites := Id.run do
  let s := go code [] {}
  -- Prove the invariant with no assumptions about the parameters, then use it
  -- only on iterations entered through the C emitter's tail-call jump.
  let some (x :: xs) := s.backEdge? | return { always := s.writes, noDec := s.noDec }
  let all := (go code (x :: xs) {}).writes
  return { always := s.writes, noDec := s.noDec, afterEntry := all.diff s.writes }
where
  go (code : Code .impure) (unique : List FVarId) (s : Facts) : Facts :=
    match code with
    | .let d k => Id.run do
      if d.value.isScalarPlaceholder then
        if let .let w _ := k then
          if let .fap put #[_, _, .fvar i, .fvar v, _] := w.value then
            if v == d.fvarId && (put == ``Array.setExclusiveNoDec || put == ``Array.usetExclusiveNoDec) then
              let set := if put == ``Array.setExclusiveNoDec then ``Array.set else ``Array.uset
              return go k unique { s with cleared := s.cleared.insert w.fvarId (set, i) }
      let .fap fn args := d.value | return go k unique s
      if fn == fnName && k.isReturnOf d.fvarId then
        return s.addBackEdge ps args unique
      if fn == ``Array.size || fn == ``Array.getInternalBorrowed || fn == ``Array.ugetBorrowed then
        return go k unique s
      let mut s := s
      if fn == ``Array.push || fn == ``Array.set || fn == ``Array.uset || fn == ``Array.ensureExclusive then
        if let .fvar xs := args[1]! then
          if unique.contains xs then
            s := { s with writes := s.writes.insert d.fvarId }
            if let some (set, i) := s.cleared.get? xs then
              if fn == set && args[2]? == some (.fvar i) then
                s := { s with noDec := s.noDec.insert d.fvarId }
      let unique := unique.filter fun x => !args.contains (.fvar x)
      let unique := if returnsExclusiveArray fn then d.fvarId :: unique else unique
      return go k unique s
    | .inc x _ _ _ k | .dec x _ _ _ _ k => go k (unique.erase x) s
    | .jp d k =>
      if unique.isEmpty then
        go k unique (go d.value [] s)
      else
        -- The join point is in scope only in k. Visit its incoming edges first.
        let s := go k unique { s with captures := s.captures.insert d.fvarId unique }
        let incoming := s.captures.get! d.fvarId
        go d.value incoming { s with captures := s.captures.erase d.fvarId }
    | .jmp j .. =>
      if let some xs := s.captures.get? j then
        { s with captures := s.captures.insert j (xs.filter unique.contains) }
      else s
    | .cases c => c.alts.foldl (init := s) fun acc alt => go alt.getCode unique acc
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) ..
    | .del (k := k) .. => go k unique s
    | .return .. | .unreach .. => s

end Lean.Compiler.LCNF
