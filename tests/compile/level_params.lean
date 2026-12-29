module

import Lean.Level

/-! Exercise substitution of universe parameters with short lists, repeated keys and shared subterms. -/

open Lean

@[noinline] private def applySubst (l : Level) (ps : List Name) (us : List Level) :=
  l.instantiateParams ps us

public def main : IO Unit := do
  let u := Level.param `u
  let v := Level.param `v
  let w := Level.param `w
  let t := Level.max u (.succ (.imax v u))
  for l in [u, v, w, t, .imax t t, .max (.succ t) v, .succ v] do
    for ps in [[], [`u], [`u, `u, `v], [`v, `w], [`u, `v, `w]] do
      for us in [[], [0], [w, 1], [v, u, 0]] do
        let expected := l.substParams fun n => (ps.zip us).lookup n
        unless applySubst l ps us == expected do
          throw <| IO.userError "wrong parameter substitution"
  for l in [u, v, w, t, .max (.succ t) v, .succ v] do
    let out := applySubst l [`other] [0]
    unless unsafe ptrEq l out do throw <| IO.userError "rebuilt unchanged level"
  unless applySubst (.imax t t) [`other] [0] == t do
    throw <| IO.userError "did not simplify imax"
