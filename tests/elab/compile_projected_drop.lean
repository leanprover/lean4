module
meta import all Lean.Compiler.LCNF.EmitC

/-! Check when a drop can transfer ownership of constructor fields in generated C. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

public inductive Payload where
  | small (v : Array Nat)
  | large (v : Array Nat) (xs : List Nat) (n : UInt64)

public def payloadValue : Payload → Array Nat
  | .small v => v.push 1
  | .large v _ _ => v.push 2

run_meta do
  let c ← emitCForDecls (← getMainModule) #[``payloadValue]
  unless c.contains "lean_free_ctor(" do
    throwError "expected a direct constructor free after transferring the result"

public def takeNested (p : Nat × (Array Nat × Nat)) : Array Nat :=
  p.2.1.push 4

public def keepIntermediate (p : Nat × (Array Nat × Array Nat)) : Array Nat :=
  p.2.1 ++ p.2.2

run_meta do
  let c ← emitCForDecls (← getMainModule) #[``takeNested]
  unless c.contains "lean_is_exclusive(" && c.contains "lean_ctor_get(" do
    throwError "expected a borrowed projection through a shared parent"
  let c ← emitCForDecls (← getMainModule) #[``keepIntermediate]
  unless (c.splitOn "lean_ctor_take(").length == 2 do
    throwError "the intermediate constructor has two live projections"

meta section

private def x : FVarId := ⟨`x⟩
private def y : FVarId := ⟨`y⟩
private def z : FVarId := ⟨`z⟩

private def proj (i : Nat) (v : FVarId) (k : Code .impure) (n := 1)
    (check := true) (persistent := false) : Code .impure :=
  .let ⟨v, v.name, ImpureType.tobject, .oproj i x⟩ (.inc v n check persistent k)

private def dropX (size? : Option Nat) : Code .impure :=
  .dec x 1 false false size? (.return y)

private def matchDrop (c : Code .impure) : Option (Nat × Option Nat × Array (FVarId × Bool)) :=
  (projectedDrop? x c).map fun d => (d.kept, d.size?, d.fields.map fun f => (f.decl.fvarId, f.check))

#guard matchDrop (proj 0 y (dropX (some 1))) == some (1, some 1, #[(y, true)])
#guard matchDrop (proj 1 y (dropX (some 3))) == some (2, some 3, #[(y, true)])
#guard matchDrop (proj 1 y (proj 0 z (dropX none)) (check := false)) ==
  some (3, none, #[(y, false), (z, true)])
#guard matchDrop (proj 0 y (dropX none)) == some (1, none, #[(y, true)])

#guard (matchDrop (proj 0 y (proj 1 z (dropX none)) (n := 0))).isNone
#guard matchDrop (proj 0 y (proj 1 z (dropX none)) (n := 2) (check := false)) ==
  some (3, none, #[(y, false), (z, true)])
#guard ((projectedDrop? x (proj 0 y (proj 2 z (dropX (some 3)) (n := 3)))).map
  fun d => d.fields.map (·.n)) == some #[1, 3]

-- Require at least one increment that can be eliminated entirely.
#guard (matchDrop (proj 0 y (dropX (some 1)) (n := 2))).isNone
#guard (matchDrop (proj 0 y (proj 1 z (dropX none) (n := 3)) (n := 2))).isNone

-- A parent owns just one reference per field, even if it is projected twice.
#guard (matchDrop (proj 0 y (proj 0 z (dropX (some 1))))).isNone
#guard (matchDrop (proj 0 y (dropX (some 1)) (persistent := true))).isNone
#guard (matchDrop (proj 0 y (.dec x 1 false true (some 1) (.return y)))).isNone
#guard (matchDrop (proj 0 y (.dec z 1 false false (some 1) (.return y)))).isNone
#guard matchDrop (proj 1 y (dropX none)) == some (2, none, #[(y, true)])
#guard (matchDrop (proj 0 y (proj 2 z (dropX none)))).isNone
#guard (matchDrop (proj 1 y (dropX (some 1)))).isNone
#guard (matchDrop (proj 8 y (dropX (some 9)))).isNone
#guard (matchDrop (proj 0 y (.inc y 1 true false (dropX (some 1))))).isNone
