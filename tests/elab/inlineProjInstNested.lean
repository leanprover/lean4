module
meta import Lean.Compiler.LCNF.Simp.InlineProj

/-!
Test pruning of nested instance constructors before inlining a projection (#17428).
Shared dependencies and arguments to functions that build instances must survive pruning.
-/

open Lean Compiler.LCNF

class Base (α : Type) where
  value : α
  apply : Nat → α

class Middle (α : Type) extends Base α where
  middle : Nat

class Child (α : Type) extends Middle α where
  child : Nat

@[noinline] def shared (n : Nat) := n + 1
@[noinline] def sibling (n : Nat) := n * 2
@[noinline] def other (n : Nat) := n * 3

@[noinline, instance_reducible] def mkChild (n : Nat) : Child Nat :=
  let x := shared n
  { value := sibling x, apply := fun k => x + k, middle := other n, child := n }

-- Inspect the copied declarations before `attachCodeDecls` removes dead code.
meta def inlineField (base : FVarId) (i : Nat) : CompilerM (Array (CodeDecl .pure)) := do
  let action := Simp.inlineProjInst? (.proj ``Base i base)
  let some (decls, _) ← action |>.run { declName := `test } |>.run' {} |>.run {}
    | throwError "failed to inline field {i}"
  return decls

#eval show CoreM Unit from CompilerM.run do
  let n ← mkAuxLetDecl (pu := .pure) (.lit (.nat 7))
  let child ← mkAuxLetDecl (.const ``mkChild [] #[.fvar n.fvarId])
  let middle ← mkAuxLetDecl (.proj ``Child 0 child.fvarId)
  let base ← mkAuxLetDecl (.proj ``Middle 0 middle.fvarId)
  for i in [:2] do
    let decls ← inlineField base.fvarId i
    let copied (name : Name) := decls.any fun
      | .let { value := .const n .., .. } => n == name
      | _ => false
    unless copied ``shared && (copied ``sibling == (i == 0)) && !copied ``other do
      throwError "incorrect dependencies for field {i}"

/-- info: (16, 11) -/
#guard_msgs in
#eval ((mkChild 7).value, (mkChild 7).apply 3)

@[noinline, instance_reducible] def mkBase (p : Nat × Nat) : Base Nat :=
  { value := p.2, apply := fun k => p.1 + k }

@[noinline, instance_reducible] def forward (n : Nat) : Base Nat :=
  mkBase (n, n + 1)

@[noinline, instance_reducible] def viaCall (n : Nat) : Middle Nat :=
  { toBase := mkBase (n, n + 1), middle := n }

-- Whether the call is returned directly or nested in a constructor, the projection
-- on `Base` must not be applied to the pair passed to `mkBase`.
#eval show CoreM Unit from CompilerM.run do
  let n ← mkAuxLetDecl (pu := .pure) (.lit (.nat 7))
  let direct ← mkAuxLetDecl (.const ``forward [] #[.fvar n.fvarId])
  let middle ← mkAuxLetDecl (.const ``viaCall [] #[.fvar n.fvarId])
  let nested ← mkAuxLetDecl (.proj ``Middle 0 middle.fvarId)
  for base in [direct, nested] do
    for i in [:2] do
      let decls ← inlineField base.fvarId i
      let pair? := decls.findSome? fun
        | .let { value := .const ``mkBase _ #[.fvar p], .. } => some p
        | _ => none
      let some p := pair? | throwError "missing call to mkBase"
      let some (.const ``Prod.mk _ #[_, _, .fvar _, .fvar _]) ← findLetValue? (pu := .pure) p
        | throwError "pruned the pair passed to mkBase for field {i}"

/-- info: (8, 10) -/
#guard_msgs in
#eval ((viaCall 7).value, (viaCall 7).apply 3)
