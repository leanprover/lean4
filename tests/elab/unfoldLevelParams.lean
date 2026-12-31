import Lean
/-!
`inferType` and `unfoldDefinition?` instantiate the universe level parameters of a constant only in
the part of its type or value that remains after consuming the arguments.
This file compares their results with the ones obtained by instantiating the whole type or value,
in particular when the arguments contain a universe parameter with the same name as a parameter of
the constant.
-/
open Lean Meta

structure Wrap.{u} (α : Type u) where
  val : α
  unit : PUnit.{u+1}

def wrap.{u} (α : Type u) (a : α) : Wrap α := ⟨a, ⟨⟩⟩

def wrapFn.{u} (α : Type u) : α → Wrap α := fun a => ⟨a, ⟨⟩⟩

def idFn.{u} (α : Sort u) (a : α) : α := a

def wrapType.{u} (α : Type u) : Type u := Wrap α

/-- The type of `f args`, instantiating the whole type of `f`. -/
def inferTypeRef (declName : Name) (us : List Level) (args : Array Expr) : MetaM Expr := do
  let info ← getConstInfo declName
  instantiateForall (info.type.instantiateLevelParams info.levelParams us) args

/-- `f args` unfolded, instantiating the whole value of `f`. -/
def unfoldRef (declName : Name) (us : List Level) (args : Array Expr) : MetaM Expr := do
  let info ← getConstInfo declName
  return (info.value!.instantiateLevelParams info.levelParams us).beta args

def check (declName : Name) (us : List Level) (args : Array Expr) : MetaM Unit := do
  let e := mkAppN (mkConst declName us) args
  Meta.check e
  let type ← inferType e
  let typeRef ← inferTypeRef declName us args
  unless type == typeRef do
    throwError "type mismatch for {e}{indentExpr type}\nexpected{indentExpr typeRef}"
  let some e' ← withTransparency .all <| unfoldDefinition? e | throwError "failed to unfold {e}"
  let eRef ← unfoldRef declName us args
  unless e' == eRef do
    throwError "unfold mismatch for {e}{indentExpr e'}\nexpected{indentExpr eRef}"

universe u v

/-
The universe parameter `u` of each constant is instantiated with levels containing the universe
parameter `u` of this file.
-/
def checkAll (lvl : Level) (α a : Expr) : MetaM Unit := do
  -- Exact application, partial application, and overapplication.
  check ``wrap [lvl] #[α, a]
  check ``wrap [lvl] #[α]
  check ``wrapFn [lvl] #[α, a]
  check ``wrapFn [lvl] #[α]
  check ``wrapType [lvl] #[α]
  -- The bodies of `idFn` and of the projection `Wrap.val` have no universe level parameters.
  check ``idFn [mkLevelSucc lvl] #[α, a]
  check ``idFn [mkLevelSucc lvl] #[α]
  let w := mkApp2 (mkConst ``wrap [lvl]) α a
  check ``Wrap.val [lvl] #[α, w]
  check ``Wrap.unit [lvl] #[α, w]
  -- `idFn (α → α) (idFn α) a`
  let arrow ← mkArrow α α
  check ``idFn [mkLevelSucc lvl] #[arrow, mkApp (mkConst ``idFn [mkLevelSucc lvl]) α, a]

run_meta do
  let u := mkLevelParam `u
  let v := mkLevelParam `v
  -- The same constants at different universe levels, and at the same levels again.
  for lvl in [u, mkLevelSucc u, mkLevelMax u v, mkLevelSucc (mkLevelSucc u), u, .zero] do
    -- The arguments are local variables.
    withLocalDeclD `α (mkSort (mkLevelSucc lvl)) fun α => do
    withLocalDeclD `a α fun a => do
      checkAll lvl α a
    -- The arguments contain the universe parameter `u` of this file.
    let α := mkApp (mkConst ``ULift [lvl, .zero]) (mkConst ``Nat)
    let a := mkApp2 (mkConst ``ULift.up [lvl, .zero]) (mkConst ``Nat) (mkNatLit 0)
    checkAll lvl α a

example (β : Type (u+1)) (b : β) : (wrap.{u+1} β b).val = b := rfl
example (β : Type (max u v)) (b : β) : (wrapFn.{max u v} β b).val = idFn.{max u v + 1} β b := rfl
