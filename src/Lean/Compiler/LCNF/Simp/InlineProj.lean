/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.LCNF.Simp.SimpM

public section

namespace Lean.Compiler.LCNF
namespace Simp

/--
Auxiliary function for projecting "type class dictionary access".
That is, we are trying to extract one of the type class instance elements.
Remark: We do not consider parent instances to be elements.
For example, suppose `e` is `_x_4.1`, and we have
```
_x_2 : Monad (ReaderT Bool (ExceptT String Id)) := @ReaderT.Monad Bool (ExceptT String Id) _x_1
_x_3 : Applicative (ReaderT Bool (ExceptT String Id)) := _x_2.1
_x_4 : Functor (ReaderT Bool (ExceptT String Id)) := _x_3.1
```
Then, we will expand `_x_4.1` since it corresponds to the `Functor` `map` element,
and its type is not a type class, but is of the form
```
{α β : Type u} → (α → β) → ...
```
In the example above, the compiler should not expand `_x_3.1` or `_x_2.1` because they are
type class applications: `Functor` and `Applicative` respectively.
By eagerly expanding them, we may produce inefficient and bloated code.
For example, we may be using `_x_3.1` to invoke a function that expects a `Functor` instance.
By expanding `_x_3.1` we will be just expanding the code that creates this instance.

Returns the copied declarations and the free variable containing the result. We prune unused
fields before copying the instance. `attachCodeDecls` removes any remaining unused declarations.
-/
partial def inlineProjInst? (e : LetValue .pure) : SimpM (Option (Array (CodeDecl .pure) × FVarId)) := do
  let .proj _ i s := e | return none
  let sType ← getType s
  unless (← isClass? sType).isSome do return none
  let eType ← e.inferType
  unless  (← isClass? eType).isNone do return none
  let (fvarId?, decls) ← visit s [i] |>.run |>.run #[]
  if let some fvarId := fvarId? then
    return some (decls, fvarId)
  else
    eraseCodeDecls decls
    return none
where
  visit (fvarId : FVarId) (projs : List Nat) : OptionT (StateRefT (Array (CodeDecl .pure)) SimpM) FVarId := do
    let some letDecl ← findLetDecl? fvarId | failure
    match letDecl.value with
    | .proj _ i s => visit s (i :: projs)
    | .fvar .. | .lit .. | .erased => failure
    | .const declName us args =>
      if let some (.ctorInfo ctorVal) := findConstInfo? (← getEnv) declName then
        let i :: projs := projs | unreachable!
        let arg := args[ctorVal.numParams + i]!
        let fvarId ← match arg with
          | .fvar fvarId => pure fvarId
          | .erased | .type .. =>
            let auxDecl ← mkLetDeclErased
            modify (·.push (.let auxDecl))
            pure auxDecl.fvarId
        if projs.isEmpty then
          return fvarId
        else
          visit fvarId projs
      else
        let some ⟨.pure, decl⟩ ← getDecl? declName | failure
        match decl.value with
        | .code code =>
          guard (!decl.recursive && decl.getArity == args.size)
          let params := decl.instantiateParamsLevelParams us
          let code := pruneCode (← getEnv) code projs
          let code := code.instantiateValueLevelParams decl.levelParams us
          let code ← betaReduce params code args (mustInline := true)
          visitCode code projs
        | .extern .. => failure

  pruneCtor? (env : Environment) (decl : CodeDecl .pure) (i : Nat) : Option (LetDecl .pure) := do
    let .let ctor := decl | none
    let .const declName us args := ctor.value | none
    let some (.ctorInfo ctorVal) := findConstInfo? env declName | none
    let args := args.mapIdx fun j arg => if j == ctorVal.numParams + i then arg else .erased
    return { ctor with value := .const declName us args }

  /-- Keep only the dependencies of the projected field before `betaReduce` copies the instance. -/
  pruneCode (env : Environment) (code : Code .pure) (projs : List Nat) : Code .pure := Id.run do
    let some (decls, fvarId) := splitCode code #[] | return code
    let mut result : Code .pure := .return fvarId
    let mut used := result.collectUsed
    let mut projs := projs
    for decl in decls.reverse do
      unless used.contains decl.fvarId do continue
      let mut decl := decl
      -- LCNF types cannot mention local let or function declarations, so `collectUsed`
      -- can reach an earlier declaration only through the one retained field.
      -- Once we reach a non-constructor, all its dependencies must be kept intact.
      if let i :: rest := projs then
        if let some ctor := pruneCtor? env decl i then
          decl := .let ctor
          projs := rest
        else if decl.fvarId == fvarId then
          return code
        else
          projs := []
      used := decl.collectUsed used
      result := match decl with
        | .let decl => .let decl result
        | .fun decl => .fun decl result
        | .jp .. => unreachable!
    return result

  splitCode (code : Code .pure) (decls : Array (CodeDecl .pure)) :
      Option (Array (CodeDecl .pure) × FVarId) :=
    match code with
    | .let decl k => splitCode k (decls.push (.let decl))
    | .fun decl k _ => splitCode k (decls.push (.fun decl))
    | .return fvarId => some (decls, fvarId)
    | _ => none

  visitCode (code : Code .pure) (projs : List Nat) : OptionT (StateRefT (Array (CodeDecl .pure)) SimpM) FVarId := do
    match code with
    | .let decl k => modify (·.push (.let decl)); visitCode k projs
    | .fun decl k => modify (·.push (.fun decl)); visitCode k projs
    | .return fvarId => visit fvarId projs
    | _ => eraseCode code; failure
