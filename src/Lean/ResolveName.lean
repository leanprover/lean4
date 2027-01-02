/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich
-/
module

prelude
public import Lean.Modifiers
public import Lean.Exception
public import Lean.Namespace
public import Lean.Log

public section

namespace Lean
/-!
Reserved names.

We use reserved names for automatically generated theorems (e.g., equational theorems).
Automation may register new reserved name predicates.
In this module, we just check the registered predicates, but do not trigger actions associated with them.
For example, give a definition `foo`, we flag `foo.def` as reserved symbol.
-/

def throwReservedNameNotAvailable [Monad m] [MonadError m] (declName : Name) (reservedName : Name) : m Unit := do
  throwError "failed to declare `{.ofConstName declName}` because `{.ofConstName reservedName true}` has already been declared"

def ensureReservedNameAvailable [Monad m] [MonadEnv m] [MonadError m] (declName : Name) (suffix : String) : m Unit := do
  let reservedName := .str declName suffix
  if (← getEnv).contains reservedName then
    throwReservedNameNotAvailable declName reservedName

/--
A reserved name predicate. A name `n` with last component `s` is reserved if `isCandidate s` and
`isReserved env n` hold.

`isCandidate` depends only on the last component. Thus, name resolution evaluates it once per
identifier, and not once for each namespace in which the identifier may be declared.
-/
structure ReservedNamePredicate where
  isCandidate : String → Bool
  isReserved : Environment → Name → Bool

/-- Global reference containing all reserved name predicates. -/
private builtin_initialize reservedNamePredsRef : IO.Ref (Array ReservedNamePredicate) ← IO.mkRef #[]

/--
Registers a new reserved name predicate. See `ReservedNamePredicate`.
-/
def registerReservedNamePredicate (isCandidate : String → Bool) (isReserved : Environment → Name → Bool) : IO Unit := do
  unless (← initializing) do
    throw (IO.userError "failed to register reserved name suffix predicate, this operation can only be performed during initialization")
  reservedNamePredsRef.modify fun ps => ps.push { isCandidate, isReserved }

private builtin_initialize reservedNamePredsExt : EnvExtension (Array ReservedNamePredicate) ←
  registerEnvExtension reservedNamePredsRef.get (logWrites := true)

/--
Returns `true` if a name with last component `s` may be a reserved name.
-/
def isReservedNameCandidate (env : Environment) (s : String) : Bool :=
  reservedNamePredsExt.getState env |>.any (·.isCandidate s)

set_option compiler.exportBorrowAnnotation true in
/--
Returns `true` if `name` is a reserved name.
-/
@[export lean_is_reserved_name]
def isReservedName (env : @& Environment) (name : @& Name) : Bool :=
  match name with
  | .str _ s => reservedNamePredsExt.getState env |>.any fun p => p.isCandidate s && p.isReserved env name
  | _ => false

/-!
  We use aliases to implement the `export <id> (<id>+)` command.
  An `export A (x)` in the namespace `B` produces an alias `B.x ~> A.x`.
-/

abbrev AliasState := SMap Name (List Name)
abbrev AliasEntry := Name × Name

def addAliasEntry (s : AliasState) (e : AliasEntry) : AliasState :=
  match s.find? e.1 with
  | none    => s.insert e.1 [e.2]
  | some es => if es.contains e.2 then s else s.insert e.1 (e.2 :: es)

builtin_initialize aliasExtension : SimplePersistentEnvExtension AliasEntry AliasState ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := addAliasEntry,
    addImportedFn := fun es => mkStateFromImportedEntries addAliasEntry {} es |>.switch
  }

/-- Add alias `a` for `e` -/
def addAlias (env : Environment) (a : Name) (e : Name) : Environment :=
  aliasExtension.addEntry env (a, e)

def getAliasState (env : Environment) : AliasState :=
  aliasExtension.getState env

/--
  Retrieve aliases for `a`. If `skipProtected` is `true`, then the resulting list only includes
  declarations that are not marked as `protected`.
-/
def getAliases (env : Environment) (a : Name) (skipProtected : Bool) : List Name :=
  match aliasExtension.getState env |>.find? a with
  | none    => []
  | some es =>
    if skipProtected then
      es.filter (!isProtected env ·)
    else
      es

-- slower, but only used in the pretty printer
def getRevAliases (env : Environment) (e : Name) : List Name :=
  (aliasExtension.getState env).fold (fun as a es => if List.contains es e then a :: as else as) []

/-! # Global name resolution -/
namespace ResolveName

/--
Returns `true` if `declName` is a declaration or a reserved name.
`mayBeReserved` must be `true` if the last component of `declName` satisfies `isReservedNameCandidate`.
-/
private def containsDeclOrReserved (env : Environment) (mayBeReserved : Bool) (declName : Name) : Bool :=
  -- avoid blocking from `Environment.contains` if possible
  env.containsOnBranch declName || (mayBeReserved && isReservedName env declName) || env.contains declName

register_builtin_option backward.privateInPublic : Bool := {
  defValue := false
  descr    := "(module system) Export `private` declarations, allowing for arbitrary access to \
    them while code is being ported to the module system. Such accesses will generate warnings
    unless `backward.privateInPublic.warn` is disabled."
}

register_builtin_option backward.privateInPublic.warn : Bool := {
  defValue := true
  descr    := "(module system) Warn on accesses to `private` declarations that are allowed only by \
    `backward.privateInPublic` being enabled."
}

private partial def resolvePrivateName (env : Environment) (opts : Options) (mayBeReserved : Bool) (declName : Name) : Option Name := do
  -- No point in checking private names when exporting. This is an optimization but also necessary
  -- for correct visibility checking while we still carry some private names (e.g. kernel-generated
  -- from `inductive`) in the public env.
  guard (!env.isExporting || backward.privateInPublic.get opts)
  if containsDeclOrReserved env mayBeReserved (mkPrivateName env declName) then
    return mkPrivateName env declName
  -- Under the module system, we assume there are at most a few `import all`s and we can just test
  -- them one by one.
  guard <| env.header.isModule
  env.header.importAllModules.findSome? fun i => do
    let n := mkPrivateNameCore i.module declName
    guard <| containsDeclOrReserved env mayBeReserved n
    return n

/-- Check whether `ns ++ id` is a valid namespace name and/or there are aliases names `ns ++ id`. -/
private def resolveQualifiedName (env : Environment) (opts : Options) (mayBeReserved : Bool) (ns : Name) (id : Name) : List Name := Id.run do
  let resolvedId    := ns ++ id
  -- We ignore protected aliases if `id` is atomic.
  let resolvedIds   := getAliases env resolvedId (skipProtected := id.isAtomic)
  if !id.isAtomic || !isProtected env resolvedId then
    if containsDeclOrReserved env mayBeReserved resolvedId then
      return resolvedId :: resolvedIds
    else if let some resolvedIdPrv := resolvePrivateName env opts mayBeReserved resolvedId then
      return resolvedIdPrv :: resolvedIds
  return resolvedIds

/-- Check surrounding namespaces -/
private def resolveUsingNamespace (env : Environment) (opts : Options) (mayBeReserved : Bool) (id : Name) : Name → List Name
  | ns@(.str p _) =>
    match resolveQualifiedName env opts mayBeReserved ns id with
    | []          => resolveUsingNamespace env opts mayBeReserved id p
    | resolvedIds => resolvedIds
  | _ => []

/-- Check exact name -/
private def resolveExact (env : Environment) (opts : Options) (mayBeReserved : Bool) (id : Name) : Option Name :=
  if id.isAtomic then none
  else
    let resolvedId := id.replacePrefix rootNamespace Name.anonymous
    if containsDeclOrReserved env mayBeReserved resolvedId then some resolvedId
    else
      -- We also allow `_root_` when accessing private declarations.
      -- If we change our minds, we should just replace `resolvedId` with `id`
      resolvePrivateName env opts mayBeReserved resolvedId

/-- Check `OpenDecl`s -/
private def resolveOpenDecls (env : Environment) (opts : Options) (mayBeReserved : Bool) (id : Name) : List OpenDecl → List Name → List Name
  | [], resolvedIds => resolvedIds
  | OpenDecl.simple ns exs :: openDecls, resolvedIds =>
    if exs.contains id then
      resolveOpenDecls env opts mayBeReserved id openDecls resolvedIds
    else
      let newResolvedIds := resolveQualifiedName env opts mayBeReserved ns id
      resolveOpenDecls env opts mayBeReserved id openDecls (newResolvedIds ++ resolvedIds)
  | OpenDecl.explicit openedId resolvedId :: openDecls, resolvedIds =>
    let resolvedIds :=
      if openedId == id then
        resolvedId :: resolvedIds
      else if openedId.isPrefixOf id then
        let candidate := id.replacePrefix openedId resolvedId
        if env.contains candidate then
          candidate :: resolvedIds
        else
          resolvedIds
      else
        resolvedIds
    resolveOpenDecls env opts mayBeReserved id openDecls resolvedIds

/--
Primitive global name resolution procedure. It does not trigger actions associated with reserved names.
Recall that Lean has reserved names. For example, a definition `foo` has a reserved name `foo.def` for theorem
containing stating that `foo` is equal to its definition. The action associated with `foo.def`
automatically proves the theorem. At the macro level, the name is resolved, but the action is not
executed.
-/
def resolveGlobalName (env : Environment) (opts : Options) (ns : Name) (openDecls : List OpenDecl) (id : Name) : List (Name × List String) :=
  -- decode macro scopes from name before recursion
  let extractionResult := extractMacroScopes id
  let rec loop (id : Name) (projs : List String) : List (Name × List String) :=
    match id with
    | .str p s =>
      -- NOTE: we assume that macro scopes always belong to the projected constant, not the projections
      let id := { extractionResult with name := id }.review
      -- Every candidate for `id` has the same last component as `id`, or ends with macro scopes.
      let mayBeReserved := match id with
        | .str _ s => isReservedNameCandidate env s
        | _ => false
      match resolveUsingNamespace env opts mayBeReserved id ns with
      | resolvedIds@(_ :: _) => resolvedIds.eraseDups.map fun id => (id, projs)
      | [] =>
        match resolveExact env opts mayBeReserved id with
        | some newId => [(newId, projs)]
        | none =>
          let resolvedIds := if containsDeclOrReserved env mayBeReserved id then [id] else []
          let resolvedIds := if let some idPrv := resolvePrivateName env opts mayBeReserved id then [idPrv] ++ resolvedIds else resolvedIds
          let resolvedIds := resolveOpenDecls env opts mayBeReserved id openDecls resolvedIds
          let resolvedIds := getAliases env id (skipProtected := id.isAtomic) ++ resolvedIds
          match resolvedIds with
          | _ :: _ => resolvedIds.eraseDups.map fun id => (id, projs)
          | []     => loop p (s::projs)
    | _ => []
  loop extractionResult.name []

/-! # Namespace resolution -/

def resolveNamespaceUsingScope? (env : Environment) (n : Name) (ns : Name) : Option Name :=
  match ns with
  | .str p _ =>
    if env.isNamespace (ns ++ n) then
      some (ns ++ n)
    else
      resolveNamespaceUsingScope? env n p
  | .anonymous =>
    let n := n.replacePrefix rootNamespace .anonymous
    if env.isNamespace n then some n else none
  | _ => unreachable!

def resolveNamespaceUsingOpenDecls (env : Environment) (n : Name) : List OpenDecl → List Name
  | [] => []
  | OpenDecl.simple ns exs :: ds =>
    if env.isNamespace (ns ++ n) && !exs.contains n then
      (ns ++ n) :: resolveNamespaceUsingOpenDecls env n ds
    else
      resolveNamespaceUsingOpenDecls env n ds
  | _ :: ds => resolveNamespaceUsingOpenDecls env n ds

/--
Given a name `id` try to find namespaces it may refer to. The resolution procedure works as follows

1- If `id` is in the scope of `namespace` commands the namespace `s_1. ... . s_n`,
   then we include `s_1 . ... . s_i ++ n` in the result if it is the name of an existing namespace.
   We search "backwards", and include at most one of the in the list of resulting namespaces.

2- If `id` is the exact name of an existing namespace, then include `id`

3- Finally, for each command `open N`, include in the result `N ++ n` if it is the name of an existing namespace.
   We only consider simple `open` commands. -/
def resolveNamespace (env : Environment) (ns : Name) (openDecls : List OpenDecl) (id : Name) : List Name :=
  match resolveNamespaceUsingScope? env id ns with
  | some ns => ns :: resolveNamespaceUsingOpenDecls env id openDecls
  | none => resolveNamespaceUsingOpenDecls env id openDecls

end ResolveName

class MonadResolveName (m : Type → Type) where
  getCurrNamespace   : m Name
  getOpenDecls       : m (List OpenDecl)

export MonadResolveName (getCurrNamespace getOpenDecls)

instance (m n) [MonadLift m n] [MonadResolveName m] : MonadResolveName n where
  getCurrNamespace := liftM (m:=m) getCurrNamespace
  getOpenDecls     := liftM (m:=m) getOpenDecls

variable [Monad m] [MonadResolveName m] [MonadEnv m] [MonadOptions m] [MonadLog m] [AddMessageContext m]
  [MonadError m]

def checkPrivateInPublic (id : Name) : m Unit := do
  if (← getEnv).isExporting && isPrivateName id && (← ResolveName.backward.privateInPublic.warn.getM) then
    logWarning m!"Private declaration `{.ofConstName id}` accessed publicly; \
      this is allowed only because the `backward.privateInPublic` option is enabled. \n\n\
      Disable `backward.privateInPublic.warn` to silence this warning."

def isInaccessiblePrivateName [Monad m] [MonadEnv m] [MonadOptions m] (n : Name) : m Bool := do
  if !isPrivateName n then
    return false
  let env ← getEnv
  -- All private names are inaccessible from the public scope
  if env.isExporting && !(← ResolveName.backward.privateInPublic.getM) then
    return true
  checkPrivateInPublic n
  -- In the private scope, ...
  match env.getModuleIdxFor? n with
  | some modIdx =>
    -- ... allow access through `import all`
    return !env.header.isModule || !env.header.modules[modIdx]?.any (·.importAll)
  | none =>
    -- ... allow all accesses in the current module. Private declarations of other modules may be
    -- missing from the environment.
    return mkPrivateName env (privateToUserName n) != n

/--
Given a name `n`, return a list of possible interpretations.
Each interpretation is a pair `(declName, fieldList)`, where `declName`
is the name of a declaration in the current environment, and `fieldList` are
(potential) field names.
The pair is needed because in Lean `.` may be part of a qualified name or
a field (aka dot-notation).
As an example, consider the following definitions
```
def Boo.x   := 1
def Foo.x   := 2
def Foo.x.y := 3
```
After `open Foo`, we have
- `resolveGlobalName x`     => `[(Foo.x, [])]`
- `resolveGlobalName x.y`   => `[(Foo.x.y, [])]`
- `resolveGlobalName x.z.w` => `[(Foo.x, [z, w])]`

After `open Foo open Boo`, we have
- `resolveGlobalName x`     => `[(Foo.x, []), (Boo.x, [])]`
- `resolveGlobalName x.y`   => `[(Foo.x.y, [])]`
- `resolveGlobalName x.z.w` => `[(Foo.x, [z, w]), (Boo.x, [z, w])]`

If `enableLog` is false, this function does not ever log warnings etc, which is useful if it may be
called incidentally or multiple times.
-/
def resolveGlobalName (id : Name) (enableLog := true) : m (List (Name × List String)) := do
  let res := ResolveName.resolveGlobalName (← getEnv) (← getOptions) (← getCurrNamespace) (← getOpenDecls) id
  -- `isExporting` is already checked in `checkPrivateInPublic` but should be cheaper than `isPrivateName`
  if enableLog && (← getEnv).isExporting then
    if let some prv := res.find? (isPrivateName ·.1) then
      checkPrivateInPublic prv.1

  return res

/--
Given a namespace name, return a list of possible interpretations.
Names extracted from syntax should be passed to `resolveNamespace` instead.
-/
def resolveNamespaceCore (id : Name) (allowEmpty := false) : m (List Name) := do
  let nss := ResolveName.resolveNamespace (← getEnv) (← getCurrNamespace) (← getOpenDecls) id
  if !allowEmpty && nss.isEmpty then
    throwError s!"unknown namespace `{id}`"
  return nss

/-- Given a namespace identifier, return a list of possible interpretations. -/
def resolveNamespace : Ident → m (List Name)
  | stx@⟨Syntax.ident _ _ n pre⟩ => do
    let pre := pre.filterMap fun
      | .namespace ns => some ns
      | _             => none
    if pre.isEmpty then
      withRef stx <| resolveNamespaceCore n
    else
      return pre
  | stx => throwErrorAt stx s!"expected identifier"

/-- Given a namespace identifier, return the unique interpretation or else fail. -/
def resolveUniqueNamespace (id : Ident) : m Name := do
  match (← resolveNamespace id) with
  | [ns] => return ns
  | nss => throwError s!"ambiguous namespace `{id.getId}`, possible interpretations: `{nss}`"

/-- Helper function for `resolveGlobalConstCore`. -/
def filterFieldList (n : Name) (cs : List (Name × List String)) : m (List Name) := do
  let cs := cs.filter fun (_, fieldList) => fieldList.isEmpty
  if cs.isEmpty then throwUnknownConstantAt (← getRef) n
  return cs.map (·.1)

/-- Given a name `n`, returns a list of possible interpretations for global constants.

Similar to `resolveGlobalName`, but discard any candidate whose `fieldList` is not empty.
For identifiers taken from syntax, use `resolveGlobalConst` instead, which respects preresolved names. -/
private def resolveGlobalConstCore (n : Name) : m (List Name) := do
  let cs ← resolveGlobalName n
  filterFieldList n cs

/-- Helper function for `resolveGlobalConstNoOverloadCore` -/
def ensureNoOverload (n : Name) (cs : List Name) : m Name := do
  match cs with
  | [c] => pure c
  | _   => throwError m!"Ambiguous identifier `{n}`; possible interpretations: {cs.map mkConst}"

/-- For identifiers taken from syntax, use `resolveGlobalConstNoOverload` instead, which respects preresolved names. -/
def resolveGlobalConstNoOverloadCore (n : Name) : m Name := do
  ensureNoOverload n (← resolveGlobalConstCore n)

def preprocessSyntaxAndResolve (stx : Syntax) (k : Name → m (List Name)) : m (List Name) := do
  match stx with
  | .ident _ _ n pre => do
    let pre := pre.filterMap fun
      | .decl n [] => some n
      | _          => none
    if pre.isEmpty then
      withRef stx <| k n
    else
      return pre
  | _ => throwErrorAt stx s!"expected identifier"

/--
Interprets the syntax `n` as an identifier for a global constant, and returns a list of resolved
constant names that it could be referring to based on the currently open namespaces.
This should be used instead of `resolveGlobalConstCore` for identifiers taken from syntax
because `Syntax` objects may have names that have already been resolved.

Consider using `realizeGlobalConst` if you need to handle reserved names, and
`realizeGlobalConstWithInfo` if you want the syntax to show the resulting name's info on hover.

## Example:
```
def Boo.x   := 1
def Foo.x   := 2
def Foo.x.y := 3
```
After `open Foo`, we have
- `resolveGlobalConst x`     => `[Foo.x]`
- `resolveGlobalConst x.y`   => `[Foo.x.y]`
- `resolveGlobalConst x.z.w` => error: unknown constant

After `open Foo open Boo`, we have
- `resolveGlobalConst x`     => `[Foo.x, Boo.x]`
- `resolveGlobalConst x.y`   => `[Foo.x.y]`
- `resolveGlobalConst x.z.w` => error: unknown constant
-/
def resolveGlobalConst (stx : Syntax) : m (List Name) :=
  preprocessSyntaxAndResolve stx resolveGlobalConstCore

/--
Given a list of names produced by `resolveGlobalConst`, throws an error if the list does not contain
exactly one element.
Recall that `resolveGlobalConst` does not return empty lists.
-/
def ensureNonAmbiguous (id : Syntax) (cs : List Name) : m Name := do
  match cs with
  | []  => unreachable!
  | [c] => pure c
  | _   => throwErrorAt id s!"ambiguous identifier `{id}`, possible interpretations: {cs.map mkConst}"

/-- Interprets the syntax `n` as an identifier for a global constant, and return a resolved
constant name. If there are multiple possible interpretations it will throw.

Consider using `realizeGlobalConstNoOverload` if you need to handle reserved names, and
`realizeGlobalConstNoOverloadWithInfo` if you
want the syntax to show the resulting name's info on hover.

## Example:
```
def Boo.x   := 1
def Foo.x   := 2
def Foo.x.y := 3
```
After `open Foo`, we have
- `resolveGlobalConstNoOverload x`     => `Foo.x`
- `resolveGlobalConstNoOverload x.y`   => `Foo.x.y`
- `resolveGlobalConstNoOverload x.z.w` => error: unknown constant

After `open Foo open Boo`, we have
- `resolveGlobalConstNoOverload x`     => error: ambiguous identifier
- `resolveGlobalConstNoOverload x.y`   => `Foo.x.y`
- `resolveGlobalConstNoOverload x.z.w` => error: unknown constant
-/
def resolveGlobalConstNoOverload (id : Syntax) : m Name := do
  ensureNonAmbiguous id (← resolveGlobalConst id)

/-- Resolve a local name using candidate declarations in their original declaration order. -/
def resolveLocalNameCore (view : MacroScopesView) (decls : PArray (Option LocalDecl))
    (auxDeclToFullName : FVarIdMap Name) : m (Option (Expr × List String)) := do
  let currNamespace ← getCurrNamespace
  /- Simple case. "Match" function for regular local declarations. -/
  let matchLocalDecl? (localDecl : LocalDecl) (givenName : Name) : Option LocalDecl := do
    guard (localDecl.userName == givenName)
    return localDecl
  /-
  "Match" function for auxiliary declarations that correspond to recursive definitions being defined.
  This function is used in the first-pass.
  Note that we do not check for `localDecl.userName == givenName` in this pass as we do for regular local declarations.
  Reason: consider the following example
  ```
    mutual
      inductive Foo
      | somefoo : Foo | bar : Bar → Foo → Foo
      inductive Bar
      | somebar : Bar| foobar : Foo → Bar → Bar
    end

    mutual
      private def Foo.toString : Foo → String
        | Foo.somefoo => go 2 ++ toString.go 2 ++ Foo.toString.go 2
        | Foo.bar b f => toString f ++ Bar.toString b
      where
        go (x : Nat) := s!"foo {x}"

      private def _root_.Ex2.Bar.toString : Bar → String
        | Bar.somebar => "bar"
        | Bar.foobar f b => Foo.toString f ++ Bar.toString b
    end
  ```
  In the example above, we have two local declarations named `toString` in the local context, and
  we want the `toString f` to be resolved to `Foo.toString f`.
  -/
  let matchAuxRecDecl? (localDecl : LocalDecl) (fullDeclName : Name) (givenNameView : MacroScopesView) : Option LocalDecl := do
    let fullDeclView := extractMacroScopes fullDeclName
    /- First cleanup private name annotations -/
    let fullDeclView := { fullDeclView with name := (privateToUserName? fullDeclView.name).getD fullDeclView.name }
    let fullDeclName := fullDeclView.review
    let localDeclNameView := extractMacroScopes localDecl.userName
    /- If the current namespace is a prefix of the full declaration name,
       we use a relaxed matching test where we must satisfy the following conditions
       - The local declaration is a suffix of the given name.
       - The given name is a suffix of the full declaration.

       Recall the `let rec`/`where` declaration naming convention. For example, suppose we have
       ```
       def Foo.Bla.f ... :=
         ... go ...
       where
          go ... := ...
       ```
       The current namespace is `Foo.Bla`, and the full name for `go` is `Foo.Bla.f.g`, but we want to
       refer to it using just `go`. It is also accepted to refer to it using `f.go`, `Bla.f.go`, etc.

    -/
    if currNamespace.isPrefixOf fullDeclName then
      /- Relaxed mode that allows us to access `let rec` declarations using shorter names -/
      guard (localDeclNameView.isSuffixOf givenNameView)
      guard (givenNameView.isSuffixOf fullDeclView)
      return localDecl
    else
      /-
         It is the standard algorithm we are using at `resolveGlobalName` for processing namespaces.

         The current solution also has a limitation when using `def _root_` in a mutual block.
         The non `def _root_` declarations may update the namespace. See the following example:
         ```
         mutual
           def Foo.f ... := ...
           def _root_.g ... := ...
             let rec h := ...
             ...
         end
         ```
         `def Foo.f` updates the namespace. Then, even when processing `def _root_.g ...`
         the condition `currNamespace.isPrefixOf fullDeclName` does not hold.
         This is not a big problem because we are planning to modify how we handle the mutual block in the future.

         Note that we don't check for `localDecl.userName == givenName` here.
      -/
      let rec go (ns : Name) : Option LocalDecl := do
        if { givenNameView with name := ns ++ givenNameView.name }.review == fullDeclName then
          return localDecl
        match ns with
        | .str pre .. => go pre
        | _ => failure
      return (← go currNamespace)
  /- Traverse the local context backwards looking for match `givenNameView`. -/
  let findLocalDecl? (givenNameView : MacroScopesView) : Option LocalDecl :=
    let givenName := givenNameView.review
    let localDecl? := decls.findSomeRev? fun localDecl? => do
      let localDecl ← localDecl?
      if localDecl.isAuxDecl then
        if let some fullDeclName := auxDeclToFullName.get? localDecl.fvarId then
          matchAuxRecDecl? localDecl fullDeclName givenNameView
        else
          matchLocalDecl? localDecl givenName
      else
        matchLocalDecl? localDecl givenName
    if localDecl?.isSome then
      localDecl?
    else
      -- Search auxDecls again trying an exact match of the given name
      decls.findSomeRev? fun localDecl? => do
        let localDecl ← localDecl?
        guard localDecl.isAuxDecl
        matchLocalDecl? localDecl givenName
  /-
  We visit the prefixes of `n` from longest to shortest, collecting the removed components as
  projections. At each prefix, the most recent matching local declaration wins, so `let rec` and
  `where` declarations shadow earlier locals of the same name (#3079). An ordinary local wins
  outright. Auxiliary declarations stand for global declarations still being defined, so they
  instead compete with globals by longest prefix and win ties: in
  ```
  def foo.aux := 1
  def foo : Nat → Nat
    | n => foo.aux -- should not be interpreted as `(foo).aux`
  ```
  the global `foo.aux` wins over a projection through the auxiliary declaration `foo`, while in
  ```
  example : Nat :=
    let n := 0
    n.succ + (m |>.succ) + m.succ
  where
    m := 1
  ```
  `m.succ` projects through `m` because there is no global `m.succ` (#1850). See also test
  `aStructPerfIssue.lean`.
  -/
  let rec loop (n : Name) (projs : List String) (auxDecl? : Option (LocalDecl × List String)) := do
    let mut auxDecl? := auxDecl?
    if let some decl := findLocalDecl? { view with name := n } then
      if !decl.isAuxDecl then
        return some (decl.toExpr, projs)
      auxDecl? := auxDecl? <|> some (decl, projs)
    if let .str pre s := n then
      return ← loop pre (s::projs) auxDecl?
    let some (decl, projs) := auxDecl? | return none
    if !projs.isEmpty then
      -- a global prefix is longer than the auxiliary declaration's iff it leaves fewer projections
      let r ← resolveGlobalName (enableLog := false) view.review
      if r.any (·.2.length < projs.length) then
        return none
    return some (decl.toExpr, projs)
  loop view.name [] none

/-- Resolves the name `n` in the local context. -/
def resolveLocalName [MonadLCtx m] (n : Name) : m (Option (Expr × List String)) := do
  let lctx ← getLCtx
  resolveLocalNameCore (extractMacroScopes n) lctx.decls lctx.auxDeclToFullName

/--
Finds an efficient name that unambiguously resolves to the given name `n₀`, if possible.
Considers suffixes of `n₀` and suffixes of aliases of `n₀` when "unresolving".
Aliases are considered first.

When `fullNames` is true, returns either `n₀` or `_root_.n₀`.

When `allowHorizAliases` is false, then "horizontal aliases" (ones that are not put into a parent namespace) are filtered out.
The assumption is that non-horizontal aliases are "API exports" (i.e., intentional exports that should be considered to be the new canonical name).
"Non-API exports" arise from (1) using `export` to add names to a namespace for dot notation or (2) projects that want names to be conveniently and permanently accessible in their own namespaces.

`filter` specifies a predicate that the unresolved name must additionally satisfy.

This function is meant to be used for pretty printing.
If `n₀` is an accessible name, then the result will be an accessible name.

The name `n₀` may be private.
-/
def unresolveNameGlobal? (n₀ : Name)
    (fullNames := false) (allowHorizAliases := false)
    (filter : Name → m Bool := fun _ => pure true) :
    m (Option Name) := OptionT.run do
  let view := extractMacroScopes n₀
  -- `n₁` is the name without any private prefix or macro scopes
  let n₁ := privateToUserName view.name
  if fullNames then
    -- Prefer `n₀` without `_root_`, but add it if necessary.
    -- (Note: `ResolveName.resolveExact` allows `_root_` for private names accessible to the current module.)
    return ← tryResolve view n₁ <|> tryResolve view (rootNamespace ++ n₁)
  -- Now we consider aliases and the (potential) fully qualified name.
  -- If horizontal aliases are not allowed, then any aliases that aren't from a parent namespace of `n₁` are skipped.
  -- We try all suffixes for each option, taking the first that resolves to `n₀`, if any.
  let mut aliases := (getRevAliases (← getEnv) n₀).toArray
  unless allowHorizAliases do
    aliases := aliases.filter fun n => n.getPrefix.isPrefixOf n₁.getPrefix
  aliases.firstM (unresolveNameCore none) -- do not apply macro scopes on `n₀` to aliases
    <|> unresolveNameCore view (rootNamespace ++ n₁)
where
  /-- Adds any macro scopes to `n`, then returns it if it resolves to `n₀` and isn't filtered out. -/
  tryResolve (view? : Option MacroScopesView) (n : Name) : OptionT m Name := do
    let n' := if let some view := view? then { view with name := n }.review else n
    let [(potentialMatch, _)] ← resolveGlobalName (enableLog := false) n' | failure
    guard <| potentialMatch == n₀
    guard <| ← filter n'
    return n'
  unresolveNameCore (view? : Option MacroScopesView) (n : Name) : OptionT m Name := do
    guard <| !n.hasMacroScopes
    let n := privateToUserName n
    let mut candidate := Name.anonymous
    for cmpt in n.revIter do
      candidate := Name.appendCore cmpt candidate
      try
        return ← tryResolve view? candidate
      catch _ : Unit => pure ()
    failure

/--
Finds an efficient name that unambiguously resolves to the given name `n₀`, if possible.
If not, it returns `n₀`. (See `unresolveNameGlobal?`, which returns `none` instead.)
-/
def unresolveNameGlobal (n₀ : Name) (fullNames := false) (allowHorizAliases := false)
    (filter : Name → m Bool := fun _ => pure true) : m Name := do
  let n? ← unresolveNameGlobal? n₀ (fullNames := fullNames) (allowHorizAliases := allowHorizAliases) (filter := filter)
  return n?.getD n₀

/-- Like `Lean.unresolveNameGlobal?`, but also ensures that the unresolved name does not conflict
with the names of any local declarations. Returns `none` if the name cannot be referred to.
For example, the name may be private and not accessible to the current module, or it may have macro scopes.-/
def unresolveNameGlobalAvoidingLocals? [MonadLCtx m] (n₀ : Name) (fullNames := false) : m (Option Name) :=
  unresolveNameGlobal? n₀ (fullNames := fullNames) (filter := fun n => Option.isNone <$> resolveLocalName n)

/-- Like `Lean.unresolveNameGlobalAvoidingLocals?`, but returns `n₀` unchanged if the name cannot be referred to. -/
def unresolveNameGlobalAvoidingLocals [MonadLCtx m] (n₀ : Name) (fullNames := false) : m Name := do
  let n? ← unresolveNameGlobalAvoidingLocals? n₀ (fullNames := fullNames)
  return n?.getD n₀

end Lean
