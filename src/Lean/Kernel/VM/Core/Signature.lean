/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Std.Data.HashMap.Basic
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.HistoryChainSource
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.CharacterCode

/-!
Infer a lambda argument layout before compiling its uses. The application
rule checks this layout against the caller's operands.
-/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def maxDepth := 32

structure Budget where
  left : Nat := 2048
  rows : Nat := 2048
  remaining : Nat := maxDepth
  enums : Std.HashMap Name ScalarType := {}
  layouts : LayoutCache := {}
  nestedList : Option Name := none
  -- Advance on discovery, direct reuse or loading an entry that used an enumeration.
  enumUses : Nat := 0
  share : Bool := false
  rootOnly : Bool := false
  packing : List (ScalarType × Bool) := []
  complete : Bool := false
  variants : Bool := false

abbrev Infer := OptionT (StateM Budget)

-- Truncating a search at a local resource limit cannot rule out the
-- same signature with a fresh budget.
def limited {α : Type} : Infer α := do
  modify fun s => { s with rootOnly := true }
  failure

-- A recursive result may retain the unconsumed suffix of an input list.
def packedTail (ty : ScalarType) (Γ : List Slot) : Bool :=
  Γ.any fun
    | .value (.chunk elem) => ty == elem
    | _ => false

-- An expression has distinct keys for literal and parameter layouts.
-- A collision with a different expression is checked against the saved type.
@[inline] def literalKey (e : @& Expr) : UInt64 :=
  e.hash ^^^ 0x8000000000000000

def enumSize : ScalarType → Nat
  | .choice _ t => enumSize t + 1
  | _ => 1

-- The cost of discovering a nullary enumeration is paid once per type.
def charge (s : Budget) (x : SavedLayout) : Nat × Std.HashMap Name ScalarType :=
  if x.enums.isEmpty then (x.rows,s.enums) else
  if s.enums.isEmpty then (x.rows,x.enums) else
  x.enums.fold (init := (x.rows,s.enums)) fun (rows,enums) n ty =>
    if enums.contains n then (rows-enumSize ty,enums) else (rows,enums.insert n ty)

-- A type such as `Handler α` can occur in many fields of a record.
-- A nested final argument can depend on one type parameter.
def parameter? (Γ : @& List Slot) : Nat → (@& Expr) → Option MethodResult
  | _+1, .app f (.bvar i) => do
    guard (!f.hasLooseBVars)
    let some (.typeHint ty) := Γ[i]? | none
    return ty
  | k+1, .app f x => do
    guard (!f.hasLooseBVars)
    parameter? Γ k x
  | _, _ => none

-- An entry records all enumerations it used. With a nonempty table,
-- publish the layout only if it never consulted that table.
@[inline] def memo (packLists : Bool) (Γ : @& List Slot) (e : @& Expr) (k : Nat)
    (build : Infer MethodResult) : Infer MethodResult := do
  let s ← get
  let budget+1 := s.left | limited
  let step := fun packing => { s with left := budget, remaining := min s.remaining (k-1), packing }
  if let some raw := signature? e then
    set (step s.packing)
    return raw
  if let .const n _ := e then
    if let some ty := s.enums[n]? then
      set { (step s.packing) with enumUses := s.enumUses+1 }
      return .data ty
  -- A placeholder prevents publishing the result, but independent
  -- siblings can still use complete layouts already in the table.
  let param := if e.hasLooseBVars then parameter? Γ k e else none
  let reusable := !e.hasLooseBVars || param.isSome
  -- The only loose variable is the final parameter. Match its layout
  -- separately so pushing constructor fields does not invalidate this key.
  let e := if param.isSome then
    let i := e.looseBVarRange - 1
    e.lowerLooseBVars i i
  else e
  let key := if packLists then e.hash else literalKey e
  if reusable && !s.layouts.isEmpty then
    if let some prev := s.layouts[key]? then
      if e == prev.key && param == prev.parameter && prev.depth ≤ k &&
          prev.nodes ≤ s.left && prev.rows ≤ s.rows &&
          prev.packing.all (fun ⟨ty,b⟩ => packedTail ty Γ == b) then
        let (rows,enums) := charge s prev
        set { s with
          left := s.left-prev.nodes, rows := s.rows-rows, enums
          enumUses := if prev.enums.isEmpty then s.enumUses else s.enumUses+1
          packing := if s.packing.isEmpty then prev.packing else prev.packing ++ s.packing
          remaining := min s.remaining (k-prev.depth) }
        let some result := prev.result | failure
        return result
  let active := reusable && s.share
  -- Each entry records only the tail queries made by its own subtree.
  set (step (if active then [] else s.packing))
  let value ← liftM build.run
  let t ← get
  let nodes := s.left-t.left
  -- Truncated layouts and placeholder fields depend on the remaining budget.
  -- Save them only at the root, where every call starts with the same limits.
  if active && t.share && (nodes > 1 || s.rows > t.rows+1) &&
      (s.enums.isEmpty || s.enumUses == t.enumUses) &&
      (param.isNone || nodes > 2) &&
      (k == maxDepth || !t.rootOnly) then
    -- Previously visited siblings can only increase this upper bound.
    let depth := if t.rootOnly then k else k-t.remaining
    let enums := if s.enums.isEmpty then t.enums else {}
    let entry : SavedLayout := ⟨e,value,depth,nodes,s.rows-t.rows,enums,t.packing,param⟩
    let saved := t.layouts.insert key entry
    -- Without a packing query, a complete literal layout also describes
    -- the same type when nested in a deferred result.
    let saved := if !packLists && !t.rootOnly && value.isSome && t.packing.isEmpty then
      saved.insert e.hash entry else saved
    set { t with layouts := saved }
  if active && !s.packing.isEmpty then
    modify fun child => {child with packing := child.packing ++ s.packing}
  let some result := value | failure
  return result

@[specialize] def collectFields (next : List Slot → Expr → Infer MethodResult) (mask : Nat) :
    Nat → Nat → List Slot → List MethodResult → (@& Expr) → Infer FieldTypes
  | 0, _, _, args, _ => do
    return args.foldl (fun tail ty => field ty tail) .nil
  | left+1, i, Γ, args, .forallE _ dom b _ => do
    let sig ← if mask.testBit i then next Γ dom else pure (.data .erased)
    if left == 0 then
      return args.foldl (fun tail ty => field ty tail) (field sig .nil)
    collectFields next mask left (i+1) (.ignored :: Γ) (sig :: args) b
  | _, _, _, _, _ => failure

@[specialize] def fields (env : Decls)
    (next : List Slot → Expr → Infer MethodResult) (Γ : List Slot)
    (ctor : @& ConstructorVal) (params : Array Expr) : Infer FieldTypes := do
  if params.isEmpty && ctor.numFields == 0 then return .nil
  let mask := maskOf env (ctor.numParams+ctor.numFields) ctor.type true
  if params.isEmpty then
    return ← collectFields next mask ctor.numFields ctor.numParams Γ [] ctor.type
  let mut type := ctor.type
  for x in params do
    let .forallE _ _ b _ := type | failure
    type := b.instantiate1 x
  collectFields next mask ctor.numFields ctor.numParams Γ [] type

-- The family layout stores direct child indices. Check for unsupported
-- lists of children before expanding the other fields of a nested type.
def childrenList (n : Name) : Expr → Bool
  | .forallE _ dom b _ =>
    (dom.isAppOfArity ``List 1 && dom.appArg!.isAppOf n) || childrenList n b
  | _ => false

@[inline] def reserveRows (count : Nat) : Infer Unit := do
  if count > (← get).rows then return ← limited
  modify fun s => { s with rows := s.rows - count }

-- A recursive field points back to these rows. The remaining fields
-- refer to the layout of a payload by index.
def family (env : Decls) (next : List Slot → Expr → Infer MethodResult)
    (Γ : List Slot) (params : Array Expr) (ind : InductiveVal) : Infer MethodResult := do
  let names := ind.ctors
  reserveRows names.length
  if ind.numNested > 0 then
    -- The declaration itself contains a list of children, independent
    -- of any type arguments or caller layout. Remember its exact name.
    guard ((← get).nestedList != some ind.name)
    for name in names do
      let some (.ctorInfo ctor) := env.find? name | failure
      if childrenList ind.name (ctor.type.getForallBodyMaxDepth ctor.numParams) then
        modify fun s => {s with nestedList := some ind.name}
        failure
  let mut rows := []
  let mut types := #[]
  for n in names do
    let some (.ctorInfo ctor) := env.find? n | failure
    guard (ctor.numParams == params.size)
    let mask := maskOf env (ctor.numParams+ctor.numFields) ctor.type true
    let mut type := ctor.type
    for x in params do
      let .forallE _ _ b _ := type | failure
      type := b.instantiate1 x
    -- Decide recursion before specializing parameters. A payload could
    -- itself be an instance of this inductive with different parameters.
    let mut declared := ctor.type.getForallBodyMaxDepth ctor.numParams
    let mut row := []
    let mut slots := Γ
    for i in [:ctor.numFields] do
      let .forallE _ dom b _ := type | failure
      let .forallE _ raw body _ := declared | failure
      declared := body
      if raw.isAppOf ctor.induct then
        row := none :: row
      else
        let ty ← if mask.testBit (ctor.numParams+i) then next slots dom else pure (.data .erased)
        row := some types.size :: row
        types := types.push ty
      slots := .ignored :: slots
      type := b
    rows := (n,row.reverse) :: rows
  return .data (.family rows.reverse (types.foldr field .nil))

@[specialize] def alternatives (env : Decls)
    (next : List Slot → Expr → Infer MethodResult)
    (Γ : List Slot) (ind : Name) (params : Array Expr) (names : List Name) : Infer MethodResult := do
  reserveRows names.length
  let rec collect (rest : List Name) (acc : Option ScalarType) (flat : Bool) : Infer MethodResult := do
    let n :: more := rest | do
      let some ty := acc | failure
      if flat then modify fun s => { s with enums := s.enums.insert ind ty, enumUses := s.enumUses+1 }
      return .data ty
    let some (.ctorInfo ctor) := env.find? n | failure
    guard (ctor.numParams == params.size)
    let fs ← fields env next Γ ctor params
    let ty := ScalarType.record n ctor.cidx fs
    collect more (some (if let some r := acc then .choice ty r else ty)) (flat && ctor.numFields == 0)
  collect names.reverse none params.isEmpty

-- Recover the domain of a lambda under a dependent successor arm.
-- The application rule still checks the supplied argument.
def predecessor? : Expr → Option Expr
  | .app (.const ``Nat.succ _) n => some n
  | .app (.app f n) a => do
    guard (f.isConstOf ``Nat.add || (f.isAppOfArity ``HAdd.hAdd 4 &&
      f.appArg!.isAppOfArity ``instHAdd 2 && f.appArg!.appArg!.isConstOf ``instAddNat))
    let k+1 ← a.rawNatLit? <|> a.nat? | none
    return if k == 0 then n else mkApp2 (mkConst ``Nat.add) n (mkRawNatLit k)
  | _ => none

def returnsSort (e : @& Expr) (propOnly := false) : Bool :=
  match e with
  | .forallE _ _ b _ => returnsSort b propOnly
  | e => if propOnly then e.isProp else e.isSort

-- Inspect irreducible type synonyms for layout hints. The proof of the
-- emitted code still uses the restricted lookup.
@[inline] def layoutInfo? (env : Decls) (n : Name) : Option ConstantInfo :=
  env.layoutFind? n

-- Limit the *total* expansion through aliases and structure fields.
def infer (env : Decls) (packLists : Bool) :
    Nat → List Slot → (@& Expr) → Infer MethodResult
  | 0, _, _ => limited
  | k+1, Γ, e => memo packLists Γ e (k+1) do
    let next := infer env packLists k Γ
    if e.hasLooseBVars then
      if let .bvar i := e.getAppFn then
        let some (.typeHint ty) := Γ[i]? | failure
        return ty
    match e with
    | .const ``Char [] => return .data Character.ty
    | .const ``String [] => return .data .utf8
    | .const ``ByteArray [] => return .data .bytes
    | .app (.app (.const ``Nat.below _) _) _
    | .app (.app (.app (.const ``List.below _) _) _) _ =>
      -- A matcher can abstract over the history passed to its continuation.
      modify fun s => { s with share := false }
      guard (!(← get).complete)
      let some ty := Γ.findSome? fun slot => match slot with
        | .value (ty@(.family [(``PProd.mk,[some 0,none])] (.cons _ .nil))) => some ty
        | .value (ty@(.family [(``PProd.mk,[some 0,none])] (.method _ _ .nil))) => some ty
        | _ => none
      | failure
      return .data ty
    -- These fields use the type parameters directly. Visit the constructors
    -- in the same order as alternatives so they consume the same budget.
    | .app (.app (.const ``Prod _) α) β =>
      let x ← next α
      let y ← next β
      return .data (.record ``Prod.mk 0 (field x (field y .nil)))
    | .app (.const ``Option _) α =>
      reserveRows 2
      let x ← next α
      return .data (.choice (.record ``Option.none 0 .nil) (.record ``Option.some 1 (field x .nil)))
    | .app (.app (.const ``Except _) ε) α =>
      reserveRows 2
      let x ← next α
      let y ← next ε
      return .data (.choice (.record ``Except.error 0 (field y .nil)) (.record ``Except.ok 1 (field x .nil)))
    | .app (.const ``List _) α =>
      -- Empty fields need no element representation. The argument check
      -- still rejects a nonempty field containing accessible elements.
      let ty ← match ← liftM (next α).run with
        | some (.data ty) => pure ty
        | some (.more args out) => return .data (.methods args out)
        | none =>
          guard α.getAppFn.isConst
          if (← get).left == 0 then return ← limited
          -- A literal always starts with the same limits. A deferred branch
          -- requires a complete signature even at the root.
          modify fun s => if packLists then { s with share := false } else { s with rootOnly := true }
          guard (!(← get).complete)
          pure .bottom
      if packLists then return .data (.chunk ty)
      let packed := packedTail ty Γ
      if (← get).share then
        modify fun s => {s with packing := (ty,packed) :: s.packing}
      return .data (if packed then .chunk ty else .list ty)
    | .app (.app (.const ``Quot _) α) _ =>
      match ← next α with
      | .data ty =>
        let rep := match ty with
          | .list item => .chunk item
          | _ => ty
        return .data (.quot rep)
      | .more args out =>
        return .data (.quotFn args out)
    | .app (.const ``Array _) α =>
      let .data ty ← next α | failure
      return .data (.array ty)
    | .app (.app (.const ``Vector _) α) _ =>
      let .data ty ← next α | failure
      return .data (.wrap ⟨``Vector,``Vector.mk⟩ (.array ty))
    | .app (.app (.app (.app (.const ``Nat.casesOn _) _) discr) zero) succ =>
      if let .bvar i := discr then
        let some (.value (.natCase positive)) := Γ[i]? | failure
        if !positive then return ← next zero
        let .lam _ _ body _ := succ | failure
        return ← infer env packLists k (.ignored :: Γ) body
      if let some n := predecessor? discr then return ← next (succ.beta #[n])
      let some i := discr.rawNatLit? <|> discr.nat? | failure
      next (if i == 0 then zero else succ.beta #[mkRawNatLit (i-1)])
    | .mdata _ a => next a
    | .forallE _ a b _ =>
      -- Callback domains must agree with the corresponding lambda, even
      -- when inferring the element layout of an empty list.
      let input ← if isProofType env a then pure (.data .erased) else infer env true k Γ a
      return .more (field input .nil) (← infer env packLists k (.ignored :: Γ) b)
    | _ =>
      let head := e.getAppFn
      if head.isLambda then return ← next e.headBeta
      if let .proj ind i a := head then
        -- Projection reduction uses a separate depth bound.
        modify fun s => {s with rootOnly := true}
        let some r := (fieldOf env ind i k a).run' k | failure
        return ← next (r.expr.beta e.getAppArgs)
      let .const n _ := head | failure
      if let some w := Unsigned.width? (.str n "ofNat") then return .data w.val.ty
      let xs := e.getAppArgs
      match layoutInfo? env n with
      | some (.defnInfo d) =>
        guard (d.value.getNumHeadLambdas ≤ xs.size)
        next (d.value.beta xs)
      | some (.recInfo r) =>
        -- A type-valued match can give recursive children different scalar layouts.
        guard ((← get).variants && r.numMotives == 1 && xs.size == r.getMajorIdx + 1)
        guard xs[r.numParams]!.getLambdaBody.headBeta.isSort
        let mut out : Option ScalarType := none
        for i in [:r.numMinors] do
          let minor := xs[r.numParams + 1 + i]!.headBeta
          let ctx := List.replicate minor.getNumHeadLambdas .ignored ++ Γ
          let .data ty ← infer env packLists k ctx minor.getLambdaBody | failure
          guard (Widen.scalarTag ty).isSome
          if let some prev := out then
            let some member := Widen.scalarChoice ty prev | failure
            if member.inject.isNone then out := some (.choice ty prev)
          else out := some ty
        let some ty := out | failure
        return .data ty
      | some (.inductInfo ind) =>
        guard (!returnsSort ind.type true && ind.numParams + ind.numIndices == xs.size)
        if ind.ctors.isEmpty then return .data .bottom
        -- Indices select constructors. Only parameters specialize their fields.
        let xs := if ind.numIndices == 0 then xs else xs.extract 0 ind.numParams
        if ind.isRec then return ← family env (infer env packLists k) Γ xs ind
        let [name] := ind.ctors | alternatives env (infer env packLists k) Γ n xs ind.ctors
        let some (.ctorInfo ctor) := env.find? name | failure
        return .data (.record name ctor.cidx (← fields env (infer env packLists k) Γ ctor xs))
      | _ => failure

def signatureOf? (env : Decls) (Γ : List Slot) (dom : Expr)
    (packLists := false) : Option MethodResult :=
  ((infer env packLists maxDepth Γ dom).run).run' {}

def familySignature? (env : Decls) (Γ : List Slot) (dom : Expr) (indexed : Bool) :
    Option MethodResult :=
  ((infer env true maxDepth Γ dom).run).run' {variants := indexed}

-- Hints for operands are checked against the actual argument. A
-- deferred result must have a layout independent of placeholder fields.
def cachedSignature (env : Decls) (Γ : List Slot) (dom : Expr)
    (layouts : Layouts env) (complete := false) : Layouts env × Option MethodResult :=
  let (value,s) := ((infer env true maxDepth Γ dom).run).run
    {layouts := layouts.signatures, nestedList := layouts.nestedList, share := true, complete}
  ({layouts with signatures := s.layouts, nestedList := s.nestedList},if complete && !s.share then none else value)

-- A list literal may retain a packed tail of the same element type.
-- Recheck which element types have a packed tail in the current frame.
def cachedLiteral (env : Decls) (Γ : List Slot) (dom : Expr)
    (layouts : Layouts env) : Layouts env × Option MethodResult :=
  let (value,s) := ((infer env false maxDepth Γ dom).run).run
    {layouts := layouts.signatures, nestedList := layouts.nestedList, share := true}
  ({layouts with signatures := s.layouts, nestedList := s.nestedList},value)

-- Updating an optional entry may clear it, even when the initial
-- collection contains only present entries.
mutual
def mutableRecord : ScalarType → ScalarType
  | .record name tag fs => .record name tag (mutableFields fs)
  | .list (x@(.record ``Option.some ..)) | .chunk (x@(.record ``Option.some ..)) =>
    .chunk (.choice (.record ``Option.none 0 .nil) x)
  | ty => ty

def mutableFields : FieldTypes → FieldTypes
  | .cons x rest => .cons (mutableRecord x) (mutableFields rest)
  | .method args out rest => .method args out (mutableFields rest)
  | .saturated args out rest => .saturated args out (mutableFields rest)
  | .nil => .nil
end

-- A parameter of a record can be abstract even though its representation
-- is known from a local operand. Every application checks the entire layout.
def localRecord? (env : Decls) (Γ : List Slot) (dom : Expr) : Option ScalarType := do
  let .const n _ := dom.getAppFn | none
  let some (.inductInfo ind) := env.find? n | none
  let [ctor] := ind.ctors | none
  guard (!returnsSort ind.type true)
  let mut found := none
  for slot in Γ do
    match slot with
    | .value (ty@(.record name ..))
    | .value (.list (ty@(.record name ..)))
    | .value (.chunk (ty@(.record name ..))) =>
      if name == ctor then
        if let some prev := found then guard (prev == ty)
        else found := some ty
    | _ => pure ()
  found.map mutableRecord

-- A type family can have a uniform representation, for example fun _ => Nat → Int.
def typeHint? (env : Decls) (Γ : List Slot) (dom e : Expr)
    (layouts : Layouts env) : Layouts env × Option MethodResult :=
  if returnsSort dom then
    let n := e.getNumHeadLambdas
    cachedSignature env (List.replicate n .ignored ++ Γ) e.getLambdaBody layouts (complete := true)
  else (layouts,none)

def elementType (env : Decls) (Γ : List Slot) (e : Expr) (cache : Layouts env) :
    Layouts env × ScalarType :=
  let (layouts,layout) := cachedLiteral env Γ e cache
  let ty := match layout with
    | some (.data ty) => ty
    | _ => .bottom
  (layouts,ty)

end Lean.Kernel.VM.Core
