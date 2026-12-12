import Lean

/-!
Generates the synthetic environment of the `completion` benchmark from a profile that
`ExtractProfile.lean` extracted from a real environment.

usage: `Generate <profile.json> <output.olean> <percent>`

The output is the module `SyntheticMathlib`. It imports nothing, also not the core library, and all
its declarations are in the namespace `Syn`. Thus the benchmark does not change when the
declarations of the core library change. `<percent>` scales the number of declarations.

The generator reproduces these properties of the profile, because they drive the cost of completion
requests:
- The number of declarations of each kind, with the share that completion does not show.
- The words in the names, the number of words in a name and the size of each namespace.
- The largest namespaces with their names and their share of functions that dot completion shows.
- The number of binders in a type and the kinds of the binder types.

The kernel checks each declaration, so the environment is well-typed. A theorem states a
proposition, and its proof is the axiom `Syn.proof`.

The result is a function of the profile, of `<percent>` and of this file only. Do not use functions
whose result can change with the core library, for example random numbers or the order of a hash
map.
-/

open Lean

/-- An entry of a table in the profile. Its JSON form is the array `[key, count]`. -/
structure Count (Key : Type) where
  key : Key
  count : Nat

instance {Key : Type} [FromJson Key] : FromJson (Count Key) where
  fromJson? json := do
    let #[key, count] ← json.getArr?
      | throw "expected an array with a key and a count"
    return { key := ← fromJson? key, count := ← fromJson? count }

structure PrefixProfile where
  name : String
  size : Nat
  dotMethods : Nat
  dotIdMethods : Nat
  kind : String
  arity : Nat
  isProp : Bool
deriving FromJson

structure Profile where
  eligible : Nat
  eligiblePrivate : Nat
  deprecated : Nat
  aliases : Nat
  pureNamespaces : Nat
  prefixCount : Nat
  tokenTotal : Nat
  kinds : Array (Count String)
  ineligible : Array (Count String)
  tokenCounts : Array (Count Nat)
  tokens : Array (Count String)
  components : Array (Count String)
  prefixDepths : Array (Count Nat)
  prefixSizes : Array (Count Nat)
  prefixes : Array PrefixProfile
  arities : Array (Count Nat)
  typeSorts : Array (Count String)
  binderHeads : Array (Count String)
  binderInfos : Array (Count String)
  theoremConclusions : Array (Count String)
  otherConclusions : Array (Count String)
deriving FromJson

def countOf (counts : Array (Count String)) (key : String) : Nat :=
  ((counts.find? (·.key == key)).map (·.count)).getD 0

def sumOf {Key : Type} (counts : Array (Count Key)) : Nat := Id.run do
  let mut sum := 0
  for entry in counts do
    sum := sum + entry.count
  return sum

/-- The namespace of all declarations. Thus no declaration has a name that Lean knows. -/
def rootName : Name := `Syn

/-- The proof of each theorem: `axiom Syn.proof : ∀ {p : Prop}, p`. -/
def proofName : Name := rootName ++ `proof

structure GenState where
  /-- The state of a SplitMix64 random number generator. -/
  seed : UInt64
  env : Environment
  usedNames : Std.HashSet Name := {}
  /-- The number of public declarations that completion shows, for each namespace. -/
  publicCounts : Std.HashMap Name Nat := {}

abbrev GenM := StateRefT GenState IO

def randomUInt64 : GenM UInt64 := do
  let seed := (← get).seed + 0x9E3779B97F4A7C15
  modify fun s => { s with seed }
  let z := (seed ^^^ (seed >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  return z ^^^ (z >>> 31)

/-- A random number less than `bound`, or `0` if `bound` is `0`. -/
def randomBelow (bound : Nat) : GenM Nat := do
  if bound == 0 then
    return 0
  -- The remainder in `UInt64` needs no large natural number.
  return ((← randomUInt64) % bound.toUInt64).toNat

/-- Is true with the probability `numerator / denominator`. -/
def chance (numerator denominator : Nat) : GenM Bool :=
  return (← randomBelow denominator) < numerator

/-- Samples items in proportion to their weights. -/
structure Sampler (Item : Type) where
  items : Array Item
  /-- `bounds[i]` is the sum of the weights of the items `0` to `i`. -/
  bounds : Array Nat

def Sampler.empty {Item : Type} : Sampler Item := { items := #[], bounds := #[] }

/-- A sampler that gives each key with its count as the weight. -/
def Sampler.ofCounts {Item : Type} (counts : Array (Count Item)) : Sampler Item := Id.run do
  let mut items := #[]
  let mut bounds := #[]
  let mut sum := 0
  for { key, count } in counts do
    if count == 0 then
      continue
    sum := sum + count
    items := items.push key
    bounds := bounds.push sum
  return { items, bounds }

def Sampler.total {Item : Type} (sampler : Sampler Item) : Nat := sampler.bounds.back?.getD 0

/-- The first index between `low` and `high` whose bound is greater than `target`. -/
partial def Sampler.find (bounds : Array Nat) (target low high : Nat) : Nat :=
  if low + 1 < high then
    let middle := (low + high) / 2
    if bounds[middle - 1]! > target then
      find bounds target low middle
    else
      find bounds target middle high
  else
    low

def Sampler.sample {Item : Type} [Inhabited Item] (sampler : Sampler Item) : GenM Item := do
  let target ← randomBelow sampler.total
  return sampler.items[Sampler.find sampler.bounds target 0 sampler.bounds.size]!

/--
Words with their frequencies. `rareWeight` is the total frequency of the words that are not in
`common`.
-/
structure Vocabulary where
  common : Sampler String
  rareWeight : Nat
  /-- A rare word gets a common word at its end. This gives them the length of the profile. -/
  isRareCompound : Bool

def Vocabulary.sample (vocabulary : Vocabulary) : GenM String := do
  if (← chance vocabulary.common.total (vocabulary.common.total + vocabulary.rareWeight)) then
    vocabulary.common.sample
  else
    -- A rare word is long, as the words of the less frequent half are.
    let words := vocabulary.common.items
    let word := words[words.size / 2 + (← randomBelow (words.size - words.size / 2))]!
    if vocabulary.isRareCompound then
      return word ++ (← vocabulary.common.sample).capitalize
    else
      return word

/--
A constant of the type `Type → … → Sort` with `arity` parameters. The sort is `Prop` or `Type`.
All uses share `expr`, as the terms of a real environment share their subterms.
-/
structure TypeHead where
  name : Name
  arity : Nat
  isProp : Bool
  expr : Expr
deriving Inhabited

inductive PrefixKind where
  /-- The prefix is not the name of a declaration. -/
  | pureNamespace
  | inductiveType
  | classType
  /-- A definition that unfolds to an inductive type. -/
  | definitionType
  /-- The prefix is the name of a declaration that is not a type. -/
  | declaration
deriving BEq, Inhabited

structure Prefix where
  name : Name
  /-- The constant `name`. -/
  expr : Expr
  kind : PrefixKind
  typeArity : Nat
  /-- Is the type a proposition? A theorem needs a proposition as its conclusion. -/
  isProp : Bool
  /-- The number of declarations in the namespace. -/
  size : Nat
  /-- The share of functions that dot completion shows is `dotMethods / size`. -/
  dotMethods : Nat
  dotIdMethods : Nat
deriving Inhabited

def Prefix.isType (p : Prefix) : Bool :=
  p.kind == .inductiveType || p.kind == .classType || p.kind == .definitionType

def Prefix.head? (p : Prefix) : Option TypeHead :=
  if p.isType then
    some { name := p.name, arity := p.typeArity, isProp := p.isProp, expr := p.expr }
  else
    none

inductive BinderClass where
  | sort
  | classType
  | inductiveType
  | definitionType
  | variable
  | pi
deriving BEq, Inhabited

def BinderClass.ofString : String → BinderClass
  | "sort" => .sort
  | "class" => .classType
  | "definition" => .definitionType
  | "variable" => .variable
  | "pi" => .pi
  | _ => .inductiveType

def classSampler (counts : Array (Count String)) : Sampler BinderClass :=
  .ofCounts (counts.map fun entry => { entry with key := BinderClass.ofString entry.key })

/-- The types of one kind: all of them, the propositions and the other types. -/
structure HeadSet where
  all : Sampler TypeHead := .empty
  props : Sampler TypeHead := .empty
  types : Sampler TypeHead := .empty

def HeadSet.ofPrefixes (prefixes : Array Prefix) (kind : PrefixKind) : HeadSet :=
  let sampler (isIncluded : Prefix → Bool) : Sampler TypeHead :=
    .ofCounts <| (prefixes.filter fun p => p.kind == kind && isIncluded p).filterMap fun p =>
      p.head?.map ({ key := ·, count := p.size })
  { all := sampler fun _ => true, props := sampler (·.isProp), types := sampler (!·.isProp) }

structure Model where
  profile : Profile
  percent : Nat
  tokens : Vocabulary
  components : Vocabulary
  tokenCounts : Sampler Nat
  arities : Sampler Nat
  binderClasses : Sampler BinderClass
  theoremConclusions : Sampler BinderClass
  otherConclusions : Sampler BinderClass
  /-- The share of explicit binders is `explicitBinders / valueBinders`. -/
  explicitBinders : Nat
  valueBinders : Nat
  inductiveTypes : HeadSet := {}
  classTypes : HeadSet := {}
  definitionTypes : HeadSet := {}
  /-- The inductive types without parameters that are not propositions. -/
  closedTypes : Sampler TypeHead := .empty
  /-- `bvars[i]` is the bound variable `i`. -/
  bvars : Array Expr := (Array.range 128).map Expr.bvar

def Model.scaled (model : Model) (count : Nat) : Nat := (count * model.percent + 50) / 100

/-- Adds a declaration. The kernel checks it. -/
def addDecl (decl : Declaration) : GenM Unit := do
  match (← get).env.addDeclCore 0 1000 decl none (doCheck := true) with
  | .ok env => modify fun s => { s with env }
  | .error exception =>
    let message ← (exception.toMessageData {}).toString
    throw <| IO.userError s!"the kernel does not accept {decl.getNames}: {message}"

def modifyEnv (f : Environment → Environment) : GenM Unit :=
  modify fun s => { s with env := f s.env }

def markUsed (name : Name) : GenM Unit :=
  modify fun s => { s with usedNames := s.usedNames.insert name }

/-- Counts the public declaration `name` for its namespace. -/
def countPublic (name : Name) : GenM Unit :=
  modify fun s =>
    let count := s.publicCounts.getD name.getPrefix 0 + 1
    { s with publicCounts := s.publicCounts.insert name.getPrefix count }

/-- A name in `namePrefix` that no declaration has. Adds words to `last` until the name is new. -/
def freshName (model : Model) (namePrefix : Name) (last : String) : GenM Name := do
  let mut last := last
  while (← get).usedNames.contains (Name.str namePrefix last) do
    last := last ++ "_" ++ (← model.tokens.sample)
  let name := Name.str namePrefix last
  markUsed name
  return name

/-- The last component of the name of a declaration: words with `_` between them. -/
def sampleDeclComponent (model : Model) : GenM String := do
  let mut component ← model.tokens.sample
  for _ in 1...(← model.tokenCounts.sample) do
    component := component ++ "_" ++ (← model.tokens.sample)
  return component

def typeSort : Expr := mkSort (.succ .zero)

def propSort : Expr := mkSort .zero

/-- A type variable. Without a type variable in scope, a type without parameters. -/
def mkLeaf (model : Model) (depth sortCount : Nat) : GenM Expr := do
  let visible := min sortCount depth
  if visible == 0 then
    return (← model.closedTypes.sample).expr
  let index := depth - 1 - (← randomBelow visible)
  return model.bvars[index]?.getD (.bvar index)

/-- An application of `head` to type variables. -/
def mkTypeApp (model : Model) (head : TypeHead) (depth sortCount : Nat) : GenM Expr := do
  let mut type := head.expr
  for _ in 0...head.arity do
    type := .app type (← mkLeaf model depth sortCount)
  return type

/--
A type of the kind `binderClass`. `isProp?` selects propositions or the other types. The result is
not `avoid`, if the second try gives a different type.
-/
def sampleHead (model : Model) (binderClass : BinderClass) (isProp? : Option Bool) (avoid : Name)
    : GenM TypeHead := do
  let headSet :=
    match binderClass with
    | .classType => model.classTypes
    | .definitionType => model.definitionTypes
    | _ => model.inductiveTypes
  let select (headSet : HeadSet) : Sampler TypeHead :=
    match isProp? with
    | none => headSet.all
    | some true => headSet.props
    | some false => headSet.types
  let mut sampler := select headSet
  if sampler.total == 0 then
    sampler := select model.inductiveTypes
  let head ← sampler.sample
  if head.name == avoid then
    sampler.sample
  else
    return head

/--
The type of a declaration in the namespace `namePrefix` with `arity` binders. The type variables are
the first binders. If `namePrefix` is a type and `isMethodAllowed` is true, a binder or the
conclusion can have this type, so that dot completion shows the declaration. The conclusion of a
theorem is a proposition, and the conclusion of another declaration is a type.
-/
def mkDeclType
    (model : Model) (namePrefix : Prefix) (arity : Nat) (isTheorem : Bool) (isMethodAllowed : Bool)
    : GenM Expr := do
  let mut sortCount := 0
  let mut valueClasses := #[]
  for _ in 0...arity do
    let binderClass ← model.binderClasses.sample
    if binderClass == .sort then
      sortCount := sortCount + 1
    else
      valueClasses := valueClasses.push binderClass
  if sortCount == 0 && valueClasses.size ≥ 2 then
    -- The other binders need a type variable.
    sortCount := 1
  let head? := if isMethodAllowed then namePrefix.head? else none
  let mut dotIndex? := none
  if head?.isSome && (← chance namePrefix.dotMethods namePrefix.size) then
    -- An instance binder does not get the type of the namespace.
    let candidates := (Array.range valueClasses.size).filter (valueClasses[·]! != .classType)
    if candidates.isEmpty then
      valueClasses := valueClasses.push .inductiveType
      dotIndex? := some (valueClasses.size - 1)
    else
      dotIndex? := some candidates[← randomBelow candidates.size]!
  let binderCount := sortCount + valueClasses.size
  let mut domains := #[]
  for _ in 0...sortCount do
    domains := domains.push (typeSort, BinderInfo.implicit)
  for binderClass in valueClasses, index in 0...valueClasses.size do
    let depth := domains.size
    if let (some head, true) := (head?, dotIndex? == some index) then
      domains := domains.push (← mkTypeApp model head depth sortCount, .default)
      continue
    let domain ←
      match binderClass with
      | .variable => mkLeaf model depth sortCount
      | .pi =>
        pure <| .forallE `a (← mkLeaf model depth sortCount) (← mkLeaf model (depth + 1) sortCount)
          .default
      | _ =>
        let head ← sampleHead model binderClass none namePrefix.name
        mkTypeApp model head depth sortCount
    let binderInfo ←
      if binderClass == .classType then
        pure .instImplicit
      else if (← chance model.explicitBinders model.valueBinders) then
        pure .default
      else
        pure .implicit
    domains := domains.push (domain, binderInfo)
  let conclusionClass ←
    if isTheorem then model.theoremConclusions.sample else model.otherConclusions.sample
  let ownHead? := head?.filter (·.isProp == isTheorem)
  let mut type ←
    if let (some head, true) := (ownHead?, ← chance namePrefix.dotIdMethods namePrefix.size) then
      mkTypeApp model head binderCount sortCount
    else if conclusionClass == .variable && !isTheorem then
      mkLeaf model binderCount sortCount
    else
      let head ← sampleHead model conclusionClass (some isTheorem) namePrefix.name
      mkTypeApp model head binderCount sortCount
  for (domain, binderInfo) in domains.reverse do
    type := .forallE `a domain type binderInfo
  return type

/-- `Type → … → sort` with `arity` parameters. -/
def typeConstructorType (arity : Nat) (sort : Expr) : Expr := Id.run do
  let mut type := sort
  for _ in 0...arity do
    type := .forallE `α typeSort type .default
  return type

/-- `head` applied to its parameters, which are the outermost binders, below `depth` binders. -/
def appliedToParams (head : TypeHead) (depth : Nat) : Expr := Id.run do
  let mut type := head.expr
  for index in 0...head.arity do
    type := .app type (.bvar (depth - 1 - index))
  return type

/-- `∀ {params}, body`, for a `body` below the parameters of `head`. -/
def bindParams (head : TypeHead) (body : Expr) : Expr := Id.run do
  let mut type := body
  for _ in 0...head.arity do
    type := .forallE `α typeSort type .implicit
  return type

/-- The last components of the declarations that Lean generates for an inductive type. -/
def generatedNames : List String :=
  ["rec", "casesOn", "recOn", "brecOn", "below", "noConfusionType", "noConfusion"]

def addAxiom (name : Name) (type : Expr) : GenM Unit :=
  addDecl <| .axiomDecl { name, levelParams := [], type, isUnsafe := false }

def addClassAttribute (name : Name) : GenM Unit := do
  match addClass (← get).env name with
  | .ok env => modifyEnv fun _ => env
  | .error _ => throw <| IO.userError s!"cannot add the class {name}"

/--
Adds an inductive type with its constructors and projections. Also adds the declarations that Lean
generates for an inductive type and that completion does not show.
-/
def addInductiveType (model : Model) (head : TypeHead) (isClass : Bool) (ctorCount fieldCount : Nat)
    : GenM Unit := do
  -- A field has the type of the first parameter. Without parameters, it has the inductive type.
  let fieldType (depth : Nat) : Expr := if head.arity == 0 then head.expr else .bvar (depth - 1)
  for last in generatedNames do
    markUsed (Name.str head.name last)
  -- The fields are in the first constructor. A type without parameters has fields of its own
  -- type. If it has one constructor only, this constructor has no fields, so that the type has
  -- elements. A proposition has no fields.
  let mkFields := if head.isProp || (head.arity == 0 && ctorCount == 1) then 0 else fieldCount
  let mut ctors := #[]
  for index in 0...ctorCount do
    let last ← if index == 0 then pure "mk" else model.tokens.sample
    let name ← freshName model head.name last
    let fields := if index == 0 then mkFields else 0
    let mut type := appliedToParams head (head.arity + fields)
    for field in 0...fields do
      type := .forallE `x (fieldType (head.arity + fields - 1 - field)) type .default
    ctors := ctors.push { name, type := bindParams head type : Constructor }
    countPublic name
  -- The kernel accepts these flags for the inductive types of this generator.
  let sort := if head.isProp then propSort else typeSort
  addDecl <| .inductDecl [] head.arity
    [{
      name := head.name
      type := typeConstructorType head.arity sort
      ctors := ctors.toList
      isImpredicative := false
      isK := false
      hasProjections := false
      hasEta := false
      hasLargeElim := !head.isProp
    }]
    false
  countPublic head.name
  if isClass then
    addClassAttribute head.name
  for field in 0...fieldCount do
    let name ← freshName model head.name (← model.tokens.sample)
    addAxiom name <| bindParams head <|
      .forallE `self (appliedToParams head head.arity) (fieldType (head.arity + 1)) .default
    if field < mkFields then
      modifyEnv (addProjectionFnInfo · name ctors[0]!.name head.arity field isClass)
    countPublic name
  let motive := bindParams head <| .forallE `t (appliedToParams head head.arity) typeSort .default
  let inductiveCount :=
    countOf model.profile.kinds "inductive" + countOf model.profile.kinds "class"
  -- The profile gives the mean number of these declarations for each inductive type.
  for (group, names)
      in [
        ("auxRecursor", ["casesOn", "recOn", "brecOn", "below"]),
        ("noConfusion", ["noConfusionType", "noConfusion"])
      ] do
    let mut remaining := countOf model.profile.ineligible group
    for last in names do
      let name := Name.str head.name last
      if (← chance remaining inductiveCount) then
        addAxiom name motive
        if group == "auxRecursor" then
          modifyEnv (markAuxRecursor · name)
        else
          modifyEnv (markNoConfusion · name default)
      remaining := remaining - inductiveCount

/--
Adds a definition that unfolds to an inductive type with the same parameters. Without such a
type, the definition ignores its parameters.
-/
def addDefinitionType (model : Model) (prefixes : Array Prefix) (head : TypeHead) : GenM Unit := do
  let sort := if head.isProp then propSort else typeSort
  let targets : Sampler TypeHead :=
    .ofCounts <| prefixes.filterMap fun p =>
      if p.kind == .inductiveType && p.isProp == head.isProp && p.typeArity == head.arity then
        p.head?.map ({ key := ·, count := p.size })
      else
        none
  let mut value := head.expr
  if targets.total > 0 then
    value := (← targets.sample).expr
  else
    let target ← sampleHead model .inductiveType (some head.isProp) head.name
    value := target.expr
    for _ in 0...target.arity do
      value := .app value (← model.closedTypes.sample).expr
    for _ in 0...head.arity do
      value := .lam `α typeSort value .default
  addDecl <| .defnDecl {
    name := head.name
    levelParams := []
    type := typeConstructorType head.arity sort
    value
    hints := .abbrev
    safety := .safe
    all := [head.name]
  }
  countPublic head.name

/-- Adds a theorem, a function or a constant. A constant is a declaration without binders. -/
def addOrdinaryDecl (model : Model) (namePrefix : Prefix) (name : Name) (kind : String)
    : GenM Unit := do
  let mut arity ← if kind == "constant" then pure 0 else model.arities.sample
  if kind == "function" then
    arity := max arity 1
  let type ←
    mkDeclType model namePrefix arity (isTheorem := kind == "theorem")
      (isMethodAllowed := kind != "constant")
  if kind == "theorem" then
    addDecl <| .thmDecl { name, levelParams := [], type, value := .app (mkConst proofName) type }
  else
    addAxiom name type
  if isPrivateName name then
    return
  countPublic name
  let publicCount := model.profile.eligible - model.profile.eligiblePrivate
  if (← chance model.profile.deprecated publicCount) then
    match Linter.deprecatedAttr.setParam (← get).env name {} with
    | .ok env => modifyEnv fun _ => env
    | .error message => throw <| IO.userError message

def prefixKindOfProfile (p : PrefixProfile) : PrefixKind :=
  match p.kind with
  | "none" => .pureNamespace
  | "inductive" => .inductiveType
  | "class" => .classType
  | "function" | "constant" => if p.dotMethods > 0 then .definitionType else .declaration
  | _ => .declaration

/-- The namespaces of the profile with their names, and random namespaces for the remaining ones. -/
def mkPrefixes (model : Model) : GenM (Array Prefix) := do
  let profile := model.profile
  let mut prefixes := #[]
  -- `byDepth[d]` has the indices of the prefixes with `d` components below the root namespace.
  let mut byDepth : Array (Array Nat) := #[#[]]
  let mut typeSize := 0
  let mut typeDotMethods := 0
  let mut typeDotIdMethods := 0
  for p in profile.prefixes do
    let name := rootName ++ p.name.toName
    let kind := prefixKindOfProfile p
    markUsed name
    if kind != .pureNamespace && kind != .declaration then
      typeSize := typeSize + p.size
      typeDotMethods := typeDotMethods + p.dotMethods
      typeDotIdMethods := typeDotIdMethods + p.dotIdMethods
    let depth := name.getNumParts - 1
    while byDepth.size ≤ depth do
      byDepth := byDepth.push #[]
    byDepth := byDepth.modify depth (·.push prefixes.size)
    let size := max (model.scaled p.size) 1
    prefixes :=
      prefixes.push {
        name
        expr := mkConst name
        kind
        typeArity := min p.arity 2
        isProp := p.isProp
        size
        dotMethods := (p.dotMethods * size + p.size / 2) / p.size
        dotIdMethods := (p.dotIdMethods * size + p.size / 2) / p.size
      }
  let smallestSize := (profile.prefixes.back?.map (·.size)).getD 1
  -- The profile counts the listed prefixes in the depths. Remove them.
  let depths : Sampler Nat :=
    .ofCounts <| (profile.prefixDepths.filter (·.key > 0)).map fun entry => {
      entry with
      count := entry.count - (byDepth[entry.key]?.getD #[]).size
    }
  let sizes : Sampler Nat := .ofCounts (profile.prefixSizes.filter (2 ^ ·.key ≤ smallestSize))
  let propCount := countOf profile.typeSorts "Prop"
  let typeCount := countOf profile.typeSorts "Type"
  for _ in profile.prefixes.size...model.scaled profile.prefixCount do
    let mut depth ← depths.sample
    while depth > 1 && (byDepth[depth - 1]?.getD #[]).isEmpty do
      depth := depth - 1
    let parent ←
      if depth == 1 then
        pure rootName
      else
        -- A large namespace has more namespaces in it: use the largest one of three candidates.
        let candidates := byDepth[depth - 1]!
        let mut best : Prefix := prefixes[candidates[← randomBelow candidates.size]!]!
        for _ in 0...2 do
          let candidate := prefixes[candidates[← randomBelow candidates.size]!]!
          if candidate.size > best.size then
            best := candidate
        pure best.name
    let mut component ← model.components.sample
    while (← get).usedNames.contains (Name.str parent component)
        || generatedNames.contains component do
      component := component ++ (← model.components.sample).capitalize
    let name := Name.str parent component
    markUsed name
    let bucket ← sizes.sample
    let size := 2 ^ bucket + (← randomBelow (2 ^ bucket))
    let kind :=
      if (← chance profile.pureNamespaces profile.prefixCount) then
        PrefixKind.pureNamespace
      else
        PrefixKind.declaration
    while byDepth.size ≤ depth do
      byDepth := byDepth.push #[]
    byDepth := byDepth.modify depth (·.push prefixes.size)
    -- The types of the profile give the share of the methods for the other types.
    prefixes :=
      prefixes.push {
        name
        expr := mkConst name
        kind
        typeArity := [0, 1, 1, 2][← randomBelow 4]!
        isProp := ← chance propCount (propCount + typeCount)
        size
        dotMethods := size * typeDotMethods / typeSize
        dotIdMethods := size * typeDotIdMethods / typeSize
      }
  return prefixes

/-- Changes prefixes of the kind `declaration` to `kind` until `count` prefixes have this kind. -/
def assignKind (prefixes : Array Prefix) (kind : PrefixKind) (count : Nat)
    : Array Prefix := Id.run do
  let mut prefixes := prefixes
  let mut missing := count - (prefixes.filter (·.kind == kind)).size
  for index in 0...prefixes.size do
    if missing == 0 then
      break
    if prefixes[index]!.kind == .declaration then
      prefixes := prefixes.modify index ({ · with kind })
      missing := missing - 1
  return prefixes

/-- The numbers of theorems, functions and constants that the generator must still add. -/
structure Remaining where
  theorems : Nat
  functions : Nat
  constants : Nat

def Remaining.total (remaining : Remaining) : Nat :=
  remaining.theorems + remaining.functions + remaining.constants

def Remaining.take (remaining : Remaining) (kind : String) : Remaining :=
  match kind with
  | "theorem" => { remaining with theorems := remaining.theorems - 1 }
  | "function" => { remaining with functions := remaining.functions - 1 }
  | _ => { remaining with constants := remaining.constants - 1 }

/-- A kind in proportion to the remaining numbers. -/
def Remaining.sample (remaining : Remaining) : GenM String := do
  let target ← randomBelow remaining.total
  if target < remaining.theorems then
    return "theorem"
  else if target < remaining.theorems + remaining.functions then
    return "function"
  else
    return "constant"

def generate (model : Model) : GenM Unit := do
  let profile := model.profile
  let kindCount (kind : String) : Nat := model.scaled (countOf profile.kinds kind)
  let inductiveCount := kindCount "inductive"
  let classCount := kindCount "class"
  markUsed proofName
  let mut prefixes ← mkPrefixes model
  prefixes := assignKind prefixes .inductiveType inductiveCount
  prefixes := assignKind prefixes .classType classCount
  -- The profile does not have the number of definitions that are types. Use a part of the number
  -- of inductive types.
  prefixes := assignKind prefixes .definitionType (inductiveCount * 2 / 5)
  let inductiveTypes := HeadSet.ofPrefixes prefixes .inductiveType
  let model := {
    model with
    inductiveTypes
    classTypes := HeadSet.ofPrefixes prefixes .classType
    definitionTypes := HeadSet.ofPrefixes prefixes .definitionType
    closedTypes :=
      .ofCounts <| prefixes.filterMap fun p =>
        if p.kind == .inductiveType && !p.isProp && p.typeArity == 0 then
          p.head?.map ({ key := ·, count := p.size })
        else
          none
  }
  for p in prefixes do
    let mut ns := p.name
    while !ns.isAnonymous do
      modifyEnv (·.registerNamespace ns)
      ns := ns.getPrefix
  addAxiom proofName (.forallE `p propSort (.bvar 0) .implicit)
  -- The types. Each inductive type has one constructor. Give the remaining constructors and the
  -- projections to random inductive types.
  let mut ctorCounts := Array.replicate prefixes.size 1
  let mut fieldCounts := Array.replicate prefixes.size 0
  let isInductive (p : Prefix) : Bool := p.kind == .inductiveType || p.kind == .classType
  let inductiveIndices :=
    (Array.range prefixes.size).filter fun index => isInductive prefixes[index]!
  for _ in inductiveIndices.size...kindCount "constructor" do
    let index := inductiveIndices[← randomBelow inductiveIndices.size]!
    ctorCounts := ctorCounts.modify index (· + 1)
  -- Only a type with parameters that is not a proposition gets fields.
  let fieldIndices :=
    inductiveIndices.filter fun index => !prefixes[index]!.isProp && prefixes[index]!.typeArity > 0
  for _ in 0...kindCount "projection" do
    let index := fieldIndices[← randomBelow fieldIndices.size]!
    fieldCounts := fieldCounts.modify index (· + 1)
  for p in prefixes, index in 0...prefixes.size do
    if isInductive p then
      addInductiveType model p.head?.get! (p.kind == .classType) ctorCounts[index]!
        fieldCounts[index]!
  -- The definitions that are types, and the other declarations whose name is a namespace.
  let mut remaining : Remaining := {
    theorems := kindCount "theorem"
    functions := kindCount "function"
    constants := kindCount "constant"
  }
  let mut publicNames := #[]
  for p in prefixes do
    if p.kind == .definitionType then
      addDefinitionType model prefixes p.head?.get!
      remaining := remaining.take (if p.typeArity == 0 then "constant" else "function")
    else if p.kind == .declaration && p.name != rootName then
      let kind ← remaining.sample
      addOrdinaryDecl model { p with name := p.name.getPrefix, kind := .pureNamespace } p.name kind
      remaining := remaining.take kind
  -- The other public declarations. A listed namespace gets the size of the profile. The other
  -- namespaces share the remaining declarations in proportion to their sizes.
  let listed := profile.prefixes.size
  let mut targets := #[]
  let mut listedSum := 0
  let mut otherSum := 0
  for p in prefixes, index in 0...prefixes.size do
    let target := p.size - (← get).publicCounts.getD p.name 0
    targets := targets.push target
    if index < listed then
      listedSum := listedSum + target
    else
      otherSum := otherSum + target
  let budget := remaining.total
  let methodBudget := budget - remaining.constants
  let theoremBudget := remaining.theorems
  let functionBudget := remaining.functions
  let otherBudget := budget - listedSum
  for p in prefixes, index in 0...prefixes.size do
    let mut count := targets[index]!
    if index ≥ listed then
      let hasExtra ← chance (count * otherBudget % otherSum) otherSum
      count := count * otherBudget / otherSum + (if hasExtra then 1 else 0)
    -- Only the theorems and the functions can be methods, and the conclusion of a theorem is a
    -- proposition. Use these numbers for the shares of the methods.
    let sortBudget := if p.isProp then theoremBudget else functionBudget
    let methodPrefix := {
      p with
      size := max 1 (count * methodBudget / budget)
      dotIdMethods := p.dotIdMethods * methodBudget / max sortBudget 1
    }
    for _ in 0...count do
      if remaining.total == 0 then
        break
      let kind ← remaining.sample
      let name ← freshName model p.name (← sampleDeclComponent model)
      addOrdinaryDecl model methodPrefix name kind
      remaining := remaining.take kind
      publicNames := publicNames.push name
  let allPrefixes : Sampler Prefix :=
    .ofCounts (prefixes.map fun p => { key := p, count := p.size })
  while remaining.total > 0 do
    let p ← allPrefixes.sample
    let kind ← remaining.sample
    let name ← freshName model p.name (← sampleDeclComponent model)
    addOrdinaryDecl model p name kind
    remaining := remaining.take kind
    publicNames := publicNames.push name
  -- The private declarations of other modules. Completion reads them and then skips them.
  let rootPrefix : Prefix := { (default : Prefix) with kind := .pureNamespace, size := 1 }
  for index in 0...model.scaled profile.eligiblePrivate do
    let base := publicNames[← randomBelow publicNames.size]!
    let moduleName := Name.str `SyntheticMathlib s!"Module{index % 1000}"
    -- A module cannot have a private name and a public name that are the same for the user.
    let userName ← freshName model base.getPrefix (← sampleDeclComponent model)
    addOrdinaryDecl model rootPrefix (mkPrivateNameCore moduleName userName) "theorem"
  -- The declarations that completion does not show because of their names. The names have no
  -- meaning for Lean.
  for index in 0...model.scaled (countOf profile.ineligible "internal") do
    let base := publicNames[← randomBelow publicNames.size]!
    let name :=
      if index % 2 == 0 then
        Name.str base s!"_syn_{index}"
      else
        mkPrivateNameCore `SyntheticMathlib.Internal (Name.str base s!"_syn_{index}")
    addAxiom name typeSort
  for index in 0...model.scaled (countOf profile.ineligible "matcher") do
    let base := publicNames[← randomBelow publicNames.size]!
    let name := Name.str base s!"match_{index}"
    addAxiom name typeSort
    modifyEnv (Meta.Match.Extension.addMatcherInfo · name default)
  for _ in 0...model.scaled profile.aliases do
    let target := publicNames[← randomBelow publicNames.size]!
    let p ← allPrefixes.sample
    modifyEnv (addAlias · (Name.str p.name target.getString!) target)

unsafe def main (args : List String) : IO Unit := do
  let [profilePath, output, percent] := args
    | throw <| IO.userError "usage: Generate <profile.json> <output.olean> <percent>"
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile profilePath)
  let profile : Profile ← IO.ofExcept <| fromJson? json
  let valueBinders :=
    sumOf profile.binderInfos - countOf profile.binderHeads "sort"
      - countOf profile.binderInfos "Lean.BinderInfo.instImplicit"
  -- The constants have no binders. Remove them from the weight of the declarations without binders.
  let arities :=
    profile.arities.map fun entry =>
      if entry.key == 0 then {
        entry with
        count := entry.count - countOf profile.kinds "constant"
      }
      else
        entry
  let model : Model := {
    profile
    percent := percent.toNat!
    tokens := {
      common := .ofCounts profile.tokens
      rareWeight := profile.tokenTotal - sumOf profile.tokens
      isRareCompound := true
    }
    components := {
      common := .ofCounts profile.components
      rareWeight := profile.prefixCount - sumOf profile.components
      isRareCompound := false
    }
    tokenCounts := .ofCounts profile.tokenCounts
    arities := .ofCounts arities
    binderClasses := classSampler profile.binderHeads
    theoremConclusions := classSampler profile.theoremConclusions
    -- The types are the declarations with a sort as the conclusion.
    otherConclusions := classSampler (profile.otherConclusions.filter (·.key != "sort"))
    explicitBinders := countOf profile.binderInfos "Lean.BinderInfo.default"
    valueBinders
  }
  -- An import of no modules gives the environment extensions the state that an import gives them.
  enableInitializersExecution
  let env ← importModules #[] {} (loadExts := true)
  let env := env.setMainModule `SyntheticMathlib
  let (_, state) ← (generate model).run { seed := 0x5EED, env }
  writeModule state.env output
