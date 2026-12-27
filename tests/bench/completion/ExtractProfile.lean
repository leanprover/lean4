import Lean

/-!
Extracts the profile of an environment for the `completion` benchmark. The profile contains the
statistics that drive the cost of completion requests: the number and the kinds of the declarations,
the shape of their names, the size of the namespaces and the shape of the types.
`Generate.lean` builds a synthetic environment from a profile.

The test suite does not run this file. An update of the profile can need small changes here,
because the file uses the API of Lean.

To update `mathlib_profile.json`, run this command in a Mathlib checkout:
```
DIR=<lean4>/tests/bench/completion
lake env lean --run $DIR/ExtractProfile.lean Mathlib $DIR/mathlib_profile.json \
  "<description of the Mathlib revision>"
```
-/

open Lean Meta

abbrev Counts := Std.HashMap String Nat

def Counts.add (counts : Counts) (key : String) : Counts :=
  counts.insert key (counts.getD key 0 + 1)

/-- The `limit` most frequent entries, as an array of `[key, count]` arrays. -/
def Counts.topJson (counts : Counts) (limit : Nat) : Json :=
  let entries := counts.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)
  Json.arr <| (entries.extract 0 limit).map fun (key, count) => Json.arr #[key, count]

/-- All entries, the most frequent ones first, as an array of `[key, count]` arrays. -/
def Counts.toJson (counts : Counts) : Json := counts.topJson counts.size

def Counts.total (counts : Counts) : Nat := Id.run do
  let mut total := 0
  for (_, count) in counts do
    total := total + count
  return total

abbrev Histogram := Std.HashMap Nat Nat

def Histogram.add (histogram : Histogram) (key : Nat) : Histogram :=
  histogram.insert key (histogram.getD key 0 + 1)

/-- The entries as an array of `[key, count]` arrays in the order of the keys. -/
def Histogram.toJson (histogram : Histogram) : Json :=
  let entries := histogram.toArray.qsort fun a b => a.1 < b.1
  Json.arr <| entries.map fun (key, count) => Json.arr #[key, count]

partial def exprSize (e : Expr) : Nat :=
  match e with
  | .app f a => exprSize f + exprSize a + 1
  | .lam _ d b _ | .forallE _ d b _ => exprSize d + exprSize b + 1
  | .letE _ t v b _ => exprSize t + exprSize v + exprSize b + 1
  | .mdata _ e | .proj _ _ e => exprSize e + 1
  | _ => 1

def headConst? (e : Expr) : Option Name :=
  match e.consumeMData.getAppFn with
  | .const name _ => some name
  | _ => none

/-- The class of the head of a type. Completion unfolds a head that is a definition. -/
def headClass (env : Environment) (type : Expr) : String :=
  match type.consumeMData.getAppFn with
  | .const name _ =>
    match env.find? name with
    | some (.inductInfo _) => if isClass env name then "class" else "inductive"
    | some (.defnInfo _) => "definition"
    | _ => "constant"
  | .sort _ => "sort"
  | .forallE .. => "pi"
  | _ => "variable"

def arity : Expr → Nat
  | .forallE _ _ body _ => arity body + 1
  | .mdata _ e => arity e
  | _ => 0

def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | .mdata _ e => conclusion e
  | e => e

def hasBinderOf (typeName : Name) : Expr → Bool
  | .forallE _ domain body _ => headConst? domain == some typeName || hasBinderOf typeName body
  | .mdata _ e => hasBinderOf typeName e
  | _ => false

def kindOf (env : Environment) (info : ConstantInfo) : String :=
  if info.isCtor then
    "constructor"
  else if info.isInductive then
    if isClass env info.name then "class" else "inductive"
  else if wasOriginallyTheorem env info.name then
    "theorem"
  else if env.isProjectionFn info.name then
    "projection"
  else if info.type.isForall then
    "function"
  else
    "constant"

def ineligibleReason (env : Environment) (info : ConstantInfo) : String :=
  if isAuxRecursor env info.name then
    "auxRecursor"
  else if isNoConfusion env info.name then
    "noConfusion"
  else if info matches .recInfo .. then
    "recursor"
  else if isMatcherCore env info.name then
    "matcher"
  else
    "internal"

/-- The statistics of the declarations with one name prefix. -/
structure PrefixProfile where
  size : Nat := 0
  dotMethods : Nat := 0
  dotIdMethods : Nat := 0

def PrefixProfile.toJson (env : Environment) (namePrefix : Name) (p : PrefixProfile) : Json :=
  let info? := env.find? namePrefix
  let kind :=
    match info? with
    | some info => if allowCompletion env namePrefix then kindOf env info else "none"
    | none => "none"
  Json.mkObj [
    ("name", if namePrefix.isAnonymous then "" else namePrefix.toString),
    ("size", p.size), ("dotMethods", p.dotMethods), ("dotIdMethods", p.dotIdMethods),
    ("kind", kind), ("arity", (info?.map (arity ·.type)).getD 0),
    ("isProp", (info?.map fun info => (conclusion info.type).isProp).getD false)
  ]

unsafe def main (args : List String) : IO Unit := do
  let [moduleName, output, source] := args
    | throw <| IO.userError "usage: ExtractProfile <module> <output.json> <source description>"
  enableInitializersExecution
  initSearchPath ((← IO.appDir).parent.getD ".")
  let env ← importModules #[{ module := moduleName.toName }] {} (loadExts := true)
  let mut total : Nat := 0
  let mut eligible : Nat := 0
  let mut eligiblePrivate : Nat := 0
  let mut deprecated : Nat := 0
  let mut kinds : Counts := {}
  let mut ineligible : Counts := {}
  let mut tokenCounts : Histogram := {}
  let mut lastLengths : Histogram := {}
  let mut nameLengths : Histogram := {}
  let mut letters : Counts := {}
  let mut tokens : Counts := {}
  let mut components : Counts := {}
  let mut prefixes : Std.HashMap Name PrefixProfile := {}
  let mut arities : Histogram := {}
  let mut typeSizes : Histogram := {}
  let mut binderHeads : Counts := {}
  let mut binderInfos : Counts := {}
  let mut theoremConclusions : Counts := {}
  let mut otherConclusions : Counts := {}
  let mut typeSorts : Counts := {}
  for (name, info) in env.constants.map₁ do
    total := total + 1
    if ! allowCompletion env name then
      ineligible := ineligible.add (ineligibleReason env info)
      continue
    eligible := eligible + 1
    if isPrivateName name then
      -- Completion skips the private declarations of other modules after the name check.
      eligiblePrivate := eligiblePrivate + 1
      continue
    let kind := kindOf env info
    kinds := kinds.add kind
    if kind == "inductive" || kind == "class" then
      -- A theorem needs a proposition as its conclusion.
      typeSorts := typeSorts.add (if (conclusion info.type).isProp then "Prop" else "Type")
    if Linter.isDeprecated env name then
      deprecated := deprecated + 1
    nameLengths := nameLengths.add name.toString.length
    let namePrefix := name.getPrefix
    let mut prefixProfile := prefixes.getD namePrefix {}
    prefixProfile := { prefixProfile with size := prefixProfile.size + 1 }
    if hasBinderOf namePrefix info.type then
      prefixProfile := { prefixProfile with dotMethods := prefixProfile.dotMethods + 1 }
    if headConst? (conclusion info.type) == some namePrefix then
      prefixProfile := { prefixProfile with dotIdMethods := prefixProfile.dotIdMethods + 1 }
    prefixes := prefixes.insert namePrefix prefixProfile
    if let .str _ last := name then
      let parts := (last.splitOn "_").filter (· != "")
      tokenCounts := tokenCounts.add parts.length
      lastLengths := lastLengths.add last.length
      -- The share of the names that a completion request for one letter matches.
      for letter in "abcdefghijklmnopqrstuvwxyz".toList do
        if last.contains letter then
          letters := letters.add letter.toString
      for part in parts do
        tokens := tokens.add part
    arities := arities.add (arity info.type)
    -- Buckets of powers of two.
    typeSizes := typeSizes.add (Nat.log2 (exprSize info.type))
    let mut type := info.type.consumeMData
    while type.isForall do
      binderHeads := binderHeads.add (headClass env type.bindingDomain!)
      binderInfos := binderInfos.add (toString (repr type.bindingInfo!))
      type := type.bindingBody!.consumeMData
    if kind == "theorem" then
      theoremConclusions := theoremConclusions.add (headClass env type)
    else
      otherConclusions := otherConclusions.add (headClass env type)
  let mut prefixDepths : Histogram := {}
  let mut prefixSizes : Histogram := {}
  for (namePrefix, prefixProfile) in prefixes do
    prefixDepths := prefixDepths.add namePrefix.getNumParts
    prefixSizes := prefixSizes.add (Nat.log2 prefixProfile.size)
    if let .str _ component := namePrefix then
      components := components.add component
  let mut pureNamespaces : Nat := 0
  for ns in env.getNamespaces do
    if !(ns.isInternal || env.contains ns) then
      pureNamespaces := pureNamespaces + 1
  let mut aliases : Nat := 0
  for _ in getAliasState env do
    aliases := aliases + 1
  let largestPrefixes :=
    prefixes.toArray.qsort fun a b =>
      a.2.size > b.2.size || (a.2.size == b.2.size && a.1.toString < b.1.toString)
  let json :=
    Json.mkObj [
      ("source", source),
      ("total", total), ("eligible", eligible), ("eligiblePrivate", eligiblePrivate),
      ("deprecated", deprecated), ("aliases", aliases), ("pureNamespaces", pureNamespaces),
      ("kinds", kinds.toJson), ("ineligible", ineligible.toJson),
      ("tokenCounts", tokenCounts.toJson), ("tokenTotal", tokens.total),
      ("lastLengths", lastLengths.toJson), ("nameLengths", nameLengths.toJson),
      ("letters", letters.toJson),
      ("tokens", tokens.topJson 2000),
      ("components", components.topJson 1000),
      ("prefixCount", prefixes.size), ("prefixDepths", prefixDepths.toJson),
      ("prefixSizes", prefixSizes.toJson),
      (
        "prefixes",
        Json.arr <| (largestPrefixes.extract 0 300).map fun entry => entry.2.toJson env entry.1
      ),
      ("arities", arities.toJson), ("typeSizes", typeSizes.toJson),
      ("binderHeads", binderHeads.toJson), ("binderInfos", binderInfos.toJson),
      ("theoremConclusions", theoremConclusions.toJson),
      ("otherConclusions", otherConclusions.toJson), ("typeSorts", typeSorts.toJson)
    ]
  IO.FS.writeFile output (json.pretty 120 ++ "\n")
