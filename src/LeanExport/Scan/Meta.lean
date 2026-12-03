/-
Copyright (c) 2026 Robin Arnez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Arnez
-/
module

prelude
public meta import Init.Data.String.Modify
public meta import Init.Data.ToString.Macro
public meta import Init.Data.String.Search
public meta import Init.Data.List.Sort
public meta import Init.Data.Range.Polymorphic
public meta import Init.Data.Iterators.Consumers.Stream

public meta section

namespace LeanExport.Scan.Meta

/-- All keys we'll ever use -/
def keys : List String := [
  "all", "app", "arg", "axiom", "binderInfo", "body", "bvar", "cidx", "const", "ctor", "ctors",
  "data", "def", "expr", "fn", "forallE", "hints", "i", "idx", "ie", "il", "imax", "in", "induct",
  "inductive", "isRec", "isReflexive", "isUnsafe", "k", "kind", "lam", "letE", "levelParams", "max",
  "mdata", "meta", "name", "natVal", "nfields", "nondep", "num", "numFields", "numIndices",
  "numMinors", "numMotives", "numNested", "numParams", "opaque", "param", "pre", "proj", "quot",
  "recs", "regular", "rhs", "rules", "safety", "sort", "str", "strVal", "struct", "succ", "thm",
  "type", "typeName", "types", "us", "value"
]

open Lean Syntax

def mkKeyIdent (key : String) : Ident := mkIdent <| .mkSimple <| "k" ++ key.capitalize

macro c:docComment "make_key_type " id:ident : command =>
  do
    let keyNames : Array Ident := keys.toArray.map mkKeyIdent
    `(
      $c:docComment
      inductive $id where
        /-- not a key of the format -/
        | $(mkIdent `kUnknown):ident
        $[| $keyNames:ident]*
      deriving DecidableEq
    )

macro c:docComment "make_key_table " id:ident : command =>
  do
    let keyId := mkIdent `Key
    let keyNames : Array Term ←
      keys.toArray.mapM (fun key => `(($(mkStrLit key), .$(mkKeyIdent key):ident)))
    `(
      $c:docComment
      def $id : List (String × $keyId) :=
        [$[$keyNames],*]
    )

macro c:docComment "make_key_at_function " id:ident : command =>
  do
    let unknown ← `(.$(mkIdent `kUnknown))
    let keyLen : Ident ← `(kl)
    let bytes : Ident ← `(b)
    let j : Ident ← `(j)
    let keyId := mkIdent `Key
    let byteAt := mkIdent `byteAt
    let rec makeValIteChain : (vals : List String) → MacroM Term
      | [] => `($unknown)
      | head :: tail => do
        if head.utf8ByteSize = 1 then
          return ← `(.$(mkKeyIdent head))
        let fn := mkIdent <| .mkSimple s!"lit{head.utf8ByteSize - 1}"
        let args : Array Term := #[bytes, j] ++ (head.toUTF8.data.drop 1).map (mkNatLit ·.toNat)
        let thenBranch ← `(.$(mkKeyIdent head))
        let elseBranch ← makeValIteChain tail
        `(if $fn $args* then $thenBranch else $elseBranch)
    let rec makeLenIteChain (ourKeys : List String) : (lens : List Nat) → MacroM Term
      | [] => `($unknown)
      | head :: tail => do
        let keysWithLen := ourKeys.filter (·.utf8ByteSize == head)
        let thenBranch ← makeValIteChain keysWithLen
        let elseBranch ← makeLenIteChain ourKeys tail
        `(if $keyLen = $(mkNatLit head) then $thenBranch else $elseBranch)
    let rec makeBranch (c : Char) : MacroM Term := do
      let ourKeys := keys.filter (·.front == c)
      let lengths :=
        ourKeys.map (·.utf8ByteSize)
          |>.eraseDups
          |>.mergeSort fun a b =>
            ourKeys.countP (·.utf8ByteSize == a) > ourKeys.countP (·.utf8ByteSize == b)
      makeLenIteChain ourKeys lengths
    let chars := keys.map (·.front) |>.eraseDups
    let mut lhss : Array Term := #[]
    let mut rhss : Array Term := #[]
    for char in chars do
      lhss := lhss.push (mkNatLit char.toNat)
      rhss := rhss.push <| ← makeBranch char
    lhss := lhss.push (← `(_))
    rhss := rhss.push unknown
    `(
      $c:docComment
      def $id ($bytes : @& ByteArray) (i : USize) ($keyLen : USize) : $keyId :=
        let $j := i + 1 + 1
        match $byteAt:ident $bytes (i + 1) with
        $[| $lhss:term => $rhss]*
    )

syntax jsonEntry := str ": " ident ": " term (" := " term)? (" # " ident)?

syntax jsonDef := "{" jsonEntry,* "}"

/--
Declares a json parser using a recursive loop that keeps track of the already parsed keys in a
bitset and their values as function arguments.
-/
macro c:(docComment)? "declare_json_parser " id:ident " : " ty:term "| " d:jsonDef " => " alt:term
    : command =>
  do
    let loopId := mkIdent (id.getId.appendAfter "Loop")
    -- variable names
    let bytes : Ident ← `(b)
    let idx : Ident ← `(i)
    let h : Ident ← `(h)
    let hj : Ident ← `(hj)
    let valuePos : Ident ← `(v)
    let wantMember : Ident ← `(wantMember)
    let seen : Ident ← `(seen)
    -- other functions that are not available here yet
    let resType := mkIdent `ScanRes
    let byteAt := mkIdent `byteAt
    let keyEnd := mkIdent `keyEnd
    let valueAt := mkIdent `valueAt
    let keyOfMember := mkIdent `keyOfMember
    let numEnd := mkIdent `numEnd
    let readNatAt := mkIdent `readNatAt
    let usizeInBounds := mkIdent `usizeInBounds
    let usizeStep := mkIdent `usizeStep
    let skipValue := mkIdent `skipValue
    let isWs := mkIdent `isWs
    -- errors
    let errorBranch (err : Name) : MacroM Term :=
      `(.$(mkIdent `err) ⟨$(idx).toNat, .$(mkIdent err)⟩)
    let errComma ← errorBranch `expectedComma
    let errObject ← errorBranch `expectedObject
    let errKey ← errorBranch `expectedKey
    let errColon ← errorBranch `expectedColon
    let errDup ← errorBranch `duplicateKey
    let errNoProgress ← errorBranch `noProgress
    let errMissing ← errorBranch `missingKey
    let errNat ← errorBranch `expectedNat
    -- compute binder information
    let mut binderNames : Array Ident := #[bytes, idx, wantMember, seen]
    let mut binderTypes : Array Term := #[← `(@& ByteArray), ← `(USize), ← `(Bool), ← `(UInt32)]
    let mut jsonBinders : Array Ident := #[]
    let mut lhss : Array Term := #[]
    let mut rhss : Array Term := #[]
    let mut dflts : Array Term := #[]
    let `(jsonDef| { $entries,* }) := d
      | Macro.throwUnsupported
    let mut mandatory := 0
    for entry in entries.getElems, i in 0...* do
      let `(jsonEntry| $_key:str : $id:ident : $ty:term $[:= $dflt:term]? $[ # $_parser:ident]?) :=
          entry
        | Macro.throwUnsupported
      if let `(Unit) := ty then
        continue
      jsonBinders := jsonBinders.push id
      binderNames := binderNames.push id
      binderTypes := binderTypes.push ty
      dflts := dflts.push (← dflt.getDM `(default))
      if dflt.isNone then
        mandatory := mandatory ||| 1 <<< i
    -- create branches
    let recWith (b i want seen : Term) (change? : Option (Nat × Term) := none) : MacroM Term := do
      let mut binderArgs : Array Term := jsonBinders.map (·)
      if let some (i, t) := change? then
        binderArgs := binderArgs.set! i t
      let args := #[b, i, want, seen] ++ binderArgs
      `($loopId $args*)
    let mut binderIdx := 0
    for entry in entries.getElems, i in 0...* do
      let `(jsonEntry| $key:str : $_id:ident : $ty:term $[:= $_dflt:term]? $[ # $parser?:ident]?) := entry
        | Macro.throwUnsupported
      unless keys.contains key.getString do
        Macro.throwErrorAt key "Unknown key"
      lhss := lhss.push (← `(.$(mkKeyIdent key.getString)))
      let mask := mkNatLit (1 <<< i)
      let endPos := mkIdent `e
      let rhsContinue (arg : Term) : MacroM Term := do
        let recCall ← recWith bytes endPos (← `(false))
          (← `($seen ||| $mask)) (some (binderIdx, arg))
        `(if $hj:ident : $idx < $endPos then $recCall else $errNoProgress)
      let mut rhs : Term := ⟨.missing⟩
      let mut parser? := parser?
      if parser?.isNone then
        if let `(String) := ty then
          parser? := some <| mkIdent `scanString
        if let `(Bool) := ty then
          parser? := some <| mkIdent `scanBool
      if let some parser := parser? then
        let arg := mkIdent `x
        let cont ← rhsContinue arg
        rhs ←
          `(match $parser:ident $bytes $valuePos with
            | .err err => .err err
            | .ok $arg $endPos => $cont)
      else
        match ty with
        | `(Nat) =>
          let cont ← rhsContinue (← `($readNatAt $bytes $valuePos $endPos))
          rhs ←
            `(
                let $endPos := $numEnd $bytes $valuePos
                if $endPos = $valuePos then $errNat
                else $cont
              )
        | `(Unit) =>
          let recCall ← recWith bytes endPos (← `(false)) (← `($seen ||| $mask))
          rhs ←
            `(
                let $endPos := $skipValue $bytes $valuePos
                if $endPos = $valuePos then $errObject
                else if $hj:ident : $idx < $endPos then $recCall
                else $errNoProgress
              )
        | _ => Macro.throwErrorAt ty "Unsupported type"
      rhs ← `(if $seen &&& $mask ≠ 0 then $errDup else $rhs)
      rhss := rhss.push rhs
      unless ty matches `(Unit) do
        binderIdx := binderIdx + 1
    lhss := lhss.push (← `(_))
    rhss := rhss.push errKey
    -- create loop declaration
    let maxMask := mkNatLit mandatory
    let wsRec ← recWith bytes (← `($idx + 1)) wantMember seen
    let commaRec ← recWith bytes (← `($idx + 1)) (← `(true)) seen
    let loopDef ←
      `(
        def $loopId:ident $[($binderNames : $binderTypes)]* : $resType $ty :=
          if $h:ident : $idx < $(bytes).usize then
            let c := $(bytes).uget $idx ($usizeInBounds $bytes $idx $h)
            if $isWs c then
              $wsRec
            else if c = $(mkNatLit '}'.toNat) then
              if $wantMember && $seen != 0 then $errKey
              else if ($seen &&& $maxMask) != $maxMask then $errMissing
              else .ok $alt:term ($idx + 1)
            else if c = $(mkNatLit ','.toNat) then
              if $wantMember then $errKey
              else $commaRec
            else if c = $(mkNatLit '"'.toNat) then
              if !$wantMember then $errComma
              else
                let ke := $keyEnd $bytes ($idx + 1)
                let $valuePos := $valueAt $bytes $idx ke
                if ke == 0 then $errKey
                else if $valuePos == $idx then $errColon
                else
                  match $keyOfMember:ident $bytes $idx ke with
                  $[| $lhss:term => $rhss:term]*
            else
              $errComma
          else
            $errComma
        termination_by $(bytes).size - $(idx).toNat
        decreasing_by
          all_goals
            first
              | (have := $usizeInBounds $bytes $idx $h; have := $usizeStep $bytes $idx $h; omega)
              | exact Nat.sub_lt_sub_left ($usizeInBounds $bytes $idx $h) (USize.lt_iff_toNat_lt.mp $hj)
        )
    -- create real declaration
    let callArgs : Array Term := #[(bytes : Term), ← `($idx + 1), ← `(true), ← `(0)] ++ dflts
    let realDef ←
      `(
        $[$c:docComment]?
        def $id ($bytes : @& ByteArray) ($idx : USize) : $resType $ty :=
          if $byteAt $bytes $idx = $(mkNatLit '{'.toNat) then
            $loopId $callArgs*
          else
            $errObject
        )
    `($loopDef:command $realDef:command)

end LeanExport.Scan.Meta
