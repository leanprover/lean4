import Verif.VerifiedLcnfImpure.Test.Util.Serialize
import Lean.Compiler.LCNF.Semantics.Builtins

/-!
Executable checker for the typing, signature, and result-layout preconditions in `Sem.ToImpureOk`
(`Decl.ImpureTyped`, `BuiltinSigsAgree`, `nullaryResultLayout`, `resultLayoutsOk`,
`resultLayoutsCtorOk`, `builtinNames`, and `noBorrowedCalls`) on the recorded `toImpure` output.

This checker is unverified and serves as an empirical sanity check on the real compiler's output.
-/

open Lean Compiler LCNF Ser ImpureType

namespace VerifPrecondition.ImpureTyped

abbrev M := Except String
abbrev TCtx := Std.HashMap FVarId Expr

structure Sig where
  params : Std.HashMap Name (Array (Param .impure))
  ret : Std.HashMap Name Expr
  resultLayouts : Std.HashMap Name ResultLayoutInfo := {}

def scalarTy? (ty : Expr) : Option String :=
  if ty == uint8 then some "uint8" else if ty == uint16 then some "uint16"
  else if ty == uint32 then some "uint32" else if ty == uint64 then some "uint64"
  else if ty == usize then some "usize" else if ty == float then some "float"
  else if ty == float32 then some "float32" else none

def knownImpureTy (ty : Expr) : Bool :=
  ty == object || ty == tobject || ty == ImpureType.tagged || ty == void || ty == erased ||
    (scalarTy? ty).isSome

def isIgnoredTy (ty : Expr) : Bool :=
  ty == erased || ty == void

/-- Executable check for `Sem.TyStrictlyCompatible`. -/
def strict (s t : Expr) : Bool :=
  s == t
    || (s == tobject && (t == object || t == ImpureType.tagged || t == void || t == erased))
    || (t == tobject && (s == object || s == ImpureType.tagged || s == void || s == erased))
    || (s == erased && t == void) || (s == void && t == erased)

/-- Executable check for `Sem.TyBoxingCompatible`. -/
def boxing (s t : Expr) : Bool :=
  strict s t || ((scalarTy? s).isSome && strict s.boxed t)
    || ((scalarTy? t).isSome && (s == tobject
      || (s == ImpureType.tagged && t.boxed == ImpureType.tagged)
      || (s == object && t.boxed == object)))

/-- Checks `sig` against `Sem.BuiltinSigsAgree` using `Sem.builtins`. -/
def checkBuiltinSig (sig : Signature .impure) : M Unit := do
  let some b := Sem.builtins.find? (·.names.contains sig.name) | return ()
  unless sig.type == b.ret && sig.params.toList.map (fun p => (p.borrow, p.type)) == b.params do
    throw s!"signature of builtin {sig.name} differs from Sem.builtins"

def get (K : TCtx) (x : FVarId) : M Expr :=
  match K[x]? with
  | some ty => return ty
  | none => throw s!"variable {x.name} is not in scope"

def argFits (K : TCtx) (a : Arg .impure) (ty : Expr) : M Unit := do
  match a with
  | .fvar x =>
    let xty ← get K x
    unless boxing xty ty do throw s!"{x.name} of type {xty} passed at type {ty}"
    if ty == object && !xty.isPossibleRef then throw s!"non-pointer {x.name} passed at type {ty}"
  | _ => unless strict erased ty do throw s!"erased argument passed at type {ty}"

def argsFit (K : TCtx) (ps : Array (Param .impure)) (as : Array (Arg .impure)) : M Unit := do
  unless ps.size == as.size do throw s!"{as.size} arguments for {ps.size} parameters"
  for p in ps, a in as do argFits K a p.type

def argStorable (K : TCtx) (a : Arg .impure) : M Unit := do
  argFits K a tobject
  if let .fvar x := a then
    if (← get K x) == erased then throw s!"{x.name} of type erased is stored"

def refine (K : TCtx) (x : FVarId) (info : CtorInfo) : TCtx :=
  if info.isRef then K.insert x object
  else match K[x]? with
    | some ty => if ty.isPossibleRef then K.insert x ImpureType.tagged else K
    | none => K

def isPossibleRef (K : TCtx) (x : FVarId) : M Unit := do
  unless (← get K x).isPossibleRef do throw s!"{x.name} is not a possible pointer"

def litTy : LitValue → Expr
  | .uint8 _ => uint8 | .uint16 _ => uint16 | .uint32 _ => uint32 | .uint64 _ => uint64
  | .usize _ => usize | .float _ => float | .float32 _ => float32
  | .nat n => if Nat.isPossibleRef n then tobject else ImpureType.tagged
  | .str _ | .byteArray _ => object

def checkLetValue (sig : Sig) (K : TCtx) (ty : Expr) : LetValue .impure → M Unit
  | .lit l => unless ty == litTy l do throw s!"literal at type {ty}"
  | .erased => unless isIgnoredTy ty do throw s!"erased value at type {ty}"
  | .ctor info as => do
    unless as.size == info.size do throw s!"constructor {info.name} with {as.size} arguments"
    as.forM (argStorable K)
    if info.isRef && info.cidx > Sem.maxCtorTag then throw "tag too large"
    if info.size > Sem.maxCtorNumObjs then throw s!"constructor {info.name} with {info.size} object fields"
    unless ty == info.type do throw s!"constructor {info.name} at type {ty}"
  | .oproj i y => do
    unless ty == object || ty == tobject || ty == ImpureType.tagged do
      throw s!"oproj at type {ty}"
    unless i < UInt32.size do throw s!"oproj index {i} >= UInt32.size"
    isPossibleRef K y
  | .uproj i y => do
    unless ty == usize do throw s!"uproj at type {ty}"
    unless i < UInt32.size do throw s!"uproj index {i} >= UInt32.size"
    isPossibleRef K y
  | .sproj n off y => do
    unless (scalarTy? ty).isSome do throw s!"sproj at type {ty}"
    unless n < UInt32.size && off < UInt32.size do
      throw s!"sproj index/offset ({n}, {off}) >= UInt32.size"
    isPossibleRef K y
  | .fap f as => do
    if (Sem.borrowedDerived f).isSome then throw s!"input calls borrowed builtin {f}"
    let some rt := sig.ret[f]? | throw s!"no return type for {f}"
    let some ps := sig.params[f]? | throw s!"no signature for {f}"
    unless boxing rt ty do throw s!"result of {f} of type {rt} at type {ty}"
    argsFit K ps as
  | .pap f as => do
    let some ps := sig.params[f]? | throw s!"no signature for {f}"
    unless as.size < ps.size do throw s!"pap of {f} with {as.size} of {ps.size} arguments"
    as.forM (argStorable K)
    unless ty == object do throw s!"pap at type {ty}"
  | .fvar f as => do
    unless (← get K f).isPossibleRef do throw s!"applied closure {f.name} is not a possible pointer"
    as.forM (argStorable K)
  | _ => throw "unexpected let value"

partial def checkCode (sig : Sig) (retTy : Expr) (JK : Std.HashMap FVarId (Array (Param .impure)))
    (K : TCtx) (E : Option FVarId) : Code .impure → M Unit
  | .let decl k => do
    if K.contains decl.fvarId then throw s!"{decl.fvarId.name} bound twice"
    unless knownImpureTy decl.type do throw s!"unknown type {decl.type}"
    checkLetValue sig K decl.type decl.value
    let E' := if decl.value matches .ctor .. then some decl.fvarId else none
    let boundTy := match decl.value with
      | .fap f .. => sig.ret[f]?.getD decl.type
      | _ => decl.type
    checkCode sig retTy JK (K.insert decl.fvarId boundTy) E' k
  | .jp decl k => do
    if JK.contains decl.fvarId then throw "jp bound twice"
    for p in decl.params do
      if K.contains p.fvarId then throw "param bound twice"
      unless knownImpureTy p.type do throw s!"unknown type {p.type}"
    let ids := decl.params.toList.map (·.fvarId)
    unless ids.eraseDups.length == ids.length do throw "jp parameters not distinct"
    unless knownImpureTy decl.type do throw s!"unknown join point type {decl.type}"
    let Kb := decl.params.foldl (fun K p => K.insert p.fvarId p.type) K
    checkCode sig retTy JK Kb none decl.value
    checkCode sig retTy (JK.insert decl.fvarId decl.params) K none k
  | .jmp j as => do
    let some ps := JK[j]? | throw "jump to unknown jp"
    argsFit K ps as
  | .return x => argFits K (.fvar x) retTy
  | .unreach ty => unless knownImpureTy ty do throw s!"unknown unreach type {ty}"
  | .cases c => do
    unless knownImpureTy c.resultType do throw s!"unknown cases type {c.resultType}"
    let tn := mkConst c.typeName
    unless knownImpureTy tn && !isIgnoredTy tn do throw s!"cases on type {c.typeName}"
    let dty ← get K c.discr
    if isIgnoredTy dty then throw s!"cases on {c.discr.name} of type {dty}"
    unless boxing dty tn do throw s!"cases on {c.discr.name} of type {dty} for type {c.typeName}"
    if (scalarTy? dty).isSome && dty != tn then
      throw s!"cases on scalar {c.discr.name} of type {dty} for type {c.typeName}"
    for alt in c.alts do
      match alt with
      | .ctorAlt info k =>
        if info.isRef && !(tn == object || tn == tobject) then
          throw s!"cases with fields for type {c.typeName}"
        if info.size > Sem.maxCtorNumObjs then
          throw s!"cases ctor {info.name} with {info.size} object fields"
        checkCode sig retTy JK (refine K c.discr info) none k
      | .default k => checkCode sig retTy JK K none k
  | .sset x idx off y ty k => do
    unless E == some x do throw s!"sset on non-fresh {x.name}"
    if y == x then throw s!"sset of {x.name} into itself"
    isPossibleRef K x
    unless (scalarTy? ty).isSome do throw s!"sset at type {ty}"
    let yty ← get K y
    unless boxing yty ty do throw s!"sset of {y.name} of type {yty} at type {ty}"
    unless idx < UInt32.size && off < UInt32.size do
      throw s!"sset index/offset ({idx}, {off}) >= UInt32.size"
    checkCode sig retTy JK K E k
  | .uset x idx y k => do
    unless E == some x do throw s!"uset on non-fresh {x.name}"
    if y == x then throw s!"uset of {x.name} into itself"
    isPossibleRef K x
    let yty ← get K y
    unless boxing yty usize do throw s!"uset of {y.name} of type {yty}"
    unless idx < UInt32.size do throw s!"uset index {idx} >= UInt32.size"
    checkCode sig retTy JK K E k
  | _ => throw "unexpected instruction"

def checkCtorLayout (rls : Std.HashMap Name ResultLayoutInfo) (info : CtorInfo) : M Unit := do
  for (f, rl) in rls.toList do
    if rl.ctors[info.cidx]? == some info.name then
      unless info.size == rl.numObjs && info.usize == 0 && info.ssize == 0 do
        throw s!"ctor {info.name} inconsistent with result layout of {f}"

partial def checkResultLayoutsCtorOk (rls : Std.HashMap Name ResultLayoutInfo) : Code .impure → M Unit
  | .let decl k => do
    if let .ctor info _ := decl.value then checkCtorLayout rls info
    checkResultLayoutsCtorOk rls k
  | .jp decl k => do checkResultLayoutsCtorOk rls decl.value; checkResultLayoutsCtorOk rls k
  | .cases c => c.alts.forM fun
    | .ctorAlt info k => do checkCtorLayout rls info; checkResultLayoutsCtorOk rls k
    | .default k => checkResultLayoutsCtorOk rls k
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. | .setTag (k := k) ..
  | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. | .letValues (k := k) .. =>
    checkResultLayoutsCtorOk rls k
  | _ => return ()

def checkDecl (sig : Sig) (decl : Decl .impure) : M Unit := do
  if Sem.builtinNames.contains decl.name then throw s!"declaration of builtin {decl.name}"
  for p in decl.params do
    unless knownImpureTy p.type do throw s!"unknown parameter type {p.type}"
  unless knownImpureTy decl.type do throw s!"unknown return type {decl.type}"
  if let .code c := decl.value then
    let K := decl.params.foldl (fun K p => K.insert p.fvarId p.type) {}
    checkCode sig decl.type {} K none c
    checkResultLayoutsCtorOk sig.resultLayouts c

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

/-- Checks `ToImpureOk` typing, builtin signatures, and result layouts on all `toImpure` outputs. -/
def check (invocations : Array Json) : IO UInt32 := do
  let mut checked := 0
  let mut failures := 0
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    unless name == `unboxResults do continue
    let decls ← liftDec <| decDecls (← liftDec <| field inv "input")
    let sigs ← liftDec <| (← liftDec <| getArr "sigs" (← liftDec <| field inv "sigs")).mapM decSignature
    let rlsArr ← liftDec <| (← liftDec <| getArr "resultLayouts" (← liftDec <| field inv "resultLayouts")).mapM decResultLayout
    let resultLayouts := rlsArr.foldl (fun m (n, rl) => m.insert n rl) {}
    for sig in sigs do
      if let .error e := checkBuiltinSig sig then
        failures := failures + 1
        IO.eprintln s!"PRECONDITION FAILS (ImpureTyped): {e}"
    let params := sigs.foldl (fun m s => m.insert s.name s.params) {}
    let ret := sigs.foldl (fun m s => m.insert s.name s.type) {}
    let externsArr ← liftDec <| (← liftDec <| getArr "externs" (← liftDec <| field inv "externs")).mapM
      fun j => do decName (← field j "name")
    let externSet : Std.HashSet Name := externsArr.foldl (·.insert ·) {}
    for sig in sigs do
      if sig.params.isEmpty && resultLayouts.contains sig.name then
        failures := failures + 1
        IO.eprintln s!"PRECONDITION FAILS (ImpureTyped): nullary {sig.name} has result layout"
    for (f, rl) in resultLayouts.toList do
      if rl.numObjs == 0 then
        failures := failures + 1
        IO.eprintln s!"PRECONDITION FAILS (ImpureTyped): result layout of {f} has 0 object fields"
      if Sem.builtinNames.contains f then
        failures := failures + 1
        IO.eprintln s!"PRECONDITION FAILS (ImpureTyped): builtin {f} has result layout"
      if f.isStr && f.getString! == "_boxed" then
        failures := failures + 1
        IO.eprintln s!"PRECONDITION FAILS (ImpureTyped): boxed decl {f} has result layout"
      if externSet.contains f then
        failures := failures + 1
        IO.eprintln s!"PRECONDITION FAILS (ImpureTyped): extern {f} has result layout"
      if let some rt := ret[f]? then
        if rt != object then
          failures := failures + 1
          IO.eprintln s!"PRECONDITION FAILS (ImpureTyped): result layout of {f} has non-object return type {rt}"
    let sig : Sig := { params, ret, resultLayouts }
    for decl in decls do
      checked := checked + 1
      if let .error e := checkDecl sig decl then
        failures := failures + 1
        IO.eprintln s!"PRECONDITION FAILS (ImpureTyped) for {decl.name}: {e}"
  IO.println s!"ImpureTyped: {checked} toImpure declarations checked, {failures} fail"
  return if failures == 0 then 0 else 1

end VerifPrecondition.ImpureTyped
