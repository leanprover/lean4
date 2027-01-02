/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

public import Verif.VerifiedLcnfImpure.Base.CompilerM
public import Verif.VerifiedLcnfImpure.Base.PassManager
public import Verif.VerifiedLcnfImpure.Base.PhaseExt
public import Verif.VerifiedLcnfImpure.Base.Termination
public import Lean.Compiler.LCNF.Types
import all Lean.Compiler.LCNF.Basic

/-!
This pass inserts explicit reference counting instructions. It assumes the input does not yet
contain `inc`, `dec` instructions or any lower level operations related to them. Like the other RC
related passes, it is based on the "Immutable Beans Counting" paper with a few extensions.

The pass traverses the program and performs a liveness analysis, inserting decrements at the first
position where values need not be alive anymore. Furthermore, it inserts increments whenever values
are used in an "owned" fashion (e.g. passed as an owned parameter) and continue being used later on.
Finally, it has support for borrowed parameters, i.e. parameters where we know ahead of time that we
are not allowed to free them. For these kinds of parameters it avoids performing the majority of
reference counting. In addition the pass has supported for "derived borrows", i.e. it treats values
that are projected from borrowed values as borrowed themselves. We can do this as we know the
borrowed value is not going to be mutated and will thus keep its projectee alive.
-/

namespace Lean.Compiler.LCNF

open ImpureType

/--
Collect the targets of all `reset` instructions in `code`. A `reset` target must be owned, so it is
never treated as derived from its parents.
-/
def collectResetTargets (code : Code .impure) : FVarIdHashSet :=
  go code {}
where
  go (code : Code .impure) (s : FVarIdHashSet) : FVarIdHashSet :=
    match code with
    | .let decl k =>
      let s := if let .reset _ target := decl.value then s.insert target else s
      go k s
    | .jp decl k => go k (go decl.value s)
    | .cases cases => cases.alts.foldl (init := s) fun s alt => go alt.getCode s
    | .letValues (k := k) .. | .sset (k := k) .. | .uset (k := k) .. => go k s
    | .returnValues .. | .return .. | .jmp .. | .unreach .. => s
    | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => unreachable!
  termination_by sizeOf code

structure VarInfo where
  isPossibleRef : Bool
  isDefiniteRef : Bool
  persistent : Bool
  idx : Nat
  ctorInfo : Option CtorInfo
  deriving Inhabited

abbrev VarMap := FVarIdMap VarInfo

/--
The results of the liveness analysis.
-/
structure LiveVars where
  /--
  The set of variables that are live *and* can potentially be killed.
  -/
  vars : Std.HashSet FVarId := {}
  /--
  The set of variables that may be strictly contained within the lifetime of their parents.
  That is, as long as after the current program point there exists an execution path where the
  parent of a value occurs in a later instruction than the last occurrence of the child it is
  considered borrowed.

  As long as they are only used in a borrowed fashion (e.g. passed as borrowed arguments)
  there is no need to `inc` these.
  -/
  borrows : Std.HashSet FVarId := {}
  deriving Inhabited

@[inline]
def LiveVars.union (liveVars1 liveVars2 : LiveVars) : LiveVars :=
  let vars := liveVars1.vars.union liveVars2.vars
  let borrows := liveVars1.borrows.union liveVars2.borrows
  { vars, borrows }

@[inline]
def LiveVars.erase (liveVars : LiveVars) (fvarId : FVarId) : LiveVars :=
  let vars := liveVars.vars.erase fvarId
  let borrows := liveVars.borrows.erase fvarId
  { vars, borrows }

@[inline]
def LiveVars.insertBorrow (liveVars : LiveVars) (fvarId : FVarId) : LiveVars :=
  { liveVars with borrows := liveVars.borrows.insert fvarId }

@[inline]
def LiveVars.insertLive (liveVars : LiveVars) (fvarId : FVarId) : LiveVars :=
  { liveVars with vars := liveVars.vars.insert fvarId }

abbrev JPLiveVarMap := FVarIdMap LiveVars

/--
Contains information about values derived through various forms of projection from other values.
-/
structure DerivedValInfo where
  /--
  The set of variables this value may derive from. This is always set except for parameters as they
  have no value to be derived from.
  -/
  parents : Array FVarId
  /--
  The variables in scope that were derived from this value.
  -/
  children : List FVarId := []
  deriving Inhabited

abbrev DerivedValMap := Std.TreeMap FVarId DerivedValInfo (Name.quickCmp ·.name ·.name)

structure Context where
  /--
  The targets of all `reset` instructions in the current declaration. We need to keep track of them
  as we require an accurate reference count for these values and they may thus never be marked as a
  derived borrow.
  -/
  resetTargets : FVarIdHashSet
  /--
  The values in scope that are unconditionally borrowed and potentially objects.
  This currently includes:
  - borrowed parameters
  - variables that are initialized from constants
  -/
  unconditionalBorrows : List FVarId := []
  /--
  The derived value tree, restricted to the values in scope. We say that a value is derived from
  another one if it was created via projection or array read access. Note that a value may have
  multiple parents as for example `Array.get!` may derive the value from either the `Inhabited`
  instance or the `Array` itself.
  -/
  derivedValMap : DerivedValMap := {}
  /--
  Information about the variables currently in scope.
  -/
  varMap : VarMap := {}
  /--
  Information about the variables in all join points that are currently in scope.
  -/
  jpLiveVarMap : JPLiveVarMap := {}
  /--
  An index that we count up as we encounter new variables. This is used to order them in a
  reproducible fashion when required. The default ordering does not work as our variables are
  `FVarId` based.
  -/
  idx : Nat := 0

structure State where
  /--
  Contains the result of the liveness dataflow analysis. This is a backward analysis so `liveVars`
  always contains the variables that are still going to be live *after* the current program point.
  -/
  liveVars : LiveVars := {}

abbrev RcM := ReaderT Context <| StateT State CompilerM

@[inline]
def getVarInfo (fvarId : FVarId) : RcM VarInfo := return (← read).varMap.get! fvarId

@[inline]
def getJpLiveVars (fvarId : FVarId) : RcM LiveVars := return (← read).jpLiveVarMap.get! fvarId

@[inline]
def isLive (fvarId : FVarId) : RcM Bool := return (← get).liveVars.vars.contains fvarId

@[inline]
def isBorrowed (fvarId : FVarId) : RcM Bool := return (← get).liveVars.borrows.contains fvarId

@[inline]
def modifyLive (f : LiveVars → LiveVars) : RcM Unit :=
  modify fun s => { s with liveVars := f s.liveVars }

def Context.addDerivedValue (ctx : Context) (parents : Array FVarId) (child : FVarId) : Context :=
  let derivedValMap := ctx.derivedValMap.insert child { parents }
  let derivedValMap :=
    if ctx.resetTargets.contains child then
      derivedValMap
    else
      parents.foldl (init := derivedValMap) fun derivedValMap parent =>
        derivedValMap.modify parent fun info => { info with children := child :: info.children }
  { ctx with derivedValMap }

def Context.addUnconditionalBorrow (ctx : Context) (fvarId : FVarId) : Context :=
  { ctx with unconditionalBorrows := fvarId :: ctx.unconditionalBorrows }

def Context.addDerivedLetValue (ctx : Context) (parents : Array FVarId) (decl : LetDecl .impure) :
    Context :=
  if !decl.type.isPossibleRef then
    ctx
  else
    let parents := parents.filter fun parent => (ctx.varMap.get? parent).any (·.isPossibleRef)
    ctx.addDerivedValue parents decl.fvarId

def Context.addDerivedLetDecl (ctx : Context) (decl : LetDecl .impure) : Context :=
  match decl.value with
  | .oproj _ parent =>
    ctx.addDerivedLetValue #[parent] decl
  -- Keep in sync with PropagateBorrow, InferBorrow
  | .fap ``Array.getInternal args =>
    if let .fvar parent := args[1]! then ctx.addDerivedLetValue #[parent] decl else ctx
  | .fap ``Array.get!Internal args =>
    /-
    Because execution may continue after a panic, the value resulting from a get!InternalBorrowed
    may be derived from either the `Inhabited` instance or the `Array` argument.
    -/
    let parents := #[args[1]!, args[2]!].filterMap fun
      | .fvar parent => some parent
      | .erased => none
    ctx.addDerivedLetValue parents decl
  | .fap ``Array.uget args =>
    if let .fvar parent := args[1]! then ctx.addDerivedLetValue #[parent] decl else ctx
  | .fap _ #[] =>
    ctx.addDerivedLetValue #[] decl |>.addUnconditionalBorrow decl.fvarId
  | .fap .. | .ctor .. | .reuse ..  =>
    ctx.addDerivedLetValue #[] decl
  | _ => ctx

@[inline]
def withParams (ps : Array (Param .impure)) (x : RcM α) : RcM α := do
  let update := fun ctx =>
    ps.foldl (init := ctx) fun ctx p =>
      let varMap := ctx.varMap.insert p.fvarId {
        isPossibleRef := p.type.isPossibleRef
        isDefiniteRef := p.type.isDefiniteRef
        persistent := false
        idx := ctx.idx,
        ctorInfo := none,
      }
      let ctx := { ctx with idx := ctx.idx + 1, varMap }
      let ctx := ctx.addDerivedValue #[] p.fvarId
      if p.borrow && p.type.isPossibleRef then ctx.addUnconditionalBorrow p.fvarId else ctx
  withReader update x

@[inline]
def withLetDecl (decl : LetDecl .impure) (x : RcM α) : RcM α := do
  let ctorInfo :=
    match decl.value with
    | .ctor ctorInfo .. => some ctorInfo
    | _ => none
  let update := fun ctx =>
    let varInfo := {
      isPossibleRef := decl.type.isPossibleRef
      isDefiniteRef := decl.type.isDefiniteRef
      persistent := decl.value.isPersistent
      idx := ctx.idx,
      ctorInfo := ctorInfo
    }
    let ctx := { ctx with varMap := ctx.varMap.insert decl.fvarId varInfo, idx := ctx.idx + 1 }
    ctx.addDerivedLetDecl decl
  withReader update do
    x

@[inline]
def withCtorAlt (discr : FVarId) (c : CtorInfo) (x : RcM α) : RcM α := do
  withReader
    (fun ctx =>
      { ctx with
        varMap :=
          match ctx.varMap.get? discr with
          | some info =>
            let isPossibleRef := c.isRef
            let isDefiniteRef := c.isRef
            ctx.varMap.insert discr
              { info with isPossibleRef, isDefiniteRef, idx := ctx.idx + 1, ctorInfo := some c }
          | none => ctx.varMap
        idx := ctx.idx + 1
      }) do x

/--
Reset the currently collected liveVars, run `x`, return the liveVars it collected and recover the
original set.
-/
@[inline]
def withCollectLiveVars (x : RcM α) : RcM (α × LiveVars) := do
  let currentLiveVars := (← get).liveVars
  modifyLive fun _ => {}
  let ret ← x
  let collected := (← get).liveVars
  modifyLive fun _ => currentLiveVars
  return (ret, collected)

/--
Traverse the transitive closure of values derived from `fvarId` and add them to `liveVars.borrows` if:
- they pass `shouldAdd`.
- all their parents are accessible
-/
@[specialize]
def addDescendants (fvarId : FVarId) (derivedValMap : DerivedValMap) (liveVars : LiveVars)
    (shouldAdd : FVarId → Bool := fun _ => true) (fuel : Nat := derivedValMap.size) : LiveVars :=
  match fuel with
  | 0 => liveVars
  | fuel + 1 =>
  if let some info := derivedValMap.get? fvarId then
    info.children.foldl (init := liveVars) fun liveVars child =>
      let cinfo := derivedValMap.get! child
      let parentsOk := cinfo.parents.all fun fvarId => (liveVars.vars.contains fvarId || liveVars.borrows.contains fvarId)
      let liveVars := if parentsOk && shouldAdd child then liveVars.insertBorrow child else liveVars
      addDescendants child derivedValMap liveVars shouldAdd fuel
  else
    liveVars

structure UseState where
  /--
  This is usually small so let's keep it as an array.
  -/
  used : Array FVarId := {}

abbrev UseM := StateT UseState RcM

/--
It is important that all variables used in an instruction are collected together so they can only be
collected inside of a `UseM` invocation.

Atomicity is required as whether a variable may start to become `borrowed` is dependent on
whether its parent dies *strictly* after it (i.e. not before and in particular not at the same
instruction).
-/
@[specialize]
def withCollectUsedVars (x : UseM α) : RcM α := do
  let (ret, s) ← StateT.run x {}
  let mut lastUses := #[]
  for fvarId in s.used do
    if !(← isLive fvarId) then
      modifyLive fun liveVars => { liveVars with vars := liveVars.vars.insert fvarId }
      lastUses := lastUses.push fvarId

  let derivedValMap := (← read).derivedValMap
  for lastUse in lastUses do
    modifyLive fun liveVars =>
      addDescendants lastUse derivedValMap liveVars fun y =>
        !liveVars.vars.contains y
  return ret

@[inline]
def useVar (fvarId : FVarId) : UseM Unit := do
  modify fun s => { s with used := s.used.push fvarId }

def useArgs (args : Array (Arg .impure)) : UseM Unit := do
  args.forM fun arg =>
    match arg with
    | .fvar fvarId => useVar fvarId
    | .erased => return ()

/--
This function marks all variables that die together
-/
def useLetValue (value : LetValue .impure) : RcM Unit := withCollectUsedVars do
  match value with
  | .oproj (var := fvarId) .. | .uproj (var := fvarId) .. | .sproj (var := fvarId) ..
  | .box (fvarId := fvarId) .. | .unbox (fvarId := fvarId) .. | .reset (var := fvarId) .. =>
    useVar fvarId
  | .ctor (args := args) .. | .fap (args := args) .. | .pap (args := args) .. =>
    useArgs args
  | .fvar fvarId args .. | .reuse (var := fvarId) (args := args) .. =>
    useVar fvarId
    useArgs args
  | .lit .. | .erased => return ()
  | .isShared .. => unreachable!

@[inline]
def bindVar (fvarId : FVarId) : RcM Unit :=
  modifyLive (·.erase fvarId)

/--
Based on the derived values tree and `liveVars`, determine all derived borrows that are active at
this program point and insert them into `liveVars`.
-/
def addBorrows (liveVars : LiveVars) : RcM LiveVars := do
  let ctx ← read
  let shouldAdd := fun y => !liveVars.vars.contains y
  let borrowedValues := ctx.unconditionalBorrows.foldl (init := liveVars) fun liveVars x =>
    addDescendants x ctx.derivedValMap (liveVars.insertBorrow x) shouldAdd
  let liveVars := liveVars.vars.fold (init := borrowedValues) fun acc x =>
    addDescendants x ctx.derivedValMap acc shouldAdd
  return liveVars.borrows.fold (init := liveVars) fun acc x =>
    addDescendants x ctx.derivedValMap acc shouldAdd

@[inline]
def setRetLiveVars : RcM Unit := do
  -- At the end of a function no values are live and all borrows derived from parameters will still
  -- be around.
  let liveVars ← addBorrows {}
  modifyLive (fun _ => liveVars)

@[inline]
def addInc (fvarId : FVarId) (k : Code .impure) (n : Nat := 1) : RcM (Code .impure) := do
  if n == 0 then
    return k
  else
    let info ← getVarInfo fvarId
    return .inc fvarId n (!info.isDefiniteRef) info.persistent k

def addDec (fvarId : FVarId) (k : Code .impure) : RcM (Code .impure) := do
  let info ← getVarInfo fvarId
  match info.ctorInfo with
  | some ctorInfo =>
    if ctorInfo.isRef then
      return .dec fvarId 1 false info.persistent (some ctorInfo.size) k
    else
      return k
  | none =>
    return .dec fvarId 1 (!info.isDefiniteRef) info.persistent none k

/--
Insert the alternative specific prolog for the alternative contained in `k`. `altLiveVars` is the
set of live variables in `k` and the state at this point contains the set of live variables for the
entire `cases`.
-/
def addPrologForAlt (altLiveVars : LiveVars) (k : Code .impure) : RcM (Code .impure) := do
  /-
  These are derived values who are no longer kept alive by a (potentially transitive) parent value
  in this alternative and must thus be incremented. It is crucial that these increments happen
  before the decrements as the decrements might contain an operation that frees a parent.
  -/
  let mut incs := #[]
  -- The set of variables that need no longer be live in this cases arm but might be live in others
  let mut decs := #[]
  for fvarId in (← get).liveVars.vars do
    let info ← getVarInfo fvarId
    if !altLiveVars.vars.contains fvarId then
      if info.isPossibleRef && !(← isBorrowed fvarId) then
        decs := decs.push (fvarId, info.idx)
    else if (← isBorrowed fvarId) && !altLiveVars.borrows.contains fvarId then
      incs := incs.push (fvarId, info.idx)

  -- We sort them by their consistent index as to avoid noise in generated C code by changing
  -- `FVarId`s
  decs := decs.qsort (fun (_, i₁) (_, i₂) => i₁ < i₂)
  let k ← decs.foldlM (init := k) fun k (v, _) => addDec v k
  incs := incs.qsort (fun (_, i₁) (_, i₂) => i₁ < i₂)
  let k ← incs.foldlM (init := k) fun k (v, _) => addInc v k
  return k

/-- `isFirstOcc args i = true` if `args[i]` is the first occurrence of `args[i]` in `args` -/
def isFirstOcc (args : Array (Arg .impure)) (i : Nat) : Bool :=
  let x := args[i]!
  i.all fun j _ => args[j]! != x

def isBorrowParamAux (arg : FVarId) (args : Array (Arg .impure)) (consumeParamPred : Nat → Bool) :
    Bool :=
  args.size.any fun i _ =>
    let arg' := args[i]
    match arg' with
    | .erased => false
    | .fvar arg' => arg == arg' && !consumeParamPred i

/--
Return true if `arg` also occurs in `args` in a position that is not consumed when they are passed
to `ps`. That is, it is also passed as a borrow reference.
-/
def isBorrowParam (arg : FVarId) (args : Array (Arg .impure)) (ps : Array (Param .impure)) : Bool :=
  isBorrowParamAux arg args fun i => !ps[i]!.borrow

/--
Return `n`, the number of times `arg` is consumed.
- `args` is a sequence of instruction parameters where we search for `arg`.
- `consumeParamPred i = true` if parameter `i` is consumed.
-/
def getNumConsumptions (arg : FVarId) (args : Array (Arg .impure)) (consumeParamPred : Nat → Bool) :
    Nat := Id.run do
  let mut num := 0
  for h : i in 0...args.size do
    let arg' := args[i]
    if let .fvar arg' := arg' then
      if arg == arg' && consumeParamPred i then
        num := num + 1
  return num

def addIncBeforeAux (args : Array (Arg .impure)) (consumeParamPred : Nat → Bool)
    (k : Code .impure) : RcM (Code .impure) := do
  let mut k := k
  for h : i in 0...args.size do
    let arg := args[i]
    if let .fvar fvarId := arg then
      let info ← getVarInfo fvarId
      if !info.isPossibleRef || !isFirstOcc args i then
        continue
      let numConsumptions := getNumConsumptions fvarId args consumeParamPred
      /-
      If both of the following conditions are false we know that `fvarId` has one ownership token we
      can spend here, minted at its creation site:
      - if it is used later that token is reserved for its last use and we can't use it here
      - if it is borrowed we never made its initial token at the creation site
        (e.g. no inc after oproj)

      There is one additional situation to consider even when we have the token available.
      If it is passed as both owned and borrowed, inside of the callee the owned part
      may be dropped earlier than the borrowed part which would invalidate the borrowed part.
      Thus, we need to create a fresh token at the call site. `addDecAfterFullApp` takes care
      of dropping the leftover token if necessary.
      -/
      let numIncs ←
        if (← isLive fvarId)
            || (← isBorrowed fvarId)
            || (numConsumptions > 0 && isBorrowParamAux fvarId args consumeParamPred) then
          pure (numConsumptions)
        else
          pure (numConsumptions - 1)
      k ← addInc fvarId k numIncs
  return k

/--
Insert the required increments for the variables used in `args` before passing them to a fully
applied function with parameter set `ps`. This function also handles edge cases like passing the
same value twice (potentially with different borrowing modes) etc.
-/
def addIncBefore (args : Array (Arg .impure)) (ps : Array (Param .impure)) (k : Code .impure) :
    RcM (Code .impure) :=
  addIncBeforeAux args (fun i => !ps[i]!.borrow) k

/--
Like `addIncBefore` but simply assumes all arguments will be consumed.
-/
def addIncBeforeConsumeAll (args : Array (Arg .impure)) (k : Code .impure) :
    RcM (Code .impure) := do
  addIncBeforeAux args (fun _ => true) k

/--
Insert the decrement operations we are allowed to perform after a full applications of `args`
into a function with parameter set `ps`.
-/
def addDecAfterFullApp (args : Array (Arg .impure)) (ps : Array (Param .impure)) (k : Code .impure) :
    RcM (Code .impure) := do
  let mut k := k
  for h : i in 0...args.size do
    match args[i] with
    | .erased => pure ()
    | .fvar fvarId =>
      /-
      If an argument is passed to at least one borrowed parameter at its last use site, drop its
      remaining token. See `addIncBeforeAux` for the mixed borrow/owned case.
      -/
      let info ← getVarInfo fvarId
      if info.isPossibleRef
          && isFirstOcc args i
          && isBorrowParam fvarId args ps
          && !(← isLive fvarId)
          && !(← isBorrowed fvarId) then
        k ← addDec fvarId k
  return k

/--
Add `dec` for `fvarId` if `fvarId` is a reference, not alive in `k` and not borrowed.
-/
def addDecIfNeeded (fvarId : FVarId) (k : Code .impure) : RcM (Code .impure) := do
  let info ← getVarInfo fvarId
  if info.isPossibleRef && !(← isBorrowed fvarId) && !(← isLive fvarId) then
    addDec fvarId k
  else
    return k

/--
Add `dec` instructions for parameters that are references, are not alive in `k`, and are not borrow.
That is, we must make sure these parameters are consumed.
-/
def addDecForDeadParams (ps : Array (Param .impure)) (k : Code .impure) : RcM (Code .impure) :=
  ps.foldlM (init := k) fun k p => do
    let k ← addDecIfNeeded p.fvarId k
    bindVar p.fvarId
    return k

def LetDecl.explicitRc (code : Code .impure) (decl : LetDecl .impure) (k : Code .impure) :
    RcM (Code .impure) := do
  /-
  `decl.fvarId` can be unused in `k` so we might have to drop it. Note that we do not remove the let
  because we are in the impure phase of the compiler so `decl.value` can have side effects that we
  don't want to loose.
  -/
  let k ← addDecIfNeeded decl.fvarId k
  let k ←
    match decl.value with
    | .ctor (args := args) .. | .reuse (args := args) .. | .pap (args := args) .. =>
      addIncBeforeConsumeAll args (code.updateLet! decl k)
    | .oproj (var := fvarId) .. =>
      let k ← addDecIfNeeded fvarId k
      let k ← if !decl.type.isPossibleRef || (← isBorrowed decl.fvarId) then pure k else addInc decl.fvarId k
      pure <| code.updateLet! decl k
    | .uproj (var := fvarId) .. | .sproj (var := fvarId) .. | .unbox (fvarId := fvarId) .. =>
      let k ← addDecIfNeeded fvarId k
      pure <| code.updateLet! decl k
    | .fap f args =>
      let ps := (← getImpureSignature? f).get!.params
      let k ← addDecAfterFullApp args ps k
      let value ←
        if f == ``Array.getInternal && (← isBorrowed decl.fvarId) then
          pure <| .fap ``Array.getInternalBorrowed args
        else if f == ``Array.get!Internal && (← isBorrowed decl.fvarId) then
          pure <| .fap ``Array.get!InternalBorrowed args
        else if f == ``Array.uget && (← isBorrowed decl.fvarId) then
          pure <| .fap ``Array.ugetBorrowed args
        else
          pure <| decl.value
      let decl ← decl.updateValue value
      let k := code.updateLet! decl k
      addIncBefore args ps k
    | .fvar fvarId args =>
      let allArgs := args.push <| .fvar fvarId
      addIncBeforeConsumeAll allArgs (code.updateLet! decl k)
    | .lit .. | .box .. | .reset .. | .erased .. =>
      pure <| code.updateLet! decl k
    | .isShared .. => unreachable!
  useLetValue decl.value
  bindVar decl.fvarId
  return k

/--
When every branch jumps with a projection of the same parent, analyze the join
parameter as another projection of that parent. The join may borrow it only
if the backward liveness analysis still sees that borrow at entry.
-/
def Context.addJoinParent (ctx : Context) (decl : FunDecl .impure) (k : Code .impure) :
    Context := Id.run do
  let #[p] := decl.params | return ctx
  if p.borrow || !p.type.isPossibleRef || ctx.resetTargets.contains p.fvarId then return ctx
  let .cases c := k | return ctx
  let mut parent? := none
  for alt in c.alts do
    let .let d (.jmp jp #[.fvar arg]) := alt.getCode | return ctx
    let .oproj _ parent := d.value | return ctx
    if jp != decl.fvarId || arg != d.fvarId || ctx.resetTargets.contains arg then return ctx
    if let some prev := parent? then
      if prev != parent then return ctx
    parent? := some parent
  let some parent := parent? | return ctx
  unless ctx.derivedValMap.contains parent do return ctx
  return ctx.addDerivedValue #[parent] p.fvarId

def Code.explicitRc (code : Code .impure) : RcM (Code .impure) := do
  match code with
  | .let decl k =>
    withLetDecl decl do
      let k ← k.explicitRc
      let k ← decl.explicitRc code k
      return k
  | .jp decl k =>
    let (decl, jpLive) ←
      withParams decl.params do
      withReader (·.addJoinParent decl k) do
      withCollectLiveVars do
        let value ← decl.value.explicitRc
        let mut ps := decl.params
        if let ⟨[p]⟩ := ps then
          if !p.borrow && (← isBorrowed p.fvarId) then
            ps := #[← p.updateBorrow true]
        let value ← addDecForDeadParams ps value
        decl.update decl.type ps value
    withReader (fun ctx => { ctx with jpLiveVarMap := ctx.jpLiveVarMap.insert decl.fvarId jpLive }) do
      let k ← k.explicitRc
      return code.updateFun! decl k
  | .cases cs =>
    /-
    When visiting a cases we must make sure that all values used in any alternative do not get
    released before the branch. So we collect the union of all live values and then insert an
    alternative specific prolog that decrements values which are not used in the respective
    alternative.
    -/
    let alts ← cs.alts.mapM fun alt =>
      withCollectLiveVars do
        match _h : alt with
        | .ctorAlt c k =>
          withCtorAlt cs.discr c do
            let k ← k.explicitRc
            return alt.updateCode k
        | .default k =>
          let k ← k.explicitRc
          return alt.updateCode k
    let caseLiveVars := alts.foldl (init := {}) fun acc ⟨_, altLive⟩ => acc.union altLive
    modifyLive fun _ => caseLiveVars
    withCollectUsedVars do
      useVar cs.discr
    let alts ← alts.mapM fun ⟨alt, altLiveVars⟩ => do
      match alt with
      | .ctorAlt c k =>
        withCtorAlt cs.discr c do
          let k ← addPrologForAlt altLiveVars k
          return alt.updateCode k
      | .default k =>
        let k ← addPrologForAlt altLiveVars k
        return alt.updateCode k
    return code.updateAlts! alts
  | .jmp fvarId args =>
    /-
    We take the information about what variables join points need to be live still and based on them
    additionally determine derived values that get kept alive by these.
    -/
    let jpLiveVars ← getJpLiveVars fvarId
    let liveVars ← addBorrows jpLiveVars
    modifyLive fun _ => liveVars
    let ps := (← findFunDecl? fvarId).get!.params
    let code ← addIncBefore args ps code
    withCollectUsedVars do
      useArgs args
    return code
  | .letValues results f args k =>
    withParams results do
      let k ← addDecForDeadParams results (← k.explicitRc)
      let ps := (← getImpureSignature? f).get!.params
      let k ← addDecAfterFullApp args ps k
      let code ← addIncBefore args ps (code.updateCont! k)
      withCollectUsedVars do
        useArgs args
      return code
  | .returnValues args =>
    setRetLiveVars
    let code ← addIncBeforeConsumeAll args code
    withCollectUsedVars do
      useArgs args
    return code
  | .return fvarId =>
    setRetLiveVars
    let info ← getVarInfo fvarId
    withCollectUsedVars do
      useVar fvarId
    if info.isPossibleRef && (← isBorrowed fvarId) then
      addInc fvarId code
    else
      return code
  | .uset (fvarId := fvarId) (k := k) .. | .sset (fvarId := fvarId) (k := k) .. =>
    let k ← k.explicitRc
    -- We don't need to insert `fvarId` since we only need to track live variables that are references at runtime
    withCollectUsedVars do
      useVar fvarId
    return code.updateCont! k
  | .unreach .. =>
    setRetLiveVars
    return code
  | .inc .. | .dec .. | .setTag .. | .del .. | .oset .. => unreachable!
termination_by sizeOf code

def Decl.explicitRc (decl : Decl .impure) :
    CompilerM (Decl .impure) := do
  let value ← decl.value.mapCodeM fun code => do
    go code |>.run { resetTargets := collectResetTargets code } |>.run' {}
  return { decl with value }
where
  go (code : Code .impure) : RcM (Code .impure) := do
    withParams decl.params do
      let code ← code.explicitRc
      addDecForDeadParams decl.params code

public def runExplicitRc (decls : Array (Decl .impure)) : CompilerM (Array (Decl .impure)) := do
  decls.mapM (·.explicitRc)

public def explicitRc : Pass :=
  .mkPerDeclaration `explicitRc .impure Decl.explicitRc

end Lean.Compiler.LCNF
