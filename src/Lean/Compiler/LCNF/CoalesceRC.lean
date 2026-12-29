/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.CompilerM
public import Lean.Compiler.LCNF.PassManager
import Lean.Compiler.LCNF.DependsOn

namespace Lean.Compiler.LCNF

/-!
# Coalesce Reference Counting Operations

This pass coalesces multiple `inc`/`dec` operations on the same variable within a basic block.
Within a basic block, it is always safe to:
- Move all increments on a variable to the first `inc` location (summing the counts). Because if
  there are later `inc`s no intermediate operation can observe RC=1 (as the value must stay alive
  until the later inc) and thus doing all relevant `inc` in the beginning doesn't change
  semantics.
- Move all decrements on a variable to the last `dec` location (summing the counts). Because the
  value is guaranteed to stay alive until at least the last `dec` anyway so a similar argument to
  `inc` holds.

Crucially this pass must be placed after `expandResetReuse` as that one relies on `inc`s still being
present in their original location for optimization purposes.
-/

structure State where
  /-- Total inc count per variable in the current basic block (accumulated going forward). -/
  incTotal : Std.HashMap FVarId Nat := {}
  /-- Total dec count per variable in the current basic block (accumulated going forward). -/
  decTotal : Std.HashMap FVarId Nat := {}
  /--
  Inc count seen so far per variable going backward. When this equals `incTotal`, we've
  reached the first inc and should emit the coalesced operation.
  -/
  incAccum : Std.HashMap FVarId Nat := {}
  /--
  Whether we've already emitted the coalesced dec for a variable (going backward, the first
  dec encountered is the last in the block).
  -/
  decPlaced : Std.HashSet FVarId := {}

abbrev M := StateRefT State CompilerM

def isScalarPlaceholder : LetValue .impure → Bool
  | .ctor info #[] => info.isScalar
  | .lit (.nat n) => !Nat.isPossibleRef n
  | _ => false

/--
A failing branch may release the array instead of jumping to the refill. With
no intervening increment that branch cannot also reach a use of the array.
-/
def preservesExclusive (target : FVarIdSet) (k : Code .impure) : Bool :=
  let check : Option Unit := k.forM fun code => do
    match code with
    | .jp .. | .dec .. | .return .. | .returnValues .. | .unreach .. => pure ()
    | .cases c => guard (!target.contains c.discr)
    | .jmp _ args => guard (!args.any (·.dependsOn target))
    | .let .. | .letValues .. | .inc .. | .del .. | .oset .. | .uset .. | .sset .. | .setTag .. =>
      guard (!code.toCodeDecl!.dependsOn target)
  check.isSome

/--
The first use of an exclusive array can push without checking ownership.
When a slot was cleared, a refill can also omit the scalar release. Even a
borrowed call can retain an alias, so require that every path into a join
point leaves the captured array untouched.
-/
partial def useExclusiveArray (xs : FVarId) (slot? : Option (Name × FVarId)) (k : Code .impure) :
    CompilerM (Code .impure) := do
  let target : FVarIdSet := {xs}
  go target k
where
  go (target : FVarIdSet) (k : Code .impure) : CompilerM (Code .impure) := do
    match k with
    | .let d rest =>
      if let .fap ``Array.push args@#[.erased, .fvar ys, .fvar v] := d.value then
        if xs == ys && v != xs then
          return .let (← d.updateValue (.fap ``Array.pushExclusive args)) rest
      if let .fap fn args@#[.erased, .fvar ys, .fvar j, .fvar v, .erased] := d.value then
        if xs == ys && v != xs && slot? == some (fn, j) then
          let fn := if fn == ``Array.set then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
          return .let (← d.updateValue (.fap fn args)) rest
      if d.dependsOn target then return k
      return k.updateCont! (← go target rest)
    | .letValues _ _ args rest _ =>
      if args.any (·.dependsOn target) then return k
      return k.updateCont! (← go target rest)
    | .inc x _ _ _ rest _ | .dec x _ _ _ _ rest _ =>
      if x == xs then return k
      return k.updateCont! (← go target rest)
    | .jp d rest =>
      if !preservesExclusive target rest then
        return k.updateCont! (← go target rest)
      let d ← d.updateValue (← go target d.value)
      return k.updateFun! d rest
    | .cases c =>
      let alts ← c.alts.mapMonoM (·.mapCodeM (go target))
      return k.updateAlts! alts
    | _ => return k

/--
Specializing `Array.mapMUnsafe` can leave only the loop index increment between
clearing a slot and filling it. Perform a single checked write in that case.
The placeholder must be scalar since the second write would otherwise release it.
-/
def coalesceArrayOverwrite? (tmp : LetDecl .impure) (k : Code .impure) :
    Option (CompilerM (Code .impure)) := do
  guard (isScalarPlaceholder tmp.value)
  let .let clear k := k | none
  let .fap put #[.erased, .fvar xs, .fvar i, .fvar v, .erased] := clear.value | none
  guard (v == tmp.fvarId && (put == ``Array.set || put == ``Array.uset))
  let removed := ({} : FVarIdSet).insert tmp.fvarId |>.insert clear.fvarId
  let rec go (k : Code .impure) : Option (CompilerM (Code .impure)) := do
    let .let d rest := k | none
    match d.value with
    | .lit (.usize _) | .fap ``USize.add _ =>
      guard (!d.dependsOn removed)
      let next ← go rest
      return do return .let d (← next)
    | .fap fn #[.erased, .fvar zs, .fvar j, .fvar val, .erased] =>
      guard (fn == put && zs == clear.fvarId && i == j && !removed.contains val)
      guard (!rest.dependsOn removed)
      return do
        eraseLetDecl clear
        let d ← d.updateValue (.fap put #[.erased, .fvar xs, .fvar i, .fvar val, .erased])
        -- The placeholder can also supply the index, as in `xs.set 0 0`.
        if d.dependsOn {tmp.fvarId} then return .let tmp (.let d rest)
        eraseLetDecl tmp
        return .let d rest
    | _ => none
  if let some action := go k then return action
  return do
    let k ← useExclusiveArray clear.fvarId (some (put, i)) k
    return .let tmp (.let clear k)

/--
Transfer a slot's reference to an owned read when the next operation replaces the slot.

```
let old := Array.getInternal ◾ xs i ◾
let ys := Array.set ◾ xs i x ◾
```

The read increments `old` and the write decrements it. Eliminate both operations:

```
let old := Array.getInternalBorrowed ◾ xs i ◾
let ys := Array.setNoDec ◾ xs i x ◾
```

The input array keeps the borrow alive until the write. When the write makes a copy,
the new slot owns a reference to the same element. In either case, overwriting the slot
without decrementing transfers that reference to `old`. No intervening operation may
observe the borrow or change reference counts.

In `Array.modify` and `Array.mapMUnsafe`, the write clears the slot before calling a
function on the old element. The element is then available for in-place updates. The
subsequent refill can also omit the ownership check (see `useExclusiveArray`).
-/
def coalesceArrayExchange? (read : LetDecl .impure) (k : Code .impure) :
    Option (CompilerM (Code .impure)) := do
  /- The type and bounds proof have been erased. The function name still tells us whether
     the read owns its result, since `ExplicitRC` uses separate names for borrowed reads. -/
  let .fap get #[.erased, .fvar xs, .fvar i, .erased] := read.value | none
  guard (get == ``Array.getInternal || get == ``Array.uget)
  let (placeholder?, k) := match k with
    | .let d rest => if isScalarPlaceholder d.value then (some d, rest) else (none, k)
    | _ => (none, k)
  let .let write rest := k | none
  let .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased] := write.value | none
  let natIndex := get == ``Array.getInternal
  /- Comparing the array and index `FVarId`s guarantees that the write removes the reference
     we just read. The replacement must supply its own reference. It may point to the same
     object at runtime, but we exclude using the read result itself. -/
  guard (xs == ys && i == j && v != read.fvarId)
  guard (put == (if natIndex then ``Array.set else ``Array.uset))
  return do
    -- A shared scalar such as PUnit.unit can be bound outside this branch.
    let mut rest := rest
    if placeholder?.isNone then
      if let some value ← findLetValue? (pu := .impure) v then
        if isScalarPlaceholder value then
          rest ← useExclusiveArray write.fvarId (some (put, i)) rest
    let get := if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
    let put := if natIndex then ``Array.setNoDec else ``Array.usetNoDec
    let read ← read.updateValue (.fap get #[.erased, .fvar xs, .fvar i, .erased])
    let write ← write.updateValue (.fap put #[.erased, .fvar xs, .fvar i, .fvar v, .erased])
    let k := Code.let write rest
    let k := if let some d := placeholder? then .let d k else k
    return .let read k

/--
All paths must build the replacement and jump to the write. A call or an early
exit could observe or release the field before the slot supplies its reference.
-/
partial def buildsAndJumps (jp : FVarId) : Code .impure → Bool
  | .jmp j .. => jp == j
  | .let d k => (d.value matches .ctor ..) && buildsAndJumps jp k
  | .oset (k := k) .. => buildsAndJumps jp k
  | .cases c => c.alts.all fun alt => buildsAndJumps jp alt.getCode
  | _ => false

/--
A hash table can borrow a bucket for the lookup and only retain it on the path
that replaces it. Transfer the slot's reference instead. The intervening constructor
either clears the slot or embeds the bucket in a new value. The latter must stay
unobserved until the write, which supplies the reference even if it copies the array.
-/
def transferArrayBorrow? (x : FVarId) (k : Code .impure) : CompilerM (Option (Code .impure)) := do
  let body ← match k with
    | .let d k' => if d.value matches .ctor .. then pure k' else return none
    | .jp jp _ => pure jp.value
    | _ => return none
  let .let write rest := body | return none
  let .fap put args@#[.erased, .fvar xs, .fvar i, .fvar v, .erased] := write.value | return none
  unless put == ``Array.set || put == ``Array.uset do return none
  let some (.fap get #[.erased, .fvar ys, .fvar j, .erased]) ← findLetValue? (pu := .impure) x
    | return none
  let natIndex := put == ``Array.set
  unless xs == ys && i == j && get == (if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed) do
    return none
  let put := if natIndex then ``Array.setNoDec else ``Array.usetNoDec
  let update : CompilerM (Code .impure) := do return Code.let (← write.updateValue (.fap put args)) rest
  match k with
  | .let d _ =>
    unless v == d.fvarId do return none
    return some (.let d (← update))
  | .jp jp k' =>
    -- Rehashing can either reuse a list node or allocate a fresh one.
    unless buildsAndJumps jp.fvarId k' && !k'.dependsOn {xs} do return none
    return some (k.updateFun! (← jp.updateValue (← update)) k')
  | _ => unreachable!

/--
If the only use of a reference snapshot is to acquire one field, possibly
through a nested record such as `state.cache.inferType`, retain that field
during the read. The snapshot must stay protected until the increment, even
when another thread can replace the contents of the reference.
-/
def coalesceRefField? (read : LetDecl .impure) (k : Code .impure) :
    Option (CompilerM (Code .impure)) := do
  let .fap ``ST.Prim.Ref.get #[.erased, .erased, .fvar r, .erased] := read.value | none
  let (i, outer, rest) ← takeField? read.fvarId k
  return do
    eraseLetDecl read
    let idx ← mkIndex i
    if let some (j, field, rest) := takeField? outer.fvarId rest then
      eraseLetDecl outer
      let idx' ← mkIndex j
      let field ← field.updateValue (.fap ``ST.Prim.Ref.getNestedField
        #[.erased, .erased, .fvar r, .fvar idx.fvarId, .fvar idx'.fvarId, .erased])
      return .let idx (.let idx' (.let field rest))
    let field ← outer.updateValue (.fap ``ST.Prim.Ref.getField
      #[.erased, .erased, .fvar r, .fvar idx.fvarId, .erased])
    return .let idx (.let field rest)
where
  takeField? (owner : FVarId) (k : Code .impure) : Option (Nat × LetDecl .impure × Code .impure) := do
    let .let field (.inc y 1 _ false (.dec z 1 _ false _ rest)) := k | none
    let .oproj i x := field.value | none
    guard (x == owner && y == field.fvarId && z == owner)
    return (i, field, rest)

  mkIndex (i : Nat) : CompilerM (LetDecl .impure) := do
    mkLetDecl (← mkFreshBinderName `idx) ImpureType.uint32 (.lit (.uint32 i.toUInt32))

/-- Coalesce inc/dec operations within individual basic blocks. -/
partial def Code.coalesceRC (code : Code .impure) (specializePush : Bool) : CompilerM (Code .impure) := do
  go code |>.run' {}
where
  go (code : Code .impure) : M (Code .impure) := do
    match code with
    | .inc fvarId n check persistent k _ =>
      modify fun s => { s with incTotal := s.incTotal.alter fvarId (fun v? => some ((v?.getD 0) + n)) }
      let k ← go k
      modify fun s => { s with incAccum := s.incAccum.alter fvarId (fun v? => some ((v?.getD 0) + n)) }
      let s ← get
      let total := s.incTotal[fvarId]!
      if s.incAccum[fvarId]! == total then
        if total == 1 && !persistent then
          if let some k ← transferArrayBorrow? fvarId k then return k
        return .inc fvarId total check persistent k
      else
        return k
    | .dec fvarId n check persistent objs? k _ =>
      modify fun s => { s with decTotal := s.decTotal.alter fvarId (fun v? => some ((v?.getD 0) + n)) }
      let k ← go k
      let s ← get
      if !s.decPlaced.contains fvarId then
        modify fun s => { s with decPlaced := s.decPlaced.insert fvarId }
        return .dec fvarId s.decTotal[fvarId]! check persistent objs? k
      else
        return k
    | .let decl k =>
      let k ← go k
      if let some field := coalesceRefField? decl k then
        return ← field
      if specializePush then
        if let .fap f .. := decl.value then
          if f == ``Array.mkEmpty || f == ``Array.emptyWithCapacity || f == ``Array.push then
            return code.updateCont! (← useExclusiveArray decl.fvarId none k)
      if let some overwrite := coalesceArrayOverwrite? decl k then
        return ← overwrite
      /- Coalescing the continuation can remove intervening RC instructions and expose a
         matching write. The replacement reuses the already processed tail of `k`. -/
      if let some exchange := coalesceArrayExchange? decl k then
        return ← exchange
      return code.updateCont! k
    | .jp decl k =>
      let value ← decl.value.coalesceRC specializePush
      let decl ← decl.updateValue value
      let k ← go k
      return code.updateFun! decl k
    | .cases c =>
      let alts ← c.alts.mapMonoM (·.mapCodeM (·.coalesceRC specializePush))
      return code.updateAlts! alts
    | .letValues _ _ _ k _ | .del _ k _ =>
      let k ← go k
      return code.updateCont! k
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. =>
      let k ← go k
      return code.updateCont! k
    | .returnValues .. | .return .. | .jmp .. | .unreach .. => return code

def Decl.coalesceRC (decl : Decl .impure) : CompilerM (Decl .impure) := do
  -- Leave array literals in closed declarations for simple ground expression detection.
  let value ← decl.value.mapCodeM (·.coalesceRC (!decl.params.isEmpty))
  return { decl with value }

public def coalesceRC : Pass :=
  .mkPerDeclaration `coalesceRc .impure Decl.coalesceRC

builtin_initialize
  registerTraceClass `Compiler.coalesceRc (inherited := true)

end Lean.Compiler.LCNF
