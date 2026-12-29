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

/--
After clearing a slot, the resulting array is exclusive and the slot holds a
scalar. The first use of this array can fill the slot without checking ownership
or releasing the placeholder. Even a borrowed use can retain an alias, so require
that every path into a join point leaves the captured array untouched.
-/
partial def fillClearedSlot (xs i : FVarId) (put : Name) (k : Code .impure) :
    CompilerM (Code .impure) := do
  let target : FVarIdSet := {xs}
  go target k
where
  go (target : FVarIdSet) (k : Code .impure) : CompilerM (Code .impure) := do
    match k with
    | .let d rest =>
      if let .fap fn args@#[.erased, .fvar ys, .fvar j, .fvar v, .erased] := d.value then
        if fn == put && xs == ys && i == j && v != xs then
          let fn := if put == ``Array.set then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
          return .let (← d.updateValue (.fap fn args)) rest
      if d.dependsOn target then return k
      return k.updateCont! (← go target rest)
    | .inc x _ _ _ rest _ | .dec x _ _ _ _ rest _ =>
      if x == xs then return k
      return k.updateCont! (← go target rest)
    | .jp d rest =>
      if rest.dependsOn target then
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
  match tmp.value with
  | .lit (.nat n) => guard (!Nat.isPossibleRef n)
  | .ctor info #[] => guard info.isScalar
  | _ => none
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
    let k ← fillClearedSlot clear.fvarId i put k
    return .let tmp (.let clear k)

/--
Transfer an array slot's reference to the result of an owned read when the next operation
replaces that slot. For example, consider this fragment of impure LCNF.

```
let old := Array.getInternal ◾ xs i ◾
let ys := Array.set ◾ xs i x ◾
```

The read increments the reference count of `old` so the caller owns a reference to it.
The write obtains an exclusive array and decrements the reference count of the element
it overwrites. Both operations affect the same element, but the `inc` and `dec` are hidden
inside the array primitives. We eliminate the pair by rewriting the fragment to

```
let arr := Array.ensureExclusive ◾ xs
let old := Array.getInternalBorrowed ◾ arr i ◾
let ys := Array.setExclusiveNoDec ◾ arr i x ◾
```

Why obtain exclusivity first? If `xs` is exclusive, `arr` is `xs` itself. If `xs` is shared,
copying it gives `arr` its own reference to each element. In either case, the slot `arr[i]`
keeps `old` alive during the borrow. When the write overwrites the slot without decrementing
the old element, `old` takes ownership of that reference. Any other slots that point to the
same element retain their references. The rest of the block can use `old` and `ys` unchanged.

The same rewrite applies to `xs.modify i (fun row => row.push x)`. Here `Array.modify`
already writes a placeholder `tmp` into the slot before calling `Array.push`. This lets
`Array.push` update `row` in place when the slot was its only owner and `row` has
spare capacity. The second write puts `row'` back into the outer array.

**Before `coalesceRC`**, the in-bounds branch reads `row` and clears its slot.

```
let row := Array.getInternal ◾ xs i ◾
let tmp := ctor_0[PUnit.unit]
let ys := Array.set ◾ xs i tmp ◾
let row' := Array.push ◾ row x
let zs := Array.set ◾ ys i row' ◾
```

**After `coalesceRC`**, the first write transfers the slot's reference to `row`.

```
let arr := Array.ensureExclusive ◾ xs
let row := Array.getInternalBorrowed ◾ arr i ◾
let tmp := ctor_0[PUnit.unit]
let ys := Array.setExclusiveNoDec ◾ arr i tmp ◾
let row' := Array.push ◾ row x
let zs := Array.setExclusiveNoDec ◾ ys i row' ◾
```

Suppose `xs` is exclusive and `row` has reference count 1. Before the rewrite, the read
raises the count to 2 and the first write brings it back to 1. After the rewrite, the count
stays at 1 throughout. The final write is the first use of the exclusive array `ys`
and replaces a scalar, so `fillClearedSlot` can omit both the check and the decrement.
We can look past the definition of `tmp` because a nullary scalar constructor cannot observe
the borrow or change any reference counts. We allow no other intervening instructions.

In both examples, the read and the first write must use the same array and index variables.
We exclude writes of the read result itself so the write never consumes the result while it
is still borrowed. By this point `ExplicitRC` has selected separate primitives for borrowed
reads, which have no increment to eliminate. The same transformation applies to `Array.uget`
and `Array.uset` with a `USize` index.

Matching is pure. On success we return a `CompilerM` action that introduces the fresh binder
for `arr` and updates the two existing declarations in the local context, preserving their
`FVarId`s so we need no substitutions in the continuation.
-/
def coalesceArrayExchange? (read : LetDecl .impure) (k : Code .impure) :
    Option (CompilerM (Code .impure)) := do
  /- The type and bounds proof have been erased. The function name still tells us whether
     the read owns its result, since `ExplicitRC` uses separate names for borrowed reads. -/
  let .fap get #[.erased, .fvar xs, .fvar i, .erased] := read.value | none
  guard (get == ``Array.getInternal || get == ``Array.uget)
  /- In `Array.modify`, the next declaration can be the `PUnit.unit` used to clear the slot.
     Look past one scalar constructor with no arguments, keeping its declaration in scope
     for the write and the rest of the block. -/
  let (placeholder?, k) := match k with
    | .let d rest =>
      match d.value with
      | .ctor info #[] => if info.isScalar then (some d, rest) else (none, k)
      | _ => (none, k)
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
    /- Move the copy-on-write step out of the write. Both operations must use `arr` so that
       even when a copy is needed, we borrow from the slot we are about to overwrite. -/
    let arr ← mkLetDecl (← mkFreshBinderName `xs) write.type
      (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
    let get := if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
    let put := if natIndex then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
    /- Change only the right-hand sides. At the start of `rest`, the original read binder
       now owns the slot's old reference and the write binder names the updated array. -/
    let read ← read.updateValue (.fap get #[.erased, .fvar arr.fvarId, .fvar i, .erased])
    let write ← write.updateValue (.fap put #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
    let k := Code.let write rest
    let k := if let some d := placeholder? then .let d k else k
    return .let arr (.let read k)

/--
Coalesce inc/dec operations within individual basic blocks.
-/
partial def Code.coalesceRC (code : Code .impure) : CompilerM (Code .impure) := do
  go code |>.run' {}
where
  go (code : Code .impure) : M (Code .impure) := do
    match code with
    | .inc fvarId n check persistent k _ =>
      modify fun s => { s with incTotal := s.incTotal.alter fvarId (fun v? => some ((v?.getD 0) + n)) }
      let k ← go k
      modify fun s => { s with incAccum := s.incAccum.alter fvarId (fun v? => some ((v?.getD 0) + n)) }
      let s ← get
      if s.incAccum[fvarId]! == s.incTotal[fvarId]! then
        return .inc fvarId s.incTotal[fvarId]! check persistent k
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
      if let some overwrite := coalesceArrayOverwrite? decl k then
        return ← overwrite
      /- Coalescing the continuation can remove intervening RC instructions and expose a
         matching write. The replacement reuses the already processed tail of `k`. -/
      if let some exchange := coalesceArrayExchange? decl k then
        return ← exchange
      return code.updateCont! k
    | .jp decl k =>
      let value ← decl.value.coalesceRC
      let decl ← decl.updateValue value
      let k ← go k
      return code.updateFun! decl k
    | .cases c =>
      let alts ← c.alts.mapMonoM (·.mapCodeM (·.coalesceRC))
      return code.updateAlts! alts
    | .letValues _ _ _ k _ | .del _ k _ =>
      let k ← go k
      return code.updateCont! k
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. =>
      let k ← go k
      return code.updateCont! k
    | .returnValues .. | .return .. | .jmp .. | .unreach .. => return code

def Decl.coalesceRC (decl : Decl .impure) : CompilerM (Decl .impure) := do
  let value ← decl.value.mapCodeM Code.coalesceRC
  return { decl with value }

public def coalesceRC : Pass :=
  .mkPerDeclaration `coalesceRc .impure Decl.coalesceRC

builtin_initialize
  registerTraceClass `Compiler.coalesceRc (inherited := true)

end Lean.Compiler.LCNF
