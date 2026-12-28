/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
import Init.While
public import Lean.Compiler.LCNF.CompilerM
public import Lean.Compiler.LCNF.PassManager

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
let zs := Array.set ◾ ys i row' ◾
```

Suppose `xs` is exclusive and `row` has reference count 1. Before the rewrite, the read
raises the count to 2 and the first write brings it back to 1. After the rewrite, the count
stays at 1 throughout. The placeholder, `Array.push` and the final `Array.set` are unchanged.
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
A call borrowing a field and its parent needs only the parent's reference.
The projection has just one increment, balanced by the drop after the call.
The parent's drop proves it still owns the field throughout the call.
-/
def borrowCallField? (d : LetDecl .impure) (k : Code .impure) : Option (Code .impure) := do
  let .oproj _ p := d.value | none
  let .inc x 1 check false call := k | none
  guard (x == d.fvarId)
  let .let { value := .fap _ args, .. } drop := call | none
  let .dec y 1 cy false _ drop' := drop | none
  let .dec z 1 cz false _ rest := drop' | none
  guard (args.contains (.fvar p) && args.contains (.fvar x))
  if y == x && cy == check && z == p then
    return call.updateCont! drop'
  guard (y == p && z == x && cz == check)
  return call.updateCont! (drop.updateCont! rest)

/--
Keep the root of a projection chain alive through its last read. In
`p := proj x; inc p; dec x; q := proj p; inc q; dec p`, the reference from
`x` suffices to read `q`. Acquire `q` before releasing `x`. Only cross field
reads and unboxing, so no intervening call can observe a change of ownership.
-/
partial def borrowProjectionChain? (d : LetDecl .impure) (k : Code .impure) :
    Option (Code .impure) := do
  let .oproj _ x := d.value | none
  let .inc y 1 _ false drop := k | none
  let .dec z 1 _ false _ rest := drop | none
  guard (x == z && y == d.fvarId)
  go drop y rest
where
  go (drop : Code .impure) (parent : FVarId) (code : Code .impure) :
      Option (Code .impure) := do
    let .let next k := code | none
    match next.value with
    | .oproj _ x =>
      let .inc y n _ false (.dec z 1 _ false _ rest) := k | none
      guard (x == parent && z == parent && y == next.fvarId)
      if n == 1 then
        if let some tail := go drop y rest then
          return .let next tail
      return .let next (k.updateCont! (drop.updateCont! rest))
    | .unbox x | .uproj _ x | .sproj _ _ x =>
      let .dec z 1 _ false _ rest := k | none
      guard (x == parent && z == parent)
      return .let next (drop.updateCont! rest)
    | _ => none

/--
Keep the root alive when the last use of a projected field is a case split followed
by another projection. A scalar arm needs no reference to the discriminant. In a
heap arm, take the result reference before releasing the root. Cross only projections.
-/
partial def borrowDiscr? (d : LetDecl .impure) (k : Code .impure) : Option (Code .impure) := do
  let .oproj _ root := d.value | none
  before root d.fvarId k
where
  before (root x : FVarId) (code : Code .impure) : Option (Code .impure) := do
    if let .let d k := code then
      let .oproj _ y := d.value | none
      guard (y == x)
      return code.updateCont! (← before root d.fvarId k)
    let .inc y 1 _ false drop := code | none
    let .dec z 1 _ false none branches := drop | none
    let .cases cs := branches | none
    guard (y == x && z == root && cs.discr == x && cs.alts.size == 2)
    let mut alts := #[]
    for alt in cs.alts do
      let .ctorAlt i arm := alt | none
      if i.isScalar then
        alts := alts.push (alt.updateCode (drop.updateCont! arm))
      else
        alts := alts.push (alt.updateCode (← project drop x x arm))
    return branches.updateAlts! alts

  project (drop : Code .impure) (discr x : FVarId) (code : Code .impure) :
      Option (Code .impure) := do
    let .let d k := code | none
    let .oproj _ y := d.value | none
    guard (y == x)
    if let .inc field _ _ false (.dec z 1 _ false _ rest) := k then
      guard (field == d.fvarId && z == discr)
      return .let d (k.updateCont! (drop.updateCont! rest))
    return .let d (← project drop discr d.fvarId k)

/--
The references stored in a fresh constructor keep its fields alive through scalar stores and
a tag test. Delay extra references until a branch needs them, cancelling matching drops at
branch entry. No call, ownership test, or release of the constructor may intervene.
-/
partial def sinkCtorIncs? (code : Code .impure) : Option (Code .impure) := do
  let mut fields := #[]
  let mut cont := code
  while let .inc x 1 check false rest := cont do
    fields := fields.push (x, check)
    cont := rest
  let .let d k := cont | none
  let .ctor _ args := d.value | none
  guard (!fields.isEmpty && fields.all fun (x, _) => args.contains (.fvar x))
  return cont.updateCont! (← sink fields d.fvarId k)
where
  sink (fields : Array (FVarId × Bool)) (parent : FVarId) (code : Code .impure) :
      Option (Code .impure) := do
    match code with
    | .uset x _ _ k | .sset x _ _ _ _ k =>
      guard (x == parent)
      return code.updateCont! (← sink fields parent k)
    | .cases cs =>
      guard (cs.alts.size == 2)
      let mut alts := #[]
      let mut changed := false
      for alt in cs.alts do
        let mut pending := fields
        let mut k := alt.getCode
        -- Retaining children borrowed from a field can precede dropping the field itself.
        let mut retains := #[]
        while let .inc (k := rest) .. := k do
          retains := retains.push k
          k := rest
        while let .dec x 1 check false _ rest := k do
          unless pending.contains (x, check) do break
          changed := true
          pending := pending.erase (x, check)
          k := rest
        k := retains.foldr (fun inc rest => inc.updateCont! rest) k
        let k' := pending.foldr (fun (x, check) k => .inc x 1 check false k) k
        alts := alts.push (alt.updateCode k')
      guard changed
      return code.updateAlts! alts
    | _ => none

/--
An array field can be borrowed from the parent for a bounds test. Move the
ownership transfer to the branches and cancel it where the field is dropped.
Only cross a literal, the size read and the comparison, which cannot retain an alias.
-/
def borrowSizeGuard? (d : LetDecl .impure) (k : Code .impure) : Option (Code .impure) := do
  let .oproj _ parent := d.value | none
  let .inc field 1 check false drop := k | none
  let .dec x 1 _ false _ rest := drop | none
  guard (parent == x && field == d.fvarId)
  if let .let { value := .lit .., .. } tail := rest then
    return rest.updateCont! (← sink field check drop tail)
  sink field check drop rest
where
  sink (field : FVarId) (check : Bool) (drop code : Code .impure) : Option (Code .impure) := do
    let .let sz cmp := code | none
    let .fap ``Array.size #[_, .fvar a] := sz.value | none
    guard (a == field)
    let .let lt branches := cmp | none
    let .fap ``Nat.decLt #[_, .fvar n] := lt.value | none
    guard (n == sz.fvarId)
    let .cases cs := branches | none
    guard (cs.discr == lt.fvarId && cs.alts.size == 2)
    let mut alts := #[]
    let mut changed := false
    for alt in cs.alts do
      let k := alt.getCode
      if let .dec y 1 _ false _ tail := k then
        if y == field then
          changed := true
          alts := alts.push (alt.updateCode (drop.updateCont! tail))
          continue
      alts := alts.push (alt.updateCode (.inc field 1 check false (drop.updateCont! k)))
    guard changed
    return code.updateCont! (cmp.updateCont! (branches.updateAlts! alts))

/--
A projected field remains alive while a guard reads the parent and compares sizes. Delay
the increment until a branch needs ownership. Only cross borrowed natural operations and
the matching release of their product, never a release of the parent or a uniqueness test.
-/
partial def sinkProjInc? (d : LetDecl .impure) (k : Code .impure) : Option (Code .impure) := do
  let .oproj .. := d.value | none
  let .inc x 1 check false rest := k | none
  guard (x == d.fvarId)
  sink x check none rest 16
where
  sink (x : FVarId) (check : Bool) (product : Option FVarId) (code : Code .impure)
      (fuel : Nat) : Option (Code .impure) := do
    let n + 1 := fuel | none
    match code with
    | .dec y 1 c false _ k =>
      if y == x && check == c then return k
      guard (product == some y)
      return code.updateCont! (← sink x check none k n)
    | .inc y _ _ _ k =>
      guard (x != y)
      return code.updateCont! (← sink x check product k n)
    | .let d k =>
      let product ← match d.value with
        | .oproj .. | .sproj .. | .uproj .. | .lit .. => some product
        | .fap ``Nat.mul _ => some (some d.fvarId)
        | .fap f _ => do
          guard (f == ``Nat.decLt || f == ``Nat.decLe || f == ``Nat.decEq)
          some product
        | _ => none
      return code.updateCont! (← sink x check product k n)
    | .cases cs =>
      guard (cs.alts.size == 2)
      let mut changed := false
      let mut alts := #[]
      for alt in cs.alts do
        if let some k := sink x check product alt.getCode n then
          changed := true
          alts := alts.push (alt.updateCode k)
        else
          alts := alts.push (alt.updateCode (.inc x 1 check false alt.getCode))
      guard changed
      return code.updateAlts! alts
    | _ => none

/-- Coalesce inc/dec operations within individual basic blocks. -/
partial def Code.coalesceRC (code : Code .impure) : CompilerM (Code .impure) := do
  go code |>.run' {}
where
  go (code : Code .impure) (afterInc := false) : M (Code .impure) := do
    match code with
    | .inc fvarId n check persistent k _ =>
      modify fun s => { s with incTotal := s.incTotal.alter fvarId (fun v? => some ((v?.getD 0) + n)) }
      let k ← go k true
      modify fun s => { s with incAccum := s.incAccum.alter fvarId (fun v? => some ((v?.getD 0) + n)) }
      let s ← get
      if s.incAccum[fvarId]! == s.incTotal[fvarId]! then
        let result := Code.inc fvarId s.incTotal[fvarId]! check persistent k
        return if afterInc then result else (sinkCtorIncs? result).getD result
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
      let k := (borrowProjectionChain? decl k).getD k
      let k ← go k
      let k := (borrowCallField? decl k).getD k
      let k := (borrowDiscr? decl k).getD k
      let k := (borrowSizeGuard? decl k).getD k
      let k := (sinkProjInc? decl k).getD k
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
    | .del _ k _ =>
      let k ← go k
      return code.updateCont! k
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. =>
      let k ← go k
      return code.updateCont! k
    | .return .. | .jmp .. | .unreach .. => return code

def Decl.coalesceRC (decl : Decl .impure) : CompilerM (Decl .impure) := do
  let value ← decl.value.mapCodeM Code.coalesceRC
  return { decl with value }

public def coalesceRC : Pass :=
  .mkPerDeclaration `coalesceRc .impure Decl.coalesceRC

builtin_initialize
  registerTraceClass `Compiler.coalesceRc (inherited := true)

end Lean.Compiler.LCNF
