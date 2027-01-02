/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

public import Verif.VerifiedLcnfImpure.Base.PassManager
import all Lean.Compiler.LCNF.Basic

@[expose] public section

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

namespace CoalesceRC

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

abbrev M := StateT State CompilerM

end CoalesceRC

open CoalesceRC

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
If the only use of a reference snapshot is to acquire one field, retain that
field during the read. The snapshot must stay protected until the increment,
even when another thread can replace the contents of the reference.
-/
def coalesceRefField? (read : LetDecl .impure) (k : Code .impure) :
    Option (CompilerM (Code .impure)) := do
  let .fap ``ST.Prim.Ref.get #[.erased, .erased, .fvar r, .erased] := read.value | none
  let .let field (.inc y 1 _ false (.dec z 1 _ false _ rest)) := k | none
  let .oproj i x := field.value | none
  guard (x == read.fvarId && y == field.fvarId && z == x)
  return do
    eraseLetDecl read
    let idx ← mkLetDecl (pu := .impure) (← mkFreshBinderName `idx) ImpureType.uint32 (.lit (.uint32 i.toUInt32))
    let field ← field.updateValue (.fap ``ST.Prim.Ref.getField
      #[.erased, .erased, .fvar r, .fvar idx.fvarId, .erased])
    return .let idx (.let field rest)

/--
Keep the root of a projection chain alive through its last read. In
`p := proj x; inc p; dec x; q := proj p; inc q; dec p`, the reference from
`x` suffices to read `q`. Acquire `q` before releasing `x`. Only cross field
reads and unboxing, so no intervening call can observe a change of ownership.
-/
def borrowProjectionChain? (d : LetDecl .impure) (k : Code .impure) :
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
  termination_by sizeOf code

theorem borrowProjectionChain?_go_sizeOf
    {root : FVarId} {dropCheck : Bool} {dropObjs? : Option Nat} {dropRest : Code .impure}
    {parent : FVarId} {code out : Code .impure}
    (h : borrowProjectionChain?.go (.dec root 1 dropCheck false dropObjs? dropRest) parent code = some out) :
    sizeOf out < sizeOf code + (1 + sizeOf root + sizeOf (1 : Nat) + sizeOf dropCheck +
      sizeOf false + sizeOf dropObjs?) := by
  match code with
  | .let next k =>
    unfold borrowProjectionChain?.go at h
    cases hv : next.value <;> simp only [hv] at h
    case oproj _ x _ =>
      cases k with
      | inc y n check pers k' =>
        cases pers
        · cases k' with
          | dec z m dc dp dobjs rest =>
            cases m with
            | zero => simp at h
            | succ m =>
              cases m with
              | succ _ => simp at h
              | zero =>
                cases dp
                · simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
                  split at h
                  · simp only [Option.bind_some] at h
                    split at h
                    · cases htail : borrowProjectionChain?.go (.dec root 1 dropCheck false dropObjs? dropRest) y rest with
                      | some tail =>
                        simp only [htail, Option.some.injEq] at h
                        subst h
                        have hlt := borrowProjectionChain?_go_sizeOf htail
                        simp only [Code.«let».sizeOf_spec, Code.inc.sizeOf_spec, Code.dec.sizeOf_spec,
                          Nat.zero_add] at hlt ⊢
                        omega
                      | none =>
                        simp only [htail, Option.some.injEq] at h
                        subst h
                        simp only [Code.updateCont!, Code.«let».sizeOf_spec, Code.inc.sizeOf_spec,
                          Code.dec.sizeOf_spec, Nat.zero_add]
                        omega
                    · simp only [Option.some.injEq] at h
                      subst h
                      simp only [Code.updateCont!, Code.«let».sizeOf_spec, Code.inc.sizeOf_spec,
                        Code.dec.sizeOf_spec, Nat.zero_add]
                      omega
                  · cases h
                · simp at h
          | _ => simp at h
        · simp at h
      | _ => simp at h
    case uproj _ x _ | sproj _ _ x _ | unbox x _ =>
      cases k with
      | dec z m dc dp dobjs rest =>
        cases m with
        | zero => simp at h
        | succ m =>
          cases m with
          | succ _ => simp at h
          | zero =>
            cases dp
            · simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
              split at h
              · simp only [Option.bind_some, Option.some.injEq] at h
                subst h
                simp only [Code.updateCont!, Code.«let».sizeOf_spec, Code.dec.sizeOf_spec, Nat.zero_add]
                omega
              · cases h
            · simp at h
      | _ => simp at h
    all_goals simp at h
  | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach ..
  | .oset .. | .uset .. | .sset .. | .setTag .. | .inc .. | .dec .. | .del ..
  | .letValues .. | .returnValues .. =>
    simp [borrowProjectionChain?.go] at h
termination_by sizeOf code

theorem borrowProjectionChain?_sizeOf {d : LetDecl .impure} {k : Code .impure} :
    sizeOf ((borrowProjectionChain? d k).getD k) ≤ sizeOf k := by
  cases h : borrowProjectionChain? d k with
  | none => exact Nat.le_refl _
  | some out =>
    simp only [Option.getD_some]
    unfold borrowProjectionChain? at h
    cases hv : d.value <;> simp only [hv] at h
    case oproj _ x _ =>
      cases k with
      | inc y n chk pers drop =>
        cases n with
        | zero => simp at h
        | succ n =>
          cases n with
          | succ _ => simp at h
          | zero =>
            cases pers
            · cases drop with
              | dec z m dc dp dobjs rest =>
                cases m with
                | zero => simp at h
                | succ m =>
                  cases m with
                  | succ _ => simp at h
                  | zero =>
                    cases dp
                    · simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
                      split at h
                      · have hlt := borrowProjectionChain?_go_sizeOf h
                        simp only [Code.inc.sizeOf_spec, Code.dec.sizeOf_spec, Nat.zero_add]
                        omega
                      · cases h
                    · simp at h
              | _ => simp at h
            · simp at h
      | _ => simp at h
    all_goals simp at h

/--
Keep the root alive when the last use of a projected field is a case split followed
by another projection. A scalar arm needs no reference to the discriminant. In a
heap arm, take the result reference before releasing the root. Cross only projections.
-/
def borrowDiscr? (d : LetDecl .impure) (k : Code .impure) : Option (Code .impure) := do
  let .oproj _ root := d.value | none
  before root d.fvarId k
where
  before (root x : FVarId) (code : Code .impure) : Option (Code .impure) := do
    match code with
    | .let d k =>
      let .oproj _ y := d.value | none
      guard (y == x)
      return code.updateCont! (← before root d.fvarId k)
    | .inc y 1 _ false drop =>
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
    | _ => none
  termination_by sizeOf code

  project (drop : Code .impure) (discr x : FVarId) (code : Code .impure) :
      Option (Code .impure) := do
    match code with
    | .let d k =>
      let .oproj _ y := d.value | none
      guard (y == x)
      match _ : k with
      | .inc field _ _ false (.dec z 1 _ false _ rest) =>
        guard (field == d.fvarId && z == discr)
        return .let d (k.updateCont! (drop.updateCont! rest))
      | _ => return .let d (← project drop discr d.fvarId k)
    | _ => none
  termination_by sizeOf code

/-- Coalesce inc/dec operations within individual basic blocks. -/
def Code.coalesceRC (code : Code .impure) : CompilerM (Code .impure) := do
  go code |>.run' {}
termination_by (sizeOf code, 1)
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
      let k' := (borrowProjectionChain? decl k).getD k
      have : sizeOf k' < sizeOf (Code.let decl k) :=
        Nat.lt_of_le_of_lt borrowProjectionChain?_sizeOf (by simp; omega)
      let k ← go k'
      if let some field := coalesceRefField? decl k then
        return ← field
      let k := (borrowDiscr? decl k).getD k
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
  termination_by (sizeOf code, 0)

def Decl.coalesceRC (decl : Decl .impure) : CompilerM (Decl .impure) := do
  let value ← decl.value.mapCodeM Code.coalesceRC
  return { decl with value }

public def coalesceRC : Pass :=
  .mkPerDeclaration `coalesceRc .impure Decl.coalesceRC

end Lean.Compiler.LCNF
