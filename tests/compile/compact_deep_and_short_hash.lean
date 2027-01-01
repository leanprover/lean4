module

import Lean.CompactedRegion

/-!
Regression tests for `object_compactor`:
1. `hash_object` hashing all trailing bytes when `sz % 16` is in `9..15` (such as 1–7 byte
   `ByteArray`s and 8–14 byte `String`s sharing an 8-byte prefix), preserving maximal sharing
   without hash collisions.
2. Deep object chains (65,000+ nodes across `>3`-field constructors, `Array`s, `List`s, and
   `Thunk`s) compacting and round-tripping under an 8 MiB thread stack (`-s 8192`).
-/

public section

open Lean

inductive Wide where
  | nil
  | cons (a b c : Nat) (tag : UInt64) (next : Wide)

inductive ArrChain where
  | leaf (s : String)
  | node (children : Array ArrChain)
  | delayed (t : Thunk ArrChain)
  deriving Inhabited

@[noinline] def mkShortByteArray (i : Nat) : ByteArray := Id.run do
  let len := (i % 7) + 1 -- 1..7 bytes (`sz = 25..31`)
  let mut ba := ByteArray.emptyWithCapacity len
  for j in [:len] do
    ba := ba.push ((i >>> (j * 5)) + j * 17).toUInt8
  return ba

@[noinline] def mkPrefixedString (i : Nat) : String :=
  -- 8..14 ASCII bytes (`sz = 41..47`, including trailing NUL) sharing the same first 8 bytes
  let suffixLen := (i % 7) + 1
  let digits := toString (1000000 + i)
  "prefix00" ++ (digits.take suffixLen).toString

@[noinline] def mkShortByteArrayBatch (count : Nat) (hide : Nat) : Array ByteArray := Id.run do
  let mut out := Array.emptyWithCapacity count
  for i in [:count] do
    out := out.push (mkShortByteArray (i + hide))
  return out

@[noinline] def mkPrefixedStringBatch (count : Nat) (hide : Nat) : Array String := Id.run do
  let mut out := Array.emptyWithCapacity count
  for i in [:count] do
    out := out.push (mkPrefixedString (i + hide))
  return out

def mkWideChain (n : Nat) : Wide := Id.run do
  let mut w : Wide := .nil
  for i in [:n] do
    w := .cons i (i + 1) (i + 2) i.toUInt64 w
  return w

def verifyWideChain (w : Wide) (n : Nat) : IO Unit := do
  let mut cur := w
  let mut k := n
  while k > 0 do
    k := k - 1
    match cur with
    | .cons a b c tag next =>
      unless a == k && b == k + 1 && c == k + 2 && tag == k.toUInt64 do
        throw <| IO.userError s!"Wide mismatch at {k}"
      cur := next
    | .nil =>
      throw <| IO.userError s!"unexpected Wide.nil at {k}"
  match cur with
  | .nil => pure ()
  | .cons .. => throw <| IO.userError "expected Wide.nil at end"

def mkArrChain (n : Nat) : ArrChain := Id.run do
  let shared : ArrChain := .leaf "shared_payload_12"
  let mut cur : ArrChain := .leaf "tail_payload_99"
  for i in [:n] do
    if i % 2048 == 1024 then
      let prev := cur
      cur := .delayed (Thunk.mk fun _ => prev)
    else
      cur := .node #[cur, shared]
  return cur

def verifyArrChain (root : ArrChain) (n : Nat) : IO Unit := do
  let mut cur := root
  let mut k := n
  while k > 0 do
    k := k - 1
    if k % 2048 == 1024 then
      match cur with
      | .delayed t => cur := t.get
      | _ => throw <| IO.userError s!"expected ArrChain.delayed at {k}"
    else
      match cur with
      | .node xs =>
        unless xs.size == 2 do
          throw <| IO.userError s!"expected 2 children at {k}"
        match xs[1]! with
        | .leaf s =>
          unless s == "shared_payload_12" do
            throw <| IO.userError s!"shared leaf mismatch at {k}"
        | _ => throw <| IO.userError s!"expected shared leaf at {k}"
        cur := xs[0]!
      | _ => throw <| IO.userError s!"expected ArrChain.node at {k}"
  match cur with
  | .leaf s =>
    unless s == "tail_payload_99" do
      throw <| IO.userError s!"tail leaf mismatch: {s}"
  | _ => throw <| IO.userError "expected tail leaf"

unsafe def main : IO Unit := do
  let fSingle : System.FilePath := "./_tmp_compact_short_single.olean"
  let fDup    : System.FilePath := "./_tmp_compact_short_dup.olean"
  let fDeep1  : System.FilePath := "./_tmp_compact_deep_1.olean"
  let fDeep2  : System.FilePath := "./_tmp_compact_deep_2.olean"
  let fDeep3  : System.FilePath := "./_tmp_compact_deep_3.olean"

  -- 1. Short `ByteArray`s and `String`s: verify distinct heap pointers (`!ptrEq`) so deduplication
  --    goes through `m_max_sharing_table` rather than `m_obj_table`.
  let count := 8192
  let zero1 ← IO.mkRef 0
  let zero2 ← IO.mkRef 0
  let bas1 := mkShortByteArrayBatch count (← zero1.get)
  let bas2 := mkShortByteArrayBatch count (← zero2.get)
  let strs1 := mkPrefixedStringBatch count (← zero1.get)
  let strs2 := mkPrefixedStringBatch count (← zero2.get)
  for i in [:count] do
    if ptrEq bas1[i]! bas2[i]! then
      throw <| IO.userError s!"ByteArray copies aliased at {i}"
    if ptrEq strs1[i]! strs2[i]! then
      throw <| IO.userError s!"String copies aliased at {i}"

  let _ ← CompactedRegion.save fSingle `ShortSingle (bas1, strs1) #[] none
  let _ ← CompactedRegion.save fDup    `ShortDup    ((bas1, strs1), (bas2, strs2)) #[] none

  let singleSz := (← IO.FS.readBinFile fSingle).size
  let dupSz    := (← IO.FS.readBinFile fDup).size
  -- Freshly allocated duplicate `ByteArray`s and `String`s must be structurally deduplicated;
  -- only the outer array/tuple shells may grow, well below 25% of `singleSz`.
  unless dupSz * 4 < singleSz * 5 do
    throw <| IO.userError s!"maximal sharing failed on short objects: single={singleSz}, dup={dupSz}"

  let (((lBas1, lStrs1), (lBas2, lStrs2)), rDup) ←
    CompactedRegion.read (α := (Array ByteArray × Array String) × (Array ByteArray × Array String)) fDup #[]
  unless lBas1 == bas1 && lBas2 == bas2 && lStrs1 == strs1 && lStrs2 == strs2 do
    throw <| IO.userError "short ByteArray/String round-trip mismatch"
  rDup.free
  IO.FS.removeFile fSingle
  IO.FS.removeFile fDup

  -- 2. Deep 65,000-node and 100,000-node chains under `-s 8192`
  let depth := 65000
  let wide := mkWideChain depth
  let _ ← CompactedRegion.save fDeep1 `DeepWide wide #[] none
  let (loadedWide, rDeep1) ← CompactedRegion.read (α := Wide) fDeep1 #[]
  verifyWideChain loadedWide depth
  rDeep1.free
  IO.FS.removeFile fDeep1

  let arr := mkArrChain depth
  let _ ← CompactedRegion.save fDeep2 `DeepArr arr #[] none
  let (loadedArr, rDeep2) ← CompactedRegion.read (α := ArrChain) fDeep2 #[]
  verifyArrChain loadedArr depth
  rDeep2.free
  IO.FS.removeFile fDeep2

  let listDepth := 100000
  let mut xs : List Nat := []
  for i in [:listDepth] do
    xs := i :: xs
  let _ ← CompactedRegion.save fDeep3 `DeepList xs #[] none
  let (loadedXs, rDeep3) ← CompactedRegion.read (α := List Nat) fDeep3 #[]
  let mut curXs := loadedXs
  let mut k := listDepth
  while k > 0 do
    k := k - 1
    match curXs with
    | head :: tail =>
      unless head == k do
        throw <| IO.userError s!"List mismatch at {k}: got {head}"
      curXs := tail
    | [] => throw <| IO.userError s!"unexpected [] at {k}"
  unless curXs.isEmpty do
    throw <| IO.userError "expected [] at end of List"
  rDeep3.free
  IO.FS.removeFile fDeep3

  IO.println "ok"

end
