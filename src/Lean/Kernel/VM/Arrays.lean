/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
import Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Spec

/-! Compact array and string representations and their constructor views. -/

public section
namespace Lean.Kernel.VM
open Lean

-- Bound allocations requested by a single instruction, including replication of a small input.
private def maxItems := 1048576

private def listOfArray (xs : Array Value) : Value :=
  xs.foldr (fun x tail => .ctor ``List.cons 1 #[x, tail]) (.ctor ``List.nil 0 #[])

private def arrayOfList (v : Value) (acc : Array Value := #[]) : Value :=
  match v.consView with
  | .ctor ``List.nil _ _ => .array acc
  | .ctor ``List.cons _ xs =>
    if _h : acc.size < maxItems then arrayOfList xs[1]! (acc.push xs[0]!)
    else .stuck ``Array.mk
  | _ => .stuck ``Array.mk
termination_by maxItems - acc.size
decreasing_by simp; omega

private def pack (xs : Array Value) : Value := Id.run do
  let mut bs := ByteArray.emptyWithCapacity xs.size
  for x in xs do
    let .nat b := x | return .stuck ``ByteArray.mk
    if b ≥ 256 then return .stuck ``ByteArray.mk
    bs := bs.push b.toUInt8
  return .bytes bs

private def unpack (b : ByteArray) : Array Value :=
  b.data.map fun x => .nat x.toNat

/-- Cases and raw projections must see the same data as the primitive operations. -/
def arrayFields? (s : Name) (v : Value) : Option (Name × Array Value) :=
  match s, v with
  | ``Vector, .array _ => some (``Vector.mk, #[v, .erased])
  | ``Array, .array xs => some (``Array.mk, #[listOfArray xs])
  | ``ByteArray, .bytes bs => some (``ByteArray.mk, #[.array (unpack bs)])
  | ``String, .str t => some (``String.ofByteArray, #[.bytes t.toUTF8, .erased])
  | _, _ => none

private def char (c : Char) : Value := .ctor ``Char.mk 0 #[.nat c.toNat, .erased]

private def char? (x : Value) : Option Char := do
  let .ctor ``Char.mk _ fs := x | none
  let .nat n := fs[0]! | none
  guard n.IsValidChar
  return Char.ofNat n

private def stringOfList (xs : Value) : Value := Id.run do
  let .array xs := arrayOfList xs | return .stuck ``String.ofList
  let mut s := ""
  for x in xs do
    let some c := char? x | return .stuck ``String.ofList
    s := s.push c
  return .str s

private def prim (arity mask : Nat) (f : Array Value → Value) : Option Prim :=
  some (.general arity mask f)

-- A saturated call forwards a single argument. Partial applications use the same table.
private def identityArg? (n : Name) : Option (Nat × Nat) :=
  match n with
  | ``Array.markLinear | ``Array.toVector => some (2, 1)
  | ``Array.propagateMark => some (4, 3)
  | ``Vector.mk => some (4, 2)
  | ``Vector.toArray | ``Vector.markLinear => some (3, 2)
  | ``Vector.size => some (3, 1)
  | ``Vector.cast => some (5, 4)
  | ``Vector.propagateMark => some (6, 5)
  | ``ByteArray.markLinear | ``String.markLinear => some (1, 0)
  | ``ByteArray.propagateMark | ``String.propagateMark => some (2, 1)
  | _ => none

private def literal (k : Nat) : Option Prim :=
  prim (k+1) (2^(k+1)-2) fun a => .array (a.extract 1 a.size)

private def readAt (name : Name) (arity offset : Nat) : Option Prim :=
  some (.read arity offset fun a i =>
    match a, i with
    | .array xs, .nat i => if h : i < xs.size then xs[i] else .stuck name
    | _, _ => .stuck name)

private def writeAt (name : Name) (arity offset : Nat) (proof := false) : Option Prim :=
  prim arity (7 <<< offset) fun a =>
    match a[offset]!, a[offset+1]! with
    | .array xs, .nat i =>
      let ys := xs.setIfInBounds i a[offset+2]!
      if proof then (if i < xs.size then .array ys else .stuck name) else .array ys
    | _, _ => .stuck name

-- Chunk.Layout identifies every exposed constructor as List.nil or
-- List.cons. The tag and arity suffice even across a packed prefix.
private def listLength (xs : Value) (n : Nat := 0) : Value :=
  match xs with
  | .chunk vs i tail =>
    if i < vs.size && n + (vs.size-i) ≤ maxItems then listLength tail (n + (vs.size-i))
    else .stuck ``List.length
  | .ctor _ 0 fields => if fields.isEmpty then .nat n else .stuck ``List.length
  | .ctor _ 1 fields =>
    if h : n < maxItems ∧ fields.size = 2 then
      listLength fields[1] (n+1)
    else .stuck ``List.length
  | _ => .stuck ``List.length
termination_by maxItems - n
decreasing_by all_goals first | omega | (simp_all; omega)

private def dropList (xs : @& Value) : Nat → Value
  | 0 => xs
  | i+1 => match xs with
    | .chunk vs j tail =>
      if j+i+1 < vs.size then .chunk vs (j+i+1) tail
      else if j+i+1 = vs.size then tail
      else if j < vs.size then dropList tail (i+1-(vs.size-j))
      else .stuck ``List
    | .ctor _ 1 fields =>
      if h : fields.size = 2 then dropList fields[1] i else .stuck ``List.drop
    | .ctor _ 0 fields => if fields.isEmpty then xs else .stuck ``List.drop
    | _ => .stuck ``List.drop

termination_by i => i
decreasing_by all_goals omega

private def reverseInto (xs acc : Value) (n : Nat) (vs : Array Value) : Value :=
  match xs.consView with
  | .ctor ``List.nil .. => if vs.isEmpty then acc else .chunk vs.reverse 0 acc
  | .ctor ``List.cons _ fields =>
    match n with
    | 0 => .stuck ``List.reverseAux
    | n+1 => reverseInto fields[1]! acc n (vs.push fields[0]!)
  | _ => .stuck ``List.reverseAux

private def reverseList (xs acc : Value) (fuel := maxItems) : Value :=
  reverseInto xs acc fuel #[]

private def copies (x : Value) : Nat → Value → Value
  | 0, acc => acc
  | k+1, acc => copies x k (.ctor ``List.cons 1 #[x, acc])

private theorem copies_eq (x : Value) (n : Nat) (tail : Value) :
    copies x n tail =
      (List.replicate n x).foldr (fun y ys => .ctor ``List.cons 1 #[y, ys]) tail := by
  induction n generalizing tail with
  | zero => rfl
  | succ n ih =>
    rw [copies, ih, List.replicate_succ', List.foldr_append]
    rfl

private def arrayPrim? (n : Name) : Option Prim :=
  match n with
  | ``List.append => some (.ternary 6 fun _ xs ys => Selector.append xs ys)
  | ``List.take => some (.ternary 6 fun _ k xs =>
    match k with
    | .nat i => Selector.take i xs
    | _ => .stuck n)
  | ``List.replicate => prim 3 6 fun a =>
    match a[1]! with
    | .nat k => if k ≤ maxItems then copies a[2]! k (.ctor ``List.nil 0 #[]) else .stuck n
    | _ => .stuck n
  | ``List.length => prim 2 2 fun a => listLength a[1]!
  | ``List.drop => prim 3 6 fun a =>
    match a[1]! with
    | .nat i => dropList a[2]! i
    | _ => .stuck n
  | ``List.reverseAux => some (.ternary 6 fun _ xs acc => reverseList xs acc)
  | ``List.get => some (.ternary 6 fun _ xs i =>
    match i with
    | .nat k => match (dropList xs k).consView with
      | .ctor ``List.cons _ fields => fields[0]!
      | _ => .stuck n
    | _ => .stuck n)
  | ``List.get?Internal => some (.ternary 6 fun _ xs i =>
    match i with
    | .nat k => match (dropList xs k).consView with
      | .ctor ``List.cons _ fields => .ctor ``Option.some 1 #[fields[0]!]
      | .ctor ``List.nil .. => .ctor ``Option.none 0 #[]
      | _ => .stuck n
    | _ => .stuck n)
  | ``List.getD => prim 4 14 fun a =>
    match a[2]! with
    | .nat i => match (dropList a[1]! i).consView with
      | .ctor ``List.cons _ fields => fields[0]!
      | .ctor ``List.nil .. => a[3]!
      | _ => .stuck n
    | _ => .stuck n
  | ``Array.mk | ``List.toArray => prim 2 2 fun a => arrayOfList a[1]!
  | ``Array.toList => prim 2 2 fun a =>
    match a[1]! with
    | .array xs => listOfArray xs
    | _ => .stuck n
  | ``Array.empty | ``Array.mkArray0 => prim 1 0 fun _ => .array #[]
  | ``Array.mkEmpty | ``Array.emptyWithCapacity => prim 2 0 fun _ => .array #[]
  | ``Array.mkArray1 => literal 1
  | ``Array.mkArray2 => literal 2
  | ``Array.mkArray3 => literal 3
  | ``Array.mkArray4 => literal 4
  | ``Array.mkArray5 => literal 5
  | ``Array.mkArray6 => literal 6
  | ``Array.mkArray7 => literal 7
  | ``Array.mkArray8 => literal 8
  | ``Array.size => prim 2 2 fun a =>
    match a[1]! with
    | .array xs => .nat xs.size
    | _ => .stuck n
  | ``Array.getInternal | ``Array.uget => readAt n 4 1
  | ``Array.getD => prim 4 14 fun a =>
    match a[1]!, a[2]! with
    | .array xs, .nat i => xs.getD i a[3]!
    | _, _ => .stuck n
  | ``Array.get!Internal => prim 4 14 fun a =>
    match a[2]!, a[3]! with
    | .array xs, .nat i =>
      if h : i < xs.size then xs[i]
      else match a[1]! with
        | .ctor ``Inhabited.mk _ fs => fs[0]!
        | _ => .stuck n
    | _, _ => .stuck n
  | ``Array.set! | ``Array.setIfInBounds => writeAt n 4 1
  | ``Array.set | ``Array.uset => writeAt n 5 1 (proof := true)
  | ``Array.swap | ``Array.swapIfInBounds => prim (if n == ``Array.swap then 6 else 4) 14 fun a =>
    match a[1]!, a[2]!, a[3]! with
    | .array xs, .nat i, .nat j =>
      if h : i < xs.size ∧ j < xs.size then .array (xs.swap i j h.1 h.2)
      else if n == ``Array.swap then .stuck n else .array xs
    | _, _, _ => .stuck n
  | ``Array.replicate | ``Vector.replicate => prim 3 6 fun a =>
    match a[1]! with
    | .nat k => if k ≤ maxItems then .array (.replicate k a[2]!) else .stuck n
    | _ => .stuck n
  | ``Array.push => prim 3 6 fun a =>
    match a[1]! with
    | .array xs => if xs.size < maxItems then .array (xs.push a[2]!) else .stuck n
    | _ => .stuck n
  | ``Array.pop => prim 2 2 fun a =>
    match a[1]! with
    | .array xs => .array xs.pop
    | _ => .stuck n
  | ``Array.append | ``Array.appendCore => prim 3 6 fun a =>
    match a[1]!, a[2]! with
    | .array xs, .array ys => if xs.size + ys.size ≤ maxItems then .array (xs ++ ys) else .stuck n
    | _, _ => .stuck n
  | ``Array.extract => prim 4 14 fun a =>
    match a[1]!, a[2]!, a[3]! with
    | .array xs, .nat i, .nat j => .array (xs.extract i j)
    | _, _, _ => .stuck n
  | ``Vector.get => readAt n 4 2
  | ``Vector.uget => readAt n 5 2
  | ``Vector.set! | ``Vector.setIfInBounds => writeAt n 5 2
  | ``Vector.set => writeAt n 6 2 (proof := true)
  | _ => none

private def bytes1 (n : Name) (f : ByteArray → Value) : Option Prim :=
  prim 1 1 fun a => match a[0]! with
    | .bytes bs => f bs
    | _ => .stuck n

private def bytes2 (n : Name) (f : ByteArray → ByteArray → Value) : Option Prim :=
  prim 2 3 fun a => match a[0]!, a[1]! with
    | .bytes xs, .bytes ys => f xs ys
    | _, _ => .stuck n

private def bytePrim? (n : Name) : Option Prim :=
  match n with
  | ``ByteArray.mk => prim 1 1 fun a =>
    match a[0]! with
    | .array xs => pack xs
    | _ => .stuck n
  | ``ByteArray.data => bytes1 n fun b => .array (unpack b)
  | ``ByteArray.empty => prim 0 0 fun _ => .bytes .empty
  | ``ByteArray.emptyWithCapacity => prim 1 0 fun _ => .bytes .empty
  | ``ByteArray.size => bytes1 n fun b => .nat b.size
  | ``ByteArray.toList => bytes1 n fun b => listOfArray (unpack b)
  | ``ByteArray.get | ``ByteArray.uget | ``ByteArray.get! | ``ByteArray.getAsNat! =>
    let checked := n == ``ByteArray.get || n == ``ByteArray.uget
    prim (if checked then 3 else 2) 3 fun a =>
      match a[0]!, a[1]! with
      | .bytes bs, .nat i =>
        if h : i < bs.size then .nat bs[i].toNat
        else if checked then .stuck n else .nat 0
      | _, _ => .stuck n
  | ``ByteArray.set | ``ByteArray.uset | ``ByteArray.set! =>
    prim (if n == ``ByteArray.set! then 3 else 4) 7 fun a =>
      match a[0]!, a[1]!, a[2]! with
      | .bytes bs, .nat i, .nat x =>
        if x ≥ 256 then .stuck n
        else if h : i < bs.size then .bytes (bs.set i x.toUInt8 h)
        else if n == ``ByteArray.set! then .bytes bs else .stuck n
      | _, _, _ => .stuck n
  | ``ByteArray.push => prim 2 3 fun a =>
    match a[0]!, a[1]! with
    | .bytes bs, .nat x =>
      if x < 256 && bs.size < maxItems then .bytes (bs.push x.toUInt8) else .stuck n
    | _, _ => .stuck n
  | ``ByteArray.extract => prim 3 7 fun a =>
    match a[0]!, a[1]!, a[2]! with
    | .bytes bs, .nat i, .nat j => .bytes (bs.extract (min i bs.size) (min j bs.size))
    | _, _, _ => .stuck n
  | ``ByteArray.copySlice => prim 6 31 fun a =>
    match a[0]!, a[1]!, a[2]!, a[3]!, a[4]! with
    | .bytes src, .nat i, .bytes dst, .nat j, .nat k =>
      let k := min k (src.size - i)
      let j := min j dst.size
      if j + k > maxItems then .stuck n
      else .bytes (src.copySlice (min i src.size) dst j k)
    | _, _, _, _, _ => .stuck n
  | ``ByteArray.append | ``ByteArray.fastAppend => bytes2 n fun xs ys =>
    if xs.size + ys.size ≤ maxItems then .bytes (xs ++ ys) else .stuck n
  | ``ByteArray.beq => bytes2 n fun xs ys => .bool (xs == ys)
  | ``ByteArray.decEq => bytes2 n fun xs ys => .dec (xs == ys)
  | ``ByteArray.decidableLT => bytes2 n fun xs ys => .dec (decide (xs < ys))
  | ``ByteArray.compare => some (.binary fun x y => match x, y with
    | .bytes s, .bytes t => .ordering (compare s t)
    | _, _ => .stuck n)
  | _ => none

private def str1 (n : Name) (f : String → Value) : Option Prim :=
  prim 1 1 fun a => match a[0]! with
    | .str s => f s
    | _ => .stuck n

private def str2 (n : Name) (f : String → String → Value) : Option Prim :=
  prim 2 3 fun a => match a[0]!, a[1]! with
    | .str s, .str t => f s t
    | _, _ => .stuck n

private def stringPrim? (n : Name) : Option Prim :=
  match n with
  | ``Char.ofNat => prim 1 1 fun a =>
    match a[0]! with
    | .nat x => char (Char.ofNat x)
    | _ => .stuck n
  | ``String.toByteArray | ``String.toUTF8 => str1 n fun s => .bytes s.toUTF8
  | ``String.ofByteArray | ``String.fromUTF8 => prim 2 1 fun a =>
    match a[0]! with
    | .bytes bs => match String.fromUTF8? bs with
      | some s => .str s
      | none => .stuck n
    | _ => .stuck n
  | ``String.utf8ByteSize => str1 n fun s => .nat s.utf8ByteSize
  | ``String.length => str1 n fun s => .nat s.length
  | ``String.getUTF8Byte => prim 3 3 fun a =>
    match a[0]!, a[1]! with
    | .str s, .ctor ``String.Pos.Raw.mk _ fs =>
      match fs[0]! with
      | .nat i => if h : i < s.utf8ByteSize then .nat (s.getUTF8Byte ⟨i⟩ h).toNat else .stuck n
      | _ => .stuck n
    | _, _ => .stuck n
  | ``String.ofList => prim 1 1 fun a => stringOfList a[0]!
  | ``String.toList => str1 n fun s => listOfArray (s.toList.toArray.map char)
  | ``String.push => prim 2 3 fun a =>
    match a[0]!, char? a[1]! with
    | .str s, some c => if s.utf8ByteSize < maxItems then .str (s.push c) else .stuck n
    | _, _ => .stuck n
  | ``String.append => str2 n fun s t =>
    if s.utf8ByteSize + t.utf8ByteSize ≤ maxItems then .str (s ++ t) else .stuck n
  | ``String.decEq => str2 n fun s t =>
    -- The equal branch transports across the two byte lists. Spec.sameData
    -- visits List.nil and five constructors per byte.
    if s == t then
      if 5 * s.utf8ByteSize < Kernel.VM.Spec.maxDataChecks then .dec true else .stuck n
    else .dec false
  | ``String.decidableLT => str2 n fun s t => .dec (decide (s < t))
  | ``String.decLE => str2 n fun s t => .dec (decide (s ≤ t))
  | ``String.compare => some (.binary fun x y => match x, y with
    | .str s, .str t => .ordering (compare s t)
    | _, _ => .stuck n)
  | _ => none

def array? (n : Name) : Option Prim :=
  if let some (arity, i) := identityArg? n then
    prim arity (1 <<< i) fun a => a[i]!
  else arrayPrim? n <|> bytePrim? n <|> stringPrim? n

end Lean.Kernel.VM
