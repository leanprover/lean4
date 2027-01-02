module

public meta import Lean
import Lean.Kernel.VM

/-!
Comprehensive tests for native `Array`, `Vector`, `ByteArray`, and `String` literal and primitive
acceleration in `Lean.Kernel.VM`:
- `Array` creation, indexing, `getD` call-by-name short-circuiting, persistent `set` /
  `setIfInBounds` / `set!` / `push` / `pop` / `swap` / `swapIfInBounds`, slicing, concatenation,
  structural equality, and `Eq.rec` transport across representations.
- Non-linear persistent `Array` aliasing (`RC ≥ 2`) across multi-block 32-way `PArray` trie
  boundaries (tail flush, interior block updates, and tail underflow on `pop`).
- Large syntactic `List`, `Array`, and `Vector` literals (> 32 elements), covering both
  compile-time constant folding and dynamic `Code.list` / `Code.array` runtime evaluation.
- `Vector` operations backed by zero-copy `isVec` flag transitions.
- `ByteArray` literals (`Expr.lit (.byteArrayVal ...)` as well as `ByteArray.mk #[...]`),
  `ByteArray.size`, `ByteArray.getAsNat!`, indexing, slicing, concatenation, equality, and `Eq.rec`.
- `String` literals (ASCII, multi-byte UTF-8 Unicode, and > 32-byte multi-block literals),
  `utf8ByteSize`, `toList`, `fromUTF8?`, `++`, `==`, `<`, `compare`, and `Eq.rec` transport.
- Associative collections (`Std.TreeMap String Nat` and a 64-bucket persistent `Array`-backed hash
  table) plus tight VM step-budget verification on a persistent `Array UInt32` workload.
-/

open Lean Lean.Kernel
open Lean.Kernel.VM hiding PArray

-- 1. Core `Array` operations and `Array.getD` call-by-name short-circuiting.
def arrayOpsCheck : Bool :=
  let empty0 : Array Nat := #[]
  let empty1 : Array Nat := Array.empty
  let empty2 : Array Nat := Array.mkEmpty 16
  let empty3 : Array Nat := Array.emptyWithCapacity 64
  let rep5 := Array.replicate 5 42
  let rep40 := Array.replicate 40 7
  let a := #[10, 20, 30, 40]
  let fromList := [1, 2, 3, 4].toArray
  let inBoundsGet := if h : 2 < a.size then a[2]'h == 30 else false
  let set1 := if h : 1 < a.size then a.set 1 25 h else a
  let swapped :=
    if h0 : 0 < a.size then
      if h3 : 3 < a.size then a.swap 0 3 h0 h3 else a
    else a
  (empty0.size == 0) && empty1.isEmpty && (empty2.size == 0) && (empty3.size == 0) &&
  ((Array.replicate 0 9).isEmpty) &&
  (rep5.toList == [42, 42, 42, 42, 42]) &&
  (rep40.size == 40) && (rep40[0]? == some 7) && (rep40[39]? == some 7) && (rep40[40]? == none) &&
  ((Array.mk [10, 20, 30])[1]! == 20) &&
  (fromList.toList == [1, 2, 3, 4]) &&
  inBoundsGet &&
  (a[0]? == some 10) && (a[3]? == some 40) && (a[4]? == none) &&
  (a[2]! == 30) && (a[99]! == 0) &&
  (a.getD 1 999 == 20) && (a.getD 4 999 == 999) &&
  (set1.toList == [10, 25, 30, 40]) &&
  ((a.setIfInBounds 2 35).toList == [10, 20, 35, 40]) &&
  ((a.setIfInBounds 10 99).toList == [10, 20, 30, 40]) &&
  ((a.set! 3 45).toList == [10, 20, 30, 45]) &&
  ((a.set! 9 99).toList == [10, 20, 30, 40]) &&
  (((a.push 50).push 60).pop.toList == [10, 20, 30, 40, 50]) &&
  (empty0.pop.size == 0) &&
  (swapped.toList == [40, 20, 30, 10]) &&
  ((a.swapIfInBounds 1 2).toList == [10, 30, 20, 40]) &&
  ((a.swapIfInBounds 1 99).toList == [10, 20, 30, 40]) &&
  ((a.swapIfInBounds 99 1).toList == [10, 20, 30, 40]) &&
  ((a.swapIfInBounds 2 2).toList == [10, 20, 30, 40]) &&
  ((#[0, 1, 2, 3, 4, 5].extract 1 4) == #[1, 2, 3]) &&
  ((#[1, 2] ++ #[3, 4, 5]) == #[1, 2, 3, 4, 5]) &&
  decide (#[1, 2, 3] = Array.mk [1, 2, 3]) &&
  decide (#[1, 2, 3] ≠ #[1, 2, 4])

opaque mysteryDefault : Nat := 123

-- In bounds: CBN `Array.getD` never evaluates `v₀`, so this must evaluate to `.true`.
def arrayGetDShortCircuitHit : Bool :=
  #[42, 99].getD 0 mysteryDefault == 42

-- Out of bounds: evaluates `mysteryDefault` (opaque), so the VM must return `.undef`.
def arrayGetDShortCircuitMiss : Bool :=
  #[42, 99].getD 5 mysteryDefault == 123

-- Non-reflexivity `Eq.rec` transport across an updated `PArray` and `Array.mk [...]`.
theorem arrayTransportEq : (#[10, 99, 30].setIfInBounds 1 20).push 40 = Array.mk [10, 20, 30, 40] := by
  decide

def arrayTransportCheck : Bool :=
  let P : Array Nat → Type := fun xs => Fin (xs.size + 1)
  let v : P ((#[10, 99, 30].setIfInBounds 1 20).push 40) := ⟨3, by decide⟩
  let w : P (Array.mk [10, 20, 30, 40]) := Eq.rec (motive := fun y _ => P y) v arrayTransportEq
  w.val == 3

-- 2. Non-linear persistent `Array` aliasing across multi-block 32-element `PArray` boundaries.
def buildRange : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | k + 1, i, acc => buildRange k (i + 1) (acc.push i)

def pushMany : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | k + 1, v, acc => pushMany k (v + 1) (acc.push v)

def popMany : Nat → Array Nat → Array Nat
  | 0, acc => acc
  | k + 1, acc => popMany k acc.pop

def persistentAliasCheck : Bool :=
  -- 100 elements = 3 full 32-element trie blocks (0..31, 32..63, 64..95) + 4-element tail (96..99).
  let base := buildRange 100 0 #[]
  -- Branch 1: mutate block 0, block 1, and tail.
  let b1 := ((base.setIfInBounds 0 900).setIfInBounds 35 935).setIfInBounds 98 998
  -- Branch 2: mutate block 0 differently, swap across block 0 & block 2, and push 31 elements
  -- to flush the tail into block 3 and start a new tail.
  let b2 := pushMany 31 100 ((base.setIfInBounds 0 800).swapIfInBounds 5 70)
  -- Branch 3: pop 5 elements (100 → 95), crossing the tail-underflow boundary so block 2
  -- becomes the new tail and shrinks by 1.
  let b3 := popMany 5 base
  -- Branch 4: pop all 100 elements back down to empty and push fresh values.
  let b4 := (popMany 100 base).push 777
  -- Original `base` must remain completely uncorrupted:
  (base.size == 100) &&
  (base[0]! == 0) && (base[5]! == 5) && (base[31]! == 31) && (base[32]! == 32) &&
  (base[35]! == 35) && (base[63]! == 63) && (base[64]! == 64) && (base[70]! == 70) &&
  (base[95]! == 95) && (base[96]! == 96) && (base[98]! == 98) && (base[99]! == 99) &&
  -- `b1` checks:
  (b1.size == 100) && (b1[0]! == 900) && (b1[35]! == 935) && (b1[98]! == 998) &&
  (b1[5]! == 5) && (b1[70]! == 70) && (b1[99]! == 99) &&
  -- `b2` checks:
  (b2.size == 131) && (b2[0]! == 800) && (b2[5]! == 70) && (b2[70]! == 5) &&
  (b2[35]! == 35) && (b2[99]! == 99) && (b2[100]! == 100) && (b2[127]! == 127) && (b2[130]! == 130) &&
  -- `b3` checks:
  (b3.size == 95) && (b3[0]! == 0) && (b3[64]! == 64) && (b3[94]! == 94) && (b3[95]? == none) &&
  -- `b4` checks:
  (b4.size == 1) && (b4[0]! == 777)

-- 3. Large syntactic `List`, `Array`, and `Vector` literals (> 32 elements: folded & dynamic).
def constList70 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
   20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
   30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
   40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
   60, 61, 62, 63, 64, 65, 66, 67, 68, 69]

def constArray70 : Array Nat :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
    40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 61, 62, 63, 64, 65, 66, 67, 68, 69]

def constVec70 : Vector Nat 70 :=
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
     10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
     20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
     30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
     40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
     50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
     60, 61, 62, 63, 64, 65, 66, 67, 68, 69]

def dynList36 (x : Nat) : List Nat :=
  [x + 0, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, x + 8, x + 9,
   x + 10, x + 11, x + 12, x + 13, x + 14, x + 15, x + 16, x + 17,
   x + 18, x + 19, x + 20, x + 21, x + 22, x + 23, x + 24, x + 25,
   x + 26, x + 27, x + 28, x + 29, x + 30, x + 31, x + 32, x + 33,
   x + 34, x + 35]

def dynArray36 (x : Nat) : Array Nat :=
  #[x + 0, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, x + 8, x + 9,
    x + 10, x + 11, x + 12, x + 13, x + 14, x + 15, x + 16, x + 17,
    x + 18, x + 19, x + 20, x + 21, x + 22, x + 23, x + 24, x + 25,
    x + 26, x + 27, x + 28, x + 29, x + 30, x + 31, x + 32, x + 33,
    x + 34, x + 35]

def dynVec36 (x : Nat) : Vector Nat 36 :=
  #v[x + 0, x + 1, x + 2, x + 3, x + 4, x + 5, x + 6, x + 7, x + 8, x + 9,
     x + 10, x + 11, x + 12, x + 13, x + 14, x + 15, x + 16, x + 17,
     x + 18, x + 19, x + 20, x + 21, x + 22, x + 23, x + 24, x + 25,
     x + 26, x + 27, x + 28, x + 29, x + 30, x + 31, x + 32, x + 33,
     x + 34, x + 35]

def foldedLitFastCheck : Bool :=
  (constArray70.size == 70) &&
  (constArray70.getD 0 999 == 0) &&
  (constArray70.getD 69 999 == 69) &&
  (constVec70[68] == 68)

def largeLiteralsCheck : Bool :=
  let dl := dynList36 100
  let da := dynArray36 100
  let dv := dynVec36 100
  (constList70.length == 70) &&
  (constArray70.size == 70) &&
  (constArray70[0]! == 0) && (constArray70[31]! == 31) && (constArray70[32]! == 32) &&
  (constArray70[63]! == 63) && (constArray70[64]! == 64) && (constArray70[69]! == 69) &&
  (constArray70.toList == constList70) &&
  (constVec70.toArray == constArray70) &&
  (constVec70[68] == 68) &&
  (da.size == 36) && (da[0]! == 100) && (da[31]! == 131) && (da[32]! == 132) && (da[35]! == 135) &&
  (da.toList == dl) &&
  (dv.toArray == da) &&
  (dv[34] == 134)

-- 4. `Vector` operations backed by zero-copy `isVec` transitions.
def vectorOpsCheck : Bool :=
  let v0 : Vector Nat 0 := #v[]
  let v := #v[10, 20, 30, 40]
  let vr := Vector.replicate 36 5
  let vSet := v.set 1 25
  let vSetB := v.setIfInBounds 2 35
  let vSetBang := v.set! 3 45
  let vPush := v.push 50
  let vPop := vPush.pop
  let vSwap := v.swap 0 3
  let vSwapB := v.swapIfInBounds 1 2
  (v0.toArray.size == 0) &&
  (vr[0] == 5) && (vr[35] == 5) &&
  (v[2] == 30) && (v[1]? == some 20) && (v[9]? == none) && (v[3]! == 40) &&
  (v.getD 0 99 == 10) && (v.getD 9 99 == 99) &&
  (vSet.toList == [10, 25, 30, 40]) &&
  (vSetB.toList == [10, 20, 35, 40]) &&
  (vSetBang.toList == [10, 20, 30, 45]) &&
  (vPush.toList == [10, 20, 30, 40, 50]) &&
  (vPop == v) &&
  (vSwap.toList == [40, 20, 30, 10]) &&
  (vSwapB.toList == [10, 30, 20, 40]) &&
  ((v ++ #v[50, 60]).toList == [10, 20, 30, 40, 50, 60]) &&
  ((v.extract 1 3).toList == [20, 30]) &&
  decide (v = (#[10, 20, 30, 40]).toVector)

-- 5. `ByteArray` operations (constructed + UTF-8 literal conversion + `Eq.rec` transport).
def byteArrayOpsCheck : Bool :=
  let b0 := ByteArray.empty
  let b1 := ByteArray.emptyWithCapacity 16
  let b := ByteArray.mk #[10, 20, 30, 255]
  let bPush := (b.push 42).push 99
  let bUtf := "Lean4".toUTF8
  let bGet2 := if h : 2 < b.size then b[2]'h == 30 else false
  b0.isEmpty && (b0.size == 0) && (b1.size == 0) &&
  (b.size == 4) && !b.isEmpty &&
  bGet2 &&
  (b.getAsNat! 0 == 10) && (b.getAsNat! 3 == 255) && (b.getAsNat! 4 == 0) && (b.getAsNat! 99 == 0) &&
  (b.get! 1 == 20) && (b.get! 3 == 255) && (b.get! 9 == 0) &&
  (bPush.size == 6) && (bPush.get! 4 == 42) && (bPush.get! 5 == 99) &&
  ((bPush.extract 1 5) == ByteArray.mk #[20, 30, 255, 42]) &&
  ((ByteArray.mk #[1, 2] ++ ByteArray.mk #[3, 4, 5]) == ByteArray.mk #[1, 2, 3, 4, 5]) &&
  (bUtf.size == 5) && (bUtf.get! 0 == 76) && (bUtf.get! 4 == 52) &&
  decide (bUtf = ByteArray.mk #[76, 101, 97, 110, 52]) &&
  decide (b ≠ bPush)

theorem byteArrayTransportEq : "ABC".toUTF8 = ByteArray.mk #[65, 66, 67] := by
  decide

def byteArrayTransportCheck : Bool :=
  let P : ByteArray → Type := fun bs => Fin (bs.size + 1)
  let x : P "ABC".toUTF8 := ⟨2, by decide⟩
  let y : P (ByteArray.mk #[65, 66, 67]) := Eq.rec (motive := fun b _ => P b) x byteArrayTransportEq
  y.val == 2

-- 6. `String` literals (ASCII, Unicode, and > 32-byte multi-block literals) and operations.
def longStringLiteral : String :=
  "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_kernel_vm_array_test!"

def stringOpsCheck : Bool :=
  let empty := ""
  let ascii := "hello"
  let uni := "L∃∀N 🚀"
  let fromChars := String.ofList ['h', 'e', 'l', 'l', 'o']
  let joined := ascii ++ " " ++ "world"
  let decoded := String.fromUTF8? (ByteArray.mk #[111, 107])
  let badUtf8 := String.fromUTF8? (ByteArray.mk #[0xff, 0xfe])
  empty.isEmpty && (empty.utf8ByteSize == 0) &&
  (ascii.utf8ByteSize == 5) &&
  -- 'L'(1) + '∃'(3) + '∀'(3) + 'N'(1) + ' '(1) + '🚀'(4) = 13 UTF-8 bytes
  (uni.utf8ByteSize == 13) &&
  (uni.toUTF8.get! 0 == 76) &&
  (longStringLiteral.utf8ByteSize == 84) &&
  (longStringLiteral.toUTF8.get! 0 == 48) &&
  (longStringLiteral.toUTF8.get! 35 == 122) &&
  (longStringLiteral.toUTF8.get! 83 == 33) &&
  (ascii == fromChars) && (ascii != uni) &&
  (joined == "hello world") && (joined.utf8ByteSize == 11) &&
  ((ascii.push '!') == "hello!") &&
  (decoded == some "ok") && (badUtf8 == none) &&
  decide (ascii = fromChars) &&
  (compare "abc" "abd" == .lt) &&
  (compare "lean" "lean4" == .lt) &&
  (compare longStringLiteral longStringLiteral == .eq)

-- Under `module`, `ByteArray.decidableLT` is not `@[expose]`d (exported as `.axiomInfo` in
-- `Kernel.Environment`), so both `Spec.evalBool` and `VM.evaluate` must return `.undef`.
def unexposedStringLt : Bool :=
  decide ("abc" < "abd")

noncomputable def stringToListCheck : Bool :=
  ("".toList == []) &&
  ("abc".toList == ['a', 'b', 'c']) &&
  ("L∃∀N 🚀".toList.length == 6)

theorem stringTransportEq : "hello" = String.ofList ['h', 'e', 'l', 'l', 'o'] := by
  decide

def stringTransportCheck : Bool :=
  let P : String → Type := fun s => Fin (s.utf8ByteSize + 1)
  let x : P "hello" := ⟨4, by decide⟩
  let y : P (String.ofList ['h', 'e', 'l', 'l', 'o']) :=
    Eq.rec (motive := fun s _ => P s) x stringTransportEq
  y.val == 4

-- 7. Collections: `Std.TreeMap String Nat` and a 64-bucket persistent `Array` hash map.
def treeMapStringCheck : Bool :=
  let keys := ["delta", "alpha", "L∃∀N", "beta", "gamma", "0123456789abcdef0123456789abcdef_long"]
  let m := keys.foldl (init := (∅ : Std.TreeMap String Nat)) fun acc s =>
    acc.insert s s.utf8ByteSize
  let m' := m.insert "alpha" 999
  (m.size == 6) &&
  (m.get? "alpha" == some 5) &&
  (m.get? "L∃∀N" == some 8) &&
  (m.get? "0123456789abcdef0123456789abcdef_long" == some 37) &&
  (m.get? "missing" == none) &&
  (m'.get? "alpha" == some 999) &&
  (m.get? "alpha" == some 5)

structure BucketMap where
  buckets : Array (List (String × Nat))

namespace BucketMap

def mk64 : BucketMap :=
  { buckets := Array.replicate 64 [] }

def hashBytes (b : ByteArray) : Nat :=
  go 0 b.size 5381
where
  go (i : Nat) (fuel : Nat) (h : Nat) : Nat :=
    match fuel with
    | 0 => h
    | fuel' + 1 => go (i + 1) fuel' ((h * 33 + b.getAsNat! i) % 65536)

def bucketIdx (k : String) : Nat :=
  hashBytes k.toUTF8 % 64

def assocInsert (k : String) (v : Nat) : List (String × Nat) → List (String × Nat)
  | [] => [(k, v)]
  | (k', v') :: rest => if k == k' then (k, v) :: rest else (k', v') :: assocInsert k v rest

def assocFind? (k : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k', v') :: rest => if k == k' then some v' else assocFind? k rest

def insert (m : BucketMap) (k : String) (v : Nat) : BucketMap :=
  let idx := bucketIdx k
  let chain := m.buckets.getD idx []
  { buckets := m.buckets.setIfInBounds idx (assocInsert k v chain) }

def find? (m : BucketMap) (k : String) : Option Nat :=
  assocFind? k (m.buckets.getD (bucketIdx k) [])

end BucketMap

def keyFor (i : Nat) : String :=
  String.ofList ['k', Char.ofNat (48 + (i / 10) % 10), Char.ofNat (48 + i % 10)]

def populateBuckets : Nat → Nat → BucketMap → BucketMap
  | 0, _, m => m
  | n + 1, i, m => populateBuckets n (i + 1) (m.insert (keyFor i) (i * 7 + 3))

def bucketMapCheck : Bool :=
  let snap30 := populateBuckets 30 0 BucketMap.mk64
  let full60 := populateBuckets 30 30 snap30
  let updated := (full60.insert "k05" 5555).insert "L∃∀N_key" 4242
  (snap30.find? "k00" == some 3) &&
  (snap30.find? "k05" == some 38) &&
  (snap30.find? "k29" == some 206) &&
  (snap30.find? "k30" == none) &&
  (full60.find? "k05" == some 38) &&
  (full60.find? "k30" == some 213) &&
  (full60.find? "k59" == some 416) &&
  (updated.find? "k05" == some 5555) &&
  (updated.find? "L∃∀N_key" == some 4242) &&
  -- Earlier persistent snapshots must be untouched:
  (full60.find? "k05" == some 38) &&
  (full60.find? "L∃∀N_key" == none) &&
  (snap30.find? "k45" == none)

-- 8. Hot persistent `Array UInt32` ring-buffer benchmark for tight VM step-budget verification.
-- A 128-element array spans 3 full 32-element trie leaves + 1 32-element tail; 400 rounds of
-- indexed reads, updates, and swaps would require > 250,000 list steps without `PArray` primitives.
def arrayMixLoop : Nat → UInt32 → Array UInt32 → Array UInt32
  | 0, _, arr => arr
  | n + 1, acc, arr =>
    let i := (acc.toNat) % 128
    let j := (acc.toNat * 7 + 13) % 128
    let cur := arr.getD i 0
    let acc' := acc * 1664525 + 1013904223 + cur
    let arr' := (arr.setIfInBounds i acc').swapIfInBounds i j
    arrayMixLoop n acc' arr'

def arrayBenchCheck : Bool :=
  let init := Array.replicate 128 (1 : UInt32)
  let out := arrayMixLoop 400 7 init
  (out.size == 128) &&
  (out.getD 0 0 == 261631921) &&
  (out.getD 63 0 == 485982995) &&
  (out.getD 127 0 == 4250387923)

-- Helper used to build raw `Expr.lit (.byteArrayVal ...)` tests directly in `Kernel.Environment`.
def checkRawByteArrayLit (lit : ByteArray) : Bool :=
  (lit.size == 70) &&
  (lit.getAsNat! 0 == 0) &&
  (lit.getAsNat! 31 == 93) &&
  (lit.getAsNat! 32 == 96) &&
  (lit.getAsNat! 69 == 207) &&
  (lit.get! 10 == 30) &&
  ((lit.extract 0 4) == ByteArray.mk #[0, 3, 6, 9])

meta def evalConstFuel (env : Kernel.Environment) (cache : Cache) (declName : Name)
    (fuel : Nat := 16777216) : MetaM (Cache × Run.RunResult) := do
  let (res, c') := evaluate env cache (mkConst declName) (fuel := fuel)
  if res.answer != .true then
    throwError "expected .true for {declName}, got {res.answer} (reason={res.reason}, steps={res.stepsUsed})"
  return (c', res)

#eval show MetaM Unit from do
  let env ← getEnv
  let kenv := env.toKernelEnv
  -- Sanity-check all predicates first (using `Spec.evalBool` for the two predicates that
  -- deliberately exercise out-of-bounds `!` operators so the C runtime does not print panic
  -- backtraces to stderr):
  unless Spec.evalBool kenv (mkConst ``arrayOpsCheck) 65536 65536 == .true &&
      Spec.evalBool kenv (mkConst ``byteArrayOpsCheck) 65536 65536 == .true &&
      arrayGetDShortCircuitHit && arrayTransportCheck &&
      persistentAliasCheck && largeLiteralsCheck && vectorOpsCheck &&
      byteArrayTransportCheck && stringOpsCheck &&
      stringTransportCheck && treeMapStringCheck && bucketMapCheck &&
      arrayBenchCheck do
    throwError "a test predicate evaluated to false!"
  let c₀ : Cache := {}
  let (c₁, rArr) ← evalConstFuel kenv c₀ ``arrayOpsCheck (fuel := 4096)
  unless c₁.stdArray do
    throwError "expected Cache.stdArray = true on standard Init environment"
  unless rArr.stepsUsed ≤ 2000 do
    throwError "arrayOpsCheck took too many steps: {rArr.stepsUsed}"
  let (c₂, _) ← evalConstFuel kenv c₁ ``arrayGetDShortCircuitHit (fuel := 256)
  let (rMiss, c₃) := evaluate kenv c₂ (mkConst ``arrayGetDShortCircuitMiss)
  if rMiss.answer != .undef then
    throwError "arrayGetDShortCircuitMiss expected .undef, got {rMiss.answer}"
  let (c₄, _) ← evalConstFuel kenv c₃ ``arrayTransportCheck (fuel := 2048)
  let (c₅, rAlias) ← evalConstFuel kenv c₄ ``persistentAliasCheck (fuel := 8192)
  unless rAlias.stepsUsed ≤ 3000 do
    throwError "persistentAliasCheck took too many steps: {rAlias.stepsUsed}"
  let (c₆, rFold) ← evalConstFuel kenv c₅ ``foldedLitFastCheck (fuel := 256)
  unless rFold.stepsUsed ≤ 80 do
    throwError "foldedLitFastCheck was not constant-folded (steps: {rFold.stepsUsed})"
  let (c₆, rLit) ← evalConstFuel kenv c₆ ``largeLiteralsCheck (fuel := 8192)
  unless rLit.stepsUsed ≤ 4000 do
    throwError "largeLiteralsCheck took too many steps: {rLit.stepsUsed}"
  let (c₇, _) ← evalConstFuel kenv c₆ ``vectorOpsCheck (fuel := 4096)
  let (c₈, _) ← evalConstFuel kenv c₇ ``byteArrayOpsCheck (fuel := 4096)
  let (c₉, _) ← evalConstFuel kenv c₈ ``byteArrayTransportCheck (fuel := 2048)
  let (c₁₀, _) ← evalConstFuel kenv c₉ ``stringOpsCheck (fuel := 16384)
  let (rUnexp, c₁₀) := evaluate kenv c₁₀ (mkConst ``unexposedStringLt)
  if rUnexp.answer != .undef then
    throwError "unexposedStringLt expected .undef under `module`, got {rUnexp.answer}"
  let (c₁₁, _) ← evalConstFuel kenv c₁₀ ``stringToListCheck (fuel := 8192)
  let (c₁₂, _) ← evalConstFuel kenv c₁₁ ``stringTransportCheck (fuel := 4096)
  let (c₁₃, _) ← evalConstFuel kenv c₁₂ ``treeMapStringCheck (fuel := 32768)
  let (c₁₄, _) ← evalConstFuel kenv c₁₃ ``bucketMapCheck (fuel := 65536)
  let (_, rBench) ← evalConstFuel kenv c₁₄ ``arrayBenchCheck (fuel := 20000)
  unless rBench.stepsUsed ≤ 12000 do
    throwError "arrayBenchCheck took too many steps: {rBench.stepsUsed}"
  -- Direct `Expr.lit (.byteArrayVal ...)` (> 32 bytes, spanning multi-block `PArray`) test:
  let rawBytes : ByteArray := Id.run do
    let mut bs := ByteArray.emptyWithCapacity 70
    for i in [0:70] do
      bs := bs.push (UInt8.ofNat ((i * 3) % 256))
    return bs
  let rawExpr : Expr := mkApp (mkConst ``checkRawByteArrayLit) (.lit (.byteArrayVal rawBytes))
  let (rRaw, _) := evaluate kenv c₁₄ rawExpr (fuel := 2048)
  if rRaw.answer != .true then
    throwError "raw Expr.lit (.byteArrayVal ...) expected .true, got {rRaw.answer} (reason={rRaw.reason})"
  unless rRaw.stepsUsed ≤ 300 do
    throwError "raw Expr.lit (.byteArrayVal ...) took too many steps: {rRaw.stepsUsed}"

/-- info: 'Lean.Kernel.VM.evaluate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Kernel.VM.evaluate_sound
