/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.ByteArray.Lemmas
public import Init.Data.ByteArray.Extra
public import Init.Data.ByteArray.Wide
public import Init.Data.String.Defs
public import Init.Data.Ord.Basic
public import Init.Data.UInt.Log2
public import Init.Data.UInt.Wide
public import Init.Data.UInt.Basic
public import Init.Data.Repr
public import Init.Data.Array.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import Init.Data.Array.Extract
public import Init.Omega
public import Init.ByCases
public import Init.Data.UInt.Lemmas
public import Init.Data.UInt.Bitwise
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Array.Lemmas
public import Init.Data.String.Length
public import Init.While

/-!
# Big natural numbers: representation and basic operations

The `BigNat` type, comparison, addition, subtraction, shifts, bitwise operations, single-digit
operations, bit queries, and decimal parsing and printing. See `Init.Data.Nat.Big` for the
representation and the constraints on these definitions.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big


/--
The largest byte size of a `BigNat`, `2 ^ (System.Platform.numBits - 4)`, chosen so that the bit
offsets of a `BigNat` fit in a `USize` (`maxBytes_lt`).

Both values fit in a scalar on their platform, so evaluating `maxBytes` never creates a big `Nat`,
which would call back into this module.
-/
@[inline, expose] public def maxBytes : Nat :=
  if System.Platform.numBits = 64 then 2 ^ 60 else 2 ^ 28

public theorem maxBytes_eq : maxBytes = 2 ^ (System.Platform.numBits - 4) := by
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

public theorem maxBytes_lt : maxBytes * 8 < USize.size := by
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, this, h]

public theorem one_le_maxBytes : 1 ≤ maxBytes := by rw [maxBytes_eq]; exact Nat.one_le_two_pow

public theorem maxBytes_mod_eight : maxBytes % 8 = 0 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

/--
A natural number as little-endian 64-bit digits in `bytes`. The bytes may end in one byte past the
last digit, which is not part of the number: the sign byte of a negative big `Int`.
-/
public structure BigNat where
  bytes : ByteArray
  size_mod : bytes.size % 8 ≤ 1
  size_le : bytes.size ≤ maxBytes + 1

public theorem toNat_succ_of_lt {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := USize.toNat_lt_size n
  rw [USize.toNat_add, USize.toNat_one, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]

public theorem toNat_succ_of_lt_size {x : USize} (h : x.toNat + 1 < USize.size) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

public theorem toNat_pred {i : USize} (h : 0 < i.toNat) : (i - 1).toNat = i.toNat - 1 := by
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by simp; omega)), USize.toNat_one]

public theorem not_lt_toNat {i n : USize} (h : ¬ i < n) : n.toNat ≤ i.toNat := by
  have : ¬ i.toNat < n.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
  omega

namespace BigNat

/-- The number of digits. -/
@[expose] public def n (a : BigNat) : Nat := a.bytes.size / 8

public theorem n_mul_eight_le (a : BigNat) : a.n * 8 ≤ a.bytes.size := by
  simp only [n]; omega

public theorem size_le_n_mul_eight (a : BigNat) : a.bytes.size ≤ a.n * 8 + 1 := by
  have := a.size_mod; simp only [n]; omega

public theorem n_le (a : BigNat) : a.n * 8 ≤ maxBytes := by
  have := a.n_mul_eight_le; have := a.size_le; have := maxBytes_mod_eight; omega

public theorem three_toNat_mod : (3 : USize).toNat % System.Platform.numBits = 3 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

public theorem bytes_usize_toNat (a : BigNat) : a.bytes.usize.toNat = a.bytes.size := by
  have := maxBytes_lt
  have := a.size_le
  have := one_le_maxBytes
  exact USize.toNat_ofNat_of_lt' (by omega)

/-- The digit count, for loops. -/
@[inline, expose] public def usize (a : BigNat) : USize := a.bytes.usize >>> 3

public theorem usize_toNat (a : BigNat) : a.usize.toNat = a.n := by
  rw [usize, USize.toNat_shiftRight, three_toNat_mod, bytes_usize_toNat, Nat.shiftRight_eq_div_pow]
  rfl

public theorem shiftLeft_toNat (i : USize) (h : i.toNat * 8 < USize.size) :
    (i <<< 3).toNat = i.toNat * 8 := by
  rw [USize.toNat_shiftLeft, three_toNat_mod, Nat.shiftLeft_eq, ← USize.size_eq_two_pow,
    Nat.mod_eq_of_lt (by omega)]

public theorem offset_toNat {a : BigNat} {i : USize} (h : i.toNat < a.n) : (i <<< 3).toNat = i.toNat * 8 := by
  have h1 := maxBytes_lt
  have h2 := a.n_le
  exact shiftLeft_toNat i (by omega)

public theorem offset_ok {a : BigNat} {i : USize} (h : i.toNat < a.n) :
    (i <<< 3).toNat + 8 ≤ a.bytes.size := by
  rw [offset_toNat h]; have := a.n_mul_eight_le; omega

/-- Digit `i`. -/
@[inline, expose] public def get (a : BigNat) (i : USize) (h : i.toNat < a.n) : UInt64 :=
  a.bytes.ugetUInt64LE (i <<< 3) (offset_ok h)

public theorem size_usetUInt64LE (b : ByteArray) (i : USize) (v : UInt64) (h) :
    (b.usetUInt64LE i v h).size = b.size := by
  simp [ByteArray.usetUInt64LE]

/-- Sets digit `i`. -/
@[inline, expose] public def set (a : BigNat) (i : USize) (h : i.toNat < a.n) (v : UInt64) : BigNat where
  bytes := a.bytes.usetUInt64LE (i <<< 3) v (offset_ok h)
  size_mod := by rw [size_usetUInt64LE]; exact a.size_mod
  size_le := by rw [size_usetUInt64LE]; exact a.size_le

@[simp] public theorem n_set (a : BigNat) (i : USize) (h : i.toNat < a.n) (v : UInt64) :
    (a.set i h v).n = a.n := by
  simp [set, n, size_usetUInt64LE]

public theorem size_replicate (k : Nat) (v : UInt8) : (ByteArray.replicate k v).size = k := by
  simp [ByteArray.replicate, ByteArray.size]

/--
`k` zero digits. The buffer has room for one more byte, so that a big `Int` can append its sign
byte in place.
-/
@[inline, expose] public def zeros (k : USize) (h : k.toNat * 8 ≤ maxBytes) : BigNat where
  bytes := (ByteArray.replicate (k.toNat * 8 + 1) 0).shrink (k.toNat * 8)
  size_mod := by rw [ByteArray.shrink, ByteArray.size_extract, size_replicate]; omega
  size_le := by rw [ByteArray.shrink, ByteArray.size_extract, size_replicate]; omega

@[simp] public theorem n_zeros (k : USize) (h) : (zeros k h).n = k.toNat := by
  simp [zeros, n, ByteArray.shrink, ByteArray.size_extract, size_replicate]

public theorem bytes_zeros (k : USize) (h) : (zeros k h).bytes = ByteArray.replicate (k.toNat * 8) 0 := by
  apply ByteArray.ext
  simp only [zeros, ByteArray.shrink, ByteArray.data_extract, ByteArray.replicate, Array.extract_replicate]
  congr 1
  omega

/-- The `BigNat` `0`, allocated on use rather than as a module-level constant. -/
@[inline, expose] public def empty : BigNat :=
  ⟨ByteArray.replicate 0 0, by rw [size_replicate]; decide, by rw [size_replicate]; exact Nat.zero_le _⟩

public instance : Inhabited BigNat := ⟨empty⟩

/-- Aborts the process because a result would exceed `maxBytes`; `0` for the logic. -/
@[extern "lean_bignum_panic_out_of_memory", expose] public def outOfMemory (_ : Unit) : BigNat := empty

public theorem size_shrink (b : ByteArray) (k : Nat) : (b.shrink k).size = min k b.size := by
  rw [ByteArray.shrink, ByteArray.size_extract]; omega

/-- The low `k ≤ n` digits. -/
@[inline, expose] public def take (a : BigNat) (k : USize) (hk : k.toNat ≤ a.n) : BigNat where
  bytes := a.bytes.shrink (k.toNat * 8)
  size_mod := by rw [size_shrink]; have := a.n_mul_eight_le; omega
  size_le := by rw [size_shrink]; have := a.size_le; omega

@[simp] public theorem n_take (a : BigNat) (k : USize) (hk) : (a.take k hk).n = k.toNat := by
  have := a.n_mul_eight_le
  simp only [n] at hk this
  simp only [take, n, size_shrink]
  omega

/-- The number of digits below the leading zero digits among the low `k`. -/
@[expose] public def topNonzero (a : BigNat) (k : USize) (hk : k.toNat ≤ a.n) : USize :=
  if h : 0 < k.toNat then
    if a.get (k - 1) (by rw [toNat_pred h]; omega) == 0 then
      topNonzero a (k - 1) (by rw [toNat_pred h]; omega)
    else k
  else k
termination_by k.toNat
decreasing_by rw [toNat_pred h]; omega

public theorem topNonzero_le (a : BigNat) (k : USize) (hk) : (a.topNonzero k hk).toNat ≤ k.toNat := by
  fun_induction topNonzero a k hk with
  | case1 k hk h _ ih => rw [toNat_pred h] at ih; omega
  | case2 => omega
  | case3 => omega

public theorem usize_le (a : BigNat) : a.usize.toNat ≤ a.n := by rw [usize_toNat]; omega

public theorem topNonzero_usize_le (a : BigNat) : (a.topNonzero a.usize a.usize_le).toNat ≤ a.n :=
  Nat.le_trans (a.topNonzero_le _ _) a.usize_le

/-- Drops leading zero digits. -/
@[inline, expose] public def normalize (a : BigNat) : BigNat :=
  a.take (a.topNonzero a.usize a.usize_le) a.topNonzero_usize_le

public theorem usize_succ_toNat (a : BigNat) : (a.usize + 1).toNat = a.n + 1 := by
  have := maxBytes_lt; have := a.n_le; have := one_le_maxBytes
  rw [toNat_succ_of_lt_size (by rw [usize_toNat]; omega), usize_toNat]

end BigNat

open BigNat

/--
A result together with whether it is valid; only `Res.oom` produces an invalid one. As `ok` is
erased, `Res α` has the runtime representation of `α`.
-/
public structure Res (α : Type) where
  get : α
  ok : Prop

@[inline, expose] public def Res.pure (a : α) : Res α := ⟨a, True⟩

@[inline, expose] public def Res.bind (x : Res α) (f : α → Res β) : Res β :=
  ⟨(f x.get).get, x.ok ∧ (f x.get).ok⟩

@[inline, expose] public def Res.map (f : α → β) (x : Res α) : Res β := ⟨f x.get, x.ok⟩

public instance : Monad Res where
  pure := Res.pure
  bind := Res.bind
  map := Res.map

/--
The result of an operation that runs out of memory; aborts the process at runtime. The abort is a
pure call that the compiler drops if its value is unused, so every part of an operation's result
must depend on `(Res.oom ()).get` when the operation runs out of memory.
-/
@[inline, expose] public def Res.oom (_ : Unit) : Res BigNat := ⟨outOfMemory (), False⟩

/-- `x` together with its equation, for termination proofs of recursive calls on its value. -/
@[inline, expose] public def Res.attach (x : Res α) : Res {a // a = x.get} := ⟨⟨x.get, rfl⟩, x.ok⟩

@[simp] public theorem Res.pure_get (a : α) : (Pure.pure a : Res α).get = a := rfl
@[simp] public theorem Res.pure_ok (a : α) : (Pure.pure a : Res α).ok = True := rfl
@[simp] public theorem Res.bind_get (x : Res α) (f : α → Res β) :
    (x >>= f).get = (f x.get).get := rfl
@[simp] public theorem Res.bind_ok (x : Res α) (f : α → Res β) :
    (x >>= f).ok = (x.ok ∧ (f x.get).ok) := rfl
@[simp] public theorem Res.map_get (f : α → β) (x : Res α) : (f <$> x).get = f x.get := rfl
@[simp] public theorem Res.map_ok (f : α → β) (x : Res α) : (f <$> x).ok = x.ok := rfl
@[simp] public theorem Res.oom_get (u : Unit) : (Res.oom u).get = outOfMemory () := rfl
@[simp] public theorem Res.oom_ok (u : Unit) : (Res.oom u).ok = False := rfl
@[simp] public theorem Res.attach_get (x : Res α) : x.attach.get = ⟨x.get, rfl⟩ := rfl
@[simp] public theorem Res.attach_ok (x : Res α) : x.attach.ok = x.ok := rfl

/-! ## Digit arithmetic

The digit loops use only these operations, each of which returns a low and a high digit.
-/

/-- `a + b + k = lo + hi * 2^64`; for a carry `k ≤ 1`, `hi` is again a carry. -/
@[inline, expose] public def addc (a b k : UInt64) : UInt64 × UInt64 :=
  let s := a + b
  let t := s + k
  (t, (if s < a then 1 else 0) + (if t < s then 1 else 0))

/-- `a - b - k = lo - hi * 2^64`; for a borrow `k ≤ 1`, `hi` is again a borrow. -/
@[inline, expose] public def subb (a b k : UInt64) : UInt64 × UInt64 :=
  let d := a - b
  (d - k, (if a < b then 1 else 0) + (if d < k then 1 else 0))

/-- `a * b + c + k = lo + hi * 2^64`. -/
@[inline, expose] public def mulAdd (a b c k : UInt64) : UInt64 × UInt64 :=
  let lo := a * b
  let hi := a.mulHi b
  let l1 := lo + c
  let h1 := hi + (if l1 < lo then 1 else 0)
  let l2 := l1 + k
  (l2, h1 + (if l2 < l1 then 1 else 0))

/-- The quotient and remainder of `r * 2^64 + a` by `d`, for `r < d`. -/
@[inline, expose] public def divStep (r a d : UInt64) : UInt64 × UInt64 :=
  let q := UInt64.divWide r a d
  (q, a - q * d)

/-! ## Comparison -/

/-- Compares the low `i` digits of `a` and `b`, which must both have at least `i` digits. -/
@[expose] public def cmpLoop (a b : BigNat) (i : USize) (ha : i.toNat ≤ a.n) (hb : i.toNat ≤ b.n) : Ordering :=
  if h : 0 < i.toNat then
    let x := a.get (i - 1) (by rw [toNat_pred h]; omega)
    let y := b.get (i - 1) (by rw [toNat_pred h]; omega)
    if x != y then (if x < y then .lt else .gt)
    else cmpLoop a b (i - 1) (by rw [toNat_pred h]; omega) (by rw [toNat_pred h]; omega)
  else .eq
termination_by i.toNat
decreasing_by rw [toNat_pred h]; omega

/-- Compares normalized `BigNat`s. -/
@[expose] public def cmp (a b : BigNat) : Ordering :=
  let la := a.usize
  let lb := b.usize
  if h : la = lb then
    cmpLoop a b la a.usize_le (by simp only [la, lb] at h ⊢; rw [h]; exact b.usize_le)
  else if la < lb then .lt else .gt

/-! ## Addition -/

@[expose] public def addTail (a : BigNat) (la i : USize) (hla : la.toNat = a.n) (k : UInt64) (c : BigNat)
    (hc : a.n < c.n) (hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := addc (a.get i (by omega)) 0 k
    addTail a la (i+1) hla p.2 (c.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c.set i (by have := not_lt_toNat h; omega) k
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[expose] public def addLoop (a b : BigNat) (la lb i : USize) (hla : la.toNat = a.n) (hlb : lb.toNat = b.n)
    (hab : b.n ≤ a.n) (k : UInt64) (c : BigNat) (hc : a.n < c.n) (hi : i.toNat ≤ lb.toNat) : BigNat :=
  if h : i < lb then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := addc (a.get i (by omega)) (b.get i (by omega)) k
    addLoop a b la lb (i+1) hla hlb hab p.2 (c.set i (by omega) p.1)
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else addTail a la i hla k c hc (by have := not_lt_toNat h; omega)
termination_by lb.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a + b` for `b.n ≤ a.n`, with `a.n + 1` digits (not normalized). -/
@[expose] public def addCore (a b : BigNat) (hab : b.n ≤ a.n) (h : (a.n + 1) * 8 ≤ maxBytes) : BigNat :=
  addLoop a b a.usize b.usize 0 (usize_toNat a) (usize_toNat b) hab 0
    (zeros (a.usize + 1) (by rw [usize_succ_toNat]; exact h))
    (by rw [n_zeros, usize_succ_toNat]; omega) (by simp)

/-- `a + b`; aborts if the result would exceed `maxBytes`. -/
@[expose] public def add (a b : BigNat) : Res BigNat :=
  if hab : b.n ≤ a.n then
    if h : (a.n + 1) * 8 ≤ maxBytes then pure (addCore a b hab h).normalize else Res.oom ()
  else
    if h : (b.n + 1) * 8 ≤ maxBytes then pure (addCore b a (by omega) h).normalize
    else Res.oom ()

/-! ## Subtraction -/

@[expose] public def subTail (a : BigNat) (la i : USize) (hla : la.toNat = a.n) (k : UInt64) (c : BigNat)
    (hc : a.n ≤ c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := subb (a.get i (by omega)) 0 k
    subTail a la (i+1) hla p.2 (c.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[expose] public def subLoop (a b : BigNat) (la lb i : USize) (hla : la.toNat = a.n) (hlb : lb.toNat = b.n)
    (hab : b.n ≤ a.n) (k : UInt64) (c : BigNat) (hc : a.n ≤ c.n) (hi : i.toNat ≤ lb.toNat) : BigNat :=
  if h : i < lb then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := subb (a.get i (by omega)) (b.get i (by omega)) k
    subLoop a b la lb (i+1) hla hlb hab p.2 (c.set i (by omega) p.1)
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else subTail a la i hla k c hc (by have := not_lt_toNat h; omega)
termination_by lb.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a - b` for `b.n ≤ a.n` (meaningful for `b ≤ a`), with `a.n` digits (not normalized). -/
@[expose] public def subCore (a b : BigNat) (hab : b.n ≤ a.n) : BigNat :=
  subLoop a b a.usize b.usize 0 (usize_toNat a) (usize_toNat b) hab 0
    (zeros a.usize (by rw [usize_toNat]; exact a.n_le)) (by rw [n_zeros, usize_toNat]; omega)
    (by simp)

/-- `a - b`, truncated at `0`. -/
@[expose] public def sub (a b : BigNat) : BigNat :=
  if cmp a b == .lt then empty
  else if hab : b.n ≤ a.n then (subCore a b hab).normalize else empty


public theorem toNat_add_of_lt_size {i j : USize} (h : i.toNat + j.toNat < USize.size) :
    (i + j).toNat = i.toNat + j.toNat := by
  rw [USize.toNat_add, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

public theorem BigNat.n_lt_size (c : BigNat) : c.n < USize.size := by
  have := c.n_le; have := maxBytes_lt; omega

/-! ## Shifts -/

/-- `c[q + i] := a[i]` for `i < la`. -/
@[expose] public def copyLoop (a : BigNat) (la q i : USize) (hla : la.toNat = a.n) (c : BigNat)
    (hc : q.toNat + la.toNat ≤ c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := c.n_lt_size; omega)
    copyLoop a la q (i+1) hla (c.set (q + i) (by omega) (a.get i (by omega))) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `c[q + i] := a[i] << s | a[i-1] >> (64 - s)` for `i ≤ la`, for `0 < s < 64`. -/
@[expose] public def shlLoop (a : BigNat) (la q : USize) (s : UInt64) (i : USize) (hla : la.toNat = a.n) (prev : UInt64)
    (c : BigNat) (hc : q.toNat + la.toNat < c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := c.n_lt_size; omega)
    let x := a.get i (by omega)
    shlLoop a la q s (i+1) hla x (c.set (q + i) (by omega) ((x <<< s) ||| (prev >>> (64 - s))))
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else
    have hql : (q + la).toNat = q.toNat + la.toNat := toNat_add_of_lt_size (by
      have := c.n_lt_size; omega)
    c.set (q + la) (by omega) (prev >>> (64 - s))
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a * 2^sh`; aborts if the result would exceed `maxBytes`. -/
@[expose] public def shiftLeft (a : BigNat) (sh : USize) : Res BigNat :=
  let q := sh >>> 6
  let s := (sh &&& 63).toUInt64
  if h : (a.n + q.toNat + 1) * 8 ≤ maxBytes then
    have hq : (a.usize + q + 1).toNat = a.n + q.toNat + 1 := by
      have := maxBytes_lt
      have h1 : (a.usize + q).toNat = a.n + q.toNat := by
        rw [toNat_add_of_lt_size (by rw [usize_toNat]; omega), usize_toNat]
      rw [toNat_succ_of_lt_size (by rw [h1]; omega), h1]
    let c := zeros (a.usize + q + 1) (by rw [hq]; exact h)
    have hc : c.n = a.n + q.toNat + 1 := by simp only [c, n_zeros, hq]
    pure (if s == 0 then copyLoop a a.usize q 0 (usize_toNat a) c (by rw [hc, usize_toNat]; omega)
        (by simp)
      else shlLoop a a.usize q s 0 (usize_toNat a) 0 c (by rw [hc, usize_toNat]; omega)
        (by simp)).normalize
  else Res.oom ()


/-- `c[i] := a[q + i]` for `i < n`. -/
@[expose] public def copyDown (a : BigNat) (q n : USize) (hqn : q.toNat + n.toNat ≤ a.n) (i : USize) (c : BigNat)
    (hc : n.toNat ≤ c.n) (_hi : i.toNat ≤ n.toNat) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := a.n_lt_size; omega)
    copyDown a q n hqn (i+1) (c.set i (by omega) (a.get (q + i) (by omega))) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `c[i] := a[q + i] >> s | a[q + i + 1] << (64 - s)` for `i < n`, where `q + n = a.n` and digits
past the end are `0`, for `0 < s < 32`. -/
@[expose] public def shrLoop (a : BigNat) (q n : USize) (s : UInt64) (hqn : q.toNat + n.toNat = a.n) (i : USize) (c : BigNat)
    (hc : n.toNat ≤ c.n) (_hi : i.toNat ≤ n.toNat) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := a.n_lt_size; omega)
    let x := a.get (q + i) (by omega)
    let y := if h2 : i + 1 < n then
        have hqi1 : (q + i + 1).toNat = q.toNat + i.toNat + 1 := by
          rw [toNat_succ_of_lt_size (by have := a.n_lt_size; omega), hqi]
        have := USize.lt_iff_toNat_lt.mp h2
        a.get (q + i + 1) (by rw [toNat_succ_of_lt h] at this; omega)
      else 0
    shrLoop a q n s hqn (i+1) (c.set i (by omega) ((x >>> s) ||| (y <<< (64 - s)))) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a / 2^sh`. -/
@[expose] public def shiftRight (a : BigNat) (sh : USize) : BigNat :=
  let q := sh >>> 6
  let s := (sh &&& 63).toUInt64
  if h : q.toNat < a.n then
    let n := a.usize - q
    have hn : n.toNat = a.n - q.toNat := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [usize_toNat]; omega)),
        usize_toNat]
    let c := zeros n (by rw [hn]; have := a.n_le; omega)
    have hc : c.n = n.toNat := n_zeros _ _
    (if s == 0 then copyDown a q n (by rw [hn]; omega) 0 c (by omega) (by simp)
     else shrLoop a q n s (by rw [hn]; omega) 0 c (by omega) (by simp)).normalize
  else empty


@[inline, expose] public def getOr0 (a : BigNat) (i : USize) : UInt64 :=
  if h : i < a.usize then a.get i (by rw [← usize_toNat]; exact USize.lt_iff_toNat_lt.mp h) else 0

/-- `c[i] := f a[i] b[i]` for `i < n`, reading digits past the end as `0`. -/
@[specialize, expose] public def zipLoop (f : UInt64 → UInt64 → UInt64) (a b : BigNat) (n i : USize) (c : BigNat)
    (hc : n.toNat ≤ c.n) (_hi : i.toNat ≤ n.toNat) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    zipLoop f a b n (i+1) (c.set i (by omega) (f (getOr0 a i) (getOr0 b i))) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[inline, expose] public def zipWith (f : UInt64 → UInt64 → UInt64) (a b : BigNat) (n : USize)
    (hn : n.toNat ≤ max a.n b.n) : BigNat :=
  zipLoop f a b n 0 (zeros n (by have := a.n_le; have := b.n_le; omega)) (by simp) (by simp)

@[expose] public def land (a b : BigNat) : BigNat :=
  (zipWith (· &&& ·) a b (if a.usize ≤ b.usize then a.usize else b.usize) (by
    split <;> simp only [usize_toNat] <;> omega)).normalize

@[expose] public def lor (a b : BigNat) : BigNat :=
  zipWith (· ||| ·) a b (if a.usize ≤ b.usize then b.usize else a.usize) (by
    split <;> simp only [usize_toNat] <;> omega)

@[expose] public def xor (a b : BigNat) : BigNat :=
  (zipWith (· ^^^ ·) a b (if a.usize ≤ b.usize then b.usize else a.usize) (by
    split <;> simp only [usize_toNat] <;> omega)).normalize


/-! ## Single-digit operations -/

@[expose] public def mulAddSmallLoop (a : BigNat) (la : USize) (hla : la.toNat = a.n) (m : UInt64) (i : USize) (k : UInt64)
    (c : BigNat) (hc : la.toNat < c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := mulAdd (a.get i (by omega)) m 0 k
    mulAddSmallLoop a la hla m (i+1) p.2 (c.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c.set la (by omega) k
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a * m + k`. -/
@[expose] public def mulAddSmall (a : BigNat) (m k : UInt64) : Res BigNat :=
  if h : (a.n + 1) * 8 ≤ maxBytes then
    pure (mulAddSmallLoop a a.usize a.usize_toNat m 0 k
      (zeros (a.usize + 1) (by rw [a.usize_succ_toNat]; exact h))
      (by rw [n_zeros, a.usize_succ_toNat, a.usize_toNat]; omega) (by simp)).normalize
  else Res.oom ()

@[expose] public def div1Loop (a : BigNat) (d : UInt64) (j : USize) (hj : j.toNat ≤ a.n) (r : UInt64) (q : BigNat)
    (hq : j.toNat ≤ q.n) : BigNat × UInt64 :=
  if h : 0 < j then
    have hj0 : 0 < j.toNat := USize.lt_iff_toNat_lt.mp h
    have hp := toNat_pred hj0
    let p := divStep r (a.get (j - 1) (by omega)) d
    div1Loop a d (j - 1) (by omega) p.2 (q.set (j - 1) (by omega) p.1)
      (by simp; omega)
  else (q, r)
termination_by j.toNat
decreasing_by rw [hp]; omega

/-- Quotient and remainder by a nonzero single digit `d`. -/
@[expose] public def divModSmall (a : BigNat) (d : UInt64) : BigNat × UInt64 :=
  let p := div1Loop a d a.usize a.usize_le 0 (zeros a.usize (by
    rw [a.usize_toNat]; exact a.n_le)) (by rw [n_zeros]; exact Nat.le_refl _)
  (p.1.normalize, p.2)


public theorem two_usize_toNat : (2 : USize).toNat = 2 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem toNat_sub_two {i : USize} (h : 2 ≤ i.toNat) : (i - 2).toNat = i.toNat - 2 := by
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [two_usize_toNat]; omega)),
    two_usize_toNat]

public theorem eight_le_maxBytes : 8 ≤ maxBytes := by
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

@[expose] public def ofUInt64 (x : UInt64) : BigNat :=
  have h1 : (1 : USize).toNat = 1 := by simp
  ((zeros 1 (by rw [h1]; have := eight_le_maxBytes; omega)).set 0 (by simp [h1]) x).normalize

@[simp] public theorem n_copyLoop (a la q i hla c hc hi) : (copyLoop a la q i hla c hc hi).n = c.n := by
  fun_induction copyLoop a la q i hla c hc hi <;> simp_all

@[simp] public theorem n_shlLoop (a la q s i hla prev c hc hi) :
    (shlLoop a la q s i hla prev c hc hi).n = c.n := by
  fun_induction shlLoop a la q s i hla prev c hc hi <;> simp_all

@[simp] public theorem n_shrLoop (a q n s hqn i c hc hi) : (shrLoop a q n s hqn i c hc hi).n = c.n := by
  fun_induction shrLoop a q n s hqn i c hc hi <;> simp_all

/-! ## Bit queries -/

/-- `⌊log₂ a⌋` for `a ≠ 0`, and `0` for `a = 0`. -/
@[expose] public def log2 (a : BigNat) : USize :=
  let n := a.usize
  if h : n = 0 then 0
  else
    have hn : 0 < n.toNat := by
      have : n.toNat ≠ 0 := fun h' => h (USize.toNat_inj.mp (by simpa using h'))
      omega
    ((n - 1) <<< 6) + (a.get (n - 1) (by rw [toNat_pred hn, a.usize_toNat] at *; omega)).log2.toUSize

/-- The number of trailing zero bits of `x`, plus `i`, for `x ≠ 0`. -/
@[expose] public def ctz64 (x : UInt64) (i : USize) (hi : i.toNat ≤ 64) : USize :=
  if h : i < 64 ∧ x &&& 1 = 0 then
    have : i.toNat < 64 := by
      have h1 := USize.lt_iff_toNat_lt.mp h.1
      have e64 : (64 : USize).toNat = 64 := by
        rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e]
      omega
    have : 64 < USize.size := by
      rcases System.Platform.numBits_eq with e | e <;> simp [USize.size, e]
    ctz64 (x >>> 1) (i + 1) (by rw [toNat_succ_of_lt_size (by omega)]; omega)
  else i
termination_by 64 - i.toNat
decreasing_by
  rw [toNat_succ_of_lt_size (by omega)]; omega

@[expose] public def trailingZerosLoop (a : BigNat) (i : USize) (_hi : i.toNat ≤ a.n) : USize :=
  if h : i < a.usize then
    have hi' : i.toNat < a.n := by have := USize.lt_iff_toNat_lt.mp h; rw [a.usize_toNat] at this; exact this
    let x := a.get i hi'
    if x == 0 then
      trailingZerosLoop a (i + 1) (by rw [toNat_succ_of_lt_size (by have := a.n_lt_size; omega)]; omega)
    else (i <<< 6) + ctz64 x 0 (by simp)
  else 0
termination_by a.n - i.toNat
decreasing_by rw [toNat_succ_of_lt_size (by have := a.n_lt_size; omega)]; omega

/-- The number of trailing zero bits of `a ≠ 0`, and `0` for `a = 0`. -/
@[expose] public def trailingZeros (a : BigNat) : USize := trailingZerosLoop a 0 (by simp)

/-- The value modulo `2^64`. -/
@[expose] public def low64 (a : BigNat) : UInt64 := getOr0 a 0


/-! ## Parsing -/

public structure DecimalState where
  acc : BigNat
  chunk : UInt32
  ndig : UInt32

@[expose] public def ofDecimalStep (st : DecimalState) (c : UInt8) : Res DecimalState := do
  if '0'.toUInt8 ≤ c && c ≤ '9'.toUInt8 then
    let chunk := st.chunk * 10 + (c - '0'.toUInt8).toUInt32
    if st.ndig + 1 == 9 then return ⟨← mulAddSmall st.acc 1000000000 chunk.toUInt64, 0, 0⟩
    else return ⟨st.acc, chunk, st.ndig + 1⟩
  else return st

@[expose] public def ofDecimalLoop (b : ByteArray) (stop i : Nat) (st : DecimalState) :
    Res DecimalState :=
  if h : i < stop ∧ i < b.size then do ofDecimalLoop b stop (i + 1) (← ofDecimalStep st b[i])
  else pure st
termination_by stop - i

@[expose] public def pow10 (n acc : UInt32) : UInt32 := if h : n = 0 then acc else pow10 (n - 1) (acc * 10)
termination_by n.toNat
decreasing_by
  have : n.toNat ≠ 0 := fun h' => h (UInt32.toNat_inj.mp (by simpa using h'))
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

/-- Parses the decimal digits among the bytes `b[lo, lo + len)`, ignoring all other bytes. -/
@[expose] public def ofDigits (b : ByteArray) (lo len : Nat) : Res BigNat := do
  let st ← ofDecimalLoop b (lo + len) lo ⟨BigNat.empty, 0, 0⟩
  mulAddSmall st.acc (pow10 st.ndig 1).toUInt64 st.chunk.toUInt64

/-! ## Printing -/

/-- Pushes the base-`10^9` digits of `a` to `acc`, least significant first, two at a time. -/
@[expose] public def chunksLoop (a : BigNat) (acc : Array UInt32) : Array UInt32 := Id.run do
  let mut a := a
  let mut acc := acc
  while a.usize != 0 do
    let p := divModSmall a 1000000000000000000
    acc := acc.push (p.2 % 1000000000).toUInt32
    if p.1.usize != 0 || p.2 ≥ 1000000000 then
      acc := acc.push (p.2 / 1000000000).toUInt32
    a := p.1
  return acc

/-- The decimal representation of the number with the base-`10^9` chunks `chunks`, lowest first. -/
@[expose] public def renderDecimal (chunks : Array UInt32) : String :=
  if chunks.isEmpty then "0" else
    let top := toString chunks.back!
    chunks.pop.foldr (init := top) fun c s =>
      let d := toString c
      s ++ "".pushn '0' (9 - d.length) ++ d

end Lean.Runtime.Big
