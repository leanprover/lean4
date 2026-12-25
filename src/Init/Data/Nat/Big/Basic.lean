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
# Big natural numbers: representation

The `BigNat` type with its digit access, zero buffers, `take` and `normalize`; `Res`, the result of
an operation that may run out of memory; and the index lemmas that keep digit offsets within
`USize`. See `Init.Data.Nat.Big` for the representation and the constraints on these definitions,
and for the layers of the modules.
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

/-! ## Index lemmas

Bounds on `maxBytes` and on digit offsets in `USize`, for the index proofs of the loops.
-/

public theorem toNat_add_of_lt_size {i j : USize} (h : i.toNat + j.toNat < USize.size) :
    (i + j).toNat = i.toNat + j.toNat := by
  rw [USize.toNat_add, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

public theorem BigNat.n_lt_size (c : BigNat) : c.n < USize.size := by
  have := c.n_le; have := maxBytes_lt; omega

public theorem two_usize_toNat : (2 : USize).toNat = 2 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem toNat_sub_two {i : USize} (h : 2 ≤ i.toNat) : (i - 2).toNat = i.toNat - 2 := by
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [two_usize_toNat]; omega)),
    two_usize_toNat]

public theorem eight_le_maxBytes : 8 ≤ maxBytes := by
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

/-- `maxBytes / 8`, the most digits of a `BigNat`, as a `USize`. -/
@[inline, expose] public def maxDigits : USize :=
  if System.Platform.numBits = 64 then 144115188075855872 else 33554432

public theorem maxDigits_toNat : maxDigits.toNat = maxBytes / 8 := by
  unfold maxDigits maxBytes
  rcases System.Platform.numBits_eq with h | h <;> simp [h, USize.toNat_ofNat]

/-- The bound on the digits of a product in `USize`, which does not overflow. -/
public theorem usize_add_le_maxDigits (a b : BigNat) :
    a.usize + b.usize ≤ maxDigits ↔ (a.n + b.n) * 8 ≤ maxBytes := by
  have := a.n_le; have := b.n_le; have := maxBytes_lt; have := maxBytes_mod_eight
  rw [USize.le_iff_toNat_le, maxDigits_toNat,
    toNat_add_of_lt_size (by rw [a.usize_toNat, b.usize_toNat]; omega), a.usize_toNat,
    b.usize_toNat]
  omega

public theorem natToUSize_toNat_of_lt (k : Nat) (h : k < USize.size) : k.toUSize.toNat = k := by
  rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt h]

public theorem toNat_sub_toUSize (x : USize) (k : Nat) (h : k ≤ x.toNat) :
    (x - k.toUSize).toNat = x.toNat - k := by
  have hk' := natToUSize_toNat_of_lt k (Nat.lt_of_le_of_lt h x.toNat_lt_size)
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), hk']

public theorem BigNat.usize_add_toNat (a b : BigNat) (h : (a.n + b.n) * 8 ≤ maxBytes) :
    (a.usize + b.usize).toNat = a.n + b.n := by
  have := maxBytes_lt
  rw [toNat_add_of_lt_size (by rw [usize_toNat, usize_toNat]; omega), usize_toNat, usize_toNat]

public theorem n_normalize_le (a : BigNat) : a.normalize.n ≤ a.n := by
  have := a.topNonzero_le a.usize a.usize_le
  simp only [normalize, n_take]
  rw [a.usize_toNat] at this
  exact this

public theorem n_outOfMemory (u : Unit) : (outOfMemory u).n = 0 := by
  simp [outOfMemory, empty, BigNat.n, size_replicate]

public theorem not_le_toNat {i n : USize} (h : ¬ i ≤ n) : n.toNat < i.toNat := by
  have : ¬ i.toNat ≤ n.toNat := fun h' => h (USize.le_iff_toNat_le.mpr h')
  omega

public theorem BigNat.n_small (c : BigNat) :
    c.n * 128 ≤ USize.size ∧ 4294967296 ≤ USize.size ∧ USize.size = 2 ^ System.Platform.numBits := by
  have := c.n_le
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  refine ⟨?_, ?_, rfl⟩ <;> rcases System.Platform.numBits_eq with h | h <;> simp_all [maxBytes] <;> omega

public theorem BigNat.add_toNat {c : BigNat} {x y : USize} (h : x.toNat + y.toNat ≤ c.n) :
    (x + y).toNat = x.toNat + y.toNat :=
  toNat_add_of_lt_size (by have := c.n_small; omega)

public theorem BigNat.add_toNat' {c : BigNat} {x y : USize} (h : x.toNat + y.toNat < c.n) :
    (x + y).toNat = x.toNat + y.toNat :=
  toNat_add_of_lt_size (by have := c.n_small; omega)

public theorem usize_lit_toNat (k : Nat) (hk : k < 4294967296) : (USize.ofNat k).toNat = k := by
  rcases System.Platform.numBits_eq with h | h <;> (simp [h]; try omega)

public theorem shiftRight_six_toNat (n : USize) : (n >>> 6).toNat = n.toNat / 64 := by
  have : (6 : USize).toNat % System.Platform.numBits = 6 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_shiftRight, this, Nat.shiftRight_eq_div_pow]

public theorem shiftRight_one_toNat (n : USize) : (n >>> 1).toNat = n.toNat / 2 := by
  have : (1 : USize).toNat % System.Platform.numBits = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_shiftRight, this, Nat.shiftRight_eq_div_pow]

public theorem three_usize_toNat : (3 : USize).toNat = 3 := usize_lit_toNat 3 (by decide)

public theorem sixteen_le_maxBytes : 16 ≤ maxBytes := by
  rw [maxBytes_eq]; rcases System.Platform.numBits_eq with h | h <;> simp [h]

public theorem BigNat.n_lt_size' (c : BigNat) : c.n * 16 + 16 < USize.size := by
  have := c.n_le; have := maxBytes_lt; have := sixteen_le_maxBytes; omega

/-- Sums of indices into a `BigNat` do not wrap. -/
public theorem BigNat.toNat_add_le (a : BigNat) {x y : USize} (h : x.toNat + y.toNat ≤ a.n * 8 + 16) :
    (x + y).toNat = x.toNat + y.toNat :=
  toNat_add_of_lt_size (by have := a.n_lt_size'; omega)

public theorem usize_four_toNat : (4 : USize).toNat = 4 :=
  USize.toNat_ofNat_of_lt' (n := 4) (Nat.lt_of_lt_of_le (by decide) USize.le_size)

public theorem BigNat.toNat_of_le_usize (a : BigNat) {x : USize} (h : x ≤ a.usize) : x.toNat ≤ a.n := by
  have := USize.le_iff_toNat_le.mp h; rwa [usize_toNat] at this

public theorem BigNat.toNat_of_lt_usize (a : BigNat) {x : USize} (h : x < a.usize) : x.toNat < a.n := by
  have := USize.lt_iff_toNat_lt.mp h; rwa [usize_toNat] at this

public theorem usize_shr_toNat (m : USize) (s : Nat) (hs : s < 32) :
    (m >>> USize.ofNat s).toNat = m.toNat / 2 ^ s := by
  have : (USize.ofNat s).toNat % System.Platform.numBits = s := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega
  rw [USize.toNat_shiftRight, this, Nat.shiftRight_eq_div_pow]

public theorem two_usize_toNat' : (2 : USize).toNat = 2 := two_usize_toNat

public theorem twentyfour_le_maxBytes : 24 ≤ maxBytes := by
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

public theorem four_usize_toNat : (4 : USize).toNat = 4 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem five_usize_toNat : (5 : USize).toNat = 5 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem six_usize_toNat : (6 : USize).toNat = 6 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem fortyeight_le_maxBytes : 48 ≤ maxBytes := by
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

public theorem BigNat.usize_add_toNat' (a : BigNat) (l : USize) (h : (a.n + l.toNat) * 8 ≤ maxBytes) :
    (a.usize + l).toNat = a.n + l.toNat := by
  rw [toNat_add_of_lt_size (by have := maxBytes_lt; rw [a.usize_toNat]; omega), a.usize_toNat]

public theorem size_copySlice_le (src : ByteArray) (dst : ByteArray) (dO len : Nat)
    (h : dO + len ≤ dst.size) (h' : len ≤ src.size) : (src.copySlice 0 dst dO len).size = dst.size := by
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data]
  omega

end Lean.Runtime.Big
