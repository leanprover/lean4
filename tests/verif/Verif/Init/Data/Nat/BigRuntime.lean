module

public import Init.Data.Nat.BigRuntime
public import Verif.Init.Data.Nat.Big.Int
public import Verif.Init.Data.Nat.Big.Decimal
public import Verif.Init.Data.Nat.Big.Gcd
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.Repr
import Std.Tactic.BVDecide
import all Init.Data.String.Slice.Numeric
import Init.Data.String.Lemmas.Iterate
import Init.Data.ByteArray.Lemmas

/-!
Correctness of the safe glue of `Init.Data.Nat.BigRuntime` for every lawful `NumRepr`.

`NumRepr.Lawful` states the contracts of the primitives of a `NumRepr`: what the runtime
representation guarantees and what the C side relies on. `NumRepr.model` is a `NumRepr` without
casts that satisfies them (`NumRepr.model_lawful`), so the contracts are consistent. For each glue
function, a theorem states that under `R.Lawful` it computes the Lean-level operation that the
corresponding primitive implements. As these proofs use the contracts of `ofBig` and `ofIntBytes`,
they also check that the glue applies them only to values they accept: normalized magnitudes outside
the small range, without a sign byte for `Nat`s.

The theorems assume that the arguments are representable by a `BigNat` (below `bigCap`), which
every runtime object is, and, where the glue computes with `BigNat`s that may exceed `maxBytes`,
that the computation does not run out of memory (`ok`). Theorems about glue functions that may abort
assume the conditions under which they do not. The theorems about parsing strings assume instead
that the digits fit into a `BigNat`, which implies `ok`.
-/

namespace Lean.Runtime.Big

end Lean.Runtime.Big

namespace Lean.Runtime
open Lean.Runtime.Big

/-! ## Platform constants -/

public theorem maxSmallNat_toNat : maxSmallNat.toNat = 2 ^ (System.Platform.numBits - 1) - 1 := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [maxSmallNat, USize.toNat_shiftRight, USize.size, h]

public theorem smallIntBound_toNat :
    smallIntBound.toNat = if System.Platform.numBits = 64 then 2 ^ 31 else 2 ^ 30 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [smallIntBound, h]

public theorem smallIntBound_le_maxSmallNat : smallIntBound.toNat ≤ maxSmallNat.toNat := by
  rw [smallIntBound_toNat, maxSmallNat_toNat]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

public theorem maxSmallNat_lt_size : maxSmallNat.toNat < 2 ^ 64 := by
  rw [maxSmallNat_toNat]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

public theorem maxSmallNat_lt_usize : maxSmallNat.toNat < USize.size := by
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [maxSmallNat_toNat, this]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

public theorem uintMax_toNat : uintMax.toNat = 2 ^ 32 - 1 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [uintMax, USize.toNat_ofNat, h]

/-- The bound on the values of `BigNat`s, `2 ^ (8 * maxBytes)`. -/
@[expose] public def bigCap : Nat := 2 ^ (8 * maxBytes)

public theorem val_lt_bigCap (m : BigNat) : m.val < bigCap := by
  have h1 := m.val_lt
  have h2 := m.n_le
  have h3 := maxBytes_mod_eight
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by lia))

/-! ## The contracts -/

/--
The contracts of the primitives of a `NumRepr`: what the runtime representation guarantees and what
the C side relies on. `B` stands for `smallIntBound`, so that the small `Int`s are `[-B, B)`.
-/
public structure NumRepr.Lawful (R : NumRepr) : Prop where
  /-- The scalar `Nat`s are exactly those of at most `LEAN_MAX_SMALL_NAT`. -/
  isScalar_iff : ∀ n, R.isScalar n = true ↔ n ≤ maxSmallNat.toNat
  /-- `lean_unbox` of a scalar `Nat` is its value. -/
  unbox_toNat : ∀ n, n ≤ maxSmallNat.toNat → (R.unbox n).toNat = n
  /-- `lean_box` of a value of at most `LEAN_MAX_SMALL_NAT` is the `Nat` of that value. -/
  box_eq : ∀ v : USize, v.toNat ≤ maxSmallNat.toNat → R.box v = v.toNat
  /--
  A big `Nat` is a normalized `BigNat` of its value without a sign byte, as long as its value is
  representable by a `BigNat` at all (which every `Nat` object is).
  -/
  toBig_spec : ∀ n, maxSmallNat.toNat < n → n < bigCap →
    (R.toBig n).val = n ∧ (R.toBig n).IsNorm ∧ (R.toBig n).bytes.size % 8 = 0
  /--
  A normalized `BigNat` without a sign byte and greater than `LEAN_MAX_SMALL_NAT` is a big `Nat` of
  its value. The missing sign byte makes it a valid non-negative big `Int` as well, which
  `lean_nat_to_int` relies on.
  -/
  ofBig_eq : ∀ m : BigNat, m.IsNorm → m.bytes.size % 8 = 0 → maxSmallNat.toNat < m.val →
    R.ofBig m = m.val
  /-- The scalar `Int`s are exactly those in `[-B, B)`. -/
  isScalarInt_iff : ∀ i, R.isScalarInt i = true ↔
    -(smallIntBound.toNat : Int) ≤ i ∧ i < smallIntBound.toNat
  /--
  `lean_unbox` of a scalar `Int` has the two's complement bits of its value modulo `2 * B` in its
  low 32 bits.
  -/
  unboxInt_toNat : ∀ i : Int, -(smallIntBound.toNat : Int) ≤ i → i < smallIntBound.toNat →
    (R.unboxInt i).toNat % 2 ^ 32 = (i % (2 * smallIntBound.toNat : Int)).toNat
  /-- `lean_int64_to_int_sint` of a value in `[-B, B)` is the `Int` of that value. -/
  ofSmallInt64_eq : ∀ v : Int64, -(smallIntBound.toNat : Int) ≤ v.toInt →
    v.toInt < smallIntBound.toNat → R.ofSmallInt64 v = v.toInt
  /--
  A big `Int` is the normalized `BigNat` of its magnitude, which has a sign byte exactly if the
  `Int` is negative, as long as its magnitude is representable by a `BigNat`.
  -/
  intToBig_spec : ∀ i : Int, ¬(-(smallIntBound.toNat : Int) ≤ i ∧ i < smallIntBound.toNat) →
    i.natAbs < bigCap →
    (R.intToBig i).val = i.natAbs ∧ (R.intToBig i).IsNorm ∧
      ((R.intToBig i).bytes.size % 8 = 1 ↔ i < 0)
  /--
  The bytes of a normalized `BigNat` with a sign byte `1` or none are a big `Int` of its value,
  negated if it has the sign byte, provided that this `Int` lies outside of `[-B, B)`.
  -/
  ofIntBytes_eq : ∀ m : BigNat, m.IsNorm →
    (m.bytes.size % 8 = 1 → m.bytes[m.bytes.size - 1]! = 1) →
    (if m.bytes.size % 8 = 1 then smallIntBound.toNat < m.val else smallIntBound.toNat ≤ m.val) →
    R.ofIntBytes m.bytes = if m.bytes.size % 8 = 1 then -(m.val : Int) else m.val

end Lean.Runtime

namespace Lean.Runtime.Big

/-! ## Byte-level facts about `BigNat` -/

namespace BigNat

/-- Two `BigNat`s with the same number of digits and the same digit bytes have the same digits. -/
public theorem digit_congr (a b : BigNat) (hn : a.n = b.n)
    (hb : ∀ i, i < a.n * 8 → a.bytes[i]! = b.bytes[i]!) (j : Nat) : a.digit j = b.digit j := by
  unfold digit
  rw [hn]
  split
  · next hj =>
    simp only [ByteArray.readU64, hb (j * 8) (by lia), hb (j * 8 + 1) (by lia),
      hb (j * 8 + 2) (by lia), hb (j * 8 + 3) (by lia), hb (j * 8 + 4) (by lia),
      hb (j * 8 + 5) (by lia), hb (j * 8 + 6) (by lia), hb (j * 8 + 7) (by lia)]
  · rfl

public theorem val_congr (a b : BigNat) (hn : a.n = b.n)
    (hb : ∀ i, i < a.n * 8 → a.bytes[i]! = b.bytes[i]!) : a.val = b.val := by
  simp only [val, hn]
  exact valUpTo_congr fun j _ => digit_congr a b hn hb j

public theorem isNorm_congr (a b : BigNat) (hn : a.n = b.n)
    (hb : ∀ i, i < a.n * 8 → a.bytes[i]! = b.bytes[i]!) (ha : a.IsNorm) : b.IsNorm := by
  unfold IsNorm at *
  rw [← hn, ← digit_congr a b hn hb]
  exact ha

public theorem size_take (a : BigNat) (k : USize) (hk) :
    (a.take k hk).bytes.size = k.toNat * 8 := by
  have := a.n_mul_eight_le
  simp only [n] at hk this
  simp only [take, size_shrink]
  lia

public theorem size_normalize (a : BigNat) : a.normalize.bytes.size % 8 = 0 := by
  simp only [normalize, size_take]; lia

public theorem size_ofUInt64 (x : UInt64) : (ofUInt64 x).bytes.size % 8 = 0 := size_normalize _

public theorem size_empty : BigNat.empty.bytes.size % 8 = 0 := by
  simp [BigNat.empty, BigNat.size_replicate]

public theorem size_zeros (k : USize) (h) : (zeros k h).bytes.size % 8 = 0 := by
  simp [zeros, ByteArray.shrink, ByteArray.size_extract, size_replicate]

public theorem size_set (a : BigNat) (i : USize) (h) (v : UInt64) :
    (a.set i h v).bytes.size = a.bytes.size := by
  simp [set]

end BigNat

end Lean.Runtime.Big

namespace Lean.Runtime
open Lean.Runtime.Big

/-! ## The model

A `NumRepr` in which scalars are the small values and big numbers are converted to and from
`BigNat`s by their digits.
-/

/-- The number of digits of the largest `BigNat`. -/
@[expose] public def capDigits : USize := USize.ofNat (maxBytes / 8)

public theorem capDigits_toNat : capDigits.toNat = maxBytes / 8 :=
  USize.toNat_ofNat_of_lt' (by have := maxBytes_lt; lia)

public theorem capDigits_fit : capDigits.toNat * 8 ≤ maxBytes := by
  rw [capDigits_toNat]; lia

/-- Sets the low `j` digits of `c` to those of `n`. -/
@[expose] public def fillDigits (n : Nat) (c : BigNat) : Nat → BigNat
  | 0 => c
  | j + 1 =>
    let d := fillDigits n c j
    if h : j < d.n then
      d.set (USize.ofNat j)
        (by rw [USize.toNat_ofNat_of_lt' (by have := d.n_lt_size; lia)]; exact h)
        (UInt64.ofNat (n >>> (64 * j)))
    else d

public theorem n_fillDigits (n : Nat) (c : BigNat) (j : Nat) : (fillDigits n c j).n = c.n := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [fillDigits]; split <;> simp [ih]

public theorem size_fillDigits (n : Nat) (c : BigNat) (j : Nat) :
    (fillDigits n c j).bytes.size = c.bytes.size := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [fillDigits]; split <;> simp [BigNat.size_set, ih]

public theorem valUpTo_fillDigits (n : Nat) (c : BigNat) (j : Nat) (hj : j ≤ c.n) :
    (fillDigits n c j).valUpTo j = n % 2 ^ (64 * j) := by
  induction j with
  | zero => simp [BigNat.valUpTo, Nat.mod_one]
  | succ j ih =>
    simp only [fillDigits]
    have hj' : j < (fillDigits n c j).n := by rw [n_fillDigits]; lia
    rw [dite_eq_left_of_eq_true (eq_true hj')]
    have hij : (USize.ofNat j).toNat = j :=
      USize.toNat_ofNat_of_lt' (by have := (fillDigits n c j).n_lt_size; lia)
    have := BigNat.valUpTo_set_succ (fillDigits n c j) (USize.ofNat j) (by rw [hij]; exact hj')
      (UInt64.ofNat (n >>> (64 * j)))
    simp only [hij] at this
    rw [this, ih (by lia), UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow,
      show 64 * (j + 1) = 64 * j + 64 by lia, Nat.pow_add, Nat.mod_mul]
    exact congrArg _ (Nat.mul_comm _ _)

/-- The `BigNat` of `n`, for `n < bigCap`. -/
@[expose] public def natToBig (n : Nat) : BigNat :=
  (fillDigits n (BigNat.zeros capDigits capDigits_fit) (maxBytes / 8)).normalize

public theorem natToBig_spec (n : Nat) (hn : n < bigCap) :
    (natToBig n).val = n ∧ (natToBig n).IsNorm ∧ (natToBig n).bytes.size % 8 = 0 := by
  refine ⟨?_, BigNat.isNorm_normalize _, BigNat.size_normalize _⟩
  have hz : (BigNat.zeros capDigits capDigits_fit).n = maxBytes / 8 := by
    rw [BigNat.n_zeros, capDigits_toNat]
  rw [natToBig, BigNat.val_normalize, BigNat.val, n_fillDigits, hz,
    valUpTo_fillDigits _ _ _ (by lia), Nat.mod_eq_of_lt]
  have := maxBytes_mod_eight
  rw [bigCap] at hn
  rwa [show 64 * (maxBytes / 8) = 8 * maxBytes by lia]

/-- Appends a sign byte to a `BigNat` without one. -/
@[expose] public def pushSign (m : BigNat) : BigNat :=
  if h : m.bytes.size % 8 = 0 then
    ⟨m.bytes.push 1, by rw [ByteArray.size_push]; lia,
      by have := m.size_le; have := maxBytes_mod_eight; rw [ByteArray.size_push]; lia⟩
  else m

public theorem pushSign_spec (m : BigNat) (h : m.bytes.size % 8 = 0) :
    (pushSign m).val = m.val ∧ (m.IsNorm → (pushSign m).IsNorm) ∧
      (pushSign m).bytes.size % 8 = 1 ∧
      (pushSign m).bytes[(pushSign m).bytes.size - 1]! = 1 := by
  have hn : (pushSign m).n = m.n := by
    simp only [pushSign, h, ↓reduceDIte, BigNat.n, ByteArray.size_push]; lia
  have hb : ∀ i, i < (pushSign m).n * 8 → (pushSign m).bytes[i]! = m.bytes[i]! := by
    intro i hi
    rw [hn] at hi
    have := m.n_mul_eight_le
    simp only [pushSign, h, ↓reduceDIte]
    exact ByteArray.getElem!_push_lt _ _ _ (by lia)
  refine ⟨BigNat.val_congr _ _ hn hb, fun hm => BigNat.isNorm_congr m _ hn.symm
    (fun i hi => (hb i (by lia)).symm) hm, ?_, ?_⟩
  · simp only [pushSign, h, ↓reduceDIte, ByteArray.size_push]; lia
  · simp only [pushSign, h, ↓reduceDIte, ByteArray.size_push, Nat.add_sub_cancel,
      ByteArray.getElem!_push_eq]

/-- The value of the digits of a byte array that is the bytes of a `BigNat`. -/
@[expose] public def bytesVal (b : ByteArray) : Nat :=
  if h : b.size % 8 ≤ 1 ∧ b.size ≤ maxBytes + 1 then (⟨b, h.1, h.2⟩ : BigNat).val else 0

public theorem bytesVal_bytes (m : BigNat) : bytesVal m.bytes = m.val := by
  simp only [bytesVal, m.size_mod, m.size_le, and_self, ↓reduceDIte]

/-- The `BigNat` of the magnitude of `i`, with a sign byte if `i` is negative. -/
@[expose] public def intToBigModel (i : Int) : BigNat :=
  if i < 0 then pushSign (natToBig i.natAbs) else natToBig i.natAbs

/-- A `NumRepr` without casts, in which big numbers are converted to and from `BigNat`s. -/
@[expose] public def NumRepr.model : NumRepr where
  isScalar n := decide (n ≤ maxSmallNat.toNat)
  unbox n := USize.ofNat n
  box v := v.toNat
  toBig := natToBig
  ofBig m := m.val
  isScalarInt i := decide (-(smallIntBound.toNat : Int) ≤ i ∧ i < smallIntBound.toNat)
  unboxInt i := USize.ofNat (i % (2 * smallIntBound.toNat : Int)).toNat
  ofSmallInt64 v := v.toInt
  intToBig := intToBigModel
  ofIntBytes b := if b.size % 8 = 1 then -(bytesVal b : Int) else bytesVal b
  exponentTooBig _ := 0
  invalidNumeral _ := 0

/-- The contracts are consistent. -/
public theorem NumRepr.model_lawful : NumRepr.model.Lawful where
  isScalar_iff n := by simp [model]
  unbox_toNat n h := USize.toNat_ofNat_of_lt' (by have := maxSmallNat_lt_usize; lia)
  box_eq v _ := rfl
  toBig_spec n _ hn := natToBig_spec n hn
  ofBig_eq _ _ _ _ := rfl
  isScalarInt_iff i := by simp [model]
  unboxInt_toNat i h1 h2 := by
    have hB : smallIntBound.toNat = 2 ^ 31 ∨ smallIntBound.toNat = 2 ^ 30 := by
      rw [smallIntBound_toNat]; split <;> simp
    have h32 : (2 : Nat) ^ 32 ≤ USize.size := USize.le_size
    simp only [model]
    rcases hB with hB | hB <;> rw [hB] at h1 h2 ⊢ <;>
      rw [USize.toNat_ofNat_of_lt' (by lia)] <;> lia
  ofSmallInt64_eq _ _ _ := rfl
  intToBig_spec i h hi := by
    obtain ⟨v, n, s⟩ := natToBig_spec i.natAbs hi
    simp only [model, intToBigModel]
    split
    · obtain ⟨v', n', s', -⟩ := pushSign_spec _ s
      exact ⟨by rw [v', v], n' n, by simp [s']; lia⟩
    · exact ⟨v, n, by simp [s]; lia⟩
  ofIntBytes_eq m _ _ _ := by simp only [model, bytesVal_bytes]

/-! ## Sizes of results

The `BigNat` results of the operations on inputs without a sign byte have none either.
-/

public theorem size_outOfMemory : (BigNat.outOfMemory ()).bytes.size % 8 = 0 := BigNat.size_empty

public theorem size_add (a b : BigNat) : (add a b).get.bytes.size % 8 = 0 := by
  unfold add
  split <;> split <;> simp [BigNat.size_normalize, size_outOfMemory]

public theorem size_sub (a b : BigNat) : (sub a b).bytes.size % 8 = 0 := by
  unfold sub
  split
  · exact BigNat.size_empty
  · split
    · exact BigNat.size_normalize _
    · exact BigNat.size_empty

public theorem size_mulSmall (a b : BigNat) (hab h) : (mulSmall a b hab h).bytes.size % 8 = 0 := by
  unfold mulSmall mulSmallBase ofWords2
  split
  · exact BigNat.size_empty
  · split
    · exact BigNat.size_normalize _
    · split
      · split <;> (try split) <;> exact BigNat.size_normalize _
      · split <;> exact BigNat.size_normalize _

public theorem size_mul (a b : BigNat) : (mul a b).get.bytes.size % 8 = 0 := by
  unfold mul
  split
  · split
    · split
      · next hab =>
        have := USize.le_iff_toNat_le.mp hab
        simp only [BigNat.usize_toNat] at this
        exact size_mulSmall a b this _
      · next hab =>
        have := not_le_toNat hab
        simp only [BigNat.usize_toNat] at this
        exact size_mulSmall b a (by lia) _
    · exact BigNat.size_normalize _
  · exact size_outOfMemory

/-! ## Sizes of results of division and its users -/

public theorem size_shiftLeft (a : BigNat) (sh : USize) :
    (shiftLeft a sh).get.bytes.size % 8 = 0 := by
  unfold shiftLeft
  dsimp only
  split
  · exact BigNat.size_normalize _
  · exact size_outOfMemory

public theorem size_shiftRight (a : BigNat) (sh : USize) :
    (shiftRight a sh).bytes.size % 8 = 0 := by
  unfold shiftRight
  dsimp only
  split
  · exact BigNat.size_normalize _
  · exact BigNat.size_empty

public theorem size_zipLoop (f : UInt64 → UInt64 → UInt64) (a b : BigNat) (n i : USize) (c : BigNat)
    (hc hi) : (zipLoop f a b n i c hc hi).bytes.size = c.bytes.size := by
  fun_induction zipLoop f a b n i c hc hi <;> simp_all [BigNat.size_set]

public theorem size_lor (a b : BigNat) : (lor a b).bytes.size % 8 = 0 := by
  unfold lor zipWith
  rw [size_zipLoop]
  exact BigNat.size_zeros _ _

public theorem size_divModBasecase (a b : BigNat) (ha : a.bytes.size % 8 = 0) :
    (divModBasecase a b).get.1.bytes.size % 8 = 0 ∧
      (divModBasecase a b).get.2.bytes.size % 8 = 0 := by
  unfold divModBasecase
  split
  · exact ⟨BigNat.size_empty, ha⟩
  · split
    · exact ⟨BigNat.size_normalize _, BigNat.size_ofUInt64 _⟩
    · split
      · split
        · simp only [Res.pure_get, knuth, knuthCore]
          exact ⟨BigNat.size_normalize _, BigNat.size_normalize _⟩
        · exact ⟨size_outOfMemory, BigNat.size_empty⟩
      · exact ⟨BigNat.size_empty, ha⟩

public theorem size_divMod (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (has : a.bytes.size % 8 = 0) (hok : (divMod a b).ok) :
    (divMod a b).get.1.bytes.size % 8 = 0 ∧ (divMod a b).get.2.bytes.size % 8 = 0 := by
  -- the operands and validity are not needed: both results are normalized or shifted
  have _ := ha; have _ := hb; have _ := hok
  unfold divMod
  split
  · unfold divModMu
    dsimp only
    simp only [Res.bind_get, Res.pure_get]
    exact ⟨BigNat.size_normalize _, size_shiftRight _ _⟩
  split
  · unfold divModDC
    dsimp only
    simp only [Res.bind_get, Res.pure_get]
    exact ⟨BigNat.size_normalize _, size_shiftRight _ _⟩
  · exact size_divModBasecase a b has

public theorem size_div (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (has : a.bytes.size % 8 = 0) (hok : (div a b).ok) : (div a b).get.bytes.size % 8 = 0 := by
  revert hok
  unfold div
  split
  · intro _
    simp only [Res.map_get]
    unfold divModMu
    dsimp only
    simp only [Res.bind_get, Res.pure_get]
    exact BigNat.size_normalize _
  split
  · intro _
    unfold divQ
    dsimp only
    simp only [Res.bind_get, Res.pure_get]
    exact BigNat.size_normalize _
  · intro hok
    simp only [Res.map_ok, Res.map_get] at hok ⊢
    exact (size_divMod a b ha hb has hok).1

set_option experimental.vcgen true

open Std.WP in
theorem divMod_size_triple (x y : BigNat) (E : Unit → Prop) :
    ⦃ x.IsNorm ∧ y.IsNorm ∧ x.bytes.size % 8 = 0 ∧ (¬(divMod x y).ok → E ()) ⦄ divMod x y
    ⦃ fun r => r.2.val = x.val % y.val ∧ r.2.IsNorm ∧ r.2.bytes.size % 8 = 0; E ⦄ :=
  ⟨fun ⟨hx, hy, hxs, hE⟩ => (Res.wp_apply_eq ..).mpr ⟨fun hok =>
    ⟨(divMod_spec x y hx hy hok).2.1, (divMod_spec x y hx hy hok).2.2.2,
      (size_divMod x y hx hy hxs hok).2⟩, hE⟩⟩

open Std.WP in
public theorem size_gcd (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (has : a.bytes.size % 8 = 0) (hbs : b.bytes.size % 8 = 0) (hok : (gcd a b).ok) :
    (gcd a b).get.bytes.size % 8 = 0 := by
  refine Res.of_triple (P := fun r : BigNat => r.bytes.size % 8 = 0) ?_ hok
  vcgen [gcd, divMod_size_triple] invariants
  | inv1 => WhileInvariant.mk fun _ (s : BigNat × BigNat) =>
      s.1.IsNorm ∧ s.2.IsNorm ∧ s.1.bytes.size % 8 = 0 ∧ s.2.bytes.size % 8 = 0
  | inv2 => .ofMeasure fun (s : BigNat × BigNat) => s.2.val
  with finish

public theorem size_powLoop (base : BigNat) (e : USize) (acc : BigNat)
    (hacc : acc.bytes.size % 8 = 0) : (powLoop base e acc).get.bytes.size % 8 = 0 := by
  fun_induction powLoop base e acc with
  | case1 base acc => exact hacc
  | case2 base e acc h ih =>
    simp only [Res.bind_get]
    have hs :
        (if (e &&& 1 == 1) = true then mul acc base else pure acc).get.bytes.size % 8 = 0 := by
      split
      · exact size_mul _ _
      · exact hacc
    generalize (if (e &&& 1 == 1) = true then mul acc base else pure acc).get = acc' at hs ⊢
    split
    · exact hs
    · simp only [Res.bind_get]
      exact ih _ _ hs

public theorem size_pow (a : BigNat) (e : USize) : (pow a e).get.bytes.size % 8 = 0 :=
  size_powLoop _ _ _ (BigNat.size_ofUInt64 1)

public theorem size_mulModIf (c : Prop) [Decidable c] (x y m : BigNat) (hx : x.IsNorm)
    (hy : y.IsNorm) (hm : m.IsNorm) (hxs : x.bytes.size % 8 = 0)
    (hok : (if c then (do return (← divMod (← mul x y) m).2) else pure x : Res BigNat).ok) :
    (if c then (do return (← divMod (← mul x y) m).2) else pure x : Res BigNat).get.bytes.size
      % 8 = 0 := by
  revert hok
  split
  · simp only [Res.bind_get, Res.bind_ok, Res.pure_get]
    intro ⟨hok1, hok2, _⟩
    obtain ⟨-, np⟩ := mul_spec x y hx hy hok1
    exact (size_divMod _ m np hm (size_mul _ _) hok2).2
  · intro _
    exact hxs

public theorem size_powModLoop (e m : BigNat) (hm : m.IsNorm) (nbits i : USize)
    (base acc : BigNat) (hb : base.IsNorm) (hacc : acc.IsNorm) (hbl : base.val < m.val)
    (hal : acc.val < m.val) (hs : acc.bytes.size % 8 = 0)
    (hok : (powModLoop e m nbits i base acc).ok) :
    (powModLoop e m nbits i base acc).get.bytes.size % 8 = 0 := by
  fun_induction powModLoop e m nbits i base acc with
  | case1 i base acc h bit ih =>
    simp only [Res.bind_get, Res.bind_ok] at hok ⊢
    obtain ⟨hokA, hokB, hokL⟩ := hok
    obtain ⟨-, na', la'⟩ := mulModIf_spec _ acc base m hacc hb hm hal hokA
    obtain ⟨-, nb', lb'⟩ := mulModIf_spec _ base base m hb hb hm hbl hokB
    exact ih _ _ nb' na' lb' la' (size_mulModIf _ acc base m hacc hb hm hs hokA) hokL
  | case2 => exact hs

public theorem size_powMod (a e m : BigNat) (ha : a.IsNorm) (hm : m.IsNorm) (hm1 : 1 < m.val)
    (hok : (powMod a e m).ok) :
    (powMod a e m).get.bytes.size % 8 = 0 := by
  obtain ⟨v1, n1⟩ := val_one
  revert hok
  unfold powMod
  split
  · intro _
    exact BigNat.size_ofUInt64 1
  · simp only [Res.bind_get, Res.bind_ok]
    intro ⟨hok1, hok2⟩
    obtain ⟨-, vr, -, nr⟩ := divMod_spec a m ha hm hok1
    have hrl : (divMod a m).get.2.val < m.val := by rw [vr]; exact Nat.mod_lt _ (by lia)
    exact size_powModLoop e m hm _ _ _ _ nr n1 hrl (by rw [v1]; exact hm1)
      (BigNat.size_ofUInt64 1) hok2

namespace NumRepr

variable {R : NumRepr}

/-! ## Object access -/

public theorem Lawful.isScalar_eq (hR : R.Lawful) (n : Nat) :
    R.isScalar n = decide (n ≤ maxSmallNat.toNat) := by
  rw [Bool.eq_iff_iff, hR.isScalar_iff]; simp

/-- `toBigNat` gives the normalized `BigNat` of a `Nat` without a sign byte. -/
public theorem toBigNat_spec (hR : R.Lawful) (n : Nat) (hn : n < bigCap) :
    (R.toBigNat n).val = n ∧ (R.toBigNat n).IsNorm ∧ (R.toBigNat n).bytes.size % 8 = 0 := by
  unfold toBigNat
  split
  · next h =>
    have hs := (hR.isScalar_iff n).mp h
    obtain ⟨v, nm⟩ := val_ofUInt64 (R.unbox n).toUInt64
    refine ⟨?_, nm, BigNat.size_ofUInt64 _⟩
    rw [v, USize.toNat_toUInt64, hR.unbox_toNat n hs]
  · next h =>
    have : ¬ n ≤ maxSmallNat.toNat := fun h' => h ((hR.isScalar_iff n).mpr h')
    exact hR.toBig_spec n (by lia) hn

public theorem one_le_toNat_iff (x : USize) : x ≤ 1 ↔ x.toNat ≤ 1 := by
  rw [USize.le_iff_toNat_le, USize.toNat_one]

/-- `ofBigNat` gives the `Nat` of a normalized `BigNat` without a sign byte. -/
public theorem ofBigNat_spec (hR : R.Lawful) (m : BigNat) (hm : m.IsNorm)
    (hs : m.bytes.size % 8 = 0) : R.ofBigNat m = m.val := by
  have hu := m.usize_toNat
  have hl := low64_spec m
  have hsm := maxSmallNat_lt_size
  have hsu := maxSmallNat_lt_usize
  unfold ofBigNat
  split
  · next h1 =>
    have hn1 : m.n ≤ 1 := by have := (one_le_toNat_iff _).mp h1; lia
    have hv : m.val < 2 ^ 64 :=
      Nat.lt_of_lt_of_le m.val_lt (Nat.pow_le_pow_right (by decide) (by lia))
    rw [Nat.mod_eq_of_lt hv] at hl
    simp only
    split
    · next h2 =>
      have h2' := UInt64.le_iff_toNat_le.mp h2
      rw [USize.toNat_toUInt64] at h2'
      have ht : (low64 m).toUSize.toNat = m.val := by
        rw [UInt64.toNat_toUSize, hl, Nat.mod_eq_of_lt (by
          have : USize.size = 2 ^ System.Platform.numBits := rfl
          lia)]
      rw [hR.box_eq _ (by lia), ht]
    · next h2 =>
      have h2' : ¬ (low64 m).toNat ≤ maxSmallNat.toNat := fun h' =>
        h2 (UInt64.le_iff_toNat_le.mpr (by rw [USize.toNat_toUInt64]; exact h'))
      exact hR.ofBig_eq m hm hs (by lia)
  · next h1 =>
    have hn1 : 2 ≤ m.n := by
      have : ¬ m.usize.toNat ≤ 1 := fun h' => h1 ((one_le_toNat_iff _).mpr h')
      lia
    have := m.pow_le_val hm (by lia)
    have : 2 ^ 64 ≤ 2 ^ (64 * (m.n - 1)) := Nat.pow_le_pow_right (by decide) (by lia)
    exact hR.ofBig_eq m hm hs (by lia)

/-- `isZero` tests for `0`. -/
public theorem isZero_iff (hR : R.Lawful) (n : Nat) : R.isZero n = true ↔ n = 0 := by
  unfold isZero
  rw [Bool.and_eq_true, hR.isScalar_iff, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have := hR.unbox_toNat n h1
    rw [h2] at this
    simp at this
    lia
  · rintro rfl
    refine ⟨Nat.zero_le _, ?_⟩
    have := hR.unbox_toNat 0 (Nat.zero_le _)
    exact USize.toNat_inj.mp (by simpa using this)

public theorem box_zero (hR : R.Lawful) : R.box 0 = 0 := by
  rw [hR.box_eq 0 (by simp)]; rfl

/-- `unbox` of a scalar `Nat` as a `USize` is its value. -/
public theorem unbox_toNat' (hR : R.Lawful) (n : Nat) (h : R.isScalar n = true) :
    (R.unbox n).toNat = n := hR.unbox_toNat n ((hR.isScalar_iff n).mp h)

/-! ## `Nat` arithmetic

The `ok` hypotheses state that the `BigNat` computations of the glue do not run out of memory.
-/

public theorem natAdd_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap)
    (hok : (add (R.toBigNat a) (R.toBigNat b)).ok) : R.natAdd a b = a + b := by
  obtain ⟨va, -, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, -, -⟩ := toBigNat_spec hR b hb
  obtain ⟨v, n⟩ := add_spec _ _ hok
  rw [natAdd, ofBigNat_spec hR _ n (size_add _ _), v, va, vb]

public theorem natSucc_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap)
    (hok : (add (R.toBigNat a) (one ())).ok) : R.natSucc a = a + 1 := by
  obtain ⟨va, -, -⟩ := toBigNat_spec hR a ha
  obtain ⟨v, n⟩ := add_spec _ _ hok
  rw [natSucc, ofBigNat_spec hR _ n (size_add _ _), v, va, one, (val_ofUInt64 1).1]
  rfl

public theorem natSub_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap) :
    R.natSub a b = a - b := by
  obtain ⟨va, na, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
  obtain ⟨v, n⟩ := sub_spec _ _ na nb
  rw [natSub, ofBigNat_spec hR _ n (size_sub _ _), v, va, vb]

public theorem natMul_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap)
    (hok : (mul (R.toBigNat a) (R.toBigNat b)).ok) : R.natMul a b = a * b := by
  obtain ⟨va, na, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
  obtain ⟨v, n⟩ := mul_spec _ _ na nb hok
  rw [natMul, ofBigNat_spec hR _ n (size_mul _ _), v, va, vb]

public theorem natOverflowMul_spec (hR : R.Lawful) (a b : USize)
    (hok : (mul (ofUInt64 a.toUInt64) (ofUInt64 b.toUInt64)).ok) :
    R.natOverflowMul a b = a.toNat * b.toNat := by
  obtain ⟨va, na⟩ := val_ofUInt64 a.toUInt64
  obtain ⟨vb, nb⟩ := val_ofUInt64 b.toUInt64
  obtain ⟨v, n⟩ := mul_spec _ _ na nb hok
  rw [natOverflowMul, ofBigNat_spec hR _ n (size_mul _ _), v, va, vb]
  rfl

public theorem natEq_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap) :
    R.natEq a b = decide (a = b) := by
  obtain ⟨va, na, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
  rw [natEq, cmp_spec _ _ na nb, va, vb, Bool.eq_iff_iff, beq_iff_eq, Nat.compare_eq_eq]
  simp

public theorem natLe_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap) :
    R.natLe a b = decide (a ≤ b) := by
  obtain ⟨va, na, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
  rw [natLe, cmp_spec _ _ na nb, va, vb, Bool.eq_iff_iff, bne_iff_ne, ne_eq, Nat.compare_eq_gt]
  simp

public theorem natLt_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap) :
    R.natLt a b = decide (a < b) := by
  obtain ⟨va, na, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
  rw [natLt, cmp_spec _ _ na nb, va, vb, Bool.eq_iff_iff, beq_iff_eq, Nat.compare_eq_lt]
  simp

public theorem natMod_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap)
    (hok : b ≠ 0 → (divMod (R.toBigNat a) (R.toBigNat b)).ok) : R.natMod a b = a % b := by
  unfold natMod
  split
  · next h => rw [(isZero_iff hR b).mp h, Nat.mod_zero]
  · next h =>
    have hb0 : b ≠ 0 := fun h' => h ((isZero_iff hR b).mpr h')
    obtain ⟨va, na, sa⟩ := toBigNat_spec hR a ha
    obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
    obtain ⟨-, v, -, n⟩ := divMod_spec _ _ na nb (hok hb0)
    rw [ofBigNat_spec hR _ n (size_divMod _ _ na nb sa (hok hb0)).2, v, va, vb]

public theorem natLand_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap) :
    R.natLand a b = a &&& b := by
  obtain ⟨va, -, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, -, -⟩ := toBigNat_spec hR b hb
  obtain ⟨v, n⟩ := val_land (R.toBigNat a) (R.toBigNat b)
  rw [natLand, ofBigNat_spec hR _ n (by unfold land; exact BigNat.size_normalize _), v, va, vb]

public theorem natLor_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap) :
    R.natLor a b = a ||| b := by
  obtain ⟨va, na, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
  obtain ⟨v, n⟩ := val_lor (R.toBigNat a) (R.toBigNat b) na nb
  rw [natLor, ofBigNat_spec hR _ n (size_lor _ _), v, va, vb]

public theorem natXor_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap) :
    R.natXor a b = a ^^^ b := by
  obtain ⟨va, -, -⟩ := toBigNat_spec hR a ha
  obtain ⟨vb, -, -⟩ := toBigNat_spec hR b hb
  obtain ⟨v, n⟩ := val_xor (R.toBigNat a) (R.toBigNat b)
  rw [natXor, ofBigNat_spec hR _ n (by unfold Lean.Runtime.Big.xor; exact BigNat.size_normalize _), v, va, vb]

/--
`natShiftLeft` computes `a <<< b` unless it aborts, which it does exactly if `a ≠ 0` and `b` exceeds
`LEAN_MAX_SMALL_NAT` or `2^32 - 1`, or runs out of memory.
-/
public theorem natShiftLeft_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap)
    (hb : a ≠ 0 → b ≤ maxSmallNat.toNat ∧ b < 2 ^ 32)
    (hok : a ≠ 0 → (shiftLeft (R.toBigNat a) (R.unbox b)).ok) : R.natShiftLeft a b = a <<< b := by
  unfold natShiftLeft
  split
  · next h => rw [(isZero_iff hR a).mp h, box_zero hR, Nat.zero_shiftLeft]
  · next h =>
    have ha0 : a ≠ 0 := fun h' => h ((isZero_iff hR a).mpr h')
    obtain ⟨hb1, hb2⟩ := hb ha0
    have hs : R.isScalar b = true := (hR.isScalar_iff b).mpr hb1
    have hu := hR.unbox_toNat b hb1
    have hc : (!R.isScalar b || decide (R.unbox b > uintMax)) = false := by
      simp only [hs, Bool.not_true, Bool.false_or, decide_eq_false_iff_not, gt_iff_lt,
        USize.lt_iff_toNat_lt, hu, uintMax_toNat]
      lia
    rw [hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨va, -, -⟩ := toBigNat_spec hR a ha
    obtain ⟨v, n⟩ := val_shiftLeft _ _ (hok ha0)
    rw [ofBigNat_spec hR _ n (size_shiftLeft _ _), v, va, hu, Nat.shiftLeft_eq]

public theorem eight_maxBytes_le : 8 * maxBytes ≤ maxSmallNat.toNat + 1 := by
  rw [maxSmallNat_toNat]
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]

public theorem natShiftRight_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) :
    R.natShiftRight a b = a >>> b := by
  unfold natShiftRight
  split
  · next h =>
    have hb : ¬ b ≤ maxSmallNat.toNat := by
      intro h'; rw [(hR.isScalar_iff b).mpr h'] at h; simp at h
    rw [box_zero hR, Nat.shiftRight_eq_div_pow, eq_comm, Nat.div_eq_of_lt]
    have := eight_maxBytes_le
    exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by lia))
  · next h =>
    have hs : R.isScalar b = true := by simpa using h
    obtain ⟨va, -, -⟩ := toBigNat_spec hR a ha
    obtain ⟨v, n⟩ := val_shiftRight (R.toBigNat a) (R.unbox b)
    rw [ofBigNat_spec hR _ n (size_shiftRight _ _), v, va, unbox_toNat' hR b hs,
      Nat.shiftRight_eq_div_pow]

public theorem gcdUSize_toNat (a b : USize) : (gcdUSize a b).toNat = Nat.gcd a.toNat b.toNat := by
  fun_induction gcdUSize a b with
  | case1 a => simp
  | case2 a b h ih =>
    rw [ih, USize.toNat_mod, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

public theorem natGcd_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap)
    (hok : maxSmallNat.toNat < max a b → (gcd (R.toBigNat a) (R.toBigNat b)).ok) :
    R.natGcd a b = Nat.gcd a b := by
  unfold natGcd
  split
  · next h =>
    rw [Bool.and_eq_true, hR.isScalar_iff, hR.isScalar_iff] at h
    have hg : Nat.gcd a b ≤ maxSmallNat.toNat := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0, Nat.gcd_zero_left]; exact h.2
      · exact Nat.le_trans (Nat.gcd_le_left _ h0) h.1
    rw [hR.box_eq _ (by rw [gcdUSize_toNat, hR.unbox_toNat a h.1, hR.unbox_toNat b h.2]; exact hg),
      gcdUSize_toNat, hR.unbox_toNat a h.1, hR.unbox_toNat b h.2]
  · next h =>
    have hm : maxSmallNat.toNat < max a b := by
      rw [Bool.and_eq_true, hR.isScalar_iff, hR.isScalar_iff] at h
      omega
    obtain ⟨va, na, sa⟩ := toBigNat_spec hR a ha
    obtain ⟨vb, nb, sb⟩ := toBigNat_spec hR b hb
    obtain ⟨v, n⟩ := gcd_spec _ _ na nb (hok hm)
    rw [ofBigNat_spec hR _ n (size_gcd _ _ na nb sa sb (hok hm)), v, va, vb]

public theorem log2_lt_64 (x : Nat) (hx : x < 2 ^ 64) : Nat.log2 x < 64 := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp [Nat.log2_zero]
  · exact (Nat.log2_lt (by lia)).mpr hx

public theorem log2USize_toNat (n : USize) : (log2USize n).toNat = Nat.log2 n.toNat := by
  unfold log2USize
  have h1 := log2_lt_64 n.toNat (Nat.lt_of_lt_of_le n.toNat_lt_size USize.size_le)
  have h2 : (64 : Nat) ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [UInt64.toNat_toUSize, UInt64.toNat_log2', USize.toNat_toUInt64, Nat.mod_eq_of_lt (by lia)]

public theorem natLog2_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    R.natLog2 a = Nat.log2 a := by
  unfold natLog2
  split
  · next h =>
    have hu := unbox_toNat' hR a h
    have := log2_lt_64 (R.unbox a).toNat
      (Nat.lt_of_lt_of_le (R.unbox a).toNat_lt_size USize.size_le)
    have hm : 64 ≤ maxSmallNat.toNat := by
      rw [maxSmallNat_toNat]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
    rw [hR.box_eq _ (by rw [log2USize_toNat]; lia), log2USize_toNat, hu]
  · obtain ⟨va, na, -⟩ := toBigNat_spec hR a ha
    rw [log2_spec _ na, va]

/-! ## Construction -/

public theorem usizeToNat_spec (hR : R.Lawful) (n : USize) : R.usizeToNat n = n.toNat := by
  unfold usizeToNat
  split
  · next h => exact hR.box_eq n (USize.le_iff_toNat_le.mp h)
  · next h =>
    obtain ⟨v, nm⟩ := val_ofUInt64 n.toUInt64
    rw [hR.ofBig_eq _ nm (BigNat.size_ofUInt64 _) (by
      rw [v, USize.toNat_toUInt64]
      exact Nat.lt_of_not_le (fun h' => h (USize.le_iff_toNat_le.mpr h'))),
      v, USize.toNat_toUInt64]

public theorem uint64ToNat_spec (hR : R.Lawful) (n : UInt64) : R.uint64ToNat n = n.toNat := by
  unfold uint64ToNat
  have hsu := maxSmallNat_lt_usize
  split
  · next h =>
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [USize.toNat_toUInt64] at h'
    have ht : n.toUSize.toNat = n.toNat := by
      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by
        have : USize.size = 2 ^ System.Platform.numBits := rfl
        lia)]
    rw [hR.box_eq _ (by lia), ht]
  · next h =>
    obtain ⟨v, nm⟩ := val_ofUInt64 n
    have h' : ¬ n.toNat ≤ maxSmallNat.toNat := fun h' =>
      h (UInt64.le_iff_toNat_le.mpr (by rw [USize.toNat_toUInt64]; exact h'))
    rw [hR.ofBig_eq _ nm (BigNat.size_ofUInt64 _) (by lia), v]

/-- `(a1 * 2^64 + a0) / d`, digit by digit. -/
public theorem div21_eq (a1 a0 d : Nat) (hd : 0 < d) :
    (a1 * 2 ^ 64 + a0) / d = a1 / d * 2 ^ 64 + (a1 % d * 2 ^ 64 + a0) / d := by
  have e : a1 * 2 ^ 64 + a0 = (a1 % d * 2 ^ 64 + a0) + (a1 / d * 2 ^ 64) * d := by
    have := Nat.mod_add_div' a1 d
    rw [Nat.mul_right_comm]
    conv => lhs; rw [← this]
    rw [Nat.add_mul]; lia
  rw [e, Nat.add_mul_div_right _ _ hd, Nat.add_comm]

public theorem natDiv_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap) (hb : b < bigCap)
    (hok : b ≠ 0 → (divMod (R.toBigNat a) (R.toBigNat b)).ok) : R.natDiv a b = a / b := by
  unfold natDiv
  split
  · next h => rw [(isZero_iff hR b).mp h, box_zero hR, Nat.div_zero]
  · next h =>
    have hb0 : b ≠ 0 := fun h' => h ((isZero_iff hR b).mpr h')
    obtain ⟨va, na, sa⟩ := toBigNat_spec hR a ha
    obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
    dsimp only
    split
    · next h1 =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      have hnb : (R.toBigNat b).n ≤ 1 := (usize_le_one _).mp (by rw [h1.1]; exact USize.le_refl _)
      have hd : (low64 (R.toBigNat b)).toNat = b := by rw [val_of_n_le_one _ hnb, vb]
      have hav := val21_getOr0 (R.toBigNat a) (n_le_two _ h1.2)
      rw [va] at hav
      unfold val21 at hav
      have hl : low64 (R.toBigNat a) = getOr0 (R.toBigNat a) 0 := rfl
      rw [hl]
      generalize low64 (R.toBigNat b) = d at hd ⊢
      generalize getOr0 (R.toBigNat a) 1 = a1 at hav ⊢
      generalize getOr0 (R.toBigNat a) 0 = a0 at hav ⊢
      have hd0 : 0 < d.toNat := by lia
      have hm : (a1 % d).toNat < d.toNat := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hd0
      have hq0 := UInt64.toNat_divWide (lo := a0) hm
      have hq1 : (a1 / d).toNat = a1.toNat / d.toNat := UInt64.toNat_div _ _
      have key : a / b = (a1 / d).toNat * 2 ^ 64 + (UInt64.divWide (a1 % d) a0 d).toNat := by
        rw [hq0, hq1, UInt64.toNat_mod, ← hd, ← hav, div21_eq _ _ _ hd0]
      split
      · next hq =>
        have : (a1 / d).toNat = 0 := by rw [beq_iff_eq] at hq; rw [hq]; rfl
        rw [uint64ToNat_spec hR, key, this, Nat.zero_mul, Nat.zero_add]
      · next hq =>
        have hq' : (a1 / d).toNat ≠ 0 := fun e => hq (by
          rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [e]; rfl))
        obtain ⟨v, nm⟩ := val_ofWords2 (UInt64.divWide (a1 % d) a0 d) (a1 / d)
        have := maxSmallNat_lt_size
        rw [hR.ofBig_eq _ nm (by unfold ofWords2; exact BigNat.size_normalize _) (by
          rw [v]; have : 2 ^ 64 ≤ (a1 / d).toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by lia)
          lia), v, key, Nat.add_comm]
    · have hok' := div_ok_of_divMod_ok _ _ na nb (hok hb0)
      obtain ⟨v, n⟩ := div_spec _ _ na nb hok'
      rw [ofBigNat_spec hR _ n (size_div _ _ na nb sa hok'), v, va, vb]

public theorem usize_repr_toList (n : USize) : n.repr.toList = Nat.toDigits 10 n.toNat := by
  unfold USize.repr
  exact String.toList_ofList

public theorem natToDecimal_spec (hR : R.Lawful) (n : Nat) (hn : n < bigCap)
    (hok : (toDecimal (R.toBigNat n)).ok) : (R.natToDecimal n).toList = Nat.toDigits 10 n := by
  unfold natToDecimal
  split
  · next h => rw [usize_repr_toList, unbox_toNat' hR n h]
  · next h =>
    have hs : ¬ n ≤ maxSmallNat.toNat := fun h' => h ((hR.isScalar_iff n).mpr h')
    obtain ⟨v, nm, -⟩ := hR.toBig_spec n (by lia) hn
    dsimp only
    split
    · next h1 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      have hl : (low64 (R.toBig n)).toNat = n := by
        rw [val_of_n_le_one _ ((usize_le_one _).mp h1.1), v]
      have hu : (low64 (R.toBig n)).toUSize.toNat = n := by
        have h2 := congrArg UInt64.toNat h1.2
        rw [USize.toNat_toUInt64] at h2
        rw [h2, hl]
      rw [usize_repr_toList, hu]
    · have ht : R.toBigNat n = R.toBig n := by simp [toBigNat, h]
      rw [ht] at hok
      rw [toDecimal_spec _ nm hok, v]

/-- `natToDecimal` computes `Nat.repr`, which `Nat.reprFast` calls it for. -/
public theorem natToDecimal_eq_repr (hR : R.Lawful) (n : Nat) (hn : n < bigCap)
    (hok : (toDecimal (R.toBigNat n)).ok) : R.natToDecimal n = n.repr :=
  String.toList_injective (by
    rw [natToDecimal_spec hR n hn hok]
    show _ = (String.ofList (Nat.toDigits 10 n)).toList
    rw [String.toList_ofList])

/-! ## Conversions to fixed-width integers -/

public theorem low64_toBigNat (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    (low64 (R.toBigNat a)).toNat = a % 2 ^ 64 := by
  obtain ⟨v, -, -⟩ := toBigNat_spec hR a ha
  rw [low64_spec, v]

public theorem uint8OfNat_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    R.uint8OfNat a = UInt8.ofNat a := by
  apply UInt8.toNat_inj.mp
  rw [uint8OfNat, UInt64.toNat_toUInt8, low64_toBigNat hR a ha, UInt8.toNat_ofNat',
    Nat.mod_mod_of_dvd _ (by decide)]

public theorem uint16OfNat_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    R.uint16OfNat a = UInt16.ofNat a := by
  apply UInt16.toNat_inj.mp
  rw [uint16OfNat, UInt64.toNat_toUInt16, low64_toBigNat hR a ha, UInt16.toNat_ofNat',
    Nat.mod_mod_of_dvd _ (by decide)]

public theorem uint32OfNat_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    R.uint32OfNat a = UInt32.ofNat a := by
  apply UInt32.toNat_inj.mp
  rw [uint32OfNat, UInt64.toNat_toUInt32, low64_toBigNat hR a ha, UInt32.toNat_ofNat',
    Nat.mod_mod_of_dvd _ (by decide)]

public theorem uint64OfNat_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    R.uint64OfNat a = UInt64.ofNat a := by
  apply UInt64.toNat_inj.mp
  rw [uint64OfNat, low64_toBigNat hR a ha, UInt64.toNat_ofNat']

public theorem usizeOfNat_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    R.usizeOfNat a = USize.ofNat a := by
  apply USize.toNat_inj.mp
  have hd : 2 ^ System.Platform.numBits ∣ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [usizeOfNat, UInt64.toNat_toUSize, low64_toBigNat hR a ha, USize.toNat_ofNat',
    Nat.mod_mod_of_dvd _ hd]

/-! ## `Int` access -/

public theorem int64_toInt_cond (v : Int64) : v.toInt = if 2 * v.toUInt64.toNat < 2 ^ 64 then
    (v.toUInt64.toNat : Int) else (v.toUInt64.toNat : Int) - 2 ^ 64 := by
  rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]; rfl

public theorem uint64_toInt64_toInt_cond (x : UInt64) : x.toInt64.toInt =
    if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 :=
  int64_toInt_cond _

public theorem uint32_toInt32_toInt_cond (x : UInt32) : x.toInt32.toInt =
    if 2 * x.toNat < 2 ^ 32 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 32 := by
  rw [Int32.toInt, BitVec.toInt_eq_toNat_cond]; rfl

public theorem uint32_bit30 (v : UInt32) (h : v < 0x80000000) :
    (v &&& 0x40000000 == 0) = decide (v < 0x40000000) := by
  revert h; bv_decide

public theorem uint32_or_bit31 (v : UInt32) (h : v < 0x80000000) :
    (v ||| 0x80000000) = v + 0x80000000 := by
  revert h; bv_decide

public theorem smallIntBound_cases :
    (System.Platform.numBits = 64 ∧ smallIntBound.toNat = 2 ^ 31) ∨
      (System.Platform.numBits = 32 ∧ smallIntBound.toNat = 2 ^ 30) := by
  rw [smallIntBound_toNat]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- `scalarToInt64` gives the value of a scalar `Int`. -/
public theorem scalarToInt64_toInt (hR : R.Lawful) (i : Int)
    (h1 : -(smallIntBound.toNat : Int) ≤ i) (h2 : i < smallIntBound.toNat) :
    (R.scalarToInt64 i).toInt = i := by
  have hu := hR.unboxInt_toNat i h1 h2
  unfold scalarToInt64
  generalize hv : (R.unboxInt i).toUInt32 = v
  have hvn : v.toNat = (i % (2 * smallIntBound.toNat : Int)).toNat := by
    rw [← hv, USize.toNat_toUInt32, hu]
  rcases smallIntBound_cases with ⟨h, hB⟩ | ⟨h, hB⟩
  · rw [hB] at hvn h1 h2
    simp only [h, BEq.rfl, Bool.true_or, ↓reduceIte, Int32.toInt_toInt64,
      uint32_toInt32_toInt_cond]
    split <;> lia
  · rw [hB] at hvn h1 h2
    have hv31 : v < 0x80000000 := UInt32.lt_iff_toNat_lt.mpr (by simp; lia)
    have h64 : (System.Platform.numBits == 64) = false := by simp [h]
    simp only [h64, Bool.false_or, uint32_bit30 v hv31, decide_eq_true_eq]
    split
    · next hlt =>
      have := UInt32.lt_iff_toNat_lt.mp hlt
      simp only [Int32.toInt_toInt64, uint32_toInt32_toInt_cond]
      simp at this
      split <;> lia
    · next hlt =>
      have := UInt32.lt_iff_toNat_lt.mp hv31
      have h3 : ¬ v.toNat < 2 ^ 30 := fun h' => hlt (UInt32.lt_iff_toNat_lt.mpr (by simpa using h'))
      simp only [Int32.toInt_toInt64, uint32_toInt32_toInt_cond, uint32_or_bit31 v hv31,
        UInt32.toNat_add]
      simp at this ⊢
      split <;> lia

public theorem isNegBig_eq (b : ByteArray) (h : b.size < USize.size) :
    isNegBig b = decide (b.size % 8 = 1) := by
  have h7 : (7 : USize).toNat = 2 ^ 3 - 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have ht : (b.usize &&& 7).toNat = b.size % 8 := by
    rw [USize.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod, ByteArray.usize,
      Nat.toUSize_eq, USize.toNat_ofNat_of_lt' h]
  unfold isNegBig
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← USize.toNat_inj, ht, USize.toNat_one]

public theorem size_lt_usize (m : BigNat) : m.bytes.size < USize.size := by
  have := m.size_le; have := maxBytes_lt; have := one_le_maxBytes; lia

/--
`toBigInt` gives a `BigInt` of the value of an `Int`, with a normalized magnitude and a sign that
tells whether the `Int` is negative.
-/
public theorem toBigInt_spec (hR : R.Lawful) (i : Int) (hi : i.natAbs < bigCap) :
    (R.toBigInt i).val = i ∧ (R.toBigInt i).mag.IsNorm ∧ (R.toBigInt i).isNeg = decide (i < 0) := by
  unfold toBigInt
  split
  · next h =>
    obtain ⟨h1, h2⟩ := (hR.isScalarInt_iff i).mp h
    have hv := scalarToInt64_toInt hR i h1 h2
    have hc := int64_toInt_cond (R.scalarToInt64 i)
    have hx := (R.scalarToInt64 i).toUInt64.toNat_lt
    simp only
    split
    · next hneg =>
      have hneg' : (R.scalarToInt64 i).toInt < 0 := by
        have := Int64.lt_iff_toInt_lt.mp hneg; rwa [Int64.toInt_zero] at this
      obtain ⟨v, n⟩ := val_ofUInt64 (0 - (R.scalarToInt64 i).toUInt64)
      have hs := UInt64.toNat_sub 0 (R.scalarToInt64 i).toUInt64
      simp only [UInt64.toNat_zero] at hs
      refine ⟨?_, n, ?_⟩
      · simp only [BigInt.val, ↓reduceIte, v, hs]
        split at hc <;> lia
      · simp; lia
    · next hneg =>
      have hneg' : ¬ (R.scalarToInt64 i).toInt < 0 := by
        intro h'; apply hneg; apply Int64.lt_iff_toInt_lt.mpr; rwa [Int64.toInt_zero]
      obtain ⟨v, n⟩ := val_ofUInt64 (R.scalarToInt64 i).toUInt64
      refine ⟨?_, n, ?_⟩
      · simp only [BigInt.val, Bool.false_eq_true, ↓reduceIte, v]
        split at hc <;> lia
      · simp; lia
  · next h =>
    have hns : ¬(-(smallIntBound.toNat : Int) ≤ i ∧ i < smallIntBound.toNat) :=
      fun h' => h ((hR.isScalarInt_iff i).mpr h')
    obtain ⟨v, n, s⟩ := hR.intToBig_spec i hns hi
    have hneg : isNegBig (R.intToBig i).bytes = decide (i < 0) := by
      rw [isNegBig_eq _ (size_lt_usize _), Bool.eq_iff_iff, decide_eq_true_eq,
        decide_eq_true_eq, s]
    refine ⟨?_, n, hneg⟩
    simp only [BigInt.val, hneg, v, decide_eq_true_eq]
    split <;> lia

/-- `ofIntBytes` applied to bytes that agree with a normalized `BigNat` on its digits. -/
public theorem ofIntBytes_congr (hR : R.Lawful) (m : BigNat) (hm : m.IsNorm) (b : ByteArray)
    (neg : Bool) (hsize : b.size = m.n * 8 + (if neg then 1 else 0))
    (hb : ∀ i, i < m.n * 8 → b[i]! = m.bytes[i]!)
    (hlast : neg = true → b[b.size - 1]! = 1)
    (hrange : if neg then smallIntBound.toNat < m.val else smallIntBound.toNat ≤ m.val) :
    R.ofIntBytes b = if neg then -(m.val : Int) else m.val := by
  have hn := m.n_le
  have hm8 := maxBytes_mod_eight
  have hs1 : b.size % 8 ≤ 1 := by cases neg <;> simp at hsize <;> lia
  have hs2 : b.size ≤ maxBytes + 1 := by cases neg <;> simp at hsize <;> lia
  let M : BigNat := ⟨b, hs1, hs2⟩
  have hMn : M.n = m.n := by
    show b.size / 8 = m.n
    cases neg <;> simp at hsize <;> lia
  have hMb : ∀ i, i < M.n * 8 → M.bytes[i]! = m.bytes[i]! := by rw [hMn]; exact hb
  have hv : M.val = m.val := BigNat.val_congr M m hMn hMb
  have hN : M.IsNorm := BigNat.isNorm_congr m M hMn.symm (fun i hi => (hMb i (by lia)).symm) hm
  have hs : (b.size % 8 = 1) ↔ neg = true := by cases neg <;> simp at hsize ⊢ <;> lia
  have := hR.ofIntBytes_eq M hN (fun h => hlast (hs.mp h)) (by
    simp only [M, hv]; cases neg <;> simp at hs hrange ⊢ <;> simp [hs, hrange])
  change R.ofIntBytes M.bytes = _
  rw [this]
  simp only [M, hv]
  cases neg <;> simp at hs ⊢ <;> simp [hs]

/-- `ofIntMag` gives the `Int` with the given sign and normalized magnitude. -/
public theorem ofIntMag_spec (hR : R.Lawful) (neg : Bool) (m : BigNat) (hm : m.IsNorm) :
    R.ofIntMag neg m = if neg then -(m.val : Int) else m.val := by
  have hl := low64_spec m
  have hu := m.usize_toNat
  have hB : 2 ^ 30 ≤ smallIntBound.toNat ∧ smallIntBound.toNat ≤ 2 ^ 31 := by
    rcases smallIntBound_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> lia
  have hsmall : m.n ≤ 1 → (low64 m).toNat = m.val := fun h => by
    rw [hl, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le m.val_lt
      (Nat.pow_le_pow_right (by decide) (by lia)))]
  have hbig : 2 ≤ m.n → 2 ^ 64 ≤ m.val := fun h => Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by lia)) (m.pow_le_val hm (by lia))
  have hmn : m.n * 8 ≤ m.bytes.size := m.n_mul_eight_le
  have hmn' : m.bytes.size ≤ m.n * 8 + 1 := m.size_le_n_mul_eight
  -- the magnitude without a sign byte
  have hsh : (m.usize <<< 3).toNat = m.n * 8 := by
    rw [BigNat.shiftLeft_toNat _ (by have := m.n_le; have := maxBytes_lt; lia), hu]
  have h7 : (m.bytes.usize &&& 7 == 0) = decide (m.bytes.size % 8 = 0) := by
    have h7 : (7 : USize).toNat = 2 ^ 3 - 1 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← USize.toNat_inj, USize.toNat_and, h7,
      Nat.and_two_pow_sub_one_eq_mod, ByteArray.usize, Nat.toUSize_eq,
      USize.toNat_ofNat_of_lt' (size_lt_usize m)]
    simp
  have hb1 : ∀ b1 : ByteArray,
      b1 = (if m.bytes.usize &&& 7 == 0 then m.bytes else m.bytes.shrink (m.usize <<< 3).toNat) →
      b1.size = m.n * 8 ∧ ∀ i, i < m.n * 8 → b1[i]! = m.bytes[i]! := by
    intro b1 hb1
    rw [h7] at hb1
    split at hb1
    · next h => subst hb1; simp at h; exact ⟨by lia, fun _ _ => rfl⟩
    · subst hb1
      rw [hsh]
      exact ⟨by rw [BigNat.size_shrink]; lia, fun i hi => BigNat.getElem!_shrink _ _ _ hi⟩
  unfold ofIntMag
  dsimp only
  generalize hb1e : (if m.bytes.usize &&& 7 == 0 then m.bytes
    else m.bytes.shrink (m.usize <<< 3).toNat) = b1
  obtain ⟨hb1s, hb1b⟩ := hb1 b1 hb1e.symm
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hn1 : m.n ≤ 1 := by have := (one_le_toNat_iff _).mp h.1; lia
      have hlt := UInt64.lt_iff_toNat_lt.mp h.2
      rw [hsmall hn1] at hlt
      have hc := uint64_toInt64_toInt_cond (low64 m)
      rw [hsmall hn1] at hc
      rw [hR.ofSmallInt64_eq _ (by split at hc <;> lia) (by split at hc <;> lia)]
      split at hc <;> lia
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
      refine ofIntBytes_congr hR m hm b1 false (by simp [hb1s]) hb1b (by simp) ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hn1 : m.n ≤ 1
      · have := mt UInt64.lt_iff_toNat_lt.mpr (h ((one_le_toNat_iff _).mpr (by lia)))
        rw [hsmall hn1] at this; lia
      · have := hbig (by lia); lia
  · simp only [↓reduceIte]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hn1 : m.n ≤ 1 := by have := (one_le_toNat_iff _).mp h.1; lia
      have hle := UInt64.le_iff_toNat_le.mp h.2
      rw [hsmall hn1] at hle
      have hc := uint64_toInt64_toInt_cond (0 - low64 m)
      have hs := UInt64.toNat_sub 0 (low64 m)
      simp only [UInt64.toNat_zero] at hs
      rw [hs, hsmall hn1] at hc
      rw [hR.ofSmallInt64_eq _ (by split at hc <;> lia) (by split at hc <;> lia)]
      split at hc <;> lia
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
      refine ofIntBytes_congr hR m hm (b1.push 1) true (by simp [ByteArray.size_push, hb1s])
        (fun i hi => by rw [ByteArray.getElem!_push_lt _ _ _ (by lia)]; exact hb1b i hi)
        (fun _ => by
          simp only [ByteArray.size_push, Nat.add_sub_cancel, ByteArray.getElem!_push_eq]) ?_
      simp only [↓reduceIte]
      by_cases hn1 : m.n ≤ 1
      · have := mt UInt64.le_iff_toNat_le.mpr (h ((one_le_toNat_iff _).mpr (by lia)))
        rw [hsmall hn1] at this; lia
      · have := hbig (by lia); lia

public theorem ofBigInt_spec (hR : R.Lawful) (x : BigInt) (hx : x.mag.IsNorm) :
    R.ofBigInt x = x.val := by
  obtain ⟨n, m⟩ := x
  simp only [ofBigInt]
  rw [ofIntMag_spec hR n m hx]
  rfl

/-! ## `Int` arithmetic -/

/--
`intBinop f` computes `op` if `f` does on normalized magnitudes, unless `f` runs out of memory.
-/
public theorem intBinop_spec (hR : R.Lawful) (f : BigInt → BigInt → Res BigInt)
    (op : Int → Int → Int)
    (hf : ∀ x y : BigInt, x.mag.IsNorm → y.mag.IsNorm → (f x y).ok →
      (f x y).get.val = op x.val y.val ∧ (f x y).get.mag.IsNorm)
    (a b : Int) (ha : a.natAbs < bigCap) (hb : b.natAbs < bigCap)
    (hok : (f (R.toBigInt a) (R.toBigInt b)).ok) : R.intBinop f a b = op a b := by
  obtain ⟨va, na, -⟩ := toBigInt_spec hR a ha
  obtain ⟨vb, nb, -⟩ := toBigInt_spec hR b hb
  obtain ⟨v, n⟩ := hf _ _ na nb hok
  unfold intBinop
  generalize R.toBigInt a = A at *
  generalize R.toBigInt b = B at *
  obtain ⟨xa, ma⟩ := A
  obtain ⟨xb, mb⟩ := B
  dsimp only
  rw [ofBigInt_spec hR _ n, v, va, vb]

public theorem intAdd_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) (hok : (BigInt.add (R.toBigInt a) (R.toBigInt b)).ok) :
    R.intBinop BigInt.add a b = a + b :=
  intBinop_spec hR _ _ BigInt.add_spec a b ha hb hok

public theorem intSub_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) (hok : (BigInt.sub (R.toBigInt a) (R.toBigInt b)).ok) :
    R.intBinop BigInt.sub a b = a - b :=
  intBinop_spec hR _ _ BigInt.sub_spec a b ha hb hok

public theorem intMul_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) (hok : (BigInt.mul (R.toBigInt a) (R.toBigInt b)).ok) :
    R.intBinop BigInt.mul a b = a * b :=
  intBinop_spec hR _ _ BigInt.mul_spec a b ha hb hok

public theorem intDiv_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) (hok : (BigInt.tdiv (R.toBigInt a) (R.toBigInt b)).ok) :
    R.intBinop BigInt.tdiv a b = a.tdiv b :=
  intBinop_spec hR _ _ BigInt.val_tdiv a b ha hb hok

public theorem intMod_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) (hok : (BigInt.tmod (R.toBigInt a) (R.toBigInt b)).ok) :
    R.intBinop BigInt.tmod a b = a.tmod b :=
  intBinop_spec hR _ _ BigInt.val_tmod a b ha hb hok

public theorem intEDiv_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) (hok : (BigInt.ediv (R.toBigInt a) (R.toBigInt b)).ok) :
    R.intBinop BigInt.ediv a b = a / b :=
  intBinop_spec hR _ _ BigInt.val_ediv a b ha hb hok

public theorem intEMod_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) (hok : (BigInt.emod (R.toBigInt a) (R.toBigInt b)).ok) :
    R.intBinop BigInt.emod a b = a % b :=
  intBinop_spec hR _ _ BigInt.val_emod a b ha hb hok

public theorem intNeg_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    R.intNeg a = -a := by
  obtain ⟨va, na, -⟩ := toBigInt_spec hR a ha
  unfold intNeg
  generalize R.toBigInt a = A at *
  obtain ⟨n, m⟩ := A
  dsimp only
  rw [ofIntMag_spec hR _ _ na, ← va]
  cases n <;> simp [BigInt.val]

public theorem intCmp_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) : R.intCmp a b = compare a b := by
  obtain ⟨va, na, -⟩ := toBigInt_spec hR a ha
  obtain ⟨vb, nb, -⟩ := toBigInt_spec hR b hb
  unfold intCmp
  generalize R.toBigInt a = A at *
  generalize R.toBigInt b = B at *
  obtain ⟨xa, ma⟩ := A
  obtain ⟨xb, mb⟩ := B
  dsimp only
  rw [BigInt.cmp_spec _ _ na nb, va, vb]

public theorem intEq_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) : R.intEq a b = decide (a = b) := by
  rw [intEq, intCmp_spec hR a b ha hb, Bool.eq_iff_iff, beq_iff_eq, Int.compare_eq_eq]
  simp

public theorem intLe_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) : R.intLe a b = decide (a ≤ b) := by
  rw [intLe, intCmp_spec hR a b ha hb, Bool.eq_iff_iff, bne_iff_ne, ne_eq, Int.compare_eq_gt]
  simp

public theorem intLt_spec (hR : R.Lawful) (a b : Int) (ha : a.natAbs < bigCap)
    (hb : b.natAbs < bigCap) : R.intLt a b = decide (a < b) := by
  rw [intLt, intCmp_spec hR a b ha hb, Bool.eq_iff_iff, beq_iff_eq, Int.compare_eq_lt]
  simp

public theorem intNonneg_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    R.intNonneg a = decide (0 ≤ a) := by
  obtain ⟨-, -, s⟩ := toBigInt_spec hR a ha
  unfold intNonneg
  generalize R.toBigInt a = A at *
  obtain ⟨n, m⟩ := A
  simp only at s
  dsimp only
  rw [s]
  by_cases h : a < 0
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq, decide_eq_false_iff_not]; lia
  · simp only [h, decide_false, Bool.not_false, Bool.true_eq, decide_eq_true_eq]; lia

/--
`intToNat` converts a non-negative big `Int`; `lean_int_to_nat` calls it only for those.
-/
public theorem intToNat_spec (hR : R.Lawful) (a : Int) (h0 : 0 ≤ a)
    (hbig : R.isScalarInt a = false) (ha : a.natAbs < bigCap) : R.intToNat a = a.toNat := by
  have hns : ¬(-(smallIntBound.toNat : Int) ≤ a ∧ a < smallIntBound.toNat) :=
    fun h' => by rw [(hR.isScalarInt_iff a).mpr h'] at hbig; simp at hbig
  obtain ⟨v, n, s⟩ := hR.intToBig_spec a hns ha
  have hs : (R.intToBig a).bytes.size % 8 = 0 := by
    have := (R.intToBig a).size_mod
    have : ¬ (R.intToBig a).bytes.size % 8 = 1 := fun h' => by have := s.mp h'; lia
    lia
  rw [intToNat, ofBigNat_spec hR _ n hs, v]
  lia

/-! ## `Int` construction -/

public theorem usizeToInt_spec (hR : R.Lawful) (n : USize) : R.usizeToInt n = n.toNat := by
  obtain ⟨v, nm⟩ := val_ofUInt64 n.toUInt64
  rw [usizeToInt, ofIntMag_spec hR _ _ nm, v]
  rfl

public theorem int64ToInt_spec (hR : R.Lawful) (n : Int64) : R.int64ToInt n = n.toInt := by
  have hc := int64_toInt_cond n
  have hx := n.toUInt64.toNat_lt
  unfold int64ToInt
  split
  · next hneg =>
    have hneg' : n.toInt < 0 := by
      have := Int64.lt_iff_toInt_lt.mp hneg; rwa [Int64.toInt_zero] at this
    obtain ⟨v, nm⟩ := val_ofUInt64 (0 - n.toUInt64)
    have hs := UInt64.toNat_sub 0 n.toUInt64
    simp only [UInt64.toNat_zero] at hs
    rw [ofIntMag_spec hR _ _ nm, v, hs]
    simp only [↓reduceIte]
    split at hc <;> lia
  · next hneg =>
    have hneg' : ¬ n.toInt < 0 := by
      intro h'; apply hneg; apply Int64.lt_iff_toInt_lt.mpr; rwa [Int64.toInt_zero]
    obtain ⟨v, nm⟩ := val_ofUInt64 n.toUInt64
    rw [ofIntMag_spec hR _ _ nm, v]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split at hc <;> lia

public theorem size_mulAddSmall (a : BigNat) (m k : UInt64) :
    (mulAddSmall a m k).get.bytes.size % 8 = 0 := by
  unfold mulAddSmall
  split
  · exact BigNat.size_normalize _
  · exact size_outOfMemory

public theorem size_ofDigits (b : ByteArray) (lo len : Nat) :
    (ofDigits b lo len).get.bytes.size % 8 = 0 := by
  unfold ofDigits
  simp only [Res.bind_get]
  exact size_mulAddSmall _ _ _

public theorem size_ofDigitsFast (b : ByteArray) (lo len : Nat) :
    (ofDigitsFast b lo len).get.bytes.size % 8 = 0 := by
  unfold ofDigitsFast
  dsimp only
  split
  · exact BigNat.size_normalize _
  · exact size_ofDigits b lo len

public theorem size_ofDigitsRec (pows : Array (BigNat × Nat)) (b : ByteArray) (i : Nat) :
    ∀ lo len, (ofDigitsRec pows b i lo len).get.bytes.size % 8 = 0 := by
  induction i with
  | zero => intro lo len; exact size_ofDigitsFast b lo len
  | succ i ih =>
    intro lo len
    simp only [ofDigitsRec]
    split
    · split
      · simp only [Res.bind_get]
        split
        · simp only [Res.bind_get]; exact size_add _ _
        · exact size_ofDigits b lo len
      · exact ih lo len
    · exact size_ofDigitsFast b lo len

public theorem size_ofDigitsDC (b : ByteArray) (lo len : Nat) :
    (ofDigitsDC b lo len).get.bytes.size % 8 = 0 := by
  unfold ofDigitsDC
  split
  · exact size_ofDigitsFast b lo len
  · simp only [Res.bind_get]; exact size_ofDigitsRec _ b _ lo len

/-- `digitsFrom b i` tests whether the bytes of `b` from `i` on are digits. -/
public theorem allDigits_of_digitsFrom (b : ByteArray) (i : Nat) (h : digitsFrom b i = true) :
    AllDigits b i (b.size - i) := by
  fun_induction digitsFrom b i with
  | case1 i hi ih =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hd, h3⟩ := h
    intro k hk
    cases k with
    | zero => rw [Nat.add_zero, getElem!_pos b i hi]; simpa only [Bool.and_eq_true] using hd
    | succ k =>
      have := ih h3 k (by lia)
      rwa [Nat.add_assoc, Nat.add_comm 1 k] at this
  | case2 i hi => intro k hk; lia

/--
`natOfDecimal` parses a non-empty string of decimal digits; it aborts on other strings.
-/
public theorem natOfDecimal_spec (hR : R.Lawful) (s : String)
    (h : 0 < s.toUTF8.size ∧ digitsFrom s.toUTF8 0 = true)
    (hok : (ofDigitsDC s.toUTF8 0 s.toUTF8.size).ok) :
    R.natOfDecimal s = decRange s.toUTF8 0 s.toUTF8.size := by
  obtain ⟨v, n⟩ := ofDigitsDC_spec s.toUTF8 0 s.toUTF8.size (by lia)
    (by simpa using allDigits_of_digitsFrom _ _ h.2) hok
  unfold natOfDecimal
  dsimp only
  have hc : (decide (0 < s.toUTF8.size) && digitsFrom s.toUTF8 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h
  simp only [hc, ↓reduceIte]
  rw [ofBigNat_spec hR _ n (size_ofDigitsDC _ _ _), v]

/--
`intOfDecimal` parses a non-empty string of decimal digits after an optional `-`; it aborts on
other strings.
-/
public theorem intOfDecimal_spec (hR : R.Lawful) (s : String) (neg : Bool)
    (hneg : neg = if h : 0 < s.toUTF8.size then s.toUTF8[0] == '-'.toUInt8 else false)
    (h : (if neg then 1 else 0) < s.toUTF8.size ∧
      digitsFrom s.toUTF8 (if neg then 1 else 0) = true)
    (hok : (ofDigitsDC s.toUTF8 (if neg then 1 else 0)
      (s.toUTF8.size - if neg then 1 else 0)).ok) :
    R.intOfDecimal s =
      let d := decRange s.toUTF8 (if neg then 1 else 0) (s.toUTF8.size - if neg then 1 else 0)
      if neg then -(d : Int) else d := by
  obtain ⟨v, n⟩ := ofDigitsDC_spec s.toUTF8 _ _ (by lia) (allDigits_of_digitsFrom _ _ h.2) hok
  unfold intOfDecimal
  dsimp only
  rw [← hneg]
  have hc : (decide ((if neg = true then 1 else 0) < s.toUTF8.size) &&
      digitsFrom s.toUTF8 (if neg = true then 1 else 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h
  simp only [hc, ↓reduceIte]
  rw [ofIntMag_spec hR _ _ n, v]

/-! ## Conversions of `Int`s to fixed-width integers -/

public theorem low64Int_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    (R.low64Int a).toNat = (a % 2 ^ 64).toNat := by
  obtain ⟨va, -, -⟩ := toBigInt_spec hR a ha
  unfold low64Int
  generalize R.toBigInt a = A at *
  obtain ⟨n, m⟩ := A
  dsimp only
  have := BigInt.low64_spec ⟨n, m⟩
  rw [va] at this
  lia

public theorem int8OfInt_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    R.int8OfInt a = Int8.ofInt a := by
  have hl := low64Int_spec hR a ha
  apply Int8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  rw [Int8.toBitVec_ofInt, BitVec.toNat_ofInt, int8OfInt, UInt8.toBitVec_toInt8]
  change (R.low64Int a).toUInt8.toNat = _
  rw [UInt64.toNat_toUInt8, hl]
  lia

public theorem int16OfInt_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    R.int16OfInt a = Int16.ofInt a := by
  have hl := low64Int_spec hR a ha
  apply Int16.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  rw [Int16.toBitVec_ofInt, BitVec.toNat_ofInt, int16OfInt, UInt16.toBitVec_toInt16]
  change (R.low64Int a).toUInt16.toNat = _
  rw [UInt64.toNat_toUInt16, hl]
  lia

public theorem int32OfInt_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    R.int32OfInt a = Int32.ofInt a := by
  have hl := low64Int_spec hR a ha
  apply Int32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  rw [Int32.toBitVec_ofInt, BitVec.toNat_ofInt, int32OfInt, UInt32.toBitVec_toInt32]
  change (R.low64Int a).toUInt32.toNat = _
  rw [UInt64.toNat_toUInt32, hl]
  lia

public theorem int64OfInt_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    R.int64OfInt a = Int64.ofInt a := by
  have hl := low64Int_spec hR a ha
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofInt, BitVec.toNat_ofInt, int64OfInt, UInt64.toBitVec_toInt64]
  change (R.low64Int a).toNat = _
  rw [hl]
  rfl

public theorem isizeOfInt_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    R.isizeOfInt a = ISize.ofInt a := by
  have hl := low64Int_spec hR a ha
  apply ISize.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  rw [ISize.toBitVec_ofInt, BitVec.toNat_ofInt, isizeOfInt]
  change (R.low64Int a).toUSize.toNat = _
  rw [UInt64.toNat_toUSize, hl]
  rcases System.Platform.numBits_eq with h | h <;> simp only [h] <;> lia

/-! ## Trailing zeros -/

public theorem testBit_lt_trailingZeros (n j : Nat) (hj : j < n.trailingZeros) :
    n.testBit j = false := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    cases h : n.testBit j
    · rfl
    · have := Nat.trailingZeros_eq_of_testBit h (fun k hk => ih k hk (by lia)); lia

public theorem mod_two_pow_trailingZeros (n : Nat) : n % 2 ^ n.trailingZeros = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hj : j < n.trailingZeros
  · simp [hj, testBit_lt_trailingZeros n j hj]
  · simp [hj]

public theorem lowbit_u64 (x t : UInt64) (ht : t < 64) (h1 : (x >>> t) <<< t = x)
    (h2 : (x >>> t) &&& 1 = 1) : x &&& ((0 : UInt64) - x) = 1 <<< t := by
  revert ht h1 h2; bv_decide

public theorem lowbit_u32 (x t : UInt32) (ht : t < 32) (h1 : (x >>> t) <<< t = x)
    (h2 : (x >>> t) &&& 1 = 1) : x &&& ((0 : UInt32) - x) = 1 <<< t := by
  revert ht h1 h2; bv_decide

/-- The lowest set bit of `x < 2^w`, computed as `x &&& -x` modulo `2^w`. -/
public theorem lowbit_nat (w : Nat) (hw : w = 32 ∨ w = 64) (x : Nat) (hx : x < 2 ^ w) :
    x &&& ((2 ^ w - x) % 2 ^ w) = if x = 0 then 0 else 2 ^ x.trailingZeros := by
  split
  · next h => subst h; simp
  · next hx0 =>
    have hk := Nat.trailingZeros_lt_of_lt_two_pow hx0 hx
    have hm := mod_two_pow_trailingZeros x
    have hd : x >>> x.trailingZeros <<< x.trailingZeros = x := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have := Nat.mod_add_div x (2 ^ x.trailingZeros)
      rw [hm, Nat.zero_add] at this
      rw [Nat.mul_comm]; exact this
    have hb : (x >>> x.trailingZeros) % 2 = 1 := by
      have := Nat.testBit_trailingZeros hx0
      rw [Nat.testBit_eq_decide_div_mod_eq] at this
      rw [Nat.shiftRight_eq_div_pow]; simpa using this
    rcases hw with hw | hw <;> subst hw
    · have e1 : x.trailingZeros % 2 ^ 32 = x.trailingZeros := Nat.mod_eq_of_lt (by lia)
      have e2 : x.trailingZeros % 32 = x.trailingZeros := Nat.mod_eq_of_lt (by lia)
      have e3 : x % 2 ^ 32 = x := Nat.mod_eq_of_lt hx
      have e4 : 2 ^ x.trailingZeros % 2 ^ 32 = 2 ^ x.trailingZeros :=
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)
      have := lowbit_u32 (UInt32.ofNat x) (UInt32.ofNat x.trailingZeros)
        (UInt32.lt_iff_toNat_lt.mpr (by simp; lia))
        (UInt32.toNat_inj.mp (by
          simp only [UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, UInt32.toNat_ofNat', e1,
            e2, e3, hd]))
        (UInt32.toNat_inj.mp (by
          simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
            UInt32.toNat_one, e1, e2, e3, Nat.and_one_is_mod, hb]))
      have := congrArg UInt32.toNat this
      simp only [UInt32.toNat_and, UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_zero,
        UInt32.toNat_shiftLeft, UInt32.toNat_one, e1, e2, e3, Nat.add_zero, Nat.shiftLeft_eq,
        Nat.one_mul, e4] at this
      exact this
    · have e1 : x.trailingZeros % 2 ^ 64 = x.trailingZeros := Nat.mod_eq_of_lt (by lia)
      have e2 : x.trailingZeros % 64 = x.trailingZeros := Nat.mod_eq_of_lt (by lia)
      have e3 : x % 2 ^ 64 = x := Nat.mod_eq_of_lt hx
      have e4 : 2 ^ x.trailingZeros % 2 ^ 64 = 2 ^ x.trailingZeros :=
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)
      have := lowbit_u64 (UInt64.ofNat x) (UInt64.ofNat x.trailingZeros)
        (UInt64.lt_iff_toNat_lt.mpr (by simp; lia))
        (UInt64.toNat_inj.mp (by
          simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', e1,
            e2, e3, hd]))
        (UInt64.toNat_inj.mp (by
          simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
            UInt64.toNat_one, e1, e2, e3, Nat.and_one_is_mod, hb]))
      have := congrArg UInt64.toNat this
      simp only [UInt64.toNat_and, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_zero,
        UInt64.toNat_shiftLeft, UInt64.toNat_one, e1, e2, e3, Nat.add_zero, Nat.shiftLeft_eq,
        Nat.one_mul, e4] at this
      exact this

public theorem log2_lowbit (x : Nat) :
    Nat.log2 (if x = 0 then 0 else 2 ^ x.trailingZeros) = x.trailingZeros := by
  split
  · next h => subst h; simp [Nat.log2_zero]
  · exact Nat.log2_two_pow

public theorem trailingZerosUSize_toNat (n : USize) :
    (trailingZerosUSize n).toNat = n.toNat.trailingZeros := by
  unfold trailingZerosUSize
  rw [log2USize_toNat, USize.toNat_and, USize.toNat_sub, USize.toNat_zero, Nat.add_zero]
  rw [lowbit_nat _ System.Platform.numBits_eq _ n.toNat_lt_two_pow_numBits, log2_lowbit]

public theorem trailingZeros_lt_64_of_lt (x : Nat) (hx : x < 2 ^ 64) : x.trailingZeros < 64 := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  · exact Nat.trailingZeros_lt_of_lt_two_pow (by lia) hx

public theorem sixtyfour_le_maxSmallNat : 64 ≤ maxSmallNat.toNat := by
  rw [maxSmallNat_toNat]; rcases System.Platform.numBits_eq with h | h <;> simp [h]

public theorem trailingZeros_toNat' (m : BigNat) (hv : m.val ≠ 0) :
    (trailingZeros m).toNat = m.val.trailingZeros := by
  obtain ⟨h1, h2⟩ := trailingZeros_spec m hv
  exact (Nat.trailingZeros_eq_of_testBit h1 h2).symm

public theorem natTrailingZeros_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    R.natTrailingZeros a = a.trailingZeros := by
  unfold natTrailingZeros
  split
  · next h =>
    have hu := unbox_toNat' hR a h
    have h64 := trailingZeros_lt_64_of_lt (R.unbox a).toNat
      (Nat.lt_of_lt_of_le (R.unbox a).toNat_lt_size USize.size_le)
    have := sixtyfour_le_maxSmallNat
    rw [hR.box_eq _ (by rw [trailingZerosUSize_toNat]; lia), trailingZerosUSize_toNat, hu]
  · next h =>
    have hb : maxSmallNat.toNat < a := by
      have := mt (hR.isScalar_iff a).mpr h; lia
    obtain ⟨va, -, -⟩ := toBigNat_spec hR a ha
    rw [trailingZeros_toNat' _ (by lia), va]

public theorem neg_lowbit_u64 (v : UInt64) :
    ((0 : UInt64) - v) &&& (0 - (0 - v)) = v &&& (0 - v) := by
  bv_decide

public theorem intTrailingZeros_spec (hR : R.Lawful) (a : Int) (ha : a.natAbs < bigCap) :
    R.intTrailingZeros a = a.trailingZeros := by
  rw [Int.trailingZeros_eq_natAbs]
  unfold intTrailingZeros
  split
  · next h =>
    obtain ⟨h1, h2⟩ := (hR.isScalarInt_iff a).mp h
    have hv := scalarToInt64_toInt hR a h1 h2
    have hc := int64_toInt_cond (R.scalarToInt64 a)
    have hx := (R.scalarToInt64 a).toUInt64.toNat_lt
    generalize (R.scalarToInt64 a).toUInt64 = v at hc hx ⊢
    -- the lowest set bit of `v` is that of `|a|`
    have hw : ∃ w : UInt64, w.toNat = a.natAbs ∧ (v &&& (0 - v)) = (w &&& (0 - w)) := by
      by_cases hneg : a < 0
      · refine ⟨0 - v, ?_, (neg_lowbit_u64 v).symm⟩
        have hs := UInt64.toNat_sub 0 v
        simp only [UInt64.toNat_zero] at hs
        rw [hs]; split at hc <;> lia
      · exact ⟨v, by split at hc <;> lia, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := hw
    have hl : (v &&& (0 - v)).toNat = if a.natAbs = 0 then 0 else 2 ^ a.natAbs.trailingZeros := by
      rw [hw2, UInt64.toNat_and, UInt64.toNat_sub, UInt64.toNat_zero, Nat.add_zero, ← hw1]
      exact lowbit_nat 64 (Or.inr rfl) _ w.toNat_lt
    have hlog : ((v &&& (0 - v)).log2).toNat = a.natAbs.trailingZeros := by
      rw [UInt64.toNat_log2', hl, log2_lowbit]
    have h64 := trailingZeros_lt_64_of_lt a.natAbs (by lia)
    have ht : ((v &&& (0 - v)).log2).toUSize.toNat = a.natAbs.trailingZeros := by
      rw [UInt64.toNat_toUSize, hlog, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h64 (by
        rcases System.Platform.numBits_eq with h | h <;> simp [h]))]
    have := sixtyfour_le_maxSmallNat
    rw [hR.box_eq _ (by rw [ht]; lia), ht]
  · next h =>
    have hns : ¬(-(smallIntBound.toNat : Int) ≤ a ∧ a < smallIntBound.toNat) :=
      fun h' => h ((hR.isScalarInt_iff a).mpr h')
    have hB := smallIntBound_cases
    obtain ⟨va, na, -⟩ := toBigInt_spec hR a ha
    generalize R.toBigInt a = A at *
    obtain ⟨n, m⟩ := A
    dsimp only
    have hm : m.val = a.natAbs := by simp only [BigInt.val] at va; split at va <;> lia
    rw [trailingZeros_toNat' _ (by lia), hm]

/-! ## Sizes in bytes -/

/--
`natSizeInBytes` is the size of a scalar, or the size of the digits of a big `Nat`: 8 bytes for each
started 64 bits.
-/
public theorem natSizeInBytes_spec (hR : R.Lawful) (a : Nat) (ha : a < bigCap) :
    (R.natSizeInBytes a).toNat = if a ≤ maxSmallNat.toNat then System.Platform.numBits / 8
      else 8 * (Nat.log2 a / 64 + 1) := by
  unfold natSizeInBytes
  split
  · next h =>
    simp only [(hR.isScalar_iff a).mp h, ↓reduceIte]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  · next h =>
    have hb : ¬ a ≤ maxSmallNat.toNat := mt (hR.isScalar_iff a).mpr h
    simp only [hb, ↓reduceIte]
    obtain ⟨va, na, sa⟩ := toBigNat_spec hR a ha
    generalize R.toBigNat a = m at *
    have hmn := m.n_mul_eight_le
    have hmn' := m.size_le_n_mul_eight
    have hsize : m.bytes.size = 8 * m.n := by lia
    rw [BigNat.bytes_usize_toNat, hsize]
    have hn : 0 < m.n := by
      rcases Nat.eq_zero_or_pos m.n with h0 | h0
      · rw [BigNat.val, h0] at va; simp [BigNat.valUpTo] at va; lia
      · exact h0
    have h1 := m.pow_le_val na hn
    have h2 := m.val_lt
    rw [va] at h1 h2
    have h3 := (Nat.le_log2 (by lia)).mpr h1
    have h4 := (Nat.log2_lt (by lia)).mpr h2
    lia

/-! ## Powers -/

/--
The `BigNat` computation of `natPow` for an exponent of at most `2^32 - 1` does not run out of
memory.
-/
@[expose] public def natPowOk (R : NumRepr) (a b : Nat) : Prop :=
  if (( R.toBigNat a).usize != 0 && trailingZeros (R.toBigNat a) == log2 (R.toBigNat a)) = true then
    (shiftLeft (one ()) (log2 (R.toBigNat a) * R.unbox b)).ok
  else (pow (R.toBigNat a) (R.unbox b)).ok

public theorem eq_two_pow_of_trailingZeros (m : BigNat) (hm : m.IsNorm) (hu : m.usize ≠ 0)
    (h : trailingZeros m = log2 m) : m.val = 2 ^ Nat.log2 m.val := by
  have hn : 0 < m.n := by
    have : m.usize.toNat ≠ 0 := fun h' => hu (USize.toNat_inj.mp (by simpa using h'))
    rw [m.usize_toNat] at this; lia
  have hv : m.val ≠ 0 := by
    have := m.pow_le_val hm hn; have := Nat.two_pow_pos (64 * (m.n - 1)); lia
  have ht := trailingZeros_toNat' m hv
  rw [h, log2_spec m hm] at ht
  have hmod := mod_two_pow_trailingZeros m.val
  rw [← ht] at hmod
  have h1 := Nat.log2_self_le hv
  have h2 := Nat.lt_log2_self (n := m.val)
  have := Nat.mod_add_div m.val (2 ^ Nat.log2 m.val)
  rw [hmod, Nat.zero_add] at this
  have hq : m.val / 2 ^ Nat.log2 m.val = 1 := by
    have : m.val / 2 ^ Nat.log2 m.val < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_succ]; exact h2
    have : 0 < m.val / 2 ^ Nat.log2 m.val := Nat.div_pos h1 (Nat.two_pow_pos _)
    lia
  rw [hq, Nat.mul_one] at this
  exact this.symm

/-- Shifting one by zero does not run out of memory. -/
public theorem shiftLeft_one_zero_ok (k : USize) (hk : k.toNat = 0) :
    (shiftLeft (one ()) k).ok := by
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  have := eight_le_maxBytes
  have := maxBytes_mod_eight
  have : 24 ≤ maxBytes := by
    rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]
  apply shiftLeft_ok
  rw [hk]
  simp only [one] at s1 ⊢
  lia

/-- A power of zero does not run out of memory. -/
public theorem pow_ok_of_val_zero (x : BigNat) (hx : x.IsNorm) (h0 : x.val = 0) (e : USize) :
    (pow x e).ok := by
  have hn : x.n = 0 :=
    Nat.le_zero.mp (by have := x.n_le_of_val_lt hx 0 (by rw [h0]; decide); lia)
  apply pow_ok _ _ hx
  rw [hn, Nat.zero_mul, Nat.zero_add]
  have : 16 ≤ maxBytes := by
    rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, h]
  lia

/-- One is a power of two in the test of `natPow`. -/
public theorem trailingZeros_eq_log2_of_val_one (x : BigNat) (hx : x.IsNorm) (h1 : x.val = 1) :
    (x.usize != 0 && trailingZeros x == log2 x) = true := by
  have hn : x.n = 1 := by
    have h := x.n_le_of_val_lt hx 1 (by rw [h1]; decide)
    rcases (by lia : x.n = 0 ∨ x.n = 1) with h | h
    · rw [BigNat.val, h] at h1; simp [BigNat.valUpTo] at h1
    · exact h
  have hu1 : x.usize ≠ 0 := fun h' => by
    have := x.usize_toNat; rw [h', hn] at this; simp at this
  have ht := trailingZeros_toNat' x (by lia)
  have hl := log2_spec x hx
  rw [h1] at ht hl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨hu1, USize.toNat_inj.mp ?_⟩
  rw [ht, hl]; decide

/--
`natPow` computes `a ^ b` unless it aborts, which it does exactly if `a ≥ 2` and `b` exceeds
`LEAN_MAX_SMALL_NAT` or `2^32 - 1`, or if `a` is a power of two `2^k` with `k * b` overflowing
`USize`; or runs out of memory. The hypotheses exclude these cases.
-/
public theorem natPow_spec (hR : R.Lawful) (a b : Nat) (ha : a < bigCap)
    (hno : a ≤ 1 ∨ (b ≤ maxSmallNat.toNat ∧ b < 2 ^ 32 ∧ Nat.log2 a * b < USize.size))
    (hok : 1 < a → R.natPowOk a b) : R.natPow a b = a ^ b := by
  obtain ⟨va, na, sa⟩ := toBigNat_spec hR a ha
  have hsz : USize.size = 2 ^ System.Platform.numBits := rfl
  have hus : (2 : Nat) ^ 32 ≤ USize.size := USize.le_size
  unfold natPow
  split
  · next h =>
    have hb : ¬ (b ≤ maxSmallNat.toNat ∧ b < 2 ^ 32) := by
      rintro ⟨hb1, hb2⟩
      have hs : R.isScalar b = true := (hR.isScalar_iff b).mpr hb1
      have hu := hR.unbox_toNat b hb1
      simp only [hs, Bool.not_true, Bool.false_or, decide_eq_true_eq, gt_iff_lt,
        USize.lt_iff_toNat_lt, hu, uintMax_toNat] at h
      lia
    have ha1 : a ≤ 1 := by
      rcases hno with h' | h'
      · exact h'
      · exact absurd ⟨h'.1, h'.2.1⟩ hb
    have hb0 : 0 < b := by
      have := sixtyfour_le_maxSmallNat; lia
    have hs : (R.isScalar a && decide (R.unbox a ≤ 1)) = true := by
      rw [Bool.and_eq_true, hR.isScalar_iff, decide_eq_true_eq, USize.le_iff_toNat_le,
        hR.unbox_toNat a (by have := sixtyfour_le_maxSmallNat; lia), USize.toNat_one]
      have := sixtyfour_le_maxSmallNat
      lia
    simp only [hs, ↓reduceIte]
    rcases (by lia : a = 0 ∨ a = 1) with h0 | h0 <;> subst h0
    · rw [Nat.zero_pow hb0]
    · rw [Nat.one_pow]
  · next h =>
    have hb : b ≤ maxSmallNat.toNat ∧ b < 2 ^ 32 := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
        Bool.not_eq_false, gt_iff_lt] at h
      have hb1 := (hR.isScalar_iff b).mp h.1
      have hu := hR.unbox_toNat b hb1
      have := (not_congr USize.lt_iff_toNat_lt).mp h.2
      rw [hu, uintMax_toNat] at this
      lia
    have hu := hR.unbox_toNat b hb.1
    simp only
    split
    · next hp =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
      have ha2 := eq_two_pow_of_trailingZeros _ na hp.1 hp.2
      rw [va] at ha2
      have hl := log2_spec _ na
      rw [va] at hl
      have ha0 : a ≠ 0 := by intro h0; rw [h0] at ha2; simp at ha2
      have hkb : Nat.log2 a * b < USize.size := by
        rcases hno with h' | h'
        · have : Nat.log2 a = 0 := by
            rcases (by lia : a = 0 ∨ a = 1) with h0 | h0 <;> subst h0 <;> simp
          rw [this, Nat.zero_mul]; exact USize.size_pos
        · exact h'.2.2
      have hmax : ((0 : USize) - 1).toNat = USize.size - 1 := by
        rw [USize.toNat_sub, USize.toNat_zero, USize.toNat_one, Nat.add_zero,
          Nat.mod_eq_of_lt (by have := USize.size_pos; lia)]
      split
      · next habort =>
        exfalso
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt,
          USize.lt_iff_toNat_lt, USize.toNat_div, hmax, hl, hu] at habort
        obtain ⟨hk0, hlt⟩ := habort
        have hk0' : Nat.log2 a ≠ 0 := fun h' => hk0 (USize.toNat_inj.mp (by rw [hl, h']; rfl))
        have := (Nat.div_lt_iff_lt_mul (by lia)).mp hlt
        rw [Nat.mul_comm] at this
        lia
      · next habort =>
        have hke : (log2 (R.toBigNat a) * R.unbox b).toNat = Nat.log2 a * b := by
          rw [USize.toNat_mul, hl, hu, Nat.mod_eq_of_lt hkb]
        have hok' : (shiftLeft (one ()) (log2 (R.toBigNat a) * R.unbox b)).ok := by
          by_cases h1 : 1 < a
          · have := hok h1
            unfold natPowOk at this
            have hc : ((R.toBigNat a).usize != 0 &&
                trailingZeros (R.toBigNat a) == log2 (R.toBigNat a)) = true := by
              simp [hp.1, hp.2]
            simpa only [hc, ↓reduceIte] using this
          · have hk0 : Nat.log2 a = 0 := by
              rcases (by lia : a = 0 ∨ a = 1) with h0 | h0 <;> subst h0 <;> simp
            exact shiftLeft_one_zero_ok _ (by rw [hke, hk0, Nat.zero_mul])
        obtain ⟨v, n⟩ := val_shiftLeft _ _ hok'
        rw [ofBigNat_spec hR _ n (size_shiftLeft _ _), v, hke, one, (val_ofUInt64 1).1]
        conv => rhs; rw [ha2]
        rw [← Nat.pow_mul]
        simp
    · next hp =>
      have hok' : (pow (R.toBigNat a) (R.unbox b)).ok := by
        by_cases h1 : 1 < a
        · have := hok h1
          unfold natPowOk at this
          simpa only [hp, Bool.false_eq_true, ↓reduceIte] using this
        · have ha0 : a = 0 := by
            rcases (by lia : a = 0 ∨ a = 1) with h0 | h0
            · exact h0
            · exact absurd (trailingZeros_eq_log2_of_val_one _ na (by rw [va, h0])) hp
          exact pow_ok_of_val_zero _ na (by rw [va, ha0]) _
      obtain ⟨v, n⟩ := pow_spec _ _ na hok'
      rw [ofBigNat_spec hR _ n (size_pow _ _), v, va, hu]

/-- `natPowMod pow` computes `Nat.powMod` if `pow` computes `Nat.pow` for a zero modulus. -/
public theorem natPowMod_spec (hR : R.Lawful) (pow : Nat → Nat → Nat) (b e m : Nat)
    (hb : b < bigCap) (he : e < bigCap) (hm : m < bigCap) (hpow : m = 0 → pow b e = b ^ e)
    (hok : 1 < m → (powMod (R.toBigNat b) (R.toBigNat e) (R.toBigNat m)).ok) :
    R.natPowMod pow b e m = Nat.powMod b e m := by
  rw [Nat.powMod_def]
  unfold natPowMod
  split
  · next h => rw [(isZero_iff hR m).mp h, Nat.mod_zero, hpow ((isZero_iff hR m).mp h)]
  · next h0 =>
    have hm0 : m ≠ 0 := fun h' => h0 ((isZero_iff hR m).mpr h')
    split
    · next h1 =>
      rw [Bool.and_eq_true, beq_iff_eq] at h1
      have := unbox_toNat' hR m h1.1
      rw [h1.2] at this
      simp at this
      subst this
      rw [box_zero hR, Nat.mod_one]
    · next h1 =>
      have hm1 : 1 < m := by
        have : m ≠ 1 := by
          rintro rfl
          apply h1
          rw [Bool.and_eq_true, beq_iff_eq, hR.isScalar_iff]
          refine ⟨by have := sixtyfour_le_maxSmallNat; lia, USize.toNat_inj.mp ?_⟩
          rw [hR.unbox_toNat 1 (by have := sixtyfour_le_maxSmallNat; lia), USize.toNat_one]
        lia
      obtain ⟨vb, nb, -⟩ := toBigNat_spec hR b hb
      obtain ⟨ve, ne, -⟩ := toBigNat_spec hR e he
      obtain ⟨vm, nm, -⟩ := toBigNat_spec hR m hm
      obtain ⟨v, n⟩ := powMod_spec _ _ _ nb ne nm (by rw [vm]; exact hm1) (hok hm1)
      rw [ofBigNat_spec hR _ n (size_powMod _ _ _ nb nm (by rw [vm]; exact hm1) (hok hm1)), v,
        vb, ve, vm]

/-- `natPowMod` as exported, with `pow = natPow`. -/
public theorem natPowMod_natPow_spec (hR : R.Lawful) (b e m : Nat)
    (hb : b < bigCap) (he : e < bigCap) (hm : m < bigCap)
    (hno : m = 0 → b ≤ 1 ∨ (e ≤ maxSmallNat.toNat ∧ e < 2 ^ 32 ∧ Nat.log2 b * e < USize.size))
    (hokPow : m = 0 → 1 < b → R.natPowOk b e)
    (hok : 1 < m → (powMod (R.toBigNat b) (R.toBigNat e) (R.toBigNat m)).ok) :
    R.natPowMod R.natPow b e m = Nat.powMod b e m :=
  natPowMod_spec hR _ b e m hb he hm
    (fun h0 => natPow_spec hR b e hb (hno h0) (hokPow h0)) hok

end NumRepr

/-! ## Characters and their UTF-8 bytes -/

/-- An ASCII character is encoded as the single byte of its code. -/
public theorem utf8EncodeChar_of_lt (c : Char) (h : c.val.toNat < 128) :
    String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] := by
  simp only [String.utf8EncodeChar]
  rw [ite_eq_left (by lia)]

/-- The first byte of a character that is not ASCII is at least `0x80`. -/
public theorem utf8EncodeChar_of_ge (c : Char) (h : 128 ≤ c.val.toNat) :
    ∃ b l, String.utf8EncodeChar c = b :: l ∧ 128 ≤ b.toNat := by
  simp only [String.utf8EncodeChar]
  split
  · lia
  · split
    · refine ⟨_, _, rfl, ?_⟩
      rw [UInt8.toNat_ofNat']; lia
    · split
      · refine ⟨_, _, rfl, ?_⟩
        rw [UInt8.toNat_ofNat']; lia
      · refine ⟨_, _, rfl, ?_⟩
        rw [UInt8.toNat_ofNat']; lia

public theorem isDigit_iff (c : Char) : c.isDigit = true ↔ 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 := by
  simp [Char.isDigit, UInt32.le_iff_toNat_le]

public theorem eq_underscore_iff (c : Char) : c = '_' ↔ c.val.toNat = 95 := by
  constructor
  · rintro rfl; rfl
  · intro h; apply Char.ext; apply UInt32.toNat_inj.mp; exact h

public theorem utf8EncodeChar_cons (c : Char) : ∃ b l, String.utf8EncodeChar c = b :: l ∧
    (c.val.toNat < 128 → b = UInt8.ofNat c.val.toNat ∧ l = []) ∧
    (128 ≤ c.val.toNat → 128 ≤ b.toNat) := by
  by_cases h : c.val.toNat < 128
  · exact ⟨_, _, utf8EncodeChar_of_lt c h, fun _ => ⟨rfl, rfl⟩, fun h' => absurd h' (by lia)⟩
  · obtain ⟨b, l, e, hb⟩ := utf8EncodeChar_of_ge c (by lia)
    exact ⟨b, l, e, fun h' => absurd h' h, fun _ => hb⟩

public theorem drop_take_eq_cons (l : List UInt8) (i stop : Nat) (b : UInt8) (r : List UInt8)
    (h : (l.drop i).take (stop - i) = b :: r) :
    ∃ hi : i < stop ∧ i < l.length, l[i] = b ∧ (l.drop (i + 1)).take (stop - (i + 1)) = r := by
  have hi : i < stop ∧ i < l.length := by
    refine ⟨Nat.lt_of_not_le fun h' => ?_, Nat.lt_of_not_le fun h' => ?_⟩
    · rw [show stop - i = 0 by lia, List.take_zero] at h; cases h
    · rw [List.drop_eq_nil_of_le h', List.take_nil] at h; cases h
  refine ⟨hi, ?_⟩
  rw [List.drop_eq_getElem_cons hi.2, show stop - i = (stop - (i + 1)) + 1 by lia,
    List.take_succ_cons] at h
  exact List.cons.inj h

public theorem byte_isDigit (n : Nat) (h : n < 256) :
    ('0'.toUInt8 ≤ UInt8.ofNat n && UInt8.ofNat n ≤ '9'.toUInt8) = decide (48 ≤ n ∧ n ≤ 57) := by
  have h0 : '0'.toUInt8 = 48 := rfl
  have h9 : '9'.toUInt8 = 57 := rfl
  rw [h0, h9]
  simp [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

public theorem byte_isUnderscore (n : Nat) (h : n < 256) :
    (UInt8.ofNat n == '_'.toUInt8) = decide (n = 95) := by
  have h0 : '_'.toUInt8 = 95 := rfl
  rw [h0]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt h]
  rfl

public theorem digit_step (v n : Nat) (h : 48 ≤ n ∧ n ≤ 57) :
    UInt64.ofNat v * 10 + (UInt8.ofNat n - '0'.toUInt8).toUInt64 =
      UInt64.ofNat (v * 10 + (n - 48)) := by
  have h0 : '0'.toUInt8 = 48 := rfl
  rw [h0]
  have hn : (UInt8.ofNat n).toNat = n := by rw [UInt8.toNat_ofNat']; lia
  have hs : (UInt8.ofNat n - 48).toNat = n - 48 := by
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, hn]; simp; lia), hn]; rfl
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt8.toNat_toUInt64, hs]
  simp

/-! ## Scanning characters -/

/--
The number and value of the decimal digits of `l`, after `cnt` digits of value `v`, or `none` if
`l` contains a character other than a digit or `_`. If `strict`, each `_` must follow a digit and
`l` must end in a digit; `prev` says whether the character before `l` is a digit.
-/
@[expose] public def scanChars (strict : Bool) :
    List Char → Bool → Nat → Nat → Option (Nat × Nat)
  | [], prev, cnt, v => if (prev || !strict) = true then some (cnt, v) else none
  | c :: l, prev, cnt, v =>
    if c.isDigit then scanChars strict l true (cnt + 1) (v * 10 + (c.toNat - '0'.toNat))
    else if c = '_' ∧ (prev || !strict) = true then scanChars strict l false cnt v
    else none

/-- `scanDigits` scans the UTF-8 bytes of `L` as `scanChars` scans `L`. -/
public theorem scanDigits_eq (s : String) (strict : Bool) (stop : Nat) (L : List Char) :
    ∀ i prev cnt v,
      (s.toByteArray.data.toList.drop i).take (stop - i) = L.flatMap String.utf8EncodeChar →
      scanDigits s strict stop i prev cnt (UInt64.ofNat v) =
        (scanChars strict L prev cnt v).map fun p => (p.1, UInt64.ofNat p.2) := by
  induction L with
  | nil =>
    intro i prev cnt v h
    rw [scanDigits.eq_def]
    have : ¬ (i < stop ∧ i < s.utf8ByteSize) := by
      intro ⟨h1, h2⟩
      have := congrArg List.length h
      simp only [List.length_take, List.length_drop, Array.length_toList, List.flatMap_nil,
        List.length_nil] at this
      have : s.toByteArray.data.size = s.utf8ByteSize := rfl
      lia
    rw [dite_eq_right this, scanChars]
    split <;> rfl
  | cons c L ih =>
    intro i prev cnt v h
    obtain ⟨b, l, e, ha, hn⟩ := utf8EncodeChar_cons c
    rw [List.flatMap_cons, e, List.cons_append] at h
    obtain ⟨hi, hb, hr⟩ := drop_take_eq_cons _ _ _ _ _ h
    have hc : c.toNat = c.val.toNat := rfl
    have hi' : i < stop ∧ i < s.utf8ByteSize := hi
    rw [scanDigits.eq_def, dite_eq_left hi']
    have hg : s.getUTF8Byte ⟨i⟩ (String.Pos.Raw.lt_iff.mpr hi.2) = b := by
      rw [String.getUTF8Byte_eq_getElem, ← hb]; rfl
    simp only [hg]
    by_cases ha' : c.val.toNat < 128
    · obtain ⟨rfl, rfl⟩ := ha ha'
      rw [List.nil_append] at hr
      rw [byte_isDigit _ (by lia), byte_isUnderscore _ (by lia), scanChars]
      by_cases hd : 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57
      · have h1 : decide (48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57) = true := by simpa using hd
        have h2 : c.isDigit = true := (isDigit_iff c).mpr hd
        simp only [h1, h2, ↓reduceIte]
        rw [digit_step _ _ hd, hc]
        exact ih _ _ _ _ hr
      · have h1 : decide (48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57) = false := by simpa using hd
        have h2 : c.isDigit = false := by
          rw [Bool.eq_false_iff]; exact fun h' => hd ((isDigit_iff c).mp h')
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hu : c.val.toNat = 95 ∧ (prev || !strict) = true
        · have h3 : (decide (c.val.toNat = 95) && (prev || !strict)) = true := by simpa using hu
          have h4 : c = '_' ∧ (prev || !strict) = true := ⟨(eq_underscore_iff c).mpr hu.1, hu.2⟩
          simp only [h4, and_self, ↓reduceIte]
          exact ih _ _ _ _ hr
        · have h3 : (decide (c.val.toNat = 95) && (prev || !strict)) = false := by simpa using hu
          have h4 : ¬ (c = '_' ∧ (prev || !strict) = true) := by rw [eq_underscore_iff]; exact hu
          simp only [h3, h4, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    · have hb' := hn (by lia)
      have hd : c.isDigit = false := by
        rw [Bool.eq_false_iff]; intro h'; have := (isDigit_iff c).mp h'; lia
      have hu : ¬ c = '_' := by rw [eq_underscore_iff]; lia
      have bd : ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) = false := by
        rw [← UInt8.ofNat_toNat (x := b), byte_isDigit _ b.toNat_lt]; simp; lia
      have bu : (b == '_'.toUInt8) = false := by
        rw [← UInt8.ofNat_toNat (x := b), byte_isUnderscore _ b.toNat_lt]; simp; lia
      simp [bd, bu, scanChars, hd, hu]

/-- Whether `l` is a decimal numeral as `String.Slice.isNat` checks it, after a digit if `b`. -/
@[expose] public def isNatL (l : List Char) (b : Bool) : Bool := Id.run do
  let mut lastWasDigit := b
  for c in l do
    if c = '_' then
      if !lastWasDigit then
        return false
      lastWasDigit := false
    else if c.isDigit then
      lastWasDigit := true
    else
      return false
  return lastWasDigit

public theorem isNat_eq (s : String.Slice) : s.isNat = isNatL s.copy.toList false := by
  simp only [String.Slice.isNat, isNatL, String.Slice.forIn_eq_forIn_toList]

public theorem isNatL_eq (l : List Char) :
    ∀ b cnt v, isNatL l b = (scanChars true l b cnt v).isSome := by
  induction l with
  | nil => intro b cnt v; cases b <;> simp [isNatL, scanChars]
  | cons c l ih =>
    intro b cnt v
    simp only [isNatL] at ih ⊢
    simp only [List.forIn_cons, scanChars]
    by_cases hu : c = '_'
    · subst hu
      cases b
      · simp
      · simpa using ih false cnt v
    · by_cases hd : c.isDigit = true
      · simpa [hu, hd] using ih true (cnt + 1) (v * 10 + (c.toNat - '0'.toNat))
      · simp [hu, hd]

/-- The step of the fold of `String.Slice.toNat?`. -/
@[expose] public def natStep (n : Nat) (c : Char) : Nat :=
  if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)

public theorem scanChars_spec (strict : Bool) (l : List Char) :
    ∀ prev cnt v c' w, scanChars strict l prev cnt v = some (c', w) →
      w = l.foldl natStep v ∧ c' ≤ cnt + l.length ∧ (v < 10 ^ cnt → w < 10 ^ c') := by
  induction l with
  | nil =>
    intro prev cnt v c' w h
    simp only [scanChars] at h
    split at h
    · cases h; simp
    · cases h
  | cons c l ih =>
    intro prev cnt v c' w h
    simp only [scanChars] at h
    split at h
    · next hd =>
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ h
      have hu : c ≠ '_' := by rintro rfl; cases hd
      have hd' := (isDigit_iff c).mp hd
      have hc : c.toNat = c.val.toNat := rfl
      refine ⟨by simp [h1, natStep, hu], by simp; lia, fun hv => h3 ?_⟩
      rw [Nat.pow_succ]
      have : '0'.toNat = 48 := rfl
      lia
    · split at h
      · next hu =>
        obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ h
        refine ⟨by simp [h1, natStep, hu.1], by simp; lia, fun hv => h3 hv⟩
      · cases h

/-- The step of the reference decoding of decimal literals. -/
@[expose] public def decStep (r : Option Nat) (c : Char) : Option Nat :=
  r.bind fun n =>
    if c.isDigit then some (n * 10 + (c.toNat - '0'.toNat)) else if c = '_' then some n else none

/--
The value of the decimal digits of `s`, skipping `_`, or `none` if `s` contains another character.
-/
@[expose] public def decodeDecimalRef (s : String) : Option Nat :=
  s.toList.foldl decStep (some 0)

public theorem foldl_decStep_none (l : List Char) : l.foldl decStep none = none := by
  induction l with
  | nil => rfl
  | cons c l ih => simpa [decStep] using ih

public theorem scanChars_false (l : List Char) :
    ∀ prev cnt v, (scanChars false l prev cnt v).map Prod.snd = l.foldl decStep (some v) := by
  induction l with
  | nil => intro prev cnt v; simp [scanChars]
  | cons c l ih =>
    intro prev cnt v
    simp only [scanChars, List.foldl_cons, decStep, Option.bind_some]
    split
    · exact ih _ _ _
    · split
      · next hu => rw [ite_eq_left hu.1]; exact ih _ _ _
      · next hu =>
        have hu' : ¬ c = '_' := fun h' => hu ⟨h', by simp⟩
        rw [ite_eq_right hu', Option.map_none, foldl_decStep_none]

public theorem decRange_push (acc : ByteArray) (b : UInt8) (k : Nat) (hk : k ≤ acc.size) :
    decRange (acc.push b) 0 k = decRange acc 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [decRange, Nat.zero_add, ByteArray.getElem!_push_lt _ _ _ (by lia : k < acc.size),
      ih (by lia)]

public theorem push_digit (acc : ByteArray) (n : Nat) (hn : 48 ≤ n ∧ n ≤ 57)
    (hd : AllDigits acc 0 acc.size) :
    AllDigits (acc.push (UInt8.ofNat n)) 0 (acc.size + 1) ∧
      decRange (acc.push (UInt8.ofNat n)) 0 (acc.size + 1) =
        decRange acc 0 acc.size * 10 + (n - 48) := by
  have hb : ('0'.toUInt8 ≤ UInt8.ofNat n && UInt8.ofNat n ≤ '9'.toUInt8) = true := by
    rw [byte_isDigit _ (by lia)]; simpa using hn
  have hv : (UInt8.ofNat n).toNat = n := by rw [UInt8.toNat_ofNat']; lia
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Nat.zero_add]
    by_cases hk' : k < acc.size
    · rw [ByteArray.getElem!_push_lt _ _ _ hk']; simpa using hd k hk'
    · rw [show k = acc.size by lia]
      have := ByteArray.getElem!_push_eq acc (UInt8.ofNat n)
      rw [this]; exact hb
  · rw [decRange, Nat.zero_add]
    have := ByteArray.getElem!_push_eq acc (UInt8.ofNat n)
    rw [this, ite_eq_left hb, decRange_push _ _ _ (Nat.le_refl _), hv]

/-- `collectDigits` collects the digits that `scanChars` counts and evaluates. -/
public theorem collectDigits_eq (s : String) (strict : Bool) (stop : Nat) (L : List Char) :
    ∀ i prev acc c' w,
      (s.toByteArray.data.toList.drop i).take (stop - i) = L.flatMap String.utf8EncodeChar →
      AllDigits acc 0 acc.size →
      scanChars strict L prev acc.size (decRange acc 0 acc.size) = some (c', w) →
      (collectDigits s stop i acc).size = c' ∧ AllDigits (collectDigits s stop i acc) 0 c' ∧
        decRange (collectDigits s stop i acc) 0 c' = w := by
  induction L with
  | nil =>
    intro i prev acc c' w h hd hs
    simp only [scanChars] at hs
    split at hs
    · cases hs
      rw [collectDigits.eq_def]
      have : ¬ (i < stop ∧ i < s.utf8ByteSize) := by
        intro ⟨h1, h2⟩
        have := congrArg List.length h
        simp only [List.length_take, List.length_drop, Array.length_toList, List.flatMap_nil,
          List.length_nil] at this
        have : s.toByteArray.data.size = s.utf8ByteSize := rfl
        lia
      rw [dite_eq_right this]
      exact ⟨rfl, hd, rfl⟩
    · cases hs
  | cons c L ih =>
    intro i prev acc c' w h hd hs
    obtain ⟨b, l, e, ha, hn⟩ := utf8EncodeChar_cons c
    rw [List.flatMap_cons, e, List.cons_append] at h
    obtain ⟨hi, hb, hr⟩ := drop_take_eq_cons _ _ _ _ _ h
    have hi' : i < stop ∧ i < s.utf8ByteSize := hi
    have hg : s.getUTF8Byte ⟨i⟩ (String.Pos.Raw.lt_iff.mpr hi.2) = b := by
      rw [String.getUTF8Byte_eq_getElem, ← hb]; rfl
    rw [collectDigits.eq_def, dite_eq_left hi']
    simp only [hg]
    simp only [scanChars] at hs
    by_cases ha' : c.val.toNat < 128
    · obtain ⟨rfl, rfl⟩ := ha ha'
      rw [List.nil_append] at hr
      split at hs
      · next hdig =>
        have hdn := (isDigit_iff c).mp hdig
        have hu : (UInt8.ofNat c.val.toNat == '_'.toUInt8) = false := by
          rw [byte_isUnderscore _ (by lia), decide_eq_false_iff_not]; lia
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hd', hv'⟩ := push_digit acc _ hdn hd
        have hsz : (acc.push (UInt8.ofNat c.val.toNat)).size = acc.size + 1 := ByteArray.size_push
        apply ih _ _ _ _ _ hr (by rw [hsz]; exact hd')
        rw [hsz, hv']
        exact hs
      · split at hs
        · next hu =>
          have hu' : (UInt8.ofNat c.val.toNat == '_'.toUInt8) = true := by
            rw [byte_isUnderscore _ (by lia)]; simpa using (eq_underscore_iff c).mp hu.1
          simp only [hu', ↓reduceIte]
          exact ih _ _ _ _ _ hr hd hs
        · cases hs
    · have hd : c.isDigit = false := by
        rw [Bool.eq_false_iff]; intro h'; have := (isDigit_iff c).mp h'; lia
      have hu : ¬ c = '_' := by rw [eq_underscore_iff]; lia
      simp [hd, hu] at hs

public theorem length_le_flatMap (L : List Char) :
    L.length ≤ (L.flatMap String.utf8EncodeChar).length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    obtain ⟨b, l, e, -, -⟩ := utf8EncodeChar_cons c
    simp only [List.flatMap_cons, e, List.length_append, List.length_cons]
    lia

public theorem utf8Encode_data (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := rfl

public theorem byte_digit_of_sub_lt (c : UInt8) (h : c - '0'.toUInt8 < 10) :
    ('0'.toUInt8 ≤ c && c ≤ '9'.toUInt8) = true := by
  have h0 : '0'.toUInt8 = 48 := rfl
  have h9 : '9'.toUInt8 = 57 := rfl
  rw [h0] at h; rw [h0, h9]
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_sub] at h
  have := c.toNat_lt
  simp only [UInt8.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq]
  simp at h ⊢
  lia

/-- `digitsIn` accepts only digits. -/
public theorem digitsIn_spec (b : ByteArray) (stop : USize) (hstop) (i : USize)
    (h : digitsIn b stop hstop i = true) : AllDigits b i.toNat (stop.toNat - i.toNat) := by
  fun_induction digitsIn b stop hstop i with
  | case1 i hi hi' hd ih =>
    have hs := toNat_succ_of_lt hi
    intro k hk
    cases k with
    | zero =>
      rw [Nat.add_zero, getElem!_pos b _ (by lia)]
      exact byte_digit_of_sub_lt _ hd
    | succ k =>
      have := ih h k (by rw [hs]; lia)
      rwa [hs, Nat.add_assoc, Nat.add_comm 1 k] at this
  | case2 i hi hi' hd => simp at h
  | case3 i hi =>
    intro k hk
    have := USize.le_iff_toNat_le.mp (USize.not_lt.mp hi)
    lia

/-- `byteAt` reads the bytes of `s.toUTF8`. -/
public theorem byteAt_eq (s : String) (i : Nat) : byteAt s i = s.toUTF8[i]! := by
  unfold byteAt
  split
  · next h =>
    rw [String.getUTF8Byte_eq_getElem, getElem!_pos s.toUTF8 i h]; rfl
  · next h =>
    rw [getElem!_neg s.toUTF8 i h]; rfl

/-- `readStr` is `readDigits` on `s.toUTF8`. -/
public theorem readStr_eq (s : String) (k : Nat) :
    ∀ (i : Nat) (acc : UInt64), readStr s i k acc = readDigits s.toUTF8 i k acc := by
  induction k with
  | zero => intro i acc; rfl
  | succ k ih => intro i acc; rw [readStr, readDigits, ih, byteAt_eq]

/-- `digitsInStr` accepts only digits. -/
public theorem digitsInStr_spec (s : String) (stop i : Nat) (h : digitsInStr s stop i = true) :
    AllDigits s.toUTF8 i (stop - i) := by
  fun_induction digitsInStr s stop i with
  | case1 i hi hd ih =>
    intro k hk
    cases k with
    | zero =>
      rw [Nat.add_zero, ← byteAt_eq]
      exact byte_digit_of_sub_lt _ hd
    | succ k =>
      have := ih h k (by lia)
      rwa [Nat.add_assoc, Nat.add_comm 1 k] at this
  | case2 i hi hd => simp at h
  | case3 i hi =>
    intro k hk
    lia

/-- On bytes that are all digits, `scanChars` counts them and evaluates them by `decRange`. -/
public theorem scanChars_allDigits (b : ByteArray) (strict : Bool) (stop : Nat) (hstop : stop ≤ b.size)
    (L : List Char) :
    ∀ i prev cnt v, (b.data.toList.drop i).take (stop - i) = L.flatMap String.utf8EncodeChar →
      AllDigits b i (stop - i) → L ≠ [] →
      scanChars strict L prev cnt v =
        some (cnt + (stop - i), v * 10 ^ (stop - i) + decRange b i (stop - i)) := by
  induction L with
  | nil => intro _ _ _ _ _ _ h; exact absurd rfl h
  | cons c L ih =>
    intro i prev cnt v h hd _
    obtain ⟨b0, l, e, ha, hn⟩ := utf8EncodeChar_cons c
    rw [List.flatMap_cons, e, List.cons_append] at h
    obtain ⟨hi, hb, hr⟩ := drop_take_eq_cons _ _ _ _ _ h
    have hib : i < b.size := by simpa using hi.2
    have hdi := hd 0 (by lia)
    rw [Nat.add_zero, getElem!_pos b i hib] at hdi
    have hb' : b[i] = b0 := by rw [← hb, ByteArray.getElem_eq_getElem_data]; simp
    rw [hb'] at hdi
    have hb57 : b0.toNat ≤ 57 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdi
      exact UInt8.le_iff_toNat_le.mp hdi.2
    have h128 : c.val.toNat < 128 := by
      refine Nat.lt_of_not_le fun hc => ?_
      have := hn hc
      lia
    obtain ⟨rfl, rfl⟩ := ha h128
    rw [byte_isDigit _ (by lia)] at hdi
    have hd' : 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 := by simpa using hdi
    have hcd : c.isDigit = true := (isDigit_iff c).mpr hd'
    rw [List.nil_append] at hr
    have hk : stop - i = (stop - (i + 1)) + 1 := by lia
    have hdec := decRange_succ_left b i (stop - (i + 1)) (by rw [← hk]; exact hd)
    rw [getElem!_pos b i hib, hb', UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by lia)] at hdec
    have hct : c.toNat - '0'.toNat = c.val.toNat - 48 := rfl
    simp only [scanChars, hcd, ↓reduceIte, hct]
    by_cases hL : L = []
    · subst hL
      have hlen := congrArg List.length hr
      simp only [List.length_take, List.length_drop, Array.length_toList, List.flatMap_nil,
        List.length_nil] at hlen
      have hs : stop = i + 1 := by have : b.data.size = b.size := rfl; lia
      subst hs
      have h0 : decRange b (i + 1) 0 = 0 := rfl
      rw [show i + 1 - (i + 1) = 0 by lia, Nat.zero_add, Nat.pow_zero, Nat.mul_one, h0,
        Nat.add_zero] at hdec
      rw [show i + 1 - i = 1 by lia, hdec]
      simp [scanChars]
    · rw [ih (i + 1) true (cnt + 1) _ hr (AllDigits.sub hd 1 (stop - (i + 1)) (by lia)) hL, hk,
        hdec, Nat.pow_succ]
      congr 2
      · lia
      · generalize (10 : Nat) ^ (stop - (i + 1)) = X
        generalize decRange b (i + 1) (stop - (i + 1)) = R
        grind

/-- The `BigNat` computation of `digitsToNatSlow` does not run out of memory. -/
@[expose] public def digitsToNatSlowOk (s : String) (strict : Bool) (start stop : Nat) : Prop :=
  match scanDigits s strict stop start false 0 0 with
  | none => True
  | some (cnt, _) =>
    cnt ≤ 19 ∨ (ofDigitsDC (collectDigits s stop start (ByteArray.emptyWithCapacity cnt)) 0
      (collectDigits s stop start (ByteArray.emptyWithCapacity cnt)).size).ok

/--
The `BigNat` computation of `digitsToNat`, which it performs for more than 19 digits, does not run
out of memory. It holds trivially if the bytes are not a valid digit sequence.
-/
@[expose] public def digitsToNatOk (s : String) (strict : Bool) (start stop : Nat) : Prop :=
  (19 < stop - start → stop ≤ s.utf8ByteSize → AllDigits s.toUTF8 start (stop - start) →
    (ofDigitsDC s.toUTF8 start (stop - start)).ok) ∧ digitsToNatSlowOk s strict start stop

/-- The `BigNat` computation of `sliceToNat` does not run out of memory. -/
@[expose] public def sliceToNatOk (s : String.Slice) : Prop :=
  digitsToNatOk s.str true s.startInclusive.offset.byteIdx s.endExclusive.offset.byteIdx

/-- The `BigNat` computation of `decodeDecimalLit` does not run out of memory. -/
@[expose] public def decodeDecimalLitOk (s : String) : Prop :=
  digitsToNatOk s false 0 s.utf8ByteSize

/-- `digitsToNat` does not run out of memory if twice its bytes fit into `maxBytes`. -/
public theorem digitsToNat_ok (s : String) (strict : Bool) (start stop : Nat) (L : List Char)
    (hL : (s.toByteArray.data.toList.drop start).take (stop - start) =
      L.flatMap String.utf8EncodeChar)
    (hfit : (stop - start + 2) * 8 ≤ maxBytes) : digitsToNatOk s strict start stop := by
  refine ⟨fun h1 h2 hd => ofDigitsDC_ok _ _ _ (by
    show start + (stop - start) ≤ s.utf8ByteSize; lia) hd hfit, ?_⟩
  unfold digitsToNatSlowOk
  have := scanDigits_eq s strict stop L start false 0 0 hL
  rw [show UInt64.ofNat 0 = 0 from rfl] at this
  rw [this]
  cases hs : scanChars strict L false 0 0 with
  | none => trivial
  | some p =>
    obtain ⟨cnt, w⟩ := p
    obtain ⟨-, hc, -⟩ := scanChars_spec strict L false 0 0 cnt w hs
    simp only [Option.map_some]
    refine Or.inr ?_
    have he : AllDigits (ByteArray.emptyWithCapacity cnt) 0
        (ByteArray.emptyWithCapacity cnt).size := fun k hk => absurd hk (Nat.not_lt_zero k)
    have hs' : scanChars strict L false (ByteArray.emptyWithCapacity cnt).size
        (decRange (ByteArray.emptyWithCapacity cnt) 0 (ByteArray.emptyWithCapacity cnt).size) =
        some (cnt, w) := by
      rw [show (ByteArray.emptyWithCapacity cnt).size = 0 from rfl]; exact hs
    obtain ⟨hsz, hd, -⟩ := collectDigits_eq s strict stop L start false _ cnt w hL he hs'
    generalize collectDigits s stop start (ByteArray.emptyWithCapacity cnt) = b at hsz hd ⊢
    subst hsz
    have hlen := congrArg List.length hL
    have := length_le_flatMap L
    simp only [List.length_take, List.length_drop] at hlen
    exact ofDigitsDC_ok b 0 b.size (by lia) hd (by lia)

public theorem sliceToNat_hL (s : String.Slice) :
    (s.str.toByteArray.data.toList.drop s.startInclusive.offset.byteIdx).take
      (s.endExclusive.offset.byteIdx - s.startInclusive.offset.byteIdx) =
      s.copy.toList.flatMap String.utf8EncodeChar := by
  rw [← utf8Encode_data, String.utf8Encode_toList, String.Slice.toByteArray_copy,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

public theorem decodeDecimalLit_hL (s : String) :
    (s.toByteArray.data.toList.drop 0).take (s.utf8ByteSize - 0) =
      s.toList.flatMap String.utf8EncodeChar := by
  rw [← utf8Encode_data, String.utf8Encode_toList, List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (by simp)]

/-- `sliceToNat` does not run out of memory if twice the slice fits into `maxBytes`. -/
public theorem sliceToNat_ok (s : String.Slice) (hfit : (s.utf8ByteSize + 2) * 8 ≤ maxBytes) :
    sliceToNatOk s :=
  digitsToNat_ok _ _ _ _ _ (sliceToNat_hL s) (by rw [← String.Slice.utf8ByteSize_eq]; exact hfit)

/-- `decodeDecimalLit` does not run out of memory if twice the string fits into `maxBytes`. -/
public theorem decodeDecimalLit_ok (s : String) (hfit : (s.utf8ByteSize + 2) * 8 ≤ maxBytes) :
    decodeDecimalLitOk s :=
  digitsToNat_ok _ _ _ _ _ (decodeDecimalLit_hL s) (by simpa using hfit)

namespace NumRepr

variable {R : NumRepr}

/-! ## Parsing strings -/

/--
`digitsToNat` scans the UTF-8 bytes of `L` as `scanChars` scans `L`. Both of its paths compute the
value: the one for at most 19 digits in a `UInt64`, the other by `ofDigitsDC` on the digits, unless
it runs out of memory.
-/
public theorem digitsToNatSlow_spec (hR : R.Lawful) (s : String) (strict : Bool) (start stop : Nat)
    (L : List Char)
    (hL : (s.toByteArray.data.toList.drop start).take (stop - start) =
      L.flatMap String.utf8EncodeChar)
    (hok : digitsToNatSlowOk s strict start stop) :
    R.digitsToNatSlow s strict start stop = (scanChars strict L false 0 0).map Prod.snd := by
  unfold digitsToNatSlow
  unfold digitsToNatSlowOk at hok
  have := scanDigits_eq s strict stop L start false 0 0 hL
  rw [show UInt64.ofNat 0 = 0 from rfl] at this
  rw [this] at hok ⊢
  cases hs : scanChars strict L false 0 0 with
  | none => rfl
  | some p =>
    obtain ⟨cnt, w⟩ := p
    obtain ⟨-, hc, hw⟩ := scanChars_spec strict L false 0 0 cnt w hs
    have hw := hw (by simp)
    simp only [Option.map_some]
    split
    · next hcnt =>
      have : w < 2 ^ 64 :=
        Nat.lt_of_lt_of_le hw (Nat.le_trans (Nat.pow_le_pow_right (by decide) hcnt) (by decide))
      rw [uint64ToNat_spec hR, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]
    · next hcnt =>
      have he : AllDigits (ByteArray.emptyWithCapacity cnt) 0
          (ByteArray.emptyWithCapacity cnt).size := fun k hk => absurd hk (Nat.not_lt_zero k)
      have hs' : scanChars strict L false (ByteArray.emptyWithCapacity cnt).size
          (decRange (ByteArray.emptyWithCapacity cnt) 0 (ByteArray.emptyWithCapacity cnt).size) =
          some (cnt, w) := by
        rw [show (ByteArray.emptyWithCapacity cnt).size = 0 from rfl]; exact hs
      obtain ⟨hsz, hd, hv⟩ := collectDigits_eq s strict stop L start false _ cnt w hL he hs'
      simp only [hs, Option.map_some] at hok
      replace hok := hok.resolve_left hcnt
      generalize collectDigits s stop start (ByteArray.emptyWithCapacity cnt) = b at hsz hd hv hok ⊢
      subst hsz
      obtain ⟨v, n⟩ := ofDigitsDC_spec b 0 b.size (by lia) hd hok
      rw [ofBigNat_spec hR _ n (size_ofDigitsDC _ _ _), v, hv]

/--
`digitsToNat` scans the UTF-8 bytes of `L` as `scanChars` scans `L`: up to 37 bytes that are all
digits by `readStr` in place, more than 37 by `ofDigitsDC` on the bytes of the string, and otherwise
as `digitsToNatSlow`, unless it runs out of memory.
-/
public theorem digitsToNat_spec (hR : R.Lawful) (s : String) (strict : Bool) (start stop : Nat)
    (L : List Char)
    (hL : (s.toByteArray.data.toList.drop start).take (stop - start) =
      L.flatMap String.utf8EncodeChar)
    (hok : digitsToNatOk s strict start stop) :
    R.digitsToNat s strict start stop = (scanChars strict L false 0 0).map Prod.snd := by
  have hsz : s.toUTF8.size = s.utf8ByteSize := rfl
  have hne : 0 < stop - start → stop ≤ s.utf8ByteSize → L ≠ [] := by
    rintro h h' rfl
    have := congrArg List.length hL
    simp only [List.length_take, List.length_drop, Array.length_toList, List.flatMap_nil,
      List.length_nil] at this
    have : s.toByteArray.data.size = s.utf8ByteSize := rfl
    lia
  unfold digitsToNat
  split
  · next h =>
    split
    · next hd =>
      have had := digitsInStr_spec _ _ _ hd
      rw [scanChars_allDigits s.toUTF8 strict stop (by rw [hsz]; exact h.2.2) L start false 0 0 hL
        had (hne h.1 h.2.2)]
      simp only [Nat.zero_mul, Nat.zero_add, Option.map_some]
      split
      · next hf =>
        rw [uint64ToNat_spec hR, readStr_eq, readDigits_spec _ _ _ _ had (by
          have := decRange_lt s.toUTF8 start (stop - start)
          have : (10 : Nat) ^ (stop - start) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) hf
          have : (10 : Nat) ^ 19 < 2 ^ 64 := by decide +kernel
          simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]; lia)]
        simp
      · obtain ⟨v, n⟩ := val_ofWords2
          (readStr s start (stop - start - 19) 0 * ten19 +
            readStr s (start + (stop - start - 19)) (stop - start - (stop - start - 19)) 0)
          ((readStr s start (stop - start - 19) 0).mulHi ten19 +
            (if readStr s start (stop - start - 19) 0 * ten19 +
                readStr s (start + (stop - start - 19)) (stop - start - (stop - start - 19)) 0 <
              readStr s (start + (stop - start - 19)) (stop - start - (stop - start - 19)) 0
            then 1 else 0))
        rw [ofBigNat_spec hR _ n (by unfold ofWords2; exact BigNat.size_normalize _), v]
        simp only [readStr_eq]
        rw [readHead_spec _ _ _ (by lia) had]
    · exact digitsToNatSlow_spec hR s strict start stop L hL hok.2
  · split
    · next h0 h =>
      dsimp only
      split
      · next hd =>
        have hmax := maxBytes_lt
        have : USize.size = 2 ^ System.Platform.numBits := rfl
        have hst : stop.toUSize.toNat = stop := by
          rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
        have hsa : start.toUSize.toNat = start := by
          rw [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (by lia)]
        have had := digitsIn_spec _ _ _ _ hd
        rw [hst, hsa] at had
        have hok1 := hok.1 h.1 h.2.1 had
        obtain ⟨v, n⟩ := ofDigitsDC_spec _ _ _ (by rw [hsz]; lia) had hok1
        rw [ofBigNat_spec hR _ n (size_ofDigitsDC _ _ _), v]
        rw [scanChars_allDigits s.toUTF8 strict stop (by rw [hsz]; exact h.2.1) L start false 0 0
          hL had (hne (by lia) h.2.1)]
        simp
      · exact digitsToNatSlow_spec hR s strict start stop L hL hok.2
    · exact digitsToNatSlow_spec hR s strict start stop L hL hok.2

/--
`sliceToNat` computes `String.Slice.toNat?`, which the runtime implements by it, unless it runs out
of memory (see `sliceToNat_ok`).
-/
public theorem sliceToNat_spec (hR : R.Lawful) (s : String.Slice) (hok : sliceToNatOk s) :
    R.sliceToNat s = s.toNat? := by
  unfold sliceToNat
  rw [digitsToNat_spec hR _ _ _ _ _ (sliceToNat_hL s) hok,
    String.Slice.toNat?, isNat_eq, isNatL_eq _ false 0 0, String.Slice.foldl_eq_foldl_toList]
  cases hs : scanChars true s.copy.toList false 0 0 with
  | none => rfl
  | some p =>
    obtain ⟨h1, -, -⟩ := scanChars_spec _ _ _ _ _ _ _ hs
    simp only [Option.map_some, Option.isSome_some, ↓reduceIte, h1]
    rfl

/--
`decodeDecimalLit` computes `decodeDecimalRef`, the value of the digits of a string that may contain
`_`, unless it runs out of memory (see `decodeDecimalLit_ok`).
-/
public theorem decodeDecimalLit_spec (hR : R.Lawful) (s : String) (hok : decodeDecimalLitOk s) :
    R.decodeDecimalLit s = decodeDecimalRef s := by
  unfold decodeDecimalLit
  rw [digitsToNat_spec hR _ _ _ _ _ (decodeDecimalLit_hL s) hok, scanChars_false,
    decodeDecimalRef]

end NumRepr

end Lean.Runtime

namespace Lean.Runtime.Big

end Lean.Runtime.Big
