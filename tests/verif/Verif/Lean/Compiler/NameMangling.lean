module

import all Lean.Compiler.NameMangling
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import Init.Data.String.Lemmas
import all Init.Data.Repr
import all Init.Data.Nat.Basic

attribute [-simp] String.reduceSingleton String.reducePush

def String.posBetween {s : String} (t₁ t₂ : String) (h : s = t₁ ++ t₂) : s.Pos where
  offset := t₁.rawEndPos
  isValid := by
    rw [h]
    exact .append_right Pos.Raw.isValid_rawEndPos t₂

theorem String.Pos.Splits.eq_posBetween
    {s : String} {p : s.Pos} {t₁ t₂ : String} (h : p.Splits t₁ t₂)
    : p = s.posBetween t₁ t₂ h.eq_append := by
  cases p
  rcases h with ⟨rfl, hp⟩
  cases hp
  rfl

theorem String.splits_posBetween {s : String} {t₁ t₂ : String} (h)
    : (s.posBetween t₁ t₂ h).Splits t₁ t₂ :=
  ⟨h, rfl⟩

@[simp]
theorem String.splits_posBetween_iff {s : String} {t₁ t₂ t₃ t₄ : String} (h)
    : (s.posBetween t₁ t₂ h).Splits t₃ t₄ ↔ t₁ = t₃ ∧ t₂ = t₄ := by
  constructor
  · intro h'
    exact (String.splits_posBetween h).eq h'
  · rintro ⟨rfl, rfl⟩
    exact String.splits_posBetween h

theorem String.Pos.Splits.get_eq
    {t₁ t₂ : String} {c : Char} {s : String} {p : s.Pos}
    (h : p.Splits t₁ (String.singleton c ++ t₂))
    : p.get h.ne_endPos_of_singleton = c :=
  h.next.get_eq_of_singleton

def encodeHex (n val : Nat) : String :=
  match n with
  | 0 => ""
  | k + 1 => (String.singleton <| Nat.digitChar (val / 16 ^ k % 16)) ++ encodeHex k val

theorem String.singleton_append_cases (s : String)
    : s = "" ∨ ∃ c s', s = String.singleton c ++ s' := by
  simp only [toList_empty, ← String.toList_inj, toList_append, toList_singleton,
    List.singleton_append]
  rcases s.toList with _ | ⟨a, b⟩
  · simp
  · right
    exists a, .ofList b
    simp

theorem pushHex_eq_encodeHex {s : String} {n : Nat} {i : UInt32} (h : n ≤ 8)
    : s.pushHex n i = s ++ encodeHex n i.toNat := by
  fun_induction String.pushHex
  · simp [encodeHex]
  · rename_i s k i' ih
    rw [ih (Nat.le_of_succ_le h)]
    rw [encodeHex, ← String.append_assoc, String.append_singleton]
    congr 2
    have : i.toNat / 16 ^ k % 16 = i'.toNat := by
      simp only [i', UInt32.toNat_and, UInt32.reduceToNat]
      rw [show 15 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      congr 1
      rw [UInt32.toNat_shiftRight, UInt32.toNat_mul, UInt32.toNat_ofNat',
        Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (by simp; omega),
        Nat.mod_eq_of_lt (by simp; omega)]
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
      simp only [UInt32.reduceToNat, Nat.reducePow]
    rw [this]
    show String.digitChar _ ?hlt16 = _
    have hlt16 := ?hlt16
    change String.digitChar i' hlt16 = _
    clear ih h this
    clear_value i'
    rcases i' with ⟨i, h⟩
    change i < 16 at hlt16
    cases (show h = Nat.lt_trans hlt16 (by decide) from rfl)
    decide +revert

theorem checkLowerHex_encodeHex {s : String} {p : s.Pos} (h : p.Splits t₁ (encodeHex n val ++ t₂))
    : Lean.checkLowerHex n s p = true := by
  fun_induction encodeHex generalizing t₁ t₂ p
  · rfl
  · rename_i k ih
    rw [String.append_assoc] at h
    suffices (val / 16 ^ k % 16).digitChar.isDigit = true
        ∨ 97 ≤ (val / 16 ^ k % 16).digitChar.val ∧ (val / 16 ^ k % 16).digitChar.val ≤ 102 by
      simpa [Lean.checkLowerHex, ih h.next, h.eq_endPos_iff, h.get_eq]
    have h'' : val / 16 ^ k % 16 < 16 := Nat.mod_lt _ (by decide)
    generalize val / 16 ^ k % 16 = c at h''
    decide +revert

theorem checkLowerHex_eq_isSome {s : String} {p : s.Pos} (acc : Nat)
    : (Lean.parseLowerHex? n s p acc).isSome = Lean.checkLowerHex n s p := by
  fun_induction Lean.parseLowerHex?
  · simp [Lean.checkLowerHex]
  · simp [Lean.checkLowerHex]
  · rename_i h _
    replace h := Option.isSome_of_eq_some h
    simp_all [Lean.fromHex?, Lean.checkLowerHex, apply_ite Option.isSome]
  · rename_i h
    simp_all [Lean.fromHex?, apply_ite (· = none), Lean.checkLowerHex, -not_and]

@[simp]
theorem utf8ByteSize_encodeHex {n val : Nat} : (encodeHex n val).utf8ByteSize = n := by
  induction n with
  | zero => simp [encodeHex]
  | succ k ih =>
    simp only [encodeHex, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih,
      Nat.add_comm k, Nat.add_right_cancel_iff]
    have : val / 16 ^ k % 16 < 16 := Nat.mod_lt _ (by decide)
    generalize val / 16 ^ k % 16 = i at this
    decide +revert

theorem Nat.shiftLeft_or_eq_add (a b c : Nat) (h : c < 2 ^ b)
    : (a <<< b) ||| c = a * 2 ^ b + c := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw (occs := [2]) [Nat.testBit_eq_decide_div_mod_eq]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [testBit_or, testBit_shiftLeft, ge_iff_le, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases hb : b ≤ i
  · have : c.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, Nat.div_eq_of_lt]
      · decide
      · exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hb)
    simp only [hb, true_and, this, Bool.false_eq_true, or_false]
    obtain ⟨i, rfl⟩ := hb.dest
    simp [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm _ c, Nat.add_mul_div_right,
      Nat.two_pow_pos, Nat.div_eq_of_lt h, Nat.testBit_eq_decide_div_mod_eq]
  · simp only [hb, false_and, false_or]
    simp only [Nat.not_le] at hb
    obtain ⟨d, rfl⟩ := hb.dest
    rw [Nat.succ_add, ← Nat.add_succ, Nat.pow_add', ← Nat.mul_assoc, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), ← Nat.add_mod_mod, Nat.pow_succ,
      ← Nat.mul_assoc, Nat.mul_mod_left, Nat.add_zero, testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq]

theorem fromHex?_digitChar (hn : n < 16) : Lean.fromHex? (Nat.digitChar n) = some n := by
  decide +revert

theorem parseLowerHex_encodeHex
    {s : String} {p : s.Pos} {t₁ t₂ : String} (hp : p.Splits t₁ (encodeHex n val ++ t₂))
    : Lean.parseLowerHex? n s p i
      = some (
        s.posBetween (t₁ ++ encodeHex n val) t₂ (by simp [String.append_assoc, hp.eq_append]),
        i * 16 ^ n + val % 16 ^ n
      ) := by
  fun_induction encodeHex generalizing p t₁ t₂ i
  · simp_all [Lean.parseLowerHex?, Nat.mod_one, hp.eq_posBetween]
  · rename_i k ih
    rw [String.append_assoc] at hp
    simp only [Lean.parseLowerHex?, hp.ne_endPos_of_singleton, ↓ reduceDIte, hp.get_eq,
      Nat.zero_lt_succ, Nat.mod_lt, fromHex?_digitChar, ih hp.next, String.append_singleton,
      ← String.append_assoc, Nat.succ_eq_add_one, Option.some.injEq, Prod.mk.injEq, true_and]
    have h'' : val / 16 ^ k % 16 < 16 := Nat.mod_lt _ (by decide)
    generalize hc : val / 16 ^ k % 16 = c at h''
    have this (a h) := Nat.shiftLeft_or_eq_add i 4 a h
    simp only [Nat.reducePow] at this
    rw [Nat.pow_succ, Nat.mul_comm _ 16, ← Nat.mul_assoc, Nat.mul_comm 16, Nat.mod_mul,
      Nat.add_comm (val % 16 ^ k), ← Nat.add_assoc, Nat.add_right_cancel_iff]
    rw [hc, Nat.mul_comm _ c, ← Nat.add_mul, ← this c h'']

def Char.mangle (c : Char) : String :=
  if c.isAlpha || c.isDigit then
    .singleton c
  else if c = '_' then
    "__"
  else if c.toNat < 0x100 then
    "_x".pushHex 2 c.val
  else if c.toNat < 0x10000 then
    "_u".pushHex 4 c.val
  else
    "_U".pushHex 8 c.val

@[simp]
theorem Char.mangle_u : Char.mangle '_' = .singleton '_' ++ .singleton '_' := rfl

@[simp]
theorem Char.length_mangle_pos (c : Char) : 0 < c.mangle.toList.length := by
  fun_cases Char.mangle <;> simp +arith [pushHex_eq_encodeHex]

theorem String.push_append (s : String) : s.push c ++ t = s ++ (singleton c ++ t) := by
  simp only [String.push_eq_append, String.append_assoc]

theorem String.append_push (s : String) : s ++ t.push c = (s ++ t).push c := by
  simp only [String.push_eq_append, String.append_assoc]

theorem String.Pos.Splits.eq_endPos {s : String} {t : String} {p : s.Pos} (h : p.Splits t "")
    : p = s.endPos := by
  rw [h.eq_endPos_iff]

theorem String.mangleAux_step
    {s : String} {t₁ t₂ : String} {c : Char} {p : s.Pos} (hp : p.Splits t₁ (singleton c ++ t₂))
    : mangleAux s p r = mangleAux s (p.next hp.ne_endPos_of_singleton) (r ++ Char.mangle c) := by
  rw [mangleAux, Char.mangle]
  simp [hp.ne_endPos_of_singleton, ↓ reduceDIte, hp.get_eq, pushHex_eq_encodeHex,
    apply_ite (fun x => s.mangleAux (p.next hp.ne_endPos_of_singleton) (r ++ x)),
    String.append_assoc]

theorem String.mangleAux_bisimul
    {s s' : String} {t₁ t₂ t₃ : String} {p : s.Pos} {p' : s'.Pos}
    (hp : p.Splits t₁ t₃) (hp' : p'.Splits t₂ t₃)
    : mangleAux s p r = mangleAux s' p' r := by
  rcases t₃.singleton_append_cases with rfl | ⟨c, t₃, rfl⟩
  · rw [mangleAux, mangleAux, dite_eq_left hp.eq_endPos, dite_eq_left hp'.eq_endPos]
  rw [mangleAux, mangleAux]
  have ih (r) := mangleAux_bisimul (r := r) hp.next hp'.next
  simp only [hp.ne_endPos_of_singleton, hp'.ne_endPos_of_singleton, hp.get_eq, hp'.get_eq, ih]
termination_by p

theorem String.mangleAux_append : mangleAux s p (r ++ r') = r ++ mangleAux s p r' := by
  rw [String.mangleAux, String.mangleAux]
  split
  · rfl
  · extract_lets c pos
    have ih := @String.mangleAux_append s pos
    simp [← String.append_push, ih, String.append_assoc, apply_ite (fun x => r ++ x),
      pushHex_eq_encodeHex]
termination_by p

@[simp]
theorem String.Internal.mangle_empty : mangle "" = "" := by
  simp [String.Internal.mangle, String.mangleAux]

@[simp]
theorem String.Internal.mangle_singleton_append
    : mangle (String.singleton c ++ t) = c.mangle ++ String.Internal.mangle t := by
  rw [String.Internal.mangle, String.mangleAux_step (String.splits_startPos _), String.empty_append,
    ← @String.append_empty c.mangle, String.mangleAux_append,
    String.mangleAux_bisimul (singleton c ++ t).splits_startPos.next t.splits_startPos,
    String.Internal.mangle, String.append_empty]

@[simp]
theorem Char.mangle_ne_empty : Char.mangle c ≠ "" := by
  rw [Char.mangle]
  split
  · simp
  split
  · simp
  split
  · rw [pushHex_eq_encodeHex (by decide)]
    simp
  split
  · rw [pushHex_eq_encodeHex (by decide)]
    simp
  · rw [pushHex_eq_encodeHex (by decide)]
    simp

@[simp]
theorem String.Internal.mangle_eq_empty : mangle s = "" ↔ s = "" := by
  obtain rfl | ⟨c, s, rfl⟩ := s.singleton_append_cases <;> simp

@[simp]
theorem String.pushn_zero : String.pushn s c 0 = s := rfl

@[simp]
theorem String.pushn_one : String.pushn s c 1 = s.push c := rfl

theorem String.pushn_succ : String.pushn s c (n + 1) = (s.pushn c n).push c := rfl

theorem String.pushn_succ' : String.pushn s c (n + 1) = (s.push c).pushn c n := by
  rw [String.pushn, Nat.iterate_eq_iterateTR, Nat.iterateTR, Nat.iterateTR.loop]
  rw [String.pushn, Nat.iterate_eq_iterateTR, Nat.iterateTR]

@[simp]
theorem String.pushn_eq_empty : String.pushn s c n = "" ↔ s = "" ∧ n = 0 := by
  cases n <;> simp [pushn_succ]

@[simp]
theorem String.empty_eq : "" = s ↔ s = "" := eq_comm

@[simp]
theorem String.singleton_eq_push_iff {s : String} {a b : Char}
    : singleton a = s.push b ↔ s = "" ∧ a = b := by
  simpa using String.push_inj (s := "")

@[simp]
theorem String.push_eq_singleton_iff {s : String} {a b : Char}
    : s.push a = singleton b ↔ s = "" ∧ a = b := by
  simpa using String.push_inj (t := "")

theorem String.append_eq_pushn_empty_iff
    : s ++ t = pushn "" c n ↔ ∃ i j, i + j = n ∧ s = pushn "" c i ∧ t = pushn "" c j := by
  induction n generalizing s t with
  | zero => simp [and_assoc]
  | succ k ih =>
    rw [pushn_succ]
    induction t using String.push_induction
    · induction s using String.push_induction
      · simp
      · simp [pushn_succ]
    · rw [append_push]
      simp only [push_inj, ih]
      constructor
      · rintro ⟨⟨i, j, rfl, rfl, rfl⟩, rfl⟩
        exists i, j + 1
      · rintro ⟨i, j, hk, rfl, hj⟩
        rcases j with _ | j
        · simp at hj
        · cases hk
          simp only [pushn_succ, push_inj] at hj
          exact ⟨⟨i, j, rfl, rfl, hj.1⟩, hj.2⟩

@[simp]
theorem String.toList_pushn (s : String) (c : Char) (n : Nat)
    : (s.pushn c n).toList = s.toList ++ List.replicate n c := by
  induction n <;> simp_all [String.pushn_succ, List.replicate_succ']

theorem String.push_eq_pushn_iff {s : String}
    : s.push c = pushn "" c' n ↔ c = c' ∧ ∃ i, i + 1 = n ∧ s = pushn "" c' i := by
  rcases n with _ | n
  · simp
  · simp [pushn_succ, and_comm]

@[simp]
theorem String.singleton_eq_pushn_empty_iff : singleton c = pushn "" c' n ↔ c = c' ∧ n = 1 := by
  rw [← push_empty]
  rcases n with _ | _ | n <;> simp [pushn_succ]

theorem String.pushn_normalize : String.pushn s c n = s ++ "".pushn c n := by
  simp only [String.pushn, Nat.iterate_eq_iterateTR, Nat.iterateTR]
  induction n generalizing s with
  | zero => simp [Nat.iterateTR.loop]
  | succ k ih =>
    simp only [Nat.iterateTR.loop]
    conv => lhs; rw [ih]
    conv => rhs; rw [ih]
    simp [push_append]

theorem String.pushn_empty_succ : pushn "" c (n + 1) = singleton c ++ pushn "" c n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pushn_succ', pushn_normalize, push_empty, ih]

theorem String.ValidPos.lt_trans {p₁ p₂ p₃ : String.Pos s} : p₁ < p₂ → p₂ < p₃ → p₁ < p₃ :=
  Nat.lt_trans

def adigit (n : Fin 10) : Char :=
  ⟨UInt32.ofNatLT (n.val + 48) (by grind), by grind [UInt32.toNat_ofNatLT]⟩

@[simp]
theorem isDigit_adigit (i : Fin 10) : (adigit i).isDigit := by decide +revert

@[simp]
theorem isDigit_ne_u (i : Fin 10) : adigit i ≠ '_' := by decide +revert

@[simp]
theorem val_adigit (i : Fin 10)
    : (adigit i).val = UInt32.ofNatLT i (Nat.lt_trans i.isLt (by decide)) + 48 := by
  decide +revert

@[simp]
theorem adigit_eq_zero_iff (i : Fin 10) : adigit i = '0' ↔ i = 0 := by decide +revert

def digitsToString (l : List (Fin 10)) : String :=
  match l with
  | [] => ""
  | n :: ns => .singleton (adigit n) ++ digitsToString ns

theorem digitsToString_concat {l : List (Fin 10)} (i : Fin 10)
    : digitsToString (l ++ [i]) = (digitsToString l).push i.val.digitChar := by
  fun_induction digitsToString
  · decide +revert
  · rename_i n ns ih
    simp [digitsToString, ih, String.append_push]

def digitsToNat (l : List (Fin 10)) (acc : Nat) : Nat :=
  match l with
  | [] => acc
  | n :: ns => digitsToNat ns (acc * 10 + n)

theorem digitsToNat_concat {l : List (Fin 10)} (i : Fin 10)
    : digitsToNat (l ++ [i]) acc = digitsToNat l acc * 10 + i.val := by
  fun_induction digitsToNat <;> simp_all [digitsToNat]

def IsDigits (l : List (Fin 10)) : Prop := l ≠ [] ∧ (l.head? = some 0 → l = [0])

theorem Nat.toDigitsCore_normalize (base fuel val : Nat) (acc : List Char)
    : Nat.toDigitsCore base fuel val acc = Nat.toDigitsCore base fuel val [] ++ acc := by
  induction fuel generalizing val acc
  · rfl
  · rename_i ih
    simp only [toDigitsCore]
    conv => lhs; rw [ih]
    conv => rhs; rw [ih]
    simp [apply_ite (· ++ acc)]

theorem Nat.exists_toDigitsCore_eq (h : val < fuel)
    : ∃ l,
      IsDigits l ∧ digitsToString l = String.ofList (Nat.toDigitsCore 10 fuel val [])
        ∧ digitsToNat l 0 = val := by
  induction fuel generalizing val with
  | zero => nomatch h
  | succ k ih =>
    rw [Nat.toDigitsCore]
    dsimp only
    split
    · rename_i h'
      simp only [Nat.div_eq_zero_iff, reduceCtorEq, false_or] at h'
      refine ⟨[Fin.mk val h'], ?_⟩
      simp only [digitsToString, String.append_empty, ← String.toList_inj, String.toList_singleton,
        String.toList_ofList, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · simp [IsDigits]
      · clear h; decide +revert
      · simp [digitsToNat]
    · rename_i h'
      simp only [Nat.div_eq_zero_iff, reduceCtorEq, false_or, Nat.not_lt] at h'
      rw [Nat.lt_add_one_iff] at h
      specialize ih (Nat.lt_of_lt_of_le
        (Nat.div_lt_self (k := 10) (Nat.zero_lt_of_lt h') (by decide)) h)
      obtain ⟨l, ⟨hd₁, hd₂⟩, hl₁, hl₂⟩ := ih
      refine ⟨l ++ [Fin.ofNat 10 val], ?_, ?_⟩
      · obtain ⟨a, b, rfl⟩ := List.ne_nil_iff_exists_cons.mp hd₁
        grind [IsDigits, digitsToNat]
      · rw [toDigitsCore_normalize]
        simp [digitsToString_concat, Fin.val_ofNat, digitsToNat_concat, ← hl₁, hl₂,
          Nat.div_add_mod']

theorem Nat.exists_repr_eq (n : Nat)
    : ∃ l, IsDigits l ∧ digitsToString l = n.repr ∧ digitsToNat l 0 = n := by
  rw [Nat.repr, toDigits]
  exact Nat.exists_toDigitsCore_eq n.lt_add_one

namespace Lean.Name

@[simp]
theorem mangleAux_eq_empty : mangleAux nm = "" ↔ nm = .anonymous := by
  constructor
  rotate_left
  · rintro rfl; rfl
  fun_cases mangleAux
  · simp
  · simp
  · rename_i s m h
    intro hm
    simp only [String.Internal.mangle_eq_empty, m] at hm
    cases hm
    have : m = "" := by simp [m]
    rw [this] at h
    simp [Lean.checkDisambiguation] at h
  · split <;> simp
  · simp
  · simp

-- "dummy" append
def extend (n n' : Name) : Name :=
  match n' with
  | .anonymous => n
  | .str n' s => (n.extend n').str s
  | .num n' i => (n.extend n').num i

-- "n +-+ n'.reverse"
def extendRev (n n' : Name) : Name :=
  match n' with
  | .anonymous => n
  | .str n' s => (n.str s).extendRev n'
  | .num n' i => (n.num i).extendRev n'

attribute [simp] extend.eq_1 extend.eq_2 extend.eq_3
attribute [simp] extendRev.eq_1 extendRev.eq_2 extendRev.eq_3

local infixl:65 " +-+ " => extend
local infixl:65 " +-+! " => extendRev

@[simp]
theorem anonymous_extend (n : Name) : anonymous.extend n = n := by induction n <;> simp_all

theorem extend_assoc (n₁ n₂ n₃ : Name) : n₁ +-+ n₂ +-+ n₃ = n₁ +-+ (n₂ +-+ n₃) := by
  induction n₃ <;> simp_all

theorem extendRev_extend (n₁ n₂ n₃ : Name) : n₁ +-+! (n₃ +-+ n₂) = n₁ +-+! n₂ +-+! n₃ := by
  induction n₂ generalizing n₁ <;> simp_all

theorem extend_extendRev (n₁ n₂ n₃ : Name) : n₁ +-+ (n₂ +-+! n₃) = n₁ +-+ n₂ +-+! n₃ := by
  induction n₃ generalizing n₁ n₂ <;> simp_all

theorem extendRev_eq_extend (n₁ n₂ : Name) : n₁ +-+! n₂ = n₁ +-+ (anonymous +-+! n₂) := by
  rw [extend_extendRev, extend]

theorem extendRev_extendRev (n₁ n₂ n₃ : Name) : n₁ +-+! (n₃ +-+! n₂) = n₁ +-+ n₂ +-+! n₃ := by
  conv => rhs; rw [extendRev_eq_extend, extend_extendRev]
  induction n₂ generalizing n₁ n₃ <;> simp_all

@[simp]
theorem extendRev_eq_anonymous_iff (n₁ n₂ : Name)
    : n₁ +-+! n₂ = anonymous ↔ n₁ = anonymous ∧ n₂ = anonymous := by
  induction n₂ generalizing n₁ with simp_all

def prependStr (s : String) (n : Name) : Name :=
  match n with
  | .anonymous => .anonymous
  | .str .anonymous s' => .str .anonymous (s ++ s')
  | .str n s' => .str (n.prependStr s) s'
  | .num n i => .num (n.prependStr s) i

attribute [simp] prependStr.eq_1 prependStr.eq_2 prependStr.eq_4

@[simp]
theorem prependStr_empty (n : Name) : n.prependStr "" = n := by
  fun_induction prependStr <;> simp_all

@[simp]
theorem prependStr_eq_anonymous (n : Name) : n.prependStr s = anonymous ↔ n = anonymous := by
  fun_cases prependStr <;> simp

@[simp]
theorem extend_eq_anonymous (n n' : Name)
    : n +-+ n' = anonymous ↔ n = anonymous ∧ n' = anonymous := by
  cases n' <;> simp

@[simp]
theorem prependStr_str_anonymous_extend (s s' : String) (n : Name)
    : (str anonymous s' +-+ n).prependStr s = str anonymous (s ++ s') +-+ n := by
  induction n <;> simp_all [prependStr]

@[simp]
theorem prependStr_str_anonymous_extendRev (s s' : String) (n : Name)
    : (str anonymous s' +-+! n).prependStr s = str anonymous (s ++ s') +-+! n := by
  rw [extendRev_eq_extend, prependStr_str_anonymous_extend, ← extendRev_eq_extend]

@[simp]
theorem prependStr_prependStr (n : Name)
    : (n.prependStr s).prependStr s' = n.prependStr (s' ++ s) := by
  fun_induction prependStr s n <;> simp_all [String.append_assoc, prependStr]

@[simp]
theorem demangleAux_cast
    {s t : String} (h : s = t) {p : s.Pos} {res : Name} {acc : String} {ucount : Nat}
    : demangleAux t (p.cast h) res acc ucount = demangleAux s p res acc ucount := by
  cases h; rfl

@[simp]
theorem demangleAux_nameStart_cast {s t : String} (h : s = t) {p : s.Pos} {res : Name}
    : demangleAux.nameStart t (p.cast h) res = demangleAux.nameStart s p res := by
  cases h; rfl

@[simp]
theorem demangleAux_decodeNum_cast {s t : String} (h : s = t) {p : s.Pos} {res : Name} {n : Nat}
    : demangleAux.decodeNum t (p.cast h) res n = demangleAux.decodeNum s p res n := by
  cases h; rfl

def tailUnderscore (s : String) : Bool := ∃ h, (s.endPos.prev h).get (by simp) = '_'

@[simp]
theorem String.copy_sliceFrom_endPos (s : String) : (s.sliceFrom s.endPos).copy = "" := by simp

theorem tailUnderscore_def {s : String} : tailUnderscore s ↔ ∃ t : String, s = t.push '_' := by
  simp only [tailUnderscore, ne_eq, decide_eq_true_eq]
  constructor
  · intro ⟨h, h'⟩
    refine ⟨s.sliceTo (s.endPos.prev h) |>.copy, ?_⟩
    have := (s.endPos.prev h).splits_next (by simp)
    refine Eq.trans this.eq_append ?_
    rw [h', String.Pos.next_prev, String.copy_sliceFrom_endPos, String.append_empty,
      String.append_singleton]
  · rintro ⟨t, rfl⟩
    rw [← String.append_singleton]
    simp only [eq_comm (a := String.endPos _), exists_prop, and_true, String.startPos_eq_endPos_iff,
      (t ++ String.singleton '_').splits_endPos.prev.get_eq, String.append_eq_empty_iff,
      String.singleton_ne_empty, and_false, not_false_eq_true]

@[simp]
theorem tailUnderscore_empty : tailUnderscore "" = false := rfl

@[simp]
theorem tailUnderscore_u : tailUnderscore "_" = true := by
  simp only [tailUnderscore, ne_eq, decide_eq_true_eq]
  exists by simp [eq_comm (a := "_".endPos)]
  exact ("" ++ String.singleton '_').splits_endPos.prev.get_eq

theorem tailUnderscore_singleton_append {c : Char} {s : String} (h : c ≠ '_')
    : tailUnderscore (String.singleton c ++ s) = tailUnderscore s := by
  rw [Bool.eq_iff_iff, tailUnderscore_def, tailUnderscore_def]
  simp only [← String.toList_inj, String.toList_append, String.toList_singleton, List.cons_append,
    List.nil_append, String.toList_push]
  constructor
  · rintro ⟨t, ht⟩
    rcases htd : t.toList with _ | ⟨_, tt⟩
    · simp_all
    · refine ⟨.ofList tt, ?_⟩
      simp_all
  · rintro ⟨t, ht⟩
    refine ⟨.ofList (c :: t.toList), ?_⟩
    simpa

def mangleSuffix (b : Bool) (n : Name) : String :=
  match n with
  | .anonymous => ""
  | .str n s' =>
    let m := String.Internal.mangle s'
    (if b ∨ checkDisambiguation m m.startPos then "_00" else "_") ++ m
      ++ mangleSuffix (tailUnderscore s') n
  | .num n i => "_" ++ i.repr ++ "_" ++ mangleSuffix false n

@[simp]
theorem mangleSuffix_eq_empty_iff : mangleSuffix b n = "" ↔ n = anonymous := by
  cases n
  · simp [mangleSuffix]
  · rw [mangleSuffix]
    dsimp only
    split <;> simp
  · simp [mangleSuffix]

@[simp]
theorem exists_mangleSuffix_eq_append (h : n ≠ anonymous) : ∃ s, mangleSuffix b n = "_" ++ s := by
  cases n
  · contradiction
  · rw [mangleSuffix]
    dsimp only
    split
    · rw [show "_00" = "_" ++ "00" by rfl, String.append_assoc, String.append_assoc]
      simp
    · simp [String.append_assoc]
  · simp [mangleSuffix, String.append_assoc]

theorem of_mangle_eq_pushn {part : String} (h : String.Internal.mangle part = "".pushn '_' ucount)
    : 2 ∣ ucount ∧ part = "".pushn '_' (ucount / 2) := by
  obtain rfl | ⟨c, s, rfl⟩ := part.singleton_append_cases
  · simp_all
  · simp only [String.Internal.mangle_singleton_append, String.append_eq_pushn_empty_iff] at h
    obtain ⟨i, j, rfl, hc, hs⟩ := h
    revert hc
    fun_cases Char.mangle
    · intro; simp_all
    · intro h
      change (String.singleton '_').push '_' = _ at h
      simp only [String.push_eq_pushn_iff, String.singleton_eq_pushn_empty_iff, true_and,
          exists_eq_right, Nat.reduceAdd, eq_comm (a := 2)]
        at h
      suffices 2 ∣ j ∧ s = "".pushn '_' (j / 2) by
        simp [String.pushn_empty_succ, *, Nat.dvd_add_right]
      apply of_mangle_eq_pushn hs
    · rw [pushHex_eq_encodeHex (by decide)]
      simp [List.eq_replicate_iff, ← String.toList_inj]
    · rw [pushHex_eq_encodeHex (by decide)]
      simp [List.eq_replicate_iff, ← String.toList_inj]
    · rw [pushHex_eq_encodeHex (by decide)]
      simp [List.eq_replicate_iff, ← String.toList_inj]
termination_by part.toList.length

theorem checkDisambiguation_singleton_append
    {s t₁ t₂ : String} {p : s.Pos} (h : p.Splits t₁ (String.singleton '_' ++ t₂))
    : checkDisambiguation s p = checkDisambiguation s (p.next h.ne_endPos_of_singleton) := by
  rw [checkDisambiguation]
  simp [h.eq_endPos_iff, h.get_eq]

@[simp]
theorem checkDisambiguation_singleton_append_of_isDigit
    {s t₁ t₂ : String} {p : s.Pos} {c : Char}
    (h : c.isDigit) (hp : p.Splits t₁ (String.singleton c ++ t₂))
    : checkDisambiguation s p = true := by
  simp only [Char.isDigit, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [checkDisambiguation]
  simp only [UInt32.le_iff_toNat_le, Char.reduceVal, UInt32.reduceToNat] at h
  have (eq := hi) i := c.val.toNat - 48
  have hilt : i < 10 := by grind
  have hc
      : c
        = ⟨
          UInt32.ofNatLT (i + 48) (by clear hi h; grind),
          by clear hi h; grind [UInt32.toNat_ofNatLT]
        ⟩ := by
    simp only [UInt32.ofNatLT_add, UInt32.reduceOfNatLT, Char.ext_iff, ← UInt32.toNat_inj,
      UInt32.toNat_add, UInt32.toNat_ofNatLT, UInt32.reduceToNat, Nat.reducePow, hi]
    rw [Nat.mod_eq_of_lt (by grind), Nat.sub_add_cancel h.1]
  clear hi
  have : c ≠ '_' ∧ c ≠ 'x' ∧ c ≠ 'u' ∧ c ≠ 'U' := by subst hc; clear h hp p; decide +revert
  simpa [hp.eq_endPos_iff, hp.get_eq, this, UInt32.le_iff_toNat_le]

theorem checkDisambiguation_pushHex_x
    {s t₁ t₂ : String} {p : s.Pos} {n : UInt32} (hp : p.Splits t₁ ("x".pushHex 2 n ++ t₂))
    : checkDisambiguation s p = true := by
  rw [pushHex_eq_encodeHex (by decide), String.append_assoc, show "x" = .singleton 'x' by rfl] at hp
  rw [checkDisambiguation]
  simp [hp.ne_endPos_of_singleton, hp.get_eq, checkLowerHex_encodeHex hp.next]

theorem checkDisambiguation_pushHex_u
    {s t₁ t₂ : String} {p : s.Pos} {n : UInt32} (hp : p.Splits t₁ ("u".pushHex 4 n ++ t₂))
    : checkDisambiguation s p = true := by
  rw [pushHex_eq_encodeHex (by decide), String.append_assoc, show "u" = .singleton 'u' by rfl] at hp
  rw [checkDisambiguation]
  simp [hp.ne_endPos_of_singleton, hp.get_eq, checkLowerHex_encodeHex hp.next]

theorem checkDisambiguation_pushHex_U
    {s t₁ t₂ : String} {p : s.Pos} {n : UInt32} (hp : p.Splits t₁ ("U".pushHex 8 n ++ t₂))
    : checkDisambiguation s p = true := by
  rw [pushHex_eq_encodeHex (by decide), String.append_assoc, show "U" = .singleton 'U' by rfl] at hp
  rw [checkDisambiguation]
  simp [hp.ne_endPos_of_singleton, hp.get_eq, checkLowerHex_encodeHex hp.next]

theorem checkDisambiguation_pushHex__x
    {s t₁ t₂ : String} {p : s.Pos} {n : UInt32} (hp : p.Splits t₁ ("_x".pushHex 2 n ++ t₂))
    : checkDisambiguation s p = true := by
  rw [pushHex_eq_encodeHex (by decide), show "_x" = String.singleton '_' ++ "x" from rfl,
      String.append_assoc (s₁ := String.singleton _), ← pushHex_eq_encodeHex (by decide),
      String.append_assoc]
    at hp
  rw [checkDisambiguation_singleton_append hp, checkDisambiguation_pushHex_x hp.next]

theorem checkDisambiguation_pushHex__u
    {s t₁ t₂ : String} {p : s.Pos} {n : UInt32} (hp : p.Splits t₁ ("_u".pushHex 4 n ++ t₂))
    : checkDisambiguation s p = true := by
  rw [pushHex_eq_encodeHex (by decide), show "_u" = String.singleton '_' ++ "u" from rfl,
      String.append_assoc (s₁ := String.singleton _), ← pushHex_eq_encodeHex (by decide),
      String.append_assoc]
    at hp
  rw [checkDisambiguation_singleton_append hp, checkDisambiguation_pushHex_u hp.next]

theorem checkDisambiguation_pushHex__U
    {s t₁ t₂ : String} {p : s.Pos} {n : UInt32} (hp : p.Splits t₁ ("_U".pushHex 8 n ++ t₂))
    : checkDisambiguation s p = true := by
  rw [pushHex_eq_encodeHex (by decide), show "_U" = String.singleton '_' ++ "U" from rfl,
      String.append_assoc (s₁ := String.singleton _), ← pushHex_eq_encodeHex (by decide),
      String.append_assoc]
    at hp
  rw [checkDisambiguation_singleton_append hp, checkDisambiguation_pushHex_U hp.next]

theorem _root_.Nat.repr_ne_pushn : Nat.repr n ≠ String.pushn "" '_' k := by
  rw [Nat.repr, ne_eq, ← String.toList_inj]
  simp only [String.toList_ofList, String.toList_pushn, String.toList_empty, List.nil_append]
  rw [Nat.toDigits, Nat.toDigitsCore]
  dsimp only
  split
  · generalize hi : n % 10 = i
    have : i < 10 := hi ▸ Nat.mod_lt _ (by decide)
    simp only [List.eq_replicate_iff, List.length_cons, List.length_nil, Nat.zero_add,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq, not_and]
    intro
    clear hi
    decide +revert
  · rw [Nat.toDigitsCore_normalize]
    simp only [List.append_eq_replicate_iff, List.length_cons, List.length_nil, Nat.zero_add,
      List.replicate_one, List.cons.injEq, and_true, not_and]
    intro
    intro
    generalize hi : n % 10 = i
    have : i < 10 := hi ▸ Nat.mod_lt _ (by decide)
    clear hi
    revert i
    decide

@[simp]
theorem charMangle_append_eq_uu_append_iff
    : Char.mangle c ++ s = .singleton '_' ++ (.singleton '_' ++ t) ↔ c = '_' ∧ s = t := by
  fun_cases Char.mangle
  · constructor <;> intro <;> simp_all
  · rw [show "__" = .singleton '_' ++ .singleton '_' by rfl, String.append_assoc]
    simp_all
  · rw [pushHex_eq_encodeHex (by decide), show "_x" = .singleton '_' ++ .singleton 'x' by rfl,
      String.append_assoc, String.append_assoc]
    simp [*]
  · rw [pushHex_eq_encodeHex (by decide), show "_u" = .singleton '_' ++ .singleton 'u' by rfl,
      String.append_assoc, String.append_assoc]
    simp [*]
  · rw [pushHex_eq_encodeHex (by decide), show "_U" = .singleton '_' ++ .singleton 'U' by rfl,
      String.append_assoc, String.append_assoc]
    simp [*]

theorem of_charMangle_append_eq_not_u_append
    (h : a ≠ '_') (h' : Char.mangle c ++ s = .singleton a ++ t)
    : c = a ∧ c.mangle = .singleton a := by
  revert h'
  fun_cases Char.mangle
  · simp [imp.swap (b := s = t)]
  · rw [show "__" = .singleton '_' ++ .singleton '_' by rfl, String.append_assoc]
    simp [h.symm]
  · rw [pushHex_eq_encodeHex (by decide), show "_x" = .singleton '_' ++ .singleton 'x' by rfl,
      String.append_assoc, String.append_assoc]
    simp [h.symm]
  · rw [pushHex_eq_encodeHex (by decide), show "_u" = .singleton '_' ++ .singleton 'u' by rfl,
      String.append_assoc, String.append_assoc]
    simp [h.symm]
  · rw [pushHex_eq_encodeHex (by decide), show "_U" = .singleton '_' ++ .singleton 'U' by rfl,
      String.append_assoc, String.append_assoc]
    simp [h.symm]

theorem of_mangle_append_mangleSuffix_eq_pushn
    {b : Bool} {nm : Name}
    (h : String.Internal.mangle part ++ mangleSuffix b nm = "".pushn '_' ucount)
    : 2 ∣ ucount ∧ part = "".pushn '_' (ucount / 2) ∧ nm = .anonymous := by
  revert h
  fun_cases mangleSuffix
  · intro h
    simp only [String.append_empty] at h
    simp only [and_true]
    exact of_mangle_eq_pushn h
  · split
    · simp only [String.append_eq_pushn_empty_iff, reduceCtorEq, and_false, imp_false, not_exists,
        not_and]
      rintro - - rfl - - - rfl ⟨j, -, rfl, h, -⟩
      exfalso
      revert h
      change ¬ "_0".push '0' = _
      cases j <;> simp [String.pushn_succ]
    · simp only [String.append_eq_pushn_empty_iff, reduceCtorEq, and_false, imp_false, not_exists,
        not_and]
      rintro - - rfl - - - rfl ⟨-, j, rfl, -, h⟩ -
      rename_i m h'
      simp only [not_or, Bool.not_eq_true] at h'
      replace h' := h'.2
      revert h'
      simp only [imp_false, Bool.not_eq_false]
      let s := ""
      have hp : m.startPos.Splits s ("".pushn '_' j) := h ▸ m.splits_startPos
      clear_value s m
      clear h
      generalize m.startPos = p at hp
      induction j generalizing s m p with
      | zero => rw [checkDisambiguation, dite_eq_right]; simp [hp.eq_endPos_iff]
      | succ k ih =>
        rw [String.pushn_empty_succ] at hp
        rw [checkDisambiguation_singleton_append hp, ih _ _ _ hp.next]
  · intro h
    simp only [String.append_eq_pushn_empty_iff] at h
    exfalso
    obtain ⟨-, -, rfl, -, -, -, rfl, ⟨-, -, rfl, ⟨-, l, rfl, -, h''⟩, -⟩, -⟩ := h
    exact Nat.repr_ne_pushn h''

theorem checkDisambiguation_of_mangle_append_eq
    {s : String} {p : s.Pos}
    (hc : c ≠ '_') (h : Char.mangle c ++ t₁ = .singleton '_' ++ t₂)
    (hp : p.Splits sl (Char.mangle c ++ sr))
    : checkDisambiguation s p = true := by
  revert h
  revert hp
  fun_cases Char.mangle
  · simp_all
  · contradiction
  · intro hp; simp [checkDisambiguation_pushHex__x hp]
  · intro hp; simp [checkDisambiguation_pushHex__u hp]
  · intro hp; simp [checkDisambiguation_pushHex__U hp]

theorem checkDisambiguation_of_mangle_append_eq'
    {s : String} {p : s.Pos}
    (hc : c ≠ '_') (h : Char.mangle c ++ t₁ = .singleton '_' ++ t₂) (hp : p.Splits sl t₂)
    : checkDisambiguation s p = true := by
  revert h
  fun_cases Char.mangle
  · simp_all
  · contradiction
  · rw [pushHex_eq_encodeHex (by decide), show "_x" = .singleton '_' ++ "x" by rfl,
      String.append_assoc, String.append_assoc, ← @String.append_assoc "x",
      ← pushHex_eq_encodeHex (by decide), String.append_right_inj]
    rintro rfl
    rw [checkDisambiguation_pushHex_x hp]
  · rw [pushHex_eq_encodeHex (by decide), show "_u" = .singleton '_' ++ "u" by rfl,
      String.append_assoc, String.append_assoc, ← @String.append_assoc "u",
      ← pushHex_eq_encodeHex (by decide), String.append_right_inj]
    rintro rfl
    rw [checkDisambiguation_pushHex_u hp]
  · rw [pushHex_eq_encodeHex (by decide), show "_U" = .singleton '_' ++ "U" by rfl,
      String.append_assoc, String.append_assoc, ← @String.append_assoc "U",
      ← pushHex_eq_encodeHex (by decide), String.append_right_inj]
    rintro rfl
    rw [checkDisambiguation_pushHex_U hp]

theorem mangleSuffix_ne_append (hc : c ≠ '_')
    : mangleSuffix b nm ≠ "".pushn '_' (2 * ucount) ++ (String.singleton c ++ t) := by
  induction nm generalizing b ucount
  · simp [mangleSuffix]
  · rename_i n s ih
    rw [mangleSuffix]
    dsimp only
    split
    · rw [show "_00" = .singleton '_' ++ .singleton '0' ++ "0" by rfl, String.append_assoc,
        String.append_assoc, String.append_assoc]
      rcases ucount with _ | u
      · simp [hc.symm]
      · simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc]
    · rename_i h
      simp only [not_or, Bool.not_eq_true] at h
      replace h := h.2
      rw [show "_" = .singleton '_' by rfl]
      rcases ucount with _ | u
      · simp [String.append_assoc, hc.symm]
      simp only [String.append_assoc, Nat.mul_add, Nat.mul_one, String.pushn_empty_succ, ne_eq,
        String.append_right_inj]
      let aa := ""
      have hp : (String.Internal.mangle s).startPos.Splits aa (String.Internal.mangle s) :=
        (String.Internal.mangle s).splits_startPos
      generalize (String.Internal.mangle s).startPos = p at h hp
      clear_value aa
      have (eq := sseq) ss := String.Internal.mangle s
      revert p
      rw (occs := [1, 2, 3]) [← sseq]
      intro p h hp
      clear sseq
      generalize tailUnderscore s = b
      induction u generalizing aa p s with
      | zero =>
        obtain rfl | ⟨d, s, rfl⟩ := s.singleton_append_cases
        · simp [checkDisambiguation, hp.eq_endPos_iff] at h
        simp only [String.Internal.mangle_singleton_append, Nat.mul_zero, String.pushn_zero,
          String.empty_append, ne_eq]
        by_cases hd : d = '_'
        · simp [hd, String.append_assoc, -String.append_singleton, hc.symm]
        · intro h'
          rw [String.append_assoc] at h'
          rw [String.Internal.mangle_singleton_append] at hp
          rw [checkDisambiguation_of_mangle_append_eq hd h' hp] at h
          contradiction
      | succ u ih' =>
        simp only [String.append_assoc, Nat.mul_add, Nat.mul_one, String.pushn_empty_succ]
        obtain rfl | ⟨d, s, rfl⟩ := s.singleton_append_cases
        · simp [checkDisambiguation, hp.eq_endPos_iff] at h
        · simp only [String.Internal.mangle_singleton_append, String.append_assoc,
            charMangle_append_eq_uu_append_iff, not_and]
          rintro rfl
          rw [String.Internal.mangle_singleton_append, Char.mangle_u, String.append_assoc] at hp
          rw [checkDisambiguation_singleton_append hp, checkDisambiguation_singleton_append hp.next]
            at h
          exact ih' _ _ _ h hp.next.next
  · rename_i n i ih
    rw [mangleSuffix, show "_" = .singleton '_' by rfl, String.append_assoc, String.append_assoc]
    rcases ucount with _ | u
    · simp [hc.symm]
    · obtain ⟨_ | ⟨d, ds⟩, ⟨hds, -⟩, hrepr, -⟩ := Nat.exists_repr_eq i
      · contradiction
      rw [← hrepr, digitsToString, String.append_assoc]
      simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc]

@[simp]
theorem imp_imp_imp (a b c : Prop) : (a → b) → (a → c) ↔ a → b → c := by grind

theorem checkLowerHex_append_mangleSuffix_imp
    {s s' : String} {p : s.Pos} {p' : s'.Pos} (hp : p.Splits t₁ t₂)
    (hp' : p'.Splits t₃ (t₂ ++ mangleSuffix b nm)) (h : checkLowerHex n s p = false)
    : checkLowerHex n s' p' = false := by
  induction n generalizing t₁ t₂ t₃ p p' with
  | zero => simp [checkLowerHex] at h
  | succ k ih =>
    obtain rfl | ⟨c, s, rfl⟩ := t₂.singleton_append_cases
    · simp only [checkLowerHex, hp'.eq_endPos_iff, String.empty_append, mangleSuffix_eq_empty_iff,
        ge_iff_le, dite_eq_left_iff, Bool.and_eq_false_imp, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      intro hnm
      obtain ⟨s, hs⟩ := exists_mangleSuffix_eq_append (b := b) hnm
      rw [hs, String.empty_append, show "_" = .singleton '_' by rfl] at hp'
      simp [hp'.get_eq]
    · rw [String.append_assoc] at hp'
      revert h
      simp [checkLowerHex, hp'.eq_endPos_iff, hp.eq_endPos_iff, hp.get_eq, hp'.get_eq,
        eq_true (ih hp.next hp'.next)]

theorem of_mangle_append_mangleSuffix_eq_pushn_even_append
    {ss : String} {s s' : String} {p : s.Pos} {p' : s'.Pos}
    (hp : p.Splits sl (String.Internal.mangle ss)) (hp' : p'.Splits sll t')
    (acc : Nat) (htc : tc ≠ '_')
    (ht : String.Internal.mangle ss ++ mangleSuffix b nm
      = "".pushn '_' (2 * u) ++ (String.singleton tc ++ t'))
    (hdis : checkDisambiguation s p = false)
    : tc.isDigit = false ∧ (tc = 'x' → parseLowerHex? 2 s' p' acc = none)
      ∧ (tc = 'u' → parseLowerHex? 4 s' p' acc = none)
      ∧ (tc = 'U' → parseLowerHex? 8 s' p' acc = none) := by
  obtain rfl | ⟨c, ss2, rfl⟩ := ss.singleton_append_cases
  · simp only [String.Internal.mangle_empty, String.empty_append] at ht
    exact absurd ht (mangleSuffix_ne_append htc)
  · simp only [String.Internal.mangle_singleton_append] at ht
    cases u with
    | succ u =>
      simp only [String.append_assoc, Nat.mul_add, Nat.mul_one, String.pushn_empty_succ,
          charMangle_append_eq_uu_append_iff]
        at ht
      rw [ht.1, String.Internal.mangle_singleton_append, Char.mangle_u, String.append_assoc] at hp
      rw [checkDisambiguation_singleton_append hp, checkDisambiguation_singleton_append hp.next]
        at hdis
      apply of_mangle_append_mangleSuffix_eq_pushn_even_append hp.next.next hp' acc htc ht.2 hdis
    | zero => ?_
    simp only [Nat.mul_zero, String.pushn_zero, String.empty_append, String.append_assoc] at ht
    obtain ⟨rfl, hm⟩ := of_charMangle_append_eq_not_u_append htc ht
    rw [String.Internal.mangle_singleton_append, hm] at hp
    rw [checkDisambiguation] at hdis
    replace hdis
        : if c = 'x' then
            checkLowerHex 2 s (p.next hp.ne_endPos_of_singleton) = false
          else if c = 'u' then
            checkLowerHex 4 s (p.next hp.ne_endPos_of_singleton) = false
          else if c = 'U' then
            checkLowerHex 8 s (p.next hp.ne_endPos_of_singleton) = false
          else
            c.isDigit = false := by
      simpa [htc, Char.isDigit, hp.get_eq, hp.eq_endPos_iff] using hdis
    rw [hm, String.append_right_inj] at ht
    rw [← ht] at hp'
    simp only [← Option.not_isSome_iff_eq_none, checkLowerHex_eq_isSome]
    split at hdis
    · simp [checkLowerHex_append_mangleSuffix_imp hp.next hp' hdis, *]
    split at hdis
    · simp [checkLowerHex_append_mangleSuffix_imp hp.next hp' hdis, *]
    split at hdis
    · simp [checkLowerHex_append_mangleSuffix_imp hp.next hp' hdis, *]
    · simp [*]

theorem demangleAux_ucount_reduction
    (hc : c ≠ '_')
    (h : String.Internal.mangle part ++ mangleSuffix (b || tailUnderscore part) nm
      = "".pushn '_' (2 * ucount) ++ (String.singleton c ++ t))
    : ∃ p2 : String, ∃ b,
      String.Internal.mangle p2 ++ mangleSuffix (b || tailUnderscore p2) nm = t
        ∧ part = "".pushn '_' ucount ++ (String.singleton c ++ p2) := by
  induction ucount generalizing part b with
  | zero =>
    obtain rfl | ⟨d, s, rfl⟩ := part.singleton_append_cases
    · simp only [String.Internal.mangle_empty, tailUnderscore_empty, Bool.or_false,
          String.empty_append]
        at h
      apply absurd h
      exact mangleSuffix_ne_append hc
    · simp only [String.Internal.mangle_singleton_append, String.append_assoc, Nat.mul_zero,
          String.pushn_zero, String.empty_append]
        at h
      obtain ⟨rfl, h'⟩ := of_charMangle_append_eq_not_u_append hc h
      simp only [h', String.append_right_inj] at h
      exists s, b || tailUnderscore (String.singleton d ++ s)
      simp only [String.pushn_zero, String.empty_append, and_true]
      refine cast ?_ h
      congr 3
      simp only [Bool.eq_self_or, Bool.or_eq_true, tailUnderscore_def]
      rintro ⟨t, rfl⟩
      exact .inr ⟨String.singleton d ++ t, String.append_push _⟩
  | succ k ih =>
    obtain rfl | ⟨d, s, rfl⟩ := part.singleton_append_cases
    · simp only [String.Internal.mangle_empty, tailUnderscore_empty, Bool.or_false,
          String.empty_append]
        at h
      apply absurd h
      exact mangleSuffix_ne_append hc
    · simp only [String.Internal.mangle_singleton_append, String.append_assoc, Nat.mul_add,
          Nat.mul_one, String.pushn_empty_succ, charMangle_append_eq_uu_append_iff]
        at h ih
      have ⟨p2, b, hp2, hsp2⟩ := @ih s (b || tailUnderscore (String.singleton d ++ s)) ?side
      case side =>
        refine cast ?_ h.2
        congr 3
        simp only [Bool.eq_self_or, Bool.or_eq_true, tailUnderscore_def]
        rintro ⟨t, rfl⟩
        exact .inr ⟨String.singleton d ++ t, String.append_push _⟩
      exists p2, b
      refine ⟨hp2, ?_⟩
      rw [hsp2, String.pushn_empty_succ, h.1, String.append_assoc]

theorem demangleAux_nameStart_normal_str
    {s pre s' t : String} {p : s.Pos} {n res : Name}
    (hp : p.Splits pre t) (ht : t = String.Internal.mangle s' ++ mangleSuffix (tailUnderscore s') n)
    (h : checkDisambiguation _ (String.Internal.mangle s').startPos = false)
    (demangleAux_thm : ∀ part nm {acc ucount s ss tt p},
      2 * tt.toList.length + ucount < 2 * t.toList.length → p.Splits ss tt
        → String.Internal.mangle part ++ mangleSuffix (tailUnderscore part) nm
          = "".pushn '_' ucount ++ tt
        → demangleAux s p res acc ucount = str res (acc ++ part) +-+! nm)
    : demangleAux.nameStart s p res = str res s' +-+! n := by
  generalize hm : String.Internal.mangle s' = m at h ht
  obtain rfl | ⟨c, s, rfl⟩ := s'.singleton_append_cases
  · simp only [String.Internal.mangle_empty] at hm
    subst hm
    simp [checkDisambiguation] at h
  subst ht
  simp only [String.Internal.mangle_singleton_append] at hm
  subst hm
  generalize hc : c.mangle = m at h
  rw [String.append_assoc] at hp
  revert hc
  revert hp
  fun_cases Char.mangle
  · rintro hp rfl
    rw [demangleAux.nameStart, dite_eq_right hp.ne_endPos_of_singleton]
    simp only [hp.get_eq, ne_eq]
    split
    · simp [checkDisambiguation_singleton_append_of_isDigit ‹_› (String.splits_startPos _)] at h
    split
    · simp_all
    · rw [demangleAux_thm s n _ hp.next]
      · simp only [String.pushn_zero, String.empty_append, String.append_right_inj]
        congr 1
        rw [tailUnderscore_singleton_append ‹_›]
      · simp
  · rintro hp rfl
    rw [show "__" = .singleton '_' ++ .singleton '_' by rfl, String.append_assoc] at hp
    rw [demangleAux.nameStart, dite_eq_right hp.ne_endPos_of_singleton]
    simp [hp.get_eq]
    rw [demangleAux_thm (String.singleton '_' ++ s) n _ hp.next, String.empty_append, ‹c = '_'›]
    · simp [Char.mangle, show "__" = String.singleton '_' ++ .singleton '_' by rfl,
        ← String.append_assoc, ‹c = '_'›]
    · simp +arith [*, Char.mangle]
  · rintro hp rfl
    simp only [checkDisambiguation_pushHex__x (String.splits_startPos _), Bool.true_eq_false] at h
  · rintro hp rfl
    simp only [checkDisambiguation_pushHex__u (String.splits_startPos _), Bool.true_eq_false] at h
  · rintro hp rfl
    simp only [checkDisambiguation_pushHex__U (String.splits_startPos _), Bool.true_eq_false] at h

@[simp]
theorem tailUnderscore_or (b : Bool) (pc : Char) (pt : String)
    : (b || tailUnderscore (String.singleton pc ++ pt) || tailUnderscore pt)
      = (b || tailUnderscore (String.singleton pc ++ pt)) := by
  simp only [Bool.or_eq_left_iff_imp, Bool.or_eq_true, tailUnderscore_def]
  rintro ⟨t, rfl⟩
  exact .inr ⟨String.singleton pc ++ t, String.append_push _⟩

theorem checkDisambiguation_of_mangle_append_mangleSuffix_eq
    {s : String} {p : s.Pos} (hp : p.Splits sl t)
    (h : String.Internal.mangle pt ++ mangleSuffix b nm = "".pushn '_' (2 * u + 1) ++ t)
    (hb : tailUnderscore ("_" ++ pt) → b) (htc : tc ≠ '_') (ht : t = String.singleton tc ++ tt)
    : checkDisambiguation s p := by
  obtain rfl | ⟨c, pt, rfl⟩ := pt.singleton_append_cases
  · simp only [String.append_empty, tailUnderscore_u, forall_const] at hb
    simp only [String.Internal.mangle_empty, hb, String.empty_append] at h
    rcases nm with _ | _ | ⟨_, i⟩
    · simp [mangleSuffix] at h
    · simp only [mangleSuffix, true_or, ↓ reduceIte,
          show "_00" = .singleton '_' ++ (.singleton '0' ++ "0") by rfl, String.append_assoc,
          String.pushn_empty_succ, String.append_right_inj]
        at h
      cases u with
      | succ u => simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc] at h
      | zero => ?_
      simp only [Nat.mul_zero, String.pushn_zero, String.empty_append] at h
      cases h
      exact checkDisambiguation_singleton_append_of_isDigit (by decide) hp
    · simp only [mangleSuffix, show "_" = .singleton '_' by rfl, String.append_assoc,
          String.pushn_empty_succ, String.append_right_inj]
        at h
      obtain ⟨_ | ⟨d, l⟩, ⟨hds, -⟩, hrepr, -⟩ := i.exists_repr_eq
      · contradiction
      rw [← hrepr, digitsToString] at h
      cases u with
      | succ u => simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc] at h
      | zero => ?_
      simp only [String.append_assoc, Nat.mul_zero, String.pushn_zero, String.empty_append] at h
      cases h
      exact checkDisambiguation_singleton_append_of_isDigit (by simp) hp
  · simp only [String.Internal.mangle_singleton_append, String.append_assoc] at h
    by_cases hc : c = '_'
    · simp only [hc, Char.mangle_u, String.append_assoc, String.pushn_empty_succ,
          String.append_right_inj]
        at h
      rcases hu : u with _ | u
      · simp [hu, ht, htc.symm] at h
      · rw [hu, Nat.mul_add, String.pushn_empty_succ, String.append_assoc, String.append_right_inj]
          at h
        apply checkDisambiguation_of_mangle_append_mangleSuffix_eq hp h _ htc ht
        intro h₁
        apply hb
        rw [tailUnderscore_def] at h₁ ⊢
        obtain ⟨t, ht⟩ := h₁
        exists "_" ++ t
        simp [hc, show .singleton '_' = "_" by rfl, ht, String.append_push]
    · rw [String.pushn_empty_succ, String.append_assoc] at h
      rcases u with _ | u
      · simp only [Nat.mul_zero, String.pushn_zero, String.empty_append] at h
        rw [checkDisambiguation_of_mangle_append_eq' hc h hp]
      · simp [hc, Nat.mul_add, String.pushn_empty_succ, String.append_assoc] at h
termination_by u

theorem demangleAux_ucount_output
    {s : String} {p : s.Pos} (hp : p.Splits t' (String.singleton c ++ t))
    (hc : c ≠ '_')
    (h : String.Internal.mangle pt ++ mangleSuffix (b || tailUnderscore ("_" ++ pt)) nm
      = "".pushn '_' (2 * u + 1) ++ (String.singleton c ++ t))
    : demangleAux s p res acc (2 * u + 3) = demangleAux s p res (acc.push '_') (2 * u + 1) := by
  fun_cases Lean.Name.demangleAux _ _ _ acc _
  · rw [demangleAux, dite_eq_left ‹_›]
    simp [Nat.mul_add_div, String.pushn_succ']
  · rename_i ch _ hch
    simp [hc, hp.get_eq, ch] at hch
  · simp_all
  · conv =>
      rhs
      rw [demangleAux, dite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right (by simp), ite_eq_left ‹_›,
        dite_eq_left ‹_›]
    rename_i p _ _ _ res _
    simp [res, p, Nat.mul_add_div, String.pushn_succ']
  · conv =>
      rhs
      rw [demangleAux, dite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right (by simp), ite_eq_left ‹_›,
        dite_eq_right ‹_›]
    rename_i ch p _ _ _ res _
    simp [res, p, ch, Nat.mul_add_div, String.pushn_succ']
  · conv =>
      rhs
      rw [demangleAux, dite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right (by simp),
        ite_eq_right ‹_›,
        eq_of_heq <| Lean.Name.demangleAux.match_6.congr_eq_1
          (motive := fun _ _ => Name)
          (heq_1 := ‹p.get _ = 'x'›) (heq_2 := ‹_›) ..]
    rename_i acc _
    simp [acc, Nat.mul_add_div, String.pushn_succ']
  · conv =>
      rhs
      rw [demangleAux, dite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right (by simp),
        ite_eq_right ‹_›,
        eq_of_heq <| Lean.Name.demangleAux.match_6.congr_eq_2
          (motive := fun _ _ => Name)
          (heq_1 := rfl) (heq_2 := rfl) _ _ _ _ _ _ _ ‹_›,
        eq_of_heq <| Lean.Name.demangleAux.match_4.congr_eq_1
          (motive := fun _ _ => Name)
          (heq_1 := ‹p.get _ = 'u'›) (heq_2 := ‹_›) ..]
    rename_i acc _ _
    simp [acc, Nat.mul_add_div, String.pushn_succ']
  · conv =>
      rhs
      rw [demangleAux, dite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right (by simp),
        ite_eq_right ‹_›,
        eq_of_heq <| Lean.Name.demangleAux.match_6.congr_eq_2
          (motive := fun _ _ => Name)
          (heq_1 := rfl) (heq_2 := rfl) _ _ _ _ _ _ _ ‹_›,
        eq_of_heq <| Lean.Name.demangleAux.match_4.congr_eq_2
          (motive := fun _ _ => Name)
          (heq_1 := rfl) (heq_2 := rfl) _ _ _ _ _ _ _ ‹_›,
        eq_of_heq <| Lean.Name.demangleAux.match_1.congr_eq_1
          (motive := fun _ _ => Name)
          (heq_1 := ‹p.get _ = 'U'›) (heq_2 := ‹_›) ..]
    rename_i acc _ _ _
    simp [acc, Nat.mul_add_div, String.pushn_succ']
  · exfalso
    replace h :=
      checkDisambiguation_of_mangle_append_mangleSuffix_eq hp h (by simpa using Or.inr) hc rfl
    rename_i ch p hu _ hds h_x h_u h_U
    simp only [hp.get_eq, Bool.not_eq_true, ch, p, imp_false] at hu hds h_x h_u h_U
    replace h_x : c = 'x' → (Lean.parseLowerHex? 2 s p 0).isSome = false := by
      simp +contextual [Option.eq_none_iff_forall_ne_some, h_x, p]
    replace h_u : c = 'u' → (Lean.parseLowerHex? 4 s p 0).isSome = false := by
      simp +contextual [Option.eq_none_iff_forall_ne_some, h_u, p]
    replace h_U : c = 'U' → (Lean.parseLowerHex? 8 s p 0).isSome = false := by
      simp +contextual [Option.eq_none_iff_forall_ne_some, h_U, p]
    simp only [checkLowerHex_eq_isSome] at h_x h_u h_U
    rw [Bool.eq_false_iff, ne_eq, Char.isDigit, ← Bool.decide_and, decide_eq_true_eq, ge_iff_le]
      at hds
    simp only [Char.reduceVal] at hds
    rw [checkDisambiguation] at h
    simp +contextual [*, hp.get_eq, p] at h

mutual

theorem demangleAux_thm
    {s : String} {p : s.Pos} (hp : p.Splits pre t)
    (part nm b)
    (ht : String.Internal.mangle part ++ mangleSuffix (b || tailUnderscore part) nm
      = "".pushn '_' ucount ++ t)
    : demangleAux s p res acc ucount = str res (acc ++ part) +-+! nm := by
  obtain rfl | ⟨tc, t', htc⟩ := t.singleton_append_cases
  · rw [demangleAux]
    simp only [hp.eq_endPos, ↓ reduceDIte]
    rw [String.append_empty] at ht
    obtain ⟨hdvd, rfl, rfl⟩ := of_mangle_append_mangleSuffix_eq_pushn ht
    rw [← String.pushn_normalize, extendRev]
  by_cases htc1 : tc = '_'
  · rw [htc, htc1] at hp
    rw [demangleAux]
    simp only [hp.ne_endPos_of_singleton, hp.get_eq, ↓ reduceDIte, ↓ reduceIte]
    apply demangleAux_thm hp.next
    rw [String.pushn_succ, String.push_append]
    rwa [htc, htc1] at ht
  by_cases hu : 2 ∣ ucount
  · obtain ⟨ucount, rfl⟩ := hu
    rw [htc] at hp
    suffices demangleAux s (p.next hp.ne_endPos_of_singleton) res ((acc.pushn '_' ucount).push tc) 0
        = res.str (acc ++ part) +-+! nm by
      as_aux_lemma => rw [demangleAux]; simpa [htc1, hp.eq_endPos_iff, hp.get_eq]
    rw [htc] at ht
    obtain ⟨p2, b, hb, hpart⟩ := demangleAux_ucount_reduction htc1 ht
    rw [demangleAux_thm hp.next p2 nm b (by simpa), hpart, ← String.append_assoc,
      ← String.pushn_normalize, String.push_append]
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_two_not_eq_zero] at hu
  rcases (⟨ucount / 2, hu ▸ Nat.div_add_mod ucount 2⟩ : ∃ u, 2 * u + 1 = ucount) with ⟨u, hu⟩
  rw [← hu] at ht ⊢
  obtain rfl | ⟨pc, pt, rfl⟩ := part.singleton_append_cases
  · simp only [String.Internal.mangle_empty, tailUnderscore_empty, Bool.or_false,
        String.empty_append, htc, String.pushn_empty_succ, String.append_assoc]
      at ht
    rcases nm with _ | ⟨nm, ss⟩ | ⟨nm, ii⟩
    · simp [mangleSuffix] at ht
    · rw [mangleSuffix] at ht
      dsimp only at ht
      split at ht
      · rw [show "_00" = .singleton '_' ++ .singleton '0' ++ "0" by rfl, String.append_assoc,
            String.append_assoc, String.append_assoc, String.append_right_inj]
          at ht
        cases u with
        | succ u => simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc] at ht
        | zero => ?_
        simp only [Nat.mul_zero, String.pushn_zero, String.empty_append,
            String.singleton_append_inj, show "0" = .singleton '0' by rfl]
          at ht
        rw [htc, ← ht.1, ← ht.2] at hp
        suffices demangleAux s
              ((p.next hp.ne_endPos_of_singleton).next hp.next.ne_endPos_of_singleton) (res.str acc)
              "" 0
            = (res.str acc).str ss +-+! nm by
          as_aux_lemma =>
            rw [demangleAux]
            simpa [hp.eq_endPos_iff, hp.get_eq, hp.next.get_eq, hp.next.eq_endPos_iff]
        have : (String.Internal.mangle ss).toList.length
              + (mangleSuffix (tailUnderscore ss) nm).toList.length
            < t.toList.length := by
          simp +arith [htc, ← ht.2]
        rw [demangleAux_thm hp.next.next ss nm false, String.empty_append]
        simp
      · rename_i hdis
        simp only [not_or, Bool.not_eq_true] at hdis
        replace hdis := hdis.2
        rw [show "_" = .singleton '_' by rfl, String.append_assoc, String.append_right_inj] at ht
        rw [htc] at hp
        have thing :=
          of_mangle_append_mangleSuffix_eq_pushn_even_append
            (String.Internal.mangle ss).splits_startPos hp.next 0 htc1 ht hdis
        suffices demangleAux s (p.next hp.ne_endPos_of_singleton) (res.str acc)
              (("".pushn '_' ((2 * u + 1) / 2)).push tc) 0
            = (res.str acc).str ss +-+! nm by
          as_aux_lemma =>
            rw [demangleAux]; simpa +contextual [htc1, thing, hp.get_eq, hp.eq_endPos_iff]
        simp only [Nat.zero_lt_succ, Nat.mul_add_div, Nat.reduceDiv, Nat.add_zero]
        obtain ⟨p2, b, hb, hpart⟩ := demangleAux_ucount_reduction (b := false) htc1 ht
        rw [demangleAux_thm hp.next p2 nm b (by simpa), hpart, ← String.append_assoc,
          String.push_append, String.append_assoc]
    · rw [mangleSuffix, show "_" = .singleton '_' from rfl, String.append_assoc,
          String.append_assoc, String.append_right_inj]
        at ht
      obtain ⟨_ | ⟨d, ds⟩, ⟨hds, hds'⟩, hrepr, hdsval⟩ := Nat.exists_repr_eq ii
      · contradiction
      rw [← hrepr, digitsToString, String.append_assoc] at ht
      cases u with
      | succ => simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc] at ht
      | zero => ?_
      simp only [List.head?_cons, Fin.isValue, Option.some.injEq, List.cons.injEq] at hds'
      simp only [Nat.mul_zero, String.pushn_zero, String.empty_append, String.singleton_append_inj]
        at ht
      cases ht.1
      simp only [Nat.mul_zero, Nat.zero_add, String.append_empty, extendRev]
      rw [htc] at hp
      have thing : ¬(d = 0
          ∧ ∃ h : t' ≠ "",
            (p.next hp.ne_endPos_of_singleton).get (by simpa [hp.next.eq_endPos_iff]) = '0') := by
        rw [not_and]
        rintro rfl
        cases (hds' rfl).2
        simp only [digitsToString, String.empty_append, true_and] at ht
        rw [← ht] at hp
        simp [hp.next.get_eq]
      suffices demangleAux.decodeNum s (p.next hp.ne_endPos_of_singleton) (res.str acc) ↑d
          = (res.str acc).num ii +-+! nm by
        as_aux_lemma =>
          rw [demangleAux]; simpa [thing, hp.eq_endPos_iff, hp.get_eq, hp.next.eq_endPos_iff]
      rw [← hdsval, digitsToNat, Nat.zero_mul, Nat.zero_add, decodeNum_thm hp.next]
      exact ht.2.symm
  · simp only [String.Internal.mangle_singleton_append, String.pushn_empty_succ,
        String.append_assoc]
      at ht
    revert ht
    fun_cases Char.mangle pc
    · simp only [String.singleton_append_inj, and_imp]
      rintro rfl
      simp at *
    · rw [show "__" = .singleton '_' ++ .singleton '_' by rfl, String.append_assoc, htc,
        String.append_right_inj]
      rcases u with _ | u
      · simp [Ne.symm htc1]
      · simp only [Nat.mul_add, Nat.mul_one, String.pushn_empty_succ (n := 2 * u + 1),
          String.append_assoc, String.append_right_inj]
        intro h
        rw [‹pc = _›] at h
        rw [htc] at hp
        rw [demangleAux_ucount_output hp htc1 h]
        have : 2 * (1 + t'.toList.length) + (2 * u + 1) < 2 * t.toList.length + ucount := by
          simp +arith [← hu, htc]
        rw [demangleAux_thm hp pt nm (b || tailUnderscore (String.singleton '_' ++ pt)), ‹pc = _›,
          String.push_append]
        simp [h]
    · rw [pushHex_eq_encodeHex (by decide), show "_x" = .singleton '_' ++ .singleton 'x' by rfl,
        String.append_assoc, String.append_assoc, String.append_right_inj]
      cases u with
      | succ u => simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc]
      | zero => ?_
      simp only [Nat.mul_zero, String.pushn_zero, String.empty_append, Nat.zero_add]
      intro ht
      rw [← ht] at hp
      suffices demangleAux s
            (s.posBetween (pre.push 'x' ++ encodeHex 2 pc.val.toNat)
              (String.Internal.mangle pt
                ++ mangleSuffix (b || tailUnderscore (String.singleton pc ++ pt)) nm)
              (by rw [hp.eq_append]; simp [← String.append_assoc]))
            res (acc.push (Char.ofNat (pc.val.toNat % 256))) 0
          = res.str (acc ++ (String.singleton pc ++ pt)) +-+! nm by
        as_aux_lemma =>
          rw [demangleAux]
          simp [hp.eq_endPos_iff, hp.get_eq]
          split <;> simp_all [parseLowerHex_encodeHex hp.next]
      have : (String.Internal.mangle pt).toList.length
            + (mangleSuffix (b || tailUnderscore (String.singleton pc ++ pt)) nm).toList.length
          < t.toList.length := by
        simp +arith [← ht]
      conv => enter [1, 4]; rw [Nat.mod_eq_of_lt ‹_›, ← Char.toNat, Char.ofNat_toNat]
      rw [demangleAux_thm (String.splits_posBetween ..) pt nm
          (b || tailUnderscore (String.singleton pc ++ pt)),
        String.push_append]
      simp
    · rw [pushHex_eq_encodeHex (by decide), show "_u" = .singleton '_' ++ .singleton 'u' by rfl,
        String.append_assoc, String.append_assoc, String.append_right_inj]
      cases u with
      | succ u => simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc]
      | zero => ?_
      simp only [Nat.mul_zero, String.pushn_zero, String.empty_append, Nat.zero_add]
      intro ht
      rw [← ht] at hp
      suffices demangleAux s
            (s.posBetween (pre.push 'u' ++ encodeHex 4 pc.val.toNat)
              (String.Internal.mangle pt
                ++ mangleSuffix (b || tailUnderscore (String.singleton pc ++ pt)) nm)
              (by rw [hp.eq_append]; simp [← String.append_assoc]))
            res (acc.push (Char.ofNat (pc.val.toNat % 65536))) 0
          = res.str (acc ++ (String.singleton pc ++ pt)) +-+! nm by
        as_aux_lemma =>
          rw [demangleAux]
          simp [hp.eq_endPos_iff, hp.get_eq]
          split <;> simp_all [parseLowerHex_encodeHex hp.next]
      have : (String.Internal.mangle pt).toList.length
            + (mangleSuffix (b || tailUnderscore (String.singleton pc ++ pt)) nm).toList.length
          < t.toList.length := by
        simp +arith [← ht]
      conv => enter [1, 4]; rw [Nat.mod_eq_of_lt ‹_›, ← Char.toNat, Char.ofNat_toNat]
      rw [demangleAux_thm (String.splits_posBetween ..) pt nm
          (b || tailUnderscore (String.singleton pc ++ pt)),
        String.push_append]
      simp
    · rw [pushHex_eq_encodeHex (by decide), show "_U" = .singleton '_' ++ .singleton 'U' by rfl,
        String.append_assoc, String.append_assoc, String.append_right_inj]
      cases u with
      | succ u => simp [Nat.mul_add, String.pushn_empty_succ, String.append_assoc]
      | zero => ?_
      simp only [Nat.mul_zero, String.pushn_zero, String.empty_append, Nat.zero_add]
      intro ht
      rw [← ht] at hp
      suffices demangleAux s
            (s.posBetween (pre.push 'U' ++ encodeHex 8 pc.val.toNat)
              (String.Internal.mangle pt
                ++ mangleSuffix (b || tailUnderscore (String.singleton pc ++ pt)) nm)
              (by rw [hp.eq_append]; simp [← String.append_assoc]))
            res (acc.push (Char.ofNat pc.val.toNat)) 0
          = res.str (acc ++ (String.singleton pc ++ pt)) +-+! nm by
        as_aux_lemma =>
          rw [demangleAux]
          simp [hp.eq_endPos_iff, hp.get_eq]
          split
          · rename_i h
            simp only [parseLowerHex_encodeHex hp.next, ↓ Char.isValue, String.append_singleton,
                Nat.reducePow, Nat.zero_mul, UInt32.toNat_mod_size, Nat.zero_add, Option.some.injEq,
                Prod.mk.injEq]
              at h
            simpa [← h.1, ← h.2] using this
          · simp_all [parseLowerHex_encodeHex hp.next]
      have : (String.Internal.mangle pt).toList.length
            + (mangleSuffix (b || tailUnderscore (String.singleton pc ++ pt)) nm).toList.length
          < t.toList.length := by
        simp +arith [← ht]
      conv => enter [1, 4]; rw [← Char.toNat, Char.ofNat_toNat]
      rw [demangleAux_thm (String.splits_posBetween ..) pt nm
          (b || tailUnderscore (String.singleton pc ++ pt)),
        String.push_append]
      simp
termination_by 2 * t.toList.length + ucount

theorem decodeNum_thm
    {s : String} {p : s.Pos} (hp : p.Splits pre t)
    (h : t = digitsToString l ++ ("_" ++ mangleSuffix false nm))
    : demangleAux.decodeNum s p res acc = num res (digitsToNat l acc) +-+! nm := by
  subst h
  rcases hl_eq : l with _ | ⟨c, l⟩
  · rw [hl_eq, digitsToString, String.empty_append, show "_" = .singleton '_' by rfl] at hp
    rw [digitsToNat]
    suffices
        (if h : nm = anonymous then
           res.num acc
         else
           demangleAux.nameStart s
             ((p.next hp.ne_endPos_of_singleton).next (by simpa [hp.next.eq_endPos_iff]))
             (res.num acc))
          = res.num acc +-+! nm by
      as_aux_lemma =>
        rw [demangleAux.decodeNum]
        simpa [hp.eq_endPos_iff, hp.get_eq, hp.next.eq_endPos_iff]
    split
    · simp [*]
    · obtain ⟨t, ht⟩ := exists_mangleSuffix_eq_append (b := false) ‹_›
      simp only [ht, show "_" = .singleton '_' by rfl] at hp
      rw [nameStart_thm hp.next.next ht]
  · rw [hl_eq, digitsToString, String.append_assoc] at hp
    suffices demangleAux.decodeNum s (p.next hp.ne_endPos_of_singleton) res (acc * 10 + ↑c)
        = res.num (digitsToNat l (acc * 10 + ↑c)) +-+! nm by
      as_aux_lemma => rw [demangleAux.decodeNum]; simpa [hp.eq_endPos_iff, hp.get_eq]
    rw [decodeNum_thm hp.next rfl]
termination_by 2 * t.toList.length
decreasing_by
  · rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    rw [ht] at h
    subst h
    simp +arith
  · rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    clear a1 a2 a4 a5 a6 a7 a8 a9 a10 a11 a12
    subst hl_eq h
    simp [digitsToString]

theorem nameStart_thm
    {s : String} {p : s.Pos} (hp : p.Splits pre t) (h : mangleSuffix b nm = "_" ++ t)
    : demangleAux.nameStart s p res = res +-+! nm := by
  revert h
  fun_cases mangleSuffix
  · simp
  split
  · intro ht
    rw [show "_00" = "_" ++ (.singleton '0' ++ .singleton '0') from rfl, @String.append_assoc "_",
        @String.append_assoc "_", String.append_right_inj, String.append_assoc, String.append_assoc]
      at ht
    subst ht
    rename_i n' s' m hm
    suffices Lean.Name.demangleAux s
          ((p.next hp.ne_endPos_of_singleton).next hp.next.ne_endPos_of_singleton) res "" 0
        = res.str s' +-+! n' by
      as_aux_lemma =>
        simpa [demangleAux.nameStart, hp.eq_endPos_iff, hp.get_eq, hp.next.get_eq,
          hp.next.eq_endPos_iff]
    rw [demangleAux_thm hp.next.next s' n' false rfl, String.empty_append]
  · intro ht
    rw [String.append_assoc, String.append_right_inj] at ht
    rename_i h
    simp only [not_or, Bool.not_eq_true] at h
    rw [extendRev, demangleAux_nameStart_normal_str hp ht.symm h.2]
    intros
    rw [demangleAux_thm ‹_› _ _ false]
    assumption
  · intro ht
    rw [String.append_assoc, String.append_assoc, String.append_right_inj] at ht
    subst ht
    rename_i n i
    generalize hr : i.repr = r
    obtain ⟨l, lds, lstr, lnum⟩ := Nat.exists_repr_eq i
    rw [← lstr] at hr hp
    rw [← lnum]
    obtain ⟨d, ds, rfl⟩ := List.ne_nil_iff_exists_cons.mp lds.1
    rw [digitsToString, String.append_assoc] at hp
    rw [demangleAux.nameStart]
    rw [dite_eq_right hp.ne_endPos_of_singleton, ite_eq_left (by simp [hp.get_eq])]
    rw [dite_eq_right]
    · simp only [extendRev]
      simp only [hp.get_eq, val_adigit, UInt32.add_sub_cancel, UInt32.toNat_ofNatLT]
      rw [decodeNum_thm hp.next rfl, digitsToNat, Nat.zero_mul, Nat.zero_add]
    · suffices d = 0
          → ¬ (p.next hp.ne_endPos_of_singleton).get (by simp [hp.next.eq_endPos_iff]) = '0' by
        simpa [hp.get_eq, hp.next.eq_endPos_iff]
      rintro rfl
      simp only [IsDigits, Fin.isValue, ne_eq, reduceCtorEq, not_false_eq_true, List.head?_cons,
          List.cons.injEq, true_and, forall_const]
        at lds
      subst lds
      simp only [digitsToString, show "_" = .singleton '_' by rfl] at hp
      simp [hp.next.get_eq]
termination_by 2 * t.toList.length
decreasing_by
  · rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 _ _
    clear a1 a2 a3 a4 a5 a6 a7 a8 a9
    rw [show "_00" = "_" ++ "00" by rfl, String.append_assoc, String.append_assoc,
        String.append_right_inj]
      at ht
    simp +arith [← ht]
  · assumption
  · rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 _ _ _ _ _ a15 _ _ a18
    simp only [String.append_assoc, String.append_right_inj, ← a15] at ht
    simp [← ht, a18, digitsToString]

end

def extendDisamb (b : Bool) (n : Name) : Bool :=
  match n with
  | .anonymous => b
  | .str n s => extendDisamb (tailUnderscore s) n
  | .num n _ => extendDisamb false n

@[simp]
theorem mangleSuffix_extend (b : Bool) (n n' : Name)
    : mangleSuffix b (n +-+ n') = mangleSuffix b n' ++ mangleSuffix (extendDisamb b n') n := by
  induction n' generalizing b with
  | anonymous => rfl
  | str pre s ih => simp only [extend, mangleSuffix, ih, String.append_assoc, extendDisamb]
  | num pre n ih => simp only [extend, mangleSuffix, ih, String.append_assoc, extendDisamb]

theorem needDisambiguation_def
    : needDisambiguation prev next
      ↔ extendDisamb false (anonymous +-+! prev) ∨ checkDisambiguation next next.startPos := by
  cases prev
  · rw [needDisambiguation]
    · simp [extendDisamb]
    · simp
  · rw [needDisambiguation, ← tailUnderscore]
    simp only [Bool.or_eq_true, extendRev]
    apply or_congr_left
    rw [extendRev_eq_extend]
    rename_i pre _
    generalize false = b
    generalize anonymous +-+! pre = pre
    symm
    induction pre generalizing b <;> simp_all [extendDisamb, -Bool.forall_bool]
  · rw [needDisambiguation]
    · simp only [Bool.false_or, extendRev, iff_or_self]
      intro h
      exfalso
      revert h
      rw [imp_false]
      rw [extendRev_eq_extend]
      rename_i pre _
      generalize false = b
      generalize anonymous +-+! pre = pre
      induction pre generalizing b <;> simp_all [extendDisamb, -Bool.forall_bool]
    · simp

theorem mangleSuffix_eq_mangleAux (n : Name) (hn : n ≠ anonymous)
    : mangleSuffix false (anonymous +-+! n) = "_" ++ n.mangleAux := by
  induction n with
  | anonymous => contradiction
  | str pre s ih =>
    by_cases hpre : pre = anonymous
    · rw [hpre, mangleAux]
      simp only [extendRev, mangleSuffix, Bool.false_eq_true, false_or, String.append_empty]
      split
      · rw [← String.append_assoc]; rfl
      · rfl
    · simp only [extendRev, mangleAux]
      rw [extendRev_eq_extend, mangleSuffix_extend]
      simp [mangleSuffix, needDisambiguation_def, ih hpre, String.append_assoc]
  | num pre i ih =>
    by_cases hpre : pre = anonymous
    · simp [hpre, mangleAux, mangleSuffix, String.append_assoc]
    · simp only [extendRev]
      rw [extendRev_eq_extend]
      simp [ih hpre, mangleAux, mangleSuffix, String.append_assoc]

def countPrefixUnderscores (s : String) : Nat := go s.startPos
where
  go (p : s.Pos) : Nat :=
    if h : p = s.endPos then
      0
    else if p.get h = '_' then
      go (p.next h) + 1
    else
      0
  termination_by p

theorem Nat.add_eq_iff_eq_sub_and_le (a b c : Nat) : a + b = c ↔ b ≤ c ∧ a = c - b := by lia

theorem countPrefixUnderscores.go_eq_iff {str s t : String} {p : str.Pos} (h : p.Splits s t)
    : go str p = n ↔ ∃ s', t = "".pushn '_' n ++ s' ∧ ∀ x, s' ≠ "_" ++ x := by
  fun_induction go generalizing s t n with
  | case1 =>
    constructor
    · rintro rfl
      exists ""
      simp_all
    · rintro ⟨s', ht, hs'⟩
      simp_all
  | case2 p hp hp' ih =>
    obtain rfl | ⟨c, t, rfl⟩ := String.singleton_append_cases t
    · replace h := h.eq_endPos
      simp_all
    rw [h.get_eq] at hp'
    subst hp'
    rw [Nat.add_eq_iff_eq_sub_and_le, ih h.next]
    constructor
    · intro ⟨h₁, s', ht, hs'⟩
      let n + 1 := n
      exists s'
      simp_all [String.pushn_empty_succ, String.append_assoc]
    · rintro ⟨s', ht, hs'⟩
      rcases n with _ | n
      · simp only [String.pushn_zero, String.empty_append] at ht
        subst ht
        simp [String.reduceSingleton] at hs'
      constructor
      · simp
      · exists s'
        simp_all [String.pushn_empty_succ, String.append_assoc]
  | case3 p hp hp' =>
    obtain rfl | ⟨c, t, rfl⟩ := String.singleton_append_cases t
    · replace h := h.eq_endPos
      simp_all
    rw [h.get_eq] at hp'
    constructor
    · rintro rfl
      simp [show "_" = .singleton '_' from rfl, hp']
    · intro ⟨s', ht, hs'⟩
      rcases n with _ | n
      · rfl
      · simp_all [String.pushn_empty_succ, String.append_assoc]

theorem countPrefixUnderscores_eq_iff {str : String} {n : Nat}
    : countPrefixUnderscores str = n ↔ ∃ s', str = "".pushn '_' n ++ s' ∧ ∀ x, s' ≠ "_" ++ x := by
  rw [countPrefixUnderscores, countPrefixUnderscores.go_eq_iff str.splits_startPos]

theorem countPrefixUnderscores_u_append (str : String)
    : countPrefixUnderscores ("_" ++ str) = countPrefixUnderscores str + 1 := by
  generalize hn : countPrefixUnderscores ("_" ++ str) = n
  rw [countPrefixUnderscores_eq_iff] at hn
  obtain ⟨s', hstr, hs'⟩ := hn
  rcases n with _ | n
  · simp_all [(hs' _).symm]
  · congr
    rw [eq_comm, countPrefixUnderscores_eq_iff]
    exists s'
    simp_all [String.pushn_empty_succ, String.append_assoc, String.reduceSingleton]

theorem countPrefixUnderscores_mangleSuffix {nm : Name} (h : nm ≠ .anonymous) (b : Bool)
    : countPrefixUnderscores (nm.mangleSuffix b) % 2 = 1 := by
  false_or_by_contra
  rename_i h'
  rw [← ne_eq, Nat.mod_two_ne_one, ← Nat.dvd_iff_mod_eq_zero] at h'
  obtain ⟨n, hn⟩ := h'
  rw [countPrefixUnderscores_eq_iff] at hn
  obtain ⟨s', hnm, hs'⟩ := hn
  obtain rfl | ⟨c, t, rfl⟩ := s'.singleton_append_cases
  · rw [String.append_empty, ← String.empty_append (s := mangleSuffix _ _)] at hnm
    conv at hnm => lhs; rw [← String.Internal.mangle_empty]
    replace hnm := of_mangle_append_mangleSuffix_eq_pushn hnm
    simp_all
  · simp only [show "_" = String.singleton '_' from rfl, ne_eq, String.singleton_append_inj,
        not_and, forall_apply_eq_imp_iff, imp_false]
      at hs'
    exact absurd hnm (mangleSuffix_ne_append hs')

/-! # Main theorems -/

/-- Name mangling has an explicit left inverse -/
@[simp]
theorem demangle_mangleAux (n : Name) : demangle n.mangleAux = n := by
  by_cases hn : n = anonymous
  · rw [hn]
    simp [demangle, demangleAux.nameStart]
  · rw [demangle, nameStart_thm n.mangleAux.splits_startPos (mangleSuffix_eq_mangleAux n hn)]
    simp [extendRev_extendRev]

/-- Name mangling is injective -/
@[simp]
theorem mangle_inj {n n' : Name} {pre : String} : n.mangle pre = n'.mangle pre ↔ n = n' := by
  simp only [mangle, String.append_right_inj]
  constructor
  · intro h
    simpa using congrArg demangle h
  · exact congrArg mangleAux

/-- Every mangled name has an even amount of preceding underscores -/
theorem countPrefixUnderscores_mangleAux (nm : Name) : 2 ∣ countPrefixUnderscores nm.mangleAux := by
  by_cases h : nm = .anonymous
  · simp [h, countPrefixUnderscores, countPrefixUnderscores.go]
  · have hne : anonymous +-+! nm ≠ anonymous := by simpa using h
    have hcount := countPrefixUnderscores_mangleSuffix hne false
    rw [mangleSuffix_eq_mangleAux nm h, countPrefixUnderscores_u_append] at hcount
    lia
