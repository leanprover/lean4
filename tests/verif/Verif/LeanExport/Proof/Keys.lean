module

import all Verif.LeanExport.Proof.KeyTable
import all Verif.LeanExport.Proof.Scalars
public import Verif.LeanExport.Proof.Kit
import all Verif.LeanExport.Proof.Kit
import all Verif.LeanExport.Proof.JsonParseCorrect
public import Verif.LeanExport.Proof.JsonParse
import all Verif.LeanExport.Proof.JsonParse

/-!
# The member step: a key, a colon, a value position

Every slot loop of the scanner, at a key's opening quote at `i`, finds
the key's closing quote (`keyEnd`), classifies the key
(`keyOfMember`) and skips the colon (`valueAt`).  Against the JSON
reading of the line at `i + 1`: the key is the string the parser reads
(`parseStringRest`), its class is `Key.ofString` of that string (a key
the scanner classifies in place is plain ASCII, so its bytes are its
text), and the value starts where the parser looks for it.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-- The key scan is the string scan: it hands over to `strClose` at the
first backslash, and before it both take the same steps. -/
theorem keyEnd_eq_strClose (b : ByteArray) (j : USize) : keyEnd b j = strClose b j := by
  fun_induction keyEnd b j with
  | case1 j h c hc =>
    rw [strClose]; simp only [h, ↓reduceDIte]; simp only [c] at hc ⊢; simp [hc]
  | case2 j h c hc hb => rfl
  | case3 j h c hc hb hlt =>
    rw [strClose]; simp only [h, ↓reduceDIte]; simp only [c] at hc hb hlt ⊢; simp [hc, hb, hlt]
  | case4 j h c hc hb hlt ih =>
    rw [ih, strClose.eq_def (j := j)]; simp only [h, ↓reduceDIte]; simp only [c] at hc hb hlt ⊢
    simp [hc, hb, hlt]
  | case5 j h =>
    rw [strClose]; simp only [h, ↓reduceDIte]

/-- A key that closes: where its closing quote stands. -/
theorem keyEnd_of_strBody {b : ByteArray} {j : USize} {body rest : List UInt8}
    (hb : Json.strBody (tailAt b j) = some (body, rest)) :
    tailAt b j = body ++ 34 :: rest ∧ (keyEnd b j).toNat = j.toNat + body.length ∧
      j.toNat + body.length < b.usize.toNat := by
  have happ := (Json.strBody_sound hb).1
  have hlen := congrArg List.length happ
  simp only [length_tailAt, List.length_append, List.length_cons] at hlen
  have hbl := USize.toNat_lt_size b.usize
  have hlt : j.toNat + body.length < b.usize.toNat := by omega
  refine ⟨happ, ?_, hlt⟩
  rw [keyEnd_eq_strClose, strClose_eq, hb]
  exact toNat_toUSize (by omega)

theorem keyEnd_zero {b : ByteArray} {i : USize} (hi : i < b.usize)
    (h : keyEnd b (i + 1) = 0) :
    Json.parseStringRest (lineRest b (i + 1)) = none := by
  have hstep := usizeStep b i hi
  cases hb : Json.strBody (tailAt b (i + 1)) with
  | none =>
    have : Json.strBody (lineRest b (i + 1)) = none := by
      show Json.strBody ((tailAt b (i + 1)).takeWhile (· != 10)) = none
      rw [strBody_takeWhile, hb]; rfl
    simp [Json.parseStringRest, this]
  | some p =>
    obtain ⟨body, rest⟩ := p
    obtain ⟨-, hke, -⟩ := keyEnd_of_strBody hb
    have h00 : (0 : USize).toNat = 0 := by simp
    rw [h, h00, hstep] at hke
    omega

theorem member_key {b : ByteArray} {i ke : USize} (hke : keyEnd b (i + 1) = ke) (h0 : ke ≠ 0) :
    ∃ body, Json.strBody (lineRest b (i + 1)) = some (body, lineRest b (ke + 1)) ∧
      keyOfMember b i ke = (match Json.unescape body with
        | some s => Key.ofString s
        | none => .kUnknown) ∧
      lineRest b (ke + 1) <:+ lineRest b (i + 1) ∧
      ke + 1 = posOf b (i + 1) (lineRest b (ke + 1)) ∧ (i + 1).toNat ≤ ke.toNat := by
  cases hb : Json.strBody (tailAt b (i + 1)) with
  | none =>
    exfalso; apply h0
    rw [← hke, keyEnd_eq_strClose, strClose_eq, hb]
  | some p =>
    obtain ⟨body, rest⟩ := p
    obtain ⟨happ, hkeN, hlt⟩ := keyEnd_of_strBody hb
    rw [hke] at hkeN
    have hbl := USize.toNat_lt_size b.usize
    have heLt : ke < b.usize := by rw [USize.lt_iff_toNat_lt]; omega
    have hestep := usizeStep b ke heLt
    have hTe : tailAt b (ke + 1) = rest := by
      rw [tailAt_add (j := i + 1) (m := body.length + 1) (by omega), happ]
      simp
    have hLe : lineRest b (ke + 1) = rest.takeWhile (· != 10) := by
      unfold lineRest; rw [hTe]
    have hLb : Json.strBody (lineRest b (i + 1)) = some (body, lineRest b (ke + 1)) := by
      show Json.strBody ((tailAt b (i + 1)).takeWhile (· != 10)) = _
      rw [strBody_takeWhile, hb, hLe]; rfl
    have happL := (Json.strBody_sound hLb).1
    have hsuf : lineRest b (ke + 1) <:+ lineRest b (i + 1) := by
      rw [happL]; exact (List.suffix_cons 34 _).trans (List.suffix_append body _)
    refine ⟨body, hLb, ?_, hsuf, ?_, by omega⟩
    · -- the classification
      have hle : (i + 1).toNat ≤ ke.toNat := by omega
      have hkl : (ke - (i + 1)).toNat = body.length := by
        rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hle)]; omega
      have hka := keyAt_eq (i := i) happ hkl
      unfold keyOfMember
      simp only [hka]
      by_cases hk : keyOf body = .kUnknown
      · simp only [hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have htake : (tailAt b (i + 1)).take (ke.toNat - (i + 1).toNat) = body := by
          rw [happ, show ke.toNat - (i + 1).toNat = body.length by omega, List.take_left]
        have hex : b.extract (i + 1).toNat ke.toNat = ⟨⟨body⟩⟩ := by
          rw [extract_eq b (i + 1) _ hle (by simp only [length_bytes]; omega), htake]
        rw [hex]
        have hsz : (⟨⟨body⟩⟩ : ByteArray).size < USize.size := by
          show body.length < USize.size
          omega
        have hu := unescapeGo_eq ⟨⟨body⟩⟩ 0 ""
        rw [tailAt_zero_of_size_lt hsz] at hu
        change _ = ("" ++ ·) <$> Json.unescape body at hu
        cases hg : unescapeGo ⟨⟨body⟩⟩ 0 "" with
        | error t =>
          rw [hg] at hu
          cases hj : Json.unescape body with
          | none => rfl
          | some s => rw [hj] at hu; simp [Except.toOption] at hu
        | ok s =>
          rw [hg] at hu
          cases hj : Json.unescape body with
          | none => rw [hj] at hu; simp [Except.toOption] at hu
          | some s' =>
            rw [hj] at hu
            simp [Except.toOption] at hu
            simp only [hu]
      · have hk' : (keyOf body != .kUnknown) = true := by simpa using hk
        simp only [hk', ↓reduceIte]
        obtain ⟨s, hs, hks⟩ := keyOf_sound hk
        rw [hs]; exact hks.symm
    · rw [posOf_eq_iff hsuf, happL, hestep, hkeN]
      simp; omega

theorem le_skipWs (b : ByteArray) (i : USize) : i.toNat ≤ (skipWs b i).toNat := by
  rw [skipWs_eq, toNat_posOf (skipWs_suffix b i)]; omega

theorem skipWs_pos (b : ByteArray) (i : USize) :
    skipWs b i = posOf b i (lineRest b (skipWs b i)) := by
  rw [lineRest_skipWs]; exact skipWs_eq b i

theorem valueAt_spec (b : ByteArray) (i ke : USize) (hi : i < b.usize)
    (_hke : (i + 1).toNat ≤ ke.toNat)
    (hk : ke + 1 = posOf b (i + 1) (lineRest b (ke + 1)))
    (hks : lineRest b (ke + 1) <:+ lineRest b (i + 1)) :
    (valueAt b i ke = i → ∀ r₂, Json.skipWs (lineRest b (ke + 1)) ≠ 0x3A :: r₂) ∧
    (valueAt b i ke ≠ i → ∃ r₂, Json.skipWs (lineRest b (ke + 1)) = 0x3A :: r₂ ∧
      Json.skipWs r₂ = lineRest b (valueAt b i ke) ∧
      lineRest b (valueAt b i ke) <:+ lineRest b (ke + 1) ∧
      valueAt b i ke = posOf b (ke + 1) (lineRest b (valueAt b i ke))) := by
  have hstep := usizeStep b i hi
  have hLp := lineRest_skipWs b (ke + 1)
  generalize hp : skipWs b (ke + 1) = p at hLp
  have hpv : valueAt b i ke = if byteAt b p == 58 then skipWs b (p + 1) else i := by
    simp only [valueAt, hp]
  by_cases h58 : byteAt b p = 58
  · have hLp1 : lineRest b p = 58 :: lineRest b (p + 1) := by
      rw [lineRest_of_byteAt (by rw [h58]; decide) (by rw [h58]; decide), h58]
    have hpl := lt_of_byteAt (b := b) (j := p) (by rw [h58]; decide)
    have hpstep := usizeStep b p hpl
    have hv : valueAt b i ke = skipWs b (p + 1) := by rw [hpv]; simp [h58]
    have hk1 : (i + 1).toNat ≤ (ke + 1).toNat := by
      rw [hk, toNat_posOf hks]; omega
    have hp1 : (ke + 1).toNat ≤ p.toNat := hp ▸ le_skipWs b (ke + 1)
    have hv1 := le_skipWs b (p + 1)
    have hvi : valueAt b i ke ≠ i := by
      intro hx; rw [hv] at hx
      have := congrArg USize.toNat hx
      omega
    have hsP : lineRest b p <:+ lineRest b (ke + 1) := by rw [hLp]; exact skipWs_suffix _ _
    have hs1 : lineRest b (p + 1) <:+ lineRest b p := by rw [hLp1]; exact List.suffix_cons _ _
    have hsV : lineRest b (skipWs b (p + 1)) <:+ lineRest b (p + 1) := by
      rw [lineRest_skipWs]; exact skipWs_suffix _ _
    refine ⟨fun hx => absurd hx hvi, fun _ => ⟨lineRest b (p + 1), by rw [← hLp, hLp1], ?_, ?_, ?_⟩⟩
    · rw [hv, lineRest_skipWs]
    · rw [hv]; exact hsV.trans (hs1.trans hsP)
    · have e1 : p + 1 = posOf b p (lineRest b (p + 1)) := by
        refine (posOf_eq_iff hs1).mpr ?_
        rw [hLp1, hpstep]; simp
      have e2 : p = posOf b (ke + 1) (lineRest b p) := by
        have := skipWs_pos b (ke + 1); rw [hp] at this; exact this
      rw [hv]
      calc skipWs b (p + 1)
          = posOf b (p + 1) (lineRest b (skipWs b (p + 1))) := skipWs_pos b (p + 1)
        _ = posOf b (posOf b p (lineRest b (p + 1))) (lineRest b (skipWs b (p + 1))) := by
            rw [← e1]
        _ = posOf b p (lineRest b (skipWs b (p + 1))) := posOf_shift hs1 hsV
        _ = posOf b (posOf b (ke + 1) (lineRest b p)) (lineRest b (skipWs b (p + 1))) := by
            rw [← e2]
        _ = posOf b (ke + 1) (lineRest b (skipWs b (p + 1))) := posOf_shift hsP (hsV.trans hs1)
  · have hv : valueAt b i ke = i := by rw [hpv]; simp [h58]
    refine ⟨fun _ r₂ hr => ?_, fun hne => absurd hv hne⟩
    rw [← hLp] at hr
    obtain ⟨_, hc, _⟩ := lineRest_cons hr
    exact h58 hc

end LeanExport.Scan
