/-! Regression test for #17244. Simplifying all 25 lanes needs `simp` to select the
matching `bC` equations on closed arithmetic within the default heartbeat limit. -/

abbrev State := Vector UInt64 25

def laneAt (S : State) (j : Nat) : UInt64 := S.toArray.getD j 0

def rolC (a : UInt64) (n : Nat) : UInt64 := (a <<< n.toUInt64) ^^^ (a >>> (64 - n).toUInt64)

def roundC (rc : UInt64) (S : State) : State :=
  let Aba := S[0]
  let Abe := S[1]
  let Abi := S[2]
  let Abo := S[3]
  let Abu := S[4]
  let Aga := S[5]
  let Age := S[6]
  let Agi := S[7]
  let Ago := S[8]
  let Agu := S[9]
  let Aka := S[10]
  let Ake := S[11]
  let Aki := S[12]
  let Ako := S[13]
  let Aku := S[14]
  let Ama := S[15]
  let Ame := S[16]
  let Ami := S[17]
  let Amo := S[18]
  let Amu := S[19]
  let Asa := S[20]
  let Ase := S[21]
  let Asi := S[22]
  let Aso := S[23]
  let Asu := S[24]
  let BCa := Aba ^^^ Aga ^^^ Aka ^^^ Ama ^^^ Asa
  let BCe := Abe ^^^ Age ^^^ Ake ^^^ Ame ^^^ Ase
  let BCi := Abi ^^^ Agi ^^^ Aki ^^^ Ami ^^^ Asi
  let BCo := Abo ^^^ Ago ^^^ Ako ^^^ Amo ^^^ Aso
  let BCu := Abu ^^^ Agu ^^^ Aku ^^^ Amu ^^^ Asu
  let Da := BCu ^^^ rolC BCe 1
  let De := BCa ^^^ rolC BCi 1
  let Di := BCe ^^^ rolC BCo 1
  let Do := BCi ^^^ rolC BCu 1
  let Du := BCo ^^^ rolC BCa 1
  let Aba := Aba ^^^ Da
  let BCa := Aba
  let Age := Age ^^^ De
  let BCe := rolC Age 44
  let Aki := Aki ^^^ Di
  let BCi := rolC Aki 43
  let Amo := Amo ^^^ Do
  let BCo := rolC Amo 21
  let Asu := Asu ^^^ Du
  let BCu := rolC Asu 14
  let Eba := BCa ^^^ (~~~BCe &&& BCi)
  let Eba := Eba ^^^ rc
  let Ebe := BCe ^^^ (~~~BCi &&& BCo)
  let Ebi := BCi ^^^ (~~~BCo &&& BCu)
  let Ebo := BCo ^^^ (~~~BCu &&& BCa)
  let Ebu := BCu ^^^ (~~~BCa &&& BCe)
  let Abo := Abo ^^^ Do
  let BCa := rolC Abo 28
  let Agu := Agu ^^^ Du
  let BCe := rolC Agu 20
  let Aka := Aka ^^^ Da
  let BCi := rolC Aka 3
  let Ame := Ame ^^^ De
  let BCo := rolC Ame 45
  let Asi := Asi ^^^ Di
  let BCu := rolC Asi 61
  let Ega := BCa ^^^ (~~~BCe &&& BCi)
  let Ege := BCe ^^^ (~~~BCi &&& BCo)
  let Egi := BCi ^^^ (~~~BCo &&& BCu)
  let Ego := BCo ^^^ (~~~BCu &&& BCa)
  let Egu := BCu ^^^ (~~~BCa &&& BCe)
  let Abe := Abe ^^^ De
  let BCa := rolC Abe 1
  let Agi := Agi ^^^ Di
  let BCe := rolC Agi 6
  let Ako := Ako ^^^ Do
  let BCi := rolC Ako 25
  let Amu := Amu ^^^ Du
  let BCo := rolC Amu 8
  let Asa := Asa ^^^ Da
  let BCu := rolC Asa 18
  let Eka := BCa ^^^ (~~~BCe &&& BCi)
  let Eke := BCe ^^^ (~~~BCi &&& BCo)
  let Eki := BCi ^^^ (~~~BCo &&& BCu)
  let Eko := BCo ^^^ (~~~BCu &&& BCa)
  let Eku := BCu ^^^ (~~~BCa &&& BCe)
  let Abu := Abu ^^^ Du
  let BCa := rolC Abu 27
  let Aga := Aga ^^^ Da
  let BCe := rolC Aga 36
  let Ake := Ake ^^^ De
  let BCi := rolC Ake 10
  let Ami := Ami ^^^ Di
  let BCo := rolC Ami 15
  let Aso := Aso ^^^ Do
  let BCu := rolC Aso 56
  let Ema := BCa ^^^ (~~~BCe &&& BCi)
  let Eme := BCe ^^^ (~~~BCi &&& BCo)
  let Emi := BCi ^^^ (~~~BCo &&& BCu)
  let Emo := BCo ^^^ (~~~BCu &&& BCa)
  let Emu := BCu ^^^ (~~~BCa &&& BCe)
  let Abi := Abi ^^^ Di
  let BCa := rolC Abi 62
  let Ago := Ago ^^^ Do
  let BCe := rolC Ago 55
  let Aku := Aku ^^^ Du
  let BCi := rolC Aku 39
  let Ama := Ama ^^^ Da
  let BCo := rolC Ama 41
  let Ase := Ase ^^^ De
  let BCu := rolC Ase 2
  let Esa := BCa ^^^ (~~~BCe &&& BCi)
  let Ese := BCe ^^^ (~~~BCi &&& BCo)
  let Esi := BCi ^^^ (~~~BCo &&& BCu)
  let Eso := BCo ^^^ (~~~BCu &&& BCa)
  let Esu := BCu ^^^ (~~~BCa &&& BCe)
  #v[Eba, Ebe, Ebi, Ebo, Ebu, Ega, Ege, Egi, Ego, Egu, Eka, Eke, Eki, Eko, Eku, Ema, Eme, Emi, Emo,
    Emu, Esa, Ese, Esi, Eso, Esu]

theorem laneAt_of_lt' (S : State) (j : Nat) (h : j < 25) : laneAt S j = S[j] := by
  simp [laneAt, Array.getD_eq_getD_getElem?, h]

/-! ## One round, lane by lane -/

/-- The xor of column `x` of the lanes `a` (θ's `C[x]`, the C's `BCa` … `BCu`), as the
C computes it: `Aba ^ Aga ^ Aka ^ Ama ^ Asa`. -/
def bcC (a : Nat → UInt64) (x : Nat) : UInt64 :=
  a x ^^^ a (x + 5) ^^^ a (x + 10) ^^^ a (x + 15) ^^^ a (x + 20)

/-- θ's `D[x]` as the C computes it: `Da = BCu ^ ROL(BCe, 1)`. -/
def dC (a : Nat → UInt64) (x : Nat) : UInt64 :=
  bcC a ((x + 4) % 5) ^^^ rolC (bcC a ((x + 1) % 5)) 1

/-- Lane `j` after θ: `Aba ^= Da`. -/
def adC (a : Nat → UInt64) (j : Nat) : UInt64 := a j ^^^ dC a (j % 5)

/-- ρ and π as the C computes them: position `x` of plane `y` (`BCa` … `BCu` before the
plane's χ) is the lane `piSrc y x` after θ, rotated by its offset (`BCe = ROL(Age, 44)`;
`BCa = Aba` in plane 0). -/
def bC (a : Nat → UInt64) : Nat → Nat → UInt64
  | 0, 0 => adC a 0
  | 0, 1 => rolC (adC a 6) 44
  | 0, 2 => rolC (adC a 12) 43
  | 0, 3 => rolC (adC a 18) 21
  | 0, 4 => rolC (adC a 24) 14
  | 1, 0 => rolC (adC a 3) 28
  | 1, 1 => rolC (adC a 9) 20
  | 1, 2 => rolC (adC a 10) 3
  | 1, 3 => rolC (adC a 16) 45
  | 1, 4 => rolC (adC a 22) 61
  | 2, 0 => rolC (adC a 1) 1
  | 2, 1 => rolC (adC a 7) 6
  | 2, 2 => rolC (adC a 13) 25
  | 2, 3 => rolC (adC a 19) 8
  | 2, 4 => rolC (adC a 20) 18
  | 3, 0 => rolC (adC a 4) 27
  | 3, 1 => rolC (adC a 5) 36
  | 3, 2 => rolC (adC a 11) 10
  | 3, 3 => rolC (adC a 17) 15
  | 3, 4 => rolC (adC a 23) 56
  | 4, 0 => rolC (adC a 2) 62
  | 4, 1 => rolC (adC a 8) 55
  | 4, 2 => rolC (adC a 14) 39
  | 4, 3 => rolC (adC a 15) 41
  | 4, 4 => rolC (adC a 21) 2
  | _, _ => 0

/-- χ: `Ebe = BCe ^ ((~BCi) & BCo)`. -/
def chiC (a : Nat → UInt64) (y x : Nat) : UInt64 :=
  bC a y x ^^^ (~~~bC a y ((x + 1) % 5) &&& bC a y ((x + 2) % 5))

/-- **One round as the C computes it, lane by lane** (`roundC` over lane functions): χ, and ι
at lane 0 (`Eba ^= RC[round]`); `0` past the 25 lanes, as `laneAt`. -/
def roundLane (rc : UInt64) (a : Nat → UInt64) (j : Nat) : UInt64 :=
  if j = 0 then chiC a 0 0 ^^^ rc else if j < 25 then chiC a (j / 5) (j % 5) else 0

/-- **`roundC` lane by lane**: lane `j` of one round of the C is `roundLane`'s, read off the lanes
of the state it starts from. -/
theorem laneAt_roundC (rc : UInt64) (S : State) :
    laneAt (roundC rc S) = roundLane rc (laneAt S) := by
  funext j
  by_cases hj : j < 25
  · rw [laneAt_of_lt' _ j hj]
    match j, hj with
    | 0, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 1, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 2, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 3, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 4, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 5, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 6, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 7, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 8, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 9, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 10, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 11, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 12, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 13, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 14, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 15, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 16, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 17, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 18, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 19, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 20, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 21, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 22, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 23, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | 24, _ => simp (disch := decide) only [roundLane, chiC, bC, adC, dC, bcC, laneAt_of_lt']; rfl
    | n + 25, h => exact absurd h (by lia)
  · have h1 : laneAt (roundC rc S) j = 0 := by
      simp [laneAt, Array.getD_eq_getD_getElem?, hj]
    rw [h1]
    simp [roundLane, hj, show j ≠ 0 by lia]
