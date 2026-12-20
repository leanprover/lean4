import Lean
/-!
The equations of a `match` on `String` literals prove that two literals are different by comparing
their UTF-8 encodings at a single position, with `String.Internal.ne_of_toByteArray_size_beq_false` or
`String.Internal.ne_of_toByteArray_getAsNat!_beq_false`, which the kernel checks in constant time (#16898). This
keeps generating the equations of a `match` with many literals cheap (#16313).
-/
open Lean Meta

/-- Returns the number of occurrences of the constant `declName` in `e`. -/
partial def numOccs (declName : Name) (e : Expr) : Nat :=
  match e with
  | .const n _ => if n == declName then 1 else 0
  | .app f a => numOccs declName f + numOccs declName a
  | .lam _ d b _ | .forallE _ d b _ => numOccs declName d + numOccs declName b
  | .letE _ t v b _ => numOccs declName t + numOccs declName v + numOccs declName b
  | .mdata _ b | .proj _ _ b => numOccs declName b
  | _ => 0

/-- Returns, for each congruence equation of `matcherName`, the number of disequality proofs. -/
def numNeProofs (matcherName : Name) : MetaM (Array Nat) := do
  (← Match.genMatchCongrEqns matcherName).mapM fun eqn => do
    let some (.thmInfo info) := (← getEnv).find? eqn | throwError "theorem expected: {eqn}"
    return numOccs ``String.Internal.ne_of_toByteArray_size_beq_false info.value +
      numOccs ``String.Internal.ne_of_toByteArray_getAsNat!_beq_false info.value

/-! A matcher with 32 literals. The equation of the literal `i` skips `i` tests. -/

def f : String → Nat
  | "lit_0" => 0 | "lit_1" => 1 | "lit_2" => 2 | "lit_3" => 3
  | "lit_4" => 4 | "lit_5" => 5 | "lit_6" => 6 | "lit_7" => 7
  | "lit_8" => 8 | "lit_9" => 9 | "lit_10" => 10 | "lit_11" => 11
  | "lit_12" => 12 | "lit_13" => 13 | "lit_14" => 14 | "lit_15" => 15
  | "lit_16" => 16 | "lit_17" => 17 | "lit_18" => 18 | "lit_19" => 19
  | "lit_20" => 20 | "lit_21" => 21 | "lit_22" => 22 | "lit_23" => 23
  | "lit_24" => 24 | "lit_25" => 25 | "lit_26" => 26 | "lit_27" => 27
  | "lit_28" => 28 | "lit_29" => 29 | "lit_30" => 30 | "lit_31" => 31
  | _ => 32

run_meta do
  let ns ← numNeProofs ``f.match_1
  for i in [0:32] do
    unless ns[i]! == i do throwError "unexpected proof for alternative {i}: {ns[i]!}"

example : f "lit_0" = 0 := by simp [f]
example : f "lit_17" = 17 := by simp [f]
example : f "lit_31" = 31 := by simp [f]
example : f "lit_32" = 32 := by simp [f]

/-!
Literals that are prefixes of each other, the empty string, the character with code `0`,
non-ASCII characters, and a long literal.
-/

def special : String → Nat
  | "" => 0 | "\x00" => 1 | "\x00\x00" => 2 | "a" => 3
  | "ab" => 4 | "abc" => 5 | "αβ" => 6 | "αγ" => 7
  | "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx" => 8
  | "s1" => 9 | "s2" => 10 | "s3" => 11 | "s4" => 12
  | "s5" => 13 | "s6" => 14 | "s7" => 15 | "s8" => 16
  | "s9" => 17 | "s10" => 18 | "s11" => 19 | "s12" => 20
  | "s13" => 21 | "s14" => 22 | "s15" => 23 | "s16" => 24
  | "s17" => 25 | "s18" => 26 | "s19" => 27 | "s20" => 28
  | "s21" => 29 | "s22" => 30 | "s23" => 31 | "s24" => 32
  | _ => 33

example : special "" = 0 := by simp [special]
example : special "\x00" = 1 := by simp [special]
example : special "\x00\x00" = 2 := by simp [special]
example : special "ab" = 4 := by simp [special]
example : special "abc" = 5 := by simp [special]
example : special "αβ" = 6 := by simp [special]
example : special "αγ" = 7 := by simp [special]
example : special "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx" = 8 := by simp [special]
example : special "s24" = 32 := by simp [special]
example : special "abcd" = 33 := by simp [special]
