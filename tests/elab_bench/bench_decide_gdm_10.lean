/-!
`decide` on `Fin 8 × BitVec 8`; a `match` on `Nat` followed by long `if ch == .. || ch == ..` chains.

From VerifiedLibraries/MuslRust/Proofs/PrintfEngine/Pure.lean, `muslStateTrans_lt8_of_le8`.
-/

set_option autoImplicit false

def muslStateTrans (ps : Nat) (ch : BitVec 8) : BitVec 8 :=
  match ps with
  | 0 =>
    if ch == 0x41#8 || ch == 0x45#8 || ch == 0x46#8 || ch == 0x47#8 ||
       ch == 0x61#8 || ch == 0x65#8 || ch == 0x66#8 || ch == 0x67#8 then 25#8
    else if ch == 0x43#8 || ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 11#8
    else if ch == 0x4c#8 then 5#8
    else if ch == 0x53#8 || ch == 0x6e#8 || ch == 0x73#8 then 9#8
    else if ch == 0x63#8 || ch == 0x64#8 || ch == 0x69#8 then 10#8
    else if ch == 0x68#8 then 3#8
    else if ch == 0x6a#8 then 7#8
    else if ch == 0x6c#8 then 1#8
    else if ch == 0x6d#8 then 27#8
    else if ch == 0x70#8 then 24#8
    else if ch == 0x74#8 || ch == 0x7a#8 then 6#8
    else 0#8
  | 1 =>
    if ch == 0x41#8 || ch == 0x45#8 || ch == 0x46#8 || ch == 0x47#8 ||
       ch == 0x61#8 || ch == 0x65#8 || ch == 0x66#8 || ch == 0x67#8 then 25#8
    else if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 14#8
    else if ch == 0x63#8 then 11#8
    else if ch == 0x64#8 || ch == 0x69#8 then 13#8
    else if ch == 0x6c#8 then 2#8
    else if ch == 0x6e#8 || ch == 0x73#8 then 9#8
    else 0#8
  | 2 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 12#8
    else if ch == 0x64#8 || ch == 0x69#8 then 19#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 3 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 16#8
    else if ch == 0x64#8 || ch == 0x69#8 then 15#8
    else if ch == 0x68#8 then 4#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 4 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 18#8
    else if ch == 0x64#8 || ch == 0x69#8 then 17#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 5 =>
    if ch == 0x41#8 || ch == 0x45#8 || ch == 0x46#8 || ch == 0x47#8 ||
       ch == 0x61#8 || ch == 0x65#8 || ch == 0x66#8 || ch == 0x67#8 then 26#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 6 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 20#8
    else if ch == 0x64#8 || ch == 0x69#8 then 23#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | 7 =>
    if ch == 0x58#8 || ch == 0x6f#8 || ch == 0x75#8 || ch == 0x78#8 then 22#8
    else if ch == 0x64#8 || ch == 0x69#8 then 21#8
    else if ch == 0x6e#8 then 9#8
    else 0#8
  | _ => 0#8

theorem musl_state_trans : ∀ (p : Fin 8) (c : BitVec 8),
    1#8 ≤ muslStateTrans p.val c → muslStateTrans p.val c ≤ 8#8 →
    (muslStateTrans p.val c).toNat < 8 := by
  decide
