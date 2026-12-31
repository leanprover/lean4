/-!
`decide +kernel` on `Bool × Bool × BitVec 4 × BitVec 5` (2048 cases), derived `BEq` on an enumeration.

From ProofLib/Arm64/V4/Arm64RawSimd.lean, `simdImmShift_valid_dit`.
-/

set_option autoImplicit false

inductive OpTiming where
  | ditSafe
  | nonDit
  | varTime
  deriving DecidableEq, Repr, Inhabited, BEq

def simdImmShiftValid (q op : Bool) (immh : BitVec 4) (opc : BitVec 5) : Bool :=
  if immh == 0#4 then false
  else if !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q) then true
  else if opc == 0b10100#5 && !immh.getLsbD 3 then true
  else if (opc == 0b00000#5 || opc == 0b00010#5 ||
           opc == 0b00100#5 || opc == 0b00110#5) && !(immh.getLsbD 3 && !q) then true
  else if op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q) then true
  else if !op && (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3 then true
  else false

def simdImmShiftOpTiming (q op : Bool) (immh : BitVec 4) (opc : BitVec 5) : OpTiming :=
  if immh == 0#4 then
    -- `o2 = 0` and `cmode ∈ 0000..1110`: MOVI/MVNI/ORR/BIC. `cmode = 1111` (FMOV #imm8) and
    -- `o2 = 1` (FP16 FMOV / unallocated) fail closed to `.varTime`.
    if !opc.getLsbD 0 && opc.extractLsb' 1 4 != 0b1111#4 then .ditSafe else .varTime
  else if !(immh.getLsbD 3 && !q) &&
          (opc == 0b00000#5 || opc == 0b00010#5 ||                   -- SSHR/USHR, SSRA/USRA
           opc == 0b00100#5 || opc == 0b00110#5 ||                   -- SRSHR/URSHR, SRSRA/URSRA
           (op && opc == 0b01000#5) || opc == 0b01010#5)             -- SRI, SHL/SLI
    then .ditSafe
  else if !immh.getLsbD 3 &&
          ((!op && (opc == 0b10000#5 || opc == 0b10001#5)) ||        -- SHRN/RSHRN
           opc == 0b10100#5)                                         -- SSHLL/USHLL
    then .ditSafe
  else if !(immh.getLsbD 3 && !q) &&
          ((op && opc == 0b01100#5) || opc == 0b01110#5)             -- SQSHLU, SQSHL/UQSHL
    then .nonDit
  else if !immh.getLsbD 3 &&
          ((op && (opc == 0b10000#5 || opc == 0b10001#5)) ||         -- SQSHRUN/SQRSHRUN
           opc == 0b10010#5 || opc == 0b10011#5)                     -- SQSHRN/SQRSHRN/UQSHRN/UQRSHRN
    then .nonDit
  else .varTime

theorem simd_imm_shift (q op : Bool) (immh : BitVec 4) (opc : BitVec 5)
    (hv : simdImmShiftValid q op immh opc = true) :
    (simdImmShiftOpTiming q op immh opc == .ditSafe) = true := by
  revert q op immh opc; decide +kernel
