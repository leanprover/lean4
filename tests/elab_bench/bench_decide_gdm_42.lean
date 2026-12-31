/-!
Extracted from the module LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs, theorem `checkZetaAll_true`.
The source uses `decide +kernel`.
Generated file: definitions are in explicit form, and proofs are replaced by the axiom `prf`.
-/

set_option autoImplicit false
set_option linter.all false
set_option warn.classDefReducibility false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

/-- Stands for the erased proofs. -/
axiom prf (p : Prop) : p

def AsmCore_word16OfBytesLE : (List.{0} (BitVec 8)) → Nat → BitVec 16 :=
  fun (xs0 : List.{0} (BitVec 8)) => fun (off1 : Nat) => @HAppend.hAppend.{0, 0, 0} (BitVec 8) (BitVec 8) (BitVec (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) 8 8)) (@BitVec.instHAppendHAddNat 8 8) (@List.getD.{0} (BitVec 8) xs0 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) off1 1) (BitVec.ofNat 8 0)) (@List.getD.{0} (BitVec 8) xs0 off1 (BitVec.ofNat 8 0))

structure AtomSep_ObjLink_AtomId : Type where
  mk ::
  f_unit : String
  f_idx : Nat

inductive AtomSep_ObjLink_DataKind : Type where
  | c_rodata : AtomSep_ObjLink_DataKind
  | c_dataRelRo : AtomSep_ObjLink_DataKind
  | c_writableData : AtomSep_ObjLink_DataKind
  | c_bss : AtomSep_ObjLink_DataKind

inductive Arm64_Obj_RelocKind : Type where
  | c_call26 : Arm64_Obj_RelocKind
  | c_jump26 : Arm64_Obj_RelocKind
  | c_adrpHi21 : Arm64_Obj_RelocKind
  | c_adrpHi21Nc : Arm64_Obj_RelocKind
  | c_addLo12 : Arm64_Obj_RelocKind
  | c_ldst8Lo12 : Arm64_Obj_RelocKind
  | c_ldst16Lo12 : Arm64_Obj_RelocKind
  | c_ldst32Lo12 : Arm64_Obj_RelocKind
  | c_ldst64Lo12 : Arm64_Obj_RelocKind
  | c_ldst128Lo12 : Arm64_Obj_RelocKind
  | c_condbr19 : Arm64_Obj_RelocKind
  | c_tstbr14 : Arm64_Obj_RelocKind
  | c_ldPrelLo19 : Arm64_Obj_RelocKind
  | c_adrPrelLo21 : Arm64_Obj_RelocKind
  | c_prel32 : Arm64_Obj_RelocKind
  | c_abs64 : Arm64_Obj_RelocKind
  | c_abs32 : Arm64_Obj_RelocKind
  | c_adrGotPage : Arm64_Obj_RelocKind
  | c_ld64GotLo12Nc : Arm64_Obj_RelocKind
  | c_tlsieAdrGottprelPage21 : Arm64_Obj_RelocKind
  | c_tlsieLd64GottprelLo12Nc : Arm64_Obj_RelocKind
  | c_tlsdescAdrPage21 : Arm64_Obj_RelocKind
  | c_tlsdescLd64Lo12 : Arm64_Obj_RelocKind
  | c_tlsdescAddLo12 : Arm64_Obj_RelocKind
  | c_tlsdescCall : Arm64_Obj_RelocKind
  | c_tlsleAddTprelHi12 : Arm64_Obj_RelocKind
  | c_tlsleAddTprelLo12 : Arm64_Obj_RelocKind
  | c_tlsleAddTprelLo12Nc : Arm64_Obj_RelocKind
  | c_tlsleLdst8TprelLo12Nc : Arm64_Obj_RelocKind
  | c_tlsleLdst16TprelLo12Nc : Arm64_Obj_RelocKind
  | c_tlsleLdst32TprelLo12Nc : Arm64_Obj_RelocKind
  | c_tlsleLdst64TprelLo12Nc : Arm64_Obj_RelocKind
  | c_tlsleLdst128TprelLo12Nc : Arm64_Obj_RelocKind
  | c_tlsleMovwTprelG1 : Arm64_Obj_RelocKind
  | c_tlsleMovwTprelG1Nc : Arm64_Obj_RelocKind
  | c_tlsleMovwTprelG0 : Arm64_Obj_RelocKind
  | c_tlsleMovwTprelG0Nc : Arm64_Obj_RelocKind

inductive AtomSep_ObjLink_TargetRef : Type where
  | c_atom : AtomSep_ObjLink_AtomId → Nat → AtomSep_ObjLink_TargetRef
  | c_sym : String → Bool → AtomSep_ObjLink_TargetRef

structure AtomSep_ObjLink_RelocSite : Type where
  mk ::
  f_offset : Nat
  f_kind : Arm64_Obj_RelocKind
  f_target : AtomSep_ObjLink_TargetRef
  f_addend : Int

structure AtomSep_ObjLink_ObjDataAtom : Type where
  mk ::
  f_id : AtomSep_ObjLink_AtomId
  f_debugName : String
  f_kind : AtomSep_ObjLink_DataKind
  f_align : Nat
  f_size : Nat
  f_bytes : List.{0} (BitVec 8)
  f_relocs : List.{0} AtomSep_ObjLink_RelocSite

def Generated_Crypto_lanon_20fd3809e27370e8d94213001821c248_0AtomId : AtomSep_ObjLink_AtomId :=
  AtomSep_ObjLink_AtomId.mk "libcrux_ml_kem" 288

def Generated_Crypto_lanon_20fd3809e27370e8d94213001821c248_0Atom : AtomSep_ObjLink_ObjDataAtom :=
  AtomSep_ObjLink_ObjDataAtom.mk Generated_Crypto_lanon_20fd3809e27370e8d94213001821c248_0AtomId ".rodata..Lanon.20fd3809e27370e8d94213001821c248.0" AtomSep_ObjLink_DataKind.c_rodata 2 256 (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 236) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 10) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 253) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 153) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 254) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 19) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 213) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 142) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 31) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 202) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 0) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 85) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 110) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 41) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 6) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 182) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 0) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 194) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 78) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 62) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 188) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 61) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 211) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 8) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 127) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 195) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 252) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 178) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 190) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 249) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 126) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 87) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 253) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 249) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 220) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 96) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 249) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 155) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 51) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 221) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 249) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 199) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 4) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 140) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 216) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 253) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 247) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 243) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 211) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 230) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 254) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 248) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 249) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 4) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 248) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 192) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 254) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 102) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 253) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 174) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 249) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 118) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 126) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 0) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 189) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 171) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 252) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 166) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 241) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 254) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 62) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 107) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 0) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 115) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 9) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 73) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 252) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 114) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 254) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 193) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 28) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 43) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 253) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 192) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 215) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 165) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 177) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 174) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 43) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 75) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 29) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 103) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 14) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 6) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 105) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 0) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 166) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 75) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 177) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 0) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 21) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 221) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 254) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 52) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 254) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 38) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 6) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 117) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 6) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 10) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 10) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 135) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 4) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 109) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 247) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 252) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 203) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 166) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 253) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 95) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 4) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 202) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 249) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 132) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 152) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 252) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 93) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 162) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 73) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 100) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 181) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 49) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 73) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 4) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 91) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 98) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 42) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 71) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 128) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 65) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 120) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 194) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 4) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 201) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 150) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 252) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 220) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 0) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 93) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 133) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 249) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 95) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 6) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 251) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 26) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 26) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 170) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 252) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 154) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 252) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 222) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 148) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 204) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 254) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 228) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 223) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 190) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 76) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 250) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 242) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 92) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 6) (@List.nil.{0} (BitVec 8)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@List.nil.{0} AtomSep_ObjLink_RelocSite)

@[reducible] def MlKem_FromSeedDefs_zetaAtom : AtomSep_ObjLink_ObjDataAtom :=
  Generated_Crypto_lanon_20fd3809e27370e8d94213001821c248_0Atom

structure NPow.{u_u_2} (M0 : Sort (u_u_2+1)) : Sort (u_u_2+1) where
  mk ::
  f_npow : Nat → M0 → M0

def NPow_toPow.{u_u_2} : ∀ (M0 : Sort (u_u_2+1)), (NPow.{u_u_2} M0) → Pow.{u_u_2, 0} M0 Nat :=
  @fun (M0 : Sort (u_u_2+1)) => @fun (inst1 : NPow.{u_u_2} M0) => @Pow.mk.{u_u_2, 0} M0 Nat (fun (x2 : M0) => fun (n3 : Nat) => @NPow.f_npow.{u_u_2} M0 inst1 n3 x2)

def Monoid_npow_zero__autoParam : Lean.Syntax :=
  Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr4 "Lean" "Parser" "Tactic" "tacticSeq") (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr4 "Lean" "Parser" "Tactic" "tacticSeq1Indented") (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr1 "null") (@Array.push.{0} Lean.Syntax (@Array.push.{0} Lean.Syntax (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr4 "Lean" "Parser" "Tactic" "intros") (@Array.push.{0} Lean.Syntax (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.mkAtom "intros")) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr1 "null") (@Array.empty.{0} Lean.Syntax))))) (Lean.mkAtom ";")) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr4 "Lean" "Parser" "Tactic" "tacticRfl") (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.mkAtom "rfl"))))))))

def Monoid_npow_succ__autoParam : Lean.Syntax :=
  Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr4 "Lean" "Parser" "Tactic" "tacticSeq") (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr4 "Lean" "Parser" "Tactic" "tacticSeq1Indented") (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr1 "null") (@Array.push.{0} Lean.Syntax (@Array.push.{0} Lean.Syntax (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr4 "Lean" "Parser" "Tactic" "intros") (@Array.push.{0} Lean.Syntax (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.mkAtom "intros")) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr1 "null") (@Array.empty.{0} Lean.Syntax))))) (Lean.mkAtom ";")) (Lean.Syntax.node Lean.SourceInfo.none (Lean.Name.mkStr4 "Lean" "Parser" "Tactic" "tacticRfl") (@Array.push.{0} Lean.Syntax (@Array.empty.{0} Lean.Syntax) (Lean.mkAtom "rfl"))))))))

structure Monoid.{u_u_2} (M0 : Sort (u_u_2+1)) : Sort (u_u_2+1) where
  mk ::
  f_toOne : One.{u_u_2} M0
  f_toMul : Mul.{u_u_2} M0
  f_mul_assoc : ∀ (a3 : M0), ∀ (b4 : M0), ∀ (c5 : M0), @Eq.{(u_u_2+1)} M0 (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 f_toMul) (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 f_toMul) a3 b4) c5) (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 f_toMul) a3 (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 f_toMul) b4 c5))
  f_one_mul : ∀ (a4 : M0), @Eq.{(u_u_2+1)} M0 (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 f_toMul) (@OfNat.ofNat.{u_u_2} M0 (nat_lit 1) (@One.toOfNat1.{u_u_2} M0 f_toOne)) a4) a4
  f_mul_one : ∀ (a5 : M0), @Eq.{(u_u_2+1)} M0 (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 f_toMul) a5 (@OfNat.ofNat.{u_u_2} M0 (nat_lit 1) (@One.toOfNat1.{u_u_2} M0 f_toOne))) a5
  f_toNPow : NPow.{u_u_2} M0
  f_npow_zero : autoParam.{0} (∀ (x7 : M0), @Eq.{(u_u_2+1)} M0 (@HPow.hPow.{u_u_2, 0, u_u_2} M0 Nat M0 (@instHPow.{u_u_2, 0} M0 Nat (NPow_toPow.{u_u_2} M0 f_toNPow)) x7 0) (@OfNat.ofNat.{u_u_2} M0 (nat_lit 1) (@One.toOfNat1.{u_u_2} M0 f_toOne))) Monoid_npow_zero__autoParam
  f_npow_succ : autoParam.{0} (∀ (n8 : Nat), ∀ (x9 : M0), @Eq.{(u_u_2+1)} M0 (@HPow.hPow.{u_u_2, 0, u_u_2} M0 Nat M0 (@instHPow.{u_u_2, 0} M0 Nat (NPow_toPow.{u_u_2} M0 f_toNPow)) x9 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n8 1)) (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 f_toMul) (@HPow.hPow.{u_u_2, 0, u_u_2} M0 Nat M0 (@instHPow.{u_u_2, 0} M0 Nat (NPow_toPow.{u_u_2} M0 f_toNPow)) x9 n8) x9)) Monoid_npow_succ__autoParam

structure CommMonoid.{u_u_2} (M0 : Sort (u_u_2+1)) : Sort (u_u_2+1) where
  mk ::
  f_toMonoid : Monoid.{u_u_2} M0
  f_mul_comm : ∀ (a2 : M0), ∀ (b3 : M0), @Eq.{(u_u_2+1)} M0 (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 (@Monoid.f_toMul.{u_u_2} M0 f_toMonoid)) a2 b3) (@HMul.hMul.{u_u_2, u_u_2, u_u_2} M0 M0 M0 (@instHMul.{u_u_2} M0 (@Monoid.f_toMul.{u_u_2} M0 f_toMonoid)) b3 a2)

axiom Nat_instCommMonoid__proof_1 : ∀ (x0 : Nat), ∀ (x1 : Nat), @Eq.{1} Nat (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (NPow_toPow.{0} Nat (@NPow.mk.{0} Nat (fun (m2 : Nat) => fun (n3 : Nat) => @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat)) n3 m2)))) x1 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) x0 1)) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (NPow_toPow.{0} Nat (@NPow.mk.{0} Nat (fun (m2 : Nat) => fun (n3 : Nat) => @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat)) n3 m2)))) x1 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) x0 1))

def Nat_instCommMonoid : CommMonoid.{0} Nat :=
  @CommMonoid.mk.{0} Nat (@Monoid.mk.{0} Nat (@One.mk.{0} Nat (Nat.succ Nat.zero)) (@Mul.mk.{0} Nat Nat.mul) Nat.mul_assoc Nat.one_mul Nat.mul_one (@NPow.mk.{0} Nat (fun (m0 : Nat) => fun (n1 : Nat) => @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat)) n1 m0)) Nat.pow_zero Nat_instCommMonoid__proof_1) Nat.mul_comm

def Nat_instMonoid : Monoid.{0} Nat :=
  @inferInstance.{1} (Monoid.{0} Nat) (@CommMonoid.f_toMonoid.{0} Nat Nat_instCommMonoid)

def CryptoGames_MLKEM_bitRev7 : Nat → Nat :=
  fun (k0 : Nat) => @HOr.hOr.{0, 0, 0} Nat Nat Nat (@instHOrOfOrOp.{0} Nat Nat.instOrOp) (@HOr.hOr.{0, 0, 0} Nat Nat Nat (@instHOrOfOrOp.{0} Nat Nat.instOrOp) (@HOr.hOr.{0, 0, 0} Nat Nat Nat (@instHOrOfOrOp.{0} Nat Nat.instOrOp) (@HOr.hOr.{0, 0, 0} Nat Nat Nat (@instHOrOfOrOp.{0} Nat Nat.instOrOp) (@HOr.hOr.{0, 0, 0} Nat Nat Nat (@instHOrOfOrOp.{0} Nat Nat.instOrOp) (@HOr.hOr.{0, 0, 0} Nat Nat Nat (@instHOrOfOrOp.{0} Nat Nat.instOrOp) (@HShiftLeft.hShiftLeft.{0, 0, 0} Nat Nat Nat (@instHShiftLeftOfShiftLeft.{0} Nat Nat.instShiftLeft) (@HAnd.hAnd.{0, 0, 0} Nat Nat Nat (@instHAndOfAndOp.{0} Nat Nat.instAndOp) k0 1) 6) (@HShiftLeft.hShiftLeft.{0, 0, 0} Nat Nat Nat (@instHShiftLeftOfShiftLeft.{0} Nat Nat.instShiftLeft) (@HAnd.hAnd.{0, 0, 0} Nat Nat Nat (@instHAndOfAndOp.{0} Nat Nat.instAndOp) (@HShiftRight.hShiftRight.{0, 0, 0} Nat Nat Nat (@instHShiftRightOfShiftRight.{0} Nat Nat.instShiftRight) k0 1) 1) 5)) (@HShiftLeft.hShiftLeft.{0, 0, 0} Nat Nat Nat (@instHShiftLeftOfShiftLeft.{0} Nat Nat.instShiftLeft) (@HAnd.hAnd.{0, 0, 0} Nat Nat Nat (@instHAndOfAndOp.{0} Nat Nat.instAndOp) (@HShiftRight.hShiftRight.{0, 0, 0} Nat Nat Nat (@instHShiftRightOfShiftRight.{0} Nat Nat.instShiftRight) k0 2) 1) 4)) (@HShiftLeft.hShiftLeft.{0, 0, 0} Nat Nat Nat (@instHShiftLeftOfShiftLeft.{0} Nat Nat.instShiftLeft) (@HAnd.hAnd.{0, 0, 0} Nat Nat Nat (@instHAndOfAndOp.{0} Nat Nat.instAndOp) (@HShiftRight.hShiftRight.{0, 0, 0} Nat Nat Nat (@instHShiftRightOfShiftRight.{0} Nat Nat.instShiftRight) k0 3) 1) 3)) (@HShiftLeft.hShiftLeft.{0, 0, 0} Nat Nat Nat (@instHShiftLeftOfShiftLeft.{0} Nat Nat.instShiftLeft) (@HAnd.hAnd.{0, 0, 0} Nat Nat Nat (@instHAndOfAndOp.{0} Nat Nat.instAndOp) (@HShiftRight.hShiftRight.{0, 0, 0} Nat Nat Nat (@instHShiftRightOfShiftRight.{0} Nat Nat.instShiftRight) k0 4) 1) 2)) (@HShiftLeft.hShiftLeft.{0, 0, 0} Nat Nat Nat (@instHShiftLeftOfShiftLeft.{0} Nat Nat.instShiftLeft) (@HAnd.hAnd.{0, 0, 0} Nat Nat Nat (@instHAndOfAndOp.{0} Nat Nat.instAndOp) (@HShiftRight.hShiftRight.{0, 0, 0} Nat Nat Nat (@instHShiftRightOfShiftRight.{0} Nat Nat.instShiftRight) k0 5) 1) 1)) (@HAnd.hAnd.{0, 0, 0} Nat Nat Nat (@instHAndOfAndOp.{0} Nat Nat.instAndOp) (@HShiftRight.hShiftRight.{0, 0, 0} Nat Nat Nat (@instHShiftRightOfShiftRight.{0} Nat Nat.instShiftRight) k0 6) 1)

@[reducible] def CryptoGames_MLKEM_mlkemQ : Nat :=
  3329

def Poly_Arith_fipsZetaAt : Nat → Nat :=
  fun (k0 : Nat) => @HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (NPow_toPow.{0} Nat (@Monoid.f_toNPow.{0} Nat Nat_instMonoid))) 17 (CryptoGames_MLKEM_bitRev7 k0)) CryptoGames_MLKEM_mlkemQ

def Poly_Arith_montZetaAt : Nat → BitVec 16 :=
  fun (k0 : Nat) => have u1 : Nat := @HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (Poly_Arith_fipsZetaAt k0) 65536) CryptoGames_MLKEM_mlkemQ; have s2 : Int := @ite.{1} Int (@LE.le.{0} Nat instLENat u1 1664) (Nat.decLe u1 1664) (@Nat.cast.{0} Int instNatCastInt u1) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (@Nat.cast.{0} Int instNatCastInt u1) (@OfNat.ofNat.{0} Int (nat_lit 3329) (@instOfNat (nat_lit 3329)))); BitVec.ofInt 16 s2

def MlKem_FromSeedDefs_checkZetaAll : Bool :=
  @List.all.{0} Nat (List.range 128) (fun (k0 : Nat) => @Decidable.decide (@Eq.{1} (BitVec 16) (AsmCore_word16OfBytesLE (@AtomSep_ObjLink_ObjDataAtom.f_bytes MlKem_FromSeedDefs_zetaAtom) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) 2 k0)) (Poly_Arith_montZetaAt k0)) (@instDecidableEqBitVec 16 (AsmCore_word16OfBytesLE (@AtomSep_ObjLink_ObjDataAtom.f_bytes MlKem_FromSeedDefs_zetaAtom) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) 2 k0)) (Poly_Arith_montZetaAt k0)))

/-- The `Decidable` instance of the original goal. -/
@[reducible] instance (priority := high) goalInst : Decidable (@Eq.{1} Bool MlKem_FromSeedDefs_checkZetaAll Bool.true) :=
  instDecidableEqBool MlKem_FromSeedDefs_checkZetaAll Bool.true

theorem zeta_table : @Eq.{1} Bool MlKem_FromSeedDefs_checkZetaAll Bool.true := by
  decide +kernel
