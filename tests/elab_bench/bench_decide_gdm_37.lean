/-!
Extracted from the module VerifiedLibraries.MuslRust.Proofs.Scan.ScanIntPure, theorem `tableAtom_lookup`.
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

def VerifiedLibraries_MuslRust_tableAtomId : AtomSep_ObjLink_AtomId :=
  AtomSep_ObjLink_AtomId.mk "intscan" 5

def VerifiedLibraries_MuslRust_tableAtom : AtomSep_ObjLink_ObjDataAtom :=
  AtomSep_ObjLink_ObjDataAtom.mk VerifiedLibraries_MuslRust_tableAtomId ".rodata.table" AtomSep_ObjLink_DataKind.c_rodata 16 257 (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 0) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 1) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 2) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 3) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 4) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 5) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 6) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 7) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 8) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 9) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 10) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 11) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 12) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 13) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 14) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 15) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 16) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 17) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 18) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 19) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 20) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 21) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 22) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 23) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 24) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 25) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 26) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 27) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 28) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 29) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 30) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 31) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 32) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 33) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 34) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 35) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 10) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 11) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 12) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 13) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 14) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 15) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 16) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 17) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 18) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 19) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 20) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 21) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 22) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 23) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 24) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 25) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 26) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 27) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 28) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 29) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 30) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 31) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 32) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 33) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 34) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 35) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.cons.{0} (BitVec 8) (BitVec.ofNat 8 255) (@List.nil.{0} (BitVec 8))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (@List.nil.{0} AtomSep_ObjLink_RelocSite)

def VerifiedLibraries_MuslRust_intscanDigitVal : (BitVec 8) → Nat :=
  fun (b0 : BitVec 8) => have n1 : Nat := @BitVec.toNat 8 b0; @ite.{1} Nat (And (@LE.le.{0} Nat instLENat 48 n1) (@LE.le.{0} Nat instLENat n1 57)) (@instDecidableAnd (@LE.le.{0} Nat instLENat 48 n1) (@LE.le.{0} Nat instLENat n1 57) (Nat.decLe 48 n1) (Nat.decLe n1 57)) (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) n1 48) (@ite.{1} Nat (And (@LE.le.{0} Nat instLENat 65 n1) (@LE.le.{0} Nat instLENat n1 90)) (@instDecidableAnd (@LE.le.{0} Nat instLENat 65 n1) (@LE.le.{0} Nat instLENat n1 90) (Nat.decLe 65 n1) (Nat.decLe n1 90)) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) n1 65) 10) (@ite.{1} Nat (And (@LE.le.{0} Nat instLENat 97 n1) (@LE.le.{0} Nat instLENat n1 122)) (@instDecidableAnd (@LE.le.{0} Nat instLENat 97 n1) (@LE.le.{0} Nat instLENat n1 122) (Nat.decLe 97 n1) (Nat.decLe n1 122)) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) n1 97) 10) 255))

/-- The `Decidable` instance of the original goal. -/
@[reducible] instance (priority := high) goalInst : Decidable (∀ (b0 : BitVec 8), @Eq.{1} (BitVec 8) (@GetElem.getElem.{0, 0, 0} (List.{0} (BitVec 8)) Nat (BitVec 8) (fun (as1 : List.{0} (BitVec 8)) => fun (i2 : Nat) => @LT.lt.{0} Nat instLTNat i2 (@List.length.{0} (BitVec 8) as1)) (@List.instGetElemNatLtLength.{0} (BitVec 8)) (@AtomSep_ObjLink_ObjDataAtom.f_bytes VerifiedLibraries_MuslRust_tableAtom) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@BitVec.toNat 8 b0) 1) (prf (@LT.lt.{0} Nat instLTNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@BitVec.toNat 8 b0) 1) (@List.length.{0} (BitVec 8) (@AtomSep_ObjLink_ObjDataAtom.f_bytes VerifiedLibraries_MuslRust_tableAtom))))) (BitVec.ofNat 8 (VerifiedLibraries_MuslRust_intscanDigitVal b0))) :=
  @BitVec.instDecidableForallBitVec 8 (fun (b0 : BitVec 8) => @Eq.{1} (BitVec 8) (@GetElem.getElem.{0, 0, 0} (List.{0} (BitVec 8)) Nat (BitVec 8) (fun (as1 : List.{0} (BitVec 8)) => fun (i2 : Nat) => @LT.lt.{0} Nat instLTNat i2 (@List.length.{0} (BitVec 8) as1)) (@List.instGetElemNatLtLength.{0} (BitVec 8)) (@AtomSep_ObjLink_ObjDataAtom.f_bytes VerifiedLibraries_MuslRust_tableAtom) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@BitVec.toNat 8 b0) 1) (prf (@LT.lt.{0} Nat instLTNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@BitVec.toNat 8 b0) 1) (@List.length.{0} (BitVec 8) (@AtomSep_ObjLink_ObjDataAtom.f_bytes VerifiedLibraries_MuslRust_tableAtom))))) (BitVec.ofNat 8 (VerifiedLibraries_MuslRust_intscanDigitVal b0))) (fun (a0 : BitVec 8) => @instDecidableEqBitVec 8 (@GetElem.getElem.{0, 0, 0} (List.{0} (BitVec 8)) Nat (BitVec 8) (fun (as1 : List.{0} (BitVec 8)) => fun (i2 : Nat) => @LT.lt.{0} Nat instLTNat i2 (@List.length.{0} (BitVec 8) as1)) (@List.instGetElemNatLtLength.{0} (BitVec 8)) (@AtomSep_ObjLink_ObjDataAtom.f_bytes VerifiedLibraries_MuslRust_tableAtom) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@BitVec.toNat 8 a0) 1) (prf (@LT.lt.{0} Nat instLTNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@BitVec.toNat 8 a0) 1) (@List.length.{0} (BitVec 8) (@AtomSep_ObjLink_ObjDataAtom.f_bytes VerifiedLibraries_MuslRust_tableAtom))))) (BitVec.ofNat 8 (VerifiedLibraries_MuslRust_intscanDigitVal a0)))

theorem scan_table_lookup : ∀ (b0 : BitVec 8), @Eq.{1} (BitVec 8) (@GetElem.getElem.{0, 0, 0} (List.{0} (BitVec 8)) Nat (BitVec 8) (fun (as1 : List.{0} (BitVec 8)) => fun (i2 : Nat) => @LT.lt.{0} Nat instLTNat i2 (@List.length.{0} (BitVec 8) as1)) (@List.instGetElemNatLtLength.{0} (BitVec 8)) (@AtomSep_ObjLink_ObjDataAtom.f_bytes VerifiedLibraries_MuslRust_tableAtom) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@BitVec.toNat 8 b0) 1) (prf (@LT.lt.{0} Nat instLTNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@BitVec.toNat 8 b0) 1) (@List.length.{0} (BitVec 8) (@AtomSep_ObjLink_ObjDataAtom.f_bytes VerifiedLibraries_MuslRust_tableAtom))))) (BitVec.ofNat 8 (VerifiedLibraries_MuslRust_intscanDigitVal b0)) := by
  decide +kernel
