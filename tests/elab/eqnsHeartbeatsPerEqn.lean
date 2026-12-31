/-!
Tests that each equation theorem of a definition gets its own heartbeat limit. Generating the
equations of `AtomicPureOp.eval` takes more than the default `maxHeartbeats` in total, but each one
takes much less.
-/

set_option linter.unusedVariables false

notation "ℕ" => Nat
notation "ℕ+" => Nat
abbrev Bytes := List (BitVec 8)
abbrev PBytes := List UInt8
def Vec (n : Nat) := { l : Bytes // l.length = n }
instance (n) : DecidableEq (Vec n) := inferInstanceAs (DecidableEq { l : Bytes // l.length = n })
structure PublicKey where
  v : Vec 32
  deriving DecidableEq
structure IdentityKey where
  k : PublicKey
  deriving DecidableEq
abbrev Plain (n : Nat) := Vec n
axiom GhostState : Type
axiom BinState : Type
axiom opq (α : Type) : α
structure Sig where
  Base : Type
  den : Base → Type
inductive Ty (S : Sig) where
  | base (b : S.Base)
  | unit | bool | nat
  | opt (t : Ty S)
  | prod (t u : Ty S)
  | sum (t u : Ty S)
  | list (t : Ty S)
  | tbl (t : Ty S)
@[reducible] def Ty.denote {S : Sig} : Ty S → Type
  | .base b => S.den b
  | .unit => Unit
  | .bool => Bool
  | .nat => Nat
  | .opt t => Option t.denote
  | .prod t u => t.denote × u.denote
  | .sum t u => t.denote ⊕ u.denote
  | .list t => List t.denote
  | .tbl t => Nat → t.denote

inductive AtomicSort where
  | pbytes (w : ℕ+) | pu32 | bytes (w : ℕ+)
  | u8 | u32 | u64 | bv128 | bv256 | bv512 | fin (n : ℕ)
  | pk | idKey | plain | pt | ghostSt | binSt
  deriving DecidableEq

@[reducible] def AtomicSort.den (ℓ : ℕ) (Pt : Type) : AtomicSort → Type
  | .pbytes _ => PBytes
  | .pu32 => UInt32
  | .bytes _ => Bytes
  | .u8 => BitVec 8
  | .u32 => BitVec 32
  | .u64 => BitVec 64
  | .bv128 => BitVec 128
  | .bv256 => BitVec 256
  | .bv512 => BitVec 512
  | .fin n => Fin n
  | .pk => PublicKey
  | .idKey => IdentityKey
  | .plain => Plain ℓ
  | .pt => Pt
  | .ghostSt => GhostState
  | .binSt => BinState


@[reducible] def atomicSig (ℓ : ℕ) (Pt : Type := Empty) : Sig where
  Base := AtomicSort
  den := AtomicSort.den ℓ Pt
variable {ℓ : ℕ} {Pt : Type}

@[reducible] def PB (w : ℕ+) : Ty (atomicSig ℓ Pt) := .base (.pbytes w)
@[reducible] def PU32 : Ty (atomicSig ℓ Pt) := .base .pu32
@[reducible] def B (w : ℕ+) : Ty (atomicSig ℓ Pt) := .base (.bytes w)
@[reducible] def U8 : Ty (atomicSig ℓ Pt) := .base .u8
@[reducible] def U32 : Ty (atomicSig ℓ Pt) := .base .u32
@[reducible] def U64 : Ty (atomicSig ℓ Pt) := .base .u64
@[reducible] def BV128 : Ty (atomicSig ℓ Pt) := .base .bv128
@[reducible] def BV256 : Ty (atomicSig ℓ Pt) := .base .bv256
@[reducible] def BV512 : Ty (atomicSig ℓ Pt) := .base .bv512
@[reducible] def FinT (n : ℕ) : Ty (atomicSig ℓ Pt) := .base (.fin n)
@[reducible] def PK : Ty (atomicSig ℓ Pt) := .base .pk
@[reducible] def IdKey : Ty (atomicSig ℓ Pt) := .base .idKey
@[reducible] def PlainT : Ty (atomicSig ℓ Pt) := .base .plain
@[reducible] def PtT : Ty (atomicSig ℓ Pt) := .base .pt
@[reducible] def GhostStT : Ty (atomicSig ℓ Pt) := .base .ghostSt
@[reducible] def BinStT : Ty (atomicSig ℓ Pt) := .base .binSt
@[reducible] def hdrT : Ty (atomicSig ℓ Pt) :=
  .prod (PB 32) (.prod (PB 32) (.prod PU32 (.prod (.opt PU32) (.prod PU32 (PB 1568)))))

@[reducible] def spqrParamsT : Ty (atomicSig ℓ Pt) := .prod U32 U32
@[reducible] def spqrVnT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod U32 (.prod U32 (.opt spqrParamsT)))
@[reducible] def spqrPrevEntryT : Ty (atomicSig ℓ Pt) := .prod U32 BV256
@[reducible] def spqrDirT : Ty (atomicSig ℓ Pt) :=
  .prod U32 (.prod (B 32) (.prod (.list spqrPrevEntryT) (B 35)))
@[reducible] def spqrEpochLinkT : Ty (atomicSig ℓ Pt) := .prod (.opt spqrDirT) (.opt spqrDirT)
@[reducible] def spqrChainT : Ty (atomicSig ℓ Pt) :=
  .prod U32 (.prod U64 (.prod (.list spqrEpochLinkT) (.prod (B 32) (.prod U64 (.opt spqrParamsT)))))
@[reducible] def spqrStatePartsT : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (B 32)) (.prod (.opt spqrVnT) (.opt spqrChainT))
@[reducible] def drSenderChainT : Ty (atomicSig ℓ Pt) := .prod (.prod PK BV256) (.prod BV256 U32)
@[reducible] def drRecvChainT : Ty (atomicSig ℓ Pt) :=
  .prod PK (.prod (.opt (.prod BV256 U32)) (.list (.prod BV256 U32)))
@[reducible] def ghostPartsT : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.prod U32 (.prod IdKey (.prod (.opt IdKey) (.prod BV256 (.prod U32
    (.prod .bool (.prod .nat (.prod (.list .nat)
      (.prod (.opt drSenderChainT) (.prod (.list drRecvChainT) (B 32)))))))))))
@[reducible] def signalHdrT : Ty (atomicSig ℓ Pt) := .prod U8 (.prod PK (.prod U32 U32))
@[reducible] def signalParsedT : Ty (atomicSig ℓ Pt) :=
  .prod signalHdrT (.prod (B 32) (.prod (B 32) (.opt (B 32))))

inductive AtomicPureOp where
  -- `PBytes` (`List UInt8`) slices and protobuf varint
  | pbytesLit (w : ℕ+) (v : PBytes) | pbytesCat (m n : ℕ+)
  | pbytesCons (b : UInt8) (w : ℕ+) | pbytesWiden (w d : ℕ+) | pbytesTakeK (w k : ℕ+)
  | pbytesTake (w : ℕ+) | pbytesDrop (w : ℕ+) | pbytesLen (w : ℕ+) | pbytesEq (m n : ℕ+)
  | pbVarint
  -- `Bytes` (`List (BitVec 8)`) slices and `PB` / `B` conversions
  | bytesLit (w : ℕ+) (v : Bytes) | bytesCat (m n : ℕ+)
  | bytesAppend8 | bytesAppend16
  | bytesCons (b : BitVec 8) (w : ℕ+) | bytesWiden (w d : ℕ+) | bytesTakeK (w k : ℕ+)
  | bytesTake (w : ℕ+) | bytesDrop (w : ℕ+) | bytesLen (w : ℕ+) | bytesEq (m n : ℕ+)
  | bytesLtOp (m n : ℕ+) | pbytesToBytes (w : ℕ+) | bytesToPbytes (w : ℕ+)
  -- Fixed-width word arithmetic and codecs
  | pu32Lit (k : UInt32) | pu32OfNat | pu32ToNat | pu32Eq | pu32ToU32 | u32ToPu32
  | u8Lit (v : BitVec 8) | u8OfNat | u8ToNat | u8Eq | u8Lt
  | u32Lit (v : BitVec 32) | u32OfNat | u32ToNat | u32Eq | u32Lt | u32Add | u32Sub | u32BeBytes
  | u64Lit (v : BitVec 64) | u64OfNat | u64ToNat | u64Eq | u64Lt | u64Add | u64Sub | u64Trunc8
  | u64LeBytes | bytesToU64Le
  | finVal (n : ℕ) | finEq (n : ℕ)
  | bv128Lit (v : BitVec 128) | bv128Eq | bv128Xor | bv128ToBytes16 | bytesToBv128
  | bv256Lit (v : BitVec 256) | bv256Eq
  | bv256ToPbytes32 | pbytesToBv256 | bv256ToBytes32 | bytesToBv256
  | bv512Lit (v : BitVec 512) | bv512ToBytes64 | bv512ToPbytes64
  -- Serialized key and `Plain ℓ` codecs
  | idKeyOfPbytes | idKeySerialize | idKeyEq
  | pkOfPbytes | pkDeserialize | pkSerialize | pkEq
  | plainDefault | plainToBytes | bytesToPlain | fitPlain | plainEq
  -- Wire message and session-state codecs
  | checkShortCiphertext | parsePreKeyWire | partneredInnerBytes | wireInnerBytes | splitWhisperWire
  | isValidSignalWire | signalMsgParse | wrapWhisperWire | wrapPreKeyWire
  | spqrParsePreamble | spqrAssembleMsg | spqrStateSplit | spqrStateJoin
  | ghostStateSplit | ghostStateJoin | encodeSessionRecord

@[reducible] def AtomicPureOp.dom (ℓ : ℕ) (Pt : Type) : AtomicPureOp → Ty (atomicSig ℓ Pt)
  | .pbytesLit _ _ | .bytesLit _ _ | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _
  | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ | .plainDefault => .unit
  | .pbytesCat m n | .pbytesEq m n => .prod (PB m) (PB n)
  | .pbytesCons _ w | .pbytesWiden w _ | .pbytesTakeK w _ | .pbytesLen w | .pbytesToBytes w => PB w
  | .pbytesTake w | .pbytesDrop w => .prod .nat (PB w)
  | .pbVarint | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat => .nat
  | .bytesCat m n | .bytesEq m n | .bytesLtOp m n => .prod (B m) (B n)
  | .bytesAppend8 => .prod (B 32) (B 8)
  | .bytesAppend16 => .prod (B 32) (B 16)
  | .bytesCons _ w | .bytesWiden w _ | .bytesTakeK w _ | .bytesLen w | .bytesToPbytes w => B w
  | .bytesTake w | .bytesDrop w => .prod .nat (B w)
  | .pu32ToNat | .pu32ToU32 => PU32
  | .pu32Eq => .prod PU32 PU32
  | .u32ToPu32 | .u32ToNat | .u32BeBytes => U32
  | .u8ToNat => U8
  | .u8Eq | .u8Lt => .prod U8 U8
  | .u32Eq | .u32Lt | .u32Add | .u32Sub => .prod U32 U32
  | .u64ToNat | .u64Trunc8 | .u64LeBytes => U64
  | .bytesToU64Le => B 8
  | .u64Eq | .u64Lt | .u64Add | .u64Sub => .prod U64 U64
  | .finVal n => FinT n
  | .finEq n => .prod (FinT n) (FinT n)
  | .bv128Eq | .bv128Xor => .prod BV128 BV128
  | .bv128ToBytes16 => BV128
  | .bytesToBv128 => B 16
  | .bv256Eq => .prod BV256 BV256
  | .bv256ToPbytes32 | .bv256ToBytes32 => BV256
  | .pbytesToBv256 | .idKeyOfPbytes | .pkOfPbytes => PB 32
  | .bytesToBv256 | .bytesToPlain | .fitPlain | .parsePreKeyWire | .wireInnerBytes
  | .splitWhisperWire | .isValidSignalWire | .signalMsgParse | .wrapWhisperWire
  | .spqrParsePreamble | .spqrStateSplit => B 32
  | .bv512ToBytes64 | .bv512ToPbytes64 => BV512
  | .idKeySerialize => IdKey
  | .idKeyEq => .prod IdKey IdKey
  | .pkDeserialize => B 33
  | .pkSerialize => PK
  | .pkEq => .prod PK PK
  | .plainToBytes => PlainT
  | .plainEq => .prod PlainT PlainT
  | .checkShortCiphertext => .prod (B 32) (.opt (B 32))
  | .partneredInnerBytes => .prod .bool (.prod U32 (.prod hdrT (B 32)))
  | .wrapPreKeyWire => .prod U32 (.prod hdrT (B 32))
  | .spqrAssembleMsg => .prod U64 (.prod U32 (B 64))
  | .spqrStateJoin => spqrStatePartsT
  | .ghostStateSplit => GhostStT
  | .ghostStateJoin => ghostPartsT
  | .encodeSessionRecord => .prod (.prod U32 (.prod U32 (.prod U32 hdrT))) GhostStT

@[reducible] def AtomicPureOp.cod (ℓ : ℕ) (Pt : Type) : AtomicPureOp → Ty (atomicSig ℓ Pt)
  | .pbytesLit w _ | .pbytesTake w | .pbytesDrop w | .bytesToPbytes w => PB w
  | .pbytesCat m n => PB (m + n)
  | .pbytesCons _ w => PB (w + 1)
  | .pbytesWiden w d => PB (w + d)
  | .pbytesTakeK _ k => PB k
  | .pbVarint => PB 10
  | .pbytesLen _ | .bytesLen _ | .pu32ToNat | .u8ToNat | .u32ToNat | .u64ToNat | .finVal _ => .nat
  | .pbytesEq _ _ | .bytesEq _ _ | .bytesLtOp _ _ | .pu32Eq | .u8Eq | .u8Lt | .u32Eq | .u32Lt
  | .u64Eq | .u64Lt | .finEq _ | .bv128Eq | .bv256Eq | .idKeyEq | .pkEq | .plainEq
  | .checkShortCiphertext | .isValidSignalWire => .bool
  | .bytesLit w _ | .bytesTake w | .bytesDrop w | .pbytesToBytes w => B w
  | .bytesCat m n => B (m + n)
  | .bytesCons _ w => B (w + 1)
  | .bytesWiden w d => B (w + d)
  | .bytesTakeK _ k => B k
  | .pu32Lit _ | .pu32OfNat | .u32ToPu32 => PU32
  | .u8Lit _ | .u8OfNat | .u64Trunc8 => U8
  | .u32Lit _ | .u32OfNat | .pu32ToU32 | .u32Add | .u32Sub => U32
  | .u32BeBytes => B 4
  | .u64Lit _ | .u64OfNat | .u64Add | .u64Sub | .bytesToU64Le => U64
  | .u64LeBytes => B 8
  | .bv128Lit _ | .bv128Xor | .bytesToBv128 => BV128
  | .bv128ToBytes16 => B 16
  | .bv256Lit _ | .pbytesToBv256 | .bytesToBv256 => BV256
  | .bv256ToPbytes32 => PB 32
  | .bv256ToBytes32 | .bytesAppend8 | .bytesAppend16
  | .plainToBytes | .wrapWhisperWire | .wrapPreKeyWire
  | .spqrAssembleMsg | .spqrStateJoin => B 32
  | .bv512Lit _ => BV512
  | .bv512ToBytes64 => B 64
  | .bv512ToPbytes64 => PB 64
  | .idKeyOfPbytes => IdKey
  | .idKeySerialize | .pkSerialize => B 33
  | .pkOfPbytes => PK
  | .pkDeserialize => .opt PK
  | .plainDefault | .fitPlain => PlainT
  | .bytesToPlain => .opt PlainT
  | .parsePreKeyWire => .opt (.prod U32 (.prod hdrT (B 32)))
  | .partneredInnerBytes | .wireInnerBytes | .splitWhisperWire => .opt (B 32)
  | .signalMsgParse => .opt signalParsedT
  | .spqrParsePreamble => .opt (.prod U8 (.prod U64 (.prod U32 (B 32))))
  | .spqrStateSplit => .opt spqrStatePartsT
  | .ghostStateSplit => ghostPartsT
  | .ghostStateJoin => GhostStT
  | .encodeSessionRecord => BinStT

noncomputable def AtomicPureOp.eval (ℓ : ℕ) (Pt : Type) :
    (o : AtomicPureOp) → (o.dom ℓ Pt).denote → (o.cod ℓ Pt).denote
  | .pbytesLit _ v, _ => v
  | .pbytesCat _ _, (x, y) => x ++ y
  | .pbytesCons b _, x => b :: x
  | .pbytesWiden _ _, x => x
  | .pbytesTakeK _ k, x => x.take k
  | .pbytesTake _, (n, x) => x.take n
  | .pbytesDrop _, (n, x) => x.drop n
  | .pbytesLen _, x => x.length
  | .pbytesEq _ _, (x, y) => x == y
  | .pbVarint, n => opq _
  | .bytesLit _ v, _ => v
  | .bytesCat _ _, (x, y) => x ++ y
  | .bytesAppend8, (x, y) => x ++ y.take 8
  | .bytesAppend16, (x, y) => x ++ y.take 16
  | .bytesCons b _, x => b :: x
  | .bytesWiden _ _, x => x
  | .bytesTakeK _ k, x => x.take k
  | .bytesTake _, (n, x) => x.take n
  | .bytesDrop _, (n, x) => x.drop n
  | .bytesLen _, x => x.length
  | .bytesEq _ _, (x, y) => x == y
  | .bytesLtOp _ _, (x, y) => opq _
  | .pbytesToBytes _, x => opq _
  | .bytesToPbytes _, x => opq _
  | .pu32Lit k, _ => k
  | .pu32OfNat, n => UInt32.ofNat n
  | .pu32ToNat, k => k.toNat
  | .pu32Eq, (a, b) => a == b
  | .pu32ToU32, k => k.toBitVec
  | .u32ToPu32, v => UInt32.ofBitVec v
  | .u8Lit v, _ => v
  | .u8OfNat, n => BitVec.ofNat 8 n
  | .u8ToNat, v => v.toNat
  | .u8Eq, (a, b) => a == b
  | .u8Lt, (a, b) => decide (a < b)
  | .u32Lit v, _ => v
  | .u32OfNat, n => BitVec.ofNat 32 n
  | .u32ToNat, v => v.toNat
  | .u32Eq, (a, b) => a == b
  | .u32Lt, (a, b) => decide (a < b)
  | .u32Add, (a, b) => a + b
  | .u32Sub, (a, b) => a - b
  | .u32BeBytes, v => opq _
  | .u64Lit v, _ => v
  | .u64OfNat, n => BitVec.ofNat 64 n
  | .u64ToNat, v => v.toNat
  | .u64Eq, (a, b) => a == b
  | .u64Lt, (a, b) => decide (a < b)
  | .u64Add, (a, b) => a + b
  | .u64Sub, (a, b) => a - b
  | .u64Trunc8, v => v.truncate 8
  | .u64LeBytes, v => opq _
  | .bytesToU64Le, bs => opq _
  | .finVal _, k => k.val
  | .finEq _, (a, b) => a == b
  | .bv128Lit v, _ => v
  | .bv128Eq, (a, b) => a == b
  | .bv128Xor, (a, b) => a ^^^ b
  | .bv128ToBytes16, v => opq _
  | .bytesToBv128, bs => opq _
  | .bv256Lit v, _ => v
  | .bv256Eq, (a, b) => a == b
  | .bv256ToPbytes32, v => opq _
  | .pbytesToBv256, bs => opq _
  | .bv256ToBytes32, v => opq _
  | .bytesToBv256, bs => opq _
  | .bv512Lit v, _ => v
  | .bv512ToBytes64, v => opq _
  | .bv512ToPbytes64, v => opq _
  | .idKeyOfPbytes, bs => opq _
  | .idKeySerialize, k => opq _
  | .idKeyEq, (a, b) => a == b
  | .pkOfPbytes, bs => opq _
  | .pkDeserialize, bs => opq _
  | .pkSerialize, k => opq _
  | .pkEq, (a, b) => a == b
  | .plainDefault, _ => opq _
  | .plainToBytes, m => m.1
  | .bytesToPlain, bs => if h : bs.length = ℓ then some ⟨bs, h⟩ else none
  | .fitPlain, bs => opq _
  | .plainEq, (a, b) => decide (a = b)
  | .checkShortCiphertext, (c, inner?) => opq _
  | .parsePreKeyWire, c => opq _
  | .partneredInnerBytes, (bobAcc, (regIdA, (hdr, c))) => opq _
  | .wireInnerBytes, c => opq _
  | .splitWhisperWire, c => opq _
  | .isValidSignalWire, body => opq _
  | .signalMsgParse, body => opq _
  | .wrapWhisperWire, ct => opq _
  | .wrapPreKeyWire, (regIdA, (hdr, inner)) => opq _
  | .spqrParsePreamble, msg => opq _
  | .spqrAssembleMsg, (ep, (idx, sfx)) => opq _
  | .spqrStateSplit, bs => opq _
  | .spqrStateJoin, parts => opq _
  | .ghostStateSplit, g => opq _
  | .ghostStateJoin, parts => opq _
  | .encodeSessionRecord, inp => opq _

example (ℓ Pt x) : AtomicPureOp.eval ℓ Pt .bytesAppend8 x = x.1 ++ x.2.take 8 := by
  simp only [AtomicPureOp.eval]
