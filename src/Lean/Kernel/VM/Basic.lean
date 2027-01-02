/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init.Data.SInt.Basic
public import Lean.Data.LBool
public import Lean.Kernel.VM.PArray
import Init.Data.Array.Lemmas
import Init.Data.List.Impl
import Init.Data.List.Lemmas
import Init.Omega

/-!
# Bytecode instructions, universal runtime values, and interpreter state
-/

namespace Lean.Kernel.VM

@[expose] public section

def maxItems : Nat := 1048576

inductive WordKind where
  | fin | bitvec
  | u8 | u16 | u32 | u64
  | i8 | i16 | i32 | i64
  deriving DecidableEq, Repr, Inhabited

namespace WordKind

def inductName : WordKind → Name
  | .fin => ``Fin
  | .bitvec => ``BitVec
  | .u8 => ``UInt8
  | .u16 => ``UInt16
  | .u32 => ``UInt32
  | .u64 => ``UInt64
  | .i8 => ``Int8
  | .i16 => ``Int16
  | .i32 => ``Int32
  | .i64 => ``Int64

def ctorName : WordKind → Name
  | .fin => ``Fin.mk
  | .bitvec => ``BitVec.ofFin
  | .u8 => ``UInt8.ofBitVec
  | .u16 => ``UInt16.ofBitVec
  | .u32 => ``UInt32.ofBitVec
  | .u64 => ``UInt64.ofBitVec
  | .i8 => ``Int8.ofUInt8
  | .i16 => ``Int16.ofUInt16
  | .i32 => ``Int32.ofUInt32
  | .i64 => ``Int64.ofUInt64

def numParams : WordKind → Nat
  | .fin | .bitvec => 1
  | _ => 0

def numFields : WordKind → Nat
  | .fin => 2
  | _ => 1

def unsignedKind : WordKind → WordKind
  | .i8 => .u8
  | .i16 => .u16
  | .i32 => .u32
  | .i64 => .u64
  | k => k

end WordKind

inductive NatOp where
  | succ | add | sub | mul | div | mod | gcd
  | land | lor | xor | pow | shiftLeft | shiftRight
  | beq | ble
  deriving DecidableEq, Repr, Inhabited

inductive CmpRel where
  | eq | lt | le
  deriving DecidableEq, Repr, Inhabited

inductive FixedKind where
  | u8 | u16 | u32 | u64
  | i8 | i16 | i32 | i64
  deriving DecidableEq, Repr, Inhabited

namespace FixedKind

def toWordKind : FixedKind → WordKind
  | .u8 => .u8
  | .u16 => .u16
  | .u32 => .u32
  | .u64 => .u64
  | .i8 => .i8
  | .i16 => .i16
  | .i32 => .i32
  | .i64 => .i64

def bits : FixedKind → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | .u64 | .i64 => 64

def modulus : FixedKind → Nat
  | .u8 | .i8 => 256
  | .u16 | .i16 => 65536
  | .u32 | .i32 => 4294967296
  | .u64 | .i64 => 18446744073709551616

def isSigned : FixedKind → Bool
  | .u8 | .u16 | .u32 | .u64 => false
  | .i8 | .i16 | .i32 | .i64 => true

end FixedKind

inductive IntUnaryKind where
  | neg | natAbs | toNat
  | decNonneg (asBool : Bool)
  deriving DecidableEq, Repr, Inhabited

inductive IntBinKind where
  | add | sub | mul | ediv | emod
  deriving DecidableEq, Repr, Inhabited

inductive FinBinKind where
  | add | sub | mul | land | lor | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr, Inhabited

inductive FinDirectBinKind where
  | div | mod
  deriving DecidableEq, Repr, Inhabited

inductive BvUnaryKind where
  | neg | not
  deriving DecidableEq, Repr, Inhabited

inductive BvBinKind where
  | add | sub | mul
  deriving DecidableEq, Repr, Inhabited

inductive BvDirectBinKind where
  | udiv | umod | and | or | xor
  deriving DecidableEq, Repr, Inhabited

inductive BvShiftKind where
  | shl | ushr
  deriving DecidableEq, Repr, Inhabited

inductive FixedUnaryKind where
  | neg | complement
  deriving DecidableEq, Repr, Inhabited

inductive FixedBinKind where
  | add | sub | mul | div | mod
  | land | lor | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr, Inhabited

inductive ScalarOp where
  | natLog2
  | intNegOfNat
  | intSubNatNat
  | intUnary (op : IntUnaryKind)
  | intBin (op : IntBinKind)
  | intCmp (rel : CmpRel) (asBool : Bool)
  | finOfNat
  | finToNat
  | finSucc
  | finBin (op : FinBinKind)
  | finDirectBin (op : FinDirectBinKind)
  | finModn
  | finCmp (rel : CmpRel) (asBool : Bool)
  | bvOfNat
  | bvOfNatLT
  | bvToNat
  | bvToFin
  | bvUnary (op : BvUnaryKind)
  | bvBin (op : BvBinKind)
  | bvDirectBin (op : BvDirectBinKind)
  | bvShift (op : BvShiftKind)
  | bvAppend
  | bvExtractLsb'
  | bvCmp (rel : CmpRel) (asBool : Bool)
  | fixedOfNat (k : FixedKind)
  | fixedOfNatLT (k : FixedKind)
  | fixedToNat (k : FixedKind)
  | fixedToBv (k : FixedKind)
  | fixedOfBv (k : FixedKind)
  | fixedCast (src dst : FixedKind)
  | fixedUnary (k : FixedKind) (op : FixedUnaryKind)
  | fixedBin (k : FixedKind) (op : FixedBinKind)
  | fixedCmp (k : FixedKind) (rel : CmpRel) (asBool : Bool)
  deriving DecidableEq, Repr, Inhabited

inductive ArrayOp where
  | mkEmpty
  | replicate
  | size
  | getInternal
  | set
  | push
  | pop
  | swap
  | swapIfInBounds
  | byteArraySize
  | byteArrayGetAsNat
  deriving DecidableEq, Repr, Inhabited

inductive PrimOp where
  | nat (op : NatOp)
  | scalar (op : ScalarOp)
  | array (op : ArrayOp)
  | eqRec
  | quotMk
  | quotLift
  | quotRecCheck
  | natFix
  | natFixStep
  deriving DecidableEq, Repr, Inhabited

mutual
inductive Code where
  | val (v : Value)
  | erased
  | stuck (reason : Name)
  | var (idx : Nat)
  | letE (val : Code) (body : Code)
  | closure (arity : Nat) (body : Code)
  | app (fn : Code) (args : Array Code)
  | call (declIdx : Nat) (args : Array Code)
  | ctor (name : Name) (tag : Nat) (fields : Array Code)
  | pprod (fst : Code) (snd : Code)
  | proj (induct : Name) (idx : Nat) (struct : Code)
  | cases (induct : Name) (scrut : Code) (branches : Array (Name × Nat × Code))
  | delay (body : Code)
  | type (head : Option Name) (args : Array Code)
  | array (isVec : Bool) (elems : Array Code)
  | list (elems : Array Code)
  | prim (op : PrimOp) (args : Array Code)

inductive Value where
  | nat (n : Nat)
  | int (i : Int)
  | word (kind : WordKind) (n : Nat)
  | array (isVec : Bool) (xs : PArray Value)
  | ctor (name : Name) (tag : Nat) (fields : Array Value)
  | fn (arity : Nat) (code : Code) (env : Array Value)
  | thunk (addr : Nat)
  | quot (v : Value)
  | type (head : Option Name) (args : Array Value)
  | erased
  | stuck (reason : Name)
end

instance : Inhabited Code := ⟨.erased⟩
instance : Inhabited Value := ⟨.erased⟩

namespace Code

mutual
def size : Code → Nat
  | .val _ | .erased | .stuck _ | .var _ => 1
  | .letE v b | .pprod v b => 1 + size v + size b
  | .closure _ b | .delay b | .proj _ _ b => 1 + size b
  | .app f as => 1 + size f + listSize as.toList
  | .call _ as | .ctor _ _ as | .type _ as | .array _ as | .list as | .prim _ as =>
    1 + listSize as.toList
  | .cases _ s bs => 1 + size s + branchListSize bs.toList

def listSize : List Code → Nat
  | [] => 1
  | c :: cs => 1 + size c + listSize cs

def branchListSize : List (Name × Nat × Code) → Nat
  | [] => 1
  | (_, _, c) :: bs => 1 + size c + branchListSize bs
end

@[inline] def arraySize (cs : Array Code) : Nat := listSize cs.toList
@[inline] def branchesSize (bs : Array (Name × Nat × Code)) : Nat := branchListSize bs.toList

theorem listSize_mem_lt {c : Code} {cs : List Code} (h : c ∈ cs) :
    c.size < listSize cs := by
  induction cs with
  | nil => contradiction
  | cons hd tl ih =>
    simp only [listSize]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem arraySize_elem_lt {cs : Array Code} {i : Nat} (hi : i < cs.size) :
    cs[i].size < arraySize cs :=
  listSize_mem_lt (Array.getElem_mem_toList hi)

theorem branchListSize_mem_lt {b : Name × Nat × Code} {bs : List (Name × Nat × Code)} (h : b ∈ bs) :
    b.2.2.size < branchListSize bs := by
  induction bs with
  | nil => contradiction
  | cons hd tl ih =>
    rcases hd with ⟨_, _, c⟩
    simp only [branchListSize]
    rcases List.mem_cons.mp h with rfl | hmem
    · dsimp; omega
    · have := ih hmem; omega

theorem branchesSize_elem_lt {bs : Array (Name × Nat × Code)} {i : Nat} (hi : i < bs.size) :
    bs[i].2.2.size < branchesSize bs :=
  branchListSize_mem_lt (Array.getElem_mem_toList hi)

end Code

namespace WordKind

def unpackFields (k : WordKind) (n : Nat) : Array Value :=
  match k with
  | .fin => #[.nat n, .erased]
  | .bitvec => #[.word .fin n]
  | .u8 | .u16 | .u32 | .u64 => #[.word .bitvec n]
  | .i8 => #[.word .u8 n]
  | .i16 => #[.word .u16 n]
  | .i32 => #[.word .u32 n]
  | .i64 => #[.word .u64 n]

end WordKind

namespace Value

@[inline] def ofBool (b : Bool) : Value :=
  if b then .ctor ``Bool.true 1 #[] else .ctor ``Bool.false 0 #[]

def ofList (xs : List Value) : Value :=
  go xs.reverse (.ctor ``List.nil 0 #[])
where
  go : List Value → Value → Value
    | [], acc => acc
    | h :: t, acc => go t (.ctor ``List.cons 1 #[h, acc])

def toList? (v : Value) (limit : Nat := maxItems) : Option (Array Value) :=
  go limit v #[]
where
  go : Nat → Value → Array Value → Option (Array Value)
    | fuel, .ctor name _ fs, acc =>
      if name == ``List.nil && fs.isEmpty then
        some acc
      else
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          if h : name == ``List.cons && fs.size == 2 then
            have hsz : 2 = fs.size := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2).symm
            go fuel' (fs[1]'(hsz ▸ Nat.lt_succ_self 1)) (acc.push (fs[0]'(hsz ▸ Nat.zero_lt_succ 1)))
          else
            none
    | _, _, _ => none

mutual
def size : Value → Nat
  | .nat _ | .int _ | .word _ _ | .thunk _ | .erased | .stuck _ => 1
  | .quot v => 1 + size v
  | .ctor _ _ fs | .type _ fs | .fn _ _ fs => 1 + listSize fs.toList
  | .array _ ⟨root, tail, _, _⟩ => 1 + nodeSize root + listSize tail.toList

def listSize : List Value → Nat
  | [] => 1
  | v :: vs => 1 + size v + listSize vs

def nodeSize : PNode Value → Nat
  | .empty => 1
  | .leaf xs => 1 + listSize xs.toList
  | .node cs => 1 + nodeListSize cs.toList

def nodeListSize : List (PNode Value) → Nat
  | [] => 1
  | n :: ns => 1 + nodeSize n + nodeListSize ns
end

theorem listSize_mem_lt {v : Value} {vs : List Value} (h : v ∈ vs) :
    v.size < listSize vs := by
  induction vs with
  | nil => contradiction
  | cons hd tl ih =>
    simp only [listSize]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem array_elem_size_lt {fs : Array Value} {i : Nat} (hi : i < fs.size) :
    fs[i].size < 1 + listSize fs.toList := by
  have h := listSize_mem_lt (Array.getElem_mem_toList hi)
  omega

mutual
theorem nodeSize_mem_lt : ∀ {n : PNode Value} {v : Value}, v ∈ n.toList → v.size < nodeSize n
  | .empty, _, h => by simp [PNode.toList] at h
  | .leaf xs, _, h => by
    simp only [PNode.toList] at h
    have := listSize_mem_lt h
    simp only [nodeSize]; omega
  | .node cs, _, h => by
    simp only [PNode.toList] at h
    have := nodeListSize_mem_lt h
    simp only [nodeSize]; omega

theorem nodeListSize_mem_lt : ∀ {ns : List (PNode Value)} {v : Value},
    v ∈ PNode.listToList ns → v.size < nodeListSize ns
  | [], _, h => by simp [PNode.listToList] at h
  | c :: cs, _, h => by
    simp only [PNode.listToList, List.mem_append] at h
    simp only [nodeListSize]
    rcases h with hc | hcs
    · have := nodeSize_mem_lt hc; omega
    · have := nodeListSize_mem_lt hcs; omega
end

theorem parray_elem_size_lt {isVec : Bool} {xs : PArray Value} {i : Nat}
    (hi : i < xs.toList.length) :
    xs.toList[i].size < (Value.array isVec xs).size := by
  have hmem : xs.toList[i] ∈ xs.toList := List.getElem_mem hi
  cases xs with
  | mk root tail depth blocks =>
    simp only [PArray.toList, List.mem_append] at hmem
    simp only [Value.size, PArray.toList]
    rcases hmem with hr | ht
    · have := nodeSize_mem_lt hr; omega
    · have := listSize_mem_lt ht; omega

end Value

structure Decl where
  name      : Name := .anonymous
  numLevels : Nat  := 0
  arity     : Nat
  code      : Code
  deriving Inhabited

inductive ThunkCell where
  | uneval (code : Code) (env : Array Value)
  | blackhole
  | val (v : Value)
  deriving Inhabited

structure State where
  steps : Nat
  heap  : Array ThunkCell := #[]
  deriving Inhabited

end

end Lean.Kernel.VM
