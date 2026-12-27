/-
Extracted from cajal-technologies/talos at 33d92eb2ce0c90786dfc58ee9e590e3c74079024.
Adapted on 2026-12-27 for standalone Lean benchmarks.
SPDX-License-Identifier: AGPL-3.0-only
-/
module

import all Init.Data.Range.Basic

/-! Talos WebAssembly validation of well-formed and malformed modules. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Wasm.Simd

inductive Shape where
  | i8x16 | i16x8 | i32x4 | i64x2 | f32x4 | f64x2
deriving Repr, DecidableEq, Inhabited

def Shape.laneCount : Shape → Nat
  | .i8x16 => 16
  | .i16x8 => 8
  | .i32x4 => 4
  | .i64x2 => 2
  | .f32x4 => 4
  | .f64x2 => 2

inductive ICmp where
  | eq | ne | ltS | ltU | gtS | gtU | leS | leU | geS | geU
deriving Repr, DecidableEq, Inhabited

inductive FCmp where
  | eq | ne | lt | gt | le | ge
deriving Repr, DecidableEq, Inhabited

inductive UnOp where
  | not
  | intAbs (sh : Shape) | intNeg (sh : Shape)
  | popcnt                                   -- i8x16 only
  | fAbs (sh : Shape) | fNeg (sh : Shape) | fSqrt (sh : Shape)
  | fCeil (sh : Shape) | fFloor (sh : Shape) | fTrunc (sh : Shape)
  | fNearest (sh : Shape)

  | extend (dst : Shape) (high : Bool) (signed : Bool)

  | extaddPairwise (dst : Shape) (signed : Bool)
  | i32x4TruncSatF32x4 (signed : Bool)
  | i32x4TruncSatF64x2Zero (signed : Bool)
  | f32x4ConvertI32x4 (signed : Bool)
  | f64x2ConvertLowI32x4 (signed : Bool)
  | f32x4DemoteF64x2Zero
  | f64x2PromoteLowF32x4
deriving Repr, DecidableEq, Inhabited

inductive BinOp where
  | and | andnot | or | xor
  | swizzle                                  -- i8x16
  | add (sh : Shape) | sub (sh : Shape) | mul (sh : Shape)
  | addSat (sh : Shape) (signed : Bool) | subSat (sh : Shape) (signed : Bool)
  | minI (sh : Shape) (signed : Bool) | maxI (sh : Shape) (signed : Bool)
  | avgrU (sh : Shape)
  | q15mulrSatS                              -- i16x8

  | extmul (dst : Shape) (high : Bool) (signed : Bool)
  | dot                                      -- i32x4.dot_i16x8_s
  | dotI8                                    -- i16x8.relaxed_dot_i8x16_i7x16_s

  | narrow (dst : Shape) (signed : Bool)
  | cmp (sh : Shape) (op : ICmp)
  | fcmp (sh : Shape) (op : FCmp)
  | fAdd (sh : Shape) | fSub (sh : Shape) | fMul (sh : Shape) | fDiv (sh : Shape)
  | fMin (sh : Shape) | fMax (sh : Shape) | fPmin (sh : Shape) | fPmax (sh : Shape)
deriving Repr, DecidableEq, Inhabited

inductive TestOp where
  | anyTrue
  | allTrue (sh : Shape)
  | bitmask (sh : Shape)
deriving Repr, DecidableEq, Inhabited

inductive ShiftOp where
  | shl (sh : Shape)
  | shrS (sh : Shape)
  | shrU (sh : Shape)
deriving Repr, DecidableEq, Inhabited

end Wasm.Simd

namespace Wasm

structure Mem where
  pages : Nat
  bytes : Nat → UInt8
deriving Inhabited

instance : Repr Mem where
  reprPrec m _ := s!"Mem(pages={m.pages})"

inductive GcHeapType where
  | any | eq | i31 | structT | arrayT | noneT
  | func | noFunc | «extern» | noExtern
  | exn | noExn
  | concrete (typeIdx : Nat)
  | named (typeName : String)
deriving Repr, Inhabited, DecidableEq, BEq

inductive ValueType where
  | i32
  | i64
  | f32
  | f64
  | funcref
  | externref
  | v128
  | exnref

  | anyref

  | ref (nullable : Bool) (heap : GcHeapType)
deriving Repr, Inhabited, DecidableEq, BEq

inductive AnyRef where
  | i31    (n : UInt32)
  | struct (addr : Nat)
  | array  (addr : Nat)

  | host   (id : Nat)
deriving Repr, Inhabited, DecidableEq, BEq

inductive StorageType where
  | val    (vt : ValueType)
  | packed (bits : Nat)          -- 8 or 16
deriving Repr, Inhabited, DecidableEq, BEq

structure FieldType where
  storage : StorageType
  isMut   : Bool := false
deriving Repr, Inhabited, DecidableEq, BEq

inductive Value where
  | i32     (n : UInt32)
  | i64     (n : UInt64)

  | f32     (bits : UInt32)

  | f64     (bits : UInt64)

  | funcref (idx : Option Nat)

  | externref (idx : Option Nat)

  | v128 (bits : BitVec 128)

  | exnref (idx : Option Nat)

  | anyref (r : Option AnyRef)
deriving Repr, Inhabited, DecidableEq, BEq

inductive GcObject where
  | struct (typeIdx : Nat) (fields : List Value)
  | array  (typeIdx : Nat) (elems : List Value)
deriving Repr, Inhabited

def GcObject.typeIdx : GcObject → Nat
  | .struct t _ => t
  | .array  t _ => t

structure Globals where
  globals : List Value := []
deriving Repr, Inhabited

inductive CatchClause where
  | catch (tag label : Nat)
  | catchRef (tag label : Nat)
  | catchAll (label : Nat)
  | catchAllRef (label : Nat)
deriving Repr, Inhabited, DecidableEq

inductive GcOp where
  | refNullAny (staticType : ValueType := .anyref)
  | refI31                                       -- ref.i31
  | i31GetS                                      -- i31.get_s
  | i31GetU                                      -- i31.get_u
  | refEq                                        -- ref.eq
  | anyConvertExtern                             -- any.convert_extern
  | externConvertAny                             -- extern.convert_any
  | refTest (nullable : Bool) (ht : GcHeapType)  -- ref.test (ref null? ht)
  | refCast (nullable : Bool) (ht : GcHeapType)  -- ref.cast (ref null? ht)
  | brOnCast     (label : Nat) (nullable : Bool) (ht : GcHeapType)
  | brOnCastFail (label : Nat) (nullable : Bool) (ht : GcHeapType)
  | structNew        (typeIdx : Nat)
  | structNewDefault (typeIdx : Nat)
  | structGet        (typeIdx fieldIdx : Nat)
  | structGetS       (typeIdx fieldIdx : Nat)
  | structGetU       (typeIdx fieldIdx : Nat)
  | structSet        (typeIdx fieldIdx : Nat)
  | arrayNew         (typeIdx : Nat)
  | arrayNewDefault  (typeIdx : Nat)
  | arrayNewFixed    (typeIdx n : Nat)
  | arrayGet         (typeIdx : Nat)
  | arrayGetS        (typeIdx : Nat)
  | arrayGetU        (typeIdx : Nat)
  | arraySet         (typeIdx : Nat)
  | arrayLen
  | arrayFill        (typeIdx : Nat)
  | arrayCopy        (dstType srcType : Nat)
  | arrayNewData     (typeIdx dataIdx : Nat)
  | arrayNewElem     (typeIdx elemIdx : Nat)
  | arrayInitData    (typeIdx dataIdx : Nat)
  | arrayInitElem    (typeIdx elemIdx : Nat)
deriving Repr, Inhabited, DecidableEq

inductive Instruction where
  | localGet : Nat → Instruction
  | localSet : Nat → Instruction

  | localTee : Nat → Instruction
  | const    : UInt32 → Instruction
  | constI64 : UInt64 → Instruction

  | globalGet : Nat → Instruction  -- global.get i: push globals[i]
  | globalSet : Nat → Instruction  -- global.set i: pop and write to globals[i]

  | add | sub | mul
  | divU | divS | remU | remS

  | eqz | eq | ne
  | ltU | ltS | gtU | gtS | leU | leS | geU | geS

  | and | or | xor
  | shl | shrU | shrS | rotl | rotr
  | clz | ctz | popcnt

  | addI64 | subI64 | mulI64
  | divUI64 | divSI64 | remUI64 | remSI64

  | eqzI64 | eqI64 | neI64
  | ltUI64 | ltSI64 | gtUI64 | gtSI64 | leUI64 | leSI64 | geUI64 | geSI64

  | andI64 | orI64 | xorI64
  | shlI64 | shrUI64 | shrSI64 | rotlI64 | rotrI64
  | clzI64 | ctzI64 | popcntI64

  | wrapI64
  | extendSI32 | extendUI32
  | extend8S   | extend16S
  | extend8SI64 | extend16SI64 | extend32SI64

  | f32Const : UInt32 → Instruction
  | f64Const : UInt64 → Instruction

  | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign
  | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign

  | f32Abs | f32Neg | f32Sqrt | f32Ceil | f32Floor | f32Trunc | f32Nearest
  | f64Abs | f64Neg | f64Sqrt | f64Ceil | f64Floor | f64Trunc | f64Nearest

  | f32Eq | f32Ne | f32Lt | f32Gt | f32Le | f32Ge
  | f64Eq | f64Ne | f64Lt | f64Gt | f64Le | f64Ge

  | f32Load  : UInt32 → Instruction  -- f32.load:  4-byte load  → f32
  | f64Load  : UInt32 → Instruction  -- f64.load:  8-byte load  → f64
  | f32Store : UInt32 → Instruction  -- f32.store: 4-byte store
  | f64Store : UInt32 → Instruction  -- f64.store: 8-byte store

  | f32ConvertI32S | f32ConvertI32U | f32ConvertI64S | f32ConvertI64U
  | f64ConvertI32S | f64ConvertI32U | f64ConvertI64S | f64ConvertI64U

  | i32TruncF32S | i32TruncF32U | i32TruncF64S | i32TruncF64U
  | i64TruncF32S | i64TruncF32U | i64TruncF64S | i64TruncF64U

  | i32TruncSatF32S | i32TruncSatF32U | i32TruncSatF64S | i32TruncSatF64U
  | i64TruncSatF32S | i64TruncSatF32U | i64TruncSatF64S | i64TruncSatF64U

  | f32DemoteF64 | f64PromoteF32
  | i32ReinterpretF32 | i64ReinterpretF64 | f32ReinterpretI32 | f64ReinterpretI64

  | block : (paramArity resultArity : Nat) → List Instruction →
      (paramTypes resultTypes : List ValueType := []) → Instruction
  | loop  : (paramArity resultArity : Nat) → List Instruction →
      (paramTypes resultTypes : List ValueType := []) → Instruction
  | iff   : (paramArity resultArity : Nat) → List Instruction → List Instruction →
      (paramTypes resultTypes : List ValueType := []) → Instruction
  | br      : Nat → Instruction
  | br_if   : Nat → Instruction
  | brTable : List Nat → Nat → Instruction
  | ret     : Instruction
  | call    : Nat → Instruction

  | returnCall : Nat → Instruction
  | returnCallIndirect : (typeIdx tableIdx : Nat) → Instruction

  | throwI : (tagIdx : Nat) → Instruction
  | throwRef : Instruction
  | tryTable : (paramArity resultArity : Nat) → List CatchClause →
               List Instruction →
               (paramTypes resultTypes : List ValueType := []) → Instruction

  | callRef : (typeIdx : Nat) → Instruction
  | returnCallRef : (typeIdx : Nat) → Instruction
  | refAsNonNull : Instruction
  | brOnNull : Nat → Instruction
  | brOnNonNull : Nat → Instruction

  | callIndirect : (typeIdx tableIdx : Nat) → Instruction

  | refNull   : (staticType : ValueType := .funcref) → Instruction
  | refNullExtern : (staticType : ValueType := .externref) → Instruction
  | refNullExn : (staticType : ValueType := .exnref) → Instruction
  | refFunc   : Nat → Instruction  -- ref.func i:    push a reference to function `i`
  | refIsNull : Instruction        -- ref.is_null:   pop a ref, push i32 1 if null else 0

  | gc : GcOp → Instruction

  | tableGet  : Nat → Instruction  -- table.get t
  | tableSize : Nat → Instruction  -- table.size t

  | tableSet  : Nat → Instruction

  | tableGrow : Nat → Instruction

  | tableFill : Nat → Instruction

  | tableCopy : (dstIdx srcIdx : Nat) → Instruction

  | tableInit : (tableIdx elemIdx : Nat) → Instruction

  | elemDrop : Nat → Instruction

  | load8U  : UInt32 → Instruction  -- i32.load8_u:  zero-extend 1 byte  → i32
  | load8S  : UInt32 → Instruction  -- i32.load8_s:  sign-extend 1 byte  → i32
  | load16U : UInt32 → Instruction  -- i32.load16_u: zero-extend 2 bytes → i32
  | load16S : UInt32 → Instruction  -- i32.load16_s: sign-extend 2 bytes → i32
  | load32  : UInt32 → Instruction  -- i32.load:     full 32-bit load     → i32

  | store8  : UInt32 → Instruction  -- i32.store8:  write low 1 byte
  | store16 : UInt32 → Instruction  -- i32.store16: write low 2 bytes
  | store32 : UInt32 → Instruction  -- i32.store:   write 4 bytes

  | load64  : UInt32 → Instruction  -- i64.load:  8-byte load  → i64
  | store64 : UInt32 → Instruction  -- i64.store: 8-byte store

  | load8UI64  : UInt32 → Instruction  -- i64.load8_u:  zero-extend 1 byte → i64
  | load8SI64  : UInt32 → Instruction  -- i64.load8_s:  sign-extend 1 byte → i64
  | load16UI64 : UInt32 → Instruction  -- i64.load16_u: zero-extend 2 bytes → i64
  | load16SI64 : UInt32 → Instruction  -- i64.load16_s: sign-extend 2 bytes → i64
  | load32UI64 : UInt32 → Instruction  -- i64.load32_u: zero-extend 4 bytes → i64
  | load32SI64 : UInt32 → Instruction  -- i64.load32_s: sign-extend 4 bytes → i64

  | store8I64  : UInt32 → Instruction  -- i64.store8:  write low 1 byte
  | store16I64 : UInt32 → Instruction  -- i64.store16: write low 2 bytes
  | store32I64 : UInt32 → Instruction  -- i64.store32: write low 4 bytes

  | memorySize : Instruction              -- memory.size: push current pages as i32
  | memoryGrow : Instruction              -- memory.grow: pop delta i32; on success

  | memoryFill : Instruction

  | memoryCopy : Instruction

  | memoryInit : Nat → Instruction

  | dataDrop : Nat → Instruction

  | memOp : (memIdx : Nat) → Instruction → Instruction

  | memoryCopyBetween : (dstMem srcMem : Nat) → Instruction

  | vConst   : BitVec 128 → Instruction       -- v128.const
  | vUnOp    : Simd.UnOp → Instruction        -- v128 → v128
  | vBinOp   : Simd.BinOp → Instruction       -- v128 v128 → v128
  | vBitselect : Instruction                  -- v128 v128 v128 → v128
  | vTestOp  : Simd.TestOp → Instruction      -- v128 → i32
  | vShiftOp : Simd.ShiftOp → Instruction     -- v128 i32 → v128
  | vSplat   : Simd.Shape → Instruction       -- scalar → v128
  | vExtractLane : Simd.Shape → (signed : Bool) → (lane : Nat) → Instruction
  | vReplaceLane : Simd.Shape → (lane : Nat) → Instruction
  | vShuffle : List Nat → Instruction         -- i8x16.shuffle (16 lane indices)
  | vFma : Simd.Shape → (neg : Bool) → Instruction  -- v128³ → v128
  | vDotAdd : Instruction                           -- v128³ → v128
  | v128Load  : UInt32 → Instruction          -- v128.load: 16-byte load
  | v128Store : UInt32 → Instruction          -- v128.store: 16-byte store
  | v128LoadExt : (srcBits : Nat) → (signed : Bool) → UInt32 → Instruction
  | v128LoadSplat : (bits : Nat) → UInt32 → Instruction
  | v128LoadZero : (bits : Nat) → UInt32 → Instruction
  | v128LoadLane  : (bits lane : Nat) → UInt32 → Instruction
  | v128StoreLane : (bits lane : Nat) → UInt32 → Instruction

  | drop

  | select (resultTypes : Option (List ValueType) := none)
  | nop
  | unreachable
deriving Repr

abbrev Program := List Instruction

structure Function where
  params  : List ValueType := []
  locals  : List ValueType := []
  body    : Program

  results : List ValueType := []

  typeIdx : Option Nat := none
deriving Repr, Inhabited

structure Export where
  name    : String
  funcIdx : Nat
deriving Repr, Inhabited, DecidableEq

structure DataSegment where
  offset : Option UInt32
  bytes  : List UInt8

  memIdx : Nat := 0

  offsetType : Option ValueType := none

  offsetExprPresent : Bool := false

  offsetExpr : Program := []
deriving Repr, Inhabited

structure MemDecl where
  pagesMin : UInt32
  pagesMax : Option UInt32 := none
  data     : List DataSegment := []

  is64     : Bool := false
deriving Repr, Inhabited

structure GlobalDecl where
  init : Value

  declaredType : Option ValueType := none

  isMut : Bool := true

  sourceInit : Option Program := none

  initExpr : Program := []
deriving Repr, Inhabited

structure FuncType where
  params  : List ValueType := []
  results : List ValueType := []
deriving Repr, Inhabited, DecidableEq, BEq

inductive CompositeType where
  | func   (sig : FuncType)
  | struct (fields : List FieldType)
  | array  (elem : FieldType)
deriving Repr, Inhabited, DecidableEq, BEq

structure GcTypeDef where
  comp  : CompositeType

  sourceName : Option String := none
  super : Option Nat := none

  «final» : Bool := true

  recGroup : Option Nat := none
deriving Repr, Inhabited

structure TableDecl where
  min      : Nat
  max      : Option Nat := none
  elemType : ValueType  := .funcref

  is64     : Bool := false
deriving Repr, Inhabited

structure ImportDecl where
  «module» : String
  name     : String
  params   : List ValueType := []
  results  : List ValueType := []
deriving Repr, Inhabited, DecidableEq

structure ElementSegment where
  tableIdx : Option Nat := none
  offset   : Option Nat := none

  offsetType : Option ValueType := none
  offsetExprPresent : Bool := false

  elemType : Option ValueType := none

  declarative : Bool := false
  funcs    : List (Option Nat) := []

  exprs    : List Program := []

  offsetExpr : Program := []
deriving Repr, Inhabited

structure Module where
  funcs    : List Function
  exports  : List Export := []
  memory   : Option MemDecl := none

  extraMemories : List MemDecl := []

  dataWithoutMemory : Bool := false
  globals  : List GlobalDecl := []

  imports  : List ImportDecl := []

  startFunc : Option Nat := none

  types    : List FuncType := []

  gcTypes  : List GcTypeDef := []

  tables   : List TableDecl := []
  elements : List ElementSegment := []

  importedGlobals  : List (String × String) := []
  importedTables   : List (String × String) := []
  importedMemories : List (String × String) := []
  importedTags     : List (String × String) := []

  globalExports : List (String × Nat) := []
  tableExports  : List (String × Nat) := []
  memoryExports : List (String × Nat) := []
  tagExports    : List (String × Nat) := []

  tags : List FuncType := []
deriving Repr, Inhabited

abbrev TableInst : Type := List Value

structure Store (α : Type) where
  globals         : Globals

  globalIds       : List Nat := []

  functionIds     : List Nat := []
  mem             : Mem

  extraMems       : List Mem := []

  memoryCaps      : List Nat := []

  memoryIds       : List Nat := []
  dataSegments    : List (Option (List UInt8)) := []

  tables          : List TableInst := []

  tableIds        : List Nat := []

  elementSegments : List (Option (List (Option Nat))) := []

  elementValues   : List (Option (List Value)) := []

  tagIds          : List Nat := []

  exns            : List (Nat × List Value) := []

  gcHeap          : List GcObject := []
  host            : α
deriving Repr

def MemDecl.addressType (d : MemDecl) : ValueType :=
  if d.is64 then .i64 else .i32

def TableDecl.addressType (d : TableDecl) : ValueType :=
  if d.is64 then .i64 else .i32

def Module.funcSig? (m : Module) (i : Nat) : Option FuncType :=
  match m.imports[i]? with
  | some imp => some { params := imp.params, results := imp.results }
  | none     =>
    match m.funcs[i - m.imports.length]? with
    | some f => some { params := f.params, results := f.results }
    | none   => none

def Module.funcTypeIdx? (m : Module) (i : Nat) : Option Nat :=
  match m.imports[i]? with
  | some _ => none
  | none   => (m.funcs[i - m.imports.length]?).bind (·.typeIdx)

def Module.gcRecGroup (m : Module) (x : Nat) : List Nat :=
  match m.gcTypes[x]? with
  | some { recGroup := some g, .. } =>
    (List.range m.gcTypes.length).filter fun i =>
      match m.gcTypes[i]? with
      | some d => d.recGroup == some g
      | none   => false
  | _ => [x]

private def gcHeapTypeEquivWith
    (typeEquiv : Nat → Nat → Bool) : GcHeapType → GcHeapType → Bool
  | .concrete a, .concrete b => typeEquiv a b
  | a, b => a == b

private def gcValueTypeEquivWith
    (typeEquiv : Nat → Nat → Bool) : ValueType → ValueType → Bool
  | .ref nullableA heapA, .ref nullableB heapB =>
      nullableA == nullableB && gcHeapTypeEquivWith typeEquiv heapA heapB
  | a, b => a == b

private def gcStorageTypeEquivWith
    (typeEquiv : Nat → Nat → Bool) : StorageType → StorageType → Bool
  | .val a, .val b => gcValueTypeEquivWith typeEquiv a b
  | .packed a, .packed b => a == b
  | _, _ => false

private def gcFieldTypeEquivWith
    (typeEquiv : Nat → Nat → Bool) (a b : FieldType) : Bool :=
  a.isMut == b.isMut &&
  gcStorageTypeEquivWith typeEquiv a.storage b.storage

private def gcCompositeEquivWith
    (typeEquiv : Nat → Nat → Bool) : CompositeType → CompositeType → Bool
  | .func a, .func b =>
      a.params.length == b.params.length &&
      (a.params.zip b.params).all fun (x, y) =>
        gcValueTypeEquivWith typeEquiv x y
      &&
      a.results.length == b.results.length &&
      (a.results.zip b.results).all fun (x, y) =>
        gcValueTypeEquivWith typeEquiv x y
  | .struct a, .struct b =>
      a.length == b.length &&
      (a.zip b).all fun (x, y) => gcFieldTypeEquivWith typeEquiv x y
  | .array a, .array b => gcFieldTypeEquivWith typeEquiv a b
  | _, _ => false

def Module.gcTypeEquiv (m : Module) (a b : Nat) : Bool :=
  let rec go (fuel : Nat) (a b : Nat) : Bool :=
    a == b ||
    (let ga := m.gcRecGroup a
     let gb := m.gcRecGroup b
     ga.length == gb.length &&
     ga.idxOf a == gb.idxOf b &&
     (ga.zip gb).all fun (x, y) =>
       match m.gcTypes[x]?, m.gcTypes[y]? with
       | some dx, some dy =>
         dx.final == dy.final &&
         gcCompositeEquivWith
           (fun px py =>
             match ga.idxOf? px, gb.idxOf? py with
             | some i, some j => i == j
             | none, none =>
                 match fuel with
                 | 0 => false
                 | f + 1 => go f px py
             | _, _ => false)
           dx.comp dy.comp &&
         (match dx.super, dy.super with
          | none, none => true
          | some px, some py =>
            (match ga.idxOf? px, gb.idxOf? py with
             | some i, some j => i == j
             | none, none =>
               (match fuel with
                | 0     => false
                | f + 1 => go f px py)
             | _, _ => false)
          | _, _ => false)
       | _, _ => false)
  go m.gcTypes.length a b

def Module.gcTypeSubtype (m : Module) (a b : Nat) : Bool :=
  let rec go (fuel x : Nat) : Bool :=
    if m.gcTypeEquiv x b then true
    else match fuel with
      | 0      => false
      | f + 1  => match m.gcTypes[x]? with
        | some d => match d.super with
          | some p => go f p
          | none   => false
        | none   => false
  go m.gcTypes.length a

def Module.gcComposite? (m : Module) (i : Nat) : Option CompositeType :=
  (m.gcTypes[i]?).map (·.comp)

def Module.structFields? (m : Module) (i : Nat) : Option (List FieldType) :=
  match m.gcComposite? i with
  | some (.struct fs) => some fs
  | _                 => none

def Module.structField? (m : Module) (i f : Nat) : Option FieldType :=
  (m.structFields? i).bind (·[f]?)

def Module.arrayElem? (m : Module) (i : Nat) : Option FieldType :=
  match m.gcComposite? i with
  | some (.array ft) => some ft
  | _                => none

def CompositeType.structSubtype : CompositeType → CompositeType → Bool
  | .struct af, .struct bf =>
    af.length ≥ bf.length &&
    (List.range bf.length).all fun i => match af[i]?, bf[i]? with
      | some x, some y => x.storage == y.storage && x.isMut == y.isMut
      | _, _ => false
  | .array ae, .array be => ae.storage == be.storage && ae.isMut == be.isMut
  | .func a, .func b => a.params == b.params && a.results == b.results
  | _, _ => false

def Program.allInstrs (p : Program) : List Instruction :=
  p.attach.flatMap fun ⟨i, _⟩ => i :: match i with
    | .block _ _ body _ _ | .loop _ _ body _ _ => Program.allInstrs body
    | .iff _ _ thn els _ _ => Program.allInstrs thn ++ Program.allInstrs els
    | .tryTable _ _ _ body _ _ => Program.allInstrs body
    | _ => []
termination_by sizeOf p
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem (by assumption : _ ∈ p)
    simp_all
    omega

def Instruction.gcTypeRefs : Instruction → List Nat
  | .gc op => match op with
    | .refNullAny _ => []
    | .structNew t | .structNewDefault t
    | .arrayNew t | .arrayNewDefault t | .arrayNewFixed t _
    | .arrayGet t | .arrayGetS t | .arrayGetU t | .arraySet t
    | .arrayFill t | .arrayNewData t _ | .arrayInitData t _
    | .arrayNewElem t _ | .arrayInitElem t _ => [t]
    | .structGet t _ | .structGetS t _ | .structGetU t _ | .structSet t _ => [t]
    | .arrayCopy a b => [a, b]
    | .refTest _ (.concrete t) | .refCast _ (.concrete t)
    | .brOnCast _ _ (.concrete t) | .brOnCastFail _ _ (.concrete t) => [t]
    | _ => []
  | _ => []

def Module.memoryDecl? (m : Module) (index : Nat) : Option MemDecl :=
  if index = 0 then m.memory else m.extraMemories[index - 1]?

def Module.dataSegmentCount (m : Module) : Nat :=
  match m.memory with
  | some memory => memory.data.length
  | none => 0

def Instruction.isScalarMemoryAccess : Instruction → Bool
  | .load8U _ | .load8S _ | .load16U _ | .load16S _ | .load32 _
  | .store8 _ | .store16 _ | .store32 _
  | .load64 _ | .store64 _
  | .load8UI64 _ | .load8SI64 _ | .load16UI64 _ | .load16SI64 _
  | .load32UI64 _ | .load32SI64 _
  | .store8I64 _ | .store16I64 _ | .store32I64 _
  | .f32Load _ | .f64Load _ | .f32Store _ | .f64Store _ => true
  | _ => false

def Instruction.isSimdMemoryAccess : Instruction → Bool
  | .v128Load _ | .v128Store _
  | .v128LoadExt _ _ _ | .v128LoadSplat _ _ | .v128LoadZero _ _
  | .v128LoadLane _ _ _ | .v128StoreLane _ _ _ => true
  | _ => false

def Instruction.checkBulkMemoryRefs
    (m : Module) : Instruction → Except String Unit
  | .memorySize | .memoryGrow | .memoryFill | .memoryCopy =>
      if (m.memoryDecl? 0).isNone then .error "unknown memory"
      else .ok ()
  | .memoryInit dataIndex =>
      if (m.memoryDecl? 0).isNone then .error "unknown memory"
      else if dataIndex ≥ m.dataSegmentCount then .error "unknown data segment"
      else .ok ()
  | .dataDrop dataIndex =>
      if dataIndex ≥ m.dataSegmentCount then .error "unknown data segment"
      else .ok ()
  | .memOp memoryIndex (.memoryInit dataIndex) =>
      if (m.memoryDecl? memoryIndex).isNone then .error "unknown memory"
      else if dataIndex ≥ m.dataSegmentCount then .error "unknown data segment"
      else .ok ()
  | .memOp memoryIndex .memoryFill =>
      if (m.memoryDecl? memoryIndex).isNone then .error "unknown memory"
      else .ok ()
  | .memOp memoryIndex .memoryCopy =>
      if (m.memoryDecl? memoryIndex).isNone then .error "unknown memory"
      else .ok ()
  | .memOp memoryIndex .memorySize =>
      if (m.memoryDecl? memoryIndex).isNone then .error "unknown memory"
      else .ok ()
  | .memOp memoryIndex .memoryGrow =>
      if (m.memoryDecl? memoryIndex).isNone then .error "unknown memory"
      else .ok ()
  | .memOp memoryIndex operation =>
      if operation.isScalarMemoryAccess || operation.isSimdMemoryAccess then
        if (m.memoryDecl? memoryIndex).isNone then .error "unknown memory"
        else .ok ()
      else .ok ()
  | operation =>
      if operation.isScalarMemoryAccess || operation.isSimdMemoryAccess then
        if (m.memoryDecl? 0).isNone then .error "unknown memory"
        else .ok ()
      else .ok ()

def Instruction.checkSelectAnnotation : Instruction → Except String Unit
  | .select (some [_]) => .ok ()
  | .select (some _) => .error "invalid result arity"
  | _ => .ok ()

def Instruction.checkSimdImmediates : Instruction → Except String Unit
  | .vExtractLane shape _ lane | .vReplaceLane shape lane =>
      if lane ≥ shape.laneCount then .error "invalid lane index" else .ok ()
  | .v128LoadLane bits lane _ | .v128StoreLane bits lane _ =>
      if bits = 0 || 128 % bits != 0 || lane ≥ 128 / bits then
        .error "invalid lane index"
      else
        .ok ()
  | .vShuffle indices =>
      if indices.length != 16 || indices.any (· ≥ 32) then
        .error "invalid lane index"
      else
        .ok ()
  | _ => .ok ()

def Module.tableDecl? (m : Module) (index : Nat) : Option TableDecl :=
  m.tables[index]?

def Module.elementSegmentCount (m : Module) : Nat :=
  m.elements.length

def Instruction.checkTableSegmentRefs
    (m : Module) : Instruction → Except String Unit
  | .tableGet tableIndex | .tableSet tableIndex | .tableSize tableIndex
  | .tableGrow tableIndex | .tableFill tableIndex =>
      if (m.tableDecl? tableIndex).isNone then .error "unknown table"
      else .ok ()
  | .tableCopy destinationTableIndex sourceTableIndex =>
      if (m.tableDecl? destinationTableIndex).isNone then
        .error "unknown table"
      else if (m.tableDecl? sourceTableIndex).isNone then
        .error "unknown table"
      else .ok ()
  | .tableInit tableIndex elementIndex =>
      if (m.tableDecl? tableIndex).isNone then .error "unknown table"
      else if elementIndex ≥ m.elementSegmentCount then
        .error "unknown element segment"
      else .ok ()
  | .elemDrop elementIndex =>
      if elementIndex ≥ m.elementSegmentCount then
        .error "unknown element segment"
      else .ok ()
  | _ => .ok ()

def Instruction.checkGlobalRefs
    (m : Module) : Instruction → Except String Unit
  | .globalGet index =>
      if m.globals[index]?.isNone then .error "unknown global" else .ok ()
  | .globalSet index =>
      match m.globals[index]? with
      | none => .error "unknown global"
      | some global =>
        if global.isMut then .ok () else .error "immutable global"
  | _ => .ok ()

def Instruction.checkLocalRefs
    (localCount : Nat) : Instruction → Except String Unit
  | .localGet index | .localSet index | .localTee index =>
      if index ≥ localCount then .error "unknown local" else .ok ()
  | _ => .ok ()

def Program.declaresFunctionRef (program : Program) (functionIndex : Nat) : Bool :=
  program.allInstrs.any fun
    | .refFunc index => index == functionIndex
    | _ => false

def Module.functionRefDeclared (m : Module) (functionIndex : Nat) : Bool :=
  m.exports.any (·.funcIdx == functionIndex) ||
  (m.globals.any fun global =>
    global.sourceInit.any (·.declaresFunctionRef functionIndex)) ||
  (m.elements.any fun segment =>
    segment.funcs.any (· == some functionIndex) ||
    segment.exprs.any (·.declaresFunctionRef functionIndex))

def Instruction.checkFunctionRefs
    (m : Module) : Instruction → Except String Unit
  | .call functionIndex | .returnCall functionIndex =>
      if (m.funcSig? functionIndex).isNone then .error "unknown function"
      else .ok ()
  | .refFunc functionIndex =>
      if (m.funcSig? functionIndex).isNone then .error "unknown function"
      else if !m.functionRefDeclared functionIndex then
        .error "undeclared function reference"
      else .ok ()
  | .callIndirect typeIndex tableIndex
  | .returnCallIndirect typeIndex tableIndex =>
      if m.types[typeIndex]?.isNone then .error "unknown type"
      else if (m.tableDecl? tableIndex).isNone then .error "unknown table"
      else .ok ()
  | .callRef typeIndex | .returnCallRef typeIndex =>
      if m.types[typeIndex]?.isNone then .error "unknown type"
      else .ok ()
  | _ => .ok ()

def Module.checkStart (m : Module) : Except String Unit :=
  match m.startFunc with
  | none => .ok ()
  | some index =>
      match m.funcSig? index with
      | none => .error "unknown function"
      | some signature =>
          if !signature.params.isEmpty || !signature.results.isEmpty then
            .error "start function"
          else
            .ok ()

def Module.checkInterface (m : Module) : Except String Unit := do
  for item in m.exports do
    if (m.funcSig? item.funcIdx).isNone then throw "unknown function"
  for (_, index) in m.globalExports do
    if m.globals[index]?.isNone then throw "unknown global"
  for (_, index) in m.tableExports do
    if (m.tableDecl? index).isNone then throw "unknown table"
  for (_, index) in m.memoryExports do
    if (m.memoryDecl? index).isNone then throw "unknown memory"
  for (_, index) in m.tagExports do
    if m.tags[index]?.isNone then throw "unknown tag"
  let names :=
    m.exports.map (·.name) ++
    m.globalExports.map (·.1) ++
    m.tableExports.map (·.1) ++
    m.memoryExports.map (·.1) ++
    m.tagExports.map (·.1)
  if _h : names.Nodup then pure () else throw "duplicate export name"
  m.checkStart

def DataSegment.checkMemoryRef
    (m : Module) (segment : DataSegment) : Except String Unit :=
  match segment.offset with
  | none => .ok ()
  | some _ =>
      if (m.memoryDecl? segment.memIdx).isNone then .error "unknown memory"
      else .ok ()

def ElementSegment.checkTableRef
    (m : Module) (segment : ElementSegment) : Except String Unit :=
  match segment.offset with
  | none => .ok ()
  | some _ =>
      match segment.tableIdx with
      | none => .error "unknown table"
      | some index =>
          if (m.tableDecl? index).isNone then .error "unknown table" else .ok ()

def Program.isConstExpr (p : Program) : Bool :=
  p.all fun i => match i with
    | .const _ | .constI64 _ | .f32Const _ | .f64Const _ | .vConst _
    | .refNull _ | .refNullExtern _ | .refNullExn _ | .refFunc _ => true
    | .globalGet _ => true
    | .add | .sub | .mul | .addI64 | .subI64 | .mulI64 => true
    | .gc g => match g with
      | .refI31 | .refNullAny _ | .structNew _ | .structNewDefault _
      | .arrayNew _ | .arrayNewDefault _ | .arrayNewFixed _ _ => true
      | _ => false
    | _ => false

def Program.checkBranchDepth
    (labels : Nat) (program : Program) : Except String Unit := do
  for _h : instruction in program do
    match hi : instruction with
    | .block _ _ body _ _ | .loop _ _ body _ _ =>
        Program.checkBranchDepth (labels + 1) body
    | .iff _ _ thenBody elseBody _ _ =>
        Program.checkBranchDepth (labels + 1) thenBody
        Program.checkBranchDepth (labels + 1) elseBody
    | .tryTable _ _ _ body _ _ =>
        Program.checkBranchDepth (labels + 1) body
    | .br depth | .br_if depth
    | .brOnNull depth | .brOnNonNull depth =>
        if depth > labels then throw "unknown label"
    | .brTable targets defaultTarget =>
        if defaultTarget > labels || targets.any (· > labels) then
          throw "unknown label"
    | .gc (.brOnCast depth _ _) | .gc (.brOnCastFail depth _ _) =>
        if depth > labels then throw "unknown label"
    | _ => pure ()
termination_by sizeOf program
decreasing_by
  all_goals
    have h := List.sizeOf_lt_of_mem _h
    simp_all
    omega

def Module.resolveHeapType (m : Module) : GcHeapType → GcHeapType
  | .named name =>
      match m.gcTypes.findIdx? (·.sourceName = some name) with
      | some index => .concrete index
      | none => .named name
  | heap => heap

def Module.heapSubtype (m : Module) (actual expected : GcHeapType) : Bool :=
  let actual := m.resolveHeapType actual
  let expected := m.resolveHeapType expected
  if actual == expected then true else
  match actual, expected with
  | .noFunc, .func | .noExtern, .extern | .noExn, .exn => true
  | .noneT, .any | .noneT, .eq | .noneT, .i31
  | .noneT, .structT | .noneT, .arrayT | .noneT, .concrete _ => true
  | .i31, .eq | .i31, .any => true
  | .structT, .eq | .structT, .any
  | .arrayT, .eq | .arrayT, .any => true
  | .eq, .any => true
  | .concrete source, .concrete target => m.gcTypeSubtype source target
  | .concrete source, expected =>
      match m.gcComposite? source, expected with
      | some (.func _), .func => true
      | some (.struct _), .structT | some (.struct _), .eq
      | some (.struct _), .any => true
      | some (.array _), .arrayT | some (.array _), .eq
      | some (.array _), .any => true
      | _, _ => false
  | _, _ => false

def ValueType.reference? : ValueType → Option (Bool × GcHeapType)
  | .funcref => some (true, .func)
  | .externref => some (true, .extern)
  | .exnref => some (true, .exn)
  | .anyref => some (true, .any)
  | .ref nullable heap => some (nullable, heap)
  | _ => none

def Module.vtCompat (m : Module) (actual expected : ValueType) : Bool :=
  match actual, expected with
  | .i32, .i32 | .i64, .i64 | .f32, .f32 | .f64, .f64 | .v128, .v128 => true
  | actual, expected =>
      match actual.reference?, expected.reference? with
      | some (actualNullable, actualHeap),
          some (expectedNullable, expectedHeap) =>
          (!actualNullable || expectedNullable) &&
            m.heapSubtype actualHeap expectedHeap
      | _, _ => false

def Instruction.checkIndirectCallTable (m : Module) : Instruction → Except String Unit
  | .callIndirect _ tableIndex | .returnCallIndirect _ tableIndex =>
      match m.tableDecl? tableIndex with
      | some table =>
          let typesOnlyFunc := match table.elemType.reference? with
            | some (_, .concrete index) =>
                (m.gcComposite? index).isNone && (m.types[index]?).isSome
            | _ => false
          if typesOnlyFunc || m.vtCompat table.elemType .funcref then .ok ()
          else .error "type mismatch"
      | none => .ok ()
  | _ => .ok ()

abbrev CheckedType := Option ValueType

structure CheckState where

  stack : List CheckedType

  unreachable : Bool := false

  transfers : List Nat := []

  initialized : List Nat

def checkedCompat (m : Module) (actual : CheckedType)
    (expected : ValueType) : Bool :=
  match actual with
  | none => true
  | some valueType => m.vtCompat valueType expected

def resultTypesCompat (m : Module)
    (actual expected : List ValueType) : Bool :=
  actual.length = expected.length &&
    (actual.zip expected).all fun pair => m.vtCompat pair.1 pair.2

def checkedIsRef : CheckedType → Bool
  | none => true
  | some .funcref | some .externref | some .anyref | some .exnref
  | some (.ref _ _) => true
  | some _ => false

def checkedNonNull : CheckedType → CheckedType
  | none => none
  | some valueType =>
    match valueType.reference? with
    | some (_, heapType) => some (.ref false heapType)
    | none => some valueType

def ValueType.isDefaultable : ValueType → Bool
  | .ref false _ => false
  | _ => true

def CheckState.initialize (state : CheckState) (index : Nat) : CheckState :=
  if state.initialized.contains index then state
  else { state with initialized := index :: state.initialized }

def CheckState.popExpected
    (m : Module) (state : CheckState)
    (expected : ValueType) : Except String CheckState :=
  match state.stack with
  | actual :: rest =>
      if checkedCompat m actual expected then
        .ok { state with stack := rest }
      else
        .error "type mismatch"
  | [] =>
      if state.unreachable then .ok state else .error "type mismatch"

def CheckState.popAny
    (state : CheckState) : Except String (CheckedType × CheckState) :=
  match state.stack with
  | actual :: rest => .ok (actual, { state with stack := rest })
  | [] =>
      if state.unreachable then .ok (none, state)
      else .error "type mismatch"

def CheckState.popAnyN
    (count : Nat) (state : CheckState) :
    Except String (List CheckedType × CheckState) := do
  let mut current := state
  let mut popped := []
  for _ in [0:count] do
    let (valueType, next) ← current.popAny
    popped := popped ++ [valueType]
    current := next
  return (popped, current)

def CheckState.applySig
    (m : Module) (state : CheckState)
    (signature : List ValueType × List ValueType) :
    Except String CheckState := do
  let mut current := state
  for expected in signature.1 do
    current ← current.popExpected m expected
  return { current with
    stack := signature.2.reverse.map some ++ current.stack }

def CheckState.requireArity
    (state : CheckState) (arity : Nat) : Except String (List CheckedType) :=
  if state.unreachable then
    if state.stack.length > arity then
      .error "type mismatch"
    else
      .ok (state.stack ++ List.replicate (arity - state.stack.length) none)
  else if state.stack.length = arity then
    .ok state.stack
  else
    .error "type mismatch"

abbrev LabelType := Nat × Option (List ValueType)

def CheckState.branchTo
    (m : Module) (state : CheckState)
    (labels : List LabelType) (depth : Nat) :
    Except String CheckState := do
  let some (arity, types?) := labels[depth]?
    | throw "unknown label"
  let _checked ← match types? with
    | some types => state.applySig m (types.reverse, [])
    | none => state.popAnyN arity |>.map (·.2)
  return { state with
    stack := []
    unreachable := true
    transfers := depth :: state.transfers }

def CheckState.requireTypes
    (m : Module) (state : CheckState) (types : List ValueType) :
    Except String (List CheckedType) := do
  let actual ← state.requireArity types.length
  for (actualType, expectedType) in actual.zip types.reverse do
    if !checkedCompat m actualType expectedType then throw "type mismatch"
  return types.reverse.map some

def declaredTypes?
    (arity : Nat) (types : List ValueType) : Option (List ValueType) :=
  if types.length = arity then some types else none

def lowerTransfers (transfers : List Nat) : List Nat :=
  transfers.filterMap fun
    | 0 => none
    | depth + 1 => some depth

def StorageType.vt : StorageType → ValueType
  | .val vt   => vt
  | .packed _ => .i32

def Value.toValueType : Value → ValueType
  | .i32 _       => .i32
  | .i64 _       => .i64
  | .f32 _       => .f32
  | .f64 _       => .f64
  | .v128 _      => .v128
  | .funcref _   => .funcref
  | .externref _ => .externref
  | .exnref _    => .exnref
  | .anyref _    => .anyref

def GlobalDecl.valueType (global : GlobalDecl) : ValueType :=
  global.declaredType.getD global.init.toValueType

def Instruction.scalarMemorySig
    (addressType : ValueType) : Instruction →
      Option (List ValueType × List ValueType)
  | .load8U _ | .load8S _ | .load16U _ | .load16S _ | .load32 _ =>
      some ([addressType], [.i32])
  | .store8 _ | .store16 _ | .store32 _ =>
      some ([.i32, addressType], [])
  | .load64 _
  | .load8UI64 _ | .load8SI64 _ | .load16UI64 _ | .load16SI64 _
  | .load32UI64 _ | .load32SI64 _ =>
      some ([addressType], [.i64])
  | .store64 _ | .store8I64 _ | .store16I64 _ | .store32I64 _ =>
      some ([.i64, addressType], [])
  | .f32Load _ => some ([addressType], [.f32])
  | .f64Load _ => some ([addressType], [.f64])
  | .f32Store _ => some ([.f32, addressType], [])
  | .f64Store _ => some ([.f64, addressType], [])
  | _ => none

def Simd.Shape.scalarType : Simd.Shape → ValueType
  | .i8x16 | .i16x8 | .i32x4 => .i32
  | .i64x2 => .i64
  | .f32x4 => .f32
  | .f64x2 => .f64

def Instruction.simdMemorySig
    (addressType : ValueType) : Instruction →
      Option (List ValueType × List ValueType)
  | .v128Load _ | .v128LoadExt _ _ _
  | .v128LoadSplat _ _ | .v128LoadZero _ _ =>
      some ([addressType], [.v128])
  | .v128Store _ => some ([.v128, addressType], [])
  | .v128LoadLane _ _ _ =>
      some ([.v128, addressType], [.v128])
  | .v128StoreLane _ _ _ =>
      some ([.v128, addressType], [])
  | _ => none

def Instruction.straightSig (m : Module) (locals : List ValueType)
    : Instruction → Option (List ValueType × List ValueType)
  | .const _    => some ([], [.i32])
  | .constI64 _ => some ([], [.i64])
  | .f32Const _ => some ([], [.f32])
  | .f64Const _ => some ([], [.f64])
  | .localGet i => (locals[i]?).map fun t => ([], [t])
  | .localSet i => (locals[i]?).map fun t => ([t], [])
  | .localTee i => (locals[i]?).map fun t => ([t], [t])
  | .globalGet i => (m.globals[i]?).map fun g => ([], [g.valueType])
  | .globalSet i => (m.globals[i]?).map fun g => ([g.valueType], [])
  | .drop => none   -- polymorphic operand; skip rather than guess
  | .add | .sub | .mul | .divU | .divS | .remU | .remS
  | .and | .or | .xor | .shl | .shrU | .shrS | .rotl | .rotr =>
    some ([.i32, .i32], [.i32])
  | .eqz => some ([.i32], [.i32])
  | .clz | .ctz | .popcnt => some ([.i32], [.i32])
  | .eq | .ne | .ltU | .ltS | .gtU | .gtS | .leU | .leS | .geU | .geS =>
    some ([.i32, .i32], [.i32])
  | .addI64 | .subI64 | .mulI64
  | .divUI64 | .divSI64 | .remUI64 | .remSI64
  | .andI64 | .orI64 | .xorI64
  | .shlI64 | .shrUI64 | .shrSI64 | .rotlI64 | .rotrI64 =>
    some ([.i64, .i64], [.i64])
  | .eqzI64 => some ([.i64], [.i32])
  | .eqI64 | .neI64
  | .ltUI64 | .ltSI64 | .gtUI64 | .gtSI64
  | .leUI64 | .leSI64 | .geUI64 | .geSI64 =>
    some ([.i64, .i64], [.i32])
  | .clzI64 | .ctzI64 | .popcntI64 => some ([.i64], [.i64])
  | .wrapI64 => some ([.i64], [.i32])
  | .extendSI32 | .extendUI32 => some ([.i32], [.i64])
  | .extend8S | .extend16S => some ([.i32], [.i32])
  | .extend8SI64 | .extend16SI64 | .extend32SI64 =>
    some ([.i64], [.i64])
  | .f32Add | .f32Sub | .f32Mul | .f32Div
  | .f32Min | .f32Max | .f32Copysign =>
    some ([.f32, .f32], [.f32])
  | .f64Add | .f64Sub | .f64Mul | .f64Div
  | .f64Min | .f64Max | .f64Copysign =>
    some ([.f64, .f64], [.f64])
  | .f32Abs | .f32Neg | .f32Sqrt | .f32Ceil
  | .f32Floor | .f32Trunc | .f32Nearest =>
    some ([.f32], [.f32])
  | .f64Abs | .f64Neg | .f64Sqrt | .f64Ceil
  | .f64Floor | .f64Trunc | .f64Nearest =>
    some ([.f64], [.f64])
  | .f32Eq | .f32Ne | .f32Lt | .f32Gt | .f32Le | .f32Ge =>
    some ([.f32, .f32], [.i32])
  | .f64Eq | .f64Ne | .f64Lt | .f64Gt | .f64Le | .f64Ge =>
    some ([.f64, .f64], [.i32])
  | .f32ConvertI32S | .f32ConvertI32U => some ([.i32], [.f32])
  | .f32ConvertI64S | .f32ConvertI64U => some ([.i64], [.f32])
  | .f64ConvertI32S | .f64ConvertI32U => some ([.i32], [.f64])
  | .f64ConvertI64S | .f64ConvertI64U => some ([.i64], [.f64])
  | .i32TruncF32S | .i32TruncF32U
  | .i32TruncSatF32S | .i32TruncSatF32U =>
    some ([.f32], [.i32])
  | .i32TruncF64S | .i32TruncF64U
  | .i32TruncSatF64S | .i32TruncSatF64U =>
    some ([.f64], [.i32])
  | .i64TruncF32S | .i64TruncF32U
  | .i64TruncSatF32S | .i64TruncSatF32U =>
    some ([.f32], [.i64])
  | .i64TruncF64S | .i64TruncF64U
  | .i64TruncSatF64S | .i64TruncSatF64U =>
    some ([.f64], [.i64])
  | .f32DemoteF64 => some ([.f64], [.f32])
  | .f64PromoteF32 => some ([.f32], [.f64])
  | .i32ReinterpretF32 => some ([.f32], [.i32])
  | .i64ReinterpretF64 => some ([.f64], [.i64])
  | .f32ReinterpretI32 => some ([.i32], [.f32])
  | .f64ReinterpretI64 => some ([.i64], [.f64])
  | .vConst _ => some ([], [.v128])
  | .vUnOp _ => some ([.v128], [.v128])
  | .vBinOp _ => some ([.v128, .v128], [.v128])
  | .vBitselect | .vFma _ _ | .vDotAdd =>
      some ([.v128, .v128, .v128], [.v128])
  | .vTestOp _ => some ([.v128], [.i32])
  | .vShiftOp _ => some ([.i32, .v128], [.v128])
  | .vSplat shape => some ([shape.scalarType], [.v128])
  | .vExtractLane shape _ _ =>
      some ([.v128], [shape.scalarType])
  | .vReplaceLane shape _ =>
      some ([shape.scalarType, .v128], [.v128])
  | .vShuffle _ => some ([.v128, .v128], [.v128])
  | .tableGet tableIndex =>
    (m.tableDecl? tableIndex).map fun table =>
      ([table.addressType], [table.elemType])
  | .tableSet tableIndex =>
    (m.tableDecl? tableIndex).map fun table =>
      ([table.elemType, table.addressType], [])
  | .tableSize tableIndex =>
    (m.tableDecl? tableIndex).map fun table =>
      ([], [table.addressType])
  | .tableGrow tableIndex =>
    (m.tableDecl? tableIndex).map fun table =>
      let addressType := table.addressType
      ([addressType, table.elemType], [addressType])
  | .tableFill tableIndex =>
    (m.tableDecl? tableIndex).map fun table =>
      let addressType := table.addressType
      ([addressType, table.elemType, addressType], [])
  | .tableCopy destinationTableIndex sourceTableIndex =>
    (m.tableDecl? destinationTableIndex).bind fun destinationTable =>
      (m.tableDecl? sourceTableIndex).map fun sourceTable =>
        let destinationType := destinationTable.addressType
        let sourceType := sourceTable.addressType
        let lengthType : ValueType :=
          if destinationTable.is64 && sourceTable.is64 then .i64 else .i32
        ([lengthType, sourceType, destinationType], [])
  | .call functionIndex =>
    (m.funcSig? functionIndex).map fun signature =>
      (signature.params.reverse, signature.results)
  | .callIndirect typeIndex tableIndex =>
    (m.types[typeIndex]?).bind fun signature =>
      (m.tableDecl? tableIndex).map fun table =>
        let selectorType := table.addressType
        (selectorType :: signature.params.reverse, signature.results)
  | .callRef typeIndex =>
    (m.types[typeIndex]?).map fun signature =>
      (.ref true (.concrete typeIndex) ::
        signature.params.reverse, signature.results)
  | .refNull staticType => some ([], [staticType])
  | .refNullExtern staticType => some ([], [staticType])
  | .refNullExn staticType => some ([], [staticType])
  | .refFunc functionIndex =>
      some ([], [
        match m.funcTypeIdx? functionIndex with
        | some typeIndex => .ref false (.concrete typeIndex)
        | none => .funcref])
  | .tableInit tableIndex _ =>
    (m.tableDecl? tableIndex).map fun table =>
      ([.i32, .i32, table.addressType], [])
  | .elemDrop _ => some ([], [])
  | .memorySize =>
    m.memory.map fun memory =>
      let addressType := memory.addressType
      ([], [addressType])
  | .memoryGrow =>
    m.memory.map fun memory =>
      let addressType := memory.addressType
      ([addressType], [addressType])
  | .memoryFill =>
    m.memory.map fun memory =>
      let addressType := memory.addressType
      ([addressType, .i32, addressType], [])
  | .memoryCopy =>
    m.memory.map fun memory =>
      let addressType := memory.addressType
      ([addressType, addressType, addressType], [])
  | .memoryInit _ =>
    m.memory.map fun memory =>
      ([.i32, .i32, memory.addressType], [])
  | .dataDrop _ => some ([], [])
  | .memOp memoryIndex (.memoryInit _) =>
    (m.memoryDecl? memoryIndex).map fun memory =>
      ([.i32, .i32, memory.addressType], [])
  | .memOp memoryIndex .memoryFill =>
    (m.memoryDecl? memoryIndex).map fun memory =>
      let addressType := memory.addressType
      ([addressType, .i32, addressType], [])
  | .memOp memoryIndex .memoryCopy =>
    (m.memoryDecl? memoryIndex).map fun memory =>
      let addressType := memory.addressType
      ([addressType, addressType, addressType], [])
  | .memOp memoryIndex .memorySize =>
    (m.memoryDecl? memoryIndex).map fun memory =>
      let addressType := memory.addressType
      ([], [addressType])
  | .memOp memoryIndex .memoryGrow =>
    (m.memoryDecl? memoryIndex).map fun memory =>
      let addressType := memory.addressType
      ([addressType], [addressType])
  | .memOp memoryIndex operation =>
    (m.memoryDecl? memoryIndex).bind fun memory =>
      let addressType := memory.addressType
      (operation.scalarMemorySig addressType).orElse fun _ =>
        operation.simdMemorySig addressType
  | .gc op => match op with
    | .refNullAny staticType => some ([], [staticType])
    | .refI31 => some ([.i32], [.ref false .i31])
    | .i31GetS | .i31GetU => some ([.anyref], [.i32])
    | .refEq => some ([.ref true .eq, .ref true .eq], [.i32])
    | .anyConvertExtern => some ([.externref], [.anyref])
    | .externConvertAny => some ([.anyref], [.externref])
    | .structGet t f | .structGetS t f | .structGetU t f =>
      (m.structField? t f).map fun ft =>
        ([.ref true (.concrete t)], [ft.storage.vt])
    | .structSet t f =>
      (m.structField? t f).map fun ft =>
        ([ft.storage.vt, .ref true (.concrete t)], [])
    | .structNew t =>
      (m.structFields? t).map fun fs =>
        ((fs.map (·.storage.vt)).reverse,
          [.ref false (.concrete t)])
    | .arrayGet t | .arrayGetS t | .arrayGetU t =>
      (m.arrayElem? t).map fun ft =>
        ([.i32, .ref true (.concrete t)], [ft.storage.vt])
    | .arraySet t =>
      (m.arrayElem? t).map fun ft =>
        ([ft.storage.vt, .i32, .ref true (.concrete t)], [])
    | .arrayLen => some ([.anyref], [.i32])
    | .arrayNewDefault t =>
      (m.arrayElem? t).map fun _ =>
        ([.i32], [.ref false (.concrete t)])
    | .arrayNew t =>
      (m.arrayElem? t).map fun ft =>
        ([.i32, ft.storage.vt], [.ref false (.concrete t)])
    | .arrayCopy destinationType sourceType =>
      some
        ([.i32, .i32, .ref true (.concrete sourceType), .i32,
          .ref true (.concrete destinationType)], [])
    | _ => none
  | operation =>
    m.memory.bind fun memory =>
      let addressType := memory.addressType
      (operation.scalarMemorySig addressType).orElse fun _ =>
        operation.simdMemorySig addressType

def Program.checkTypes
    (m : Module) (locals functionResults : List ValueType)
    (labels : List LabelType) (program : Program) (state : CheckState) :
    Except String (Option CheckState) := do
  match program with
  | [] => return some state
  | instruction :: rest =>
    let next? ← match instruction with
      | .nop => pure (some state)
      | .unreachable =>
          pure (some { state with stack := [], unreachable := true })
      | .drop => do
          let (_, next) ← state.popAny
          pure (some next)
      | .select resultTypes => do
          let afterCondition ← state.popExpected m .i32
          match resultTypes with
          | some [selectType] =>
              let afterOperands ←
                afterCondition.applySig m ([selectType, selectType], [])
              pure (some
                { afterOperands with stack := some selectType :: afterOperands.stack })
          | some _ => throw "invalid result arity"
          | none =>
              let (right, afterRight) ← afterCondition.popAny
              let (left, afterLeft) ← afterRight.popAny
              let isReference : CheckedType → Bool
                | some valueType => valueType.reference?.isSome
                | none => false
              if isReference left || isReference right then throw "type mismatch"
              match left, right with
              | some leftType, some rightType =>
                  if !m.vtCompat leftType rightType then throw "type mismatch"
                  pure (some { afterLeft with stack := some leftType :: afterLeft.stack })
              | some valueType, none | none, some valueType =>
                  pure (some { afterLeft with stack := some valueType :: afterLeft.stack })
              | none, none =>
                  pure (some { afterLeft with stack := none :: afterLeft.stack })
      | .refIsNull => do
          let (referenceType, next) ← state.popAny
          if !checkedIsRef referenceType then throw "type mismatch"
          pure (some { next with stack := some .i32 :: next.stack })
      | .refAsNonNull => do
          let (referenceType, next) ← state.popAny
          if !checkedIsRef referenceType then throw "type mismatch"
          pure (some
            { next with stack := checkedNonNull referenceType :: next.stack })
      | .brOnNull depth => do
          let (referenceType, afterReference) ← state.popAny
          if !checkedIsRef referenceType then throw "type mismatch"
          let some (arity, types?) := labels[depth]?
            | throw "unknown label"
          let fallthrough ← match types? with
            | some types =>
                let rest ← afterReference.applySig m (types.reverse, [])
                pure
                  { rest with stack := types.reverse.map some ++ rest.stack }
            | none =>
                let (arguments, rest) ← afterReference.popAnyN arity
                pure { rest with stack := arguments ++ rest.stack }
          pure (some
            { fallthrough with
              stack := checkedNonNull referenceType :: fallthrough.stack })
      | .brOnNonNull depth => do
          let (referenceType, afterReference) ← state.popAny
          if !checkedIsRef referenceType then throw "type mismatch"
          let refinedState :=
            { state with
              stack := checkedNonNull referenceType :: afterReference.stack }
          let some (arity, types?) := labels[depth]?
            | throw "unknown label"
          let fallthrough ← match types? with
            | some types =>
                let branchTypes := types.reverse
                let rest ← refinedState.applySig m (branchTypes, [])
                pure
                  { rest with stack := (branchTypes.drop 1).map some ++ rest.stack }
            | none =>
                let (arguments, rest) ← refinedState.popAnyN arity
                pure { rest with stack := arguments.drop 1 ++ rest.stack }
          pure (some fallthrough)
      | .tryTable paramArity resultArity catches body
          paramTypes resultTypes => do
          let parameterTypes? := declaredTypes? paramArity paramTypes
          let resultTypes? := declaredTypes? resultArity resultTypes
          let (parameters, outer) ← match parameterTypes? with
            | some types => do
                let outer ← state.applySig m (types.reverse, [])
                pure (types.reverse.map some, outer)
            | none => state.popAnyN paramArity
          for clause in catches do
            let (label, caughtTypes) ← match clause with
              | .catch tagIndex label =>
                  let some tag := m.tags[tagIndex]?
                    | throw "unknown tag"
                  pure (label, tag.params.reverse)
              | .catchRef tagIndex label =>
                  let some tag := m.tags[tagIndex]?
                    | throw "unknown tag"
                  pure (label, .exnref :: tag.params.reverse)
              | .catchAll label => pure (label, [])
              | .catchAllRef label => pure (label, [.exnref])
            let some (labelArity, labelTypes?) := labels[label]?
              | throw "unknown label"
            if caughtTypes.length != labelArity then throw "type mismatch"
            match labelTypes? with
            | some labelTypes =>
                if !resultTypesCompat m caughtTypes labelTypes.reverse then
                  throw "type mismatch"
            | none => pure ()
          let inner : CheckState :=
            { stack := parameters, unreachable := false, initialized := state.initialized }
          let some bodyState ←
              Program.checkTypes m locals functionResults
                ((resultArity, resultTypes?) :: labels) body inner
            | return none
          let fallthrough ← match resultTypes? with
            | some types => bodyState.requireTypes m types
            | none => bodyState.requireArity resultArity
          pure (some
            { stack := fallthrough ++ outer.stack
              unreachable := state.unreachable
              initialized := state.initialized
              transfers :=
                lowerTransfers bodyState.transfers ++ state.transfers })
      | .block paramArity resultArity body paramTypes resultTypes => do
          let parameterTypes? := declaredTypes? paramArity paramTypes
          let resultTypes? := declaredTypes? resultArity resultTypes
          let (parameters, outer) ← match parameterTypes? with
            | some types => do
                let outer ← state.applySig m (types.reverse, [])
                pure (types.reverse.map some, outer)
            | none => state.popAnyN paramArity
          let inner : CheckState :=
            { stack := parameters, unreachable := false, initialized := state.initialized }
          let some bodyState ←
              Program.checkTypes m locals functionResults
                ((resultArity, resultTypes?) :: labels) body inner
            | return none
          let fallthrough ← match resultTypes? with
            | some types => bodyState.requireTypes m types
            | none => bodyState.requireArity resultArity
          pure (some
            { stack := fallthrough ++ outer.stack
              unreachable := state.unreachable
              initialized := state.initialized
              transfers := lowerTransfers bodyState.transfers ++ state.transfers })
      | .loop paramArity resultArity body paramTypes resultTypes => do
          let parameterTypes? := declaredTypes? paramArity paramTypes
          let resultTypes? := declaredTypes? resultArity resultTypes
          let (parameters, outer) ← match parameterTypes? with
            | some types => do
                let outer ← state.applySig m (types.reverse, [])
                pure (types.reverse.map some, outer)
            | none => state.popAnyN paramArity
          let inner : CheckState :=
            { stack := parameters, unreachable := false, initialized := state.initialized }
          let some bodyState ←
              Program.checkTypes m locals functionResults
                ((paramArity, parameterTypes?) :: labels) body inner
            | return none
          let fallthrough ← match resultTypes? with
            | some types => bodyState.requireTypes m types
            | none => bodyState.requireArity resultArity
          pure (some
            { stack := fallthrough ++ outer.stack
              unreachable := state.unreachable
              initialized := state.initialized
              transfers := lowerTransfers bodyState.transfers ++ state.transfers })
      | .iff paramArity resultArity thenBody elseBody
          paramTypes resultTypes => do
          let afterCondition ← state.popExpected m .i32
          let parameterTypes? := declaredTypes? paramArity paramTypes
          let resultTypes? := declaredTypes? resultArity resultTypes
          let (parameters, outer) ← match parameterTypes? with
            | some types => do
                let outer ← afterCondition.applySig m (types.reverse, [])
                pure (types.reverse.map some, outer)
            | none => afterCondition.popAnyN paramArity
          let branchStart : CheckState :=
            { stack := parameters, unreachable := false, initialized := state.initialized }
          let some thenState ←
              Program.checkTypes m locals functionResults
                ((resultArity, resultTypes?) :: labels) thenBody branchStart
            | return none
          let some elseState ←
              Program.checkTypes m locals functionResults
                ((resultArity, resultTypes?) :: labels) elseBody branchStart
            | return none
          let thenResults ← match resultTypes? with
            | some types => thenState.requireTypes m types
            | none => thenState.requireArity resultArity
          let elseResults ← match resultTypes? with
            | some types => elseState.requireTypes m types
            | none => elseState.requireArity resultArity
          let mut merged : List CheckedType := []
          for (left, right) in thenResults.zip elseResults do
            match left, right with
            | some leftType, some rightType =>
                if !m.vtCompat leftType rightType then throw "type mismatch"
                merged := merged ++ [some leftType]
            | some valueType, none | none, some valueType =>
                merged := merged ++ [some valueType]
            | none, none => merged := merged ++ [none]
          pure (some
            { stack := merged ++ outer.stack
              unreachable := state.unreachable
              initialized := state.initialized
              transfers :=
                lowerTransfers thenState.transfers ++
                lowerTransfers elseState.transfers ++ state.transfers })
      | .br depth => some <$> state.branchTo m labels depth
      | .br_if depth => do
          let afterCondition ← state.popExpected m .i32
          let some (arity, types?) := labels[depth]?
            | throw "unknown label"
          let fallthrough ← match types? with
          | some types =>
              let rest ← afterCondition.applySig m (types.reverse, [])
              pure
                { rest with stack := types.reverse.map some ++ rest.stack }
          | none =>
              let (arguments, rest) ← afterCondition.popAnyN arity
              pure { rest with stack := arguments ++ rest.stack }
          pure (some fallthrough)
      | .brTable targets defaultTarget => do
          let afterSelector ← state.popExpected m .i32
          let some (defaultArity, defaultTypes?) := labels[defaultTarget]?
            | throw "unknown label"
          for target in targets do
            let some (targetArity, targetTypes?) := labels[target]?
              | throw "unknown label"
            if targetArity != defaultArity then throw "type mismatch"
            match defaultTypes?, targetTypes? with
            | some defaultTypes, some targetTypes =>
                if !resultTypesCompat m targetTypes defaultTypes then
                  throw "type mismatch"
            | _, _ => pure ()
          match defaultTypes? with
          | some types =>
              let _ ← afterSelector.applySig m (types.reverse, [])
              pure ()
          | none =>
              let _ ← afterSelector.popAnyN defaultArity
              pure ()
          pure (some
            { afterSelector with
              stack := []
              unreachable := true
              transfers := defaultTarget :: targets ++ afterSelector.transfers })
      | .ret => do
          let next ← state.applySig m (functionResults.reverse, [])
          pure (some
            { next with
              stack := []
              unreachable := true
              transfers := 0 :: next.transfers })
      | .throwI tagIndex => do
          let some tag := m.tags[tagIndex]?
            | throw "unknown tag"
          let next ← state.applySig m (tag.params.reverse, [])
          pure (some
            { next with
              stack := []
              unreachable := true })
      | .throwRef => do
          let next ← state.popExpected m .exnref
          pure (some
            { next with
              stack := []
              unreachable := true })
      | .returnCall functionIndex => do
          let some signature := m.funcSig? functionIndex
            | throw "unknown function"
          if !resultTypesCompat m signature.results functionResults then
            throw "type mismatch"
          let next ← state.applySig m (signature.params.reverse, [])
          pure (some
            { next with
              stack := []
              unreachable := true
              transfers := 0 :: next.transfers })
      | .returnCallIndirect typeIndex tableIndex => do
          let some signature := m.types[typeIndex]?
            | throw "unknown type"
          let some table := m.tableDecl? tableIndex
            | throw "unknown table"
          if !resultTypesCompat m signature.results functionResults then
            throw "type mismatch"
          let selectorType := table.addressType
          let next ← state.applySig m
            (selectorType :: signature.params.reverse, [])
          pure (some
            { next with
              stack := []
              unreachable := true
              transfers := 0 :: next.transfers })
      | .returnCallRef typeIndex => do
          let some signature := m.types[typeIndex]?
            | throw "unknown type"
          if !resultTypesCompat m signature.results functionResults then
            throw "type mismatch"
          let next ← state.applySig m
            (.ref true (.concrete typeIndex) ::
              signature.params.reverse, [])
          pure (some
            { next with
              stack := []
              unreachable := true
              transfers := 0 :: next.transfers })
      | .localGet index => do
          let some localType := locals[index]?
            | pure none
          if !localType.isDefaultable && !state.initialized.contains index then
            throw "uninitialized local"
          some <$> state.applySig m ([], [localType])
      | .localSet index => do
          let some localType := locals[index]?
            | pure none
          let next ← state.applySig m ([localType], [])
          pure (some (next.initialize index))
      | .localTee index => do
          let some localType := locals[index]?
            | pure none
          let next ← state.applySig m ([localType], [localType])
          pure (some (next.initialize index))
      | _ =>
          match instruction.straightSig m locals with
          | none => pure none
          | some signature => some <$> state.applySig m signature
    match next? with
    | none => return none
    | some next =>
        Program.checkTypes m locals functionResults labels rest next
termination_by sizeOf program

def Module.checkFuncStraight (m : Module) (f : Function) : Except String Unit := do
  let locals := f.params ++ f.locals
  let some finalState ←
      Program.checkTypes m locals f.results
        [(f.results.length, some f.results)] f.body
        { stack := [], initialized := List.range f.params.length }
    | return ()
  let results ← finalState.requireArity f.results.length
  for (actual, expected) in results.reverse.zip f.results do
    if !checkedCompat m actual expected then throw "type mismatch"

def Module.checkConstProgram
    (m : Module) (program : Program) (expected : ValueType) :
    Except String Unit := do
  if !program.isConstExpr then throw "constant expression required"
  m.checkFuncStraight { body := program, results := [expected] }
  for instruction in program.allInstrs do
    match instruction with
    | .globalGet referencedIndex =>
        match m.globals[referencedIndex]? with
        | none => throw "unknown global"
        | some referenced =>
            if referenced.isMut then throw "constant expression required"
    | .refFunc functionIndex =>
        if (m.funcSig? functionIndex).isNone then throw "unknown function"
    | _ => pure ()

def Module.typeIndexKnown (m : Module) (index : Nat) : Bool :=
  index < m.types.length || index < m.gcTypes.length

def ValueType.concreteTypeRef? : ValueType → Option Nat
  | .ref _ (.concrete index) => some index
  | _ => none

def Module.checkValueTypeRef (m : Module) (valueType : ValueType) :
    Except String Unit :=
  match valueType.concreteTypeRef? with
  | some index => if m.typeIndexKnown index then .ok () else .error "unknown type"
  | none => .ok ()

def Module.checkValueTypeRefs (m : Module) (valueTypes : List ValueType) :
    Except String Unit := do
  for valueType in valueTypes do
    m.checkValueTypeRef valueType

def GcOp.valueTypeRefs : GcOp → List ValueType
  | .refNullAny staticType => [staticType]
  | .refI31 | .i31GetS | .i31GetU | .refEq | .anyConvertExtern
  | .externConvertAny | .refTest _ _ | .refCast _ _ | .brOnCast _ _ _
  | .brOnCastFail _ _ _ | .structNew _ | .structNewDefault _ | .structGet _ _
  | .structGetS _ _ | .structGetU _ _ | .structSet _ _ | .arrayNew _
  | .arrayNewDefault _ | .arrayNewFixed _ _ | .arrayGet _ | .arrayGetS _
  | .arrayGetU _ | .arraySet _ | .arrayLen | .arrayFill _ | .arrayCopy _ _
  | .arrayNewData _ _ | .arrayNewElem _ _ | .arrayInitData _ _
  | .arrayInitElem _ _ => []

def Instruction.valueTypeRefs : Instruction → List ValueType
  | .block _ _ _ paramTypes resultTypes
  | .loop _ _ _ paramTypes resultTypes
  | .iff _ _ _ _ paramTypes resultTypes
  | .tryTable _ _ _ _ paramTypes resultTypes => paramTypes ++ resultTypes
  | .refNull staticType | .refNullExtern staticType | .refNullExn staticType =>
    [staticType]
  | .select resultTypes => resultTypes.getD []
  | .gc op => op.valueTypeRefs
  | .memOp _ _ => []
  | .localGet _ | .localSet _ | .localTee _ | .const _ | .constI64 _
  | .globalGet _ | .globalSet _ | .add | .sub | .mul | .divU | .divS | .remU
  | .remS | .eqz | .eq | .ne | .ltU | .ltS | .gtU | .gtS | .leU | .leS | .geU
  | .geS | .and | .or | .xor | .shl | .shrU | .shrS | .rotl | .rotr | .clz
  | .ctz | .popcnt | .addI64 | .subI64 | .mulI64 | .divUI64 | .divSI64
  | .remUI64 | .remSI64 | .eqzI64 | .eqI64 | .neI64 | .ltUI64 | .ltSI64
  | .gtUI64 | .gtSI64 | .leUI64 | .leSI64 | .geUI64 | .geSI64 | .andI64
  | .orI64 | .xorI64 | .shlI64 | .shrUI64 | .shrSI64 | .rotlI64 | .rotrI64
  | .clzI64 | .ctzI64 | .popcntI64 | .wrapI64 | .extendSI32 | .extendUI32
  | .extend8S | .extend16S | .extend8SI64 | .extend16SI64 | .extend32SI64
  | .f32Const _ | .f64Const _ | .f32Add | .f32Sub | .f32Mul | .f32Div | .f32Min
  | .f32Max | .f32Copysign | .f64Add | .f64Sub | .f64Mul | .f64Div | .f64Min
  | .f64Max | .f64Copysign | .f32Abs | .f32Neg | .f32Sqrt | .f32Ceil
  | .f32Floor | .f32Trunc | .f32Nearest | .f64Abs | .f64Neg | .f64Sqrt
  | .f64Ceil | .f64Floor | .f64Trunc | .f64Nearest | .f32Eq | .f32Ne | .f32Lt
  | .f32Gt | .f32Le | .f32Ge | .f64Eq | .f64Ne | .f64Lt | .f64Gt | .f64Le
  | .f64Ge | .f32Load _ | .f64Load _ | .f32Store _ | .f64Store _
  | .f32ConvertI32S | .f32ConvertI32U | .f32ConvertI64S | .f32ConvertI64U
  | .f64ConvertI32S | .f64ConvertI32U | .f64ConvertI64S | .f64ConvertI64U
  | .i32TruncF32S | .i32TruncF32U | .i32TruncF64S | .i32TruncF64U
  | .i64TruncF32S | .i64TruncF32U | .i64TruncF64S | .i64TruncF64U
  | .i32TruncSatF32S | .i32TruncSatF32U | .i32TruncSatF64S | .i32TruncSatF64U
  | .i64TruncSatF32S | .i64TruncSatF32U | .i64TruncSatF64S | .i64TruncSatF64U
  | .f32DemoteF64 | .f64PromoteF32 | .i32ReinterpretF32 | .i64ReinterpretF64
  | .f32ReinterpretI32 | .f64ReinterpretI64 | .br _ | .br_if _ | .brTable _ _
  | .ret | .call _ | .returnCall _ | .returnCallIndirect _ _ | .throwI _
  | .throwRef | .callRef _ | .returnCallRef _ | .refAsNonNull | .brOnNull _
  | .brOnNonNull _ | .callIndirect _ _ | .refFunc _ | .refIsNull | .tableGet _
  | .tableSize _ | .tableSet _ | .tableGrow _ | .tableFill _ | .tableCopy _ _
  | .tableInit _ _ | .elemDrop _ | .load8U _ | .load8S _ | .load16U _
  | .load16S _ | .load32 _ | .store8 _ | .store16 _ | .store32 _ | .load64 _
  | .store64 _ | .load8UI64 _ | .load8SI64 _ | .load16UI64 _ | .load16SI64 _
  | .load32UI64 _ | .load32SI64 _ | .store8I64 _ | .store16I64 _
  | .store32I64 _ | .memorySize | .memoryGrow | .memoryFill | .memoryCopy
  | .memoryInit _ | .dataDrop _ | .memoryCopyBetween _ _ | .vConst _ | .vUnOp _
  | .vBinOp _ | .vBitselect | .vTestOp _ | .vShiftOp _ | .vSplat _
  | .vExtractLane _ _ _ | .vReplaceLane _ _ | .vShuffle _ | .vFma _ _
  | .vDotAdd | .v128Load _ | .v128Store _ | .v128LoadExt _ _ _
  | .v128LoadSplat _ _ | .v128LoadZero _ _ | .v128LoadLane _ _ _
  | .v128StoreLane _ _ _ | .drop | .nop | .unreachable => []

def GcTypeDef.valueTypes (td : GcTypeDef) : List ValueType :=
  match td.comp with
  | .func signature => signature.params ++ signature.results
  | .struct fields => fields.map (·.storage.vt)
  | .array elem => [elem.storage.vt]

def Module.recGroupEnd (m : Module) (index : Nat) : Nat :=
  match m.gcTypes[index]? with
  | some { recGroup := some group, .. } =>
    m.gcTypes.zipIdx.foldl
      (fun groupEnd (td, member) =>
        if td.recGroup == some group then max groupEnd (member + 1) else groupEnd)
      (index + 1)
  | _ => index + 1

def Module.checkValueTypeIndices (m : Module) : Except String Unit := do
  for signature in m.types ++ m.tags do
    m.checkValueTypeRefs (signature.params ++ signature.results)
  for (signature, index) in m.types.zipIdx do
    if index ≥ m.gcTypes.length then
      for valueType in signature.params ++ signature.results do
        match valueType.concreteTypeRef? with
        | some referenced => if referenced > index then throw "unknown type"
        | none => pure ()
  for (td, index) in m.gcTypes.zipIdx do
    m.checkValueTypeRefs td.valueTypes
    let groupEnd := m.recGroupEnd index
    for valueType in td.valueTypes do
      match valueType.concreteTypeRef? with
      | some referenced => if referenced ≥ groupEnd then throw "unknown type"
      | none => pure ()
    match td.super with
    | some supertype => if supertype ≥ index then throw "unknown type"
    | none => pure ()
  for imp in m.imports do
    m.checkValueTypeRefs (imp.params ++ imp.results)
  for f in m.funcs do
    m.checkValueTypeRefs (f.params ++ f.locals ++ f.results)
  for global in m.globals do
    m.checkValueTypeRef global.valueType
    for program in [global.sourceInit.getD [], global.initExpr] do
      for instruction in program.allInstrs do
        m.checkValueTypeRefs instruction.valueTypeRefs
  for table in m.tables do
    m.checkValueTypeRef table.elemType
  for segment in m.elements do
    match segment.elemType with
    | some elemType => m.checkValueTypeRef elemType
    | none => pure ()
    for expression in segment.exprs ++ [segment.offsetExpr] do
      for instruction in expression.allInstrs do
        m.checkValueTypeRefs instruction.valueTypeRefs
  for memory in m.memory.toList do
    for segment in memory.data do
      for instruction in segment.offsetExpr.allInstrs do
        m.checkValueTypeRefs instruction.valueTypeRefs

def TableDecl.checkLimits (table : TableDecl) : Except String Unit :=
  if !table.is64 && (table.min > 0xffff_ffff || table.max.any (· > 0xffff_ffff)) then
    .error "table size"
  else
    match table.max with
    | some maximum =>
        if table.min > maximum then
          .error "size minimum must not be greater than maximum"
        else .ok ()
    | none => .ok ()

def TableDecl.checkDefaultableElement (table : TableDecl) : Except String Unit :=
  match table.elemType with
  | .ref false _ => .error "type mismatch"
  | _ => .ok ()

def MemDecl.checkLimits (memory : MemDecl) : Except String Unit :=
  if !memory.is64 && memory.pagesMin.toNat > 65536 then
    .error "memory size"
  else
    match memory.pagesMax with
    | none => .ok ()
    | some maximum =>
        if memory.pagesMin.toNat > maximum.toNat then
          .error "size minimum must not be greater than maximum"
        else if !memory.is64 && maximum.toNat > 65536 then
          .error "memory size"
        else .ok ()

def Module.validate (m : Module) : Except String Unit := do
  m.checkInterface
  m.checkValueTypeIndices
  for (table, index) in m.tables.zipIdx do
    table.checkLimits
    if index ≥ m.importedTables.length then table.checkDefaultableElement
  for memory in m.memory.toList ++ m.extraMemories do
    memory.checkLimits
  if m.dataWithoutMemory then throw "unknown memory"
  match m.memory with
  | none => pure ()
  | some memory =>
      for segment in memory.data do
        segment.checkMemoryRef m
        match segment.offset with
        | none => pure ()
        | some _ =>
            let some selectedMemory := m.memoryDecl? segment.memIdx
              | throw "unknown memory"
            let addressType := selectedMemory.addressType
            match segment.offsetType with
            | some sourceType =>
                if !m.vtCompat sourceType addressType then throw "type mismatch"
            | none => pure ()
            if segment.offsetExprPresent then
              m.checkConstProgram segment.offsetExpr addressType
  for segment in m.elements do
    segment.checkTableRef m
    for functionIndex in segment.funcs do
      match functionIndex with
      | none => pure ()
      | some index =>
          if (m.funcSig? index).isNone then throw "unknown function"
    let segmentType := segment.elemType.getD .funcref
    for expression in segment.exprs do
      m.checkConstProgram expression segmentType
    match segment.offset with
    | none => pure ()
    | some _ =>
        let some tableIndex := segment.tableIdx
          | throw "unknown table"
        let some table := m.tableDecl? tableIndex
          | throw "unknown table"
        if !m.vtCompat segmentType table.elemType then throw "type mismatch"
        let addressType := table.addressType
        match segment.offsetType with
        | some sourceType =>
            if !m.vtCompat sourceType addressType then throw "type mismatch"
        | none => pure ()
        if segment.offsetExprPresent then
          m.checkConstProgram segment.offsetExpr addressType
  let nTypes := m.gcTypes.length
  for global in m.globals do
    if global.sourceInit.isNone && global.initExpr.isEmpty &&
        !m.vtCompat global.init.toValueType global.valueType then
      throw "type mismatch"
    match global.init with
    | .funcref (some functionIndex) =>
        if (m.funcSig? functionIndex).isNone then throw "unknown function"
    | _ => pure ()
  for (global, index) in m.globals.zipIdx do
    match global.sourceInit with
    | none => pure ()
    | some program =>
      if !program.isConstExpr then throw "constant expression required"
      m.checkFuncStraight
        { body := program, results := [global.valueType] }
      for instruction in program.allInstrs do
        match instruction with
        | .globalGet referencedIndex =>
          if referencedIndex ≥ index then throw "unknown global"
          match m.globals[referencedIndex]? with
          | some referenced =>
            if referenced.isMut then throw "constant expression required"
          | none => throw "unknown global"
        | _ => pure ()
  for td in m.gcTypes do
    match td.super with
    | none => pure ()
    | some s =>
      if s ≥ nTypes then throw "unknown type"
      let sup := m.gcTypes[s]!
      if sup.«final» then throw "sub type"
      if !td.comp.structSubtype sup.comp then throw "sub type"
  for f in m.funcs do
    for i in f.body.allInstrs do
      for t in i.gcTypeRefs do
        if t ≥ nTypes then throw "unknown type"
      m.checkValueTypeRefs i.valueTypeRefs
      i.checkBulkMemoryRefs m
      i.checkTableSegmentRefs m
      i.checkGlobalRefs m
      i.checkLocalRefs (f.params.length + f.locals.length)
      i.checkFunctionRefs m
      i.checkIndirectCallTable m
      i.checkSimdImmediates
      i.checkSelectAnnotation
      match i with
      | .gc (.structSet t fld) =>
        match m.structField? t fld with
        | some ft => if !ft.isMut then throw "immutable field"
        | none    => throw "unknown type"
      | .gc (.arraySet t) =>
        match m.arrayElem? t with
        | some ft => if !ft.isMut then throw "immutable array"
        | none    => throw "unknown type"
      | .gc (.arrayInitData t _) =>
        match m.arrayElem? t with
        | none => throw "unknown type"
        | some ft =>
          if !ft.isMut then throw "immutable array"
          match ft.storage with
          | .packed _ => pure ()
          | .val .i32 | .val .i64 | .val .f32 | .val .f64 | .val .v128 =>
            pure ()
          | _ => throw "array type is not numeric or vector"
      | .gc (.arrayCopy destinationType sourceType) =>
        let destination ← match m.arrayElem? destinationType with
          | some fieldType => pure fieldType
          | none => throw "unknown type"
        let source ← match m.arrayElem? sourceType with
          | some fieldType => pure fieldType
          | none => throw "unknown type"
        if !destination.isMut then throw "immutable array"
        if destination.storage != source.storage then
          throw "array types do not match"
      | _ => pure ()
  for g in m.globals do
    if !g.initExpr.isEmpty && !g.initExpr.isConstExpr then
      throw "constant expression required"
  for f in m.funcs do
    Program.checkBranchDepth 0 f.body
    m.checkFuncStraight f

end Wasm

namespace Wasm.Examples.SmallStep

def invalidImplicitSelectOnFuncrefValidationModule : Module :=
  { funcs :=
      [{ params := [.funcref],
         body := [.localGet 0, .localGet 0, .const 1, .select, .drop] }] }

def invalidImplicitSelectOnExternrefValidationModule : Module :=
  { funcs :=
      [{ params := [.externref],
         body := [.localGet 0, .localGet 0, .const 1, .select, .drop] }] }

def validTypedSelectOnFuncrefValidationModule : Module :=
  { funcs :=
      [{ params := [.funcref],
         body := [.localGet 0, .localGet 0, .const 1, .select (some [.funcref])],
         results := [.funcref] }] }

def invalidTypedSelectUnknownTypeValidationModule : Module :=
  { funcs :=
      [{ body := [.unreachable, .select (some [.ref false (.concrete 1)]), .drop] }] }

def invalidTypedSelectNoResultValidationModule : Module :=
  { funcs := [{ body := [.nop, .nop, .const 1, .select (some [])] }] }

def invalidTypedSelectTwoResultsValidationModule : Module :=
  { funcs :=
      [{ body := [.const 1, .const 2, .const 1, .select (some [.i32, .i32])],
         results := [.i32, .i32] }] }

def validTypedSelectAfterUnreachableValidationModule : Module :=
  { funcs := [{ body := [.unreachable, .select (some [.i32])], results := [.i32] }] }

def validUntypedSelectNumericValidationModule : Module :=
  { funcs :=
      [{ body := [.const 1, .const 2, .const 0, .select], results := [.i32] }] }

def invalidTypedSelectUnknownTypeAfterUnmodelledValidationModule : Module :=
  { gcTypes := [{ comp := .struct [] }]
    funcs :=
      [{ body :=
          [.gc (.structNewDefault 0), .drop,
           .unreachable, .select (some [.ref false (.concrete 7)]), .drop] }] }

def invalidTypedSelectNoResultAfterUnmodelledValidationModule : Module :=
  { gcTypes := [{ comp := .struct [] }]
    funcs :=
      [{ body :=
          [.gc (.structNewDefault 0), .drop, .unreachable, .select (some []), .drop] }] }

def invalidDataDropModule : Module :=
  { funcs := [{ body := [.dataDrop 0] }] }

def invalidMemoryInitIndexModule : Module :=
  { funcs :=
      [{ body := [.const 0, .const 0, .const 0, .memoryInit 1] }]
    memory := some
      { pagesMin := 1
        data := [{ offset := none, bytes := [1] }] } }

def validMemoryInit64ValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .const 0, .const 1, .memoryInit 0] }]
    memory := some
      { pagesMin := 1
        is64 := true
        data := [{ offset := none, bytes := [1] }] } }

def invalidNonNullableTableElementValidationModule : Module :=
  { funcs := [], tables := [{ min := 0, elemType := .ref false .func }] }

def invalidNonNullableConcreteTableElementValidationModule : Module :=
  { funcs := [], types := [{}],
    tables := [{ min := 10, elemType := .ref false (.concrete 0) }] }

def validImportedNonNullableTableValidationModule : Module :=
  { funcs := []
    importedTables := [("M", "t")]
    tables := [{ min := 10, elemType := .ref false .func }] }

def validNullableConcreteTableElementValidationModule : Module :=
  { funcs := [], types := [{}],
    tables := [{ min := 10, elemType := .ref true (.concrete 0) }] }

def invalidReversedTableLimitsValidationModule : Module :=
  { funcs := [], tables := [{ min := 1, max := some 0 }] }

def invalidReversedTable64LimitsValidationModule : Module :=
  { funcs := [], tables := [{ min := 0xffff_ffff, max := some 0, is64 := true }] }

def invalidReversedImportedTableLimitsValidationModule : Module :=
  { funcs := []
    importedTables := [("M", "t")]
    tables := [{ min := 1, max := some 0 }] }

def invalidOversizedTableMinValidationModule : Module :=
  { funcs := [], tables := [{ min := 0x1_0000_0000 }] }

def invalidOversizedTableMaxValidationModule : Module :=
  { funcs := [], tables := [{ min := 0, max := some 0x1_0000_0000 }] }

def validLargeTable64LimitsValidationModule : Module :=
  { funcs := [], tables := [{ min := 0x1_0000_0000, is64 := true }] }

def validEqualTableLimitsValidationModule : Module :=
  { funcs := [], tables := [{ min := 3, max := some 3 }] }

def validUnboundedTableValidationModule : Module :=
  { funcs := [], tables := [{ min := 0xffff_ffff }] }

def invalidReversedMemoryLimitsValidationModule : Module :=
  { funcs := [], memory := some { pagesMin := 1, pagesMax := some 0 } }

def invalidMemory32MinOverLimitValidationModule : Module :=
  { funcs := [], memory := some { pagesMin := 65537 } }

def invalidMemory32MaxOverLimitValidationModule : Module :=
  { funcs := [], memory := some { pagesMin := 0, pagesMax := some 65537 } }

def validMemory64AboveMemory32LimitValidationModule : Module :=
  { funcs := []
    memory := some { pagesMin := 65537, pagesMax := some 65538, is64 := true } }

def invalidMemoryFillWithoutMemoryModule : Module :=
  { funcs := [{ body := [.const 0, .const 0, .const 0, .memoryFill] }] }

def validMemoryFill64ValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .const 0, .constI64 1, .memoryFill] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidMemoryCopy64LengthModule : Module :=
  { funcs :=
      [{ body :=
          [.constI64 0, .constI64 0, .const 1, .memoryCopy] }]
    memory := some { pagesMin := 1, is64 := true } }

def validMemoryCopy64ValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.constI64 0, .constI64 0, .constI64 1, .memoryCopy] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidLoadWithoutMemoryModule : Module :=
  { funcs := [{ body := [.const 0, .load32 0], results := [.i32] }] }

def invalidMemory64LoadAddressModule : Module :=
  { funcs := [{ body := [.const 0, .load32 0], results := [.i32] }]
    memory := some { pagesMin := 1, is64 := true } }

def validMemory64LoadValidationModule : Module :=
  { funcs := [{ body := [.constI64 0, .load32 0], results := [.i32] }]
    memory := some { pagesMin := 1, is64 := true } }

def validMemory64I64StoreValidationModule : Module :=
  { funcs := [{ body := [.constI64 0, .constI64 1, .store64 0] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidMemorySizeWithoutMemoryModule : Module :=
  { funcs := [{ body := [.memorySize], results := [.i32] }] }

def validMemory64SizeValidationModule : Module :=
  { funcs := [{ body := [.memorySize], results := [.i64] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidMemory64GrowDeltaModule : Module :=
  { funcs := [{ body := [.const 1, .memoryGrow], results := [.i64] }]
    memory := some { pagesMin := 1, is64 := true } }

def validMemory64GrowValidationModule : Module :=
  { funcs := [{ body := [.constI64 1, .memoryGrow], results := [.i64] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidGlobalGetIndexModule : Module :=
  { funcs := [{ body := [.globalGet 0], results := [.i32] }] }

def invalidGlobalSetIndexModule : Module :=
  { funcs := [{ body := [.const 0, .globalSet 1] }]
    globals := [{ init := .i32 0 }] }

def invalidImmutableGlobalSetModule : Module :=
  { funcs := [{ body := [.const 0, .globalSet 0] }]
    globals :=
      [{ init := .i32 0, declaredType := some .i32, isMut := false }] }

def invalidGlobalInitializerTypeModule : Module :=
  { funcs := []
    globals :=
      [{ init := .f32 0, declaredType := some .i32, isMut := false }] }

def invalidGlobalInitializerInstructionModule : Module :=
  { funcs := []
    globals :=
      [{ init := .i32 0, declaredType := some .i32, isMut := false,
         sourceInit := some [.const 0, .nop] }] }

def invalidForwardGlobalInitializerModule : Module :=
  { funcs := []
    globals :=
      [ { init := .i32 0, declaredType := some .i32, isMut := false,
          sourceInit := some [.globalGet 1] }
      , { init := .i32 0, declaredType := some .i32, isMut := false,
          sourceInit := some [.const 0] } ] }

def invalidElemDropModule : Module :=
  { funcs := [{ body := [.elemDrop 0] }] }

def invalidTableInitTableModule : Module :=
  { funcs :=
      [{ body := [.const 0, .const 0, .const 0, .tableInit 0 0] }]
    elements := [{ funcs := [some 0] }] }

def invalidTableInitElementModule : Module :=
  { funcs :=
      [{ body := [.const 0, .const 0, .const 0, .tableInit 0 1] }]
    tables := [{ min := 1 }]
    elements := [{ funcs := [some 0] }] }

def validTableInit64ValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .const 0, .const 1, .tableInit 0 0] }]
    tables := [{ min := 1, is64 := true }]
    elements := [{ funcs := [some 0] }] }

def invalidTableGetIndexModule : Module :=
  { funcs := [{ body := [.const 0, .tableGet 0], results := [.funcref] }] }

def validTable64FillValidationModule : Module :=
  { funcs :=
      [{ params := [.i64, .externref, .i64],
         body := [.localGet 0, .localGet 1, .localGet 2, .tableFill 0] }]
    tables := [{ min := 1, elemType := .externref, is64 := true }] }

def validMixedTableCopyValidationModule : Module :=
  { funcs :=
      [{ params := [.i32, .i64, .i32],
         body := [.localGet 0, .localGet 1, .localGet 2, .tableCopy 0 1] }]
    tables :=
      [ { min := 1, is64 := false }
      , { min := 1, is64 := true } ] }

def invalidMixedTableCopyLengthModule : Module :=
  { funcs :=
      [{ params := [.i32, .i64, .i64],
         body := [.localGet 0, .localGet 1, .localGet 2, .tableCopy 0 1] }]
    tables :=
      [ { min := 1, is64 := false }
      , { min := 1, is64 := true } ] }

def invalidDirectCallIndexModule : Module :=
  { funcs := [{ body := [.call 1] }] }

def validImportedCallValidationModule : Module :=
  { imports := [{ module := "host", name := "f",
                  params := [.i32], results := [.i64] }]
    funcs :=
      [{ body := [.const 7, .call 0], results := [.i64] }] }

def invalidIndirectCallTypeModule : Module :=
  { funcs := [{ body := [.const 0, .callIndirect 0 0] }]
    tables := [{ min := 1 }] }

def invalidIndirectCallExternrefTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .callIndirect 0 0] }]
    types := [{}]
    tables := [{ min := 1, elemType := .externref }] }

def invalidReturnCallIndirectExternrefTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .returnCallIndirect 0 0] }]
    types := [{}]
    tables := [{ min := 1, elemType := .externref }] }

def invalidIndirectCallStructTableValidationModule : Module :=
  { funcs := [{ body := [.const 0, .callIndirect 0 0] }]
    types := [{}]
    gcTypes := [{ comp := .struct [] }]
    tables := [{ min := 1, elemType := .ref true (.concrete 0) }] }

def validTable64IndirectCallValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .callIndirect 0 0], results := [.i32] }]
    types := [{ results := [.i32] }]
    gcTypes := [{ comp := .func { results := [.i32] } }]
    tables := [{ min := 1, is64 := true }] }

def invalidRefFuncIndexModule : Module :=
  { funcs := [{ body := [.refFunc 1], results := [.funcref] }] }

def invalidStructuredBlockExtraValueModule : Module :=
  { funcs := [{ body := [.block 0 0 [.const 1]] }] }

def invalidStructuredBlockMissingResultModule : Module :=
  { funcs := [{ body := [.block 0 1 []], results := [.i32] }] }

def invalidStructuredIfResultMismatchModule : Module :=
  { funcs :=
      [{ body := [.const 0, .iff 0 1 [.const 1] [.constI64 1]],
         results := [.i32] }] }

def validStructuredBranchPolymorphicModule : Module :=
  { funcs :=
      [{ body := [.block 0 1 [.const 7, .br 0, .add]],
         results := [.i32] }] }

def invalidSimdExtractLaneModule : Module :=
  { funcs :=
      [{ body := [.vConst 0, .vExtractLane .i8x16 false 16],
         results := [.i32] }] }

def invalidSimdSplatOperandModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .vSplat .i32x4],
         results := [.v128] }] }

def validSimdSplatValidationModule : Module :=
  { funcs :=
      [{ body := [.const 0, .vSplat .i32x4],
         results := [.v128] }] }

def invalidSimdLoadWithoutMemoryModule : Module :=
  { funcs :=
      [{ body := [.const 0, .v128Load 0],
         results := [.v128] }] }

def validMemory64SimdLoadValidationModule : Module :=
  { funcs :=
      [{ body := [.constI64 0, .v128Load 0],
         results := [.v128] }]
    memory := some { pagesMin := 1, is64 := true } }

def invalidLocalIndexValidationModule : Module :=
  { funcs := [{ body := [.localGet 0] }] }

def invalidUnreachableLocalIndexValidationModule : Module :=
  { funcs := [{ body := [.unreachable, .localSet 0] }] }

def validParamAndLocalIndexValidationModule : Module :=
  { funcs :=
      [{ params := [.i32], locals := [.i64],
         body := [.localGet 0, .drop, .localGet 1],
         results := [.i64] }] }

def invalidFunctionExportValidationModule : Module :=
  { funcs := [], exports := [{ name := "missing", funcIdx := 0 }] }

def invalidDuplicateCrossKindExportValidationModule : Module :=
  { funcs := [{ body := [] }]
    exports := [{ name := "same", funcIdx := 0 }]
    memory := some { pagesMin := 0 }
    memoryExports := [("same", 0)] }

def invalidDuplicateTagExportValidationModule : Module :=
  { funcs := [{ body := [] }]
    exports := [{ name := "same", funcIdx := 0 }]
    tags := [{}]
    tagExports := [("same", 0)] }

def validTagExportValidationModule : Module :=
  { funcs := []
    tags := [{ params := [.i32] }]
    tagExports := [("t", 0)] }

def invalidTagExportIndexValidationModule : Module :=
  { funcs := []
    tags := [{}]
    tagExports := [("t", 1)] }

def invalidStartSignatureValidationModule : Module :=
  { funcs := [{ params := [.i32], body := [] }]
    startFunc := some 0 }

def invalidStartIndexValidationModule : Module :=
  { funcs := [], startFunc := some 0 }

def validImportedStartValidationModule : Module :=
  { funcs := []
    imports := [{ module := "host", name := "start" }]
    startFunc := some 0 }

def invalidSyntheticDataMemoryValidationModule : Module :=
  { funcs := []
    memory := some
      { pagesMin := 0
        data := [{ offset := some 0, bytes := [] }] }
    dataWithoutMemory := true }

def invalidDataOffsetTypeValidationModule : Module :=
  { funcs := []
    memory := some
      { pagesMin := 1
        data :=
          [{ offset := some 0, offsetType := some .i64, bytes := [] }] } }

def validMemory64DataOffsetValidationModule : Module :=
  { funcs := []
    memory := some
      { pagesMin := 1
        is64 := true
        data :=
          [{ offset := some 0, offsetType := some .i64, bytes := [] }] } }

def invalidActiveElementTableValidationModule : Module :=
  { funcs := []
    elements :=
      [{ tableIdx := some 0, offset := some 0,
         offsetType := some .i32, elemType := some .funcref }] }

def invalidActiveElementTypeValidationModule : Module :=
  { funcs := []
    tables := [{ min := 1, elemType := .externref }]
    elements :=
      [{ tableIdx := some 0, offset := some 0,
         offsetType := some .i32, elemType := some .funcref }] }

def validTable64ElementOffsetValidationModule : Module :=
  { funcs := []
    tables := [{ min := 1, is64 := true }]
    elements :=
      [{ tableIdx := some 0, offset := some 0,
         offsetType := some .i64, elemType := some .funcref }] }

def invalidDirectTailCallResultValidationModule : Module :=
  { funcs :=
      [{ body := [.returnCall 1], results := [.i32] },
       { body := [.constI64 0], results := [.i64] }] }

def validDirectTailCallValidationModule : Module :=
  { funcs :=
      [{ body := [.returnCall 1], results := [.i32] },
       { body := [.const 0], results := [.i32] }] }

def invalidIndirectTailCallResultValidationModule : Module :=
  { funcs :=
      [{ body := [.const 0, .returnCallIndirect 0 0], results := [.i32] }]
    types := [{ results := [.i64] }]
    gcTypes := [{ comp := .func { results := [.i64] } }]
    tables := [{ min := 1 }] }

def invalidReferenceTailCallResultValidationModule : Module :=
  { funcs :=
      [{ body := [.refNull, .returnCallRef 0], results := [.i32] }]
    types := [{ results := [.i64] }]
    gcTypes := [{ comp := .func { results := [.i64] } }] }

def invalidRefAsNonNullPolymorphicResultValidationModule : Module :=
  { funcs :=
      [{ body := [.unreachable, .refAsNonNull, .f32Abs] }] }

def invalidRefIsNullScalarValidationModule : Module :=
  { funcs :=
      [{ body := [.const 0, .refIsNull, .drop] }] }

def validPolymorphicReferenceValidationModule : Module :=
  { funcs :=
      [{ body := [.unreachable, .refAsNonNull, .refIsNull, .drop] }] }

def invalidImmutableArrayCopyValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.unreachable, .gc (.arrayCopy 0 1)] }]
    gcTypes :=
      [{ comp := .array { storage := .packed 8 } },
       { comp := .array { storage := .packed 8, isMut := true } }] }

def invalidMismatchedArrayCopyValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.unreachable, .gc (.arrayCopy 0 1)] }]
    gcTypes :=
      [{ comp := .array { storage := .packed 8, isMut := true } },
       { comp := .array { storage := .packed 16 } }] }

def validArrayCopyValidationModule : Module :=
  { funcs :=
      [{ params :=
          [.ref false (.concrete 0), .ref false (.concrete 1)]
         body :=
          [.localGet 0, .const 0, .localGet 1, .const 0, .const 0,
           .gc (.arrayCopy 0 1)] }]
    gcTypes :=
      [{ comp := .array { storage := .packed 8, isMut := true } },
       { comp := .array { storage := .packed 8 } }] }

def invalidTypedBlockResultValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.block 0 1 [.f32Const 0] [] [.i32], .drop] }] }

def invalidTypedBlockBranchValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.block 0 1 [.f32Const 0, .br 0] [] [.i32], .drop] }] }

def invalidTypedLoopParameterValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.f32Const 0,
           .loop 1 0 [.br 0] [.i32] []] }] }

def validTypedStructuredValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.const 7,
           .block 1 1 [.br 0] [.i32] [.i32],
           .drop] }] }

def invalidUnknownThrowValidationModule : Module :=
  { funcs := [{ body := [.throwI 0] }] }

def invalidThrowArgumentValidationModule : Module :=
  { tags := [{ params := [.i32] }]
    funcs := [{ body := [.throwI 0] }] }

def invalidThrowRefOperandValidationModule : Module :=
  { funcs := [{ body := [.throwRef] }] }

def invalidTryTableResultValidationModule : Module :=
  { funcs :=
      [{ body :=
          [.tryTable 0 1 [] [] [] [.i32]],
         results := [.i32] }] }

def invalidCatchRefTargetValidationModule : Module :=
  { tags := [{}]
    funcs :=
      [{ body :=
          [.tryTable 0 0 [.catchRef 0 0] []] }] }

def validTryTableCatchValidationModule : Module :=
  { tags := [{}]
    funcs :=
      [{ body :=
          [.tryTable 0 0 [.catch 0 0] [.throwI 0]] }] }

def invalidBrOnNullScalarValidationModule : Module :=
  { funcs := [{ body := [.const 0, .brOnNull 0] }] }

def invalidBrOnNonNullTargetValidationModule : Module :=
  { funcs :=
      [{ body := [.refNullExtern, .brOnNonNull 0],
         results := [.i32] }] }

def validReferenceBranchValidationModule : Module :=
  { funcs :=
      [{ body := [.refNull, .brOnNull 0, .drop] }] }

def invalidBroadReturnCallRefValidationModule : Module :=
  { types := [{}]
    gcTypes := [{ comp := .func {} }]
    funcs :=
      [{ params := [.funcref],
         body := [.localGet 0, .returnCallRef 0] }] }

def validPreciseReturnCallRefValidationModule : Module :=
  { types := [{}]
    gcTypes := [{ comp := .func {} }]
    exports := [{ name := "callee", funcIdx := 1 }]
    funcs :=
      [{ body := [.refFunc 1, .returnCallRef 0] },
       { body := [], typeIdx := some 0 }] }

def invalidRefEqAnyValidationModule : Module :=
  { funcs :=
      [{ params := [.ref true .any],
         body := [.localGet 0, .localGet 0, .gc .refEq, .drop] }] }

def invalidUnknownTypeInFuncTypeValidationModule : Module :=
  { funcs := [], types := [{ params := [.ref false (.concrete 1)] }] }

def invalidUnknownTypeInParamValidationModule : Module :=
  { funcs := [{ params := [.ref false (.concrete 1)], body := [] }] }

def invalidUnknownTypeInResultValidationModule : Module :=
  { funcs := [{ body := [.unreachable], results := [.ref false (.concrete 1)] }] }

def invalidUnknownTypeInLocalValidationModule : Module :=
  { funcs := [{ locals := [.ref true (.concrete 1)], body := [] }] }

def invalidUnknownTypeInGlobalValidationModule : Module :=
  { funcs := []
    globals :=
      [{ init := .funcref none, declaredType := some (.ref true (.concrete 1)),
         isMut := false }] }

def invalidUnknownTypeInLegacyGlobalInitValidationModule : Module :=
  { funcs := []
    globals :=
      [{ init := .funcref none
         initExpr := [.refNull (.ref true (.concrete 1))] }] }

def invalidUnknownTypeInDataOffsetValidationModule : Module :=
  { funcs := []
    memory := some
      { pagesMin := 1
        data :=
          [{ offset := some 0, bytes := []
             offsetExprPresent := true
             offsetExpr := [.refNull (.ref true (.concrete 1))] }] } }

def invalidUnknownTypeInTableValidationModule : Module :=
  { funcs := [], tables := [{ min := 10, elemType := .ref true (.concrete 1) }] }

def invalidUnknownTypeInElementSegmentValidationModule : Module :=
  { funcs := [], elements := [{ elemType := some (.ref false (.concrete 1)) }] }

def invalidUnknownTypeInBlockResultValidationModule : Module :=
  { funcs :=
      [{ body := [.block 0 1 [.unreachable] [] [.ref false (.concrete 1)], .drop] }] }

def invalidUnknownTypeInRefNullValidationModule : Module :=
  { funcs := [{ body := [.refNull (.ref true (.concrete 1)), .drop] }] }

def validKnownTypeRefsValidationModule : Module :=
  { types := [{}]
    funcs :=
      [{ params := [.ref true (.concrete 0)], locals := [.ref true (.concrete 0)],
         body := [.localGet 0, .drop, .refNull (.ref true (.concrete 0)), .drop] }]
    tables := [{ min := 1, elemType := .ref true (.concrete 0) }] }

def invalidForwardTypeRefValidationModule : Module :=
  { funcs := []
    gcTypes :=
      [{ comp := .func { params := [.ref false (.concrete 1)] } },
       { comp := .func {} }] }

def invalidForwardFuncTypeRefValidationModule : Module :=
  { funcs := []
    types := [{ params := [.ref true (.concrete 1)] }, {}] }

def invalidForwardTypeRefAcrossRecGroupsValidationModule : Module :=
  { funcs := []
    gcTypes :=
      [{ comp := .func { params := [.ref false (.concrete 1)] }, recGroup := some 0 },
       { comp := .func {}, recGroup := some 1 }] }

def invalidForwardSupertypeValidationModule : Module :=
  { funcs := []
    gcTypes :=
      [{ comp := .func {}, super := some 1, «final» := false },
       { comp := .func {}, «final» := false }] }

def validationErrorIs (module : Module) (expected : String) : Bool :=
  match module.validate with
  | .error actual => actual == expected
  | .ok () => false

def validationSucceeds (module : Module) : Bool :=
  match module.validate with
  | .ok () => true
  | .error _ => false

def invalidUninitializedLocalValidationModule : Module :=
  { funcs :=
      [{ locals := [.ref false .«extern»],
         body := [.localGet 0, .drop] }] }

def invalidUninitializedLocalAfterBlockValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.block 0 0 [.localGet 0, .localSet 1, .localGet 0, .localTee 1, .drop],
           .localGet 1, .drop] }] }

def invalidUninitializedLocalInElseValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.const 0,
           .iff 0 0 [.localGet 0, .localSet 1] [.localGet 1, .drop]] }] }

def invalidUninitializedLocalFromIfValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.const 0,
           .iff 0 0 [.localGet 0, .localSet 1] [.localGet 0, .localSet 1],
           .localGet 1, .drop] }] }

def invalidUninitializedConcreteLocalValidationModule : Module :=
  { types := [{ params := [], results := [] }]
    funcs :=
      [{ locals := [.ref false (.concrete 0)],
         body := [.localGet 0, .drop] }] }

def validInitializedLocalAfterSetValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.localGet 0, .localSet 1, .localGet 1],
         results := [.ref false .«extern»] }] }

def validInitializedLocalAfterTeeValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.localGet 0, .localTee 1, .drop, .localGet 1],
         results := [.ref false .«extern»] }] }

def validInitializedLocalReadInBlockValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.localGet 0, .localSet 1, .block 0 1 [.localGet 1]],
         results := [.ref false .«extern»] }] }

def validDefaultableLocalReadBeforeSetValidationModule : Module :=
  { funcs :=
      [{ locals := [.externref, .i32],
         body := [.localGet 0, .drop, .localGet 1, .drop] }] }

def invalidUninitializedLocalAfterLoopValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body := [.loop 0 0 [.localGet 0, .localSet 1], .localGet 1, .drop] }] }

def invalidUninitializedLocalAfterTryTableValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.tryTable 0 0 [] [.localGet 0, .localSet 1] [] [], .localGet 1, .drop] }] }

def invalidUninitializedLocalAfterNestedBlockValidationModule : Module :=
  { funcs :=
      [{ params := [.ref false .«extern»], locals := [.ref false .«extern»],
         body :=
          [.block 0 0 [.block 0 0 [.localGet 0, .localSet 1], .localGet 1, .drop]] }] }

def invalidUninitializedLocalAfterUnreachableValidationModule : Module :=
  { funcs :=
      [{ locals := [.ref false .«extern»],
         body := [.unreachable, .localGet 0, .drop] }] }

end Wasm.Examples.SmallStep

namespace Wasm

def EarlyBrInvalid : Program := [.localGet 0, .br 1]

def earlyBrInvalidModule : Module :=
  { funcs := [{
      params := [.i32]
      results := [.i32]
      body := EarlyBrInvalid }] }

def Incr : Program := [.localGet 0, .const 1, .add]

def Dispatch : Program := [.localGet 0, .const 0, .callIndirect 0 0]

def callIndirectModule : Module :=
  { types := [{ params := [.i32], results := [.i32] }]
    funcs := [
      { params := [.i32], body := Incr, results := [.i32] },
      { params := [.i32], body := Dispatch, results := [.i32] }]
    tables := [{ min := 1 }]
    elements := [{
      tableIdx := some 0, offset := some 0, funcs := [some 0] }] }

private def validationAccepts (module : Module) : Bool :=
  match module.validate with
  | .ok () => true
  | .error _ => false

private def validationModuleWith (body : Program) : Module :=
  { types := [{ params := [], results := [] }]
    funcs := [{ body }]
    tables := [{ min := 1 }] }

end Wasm

/-! ## Decision proofs -/

namespace Wasm.Examples.SmallStep

theorem validator_rejects_unknown_type_in_func_type :
    validationErrorIs invalidUnknownTypeInFuncTypeValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_param :
    validationErrorIs invalidUnknownTypeInParamValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_result :
    validationErrorIs invalidUnknownTypeInResultValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_local :
    validationErrorIs invalidUnknownTypeInLocalValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_global :
    validationErrorIs invalidUnknownTypeInGlobalValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_legacy_global_init :
    validationErrorIs invalidUnknownTypeInLegacyGlobalInitValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_data_offset :
    validationErrorIs invalidUnknownTypeInDataOffsetValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_table :
    validationErrorIs invalidUnknownTypeInTableValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_element_segment :
    validationErrorIs invalidUnknownTypeInElementSegmentValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_block_result :
    validationErrorIs invalidUnknownTypeInBlockResultValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_unknown_type_in_ref_null :
    validationErrorIs invalidUnknownTypeInRefNullValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_accepts_known_type_refs :
    validationSucceeds validKnownTypeRefsValidationModule = true := by decide +kernel

theorem validator_rejects_forward_type_ref :
    validationErrorIs invalidForwardTypeRefValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_forward_func_type_ref :
    validationErrorIs invalidForwardFuncTypeRefValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_forward_type_ref_across_rec_groups :
    validationErrorIs invalidForwardTypeRefAcrossRecGroupsValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_forward_supertype :
    validationErrorIs invalidForwardSupertypeValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_implicit_select_on_funcref :
    validationErrorIs invalidImplicitSelectOnFuncrefValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_implicit_select_on_externref :
    validationErrorIs invalidImplicitSelectOnExternrefValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_select_on_funcref :
    validationSucceeds validTypedSelectOnFuncrefValidationModule = true := by decide +kernel

theorem validator_rejects_typed_select_unknown_type :
    validationErrorIs invalidTypedSelectUnknownTypeValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_typed_select_without_result :
    validationErrorIs invalidTypedSelectNoResultValidationModule
      "invalid result arity" = true := by decide +kernel

theorem validator_rejects_typed_select_with_two_results :
    validationErrorIs invalidTypedSelectTwoResultsValidationModule
      "invalid result arity" = true := by decide +kernel

theorem validator_accepts_typed_select_after_unreachable :
    validationSucceeds validTypedSelectAfterUnreachableValidationModule = true := by decide +kernel

theorem validator_accepts_untyped_numeric_select :
    validationSucceeds validUntypedSelectNumericValidationModule = true := by decide +kernel

theorem validator_rejects_typed_select_unknown_type_after_unmodelled :
    validationErrorIs invalidTypedSelectUnknownTypeAfterUnmodelledValidationModule
      "unknown type" = true := by decide +kernel

theorem validator_rejects_typed_select_without_result_after_unmodelled :
    validationErrorIs invalidTypedSelectNoResultAfterUnmodelledValidationModule
      "invalid result arity" = true := by decide +kernel

theorem validator_rejects_unknown_data_drop :
    validationErrorIs invalidDataDropModule "unknown data segment" = true := by decide +kernel

theorem validator_rejects_unknown_memory_init_segment :
    validationErrorIs invalidMemoryInitIndexModule
      "unknown data segment" = true := by decide +kernel

theorem validator_accepts_typed_memory64_init :
    validationSucceeds validMemoryInit64ValidationModule = true := by decide +kernel

theorem validator_rejects_non_nullable_table_element :
    validationErrorIs invalidNonNullableTableElementValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_non_nullable_concrete_table_element :
    validationErrorIs invalidNonNullableConcreteTableElementValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_imported_non_nullable_table :
    validationSucceeds validImportedNonNullableTableValidationModule = true := by decide +kernel

theorem validator_accepts_nullable_concrete_table_element :
    validationSucceeds validNullableConcreteTableElementValidationModule = true := by decide +kernel

theorem validator_rejects_reversed_table_limits :
    validationErrorIs invalidReversedTableLimitsValidationModule
      "size minimum must not be greater than maximum" = true := by decide +kernel

theorem validator_rejects_reversed_table64_limits :
    validationErrorIs invalidReversedTable64LimitsValidationModule
      "size minimum must not be greater than maximum" = true := by decide +kernel

theorem validator_rejects_reversed_imported_table_limits :
    validationErrorIs invalidReversedImportedTableLimitsValidationModule
      "size minimum must not be greater than maximum" = true := by decide +kernel

theorem validator_rejects_oversized_table_min :
    validationErrorIs invalidOversizedTableMinValidationModule
      "table size" = true := by decide +kernel

theorem validator_rejects_oversized_table_max :
    validationErrorIs invalidOversizedTableMaxValidationModule
      "table size" = true := by decide +kernel

theorem validator_accepts_large_table64_limits :
    validationSucceeds validLargeTable64LimitsValidationModule = true := by decide +kernel

theorem validator_accepts_equal_table_limits :
    validationSucceeds validEqualTableLimitsValidationModule = true := by decide +kernel

theorem validator_accepts_unbounded_table :
    validationSucceeds validUnboundedTableValidationModule = true := by decide +kernel

theorem validator_rejects_reversed_memory_limits :
    validationErrorIs invalidReversedMemoryLimitsValidationModule
      "size minimum must not be greater than maximum" = true := by decide +kernel

theorem validator_rejects_memory32_minimum_over_limit :
    validationErrorIs invalidMemory32MinOverLimitValidationModule
      "memory size" = true := by decide +kernel

theorem validator_rejects_memory32_maximum_over_limit :
    validationErrorIs invalidMemory32MaxOverLimitValidationModule
      "memory size" = true := by decide +kernel

theorem validator_accepts_memory64_above_memory32_limit :
    validationSucceeds validMemory64AboveMemory32LimitValidationModule = true := by decide +kernel

theorem validator_rejects_memory_fill_without_memory :
    validationErrorIs invalidMemoryFillWithoutMemoryModule
      "unknown memory" = true := by decide +kernel

theorem validator_accepts_typed_memory64_fill :
    validationSucceeds validMemoryFill64ValidationModule = true := by decide +kernel

theorem validator_rejects_mistyped_memory64_copy_length :
    validationErrorIs invalidMemoryCopy64LengthModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_memory64_copy :
    validationSucceeds validMemoryCopy64ValidationModule = true := by decide +kernel

theorem validator_rejects_load_without_memory :
    validationErrorIs invalidLoadWithoutMemoryModule
      "unknown memory" = true := by decide +kernel

theorem validator_rejects_mistyped_memory64_load_address :
    validationErrorIs invalidMemory64LoadAddressModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_memory64_load :
    validationSucceeds validMemory64LoadValidationModule = true := by decide +kernel

theorem validator_accepts_typed_memory64_i64_store :
    validationSucceeds validMemory64I64StoreValidationModule = true := by decide +kernel

theorem validator_rejects_memory_size_without_memory :
    validationErrorIs invalidMemorySizeWithoutMemoryModule
      "unknown memory" = true := by decide +kernel

theorem validator_accepts_typed_memory64_size :
    validationSucceeds validMemory64SizeValidationModule = true := by decide +kernel

theorem validator_rejects_mistyped_memory64_grow_delta :
    validationErrorIs invalidMemory64GrowDeltaModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_memory64_grow :
    validationSucceeds validMemory64GrowValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_global_get :
    validationErrorIs invalidGlobalGetIndexModule
      "unknown global" = true := by decide +kernel

theorem validator_rejects_unknown_global_set :
    validationErrorIs invalidGlobalSetIndexModule
      "unknown global" = true := by decide +kernel

theorem validator_rejects_immutable_global_set :
    validationErrorIs invalidImmutableGlobalSetModule
      "immutable global" = true := by decide +kernel

theorem validator_rejects_mistyped_global_initializer :
    validationErrorIs invalidGlobalInitializerTypeModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_nonconstant_global_initializer :
    validationErrorIs invalidGlobalInitializerInstructionModule
      "constant expression required" = true := by decide +kernel

theorem validator_rejects_forward_global_initializer :
    validationErrorIs invalidForwardGlobalInitializerModule
      "unknown global" = true := by decide +kernel

theorem validator_rejects_unknown_element_drop :
    validationErrorIs invalidElemDropModule
      "unknown element segment" = true := by decide +kernel

theorem validator_rejects_unknown_table_init_table :
    validationErrorIs invalidTableInitTableModule "unknown table" = true := by decide +kernel

theorem validator_rejects_unknown_table_init_element :
    validationErrorIs invalidTableInitElementModule
      "unknown element segment" = true := by decide +kernel

theorem validator_accepts_typed_table64_init :
    validationSucceeds validTableInit64ValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_table_get :
    validationErrorIs invalidTableGetIndexModule "unknown table" = true := by decide +kernel

theorem validator_accepts_typed_table64_fill :
    validationSucceeds validTable64FillValidationModule = true := by decide +kernel

theorem validator_accepts_typed_mixed_table_copy :
    validationSucceeds validMixedTableCopyValidationModule = true := by decide +kernel

theorem validator_rejects_mistyped_mixed_table_copy_length :
    validationErrorIs invalidMixedTableCopyLengthModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_unknown_direct_call :
    validationErrorIs invalidDirectCallIndexModule
      "unknown function" = true := by decide +kernel

theorem validator_accepts_typed_imported_call :
    validationSucceeds validImportedCallValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_indirect_call_type :
    validationErrorIs invalidIndirectCallTypeModule
      "unknown type" = true := by decide +kernel

theorem validator_accepts_typed_table64_indirect_call :
    validationSucceeds validTable64IndirectCallValidationModule = true := by decide +kernel

theorem validator_rejects_indirect_call_through_externref_table :
    validationErrorIs invalidIndirectCallExternrefTableValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_return_call_indirect_through_externref_table :
    validationErrorIs invalidReturnCallIndirectExternrefTableValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_indirect_call_through_struct_table :
    validationErrorIs invalidIndirectCallStructTableValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_unknown_ref_func :
    validationErrorIs invalidRefFuncIndexModule
      "unknown function" = true := by decide +kernel

theorem validator_rejects_extra_block_value :
    validationErrorIs invalidStructuredBlockExtraValueModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_missing_block_result :
    validationErrorIs invalidStructuredBlockMissingResultModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_mismatched_if_results :
    validationErrorIs invalidStructuredIfResultMismatchModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_branch_stack_polymorphism :
    validationSucceeds validStructuredBranchPolymorphicModule = true := by decide +kernel

theorem validator_rejects_invalid_simd_lane :
    validationErrorIs invalidSimdExtractLaneModule
      "invalid lane index" = true := by decide +kernel

theorem validator_rejects_mistyped_simd_splat :
    validationErrorIs invalidSimdSplatOperandModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_simd_splat :
    validationSucceeds validSimdSplatValidationModule = true := by decide +kernel

theorem validator_rejects_simd_load_without_memory :
    validationErrorIs invalidSimdLoadWithoutMemoryModule
      "unknown memory" = true := by decide +kernel

theorem validator_accepts_memory64_simd_load :
    validationSucceeds validMemory64SimdLoadValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_local :
    validationErrorIs invalidLocalIndexValidationModule
      "unknown local" = true := by decide +kernel

theorem validator_rejects_unknown_local_after_unreachable :
    validationErrorIs invalidUnreachableLocalIndexValidationModule
      "unknown local" = true := by decide +kernel

theorem validator_accepts_param_and_local_indices :
    validationSucceeds validParamAndLocalIndexValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_function_export :
    validationErrorIs invalidFunctionExportValidationModule
      "unknown function" = true := by decide +kernel

theorem validator_rejects_duplicate_cross_kind_export :
    validationErrorIs invalidDuplicateCrossKindExportValidationModule
      "duplicate export name" = true := by decide +kernel

theorem validator_rejects_duplicate_tag_export :
    validationErrorIs invalidDuplicateTagExportValidationModule
      "duplicate export name" = true := by decide +kernel

theorem validator_accepts_tag_export :
    validationSucceeds validTagExportValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_tag_export :
    validationErrorIs invalidTagExportIndexValidationModule
      "unknown tag" = true := by decide +kernel

theorem validator_rejects_start_signature :
    validationErrorIs invalidStartSignatureValidationModule
      "start function" = true := by decide +kernel

theorem validator_rejects_unknown_start_function :
    validationErrorIs invalidStartIndexValidationModule
      "unknown function" = true := by decide +kernel

theorem validator_accepts_imported_start_function :
    validationSucceeds validImportedStartValidationModule = true := by decide +kernel

theorem validator_rejects_decoder_synthesized_data_memory :
    validationErrorIs invalidSyntheticDataMemoryValidationModule
      "unknown memory" = true := by decide +kernel

theorem validator_rejects_mistyped_data_offset :
    validationErrorIs invalidDataOffsetTypeValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_memory64_data_offset :
    validationSucceeds validMemory64DataOffsetValidationModule = true := by decide +kernel

theorem validator_rejects_active_element_without_table :
    validationErrorIs invalidActiveElementTableValidationModule
      "unknown table" = true := by decide +kernel

theorem validator_rejects_active_element_type_mismatch :
    validationErrorIs invalidActiveElementTypeValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_table64_element_offset :
    validationSucceeds validTable64ElementOffsetValidationModule = true := by decide +kernel

theorem validator_rejects_direct_tail_call_result_mismatch :
    validationErrorIs invalidDirectTailCallResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_direct_tail_call :
    validationSucceeds validDirectTailCallValidationModule = true := by decide +kernel

theorem validator_rejects_indirect_tail_call_result_mismatch :
    validationErrorIs invalidIndirectTailCallResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_reference_tail_call_result_mismatch :
    validationErrorIs invalidReferenceTailCallResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_polymorphic_ref_as_non_null_result :
    validationErrorIs invalidRefAsNonNullPolymorphicResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_ref_is_null_on_scalar :
    validationErrorIs invalidRefIsNullScalarValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_polymorphic_reference_operations :
    validationSucceeds validPolymorphicReferenceValidationModule = true := by decide +kernel

theorem validator_rejects_copy_into_immutable_array :
    validationErrorIs invalidImmutableArrayCopyValidationModule
      "immutable array" = true := by decide +kernel

theorem validator_rejects_mismatched_array_copy :
    validationErrorIs invalidMismatchedArrayCopyValidationModule
      "array types do not match" = true := by decide +kernel

theorem validator_accepts_matching_array_copy :
    validationSucceeds validArrayCopyValidationModule = true := by decide +kernel

theorem validator_rejects_typed_block_result_mismatch :
    validationErrorIs invalidTypedBlockResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_typed_block_branch_mismatch :
    validationErrorIs invalidTypedBlockBranchValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_typed_loop_parameter_mismatch :
    validationErrorIs invalidTypedLoopParameterValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_structured_control :
    validationSucceeds validTypedStructuredValidationModule = true := by decide +kernel

theorem validator_rejects_unknown_throw_tag :
    validationErrorIs invalidUnknownThrowValidationModule
      "unknown tag" = true := by decide +kernel

theorem validator_rejects_missing_throw_argument :
    validationErrorIs invalidThrowArgumentValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_missing_throw_ref_operand :
    validationErrorIs invalidThrowRefOperandValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_try_table_result_mismatch :
    validationErrorIs invalidTryTableResultValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_catch_ref_target_mismatch :
    validationErrorIs invalidCatchRefTargetValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_typed_try_table_catch :
    validationSucceeds validTryTableCatchValidationModule = true := by decide +kernel

theorem validator_rejects_br_on_null_scalar :
    validationErrorIs invalidBrOnNullScalarValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_br_on_non_null_target_mismatch :
    validationErrorIs invalidBrOnNonNullTargetValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_reference_branch :
    validationSucceeds validReferenceBranchValidationModule = true := by decide +kernel

theorem validator_rejects_broad_return_call_ref :
    validationErrorIs invalidBroadReturnCallRefValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_accepts_precise_return_call_ref :
    validationSucceeds validPreciseReturnCallRefValidationModule = true := by decide +kernel

theorem validator_rejects_ref_eq_on_anyref :
    validationErrorIs invalidRefEqAnyValidationModule
      "type mismatch" = true := by decide +kernel

theorem validator_rejects_uninitialized_local :
    validationErrorIs invalidUninitializedLocalValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_after_block :
    validationErrorIs invalidUninitializedLocalAfterBlockValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_in_else :
    validationErrorIs invalidUninitializedLocalInElseValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_from_if :
    validationErrorIs invalidUninitializedLocalFromIfValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_concrete_local :
    validationErrorIs invalidUninitializedConcreteLocalValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_accepts_initialized_local_after_set :
    validationSucceeds validInitializedLocalAfterSetValidationModule = true := by decide +kernel

theorem validator_accepts_initialized_local_after_tee :
    validationSucceeds validInitializedLocalAfterTeeValidationModule = true := by decide +kernel

theorem validator_accepts_initialized_local_read_in_block :
    validationSucceeds validInitializedLocalReadInBlockValidationModule = true := by decide +kernel

theorem validator_accepts_defaultable_local_read_before_set :
    validationSucceeds validDefaultableLocalReadBeforeSetValidationModule = true := by decide +kernel

theorem validator_rejects_uninitialized_local_after_loop :
    validationErrorIs invalidUninitializedLocalAfterLoopValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_after_try_table :
    validationErrorIs invalidUninitializedLocalAfterTryTableValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_after_nested_block :
    validationErrorIs invalidUninitializedLocalAfterNestedBlockValidationModule
      "uninitialized local" = true := by decide +kernel

theorem validator_rejects_uninitialized_local_after_unreachable :
    validationErrorIs invalidUninitializedLocalAfterUnreachableValidationModule
      "uninitialized local" = true := by decide +kernel

end Wasm.Examples.SmallStep

namespace Wasm

theorem early_br_out_of_scope_is_invalid :
    (match earlyBrInvalidModule.validate with
      | .error message => some message
      | .ok _ => none) = some "unknown label" := by decide +kernel

theorem callIndirectModule_valid :
    (match callIndirectModule.validate with
      | .ok () => true
      | .error _ => false) = true := by decide +kernel

theorem callIndirect_type_out_of_range_rejected :
    validationAccepts (validationModuleWith [.callIndirect 1 0]) = false := by decide +kernel

theorem returnCallIndirect_type_out_of_range_rejected :
    validationAccepts (validationModuleWith [.returnCallIndirect 1 0]) = false := by decide +kernel

theorem callRef_type_out_of_range_rejected :
    validationAccepts (validationModuleWith [.callRef 1]) = false := by decide +kernel

theorem returnCallRef_type_out_of_range_rejected :
    validationAccepts (validationModuleWith [.returnCallRef 1]) = false := by decide +kernel

theorem gc_type_out_of_range_rejected :
    validationAccepts (validationModuleWith [.gc (.structNew 0)]) = false := by decide +kernel

end Wasm
