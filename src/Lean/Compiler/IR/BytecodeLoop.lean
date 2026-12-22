/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Init.Data.UInt.Basic
import Init.Data.UInt.Package
meta import Init.Data.String.Legacy
meta import Init.Data.ToString.Macro
meta import Init.Data.ToString.Name
meta import Init.Meta
meta import Init.While

/-!
The loop of the bytecode interpreter, see `src/library/ir_bytecode.h`. `step` defines the meaning of
each op over the primitives of a `Machine`, and `run` iterates `step` on the `Machine` of raw
memory. The command `bytecode_ops` defines the ops together with `step`.

As an example, the instruction `load_b8 A B C` with the operands `A = 16`, `B = 8` and `C = 24`
loads the 8-byte scalar at byte offset 24 of the object in slot 8 into slot 16, then continues with
the next instruction: `step s` is `k (next (setSlot s 16 (load s .b8 (slot s 8) 24)) 3)`.
-/

namespace Lean.IR.BytecodeLoop

set_option autoImplicit false

/-- the width of a scalar in bytes -/
inductive Width where
  | b1 | b2 | b4 | b8

/-- a number of arguments or fields -/
inductive Arity where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12

@[inline] def Arity.toNat : Arity → Nat
  | .a0 => 0 | .a1 => 1 | .a2 => 2 | .a3 => 3 | .a4 => 4 | .a5 => 5 | .a6 => 6 | .a7 => 7 | .a8 => 8
  | .a9 => 9 | .a10 => 10 | .a11 => 11 | .a12 => 12

/--
The machine that bytecode runs on. A state `s : σ` has the current instruction, the frame of the
current function with 8-byte slots at byte offsets, the constant pool of the current function, the
call records of the bytecode calls since the last entry from C, and a heap of Lean objects. The
first transition from a state consumes it, and `n` is the number of operands of the current
instruction. `Prim` is the type of the `lean.h` functions that a machine runs itself.
-/
class Machine (Prim : outParam Type) (σ : Type) where
  /-- operand `i` of the current instruction -/
  opnd : σ → Nat → UInt64
  /-- continues with the next instruction -/
  next : σ → (n : Nat) → σ
  /-- continues with the branch target in operand `i` -/
  jump : σ → (i : Nat) → σ
  slot : σ → (off : UInt64) → UInt64
  setSlot : σ → (off v : UInt64) → σ
  /-- the parallel move of the slot of operand `m + i` to the slot of operand `i`, for `i < m` -/
  moveSlots : σ → (m : Nat) → σ
  const : σ → (i : UInt64) → UInt64
  /-- the scalar of width `w` at byte offset `off` of the object `o` -/
  load : σ → (w : Width) → (o off : UInt64) → UInt64
  store : σ → (w : Width) → (o off v : UInt64) → σ
  inc : σ → (o m : UInt64) → σ
  incRef : σ → (o m : UInt64) → σ
  dec : σ → (o : UInt64) → σ
  decRef : σ → (o : UInt64) → σ
  del : σ → (o : UInt64) → σ
  isExclusive : σ → (o : UInt64) → Bool
  tag : σ → (o : UInt64) → UInt64
  setTag : σ → (o t : UInt64) → σ
  allocCtor : σ → (tag fields scalars : UInt64) → σ × UInt64
  /-- releases the first `m` fields of the exclusive object `o` -/
  releaseFields : σ → (o m : UInt64) → σ
  allocClosure : σ → (fn arity fixed : UInt64) → σ × UInt64
  /-- stores the environment and options of the interpreter in the closure `o` -/
  setCtx : σ → (o : UInt64) → σ
  boxFloat : σ → (bits : UInt64) → (single : Bool) → σ × UInt64
  unboxFloat : σ → (o : UInt64) → (single : Bool) → UInt64
  /-- the application of the closure `f` to `m` arguments in the slots from `off` on -/
  applyN : σ → (f m off : UInt64) → σ × UInt64
  /-- the application of the closure `f` to the arguments `args i` for `i < m` -/
  apply : σ → (f : UInt64) → (m : Arity) → (args : Nat → UInt64) → σ × UInt64
  /-- `papply_m` enters the bytecode of its closure directly -/
  canApplyFast : σ → (m : Arity) → Bool
  applyFast : σ → (m : Arity) → σ
  /-- records the end `off` of the frame for code that leaves the bytecode -/
  sync : σ → (off : UInt64) → σ
  /-- the C function `f` with the constant `c` and the frame, see `bc_helpers` -/
  helper : σ → (f c : UInt64) → σ × UInt64
  /-- the native function `f` on the arguments `args i` for `i < m`, with a result of width `w` -/
  ncall : σ → (f : UInt64) → (m : Arity) → (w : Width) → (args : Nat → UInt64) → σ × UInt64
  /-- the op `ext`, see `lean_bc_ext` -/
  ext : σ → σ
  /-- whether the constant site `i` holds its value, see `ldconst` -/
  isConstLoaded : σ → (i : UInt64) → Bool
  loadedConst : σ → (i : UInt64) → UInt64
  /-- a call of the function `fn` on the frame at `off` that returns to the current state -/
  callFn : σ → (fn off : UInt64) → σ × UInt64
  /-- a call of `fn` on the frame at `off` that returns into the slot of operand 0 -/
  pushCall : σ → (fn off : UInt64) → (n : Nat) → σ
  tailCall : σ → (fn : UInt64) → σ
  /-- whether there is no call record to return to -/
  isBase : σ → Bool
  popCall : σ → (v : UInt64) → σ
  /-- whether the current instruction is a `link` of a function whose bytecode exists -/
  isLinked : σ → Bool
  enterLinked : σ → σ
  linkCall : σ → σ × UInt64
  unreachable : σ → UInt64
  /-- the `lean.h` function `p` on the arguments `args i`, see `bytecode_ops` -/
  prim : σ → (p : Prim) → (args : Nat → UInt64) → σ × UInt64

open Machine

/-! ## Commands -/

/-- the constructor `n` of `ty` -/
meta def ctorId (n : String) (ty : Name := .anonymous) : Ident := mkIdent (.str ty n)

/-- `s` with `f c` in place of each character `c` -/
meta def expand (s : String) (f : Char → String) : String :=
  s.foldl (init := "") fun r c => r ++ f c

/-- `@n` in the C code of the following commands is the parameter `#n` as an object -/
meta def cCode (s : String) : StrLit :=
  Syntax.mkStrLit (expand s fun c => if c == '@' then "(lean_object *)#" else c.toString)

/-- the identifiers `a0` to `a(n - 1)` -/
meta def argIds (n : Nat) : Array Ident := (Array.range n).map fun i => ctorId s!"a{i}"

/-- the terms `args 0` to `args (n - 1)` -/
meta def argTerms (args : Ident) (n : Nat) : MacroM (Array Term) :=
  (Array.range n).mapM fun i => `(($args $(quote i)))

/-- `c_fn f a b := "code"` declares a function on `UInt64` by the inline C expression `code` -/
local syntax (docComment)? "c_fn " ident ident* (" : " term)? " := " str : command
local macro_rules
  | `($[$doc]? c_fn $f $as* $[: $ty]? := $s) => do
    `($[$doc]? @[extern $(mkIdent `c):ident inline $(cCode s.getString)]
      opaque $f ($as* : UInt64) : $(ty.getD (← `(UInt64))))

/--
`c_family f lo to hi := "code"` declares `f fp g m args` for `lo ≤ m ≤ hi` by the inline C
expression `code`, where `#2` is `g`, `$` is `m`, and `~`, `%` and `&` are the lists of the types, the
arguments, and the arguments as objects.
-/
local macro "c_family " f:ident lo:num " to " hi:num " := " s:str : command => do
  let args := mkIdent `args
  let mut cmds := #[]
  let mut pats : Array Term := #[]
  let mut calls : Array Term := #[]
  for m in List.range' lo.getNat (hi.getNat + 1 - lo.getNat) do
    let list (x : Nat → String) := ", ".intercalate ((List.range m).map x)
    let code := expand s.getString fun
      | '$' => toString m
      | '~' => if m == 0 then "void" else list fun _ => "uint64_t"
      | '%' => list fun i => s!"#{i + 3}"
      | '&' => list fun i => s!"@{i + 3}"
      | c => c.toString
    let fm := mkIdent (f.getId.appendAfter s!"_{m}")
    cmds := cmds.push (← `(command| c_fn $fm fp f $(argIds m)* := $(quote code)))
    let xs ← argTerms args m
    let pat ← if m == hi.getNat then `(_) else `(.$(ctorId s!"a{m}"))
    pats := pats.push pat
    calls := calls.push (← `($fm fp f $xs*))
  cmds := cmds.push (← `(
    @[inline] def $f (fp f : UInt64) (m : Arity) ($args : Nat → UInt64) : UInt64 :=
      match m with $[| $pats => $calls]*))
  return ⟨mkNullNode cmds⟩

syntax opNumbers := num " to " num
syntax opNames := ident+
syntax opRange := ident " in " (opNumbers <|> opNames)
syntax opAlt := "| " ident (" for " opRange,+)? " => " term
syntax primAlt := "| " ident " = " ident ident+

/--
`bytecode_ops step s k done …` defines the type `Op` of the ops and `step op s k done`:
* `| op => t` is an op with the meaning `t`.
* `| op_m for m in 1 to 8 => t` is the family of the ops `op_1` to `op_8`.
* `prims p n => t where | natAdd = lean_nat_add obj obj …` is an op for each function of `lean.h`,
  with the types of its arguments. It has the meaning `t`, where `p : Prim` is the function and `n`
  its arity. `Raw.prim` runs a `Prim`, and `Op.ofExtern?` maps the C name to the op and the arity.
-/
local syntax "bytecode_ops " ident ident ident ident opAlt+
  "prims " ident ident " => " term " where" primAlt+ : command

/-- the instances of the variables of a family: the suffix of the op, and the value -/
meta def instances (rs : Array Syntax) :
    MacroM (Array (Array (Ident × String × Term))) := do
  let mut res := #[#[]]
  for r in rs do
    let (x, vs) : Ident × Array (String × Ident) ← match r with
      | `(opRange| $x:ident in $lo:num to $hi:num) =>
        let ns := (List.range' lo.getNat (hi.getNat + 1 - lo.getNat)).toArray
        pure (x, ← ns.mapM fun n => return (toString n, ctorId s!"a{n}" `Arity))
      | `(opRange| $x:ident in $ws:ident*) =>
        pure (x, ← ws.mapM fun w => return (w.getId.toString, mkIdent (`Width ++ w.getId)))
      | _ => Macro.throwUnsupported
    res := res.flatMap fun inst => vs.map fun (n, v) => inst.push (x, n, ⟨v⟩)
  return res

local macro_rules
  | `(bytecode_ops $step $s $k $done $alts:opAlt*
      prims $p $n => $primRhs where $table:primAlt*) => do
    let mut ops : Array (Ident × Term) := #[]
    for alt in alts do
      let `(opAlt| | $op $[for $rs,*]? => $t) := alt | Macro.throwUnsupported
      for inst in ← instances ((rs.map (·.getElems.raw)).getD #[]) do
        let parts := (op.getId.toString.splitOn "_").map fun c =>
          (inst.find? (·.1.getId.toString == c)).elim c (·.2.1)
        let t ← inst.foldrM (init := t) fun (x, _, v) t => `((fun $x => $t) $v)
        ops := ops.push (ctorId ("_".intercalate parts), t)
    let mut names := #[]
    let mut cmds := #[]
    let mut runs : Array Term := #[]
    let mut cnames : Array Term := #[]
    let mut externs : Array Term := #[]
    let args := mkIdent `args
    for prim in table do
      let `(primAlt| | $f = $cf $tys*) := prim | Macro.throwUnsupported
      let casts ← tys.mapIdxM fun i ty => match ty.getId with
        | `obj => return s!"@{i + 2}"
        | `u32 => return s!"(uint32_t)#{i + 2}"
        | `usize => return s!"(size_t)#{i + 2}"
        | `u64 => return s!"#{i + 2}"
        | _ => Macro.throwErrorAt ty "unknown type"
      let code := s!"(uint64_t){cf.getId}({", ".intercalate casts.toList})"
      let cfn := mkIdent (`Raw ++ f.getId)
      names := names.push f
      cmds := cmds.push (← `(command| c_fn $cfn fp $(argIds tys.size)* := $(quote code)))
      runs := runs.push (← `($cfn fp $(← argTerms args tys.size)*))
      cnames := cnames.push (quote cf.getId.toString)
      externs := externs.push (← `(some (.$f, $(quote tys.size))))
      let prim := mkIdent (`Prim ++ f.getId)
      ops := ops.push (f, ← `((fun $p $n => $primRhs) $prim $(quote tys.size)))
    cnames := cnames.push (← `(_))
    externs := externs.push (← `(none))
    let (opIds, rhss) := ops.unzip
    let Op := mkIdent `Op
    let Prim := mkIdent `Prim
    return mkNullNode <| #[
      ← `(public inductive $Op where $[| $opIds:ident]* deriving Inhabited),
      ← `(inductive $Prim where $[| $names:ident]*)] ++ cmds ++ #[
      ← `(@[inline] def $(mkIdent `Raw.prim) (fp : UInt64) (p : $Prim) ($args : Nat → UInt64) :
              UInt64 :=
            match p with $[| .$names => $runs]*),
      ← `(public def $(mkIdent `Op.ofExtern?) (cname : String) : Option ($Op × Nat) :=
            match cname with $[| $cnames => $externs]*),
      ← `(@[macro_inline] def $step {σ α : Type} [$(mkIdent `Machine) $Prim σ] (op : $Op) ($s : σ)
              ($k : σ → α) ($done : UInt64 → α) : α :=
            let $s := $s
            match op with $[| .$opIds => $rhss]*)]

/-
`foldN` and the definitions up to `step` are `macro_inline`, so that they have no compiled code of
their own. Their bodies therefore let-bind each argument that they use twice. `slotFrom` is
`inline`: its callers apply it partially, and `macro_inline` turns a partial application into a
closure.
-/

/-- `f (m - 1) (… (f 0 a))`, unrolled for `m ≤ 8` -/
@[macro_inline] def foldN {α : Type} (m : Arity) (f : Nat → α → α) (a : α) : α :=
  match m with
  | .a1 => f 0 a
  | .a2 => f 1 (f 0 a)
  | .a3 => f 2 (f 1 (f 0 a))
  | .a4 => f 3 (f 2 (f 1 (f 0 a)))
  | .a5 => f 4 (f 3 (f 2 (f 1 (f 0 a))))
  | .a6 => f 5 (f 4 (f 3 (f 2 (f 1 (f 0 a)))))
  | .a7 => f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 a))))))
  | .a8 => f 7 (f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 a)))))))
  | _ => a

section
variable {P σ : Type} [Machine P σ] {α : Type}

@[macro_inline] def slotOf (s : σ) (i : Nat) : UInt64 := let s := s; slot s (opnd s i)
@[macro_inline] def setSlotOf (s : σ) (i : Nat) (v : UInt64) : σ :=
  let s := s; setSlot s (opnd s i) v
/-- the slot of operand `i₀ + i` -/
@[inline] def slotFrom (s : σ) (i₀ i : Nat) : UInt64 := slotOf s (i₀ + i)
/-- `A := v`, then the next instruction -/
@[macro_inline] def put (s : σ) (n : Nat) (v : UInt64) : σ := next (setSlotOf s 0 v) n
/-- `A := r.2` in the state `r.1`, then the next instruction -/
@[macro_inline] def setA (n : Nat) (r : σ × UInt64) : σ := let r := r; put r.1 n r.2
@[macro_inline] def box (v : UInt64) : UInt64 := (v <<< 1) ||| 1
@[macro_inline] def isScalar (o : UInt64) : Bool := o &&& 1 == 1
@[macro_inline] def toU64 (b : Bool) : UInt64 := if b then 1 else 0
@[macro_inline] def branch (s : σ) (c : Bool) (k : σ → α) : α :=
  let s := s; if c then k (jump s 2) else k (next s 3)

@[macro_inline] def ret (s : σ) (v : UInt64) (k : σ → α) (done : UInt64 → α) : α :=
  let s := s; let v := v
  if isBase s then done v else k (popCall s v)

/-- `pcall_m A B X0 … FN`: the arguments go to the slots `B + 8 * i` -/
@[macro_inline] def setArg (off : UInt64) (i : Nat) (s : σ) : σ :=
  let s := s
  setSlot s (off + 8 * i.toUInt64) (slotOf s (2 + i))

@[macro_inline] def pcall (s : σ) (m : Arity) : σ :=
  let s := s
  let off := opnd s 1
  let s := foldN m (setArg off) s
  pushCall s (opnd s (2 + m.toNat)) off (3 + m.toNat)

/-- `papply_m A B E X0 …` -/
@[macro_inline] def papply (s : σ) (m : Arity) (k : σ → α) : α :=
  let s := s
  if canApplyFast s m then k (applyFast s m) else
    let s := sync s (opnd s 2)
    k (setA (3 + m.toNat) (apply s (slotOf s 1) m (slotFrom s 3)))

/-- `ctor_m A B C X0 …` and `reuse_m A B C D X0 …`: the fields of `o` from the operands `i₀ + i` -/
@[macro_inline] def setField (o : UInt64) (i₀ i : Nat) (s : σ) : σ :=
  let s := s
  store s .b8 o (8 + 8 * i.toUInt64) (slotOf s (i₀ + i))

@[macro_inline] def setFields (s : σ) (m : Arity) (i₀ : Nat) (o : UInt64) : σ :=
  let o := o
  next (setSlotOf (foldN m (setField o i₀) s) 0 o) (i₀ + m.toNat)

@[macro_inline] def reuse (s : σ) (m : Arity) (k : σ → α) : α :=
  let s := s
  let o := slotOf s 1
  let c := opnd s 2
  if isScalar o then
    let (s, o) := allocCtor s (c &&& 255) m.toNat.toUInt64 (opnd s 3)
    k <| setFields s m 4 o
  else if c >>> 8 != 0 then k <| setFields (setTag s o c) m 4 o
  else k <| setFields s m 4 o

/-- `ncall_m_w A E X0 … F` -/
@[macro_inline] def ncallOp (s : σ) (m : Arity) (w : Width) : σ :=
  let s := s
  let s := sync s (opnd s 1)
  setA (3 + m.toNat) (ncall s (const s (opnd s (2 + m.toNat))) m w (slotFrom s 2))

/-- `p A X0 …` for a `lean.h` function `p` of `n` arguments -/
@[macro_inline] def primOp (s : σ) (p : P) (n : Nat) : σ :=
  let s := s; setA (1 + n) (prim s p (slotFrom s 1))

end

/-!
One instruction: `k` of the next state, or `done` of the value that the bytecode returns to C. The
lowering relies on the order of the ops in a family, see `BytecodeLower.emitN`. The ops at the end
run the frequent functions of `lean.h`; the op `ext` runs the others in C, see `lean_bc_ext`.
-/

bytecode_ops step s k done
  | mov => k <| put s 2 (slotOf s 1)
  | movi => k <| put s 2 (opnd s 1)
  | movk => k <| put s 2 (const s (opnd s 1))
  | load_w for w in b8 b4 b2 b1 => k <| put s 3 (load s w (slotOf s 1) (opnd s 2))
  | store_w for w in b8 b4 b2 b1 => k <| next (store s w (slotOf s 0) (opnd s 1) (slotOf s 2)) 3
  | proj_inc =>
    let o := load s .b8 (slotOf s 1) (opnd s 2)
    k <| put (inc s o 1) 3 o
  | alloc_ctor => k <| setA 4 (allocCtor s (opnd s 1) (opnd s 2) (opnd s 3))
  | set_tag => k <| next (setTag s (slotOf s 0) (opnd s 1)) 2
  | reset =>
    let o := slotOf s 1
    if isExclusive s o then k <| put (releaseFields s o (opnd s 2)) 3 o
    else k <| put (decRef s o) 3 (box 0)
  | inc => k <| next (inc s (slotOf s 0) 1) 1
  | inc_n => k <| next (inc s (slotOf s 0) (opnd s 1)) 2
  | inc_ref => k <| next (incRef s (slotOf s 0) 1) 1
  | inc_ref_n => k <| next (incRef s (slotOf s 0) (opnd s 1)) 2
  | dec => k <| next (dec s (slotOf s 0)) 1
  | dec_ref => k <| next (decRef s (slotOf s 0)) 1
  | del => k <| next (del s (slotOf s 0)) 1
  | is_shared => k <| put s 2 (toU64 !(isExclusive s (slotOf s 1)))
  | is_tagged_ptr => k <| put s 2 (toU64 !(isScalar (slotOf s 1)))
  | box => k <| put s 2 (box (slotOf s 1))
  | unbox => k <| put s 2 (slotOf s 1 >>> 1)
  | jmp => k <| jump s 0
  | br_eq => branch s (slotOf s 0 == opnd s 1) k
  | br_ne => branch s (slotOf s 0 != opnd s 1) k
  | br_tag_eq => branch s (tag s (slotOf s 0) == opnd s 1) k
  | br_tag_ne => branch s (tag s (slotOf s 0) != opnd s 1) k
  | br_scalar => if isScalar (slotOf s 0) then k (jump s 1) else k (next s 2)
  | ret => ret s (slotOf s 0) k done
  | reti => ret s (opnd s 0) k done
  | unreachable => done (unreachable s)
  | call => k <| setA 3 (callFn s (opnd s 2) (opnd s 1))
  | tailcall => k <| tailCall s (opnd s 0)
  | pcall_m for m in 1 to 8 => k <| pcall s m
  | apply_n =>
    let s := sync s (opnd s 4)
    k <| setA 5 (applyN s (slotOf s 1) (opnd s 2) (opnd s 3))
  | papply_m for m in 1 to 4 => papply s m k
  | alloc_closure => k <| setA 4 (allocClosure s (const s (opnd s 3)) (opnd s 1) (opnd s 2))
  | set_ctx => k <| next (setCtx s (slotOf s 0)) 1
  | ldconst =>
    if isConstLoaded s (opnd s 1) then k <| put s 5 (loadedConst s (opnd s 1)) else
      let s := sync s (opnd s 2)
      k <| setA 5 (helper s (const s (opnd s 4)) (const s (opnd s 3)))
  | link =>
    if isLinked s then k (enterLinked s) else
      let (s, v) := linkCall s
      ret s v k done
  | helper =>
    let s := sync s (opnd s 1)
    k <| setA 4 (helper s (const s (opnd s 3)) (const s (opnd s 2)))
  | jmp_mov_m for m in 1 to 8 => k <| jump (moveSlots s m.toNat) (2 * m.toNat)
  | tailcall_mov_m for m in 1 to 8 => k <| tailCall (moveSlots s m.toNat) (opnd s (2 * m.toNat))
  | ctor_m for m in 1 to 8 =>
    let (s, o) := allocCtor s (opnd s 1) m.toNat.toUInt64 (opnd s 2)
    k <| setFields s m 3 o
  | reuse_m for m in 1 to 8 => reuse s m k
  | box_float => k <| setA 2 (boxFloat s (slotOf s 1) false)
  | unbox_float => k <| put s 2 (unboxFloat s (slotOf s 1) false)
  | box_float32 => k <| setA 2 (boxFloat s (slotOf s 1) true)
  | unbox_float32 => k <| put s 2 (unboxFloat s (slotOf s 1) true)
  | ncall_m_w for m in 0 to 12, w in b8 b4 b2 b1 => k <| ncallOp s m w
  | ext => k <| ext s
  prims p n => k <| primOp s p n where
    | natAdd = lean_nat_add obj obj
    | natSub = lean_nat_sub obj obj
    | natDecEq = lean_nat_dec_eq obj obj
    | natDecLt = lean_nat_dec_lt obj obj
    | natDecLe = lean_nat_dec_le obj obj
    | uint32Add = lean_uint32_add u32 u32
    | uint32Sub = lean_uint32_sub u32 u32
    | uint32DecEq = lean_uint32_dec_eq u32 u32
    | uint32DecLt = lean_uint32_dec_lt u32 u32
    | uint32ToNat = lean_uint32_to_nat u32
    | uint64DecEq = lean_uint64_dec_eq u64 u64
    | uint64DecLt = lean_uint64_dec_lt u64 u64
    | unboxUInt64 = lean_unbox_uint64 obj
    | boxUInt64 = lean_box_uint64 u64
    | arrayGetSize = lean_array_get_size obj
    | arrayGetBorrowed = lean_array_get_borrowed obj obj obj
    | arrayFGetBorrowed = lean_array_fget_borrowed obj obj
    | stringLength = lean_string_length obj
    | natMul = lean_nat_mul obj obj
    | natMod = lean_nat_mod obj obj
    | intDecEq = lean_int_dec_eq obj obj
    | uint32Mul = lean_uint32_mul u32 u32
    | uint32ShiftRight = lean_uint32_shift_right u32 u32
    | uint32DecLe = lean_uint32_dec_le u32 u32
    | uint64Add = lean_uint64_add u64 u64
    | uint64Mul = lean_uint64_mul u64 u64
    | uint64Xor = lean_uint64_xor u64 u64
    | uint64ShiftRight = lean_uint64_shift_right u64 u64
    | uint64ToUSize = lean_uint64_to_usize u64
    | usizeAdd = lean_usize_add usize usize
    | usizeSub = lean_usize_sub usize usize
    | usizeLAnd = lean_usize_land usize usize
    | usizeDecLt = lean_usize_dec_lt usize usize
    | usizeOfNat = lean_usize_of_nat obj
    | arrayUGetBorrowed = lean_array_uget_borrowed obj usize
    | arrayUSet = lean_array_uset obj usize obj
    | arraySet = lean_array_set obj obj obj
    | arraySwap = lean_array_swap obj obj obj

/-! The constants that `src/library/ir_bytecode.h` shares, see `layoutMatches` -/

/-- the size and the alignment of a value stack; its header is at `fp &&& ~~~(stackSize - 1)` -/
public abbrev stackSize : UInt64 := 0x4000000
/-- a frame that starts beyond this offset in its value stack overflows the stack -/
public abbrev stackLimit : UInt64 := 0x3e00000
/-- the largest frame -/
public abbrev maxFrame : UInt64 := 0x80000
/-- the return record of a call is in the `record` bytes before the frame of the callee -/
public abbrev record : UInt64 := 32
/-- the words of the op field of an instruction -/
public abbrev opWords : UInt64 := 2
/-- the size of a `bc_rt`, whose code is at offset 0 -/
public abbrev rtSize : UInt64 := 24
/-- the offset of the constant pool in a `bc_rt` -/
public abbrev rtConstsOff : UInt64 := 8
/-- the offset of the code of the op `link` in a `bc_rt` -/
public abbrev rtLinkOff : UInt64 := 16

/-- whether the constants of `src/library/ir_bytecode.h` are the ones above; a frame fits between
`stackLimit` and the inaccessible last `guard` bytes of a value stack -/
@[export lean_bc_layout_matches]
def layoutMatches (size limit guard rec opw rt consts link : UInt64) : Bool :=
  size == stackSize && limit == stackLimit && rec == record && opw == opWords && rt == rtSize &&
    consts == rtConstsOff && link == rtLinkOff && maxFrame ≤ size - limit - guard

/-! The machine of raw memory. A state holds the frame, the current instruction and constant pool,
and the frame that the current entry from C started with; the memory is implicit. Every primitive
with an effect returns the frame pointer `fp`, and every primitive takes the `fp` of the current
state, so that the compiler keeps their order. -/

namespace Raw

c_fn readOp ip : Op := "*(uint8_t *)(#1)"
c_fn code32 a := "(uint64_t)*(uint32_t *)(#1)"
c_fn jumpBy ip a := "(uint64_t)((char *)(#1) + 4 * (ptrdiff_t)(int32_t)*(uint32_t *)(#2))"
c_fn ldk a := "*(uint64_t *)(#1)"
c_fn ld64 fp a := "*(uint64_t *)(#2)"
c_fn ld32 fp a := "(uint64_t)*(uint32_t *)(#2)"
c_fn ld16 fp a := "(uint64_t)*(uint16_t *)(#2)"
c_fn ld8 fp a := "(uint64_t)*(uint8_t *)(#2)"
c_fn st64 fp a v := "(*(uint64_t *)(#2) = #3, #1)"
c_fn st32 fp a v := "(*(uint32_t *)(#2) = (uint32_t)#3, #1)"
c_fn st16 fp a v := "(*(uint16_t *)(#2) = (uint16_t)#3, #1)"
c_fn st8 fp a v := "(*(uint8_t *)(#2) = (uint8_t)#3, #1)"
/-- `x`, after the effects that returned `fp` -/
c_fn after fp x := "((void)#1, #2)"
c_fn moves fp ip m :=
  "({ uint64_t * f_ = (uint64_t *)#1; const uint32_t * o_ = (const uint32_t *)(#2 + 8); \
    uint64_t v_[8]; \
    for (unsigned i_ = 0; i_ < #3; i_++) v_[i_] = *(uint64_t *)((char *)f_ + o_[#3 + i_]); \
    for (unsigned i_ = 0; i_ < #3; i_++) *(uint64_t *)((char *)f_ + o_[i_]) = v_[i_]; #1; })"
c_fn incN fp o m := "(lean_inc_n(@2, #3), #1)"
c_fn incRefN fp o m := "(lean_inc_ref_n(@2, #3), #1)"
c_fn dec fp o := "(lean_dec(@2), #1)"
c_fn decRef fp o := "(lean_dec_ref(@2), #1)"
c_fn del fp o := "(lean_del_object(@2), #1)"
c_fn isExclusive fp o : Bool := "lean_is_exclusive(@2)"
c_fn objTag fp o := "(uint64_t)lean_obj_tag(@2)"
c_fn setTag fp o t := "(lean_ctor_set_tag(@2, (uint8_t)#3), #1)"
c_fn allocCtor fp tag m sz := "(uint64_t)lean_alloc_ctor(#2, #3, #4)"
c_fn releaseFields fp o m :=
  "({ for (unsigned i_ = 0; i_ < #3; i_++) lean_ctor_release(@2, i_); #1; })"
c_fn allocClosure fp f ar m := "(uint64_t)lean_alloc_closure((void *)#2, #3, #4)"
/-- stores the words 4 and 5 of the value stack header `h` as the fixed arguments 1 and 2 of `o` -/
c_fn setCtx fp o h :=
  "({ lean_object ** x_ = lean_closure_arg_cptr(@2); uint64_t * h_ = (uint64_t *)#3; \
    lean_inc((lean_object *)h_[4]); lean_inc((lean_object *)h_[5]); \
    x_[1] = (lean_object *)h_[4]; x_[2] = (lean_object *)h_[5]; #1; })"
c_fn boxF64 fp v := "({ double d_; __builtin_memcpy(&d_, &#2, 8); (uint64_t)lean_box_float(d_); })"
c_fn boxF32 fp v :=
  "({ float f_; uint32_t u_ = (uint32_t)#2; __builtin_memcpy(&f_, &u_, 4); \
    (uint64_t)lean_box_float32(f_); })"
c_fn unboxF64 fp o :=
  "({ double d_ = lean_unbox_float(@2); uint64_t v_; __builtin_memcpy(&v_, &d_, 8); v_; })"
c_fn unboxF32 fp o :=
  "({ float f_ = lean_unbox_float32(@2); uint32_t u_; __builtin_memcpy(&u_, &f_, 4); \
    (uint64_t)u_; })"
c_fn applyN fp f m off := "(uint64_t)lean_apply_n(@2, #3, (lean_object **)(#1 + #4))"
c_family apply 1 to 4 := "(uint64_t)lean_apply_$(@2, &)"
c_fn closureArity fp f := "(uint64_t)lean_closure_arity(@2)"
c_fn closureNumFixed fp f := "(uint64_t)lean_closure_num_fixed(@2)"
c_fn closureFun fp f := "(uint64_t)lean_closure_fun(@2)"
c_fn closureArgs fp f := "(uint64_t)lean_closure_arg_cptr(@2)"
/-- the C function of closures of bytecode functions with `arity ≤ 16` parameters -/
c_fn cstub arity := "({ extern void * const bc_cstub_table[]; (uint64_t)bc_cstub_table[#1]; })"
c_fn freeObject fp o := "(lean_free_object(@2), #1)"
/-- copies the `n` words at `src` to `dst` -/
c_fn copyWords fp dst src n := "(__builtin_memcpy((void *)#2, (void *)#3, 8 * #4), #1)"
/-- increments the reference counts of the `n` objects at `a` -/
c_fn incWords fp a n :=
  "({ for (size_t i_ = 0; i_ < #3; i_++) lean_inc(((lean_object **)#2)[i_]); #1; })"
c_fn helper fp f c := "((uint64_t (*)(uint64_t, uint64_t *))#2)(#3, (uint64_t *)#1)"
c_family ncall 0 to 12 := "((uint64_t (*)(~))#2)(%)"
c_fn linkCall fp rt :=
  "({ extern uint64_t bc_link_call(void *, uint64_t *); \
    bc_link_call((void *)#2, (uint64_t *)#1); })"
/-- a call from C, see `enterFromC` -/
@[extern "lean_bc_enter"] opaque enter (fp ip kp : UInt64) : UInt64
/-- runs the op `ext` at `ip` and returns the next instruction -/
@[extern "lean_bc_ext"] opaque ext (fp ip : UInt64) : UInt64
/-- throws a stack space exception if the offset `cfp &&& offMask` is greater than `limit` -/
c_fn checkStack fp cfp offMask limit :=
  "({ extern void bc_stack_overflow(void) __attribute__((noreturn)); \
    if (__builtin_expect((#2 & #3) > #4, 0)) bc_stack_overflow(); #1; })"
/-- throws a stack space exception if the native stack pointer is below `limit` -/
c_fn checkNativeStack fp limit :=
  "({ extern void bc_stack_overflow(void) __attribute__((noreturn)); \
    if (__builtin_expect((uint64_t)__builtin_frame_address(0) < #2, 0)) bc_stack_overflow(); #1; })"
c_fn unreachable fp := "(lean_internal_panic_unreachable(), (uint64_t)0)"
/-- the address `bc_rt_table + off` -/
c_fn rtTableAt off := "({ extern char * bc_rt_table; (uint64_t)(bc_rt_table + #1); })"
c_fn ldAcquire a := "__atomic_load_n((uint64_t *)(#1), __ATOMIC_ACQUIRE)"
@[inline] def rtOf (i : UInt64) : UInt64 := rtTableAt (rtSize * i)
@[inline] def rtCode (rt : UInt64) : UInt64 := ldAcquire rt
@[inline] def rtConsts (rt : UInt64) : UInt64 := ldAcquire (rt + rtConstsOff)

/-- the value stack header is at `fp &&& stackMask` -/
abbrev stackMask : UInt64 := ~~~(stackSize - 1)

structure Regs where
  fp : UInt64
  ip : UInt64
  kp : UInt64
  base : UInt64

@[inline] def Regs.opnd (s : Regs) (i : Nat) : UInt64 := code32 (s.ip + 4 * (opWords + i.toUInt64))
@[inline] def Regs.withFp (s : Regs) (fp : UInt64) : Regs := { s with fp }
/-- the state after an effect that returned `r` -/
@[inline] def Regs.withResult (s : Regs) (r : UInt64) : Regs × UInt64 :=
  (s.withFp (after r s.fp), r)
@[inline] def Regs.enter (s : Regs) (fp rt : UInt64) : Regs :=
  { s with fp, ip := rtCode rt, kp := rtConsts rt }
/--
Enters `rt` on the frame at `cfp`, after the effects that returned `fp`. The call record returns to
the instruction after the current one, which has `n` operands, and its result goes to operand 0.
-/
@[inline] def Regs.call (s : Regs) (fp cfp rt : UInt64) (n : Nat) : Regs :=
  let r := cfp - record
  let fp := st64 fp r fp
  let fp := st64 fp (r + 8) s.kp
  let fp := st64 fp (r + 16) (s.ip + 4 * (opWords + n.toUInt64))
  let fp := st64 fp (r + 24) (fp + s.opnd 0)
  s.enter (after fp cfp) rt

/--
The `bc_rt` of the closure `f` that `papply_m` applies if the op can enter its bytecode, else `0`.
The op enters the bytecode if `f` is a closure of a bytecode function with `m` missing arguments, for
the environment and options of the current interpreter (words 4 and 5 of the value stack header).
The fixed arguments of such a closure are `[index, env, opts, args...]`, see `bc_call_closure`.
-/
@[inline] def papplyRt (fp f m : UInt64) : UInt64 :=
  if isScalar f then 0 else
    let ar := closureArity fp f
    let xs := closureArgs fp f
    let h := fp &&& stackMask
    if ar != closureNumFixed fp f + m || ar > 16 || closureFun fp f != cstub ar ||
        ld64 fp (xs + 8) != ld64 fp (h + 32) || ld64 fp (xs + 16) != ld64 fp (h + 40) then 0
    else rtOf (ld64 fp xs >>> 1)

/-- `papply_m A B E X0 …` for a closure `f = fp[B]` with `papplyRt ≠ 0`: the callee frame at `E`
gets the arguments of `f` and `X0 …`, and the call record returns to the next instruction. The
closure is consumed as by `lean_apply_m`. -/
@[inline] def Regs.applyFast (s : Regs) (m : Arity) : Regs :=
  let f := ld64 s.fp (s.fp + s.opnd 1)
  let rt := papplyRt s.fp f m.toNat.toUInt64
  let cfp := s.fp + s.opnd 2
  let fp := checkStack s.fp cfp (stackSize - 1) stackLimit
  let xs := closureArgs fp f
  let n := closureNumFixed fp f - 3
  let fp := copyWords fp cfp (xs + 24) n
  let fp := foldN m (a := fp) fun i fp =>
    st64 fp (cfp + 8 * (n + i.toUInt64)) (ld64 fp (fp + s.opnd (3 + i)))
  let fp := if Raw.isExclusive fp f then
      freeObject (Raw.dec (Raw.dec fp (ld64 fp (xs + 8))) (ld64 fp (xs + 16))) f
    else Raw.decRef (incWords fp (xs + 24) n) f
  s.call fp cfp rt (3 + m.toNat)

@[inline] instance : Machine Prim Regs where
  opnd := Regs.opnd
  next s n := { s with ip := s.ip + 4 * (opWords + n.toUInt64) }
  jump s i := { s with ip := jumpBy s.ip (s.ip + 4 * (opWords + i.toUInt64)) }
  slot s off := ld64 s.fp (s.fp + off)
  setSlot s off v := s.withFp (st64 s.fp (s.fp + off) v)
  moveSlots s m := s.withFp (moves s.fp s.ip m.toUInt64)
  const s i := ldk (s.kp + 8 * i)
  load s w o off :=
    match w with
    | .b8 => ld64 s.fp (o + off) | .b4 => ld32 s.fp (o + off)
    | .b2 => ld16 s.fp (o + off) | .b1 => ld8 s.fp (o + off)
  store s w o off v :=
    match w with
    | .b8 => s.withFp (st64 s.fp (o + off) v) | .b4 => s.withFp (st32 s.fp (o + off) v)
    | .b2 => s.withFp (st16 s.fp (o + off) v) | .b1 => s.withFp (st8 s.fp (o + off) v)
  inc s o m := s.withFp (incN s.fp o m)
  incRef s o m := s.withFp (incRefN s.fp o m)
  dec s o := s.withFp (Raw.dec s.fp o)
  decRef s o := s.withFp (Raw.decRef s.fp o)
  del s o := s.withFp (Raw.del s.fp o)
  isExclusive s o := Raw.isExclusive s.fp o
  tag s o := objTag s.fp o
  setTag s o t := s.withFp (Raw.setTag s.fp o t)
  allocCtor s t m sz := s.withResult (Raw.allocCtor s.fp t m sz)
  releaseFields s o m := s.withFp (Raw.releaseFields s.fp o m)
  allocClosure s f ar m := s.withResult (Raw.allocClosure s.fp f ar m)
  setCtx s o := s.withFp (Raw.setCtx s.fp o (s.fp &&& stackMask))
  boxFloat s v single :=
    s.withResult (if single then boxF32 s.fp v else boxF64 s.fp v)
  unboxFloat s o single := if single then unboxF32 s.fp o else unboxF64 s.fp o
  applyN s f m off := s.withResult (Raw.applyN s.fp f m off)
  apply s f m args := s.withResult (Raw.apply s.fp f m args)
  canApplyFast s m := papplyRt s.fp (ld64 s.fp (s.fp + s.opnd 1)) m.toNat.toUInt64 != 0
  applyFast := Regs.applyFast
  sync s off := s.withFp (st64 s.fp (s.fp &&& stackMask) (s.fp + off))
  helper s f c := s.withResult (Raw.helper s.fp f c)
  ncall s f m w args :=
    let r := Raw.ncall s.fp f m args
    let r := match w with
      | .b8 => r | .b4 => r &&& 0xffffffff | .b2 => r &&& 0xffff | .b1 => r &&& 0xff
    (s.withFp (after r s.fp), r)
  ext s := { s with ip := Raw.ext s.fp s.ip }
  isConstLoaded s i :=
    let h := s.fp &&& stackMask
    i < ld64 s.fp (h + 24) && ld64 s.fp (ld64 s.fp (h + 8) + 16 * i) != 0
  loadedConst s i := ld64 s.fp (ld64 s.fp ((s.fp &&& stackMask) + 8) + 16 * i + 8)
  callFn s fn off :=
    let rt := rtOf fn
    s.withResult (enter (s.fp + off) (rtCode rt) (rtConsts rt))
  pushCall s fn off n :=
    let cfp := s.fp + off
    let fp := checkStack s.fp cfp (stackSize - 1) stackLimit
    s.call fp cfp (rtOf fn) n
  tailCall s fn := s.enter s.fp (rtOf fn)
  isBase s := s.fp == s.base
  popCall s v :=
    let r := s.fp - record
    let fp := st64 s.fp (ld64 s.fp (r + 24)) v
    { s with fp := after fp (ld64 fp r), ip := ld64 fp (r + 16), kp := ld64 fp (r + 8) }
  isLinked s := rtCode (s.ip - rtLinkOff) != s.ip
  enterLinked s := s.enter s.fp (s.ip - rtLinkOff)
  linkCall s := s.withResult (Raw.linkCall s.fp (s.ip - rtLinkOff))
  unreachable s := Raw.unreachable s.fp
  prim s p args := s.withResult (Raw.prim s.fp p args)

@[export lean_bc_run]
partial def run (fp ip kp base : UInt64) : UInt64 :=
  step (readOp ip) (⟨fp, ip, kp, base⟩ : Regs) (fun s => run s.fp s.ip s.kp s.base) id

/-- a call from C: checks both stacks, then runs the bytecode with `base = fp` -/
@[export lean_bc_enter]
def enterFromC (fp ip kp : UInt64) : UInt64 :=
  let fp := checkStack fp fp (stackSize - 1) stackLimit
  let fp := checkNativeStack fp (ld64 fp ((fp &&& stackMask) + 16))
  run fp ip kp fp

end Raw

end Lean.IR.BytecodeLoop
