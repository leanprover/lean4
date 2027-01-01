/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Prefix
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.ArrayInstruction
import all Lean.Kernel.VM.Refinement.BitTest
import all Lean.Kernel.VM.Refinement.BitTestCode
import all Lean.Kernel.VM.Refinement.WordSlice
import all Lean.Kernel.VM.Refinement.WordSliceCode
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Natural
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.WordCode
import all Lean.Kernel.VM.Refinement.WordComparison
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Symbolic

/-! Emit bit-vector conversions and operations that preserve the width of both operands. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot}

abbrev WordPair (env : Decls) (key : Name) :=
  Lower env → (n a b : Expr) → Emitter env (.app (.app (.app (.const key []) n) a) b)

def bitwise (env : Decls) (key : Name) : Option (WordPair env key) := do
  let ⟨op,impl⟩ ← Unsigned.plain? key
  let pat := Unsigned.comparisonPrefix key
  if ok : op.check (context env) [Wrapper.bv,Wrapper.fin] pat then
    return fun next n a b Γ ds => do
      let x ← next Γ a ds
      let y ← next Γ b x.decls
      if h : x.data? = some Word.ty ∧ y.data? = some Word.ty then
        return .typedBinary key _ impl x.code y.code Word.ty y.decls
          (x.grows.trans y.grows) fun p view keep link =>
            Unsigned.codePlain (op := op) (pat := pat)
              (fun ρ => ⟨_, inst_closed ρ a b n, rfl, rfl, rfl⟩) ok
              link (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
      else none
  else none

def unsignedOrder (env : Decls) (key : Name) : Option (WordPair env key) := do
  let ⟨r,impl⟩ ← Unsigned.predicate? key
  let pat := Unsigned.comparisonPrefix key
  let ok ← Unsigned.condition (context env) [Wrapper.bv,Wrapper.fin] r pat
  return fun next n a b Γ ds => do
    let x ← next Γ a ds
    let y ← next Γ b x.decls
    if h : x.data? = some Word.ty ∧ y.data? = some Word.ty then
      return .typedBinary key _ impl x.code y.code .bool y.decls
        (x.grows.trans y.grows) fun p view keep link =>
          Unsigned.codePredicate (r := r) (pat := pat)
            (fun ρ => ⟨_, inst_closed ρ a b n, rfl, rfl, rfl⟩)
            ⟨_,_,ok.head,ok.left,ok.right⟩
            link (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
    else none

abbrev Check (b : Bool) := Thunk (Decidable (b = true))

structure BitChecks (env : Decls) (fin : Bool) where
  low : Check (Word.BitTest.checkLow (context env) fin) := Thunk.mk fun _ => inferInstance
  high : Check (Word.BitTest.checkHigh (context env) fin) := Thunk.mk fun _ => inferInstance

-- Slot 2 carries the width. Symbolic reduction reserves slots 6 and 7
-- in final argument position for recursive children.
def maskPattern : Derive.Pattern :=
  .app (.app (.app (.app (.app (.app (.const ``HAnd.hAnd 3) (.hole 3)) (.hole 4)) (.hole 5))
    (.app (.app (.const ``instHAndOfAndOp 1) (.hole 6))
      (.app (.const ``BitVec.instAndOp 0) (.hole 2)))) (.hole 0)) (.hole 1)

def bitComparison : Derive.Pattern :=
  .proj ``Decidable 0 (Unsigned.comparisonPrefix ``instDecidableEqBitVec)

def masked (m b : Nat) : Value → Value
  | .nat x => .bool ((x &&& m) == b)
  | _ => .stuck `expectedNat

open Word.BitTest Word.Slice in
structure WordChecks (env : Decls) where
  nat : Check (Word.checkNat (context env)) := Thunk.mk fun _ => inferInstance
  negative : Check (checkNeg (context env)) := Thunk.mk fun _ => inferInstance
  signBit : Check (sign (context env)) := Thunk.mk fun _ => inferInstance
  bit : Check (test (context env)) := Thunk.mk fun _ => inferInstance
  indexed : BitChecks env true := {}
  defaulted : BitChecks env false := {}
  slice : Check (checkSlice (context env)) := Thunk.mk fun _ => inferInstance
  join : Check (checkJoin (context env)) := Thunk.mk fun _ => inferInstance
  bitAnd : Thunk (Option (WordPair env ``BitVec.and)) := Thunk.mk fun _ => bitwise env ``BitVec.and
  bitOr : Thunk (Option (WordPair env ``BitVec.or)) := Thunk.mk fun _ => bitwise env ``BitVec.or
  bitXor : Thunk (Option (WordPair env ``BitVec.xor)) := Thunk.mk fun _ => bitwise env ``BitVec.xor
  bitUdiv : Thunk (Option (WordPair env ``BitVec.udiv)) := Thunk.mk fun _ => bitwise env ``BitVec.udiv
  bitUmod : Thunk (Option (WordPair env ``BitVec.umod)) := Thunk.mk fun _ => bitwise env ``BitVec.umod
  bitUlt : Thunk (Option (WordPair env ``BitVec.ult)) := Thunk.mk fun _ => unsignedOrder env ``BitVec.ult
  bitUle : Thunk (Option (WordPair env ``BitVec.ule)) := Thunk.mk fun _ => unsignedOrder env ``BitVec.ule
  cmp : Thunk (Option (Unsigned.Condition (context env) [Wrapper.bv,Wrapper.fin] .eq bitComparison)) :=
    Thunk.mk fun _ => Unsigned.condition (context env) [Wrapper.bv,Wrapper.fin] .eq bitComparison
  mask : Check (Unsigned.Plain.land.check (context env) [Wrapper.bv,Wrapper.fin] maskPattern) :=
    Thunk.mk fun _ => inferInstance

-- Fuse the projected decision for (x &&& m) = t when m and t are word literals.
def maskField (nums : Option (PLift (Numerals env))) (lib : WordChecks env)
    (next : Lower env) (ds : DeclBuffer env) :
    (d : Expr) → Option (Output env Γ (.proj ``Decidable 0 d) ds)
  | .app (.app (.app (.const ``instDecidableEqBitVec []) n)
      (a@(.app (.app (.app (.app (.app (.app (.const ``HAnd.hAnd [_,_,_]) α) β) γ)
        (.app (.app (.const ``instHAndOfAndOp [_]) δ)
          (.app (.const ``BitVec.instAndOp []) w))) lhs) mask))) b => do
    let ⟨std⟩ ← nums
    let .isTrue words := lib.nat.get | none
    let ⟨.nat m,hm⟩ ← Prefix.word std words mask | none
    let ⟨.nat t,ht⟩ ← Prefix.word std words b | none
    let ok ← lib.cmp.get
    let .isTrue checked := lib.mask.get | none
    let x ← next Γ lhs ds
    if h : x.data? = some Word.ty then
      let decl : Decl := ⟨``instDecidableEqBitVec,1,1,0,.prim (.unary (masked m t)),false⟩
      return .scalar (x.decls.push decl) (.call x.decls.size #[x.code]) .bool
        (x.grows.trans (.push decl)) fun p fields hp => by
          rename_i ha
          obtain ⟨lt,atIndex⟩ := hp.last
          have hx := x.data h p fields ((Extends.push decl).trans hp)
          apply NatCode.ofSucc
          intro vs ρ limit bindings d s valid
          refine Realizes.unaryPrim (f := masked m t) valid lt ⟨_,_,by rw [atIndex]⟩
            (fun _ h => Realizes.demandOfEval (ty := Word.ty) h (hx.ready limit bindings)) ?_
          intro value st hv
          cases value <;> try exact ScalarType.bool.stuck _ _ _ _
          rename_i y
          have hu := hm p ρ st
          have hb := ht p ρ st
          have cl := Soundness.slots_closed (ρ.read_closed lhs) (ρ.read_closed mask)
            (ρ.read_closed w) (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed γ) (ρ.read_closed δ)
          have val : (Word.ty.rep (contextAt env p)).holds (.nat (y &&& m),st) (ρ.read a) := by
            rw [ha]
            exact Unsigned.Plain.sound (c := contextAt env p) (op := .land) (ls := [Wrapper.bv,Wrapper.fin])
              (v := .nat y) (u := .nat m) (pat := maskPattern) checked limit cl hv hu
              (by intro _ h; contradiction) (by intro _ h; contradiction)
          have closed := inst_closed ρ a b n
          obtain ⟨i,ei,small,left⟩ := Unsigned.projectLayers (c := contextAt env p) (v := .nat (y &&& m))
            (s := st) ok.left closed val (by intro _ h; contradiction)
          obtain ⟨j,ej,_,right⟩ := Unsigned.projectLayers (c := contextAt env p) (v := .nat t)
            (s := st) ok.right closed hb (by intro _ h; contradiction)
          cases ei
          cases ej
          have bit := Unsigned.cmpRet (r := .eq) ok.head limit closed small left right
          rw [ha] at bit
          exact .inl ⟨_,rfl,bit⟩
    else none
  | _ => none

-- Both tests use the same checked Boolean projection. Only a literal mask needs
-- the additional proof about the bitwise operation.
def wordEqField (nums : Option (PLift (Numerals env))) (lib : WordChecks env)
    (next : Lower env) (ds : DeclBuffer env) (d : Expr) :
    Option (Output env Γ (.proj ``Decidable 0 d) ds) := do
  if let some x := maskField (Γ := Γ) nums lib next ds d then return x
  match (dependent := true) d with
  | .app (.app (.app (.const ``instDecidableEqBitVec []) n) a) b => do
    let cmp ← lib.cmp.get
    let x ← next Γ a ds
    let y ← next Γ b x.decls
    if h : x.data? = some Word.ty ∧ y.data? = some Word.ty then
      return .call ``Nat.beq (.binary (Unsigned.predicate .eq)) rfl #[x.code,y.code] .bool y.decls
        (x.grows.trans y.grows) fun p view keep link =>
          Unsigned.codePredicate (r := .eq) (pat := bitComparison)
            (fun ρ => ⟨_, inst_closed ρ a b n, rfl, rfl, rfl⟩)
            ⟨_,_,cmp.head,cmp.left,cmp.right⟩ (.direct link.bound (implements link))
            (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
    else none
  | _ => none

def WordChecks.pair (check : WordChecks env) : (key : Name) → Option (WordPair env key)
  | ``BitVec.and => check.bitAnd.get
  | ``BitVec.or => check.bitOr.get
  | ``BitVec.xor => check.bitXor.get
  | ``BitVec.udiv => check.bitUdiv.get
  | ``BitVec.umod => check.bitUmod.get
  | ``BitVec.ult => check.bitUlt.get
  | ``BitVec.ule => check.bitUle.get
  | _ => none

open Word.BitTest Word.Slice in
def bitPair (env : Decls) (check : WordChecks env) : (key : Name) → Option (BinaryRule env key)
  | ``BitVec.ofNat =>
    if let .isTrue ok := check.nat.get then
      some ⟨``BitVec.ofNat, Scalar.binary Scalar.bits, rfl, .nat, .nat, Word.ty,
        fun link => NatCode.ofNatBV ok link.bound (implements link)⟩
    else none
  | ``BitVec.neg =>
    if let .isTrue ok := check.negative.get then
      some ⟨``BitVec.neg, .binary negate, rfl, .nat, Word.ty, Word.ty,
        fun link => negCode ok link.bound (implements link)⟩
    else none
  | ``BitVec.msb =>
    if let .isTrue ok := check.signBit.get then
      some ⟨``BitVec.msb, .binary signBit, rfl, .nat, Word.ty, .bool,
        fun link => signCode ok link.bound (implements link)⟩
    else none
  | ``Nat.testBit =>
    if let .isTrue ok := check.bit.get then
      some ⟨``Nat.testBit, .binary lsb, rfl, .nat, .nat, .bool,
        fun link => testCode ok link.bound (implements link)⟩
    else none
  | _ => none

open Word.BitTest in
def lowBit (next : Lower env) (fin : Bool) (bits : BitChecks env fin) (w a b : Expr) :
    Option (Emitter env (.app (.app (.app (.const (low fin) []) w) a) b)) := do
  if let .isTrue ok := bits.low.get then
    return fun Γ ds => do
      let x ← next Γ a ds
      let y ← next Γ b x.decls
      if h : x.data? = some Word.ty ∧ y.data? = some (idxTy fin) then
        return .call (low fin) (.ternary 6 (fun _ => lsb)) (by cases fin <;> rfl)
          #[.erased,x.code,y.code] .bool y.decls (x.grows.trans y.grows) fun p view keep link =>
            lowCode ok ⟨link.bound,implements link⟩
              (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
      else none
  else none

open Word.BitTest in
def highBit (next : Lower env) (fin : Bool) (bits : BitChecks env fin) (w a b : Expr) :
    Option (Emitter env (.app (.app (.app (.const (high fin) []) w) a) b)) := do
  if let .isTrue ok := bits.high.get then
    return fun Γ ds => do
      let n ← next Γ w ds
      let x ← next Γ a n.decls
      let y ← next Γ b x.decls
      if h : n.data? = some .nat ∧ x.data? = some Word.ty ∧ y.data? = some (idxTy fin) then
        return .call (high fin) (.ternary 7 (msb fin)) (by cases fin <;> rfl)
          #[n.code,x.code,y.code] .bool y.decls (n.grows.trans (x.grows.trans y.grows)) fun p view keep link =>
            highCode (f := fin) (by cases fin <;> exact ok) ⟨link.bound,implements link⟩
              (n.data h.1 p view (x.grows.trans (y.grows.trans keep)))
              (x.data h.2.1 p view (y.grows.trans keep)) (y.data h.2.2 p view keep)
      else none
  else none

def segment (next : Lower env) (key : Name) (mid : ScalarType) (w a b d : Expr)
    (ds : DeclBuffer env) (ne : key ≠ .anonymous) (form : BuiltinAt.generalForm key 4)
    (rule : ∀ p : Program, Word.Slice.Rule (contextAt env p) key mid) :
    Option (Output env Γ (.app (.app (.app (.app (.const key []) w) a) b) d) ds) := do
  if key == ``BitVec.append && (env.maxExponent?.isSome || env.maxShift?.isSome) then
    let .lit (.natVal nw) := (← next Γ w ds).code | none
    let .lit (.natVal na) := (← next Γ a ds).code | none
    if let some maxExp := env.maxExponent? then guard (nw + na ≤ maxExp)
    if let some maxSh := env.maxShift? then guard (na ≤ maxSh)
  let x ← next Γ a ds
  let y ← next Γ b x.decls
  let y := if key == ``BitVec.extractLsb' then y.guardNat? env.maxExponent? else y
  let z ← next Γ d y.decls
  if h : x.data? = some .nat ∧ y.data? = some mid ∧ z.data? = some Word.ty then
    match impl : builtin? key with
    | none => none
    | some op =>
      match ax : x.code, ay : y.code with
      | .lit (.natVal i), .lit (.natVal k) =>
        let decl : Decl := ⟨key,1,1,0,.prim (Word.Slice.fixed key op i k),false⟩
        return .scalar (z.decls.push decl) (.call z.decls.size #[z.code]) Word.ty
          (x.grows.trans (y.grows.trans (z.grows.trans (.push decl)))) fun p view hp => by
            obtain ⟨bound,entry⟩ := hp.last
            have keep := (Extends.push decl).trans hp
            refine Word.Slice.fixedCode (m := i) (k := k) (rule p) impl bound
              ⟨_,_,by rw [entry]⟩ ?_ ?_ (z.data h.2.2 p view keep)
            · rw [← ax]
              exact x.data h.1 p view (y.grows.trans (z.grows.trans keep))
            · rw [← ay]
              exact y.data h.2.1 p view (z.grows.trans keep)
      | _, _ => pure ()
      return .call key op impl #[.erased,x.code,y.code,z.code] Word.ty z.decls
        (x.grows.trans (y.grows.trans z.grows)) fun p view keep link =>
          Word.Slice.code (rule p) (link.general ne (by decide) form)
            (x.data h.1 p view (y.grows.trans (z.grows.trans keep)))
            (y.data h.2.1 p view (z.grows.trans keep)) (z.data h.2.2 p view keep)
  else none

def selectBitVec (check : WordChecks env) (next : Lower env) (e : Expr) : Option (Emitter env e) := do
  match (dependent := true) e with
  | .app (.app (.const key []) a) b =>
    let op ← bitPair env check key
    return fun _ ds => op.emit next a b ds
  | .app (.app (.app (.const ``BitVec.getLsb []) w) a) b => lowBit next true check.indexed w a b
  | .app (.app (.app (.const ``BitVec.getLsbD []) w) a) b => lowBit next false check.defaulted w a b
  | .app (.app (.app (.const ``BitVec.getMsb []) w) a) b => highBit next true check.indexed w a b
  | .app (.app (.app (.const ``BitVec.getMsbD []) w) a) b => highBit next false check.defaulted w a b
  | .app (.app (.app (.const key []) n) a) b =>
    return (← check.pair key) next n a b
  | .app (.app (.app (.app (.const ``BitVec.extractLsb' []) w) a) b) d =>
    if let .isTrue ok := check.slice.get then
      return fun _ ds =>
        segment next ``BitVec.extractLsb' .nat w a b d ds (by simp) rfl fun _ =>
          Word.Slice.sliceRule ok
    else none
  | .app (.app (.app (.app (.const ``BitVec.append []) w) a) b) d =>
    if let .isTrue ok := check.join.get then
      return fun _ ds =>
        segment next ``BitVec.append Word.ty w a b d ds (by simp) rfl fun _ =>
          Word.Slice.joinRule ok
    else none
  | _ => none

end Lean.Kernel.VM.Core
