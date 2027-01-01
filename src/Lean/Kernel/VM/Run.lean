/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
public import Lean.Kernel.VM.Cache
public import Lean.Kernel.VM.Compare
public import Lean.Kernel.VM.Spec
import Init.Data.Array.Lemmas
import Init.Omega
import Init.Tactics

/-!
# Eager call-by-value bytecode interpreter with memoized thunks
-/

namespace Lean.Kernel.VM.Run

@[expose] public section

structure Config where
  env      : Decls
  cache    : Cache
  maxBytes : Nat := 134217728
  maxDepth : Nat := 32768

structure StepResult (limit : Nat) where
  val   : Value
  state : State
  le    : state.steps ≤ limit

@[inline] def StepResult.widen {m n : Nat} (r : StepResult m) (h : m ≤ n) : StepResult n :=
  ⟨r.val, r.state, Nat.le_trans r.le h⟩

@[inline] def tick? (s : State) : Option { s' : State // s'.steps < s.steps } :=
  match h : s.steps with
  | 0 => none
  | k + 1 => some ⟨{ s with steps := k }, by simp⟩

@[inline] def stuckReasonOf : Value → Name
  | .stuck r => r
  | .erased => `erased
  | _ => `typeMismatch

def packCtor (maxBytes : Nat) (name : Name) (tag : Nat) (fields : Array Value) :
    Option Value :=
  if name == ``Nat.zero && fields.isEmpty then
    some (.nat 0)
  else if name == ``Nat.succ && fields.size == 1 then
    match fields[0]! with
    | .nat n => if Spec.numBytes (n + 1) ≤ maxBytes then some (.nat (n + 1)) else none
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``Int.ofNat && fields.size == 1 then
    match fields[0]! with
    | .nat n => some (.int (.ofNat n))
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``Int.negSucc && fields.size == 1 then
    match fields[0]! with
    | .nat n => some (.int (.negSucc n))
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``Fin.mk && fields.size == 2 then
    match fields[0]! with
    | .nat n => some (.word .fin n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``BitVec.ofFin && fields.size == 1 then
    match fields[0]! with
    | .word .fin n => some (.word .bitvec n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``UInt8.ofBitVec && fields.size == 1 then
    match fields[0]! with
    | .word .bitvec n => some (.word .u8 n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``UInt16.ofBitVec && fields.size == 1 then
    match fields[0]! with
    | .word .bitvec n => some (.word .u16 n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``UInt32.ofBitVec && fields.size == 1 then
    match fields[0]! with
    | .word .bitvec n => some (.word .u32 n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``UInt64.ofBitVec && fields.size == 1 then
    match fields[0]! with
    | .word .bitvec n => some (.word .u64 n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``Int8.ofUInt8 && fields.size == 1 then
    match fields[0]! with
    | .word .u8 n => some (.word .i8 n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``Int16.ofUInt16 && fields.size == 1 then
    match fields[0]! with
    | .word .u16 n => some (.word .i16 n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``Int32.ofUInt32 && fields.size == 1 then
    match fields[0]! with
    | .word .u32 n => some (.word .i32 n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``Int64.ofUInt64 && fields.size == 1 then
    match fields[0]! with
    | .word .u64 n => some (.word .i64 n)
    | v => some (.stuck (stuckReasonOf v))
  else if name == ``Array.mk && fields.size == 1 then
    match fields[0]!.toList? maxItems with
    | some xs => some (.array false (PArray.ofArray xs))
    | none =>
      match fields[0]! with
      | .ctor c _ _ => if c == ``List.cons then none else some (.stuck `typeMismatch)
      | v => some (.stuck (stuckReasonOf v))
  else if name == ``Vector.mk && fields.size == 2 then
    match fields[0]! with
    | .array false xs => some (.array true xs)
    | v => some (.stuck (stuckReasonOf v))
  else
    some (.ctor name tag fields)

def unpackFor (env : Decls) (induct : Name) (v : Value) :
    Option (Name × Array Value) :=
  match v with
  | .ctor c _ fs =>
    match env.find? c with
    | some (.ctorInfo ci) => if ci.induct == induct then some (c, fs) else none
    | _ => none
  | .nat 0 => if induct == ``Nat then some (``Nat.zero, #[]) else none
  | .nat (n + 1) => if induct == ``Nat then some (``Nat.succ, #[.nat n]) else none
  | .int (.ofNat n) => if induct == ``Int then some (``Int.ofNat, #[.nat n]) else none
  | .int (.negSucc n) => if induct == ``Int then some (``Int.negSucc, #[.nat n]) else none
  | .word k n => if induct == k.inductName then some (k.ctorName, k.unpackFields n) else none
  | .array false xs => if induct == ``Array then some (``Array.mk, #[Value.ofList xs.toList]) else none
  | .array true xs => if induct == ``Vector then some (``Vector.mk, #[.array false xs, .erased]) else none
  | _ => none

@[inline] def checkNum (limit : Nat) (n : Nat) : Option Value :=
  if Spec.numBytes n ≤ limit then some (.nat n) else none

def evalNatOp (cfg : Config) (op : NatOp) (args : Array Value) : Option Value :=
  match op with
  | .succ =>
    if h : args.size == 1 then
      match args[0]'(by have := beq_iff_eq.mp h; omega) with
      | .nat a => checkNum cfg.maxBytes (a + 1)
      | v => some (.stuck (stuckReasonOf v))
    else
      some (.stuck `natArity)
  | _ =>
    if h : args.size == 2 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0, args[1]'h1 with
      | .nat a, .nat b =>
        match op with
        | .succ => some (.stuck `natArity)
        | .beq => some (.ofBool (a == b))
        | .ble => some (.ofBool (a ≤ b))
        | .add => checkNum cfg.maxBytes (a + b)
        | .sub => checkNum cfg.maxBytes (a - b)
        | .mul => checkNum cfg.maxBytes (a * b)
        | .div => checkNum cfg.maxBytes (a / b)
        | .mod => checkNum cfg.maxBytes (a % b)
        | .gcd => checkNum cfg.maxBytes (a.gcd b)
        | .land => checkNum cfg.maxBytes (a &&& b)
        | .lor => checkNum cfg.maxBytes (a ||| b)
        | .xor => checkNum cfg.maxBytes (a ^^^ b)
        | .pow =>
          let expOk := match cfg.env.maxExponent? with | some m => b ≤ m | none => true
          if !expOk || b > 0xffffffff || (a > 1 && Spec.numBytes a * b > cfg.maxBytes) then
            none
          else
            checkNum cfg.maxBytes (a ^ b)
        | .shiftLeft =>
          let shOk := match cfg.env.maxShift? with | some m => b ≤ m | none => true
          if !shOk || b > 0xffffffff || Spec.numBytes a + b / 8 + 1 > cfg.maxBytes then
            none
          else
            checkNum cfg.maxBytes (a <<< b)
        | .shiftRight => checkNum cfg.maxBytes (a >>> b)
      | .nat _, v => some (.stuck (stuckReasonOf v))
      | v, _ => some (.stuck (stuckReasonOf v))
    else
      some (.stuck `natArity)

def fixStepCode : Code :=
  .prim .natFixStep #[.var 0, .var 1, .var 2, .var 3]

def mkFixCallback (fuel : Nat) (stepFn : Value) : Value :=
  match fuel with
  | 0 => .fn 2 (.stuck `natFixZero) #[]
  | k + 1 => .fn 2 fixStepCode #[.nat k, stepFn]

theorem lex4_1 {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Nat} (ha : a₁ < a₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (a₁, b₁, c₁, d₁) (a₂, b₂, c₂, d₂) :=
  Prod.Lex.left _ _ ha

theorem lex4_2 {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ < b₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (a₁, b₁, c₁, d₁) (a₂, b₂, c₂, d₂) := by
  rcases Nat.lt_or_eq_of_le ha with h | rfl
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hb)

theorem lex4_3 {a₁ b c₁ d₁ a₂ c₂ d₂ : Nat} (ha : a₁ ≤ a₂) (hc : c₁ < c₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (a₁, b, c₁, d₁) (a₂, b, c₂, d₂) := by
  rcases Nat.lt_or_eq_of_le ha with h | rfl
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hc))

theorem lex4_4 {a₁ b c d₁ a₂ d₂ : Nat} (ha : a₁ ≤ a₂) (hd : d₁ < d₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (a₁, b, c, d₁) (a₂, b, c, d₂) := by
  rcases Nat.lt_or_eq_of_le ha with h | rfl
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ hd))

macro "vm_decreasing" : tactic =>
  `(tactic| all_goals (
    simp_wf
    try simp only [Code.size, Code.arraySize, Code.branchesSize] at *
    first
      | (apply lex4_1; omega)
      | (apply lex4_2 <;> omega)
      | (apply lex4_3 <;> omega)
      | (apply lex4_4 <;> omega)))

mutual

def force (cfg : Config) (depth : Nat) (v : Value) (s : State) :
    Option (StepResult s.steps) :=
  match v with
  | .thunk addr =>
    match s.heap[addr]? with
    | some (.val w) =>
      match w with
      | .thunk _ =>
        match tick? s with
        | none => none
        | some ⟨s₁, hlt⟩ =>
          match force cfg depth w s₁ with
          | some r => some (r.widen (Nat.le_of_lt hlt))
          | none => none
      | _ => some ⟨w, s, Nat.le_refl _⟩
    | some (.uneval code fenv) =>
      match depth with
      | 0 => none
      | depth' + 1 =>
        match tick? s with
        | none => none
        | some ⟨s₁, hlt⟩ =>
          let s₂ : State := { s₁ with heap := s₁.heap.setIfInBounds addr .blackhole }
          match eval cfg depth' code fenv s₂ with
          | none => none
          | some r₁ =>
            have hr₁ : r₁.state.steps < s.steps := Nat.lt_of_le_of_lt r₁.le hlt
            match force cfg depth' r₁.val r₁.state with
            | none => none
            | some r₂ =>
              let s₃ : State := { r₂.state with heap := r₂.state.heap.setIfInBounds addr (.val r₂.val) }
              some ⟨r₂.val, s₃, Nat.le_of_lt (Nat.lt_of_le_of_lt r₂.le hr₁)⟩
    | _ => none
  | _ => some ⟨v, s, Nat.le_refl _⟩
termination_by (s.steps, 0, 0, 0)
decreasing_by vm_decreasing

def apply (cfg : Config) (depth : Nat) (fn : Value) (args : Array Value) (s : State) :
    Option (StepResult s.steps) :=
  match force cfg depth fn s with
  | none => none
  | some rf =>
    if args.isEmpty then
      some rf
    else
      match rf.val with
      | .fn arity code fenv =>
        if arity == 0 then
          some ⟨.stuck `zeroArity, rf.state, rf.le⟩
        else if args.size < arity then
          some ⟨.fn (arity - args.size) code (fenv ++ args), rf.state, rf.le⟩
        else if args.size == arity then
          match tick? rf.state with
          | none => none
          | some ⟨s₁, hlt⟩ =>
            have hs₁ : s₁.steps < s.steps := Nat.lt_of_lt_of_le hlt rf.le
            match eval cfg depth code (fenv ++ args) s₁ with
            | some r => some (r.widen (Nat.le_of_lt hs₁))
            | none => none
        else
          match depth with
          | 0 => none
          | depth' + 1 =>
            match tick? rf.state with
            | none => none
            | some ⟨s₁, hlt⟩ =>
              have hs₁ : s₁.steps < s.steps := Nat.lt_of_lt_of_le hlt rf.le
              let headArgs := args.extract 0 arity
              let tailArgs := args.extract arity args.size
              match eval cfg depth' code (fenv ++ headArgs) s₁ with
              | none => none
              | some r₁ =>
                have hr₁ : r₁.state.steps < s.steps := Nat.lt_of_le_of_lt r₁.le hs₁
                match apply cfg depth r₁.val tailArgs r₁.state with
                | some r₂ => some (r₂.widen (Nat.le_of_lt hr₁))
                | none => none
      | v => some ⟨.stuck (stuckReasonOf v), rf.state, rf.le⟩
termination_by (s.steps, 1, 0, 0)
decreasing_by vm_decreasing

def sameData (cfg : Config) (depth : Nat)
    (pairs : List (Value × Value)) (s : State) :
    Option { p : Bool × State // p.2.steps ≤ s.steps } :=
  match pairs with
  | [] => some ⟨(true, s), Nat.le_refl _⟩
  | (x, y) :: rest =>
    match tick? s with
    | none => none
    | some ⟨s₁, hlt⟩ =>
      match force cfg depth x s₁ with
      | none => none
      | some rx =>
        have hrx : rx.state.steps < s.steps := Nat.lt_of_le_of_lt rx.le hlt
        match force cfg depth y rx.state with
        | none => none
        | some ry =>
          have hry : ry.state.steps < s.steps := Nat.lt_of_le_of_lt ry.le hrx
          match Compare.compareHead cfg.env rx.val ry.val with
          | some more =>
            match sameData cfg depth (more ++ rest) ry.state with
            | some ⟨res, hle⟩ => some ⟨res, Nat.le_of_lt (Nat.lt_of_le_of_lt hle hry)⟩
            | none => none
          | none => some ⟨(false, ry.state), Nat.le_of_lt hry⟩
termination_by (s.steps, 2, 0, 0)
decreasing_by vm_decreasing

def evalArgs (cfg : Config) (depth : Nat) (forceEach : Bool)
    (cs : Array Code) (i : Nat) (acc : Array Value) (env : Array Value) (s : State) :
    Option { p : Array Value × State // p.2.steps ≤ s.steps } :=
  if h : i < cs.size then
    have hcs : cs[i].size < Code.arraySize cs := Code.arraySize_elem_lt h
    match eval cfg depth cs[i] env s with
    | none => none
    | some r₁ =>
      have _ := r₁.le
      if forceEach then
        match force cfg depth r₁.val r₁.state with
        | none => none
        | some r₂ =>
          have hr₂ : r₂.state.steps ≤ s.steps := Nat.le_trans r₂.le r₁.le
          match evalArgs cfg depth forceEach cs (i + 1) (acc.push r₂.val) env r₂.state with
          | some ⟨res, hle⟩ => some ⟨res, Nat.le_trans hle hr₂⟩
          | none => none
      else
        match evalArgs cfg depth forceEach cs (i + 1) (acc.push r₁.val) env r₁.state with
        | some ⟨res, hle⟩ => some ⟨res, Nat.le_trans hle r₁.le⟩
        | none => none
  else
    some ⟨(acc, s), Nat.le_refl _⟩
termination_by (s.steps, 3, Code.arraySize cs, cs.size - i)
decreasing_by vm_decreasing

def evalCtorFields (cfg : Config) (depth : Nat) (lazyMask : Nat)
    (cs : Array Code) (i : Nat) (acc : Array Value) (env : Array Value) (s : State) :
    Option { p : Array Value × State // p.2.steps ≤ s.steps } :=
  if h : i < cs.size then
    if (lazyMask >>> i) &&& 1 == 1 then
      let addr := s.heap.size
      let s₁ : State := { s with heap := s.heap.push (.uneval cs[i] env) }
      have hs₁ : s₁.steps = s.steps := rfl
      match evalCtorFields cfg depth lazyMask cs (i + 1) (acc.push (.thunk addr)) env s₁ with
      | some ⟨res, hle⟩ => some ⟨res, hle⟩
      | none => none
    else
      have hcs : cs[i].size < Code.arraySize cs := Code.arraySize_elem_lt h
      match eval cfg depth cs[i] env s with
      | none => none
      | some r₁ =>
        have _ := r₁.le
        match force cfg depth r₁.val r₁.state with
        | none => none
        | some r₂ =>
          have hr₂ : r₂.state.steps ≤ s.steps := Nat.le_trans r₂.le r₁.le
          match evalCtorFields cfg depth lazyMask cs (i + 1) (acc.push r₂.val) env r₂.state with
          | some ⟨res, hle⟩ => some ⟨res, Nat.le_trans hle hr₂⟩
          | none => none
  else
    some ⟨(acc, s), Nat.le_refl _⟩
termination_by (s.steps, 3, Code.arraySize cs, cs.size - i)
decreasing_by vm_decreasing

def findBranch (bs : Array (Name × Nat × Code)) (i : Nat)
    (ctor : Name) (nfields : Nat) (env : Array Value) (fields : Array Value)
    (cfg : Config) (depth : Nat) (s : State) :
    Option (StepResult s.steps) :=
  if h : i < bs.size then
    let b := bs[i]
    if b.1 == ctor && b.2.1 == nfields then
      have hbd : bs[i].2.2.size < Code.branchesSize bs := Code.branchesSize_elem_lt h
      let nextEnv := if fields.isEmpty then env else env ++ fields
      eval cfg depth bs[i].2.2 nextEnv s
    else
      findBranch bs (i + 1) ctor nfields env fields cfg depth s
  else
    some ⟨.stuck `missingBranch, s, Nat.le_refl _⟩
termination_by (s.steps, 3, Code.branchesSize bs, bs.size - i)
decreasing_by vm_decreasing

def eval (cfg : Config) (depth : Nat) (c : Code) (env : Array Value) (s : State) :
    Option (StepResult s.steps) :=
  match c with
  | .val v => some ⟨v, s, Nat.le_refl _⟩
  | .erased => some ⟨.erased, s, Nat.le_refl _⟩
  | .stuck r => some ⟨.stuck r, s, Nat.le_refl _⟩
  | .var idx =>
    match env[idx]? with
    | some v => some ⟨v, s, Nat.le_refl _⟩
    | none => some ⟨.stuck `oobVar, s, Nat.le_refl _⟩
  | .closure arity body =>
    some ⟨.fn arity body env, s, Nat.le_refl _⟩
  | .delay body =>
    let addr := s.heap.size
    some ⟨.thunk addr, { s with heap := s.heap.push (.uneval body env) }, Nat.le_refl _⟩
  | .letE val body =>
    match depth with
    | 0 => none
    | depth' + 1 =>
      match eval cfg depth' val env s with
      | none => none
      | some r₁ =>
        have _ := r₁.le
        match eval cfg depth body (env.push r₁.val) r₁.state with
        | some r₂ => some (r₂.widen r₁.le)
        | none => none
  | .app fn args =>
    match depth with
    | 0 => none
    | depth' + 1 =>
      match eval cfg depth' fn env s with
      | none => none
      | some rf =>
        have _ := rf.le
        match evalArgs cfg depth' false args 0 (Array.mkEmpty args.size) env rf.state with
        | none => none
        | some ⟨(argVals, s₁), hle⟩ =>
          have hs₁ : s₁.steps ≤ s.steps := Nat.le_trans hle rf.le
          match apply cfg depth rf.val argVals s₁ with
          | some r₂ => some (r₂.widen hs₁)
          | none => none
  | .call declIdx args =>
    match depth with
    | 0 => none
    | depth' + 1 =>
      match evalArgs cfg depth' false args 0 (Array.mkEmpty args.size) env s with
      | none => none
      | some ⟨(argVals, s₁), hle⟩ =>
        match cfg.cache.getDecl? declIdx with
        | none => some ⟨.stuck `missingDecl, s₁, hle⟩
        | some decl =>
          if decl.arity == 0 then
            match tick? s₁ with
            | none => none
            | some ⟨s₂, hlt⟩ =>
              have hs₂ : s₂.steps < s.steps := Nat.lt_of_lt_of_le hlt hle
              match eval cfg depth' decl.code #[] s₂ with
              | none => none
              | some r₁ =>
                if argVals.isEmpty then
                  some (r₁.widen (Nat.le_of_lt hs₂))
                else
                  have hr₁ : r₁.state.steps < s.steps := Nat.lt_of_le_of_lt r₁.le hs₂
                  match apply cfg depth r₁.val argVals r₁.state with
                  | some r₂ => some (r₂.widen (Nat.le_of_lt hr₁))
                  | none => none
          else if argVals.size == decl.arity then
            match tick? s₁ with
            | none => none
            | some ⟨s₂, hlt⟩ =>
              have hs₂ : s₂.steps < s.steps := Nat.lt_of_lt_of_le hlt hle
              match eval cfg depth decl.code argVals s₂ with
              | some r => some (r.widen (Nat.le_of_lt hs₂))
              | none => none
          else
            match apply cfg depth (.fn decl.arity decl.code #[]) argVals s₁ with
            | some r => some (r.widen hle)
            | none => none
  | .ctor name tag lazyMask fields =>
    match depth with
    | 0 => none
    | depth' + 1 =>
      match evalCtorFields cfg depth' lazyMask fields 0 (Array.mkEmpty fields.size) env s with
      | none => none
      | some ⟨(fvals, s₁), hle⟩ =>
        match packCtor cfg.maxBytes name tag fvals with
        | some v => some ⟨v, s₁, hle⟩
        | none => none
  | .proj induct idx struct =>
    match depth with
    | 0 => none
    | depth' + 1 =>
      match eval cfg depth' struct env s with
      | none => none
      | some r₁ =>
        have _ := r₁.le
        match force cfg depth' r₁.val r₁.state with
        | none => none
        | some r₂ =>
          have hr₂ : r₂.state.steps ≤ s.steps := Nat.le_trans r₂.le r₁.le
          if induct == ``Nat then
            some ⟨.stuck `projNat, r₂.state, hr₂⟩
          else
            match unpackFor cfg.env induct r₂.val with
            | some (_, fs) =>
              match fs[idx]? with
              | some fld =>
                match force cfg depth fld r₂.state with
                | some r₃ => some (r₃.widen hr₂)
                | none => none
              | none => some ⟨.stuck `projOob, r₂.state, hr₂⟩
            | none => some ⟨.stuck (stuckReasonOf r₂.val), r₂.state, hr₂⟩
  | .cases induct scrut branches =>
    match depth with
    | 0 => none
    | depth' + 1 =>
      match eval cfg depth' scrut env s with
      | none => none
      | some r₁ =>
        have _ := r₁.le
        match force cfg depth' r₁.val r₁.state with
        | none => none
        | some r₂ =>
          have hr₂ : r₂.state.steps ≤ s.steps := Nat.le_trans r₂.le r₁.le
          match unpackFor cfg.env induct r₂.val with
          | some (ctor, fs) =>
            match findBranch branches 0 ctor fs.size env fs cfg depth r₂.state with
            | some r₃ => some (r₃.widen hr₂)
            | none => none
          | none => some ⟨.stuck (stuckReasonOf r₂.val), r₂.state, hr₂⟩
  | .type head args =>
    match depth with
    | 0 => none
    | depth' + 1 =>
      match evalArgs cfg depth' false args 0 (Array.mkEmpty args.size) env s with
      | none => none
      | some ⟨(argVals, s₁), hle⟩ => some ⟨.type head argVals, s₁, hle⟩
  | .array isVec elems =>
    if elems.size > maxItems then
      none
    else
      match depth with
      | 0 => none
      | depth' + 1 =>
        match evalArgs cfg depth' true elems 0 (Array.mkEmpty elems.size) env s with
        | none => none
        | some ⟨(vals, s₁), hle⟩ => some ⟨.array isVec (PArray.ofArray vals), s₁, hle⟩
  | .list elems =>
    if elems.size > maxItems then
      none
    else
      match depth with
      | 0 => none
      | depth' + 1 =>
        match evalArgs cfg depth' true elems 0 (Array.mkEmpty elems.size) env s with
        | none => none
        | some ⟨(vals, s₁), hle⟩ => some ⟨Value.ofList vals.toList, s₁, hle⟩
  | .prim op args =>
    match depth with
    | 0 => none
    | depth' + 1 =>
      match op with
      | .nat natOp =>
        match evalArgs cfg depth' true args 0 (Array.mkEmpty args.size) env s with
        | none => none
        | some ⟨(vals, s₁), hle⟩ =>
          match evalNatOp cfg natOp vals with
          | some v => some ⟨v, s₁, hle⟩
          | none => none
      | .quotMk =>
        if h : args.size == 3 then
          have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
          have hcs : args[2].size < Code.arraySize args := Code.arraySize_elem_lt h2
          match eval cfg depth' args[2] env s with
          | some r => some ⟨.quot r.val, r.state, r.le⟩
          | none => none
        else
          some ⟨.stuck `quotMkArity, s, Nat.le_refl _⟩
      | .quotLift =>
        if args.size < 6 then
          some ⟨.stuck `quotLiftArity, s, Nat.le_refl _⟩
        else
          match evalArgs cfg depth' false args 0 (Array.mkEmpty args.size) env s with
          | none => none
          | some ⟨(vals, s₁), hle⟩ =>
            if hv : vals.size ≥ 6 then
              let fVal := vals[3]'(by omega)
              let qVal := vals[5]'(by omega)
              let extra := vals.extract 6 vals.size
              match force cfg depth' qVal s₁ with
              | none => none
              | some rq =>
                have hrq : rq.state.steps ≤ s.steps := Nat.le_trans rq.le hle
                match rq.val with
                | .quot rep =>
                  match apply cfg depth fVal (#[rep] ++ extra) rq.state with
                  | some res => some (res.widen hrq)
                  | none => none
                | v => some ⟨.stuck (stuckReasonOf v), rq.state, hrq⟩
            else
              some ⟨.stuck `quotLiftArity, s₁, hle⟩
      | .quotRecCheck =>
        if args.size < 6 then
          some ⟨.stuck `eqRecArity, s, Nat.le_refl _⟩
        else
          match evalArgs cfg depth' false args 0 (Array.mkEmpty args.size) env s with
          | none => none
          | some ⟨(vals, s₁), hle⟩ =>
            if hv : vals.size ≥ 6 then
              let reflVal := vals[3]'(by omega)
              let yVal := vals[4]'(by omega)
              let extra := vals.extract 6 vals.size
              match force cfg depth' yVal s₁ with
              | none => none
              | some ry =>
                have hry : ry.state.steps ≤ s.steps := Nat.le_trans ry.le hle
                match ry.val with
                | .quot _ =>
                  if extra.isEmpty then
                    match force cfg depth reflVal ry.state with
                    | some r => some (r.widen hry)
                    | none => none
                  else
                    match apply cfg depth reflVal extra ry.state with
                    | some r => some (r.widen hry)
                    | none => none
                | v => some ⟨.stuck (stuckReasonOf v), ry.state, hry⟩
            else
              some ⟨.stuck `eqRecArity, s₁, hle⟩
      | .eqRec skipCheck =>
        if args.size < 6 then
          some ⟨.stuck `eqRecArity, s, Nat.le_refl _⟩
        else
          match evalArgs cfg depth' false args 0 (Array.mkEmpty args.size) env s with
          | none => none
          | some ⟨(vals, s₁), hle⟩ =>
            if hv : vals.size ≥ 6 then
              let xVal := vals[1]'(by omega)
              let reflVal := vals[3]'(by omega)
              let yVal := vals[4]'(by omega)
              let extra := vals.extract 6 vals.size
              if skipCheck then
                if extra.isEmpty then
                  match force cfg depth reflVal s₁ with
                  | some r => some (r.widen hle)
                  | none => none
                else
                  match apply cfg depth reflVal extra s₁ with
                  | some r => some (r.widen hle)
                  | none => none
              else
                match sameData cfg depth' [(xVal, yVal)] s₁ with
                | none => none
                | some ⟨(ok, s₂), hle₂⟩ =>
                  have hs₂ : s₂.steps ≤ s.steps := Nat.le_trans hle₂ hle
                  if ok then
                    if extra.isEmpty then
                      match force cfg depth reflVal s₂ with
                      | some r => some (r.widen hs₂)
                      | none => none
                    else
                      match apply cfg depth reflVal extra s₂ with
                      | some r => some (r.widen hs₂)
                      | none => none
                  else
                    some ⟨.stuck `eqRecMismatch, s₂, hs₂⟩
            else
              some ⟨.stuck `eqRecArity, s₁, hle⟩
      | .natFix =>
        if args.size < 3 then
          some ⟨.stuck `natFixArity, s, Nat.le_refl _⟩
        else
          match evalArgs cfg depth' false args 0 (Array.mkEmpty args.size) env s with
          | none => none
          | some ⟨(vals, s₁), hle⟩ =>
            if hv : vals.size ≥ 3 then
              let measureFn := vals[0]'(by omega)
              let stepFn := vals[1]'(by omega)
              let xVal := vals[2]'(by omega)
              let extra := vals.extract 3 vals.size
              match apply cfg depth' measureFn #[xVal] s₁ with
              | none => none
              | some rm =>
                have hrm : rm.state.steps ≤ s.steps := Nat.le_trans rm.le hle
                match force cfg depth' rm.val rm.state with
                | none => none
                | some rf =>
                  have hrf : rf.state.steps ≤ s.steps := Nat.le_trans rf.le hrm
                  match rf.val with
                  | .nat m =>
                    if Spec.numBytes (m + 1) > cfg.maxBytes then
                      none
                    else
                      let cb := mkFixCallback m stepFn
                      match apply cfg depth stepFn (#[xVal, cb] ++ extra) rf.state with
                      | some res => some (res.widen hrf)
                      | none => none
                  | v => some ⟨.stuck (stuckReasonOf v), rf.state, hrf⟩
            else
              some ⟨.stuck `natFixArity, s₁, hle⟩
      | .natFixStep =>
        if h : args.size == 4 then
          match evalArgs cfg depth' false args 0 (Array.mkEmpty 4) env s with
          | none => none
          | some ⟨(vals, s₁), hle⟩ =>
            if hv : vals.size == 4 then
              have h0 : 0 < vals.size := by have := beq_iff_eq.mp hv; omega
              have h1 : 1 < vals.size := by have := beq_iff_eq.mp hv; omega
              have h2 : 2 < vals.size := by have := beq_iff_eq.mp hv; omega
              let fuelVal := vals[0]'h0
              let stepFn := vals[1]'h1
              let yVal := vals[2]'h2
              match fuelVal with
              | .nat k =>
                let cb := mkFixCallback k stepFn
                match apply cfg depth stepFn #[yVal, cb] s₁ with
                | some res => some (res.widen hle)
                | none => none
              | v => some ⟨.stuck (stuckReasonOf v), s₁, hle⟩
            else
              some ⟨.stuck `natFixStepArity, s₁, hle⟩
        else
          some ⟨.stuck `natFixStepArity, s, Nat.le_refl _⟩
termination_by (s.steps, 3, c.size, 0)
decreasing_by vm_decreasing

end

structure RunResult where
  answer    : LBool
  reason    : Name := .anonymous
  stepsUsed : Nat  := 0
  deriving Inhabited

def ensureStdInit (env : Decls) (cache : Cache) : Option Cache :=
  if cache.stdInit then
    some cache
  else if Compare.checkStdInit env then
    some cache.markStdInit
  else
    none

def execute (env : Decls) (cache : Cache) (code : Code)
    (fuel : Nat := 16777216) (maxDepth : Nat := 32768) (maxBytes : Nat := 134217728) :
    RunResult :=
  match ensureStdInit env cache with
  | none => { answer := .undef, reason := `nonStdInit, stepsUsed := 0 }
  | some cache =>
    let cfg : Config := { env, cache, maxBytes, maxDepth }
    let s₀ : State := { steps := fuel }
    match eval cfg maxDepth code #[] s₀ with
    | none => { answer := .undef, reason := `limit, stepsUsed := fuel }
    | some r₁ =>
      match force cfg maxDepth r₁.val r₁.state with
      | none => { answer := .undef, reason := `limit, stepsUsed := fuel }
      | some r₂ =>
        let used := fuel - r₂.state.steps
        match r₂.val with
        | .ctor name _ fs =>
          if fs.isEmpty && name == ``Bool.true then { answer := .true, stepsUsed := used }
          else if fs.isEmpty && name == ``Bool.false then { answer := .false, stepsUsed := used }
          else { answer := .undef, reason := `nonBoolCtor, stepsUsed := used }
        | .stuck r => { answer := .undef, reason := r, stepsUsed := used }
        | .erased => { answer := .undef, reason := `erased, stepsUsed := used }
        | _ => { answer := .undef, reason := `nonBool, stepsUsed := used }

end

end Lean.Kernel.VM.Run
