/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.Carrier
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec

/-!
# Natural-number primitives

The VM can leave a stuck value in an unused slot. If a number reaches a
primitive, its `maxBits` bound suffices for the byte checks in `Spec`,
including the checks before exponentiation and left shift.
-/

namespace Lean.Kernel.VM.Refinement

def NatRep (c : Context) : ValueRep c where
  holds x t := (∃ a, x.1 = .nat a ∧ Scalar.bounded a ∧ Returns c t [] (.nat a)) ∨
    ∃ reason, x.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨a, hx, bound, hv⟩ => ⟨a, hx, bound, red hv⟩

-- A closed index can determine the field layout of a dependent match.
def NatCaseRep (c : Context) (positive : Bool) : ValueRep c where
  holds x t := (∃ n, x.1 = .nat n ∧ Scalar.bounded n ∧ Returns c t [] (.nat n) ∧ (n != 0) = positive) ∨
    ∃ reason, x.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨n,eq,bound,ret,tag⟩ => ⟨n,eq,bound,red ret,tag⟩

def boolHead (b : Bool) : Spec.Value := .ctor (if b then ``Bool.true else ``Bool.false) []

def BoolRep (c : Context) : ValueRep c where
  holds x t := (∃ b, x.1 = .bool b ∧ Returns c t [] (boolHead b)) ∨
    ∃ reason, x.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨b, hx, hv⟩ => ⟨b, hx, red hv⟩

variable {c : Context} {t u : Spec.Term} {a b : Nat}

theorem bounded_iff (n : Nat) : Scalar.bounded n ↔ n < 2 ^ Scalar.maxBits := by
  by_cases hn : n = 0
  · subst n
    exact iff_of_true rfl (Nat.pow_pos (by decide))
  simp only [Scalar.bounded, Bool.or_eq_true, decide_eq_true_eq, Nat.log2_lt hn]
  exact ⟨fun h => h.elim (fun h => Nat.lt_of_lt_of_le h <| Nat.pow_le_pow_right (by decide)
    (show 63 ≤ Scalar.maxBits by decide)) id, Or.inr⟩

theorem bounded_of_le (h : Scalar.bounded a) (le : b ≤ a) : Scalar.bounded b :=
  (bounded_iff b).mpr (Nat.lt_of_le_of_lt le ((bounded_iff a).mp h))

theorem log2_bound (h : Scalar.bounded a) : a.log2 < Scalar.maxBits := by
  by_cases ha : a = 0
  · subst a
    decide
  exact (Nat.log2_lt ha).mpr ((bounded_iff a).mp h)

theorem bytes_le (a : Nat) : Spec.numBytes a ≤ (a.log2 + 1) * 8 := by
  unfold Spec.numBytes
  split <;> omega

def EnoughBytes (c : Context) := Scalar.maxBits * 8 ≤ c.limit

theorem EnoughBytes.bound (limit : EnoughBytes c) (h : Scalar.bounded a) :
    Spec.numBytes a ≤ c.limit :=
  Nat.le_trans (bytes_le a) (Nat.le_trans (Nat.mul_le_mul_right 8 (log2_bound h)) limit)

theorem numeral_ok (limit : EnoughBytes c) (h : Scalar.bounded a) :
    Spec.numeral c.limit a = some (.nat a) := by
  exact ite_eq_left (limit.bound h)

theorem shift_ok (limit : EnoughBytes c) (ha : Scalar.bounded a) (hb : b ≤ Scalar.maxBits) :
    (b > 0xffffffff || Spec.numBytes a + b / 8 + 1 > c.limit) = false := by
  have h := log2_bound ha
  unfold EnoughBytes Scalar.maxBits at *
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Spec.numBytes]
  constructor
  · omega
  apply decide_eq_false
  split <;> omega

theorem pow_ok (limit : EnoughBytes c) (h : Scalar.powOK a b) :
    (b > 0xffffffff || (a > 1 && Spec.numBytes a * b > c.limit)) = false := by
  simp only [Scalar.powOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hn := Nat.le_trans h.1 (show Scalar.maxBits ≤ 0xffffffff by decide)
  by_cases ha : a > 1
  · have size := h.2.resolve_left (Nat.not_le_of_lt ha)
    have fit := Nat.mul_le_mul_right b (bytes_le a)
    rw [Nat.mul_right_comm] at fit
    have le := Nat.le_trans fit (Nat.le_trans (Nat.mul_le_mul_right 8 size) limit)
    simp [Nat.not_lt_of_ge hn, Nat.not_lt_of_ge le]
  · simp [Nat.not_lt_of_ge hn, ha]

def bin (n : Name) (t u : Spec.Term) := Spec.Term.app (.app (.const n 0) t) u

theorem Returns.binary {n : Name} {op : Nat → Nat → Option Spec.Value} {v : Spec.Value}
    (prim : Spec.primitive? c.env c.limit n 0 = some (Spec.binary op))
    (x : Returns c t [] (.nat a)) (y : Returns c u [] (.nat b))
    (result : op a b = some v) : Returns c (bin n t u) [] v := by
  obtain ⟨k, hk⟩ := x.eventually
  obtain ⟨l, hl⟩ := y.eventually
  apply Returns.app
  apply Returns.app
  refine ⟨max k l + 1, ?_⟩
  simp [Spec.eval, Spec.step, Spec.constant, prim, Spec.binary, hk _ (Nat.le_max_left k l),
    hl _ (Nat.le_max_right k l), result]

def intCtor : Int → Name
  | .ofNat _ => ``Int.ofNat
  | .negSucc _ => ``Int.negSucc

def intField : Int → Nat
  | .ofNat n | .negSucc n => n

def IntRep (c : Context) : ValueRep c where
  holds v t := (∃ i : Int, v.1 = .int i ∧ Scalar.bounded i.natAbs ∧
    ∃ a, Soundness.Closed a ∧ Returns c t [] (.ctor (intCtor i) [a]) ∧ Returns c a [] (.nat (intField i))) ∨
      ∃ reason, v.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨i, hv, bound, a, ca, ret, arg⟩ =>
    ⟨i, hv, bound, a, ca, red ret, arg⟩

def enumNames (c : Context) (ind : Name) : List Name :=
  match c.env.find? ind with
  | some (.inductInfo i) => i.ctors
  | _ => []

/-- All nullary constructors of an inductive share the same element representation. -/
def EnumRep (c : Context) (ind : Name) : ValueRep c where
  holds result t := (∃ (n : Name) (info : ConstructorVal), result.1 = .ctor n info.cidx #[] ∧
    c.env.find? n = some (.ctorInfo info) ∧ (enumNames c ind)[info.cidx]? = some n ∧
    Returns c t [] (.ctor n [])) ∨
    ∃ reason, result.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨n, info, eq, lookup, type, ret⟩ =>
    ⟨n, info, eq, lookup, type, red ret⟩

inductive RecordFields (c : Context) :
    List (ValueRep c) → List Value → List Spec.Term → Prop where
  | nil : RecordFields c [] [] []
  | cons {P : ValueRep c} {v vs u us ps} (closed : Soundness.Closed u)
      (head : ∀ s, P.holds (v, s) u)
      (rest : RecordFields c ps vs us) : RecordFields c (P::ps) (v::vs) (u::us)

def RecordRep (c : Context) (name : Name) (tag : Nat) (ps : List (ValueRep c)) : ValueRep c where
  holds v t := (∃ vs, v.1 = .ctor name tag vs ∧ ∃ us, Returns c t [] (.ctor name us) ∧
    RecordFields c ps vs.toList us) ∨ ∃ reason, v.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨vs, hv, us, ret, fields⟩ => ⟨vs, hv, us, red ret, fields⟩

/-- All finite trees with the same payload share one representation.
The node's last two fields are its recursive children. -/
inductive TreeValue (c : Context) (node tip : Name) (ps : List (ValueRep c)) :
    Value → Spec.Term → Prop where
  | stuck (why : Name) {t : Spec.Term} : TreeValue c node tip ps (.stuck why) t
  | leaf {t : Spec.Term} (ret : Returns c t [] (.ctor tip [])) : TreeValue c node tip ps (.ctor tip 1 #[]) t
  | fork {t : Spec.Term} {vs : List Value} {us : List Spec.Term} {l r : Value} {a b : Spec.Term} (ret : Returns c t [] (.ctor node (us ++ [a,b])))
      (data : RecordFields c ps vs us)
      (cl : Soundness.Closed a) (cr : Soundness.Closed b)
      (left : TreeValue c node tip ps l a) (right : TreeValue c node tip ps r b) :
      TreeValue c node tip ps (.ctor node 0 (vs ++ [l,r]).toArray) t

theorem TreeValue.lift {c : Context} {node tip ps v t u}
    (h : TreeValue c node tip ps v u) (red : ∀ ⦃v⦄, Returns c u [] v → Returns c t [] v) :
    TreeValue c node tip ps v t := by
  cases h with
  | stuck => exact .stuck _
  | leaf ret => exact .leaf (red ret)
  | fork ret data cl cr left right => exact .fork (red ret) data cl cr left right

def TreeRep (c : Context) (node tip : Name) (ps : List (ValueRep c)) : ValueRep c where
  holds result t := TreeValue c node tip ps result.1 t
  expand _ _ _ red h := h.lift (fun _ ret => red ret)

mutual
inductive FamilyValue (c : Context) (rows : FamilyRows) (ps : List (ValueRep c)) :
    Value → Spec.Term → Prop where
  | stuck (why : Name) {t} : FamilyValue c rows ps (.stuck why) t
  | ctor {tag n row vs us t} (name : rows[tag]? = some (n,row)) (ret : Returns c t [] (.ctor n us))
      (items : FamilyFields c rows ps row vs us) : FamilyValue c rows ps (.ctor n tag vs.toArray) t

inductive FamilyFields (c : Context) (rows : FamilyRows) (ps : List (ValueRep c)) :
    List (Option Nat) → List Value → List Spec.Term → Prop where
  | nil : FamilyFields c rows ps [] [] []
  | field {i rep row x t xs ts} (get : ps[i]? = some rep)
      (cl : Soundness.Closed t) (head : ∀ s, rep.holds (x,s) t)
      (tail : FamilyFields c rows ps row xs ts) :
      FamilyFields c rows ps (some i :: row) (x::xs) (t::ts)
  | child {row x t xs ts} (cl : Soundness.Closed t) (head : FamilyValue c rows ps x t)
      (tail : FamilyFields c rows ps row xs ts) :
      FamilyFields c rows ps (none :: row) (x::xs) (t::ts)
end

theorem FamilyValue.lift {c : Context} {rows ps v t u}
    (h : FamilyValue c rows ps v u) (red : ∀ ⦃v⦄, Returns c u [] v → Returns c t [] v) :
    FamilyValue c rows ps v t := by
  cases h with
  | stuck => exact .stuck _
  | ctor get ret items => exact .ctor get (red ret) items

def FamilyRep (c : Context) (rows : FamilyRows) (ps : List (ValueRep c)) : ValueRep c where
  holds result t := FamilyValue c rows ps result.1 t
  expand _ _ _ red h := h.lift (fun _ ret => red ret)

inductive OptionFields {c : Context} (P : ValueRep c) :
    Name → Nat → Array Value → List Spec.Term → Prop where
  | none : OptionFields P ``Option.none 0 #[] []
  | some {x t} (closed : Soundness.Closed t) (item : ∀ s, P.holds (x,s) t) :
    OptionFields P ``Option.some 1 #[x] [t]

def OptionRep {c : Context} (P : ValueRep c) : ValueRep c where
  holds v t := (∃ n k vs, v.1 = .ctor n k vs ∧ ∃ us, Returns c t [] (.ctor n us) ∧
    OptionFields P n k vs us) ∨ ∃ reason, v.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨n,k,vs,hv,us,ret,fields⟩ =>
    ⟨n,k,vs,hv,us,red ret,fields⟩

def QuotRep {c : Context} (P : ValueRep c) : ValueRep c where
  holds v t := (∃ x, v.1 = .ctor ``Quot.mk 0 #[x] ∧ ∃ u,
    Returns c t [] (.quot u) ∧ Soundness.Closed u ∧ ∀ s, P.holds (x,s) u) ∨
    ∃ reason, v.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨x,eq,u,ret,rest⟩ => ⟨x,eq,u,red ret,rest⟩

/-- A call may supply one group of operands or several groups at once.
A proper prefix of a group must still return a closure. -/
inductive Remaining (p : Program) (count : Nat) : Value → Prop where
  | lambda {n : Nat} (body : Code) (env : Array Value) (le : count ≤ n) :
      Remaining p count (.fn n body env)
  | partialApp (i : Nat) (vs : Array Value) (bound : i < p.decls.size)
      (le : vs.size + count ≤ p.decls[i]!.arity) : Remaining p count (.pap i vs)
  | stuck (why : Name) : Remaining p count (.stuck why)

namespace Remaining
variable {p : Program} {count : Nat}

theorem fn (body : Code) (env : Array Value) : Remaining p count (.fn count body env) :=
  .lambda body env (Nat.le_refl _)

theorem pap (i : Nat) (vs : Array Value) (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = vs.size + count) : Remaining p count (.pap i vs) :=
  .partialApp i vs bound (Nat.le_of_eq arity.symm)

theorem weaken {v : Value} {n : Nat} (h : Remaining p count v) (le : n ≤ count) : Remaining p n v := by
  cases h with
  | stuck => exact .stuck _
  | lambda b env size => exact .lambda b env (Nat.le_trans le size)
  | partialApp i vs bound size => exact .partialApp i vs bound (Nat.le_trans (Nat.add_le_add_left le _) size)

end Remaining

def AppliesTo (c : Context) (p : Program) (args : List (ValueRep c)) (ret : ValueRep c) : ValueRep c where
  holds fn t :=
    (∀ i, fn.1 ≠ .thunk i) ∧
    ∀ (vs : Array Value) us, RecordFields c args vs.toList us →
      ∀ s : Store, Produced p s.constants s.memo →
        ∀ d, Realizes (Remember p ret) s (apply p d fn.1 vs) (apps t us)
  expand _ _ _ red fn :=
    ⟨fn.1, fun vs us xs s h d => (fn.2 vs us xs s h d).expand (red.applyMany us)⟩

def ExactTo (c : Context) (p : Program) (args : List (ValueRep c))
    (arity : Nat) (ret : ValueRep c) : ValueRep c where
  holds fn t := (AppliesTo c p args ret).holds fn t ∧ Remaining p arity fn.1
  expand _ _ _ red fn := ⟨(AppliesTo c p args ret).expand red fn.1,fn.2⟩

-- Closures in records use the same declaration table at every application.
def FunctionRep (c : Context) (args : List (ValueRep c)) (ret : Program → ValueRep c) : ValueRep c where
  holds fn t := (∀ i, fn.1 ≠ .thunk i) ∧ ∀ p, c.program = some p →
    (ExactTo c p args args.length (ret p)).holds fn t
  expand _ _ _ red fn := ⟨fn.1,fun p h =>
    (ExactTo c p args args.length (ret p)).expand red (fn.2 p h)⟩

-- A consumer that only supplies the full argument list need not know
-- how many operands are accepted by the first closure.
def SaturatedRep (c : Context) (args : List (ValueRep c)) (ret : ValueRep c) : ValueRep c where
  holds fn t := (∀ i, fn.1 ≠ .thunk i) ∧ ∀ p, c.program = some p →
    (AppliesTo c p args ret).holds fn t
  expand _ _ _ red fn := ⟨fn.1,fun p h =>
    (AppliesTo c p args ret).expand red (fn.2 p h)⟩

@[match_pattern] abbrev FieldTypes.callback (args : FieldTypes) (ret : ScalarType) :=
  FieldTypes.method args (.data ret)

def Cases.count : FieldTypes → Nat
  | .nil => 0
  | .cons _ ts | .method _ _ ts | .saturated _ _ ts => count ts + 1

mutual
def ScalarType.rep (c : Context) : ScalarType → ValueRep c
  | .nat => NatRep c
  | .natCase pos => NatCaseRep c pos
  | .int => IntRep c
  | .bool => BoolRep c
  | .array ty => StoredArrayRep (ty.rep c)
  | .wrap layer ty => Wrapper.Wrapped layer (ty.rep c)
  | .carrier => CarrierRep c
  | .type => {
      holds := fun v _ => (∃ n xs, v.1 = .type n xs) ∨ ∃ reason, v.1 = .stuck reason
      expand := fun _ _ _ _ h => h }
  | .bottom => {
      holds := fun v _ => ∃ reason, v.1 = .stuck reason
      expand := fun _ _ _ _ h => h }
  | .erased => {
      holds := fun v _ => v.1 = .erased ∨ ∃ reason, v.1 = .stuck reason
      expand := fun _ _ _ _ h => h }
  | .record name tag types => RecordRep c name tag (types.reps c)
  | .tree node tip payload => TreeRep c node tip (payload.reps c)
  | .family rows payload => FamilyRep c rows (payload.reps c)
  | .emptyList _ => RecordRep c ``List.nil 0 []
  | .list elem => ListRep (elem.rep c)
  | .chunk elem => ChunkRep (elem.rep c)
  | .methods args out => ChunkRep (FunctionRep c (args.reps c) (out.rep c))
  | .option elem => OptionRep (elem.rep c)
  | .quot elem => QuotRep (elem.rep c)
  | .quotFn args out => QuotRep (FunctionRep c (args.reps c) (out.rep c))
  | .bytes => BytesRep (Wrapper.stack [⟨``UInt8,``UInt8.ofBitVec⟩, Wrapper.bv, Wrapper.fin] (NatRep c))
  | .string => StringRep c
  | .utf8 => Utf8Rep (Wrapper.stack [⟨``UInt8,``UInt8.ofBitVec⟩, Wrapper.bv, Wrapper.fin] (NatRep c))
  | .enum ind => EnumRep c ind
  | .choice a b => {
      holds := fun v t => (a.rep c).holds v t ∨ (b.rep c).holds v t
      expand := fun _ _ _ red h =>
        h.imp ((a.rep c).expand red) ((b.rep c).expand red) }

def FieldTypes.reps (c : Context) : FieldTypes → List (ValueRep c)
  | .nil => []
  | .cons ty tail => ty.rep c :: tail.reps c
  | .saturated args ret tail => SaturatedRep c (args.reps c) (ret.rep c) :: tail.reps c
  | .method args out tail => FunctionRep c (args.reps c) (out.rep c) :: tail.reps c

def MethodResult.rep (c : Context) : MethodResult → Program → ValueRep c
  | .data ty, _ => ty.rep c
  | .more args out, p => ExactTo c p (args.reps c) (Cases.count args) (out.rep c p)
end

inductive NatPrimitive : Name → ScalarType → Prop where
  | add : NatPrimitive ``Nat.add .nat
  | sub : NatPrimitive ``Nat.sub .nat
  | mul : NatPrimitive ``Nat.mul .nat
  | div : NatPrimitive ``Nat.div .nat
  | mod : NatPrimitive ``Nat.mod .nat
  | gcd : NatPrimitive ``Nat.gcd .nat
  | land : NatPrimitive ``Nat.land .nat
  | lor : NatPrimitive ``Nat.lor .nat
  | xor : NatPrimitive ``Nat.xor .nat
  | pow : NatPrimitive ``Nat.pow .nat
  | shiftLeft : NatPrimitive ``Nat.shiftLeft .nat
  | shiftRight : NatPrimitive ``Nat.shiftRight .nat
  | beq : NatPrimitive ``Nat.beq .bool
  | ble : NatPrimitive ``Nat.ble .bool

theorem NatPrimitive.impl {n : Name} {ty : ScalarType} (op : NatPrimitive n ty) : ∃ f, scalar? n = some (.binary f) := by
  cases op <;> exact ⟨_, rfl⟩

def BinaryOk (c : Context) (n : Name) (P : ValueRep c) (impl : Option Prim) :=
  ∀ ⦃f⦄, impl = some (.binary f) →
    ∀ ⦃a b t u⦄, Scalar.bounded a → Scalar.bounded b →
      Returns c t [] (.nat a) → Returns c u [] (.nat b) →
      ∀ s, P.holds (f (.nat a) (.nat b), s) (bin n t u)

variable {n : Name}

theorem binaryPlain (limit : EnoughBytes c) (op : Nat → Nat → Nat)
    (prim : Spec.primitive? c.env c.limit n 0 =
      some (Spec.binary fun x y => Spec.numeral c.limit (op x y)))
    (bound : ∀ ⦃a b⦄, Scalar.bounded a → Scalar.bounded b → Scalar.bounded (op a b)) :
    BinaryOk c n (NatRep c) (some (Scalar.binary fun x y => .nat (op x y))) := by
  intro f hf a b t u ha hb x y s
  cases hf
  have ok := bound ha hb
  exact .inl ⟨op a b, rfl, ok, Returns.binary prim x y (numeral_ok limit ok)⟩

theorem binaryGuarded (limit : EnoughBytes c) (op : Nat → Nat → Nat)
    (prim : Spec.primitive? c.env c.limit n 0 =
      some (Spec.binary fun x y => Spec.numeral c.limit (op x y))) :
    BinaryOk c n (NatRep c) (some (Scalar.binary fun x y => Scalar.num (op x y))) := by
  intro f hf a b t u _ _ x y s
  cases hf
  by_cases h : Scalar.bounded (op a b)
  · exact .inl ⟨op a b, ite_eq_left h, h, Returns.binary prim x y (numeral_ok limit h)⟩
  · exact .inr ⟨`scalarLimit, ite_eq_right h⟩

theorem binaryBool (op : Nat → Nat → Bool)
    (prim : Spec.primitive? c.env c.limit n 0 =
      some (Spec.binary fun x y => Spec.bool (op x y))) :
    BinaryOk c n (BoolRep c) (some (Scalar.binary fun x y => .bool (op x y))) := by
  intro f hf a b t u _ _ x y s
  cases hf
  exact .inl ⟨op a b, rfl, Returns.binary prim x y rfl⟩

theorem pow_bounded (h : Scalar.powOK a b) : Scalar.bounded (a ^ b) := by
  apply (bounded_iff _).mpr
  have one : 1 < 2 ^ Scalar.maxBits := Nat.one_lt_two_pow (by decide)
  by_cases hb : b = 0
  · simpa only [hb, Nat.pow_zero]
  by_cases ha : a ≤ 1
  · exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left ha b) (by rwa [Nat.one_pow])
  simp only [Scalar.powOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have size := h.2.resolve_left ha
  have lt := (Nat.log2_lt (n := a) (by omega)).mp (Nat.lt_succ_self _)
  have lower := Nat.pow_lt_pow_left lt hb
  rw [← Nat.pow_mul] at lower
  exact Nat.lt_of_lt_of_le lower (Nat.pow_le_pow_right (by decide) size)

theorem binaryPow (limit : EnoughBytes c) :
    BinaryOk c ``Nat.pow (NatRep c) (some (Scalar.binary fun x y =>
      if Scalar.powOK x y then .nat (x ^ y) else Scalar.overflow)) := by
  intro f hf a b t u _ _ x y s
  cases hf
  by_cases ok : Scalar.powOK a b
  · have h := pow_bounded ok
    refine .inl ⟨a ^ b, ite_eq_left ok, h, Returns.binary
      (op := fun x y => if y > 0xffffffff || (x > 1 && Spec.numBytes x * y > c.limit)
        then none else Spec.numeral c.limit (x ^ y)) rfl x y ?_⟩
    simp only [pow_ok limit ok, Bool.false_eq_true, ite_false, numeral_ok limit h]
  · exact .inr ⟨`scalarLimit, ite_eq_right ok⟩

theorem binaryShiftLeft (limit : EnoughBytes c) :
    BinaryOk c ``Nat.shiftLeft (NatRep c) (some (Scalar.binary fun x y =>
      if y ≤ Scalar.maxBits then Scalar.num (x <<< y) else Scalar.overflow)) := by
  intro f hf a b t u ha _ x y s
  cases hf
  by_cases ok : b ≤ Scalar.maxBits
  · simp only [ite_eq_left ok]
    by_cases h : Scalar.bounded (a <<< b)
    · refine .inl ⟨a <<< b, ite_eq_left h, h, Returns.binary
        (op := fun x y => if y > 0xffffffff || Spec.numBytes x + y / 8 + 1 > c.limit
          then none else Spec.numeral c.limit (x <<< y)) rfl x y ?_⟩
      simp only [shift_ok limit ha ok, Bool.false_eq_true, ite_false, numeral_ok limit h]
    · exact .inr ⟨`scalarLimit, ite_eq_right h⟩
  · exact .inr ⟨`scalarLimit, ite_eq_right ok⟩

theorem NatPrimitive.sound {ty : ScalarType} (op : NatPrimitive n ty) (limit : EnoughBytes c) :
    BinaryOk c n (ty.rep c) (scalar? n) := by
  cases op with
  | add => exact binaryGuarded limit (· + ·) rfl
  | mul => exact binaryGuarded limit (· * ·) rfl
  | sub => exact binaryPlain limit (· - ·) rfl fun _ _ ha _ => bounded_of_le ha (Nat.sub_le ..)
  | div => exact binaryPlain limit (· / ·) rfl fun _ _ ha _ => bounded_of_le ha (Nat.div_le_self ..)
  | mod => exact binaryPlain limit (· % ·) rfl fun _ _ ha _ => bounded_of_le ha (Nat.mod_le ..)
  | gcd =>
    apply binaryPlain limit Nat.gcd rfl
    intro a b ha hb
    cases a with
    | zero => simpa only [Nat.gcd_zero_left] using hb
    | succ a => exact bounded_of_le ha (Nat.gcd_le_left _ (Nat.succ_pos a))
  | land => exact binaryPlain limit (· &&& ·) rfl fun _ _ ha _ => bounded_of_le ha Nat.and_le_left
  | lor =>
    apply binaryPlain limit (· ||| ·) rfl
    simp only [bounded_iff]
    exact fun _ _ hx hy => Nat.or_lt_two_pow hx hy
  | xor =>
    apply binaryPlain limit (· ^^^ ·) rfl
    simp only [bounded_iff]
    exact fun _ _ hx hy => Nat.xor_lt_two_pow hx hy
  | pow => exact binaryPow limit
  | shiftLeft => exact binaryShiftLeft limit
  | shiftRight =>
    exact binaryPlain limit (· >>> ·) rfl fun _ _ ha _ => bounded_of_le ha (Nat.shiftRight_le ..)
  | beq => exact binaryBool (· == ·) rfl
  | ble => exact binaryBool (fun a b => decide (a ≤ b)) rfl

variable {ty : ScalarType} {p : Program} {s : Store} {env : Array Value} {x y : Code}
  {i : Nat} {f : Value → Value → Value}

theorem ScalarType.independent (ty : ScalarType) : Independent (ty.rep c) := by
  induction ty using ScalarType.rec (motive_2 := fun _ => True) (motive_3 := fun _ => True) with
  | nil | cons | method | saturated | data | more => trivial
  | nat | natCase | int | bool | erased | type | carrier | bottom | record | tree | family | emptyList | list | chunk | methods | option | quot | quotFn
  | bytes | string | utf8 | enum => exact fun _ _ _ h _ => h
  | choice _ _ l r => exact fun _ _ _ h t => h.imp (fun a => l a t) (fun b => r b t)
  | array _ ih => exact storedIndependent ih
  | wrap _ _ ih => exact Wrapper.independent ih

theorem ScalarType.restate {v : Value} (h : (ty.rep c).holds (v, s) t) (s' : Store) :
    (ty.rep c).holds (v, s') t := ty.independent h s'

theorem ScalarType.stuck (ty : ScalarType) (c : Context) (s : Store) (reason : Name) (t : Spec.Term) :
    (ty.rep c).holds (.stuck reason, s) t := by
  induction ty using ScalarType.rec (motive_2 := fun _ => True) (motive_3 := fun _ => True) with
  | nil | cons | method | saturated | data | more => trivial
  | choice _ _ l _ => exact .inl l
  | carrier => exact Carrier.stuck _ _
  | tree => exact TreeValue.stuck _
  | family => exact FamilyValue.stuck _
  | bottom => exact ⟨reason,rfl⟩
  | _ => exact .inr ⟨reason,rfl⟩

theorem ScalarType.notThunk {v : Value} (h : (ty.rep c).holds (v, s) t) :
    ∀ i, v ≠ .thunk i := by
  intro i eq
  subst v
  induction ty using ScalarType.rec (motive_2 := fun _ => True) (motive_3 := fun _ => True) generalizing t with
  | nil | cons | method | saturated | data | more => trivial
  | wrap _ _ ih =>
    rcases h with ⟨_, _, _, _, arg⟩ | ⟨_, eq⟩
    · exact ih arg
    · contradiction
  | choice _ _ l r =>
    exact Or.elim h l r
  | carrier => change Carrier c (.thunk i) t at h; cases h
  | tree => change TreeValue c _ _ _ (.thunk i) t at h; cases h
  | family => change FamilyValue c _ _ (.thunk i) t at h; cases h
  | type => rcases h with ⟨_,_,h⟩ | ⟨_,h⟩ <;> contradiction
  | bottom => obtain ⟨_,h⟩ := h; contradiction
  | erased => rcases h with h | ⟨_, h⟩ <;> contradiction
  | enum => rcases h with ⟨_,_,h,_⟩ | ⟨_,h⟩ <;> contradiction
  | option => rcases h with ⟨_,_,_,h,_⟩ | ⟨_,h⟩ <;> contradiction
  | chunk | methods =>
    rcases h with ⟨xs,_,layout,_⟩|⟨_,eq⟩
    · change Chunk.Layout (.thunk i) _ _ at layout
      cases layout with
      | cons head _ => contradiction
    · contradiction
  | list =>
    rcases h with ⟨_|⟨_,_⟩, eq, _⟩ | ⟨_, eq⟩ <;> contradiction
  | nat | natCase | int | array | record | emptyList | quot | quotFn | bytes | string | utf8 => rcases h with ⟨_, h, _⟩ | ⟨_, h⟩ <;> contradiction
  | bool =>
    rcases h with ⟨b, h, _⟩ | ⟨_, h⟩
    · cases b <;> contradiction
    · contradiction

theorem Realizes.demandOfEval {d : Nat} (ok : Produced p s.constants s.memo)
    (h : ∀ k s, Produced p s.constants s.memo → Realizes (Remember p (ty.rep c)) s (eval p k env x) t) :
    Realizes (Remember p (ty.rep c)) s (demand p d env x) t := by
  rw [demand_step]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ d =>
    have direct := h 1 {s with left := 2} ok
    rw [eval.eq_def] at direct
    unfold Realizes at direct
    simp only [bind_eq, tick_pos _ (show ({s with left := 2} : Store).left ≠ 0 from Nat.succ_ne_zero 1),
      ite_true] at direct
    have finish (v : Value) (s' : Store) : (Remember p (ty.rep c)).holds (v, s') t →
        Realizes (Remember p (ty.rep c)) s' (match v with
          | .thunk _ => force p d v
          | _ => pure v) t := by
      intro hv
      cases v <;> try exact fun _ => hv
      exact False.elim (ScalarType.notThunk hv.1 _ rfl)
    dsimp only
    split
    · rw [pure_bind]
      apply finish
      exact ⟨ScalarType.restate (direct (Nat.succ_ne_zero 0)).1 _, ok⟩
    · rw [pure_bind]
      apply finish .erased s
      exact ⟨ScalarType.restate (direct (Nat.succ_ne_zero 0)).1 _, ok⟩
    · rw [pure_bind]
      rename_i n
      apply finish (.nat n) s
      exact ⟨ScalarType.restate (direct (Nat.succ_ne_zero 0)).1 _, ok⟩
    · refine Realizes.bind (h _ _ ok) ?_ finish
      intro v
      split
      · exact .force _ _ _
      · exact .pure _

theorem Realizes.binary {d : Nat} (limit : EnoughBytes c)
    (op : NatPrimitive n ty) (prim : scalar? n = some (.binary f))
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (ok : Produced p s.constants s.memo)
    (lhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (NatRep c)) s (demand p d env x) t)
    (rhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (NatRep c)) s (demand p d env y) u) :
    Realizes (Remember p (ty.rep c)) s (eval p (d+1) env (.call i #[x, y])) (bin n t u) := by
  refine Realizes.binaryPrim ok bound entry lhs rhs ?_
  intro v w s' s'' hv hw
  rcases hv with ⟨a, ev, ha, xh⟩ | ⟨e, ev⟩
  · change v = .nat a at ev
    subst v
    rcases hw with ⟨b, ew, hb, yh⟩ | ⟨e, ew⟩
    · change w = .nat b at ew
      subst w
      exact op.sound limit prim ha hb xh yh s''
    · change w = .stuck e at ew
      subst w
      exact ty.stuck _ _ _ _
  · change v = .stuck e at ev
    subst v
    exact ty.stuck _ _ _ _

end Lean.Kernel.VM.Refinement
