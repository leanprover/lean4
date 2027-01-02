/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Compiler.Basic
import Init.ByCases
import Init.Data.List.Lemmas
import Init.Omega

/-!
# Verified symbolic `Spec` reducer for environment primitive validation

Provides bounded, non-mutual symbolic reduction over `Spec.Term` patterns with holes and
explicit case assumptions (`symWhnf`, `symToNatExpr`, `symToBoolExpr`, `symUnwrapWord`),
together with soundness theorems connecting symbolic evaluation to `Spec.eval` and `WordSpec`.
Used once per `Environment` at compile time to validate standard `Init` definitions before
emitting native `PrimOp` instructions.
-/

namespace Lean.Kernel.VM.Symbolic

@[expose] public section

/-! ## `Pattern` syntax, structural equality, and `Spec.Term` instantiation -/

inductive Pattern where
  | hole (id : Nat)
  | var (i : Nat)
  | app (f x : Pattern)
  | lam (body : Pattern)
  | letE (val body : Pattern)
  | pi (dep : Bool) (dom body : Pattern)
  | const (name : Name) (arity : Nat)
  | lit (v : Literal)
  | proj (s : Name) (i : Nat) (e : Pattern)
  | byteList (b : ByteArray) (i : Nat)
  | stuck
  deriving Inhabited

def litBeq : Literal → Literal → Bool
  | .natVal a, .natVal b => a == b
  | .strVal a, .strVal b => a == b
  | _, _ => false

theorem litBeq_eq_true {a b : Literal} (h : litBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp [litBeq] at h <;> subst h <;> rfl

def byteArrayEq (a b : ByteArray) : Bool :=
  a.data == b.data

theorem byteArrayEq_eq_true {a b : ByteArray} (h : byteArrayEq a b = true) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      unfold byteArrayEq at h
      simp at h
      exact congrArg ByteArray.mk h

namespace Pattern

def beq : Pattern → Pattern → Bool
  | .hole a, .hole b => a == b
  | .var a, .var b => a == b
  | .app f₁ x₁, .app f₂ x₂ => beq f₁ f₂ && beq x₁ x₂
  | .lam b₁, .lam b₂ => beq b₁ b₂
  | .letE v₁ b₁, .letE v₂ b₂ => beq v₁ v₂ && beq b₁ b₂
  | .pi d₁ a₁ b₁, .pi d₂ a₂ b₂ => d₁ == d₂ && beq a₁ a₂ && beq b₁ b₂
  | .const n₁ k₁, .const n₂ k₂ => n₁ == n₂ && k₁ == k₂
  | .lit l₁, .lit l₂ => litBeq l₁ l₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ == s₂ && i₁ == i₂ && beq e₁ e₂
  | .byteList a₁ i₁, .byteList a₂ i₂ => byteArrayEq a₁ a₂ && i₁ == i₂
  | .stuck, .stuck => true
  | _, _ => false

instance : BEq Pattern := ⟨Pattern.beq⟩

theorem beq_eq_true {p q : Pattern} (h : Pattern.beq p q = true) : p = q := by
  induction p generalizing q with
  | hole a => cases q <;> simp [Pattern.beq] at h; exact congrArg Pattern.hole h
  | var a => cases q <;> simp [Pattern.beq] at h; exact congrArg Pattern.var h
  | app f₁ x₁ ihf ihx =>
    cases q <;> simp [Pattern.beq] at h
    rw [ihf h.1, ihx h.2]
  | lam b₁ ih =>
    cases q <;> simp [Pattern.beq] at h
    exact congrArg Pattern.lam (ih h)
  | letE v₁ b₁ ihv ihb =>
    cases q <;> simp [Pattern.beq] at h
    rw [ihv h.1, ihb h.2]
  | pi d₁ a₁ b₁ iha ihb =>
    cases q <;> simp [Pattern.beq] at h
    rw [h.1.1, iha h.1.2, ihb h.2]
  | const n₁ k₁ =>
    cases q <;> simp [Pattern.beq] at h
    rw [h.1, h.2]
  | lit l₁ =>
    cases q <;> simp [Pattern.beq] at h
    exact congrArg Pattern.lit (litBeq_eq_true h)
  | proj s₁ i₁ e₁ ihe =>
    cases q <;> simp [Pattern.beq] at h
    rw [h.1.1, h.1.2, ihe h.2]
  | byteList a₁ i₁ =>
    cases q <;> simp [Pattern.beq] at h
    rw [byteArrayEq_eq_true h.1, h.2]
  | stuck =>
    cases q <;> simp [Pattern.beq] at h; rfl

def size : Pattern → Nat
  | .app f x | .letE f x | .pi _ f x => 1 + size f + size x
  | .lam b | .proj _ _ b => 1 + size b
  | _ => 1

@[inline] def withinSize (limit : Nat) (p : Pattern) : Bool :=
  p.size ≤ limit

def fill (σ : Nat → Spec.Term) : Pattern → Spec.Term
  | .hole id => σ id
  | .var i => .var i
  | .app f x => .app (fill σ f) (fill σ x)
  | .lam b => .lam (fill σ b)
  | .letE v b => .letE (fill σ v) (fill σ b)
  | .pi dep a b => .pi dep (fill σ a) (fill σ b)
  | .const n k => .const n k
  | .lit v => .lit v
  | .proj s i e => .proj s i (fill σ e)
  | .byteList b i => .byteList b i
  | .stuck => .stuck

def ofTerm : Spec.Term → Pattern
  | .var i => .var i
  | .app f x => .app (ofTerm f) (ofTerm x)
  | .lam b => .lam (ofTerm b)
  | .letE v b => .letE (ofTerm v) (ofTerm b)
  | .pi dep a b => .pi dep (ofTerm a) (ofTerm b)
  | .const n k => .const n k
  | .lit v => .lit v
  | .proj s i e => .proj s i (ofTerm e)
  | .byteList b i => .byteList b i
  | .stuck => .stuck

@[simp] theorem fill_ofTerm (σ : Nat → Spec.Term) (t : Spec.Term) :
    (ofTerm t).fill σ = t := by
  induction t <;> simp_all [ofTerm, fill]

def closedAt (d : Nat) : Pattern → Bool
  | .var i => i < d
  | .app f x => closedAt d f && closedAt d x
  | .lam b => closedAt (d + 1) b
  | .letE v b | .pi _ v b => closedAt d v && closedAt (d + 1) b
  | .proj _ _ e => closedAt d e
  | _ => true

theorem closedAt_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {p : Pattern}
    (hp : p.closedAt d₁ = true) : p.closedAt d₂ = true := by
  induction p generalizing d₁ d₂ with
  | var i =>
    simp only [closedAt, decide_eq_true_eq] at hp ⊢
    omega
  | app f x ihf ihx =>
    simp only [closedAt, Bool.and_eq_true] at hp ⊢
    exact ⟨ihf hle hp.1, ihx hle hp.2⟩
  | lam b ih =>
    simp only [closedAt] at hp ⊢
    exact ih (by omega) hp
  | letE v b ihv ihb | pi _ v b ihv ihb =>
    simp only [closedAt, Bool.and_eq_true] at hp ⊢
    exact ⟨ihv hle hp.1, ihb (by omega) hp.2⟩
  | proj _ _ e ih =>
    simp only [closedAt] at hp ⊢
    exact ih hle hp
  | _ => rfl

theorem fill_closedAt {σ : Nat → Spec.Term} (hσ : ∀ i, Spec.Term.Closed (σ i))
    {d : Nat} {p : Pattern} (hp : p.closedAt d = true) :
    Spec.Term.ClosedAt d (p.fill σ) := by
  induction p generalizing d with
  | hole id => exact (hσ id).mono (Nat.zero_le d)
  | var i => simpa [closedAt, fill, Spec.Term.ClosedAt] using hp
  | app f x ihf ihx =>
    simp only [closedAt, Bool.and_eq_true] at hp
    exact ⟨ihf hp.1, ihx hp.2⟩
  | lam b ih => exact ih hp
  | letE v b ihv ihb | pi _ v b ihv ihb =>
    simp only [closedAt, Bool.and_eq_true] at hp
    exact ⟨ihv hp.1, ihb hp.2⟩
  | proj _ _ e ih => exact ih hp
  | _ => trivial

theorem ofTerm_closedAt {d : Nat} {t : Spec.Term}
    (ht : Spec.Term.ClosedAt d t) : (ofTerm t).closedAt d = true := by
  induction t generalizing d with
  | var i =>
    dsimp [Spec.Term.ClosedAt] at ht
    simp [ofTerm, closedAt, ht]
  | app f x ihf ihx => exact Bool.and_eq_true_iff.mpr ⟨ihf ht.1, ihx ht.2⟩
  | lam b ih => exact ih ht
  | letE v b ihv ihb | pi _ v b ihv ihb =>
    exact Bool.and_eq_true_iff.mpr ⟨ihv ht.1, ihb ht.2⟩
  | proj _ _ e ih => exact ih ht
  | _ => rfl

def subst (p x : Pattern) (d : Nat := 0) : Pattern :=
  match p with
  | .var i => if i == d then x else .var i
  | .app f a => .app (subst f x d) (subst a x d)
  | .lam b => .lam (subst b x (d + 1))
  | .letE v b => .letE (subst v x d) (subst b x (d + 1))
  | .pi dep a b => .pi dep (subst a x d) (subst b x (d + 1))
  | .proj s i e => .proj s i (subst e x d)
  | other => other

theorem fill_subst {σ : Nat → Spec.Term} (hσ : ∀ i, Spec.Term.Closed (σ i))
    (p x : Pattern) (d : Nat) :
    (p.subst x d).fill σ = Spec.subst (p.fill σ) (x.fill σ) d := by
  induction p generalizing d with
  | hole id =>
    simp only [subst, fill]
    exact (Spec.Term.subst_closed (hσ id) d).symm
  | var i =>
    simp only [subst, fill, Spec.subst]
    by_cases h : (i == d) = true <;> simp [h, fill]
  | app f a ihf iha => simp [subst, fill, Spec.subst, ihf d, iha d]
  | lam b ih => simp [subst, fill, Spec.subst, ih (d + 1)]
  | letE v b ihv ihb => simp [subst, fill, Spec.subst, ihv d, ihb (d + 1)]
  | pi dep a b iha ihb => simp [subst, fill, Spec.subst, iha d, ihb (d + 1)]
  | proj s i e ih => simp [subst, fill, Spec.subst, ih d]
  | _ => rfl

theorem closedAt_subst {d : Nat} {p x : Pattern}
    (hp : p.closedAt (d + 1) = true) (hx : x.closedAt 0 = true) :
    (p.subst x d).closedAt d = true := by
  induction p generalizing d with
  | var i =>
    simp only [subst]
    by_cases heq : i = d
    · simp [heq, closedAt_mono (Nat.zero_le d) hx]
    · have hne : (i == d) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hne, Bool.false_eq_true, ite_false]
      simp only [closedAt, decide_eq_true_eq] at hp ⊢
      omega
  | app f a ihf iha =>
    simp only [closedAt, Bool.and_eq_true] at hp
    exact Bool.and_eq_true_iff.mpr ⟨ihf hp.1, iha hp.2⟩
  | lam b ih => exact ih hp
  | letE v b ihv ihb | pi _ v b ihv ihb =>
    simp only [closedAt, Bool.and_eq_true] at hp
    exact Bool.and_eq_true_iff.mpr ⟨ihv hp.1, ihb hp.2⟩
  | proj _ _ e ih => exact ih hp
  | _ => rfl

def appList (f : Pattern) (args : List Pattern) : Pattern :=
  args.foldl .app f

@[simp] theorem appList_nil (f : Pattern) : appList f [] = f := rfl
@[simp] theorem appList_cons (f a : Pattern) (as : List Pattern) :
    appList f (a :: as) = appList (.app f a) as := rfl

theorem fill_appList (σ : Nat → Spec.Term) (f : Pattern) (args : List Pattern) :
    (appList f args).fill σ = Spec.Term.appList (f.fill σ) (args.map (fill σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem closedAt_appList {f : Pattern} {args : List Pattern}
    (hf : f.closedAt 0 = true) (ha : ∀ q ∈ args, q.closedAt 0 = true) :
    (appList f args).closedAt 0 = true := by
  induction args generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (Bool.and_eq_true_iff.mpr ⟨hf, ha a List.mem_cons_self⟩)
      (fun q hq => ha q (List.mem_cons_of_mem a hq))

def isAppOfArity : Pattern → Name → Nat → Bool
  | .const n _, name, 0 => n == name
  | .app f _, name, k + 1 => isAppOfArity f name k
  | _, _, _ => false

theorem isAppOfArity_fill (σ : Nat → Spec.Term) {p : Pattern} {name : Name} {k : Nat}
    (h : p.isAppOfArity name k = true) : (p.fill σ).isAppOfArity name k = true := by
  induction p generalizing k with
  | const n ar =>
    cases k <;> simp [isAppOfArity] at h
    simp [fill, Spec.Term.isAppOfArity, h]
  | app f x ihf _ =>
    cases k with
    | zero => simp [isAppOfArity] at h
    | succ m => exact ihf h
  | _ => cases k <;> simp [isAppOfArity] at h

def isProp (env : Decls) : Pattern → Nat → Bool
  | .const n _, k => Spec.propConst env n k
  | .app f _, k => isProp env f (k + 1)
  | _, _ => false

theorem isProp_fill (env : Decls) (σ : Nat → Spec.Term) {p : Pattern} {k : Nat}
    (h : p.isProp env k = true) : (p.fill σ).isProp env k = true := by
  induction p generalizing k with
  | const n ar => simpa [isProp, fill, Spec.Term.isProp] using h
  | app f x ihf _ => exact ihf h
  | _ => simp [isProp] at h

end Pattern

/-! ## Symbolic weak-head values (`SymVal`) and case `Assumption`s -/

inductive SymVal where
  | natLit (n : Nat)
  | natZero
  | natSucc (predHole : Nat)
  | natVar (valHole : Nat)
  | natHole (valHole : Nat)
  | natHoleSucc (valHole : Nat)
  | ctor (name : Name) (fields : List Pattern)
  deriving Inhabited

def SymVal.Holds (env : Decls) (maxBytes : Nat) (σ : Nat → Spec.Term) (t : Spec.Term) :
    SymVal → Prop
  | .natLit n => EvalTo env maxBytes t (.nat n)
  | .natZero => EvalTo env maxBytes t (.nat 0)
  | .natSucc h => ∃ k, σ h = .lit (.natVal k) ∧ EvalTo env maxBytes t (.nat (k + 1))
  | .natVar h => ∃ k, σ h = .lit (.natVal k) ∧ EvalTo env maxBytes t (.nat k)
  | .natHole h => ∃ k, EvalTo env maxBytes (σ h) (.nat k) ∧ EvalTo env maxBytes t (.nat k)
  | .natHoleSucc h =>
    ∃ k, Spec.numBytes (k + 1) ≤ maxBytes ∧
      EvalTo env maxBytes (σ h) (.nat k) ∧ EvalTo env maxBytes t (.nat (k + 1))
  | .ctor c fs =>
    (∀ q ∈ fs, q.closedAt 0 = true) ∧
      EvalTo env maxBytes t (.ctor c (fs.map (Pattern.fill σ)))

theorem SymVal.of_reducesTo {env : Decls} {maxBytes : Nat} {σ : Nat → Spec.Term}
    {t' t : Spec.Term} {sv : SymVal}
    (hr : ReducesTo env maxBytes t' t) (h : sv.Holds env maxBytes σ t) :
    sv.Holds env maxBytes σ t' := by
  cases sv with
  | natLit _ => exact hr.evalTo h
  | natZero => exact hr.evalTo h
  | natSucc _ | natVar _ =>
    obtain ⟨k, hσ, he⟩ := h
    exact ⟨k, hσ, hr.evalTo he⟩
  | natHole _ =>
    obtain ⟨k, hσ, he⟩ := h
    exact ⟨k, hσ, hr.evalTo he⟩
  | natHoleSucc _ =>
    obtain ⟨k, hnb, hσ, he⟩ := h
    exact ⟨k, hnb, hσ, hr.evalTo he⟩
  | ctor _ _ => exact ⟨h.1, hr.evalTo h.2⟩

theorem SymVal.holds_evalTo {env : Decls} {maxBytes : Nat} {σ : Nat → Spec.Term}
    {t : Spec.Term} {sv : SymVal}
    (h : sv.Holds env maxBytes σ t) :
    ∃ v, EvalTo env maxBytes t v := by
  cases sv with
  | natLit _ | natZero => exact ⟨_, h⟩
  | natSucc _ | natVar _ | natHole _ => obtain ⟨_, _, he⟩ := h; exact ⟨_, he⟩
  | natHoleSucc _ => obtain ⟨_, _, _, he⟩ := h; exact ⟨_, he⟩
  | ctor _ _ => exact ⟨_, h.2⟩

theorem SymVal.holds_transfer {env : Decls} {maxBytes : Nat} {σ : Nat → Spec.Term}
    {t₁ t₂ : Spec.Term} {v : Spec.Value} {sv : SymVal}
    (he₁ : EvalTo env maxBytes t₁ v)
    (he₂ : EvalTo env maxBytes t₂ v)
    (h : sv.Holds env maxBytes σ t₁) :
    sv.Holds env maxBytes σ t₂ := by
  cases sv with
  | natLit _ | natZero =>
    cases EvalTo.det he₁ h; exact he₂
  | natSucc _ | natVar _ =>
    obtain ⟨k, hσk, he⟩ := h; cases EvalTo.det he₁ he; exact ⟨k, hσk, he₂⟩
  | natHole _ =>
    obtain ⟨k, hσk, he⟩ := h; cases EvalTo.det he₁ he; exact ⟨k, hσk, he₂⟩
  | natHoleSucc _ =>
    obtain ⟨k, hnb, hσk, he⟩ := h; cases EvalTo.det he₁ he; exact ⟨k, hnb, hσk, he₂⟩
  | ctor _ _ =>
    cases EvalTo.det he₁ h.2; exact ⟨h.1, he₂⟩

structure Assumption where
  expr : Pattern
  val  : SymVal

def findAssumption? (assump : List Assumption) (p : Pattern) : Option SymVal :=
  match assump with
  | [] => none
  | a :: rest => if a.expr == p then some a.val else findAssumption? rest p

def AssumptionsHold (env : Decls) (maxBytes : Nat) (σ : Nat → Spec.Term)
    (assump : List Assumption) : Prop :=
  ∀ a ∈ assump, a.val.Holds env maxBytes σ (a.expr.fill σ)

theorem AssumptionsHold.append {env : Decls} {maxBytes : Nat} {σ : Nat → Spec.Term}
    {as₁ as₂ : List Assumption}
    (h₁ : AssumptionsHold env maxBytes σ as₁)
    (h₂ : AssumptionsHold env maxBytes σ as₂) :
    AssumptionsHold env maxBytes σ (as₁ ++ as₂) := by
  intro a ha
  rcases List.mem_append.mp ha with hm₁ | hm₂
  · exact h₁ a hm₁
  · exact h₂ a hm₂

theorem findAssumption?_sound {env : Decls} {maxBytes : Nat} {σ : Nat → Spec.Term}
    {assump : List Assumption} {p : Pattern} {sv : SymVal}
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hFind : findAssumption? assump p = some sv) :
    sv.Holds env maxBytes σ (p.fill σ) := by
  induction assump with
  | nil => simp [findAssumption?] at hFind
  | cons a rest ih =>
    unfold findAssumption? at hFind
    by_cases heq : (a.expr == p) = true
    · simp only [heq, ite_true, Option.some.injEq] at hFind
      subst hFind
      have hpeq : a.expr = p := Pattern.beq_eq_true heq
      rw [← hpeq]
      exact hAssump a List.mem_cons_self
    · simp only [heq, Bool.false_eq_true, ite_false] at hFind
      exact ih (fun b hb => hAssump b (List.mem_cons_of_mem a hb)) hFind

def symUnpack? : SymVal → Option (Name × List Pattern)
  | .ctor c fs => some (c, fs)
  | .natLit 0 | .natZero => some (``Nat.zero, [])
  | .natLit (k + 1) => some (``Nat.succ, [.lit (.natVal k)])
  | .natSucc h => some (``Nat.succ, [.hole h])
  | .natVar _ | .natHole _ | .natHoleSucc _ => none

theorem symUnpack?_sound {env : Decls} {maxBytes : Nat} {σ : Nat → Spec.Term}
    {t : Spec.Term} {sv : SymVal} {cname : Name} {fields : List Pattern}
    (ind : InductiveVal)
    (h : sv.Holds env maxBytes σ t)
    (hUnp : symUnpack? sv = some (cname, fields)) :
    (∀ q ∈ fields, q.closedAt 0 = true) ∧
      ∃ specVal, EvalTo env maxBytes t specVal ∧
        Spec.unpack ind specVal = some (cname, fields.map (Pattern.fill σ)) := by
  cases sv with
  | ctor c fs =>
    simp [symUnpack?] at hUnp; rcases hUnp with ⟨rfl, rfl⟩
    exact ⟨h.1, .ctor c (fs.map (Pattern.fill σ)), h.2, rfl⟩
  | natZero =>
    simp [symUnpack?] at hUnp; rcases hUnp with ⟨rfl, rfl⟩
    exact ⟨fun _ hq => by simp at hq, .nat 0, h, rfl⟩
  | natLit n =>
    cases n with
    | zero =>
      simp [symUnpack?] at hUnp; rcases hUnp with ⟨rfl, rfl⟩
      exact ⟨fun _ hq => by simp at hq, .nat 0, h, rfl⟩
    | succ k =>
      simp [symUnpack?] at hUnp; rcases hUnp with ⟨rfl, rfl⟩
      refine ⟨fun q hq => ?_, .nat (k + 1), h, rfl⟩
      simp at hq; subst hq; rfl
  | natSucc hId =>
    simp [symUnpack?] at hUnp; rcases hUnp with ⟨rfl, rfl⟩
    obtain ⟨k, hσ, he⟩ := h
    refine ⟨fun q hq => ?_, .nat (k + 1), he, ?_⟩
    · simp at hq; subst hq; rfl
    · simp [Spec.unpack, Pattern.fill, hσ]
  | natVar _ | natHole _ | natHoleSucc _ => simp [symUnpack?] at hUnp

/-! ## Ground `Nat` evaluation in symbolic WHNF -/

def evalGroundNatBin (minBytes : Nat) (name : Name) (a b : Nat) : Option SymVal :=
  let check (n : Nat) : Option SymVal :=
    if Spec.numBytes n ≤ minBytes then some (.natLit n) else none
  match name with
  | ``Nat.beq => some (.ctor (if a == b then ``Bool.true else ``Bool.false) [])
  | ``Nat.ble => some (.ctor (if a ≤ b then ``Bool.true else ``Bool.false) [])
  | ``Nat.add => check (a + b)
  | ``Nat.sub => check (a - b)
  | ``Nat.mul => check (a * b)
  | ``Nat.div => check (a / b)
  | ``Nat.mod => check (a % b)
  | ``Nat.gcd => check (a.gcd b)
  | ``Nat.land => check (a &&& b)
  | ``Nat.lor => check (a ||| b)
  | ``Nat.xor => check (a ^^^ b)
  | ``Nat.pow =>
    if b > 64 || (a > 1 && Spec.numBytes a * b > minBytes) then none else check (a ^ b)
  | ``Nat.shiftLeft =>
    if b > 64 || Spec.numBytes a + b / 8 + 1 > minBytes then none else check (a <<< b)
  | ``Nat.shiftRight => check (a >>> b)
  | _ => none

theorem evalGroundNatBin_sound {env : Decls} {minBytes maxBytes : Nat}
    {σ : Nat → Spec.Term} {name : Name} {a b : Nat} {tx ty : Spec.Term} {sv : SymVal}
    (hBytes : minBytes ≤ maxBytes)
    (hx : EvalTo env maxBytes tx (.nat a))
    (hy : EvalTo env maxBytes ty (.nat b))
    (hEval : evalGroundNatBin minBytes name a b = some sv) :
    sv.Holds env maxBytes σ (.app (.app (.const name 0) tx) ty) := by
  obtain ⟨fx, hfx⟩ := hx
  obtain ⟨fy, hfy⟩ := hy
  let F := max fx fy
  have hfx' : Spec.eval env maxBytes F tx [] = some (.nat a) :=
    ValRep.eval_mono (Nat.le_max_left fx fy) hfx
  have hfy' : Spec.eval env maxBytes F ty [] = some (.nat b) :=
    ValRep.eval_mono (Nat.le_max_right fx fy) hfy
  have hStep : ∀ (op : Spec.Eval → List Spec.Term → Option Spec.Value) (out : Spec.Value),
      (∀ fuel, Spec.primitive? env maxBytes fuel name 0 = some op) →
      op (Spec.eval env maxBytes F) [tx, ty] = some out →
      EvalTo env maxBytes (.app (.app (.const name 0) tx) ty) out := by
    intro op out hprim hop
    refine ⟨F + 3, ?_⟩
    have hev := Spec.Term.eval_appList (env := env) (limit := maxBytes) (F + 1) (.const name 0) [tx, ty] []
    simp only [Spec.Term.appList_cons, Spec.Term.appList_nil, List.length_cons, List.length_nil,
      List.append_nil] at hev
    rw [show F + 3 = (F + 1) + 2 by omega, hev]
    simp [Spec.eval, Spec.step, Spec.constant, hprim F, hop]
  unfold evalGroundNatBin at hEval
  split at hEval
  · simp only [Option.some.injEq] at hEval; subst hEval
    refine ⟨fun _ hq => by simp at hq, hStep _ _ (fun _ => rfl) ?_⟩
    by_cases h : a = b <;> simp [Spec.binary, Spec.bool, hfx', hfy', h, bind, Option.bind]
  · simp only [Option.some.injEq] at hEval; subst hEval
    refine ⟨fun _ hq => by simp at hq, hStep _ _ (fun _ => rfl) ?_⟩
    by_cases h : a ≤ b <;> simp [Spec.binary, Spec.bool, hfx', hfy', h, bind, Option.bind]
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · split at hEval
    · contradiction
    · next hg =>
      dsimp only at hEval
      split at hEval <;> simp at hEval; next hnb =>
      subst hEval
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hg
      have hb_ok : ¬ (b > 0xffffffff) := by omega
      have hmul_ok : ¬ (a > 1 ∧ Spec.numBytes a * b > maxBytes) := by
        intro ⟨ha1, hm⟩; have := hg.2 ha1; omega
      exact hStep _ _ (fun _ => rfl) (by
        simp [Spec.binary, Spec.numeral, hfx', hfy', hb_ok, hmul_ok, Nat.le_trans hnb hBytes,
          bind, Option.bind])
  · split at hEval
    · contradiction
    · next hg =>
      dsimp only at hEval
      split at hEval <;> simp at hEval; next hnb =>
      subst hEval
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
      have hb_ok : ¬ (b > 0xffffffff) := by omega
      have hsh_ok : ¬ (Spec.numBytes a + b / 8 + 1 > maxBytes) := by omega
      exact hStep _ _ (fun _ => rfl) (by
        simp [Spec.binary, Spec.numeral, hfx', hfy', hb_ok, hsh_ok, Nat.le_trans hnb hBytes,
          bind, Option.bind])
  · dsimp only at hEval
    split at hEval <;> simp at hEval; next hnb =>
    subst hEval
    exact hStep _ _ (fun _ => rfl) (by
      simp [Spec.binary, Spec.numeral, hfx', hfy', Nat.le_trans hnb hBytes, bind, Option.bind])
  · contradiction

/-! ## Non-mutual symbolic weak-head reducer (`symWhnf`) -/

def symHoleArg? : SymVal → Option Pattern
  | .natHole h => some (.hole h)
  | .natHoleSucc h => some (.app (.const ``Nat.succ 0) (.hole h))
  | _ => none

theorem symHoleArg?_sound {env : Decls} {maxBytes : Nat} {σ : Nat → Spec.Term}
    {t : Spec.Term} {sv : SymVal} {pat : Pattern}
    (h : sv.Holds env maxBytes σ t)
    (hp : symHoleArg? sv = some pat) :
    ∃ a, EvalTo env maxBytes (pat.fill σ) (.nat a) ∧ EvalTo env maxBytes t (.nat a) := by
  cases sv with
  | natHole id =>
    simp only [symHoleArg?, Option.some.injEq] at hp; subst hp
    obtain ⟨k, hσk, htk⟩ := h
    exact ⟨k, hσk, htk⟩
  | natHoleSucc id =>
    simp only [symHoleArg?, Option.some.injEq] at hp; subst hp
    obtain ⟨k, hnb, ⟨f, hf⟩, htk⟩ := h
    refine ⟨k + 1, ⟨f + 2, ?_⟩, htk⟩
    simp [Pattern.fill, Spec.eval, Spec.step, Spec.constant, Spec.primitive?,
      hf, Spec.numeral, hnb, bind, Option.bind]
  | _ => simp [symHoleArg?] at hp

def isGroundNatBinName (n : Name) : Bool :=
  match n with
  | ``Nat.beq | ``Nat.ble
  | ``Nat.add | ``Nat.sub | ``Nat.mul | ``Nat.div | ``Nat.mod | ``Nat.gcd
  | ``Nat.land | ``Nat.lor | ``Nat.xor | ``Nat.pow | ``Nat.shiftLeft | ``Nat.shiftRight => true
  | _ => false

def symWhnf (env : Decls) (minBytes : Nat) (assump : List Assumption) :
    Nat → Pattern → List Pattern → Option SymVal
  | 0, _, _ => none
  | fuel + 1, p, args =>
    match findAssumption? assump (Pattern.appList p args) with
    | some sv => some sv
    | none =>
      match p with
      | .app f x => symWhnf env minBytes assump fuel f (x :: args)
      | .lam body =>
        match args with
        | [] => none
        | x :: rest =>
          if x.closedAt 0 && body.withinSize 2048 then
            symWhnf env minBytes assump fuel (body.subst x 0) rest
          else none
      | .letE x body =>
        if x.closedAt 0 && body.withinSize 2048 then
          symWhnf env minBytes assump fuel (body.subst x 0) args
        else none
      | .lit l =>
        match l with
        | .natVal n => if args.isEmpty then some (.natLit n) else none
        | _ => none
      | .proj s idx e =>
        match symWhnf env minBytes assump fuel e [] with
        | some (.ctor cname fs) =>
          match env.find? cname with
          | some (.ctorInfo ci) =>
            if ci.induct == s then
              match fs[idx]? with
              | some fld => symWhnf env minBytes assump fuel fld args
              | none => none
            else none
          | _ => none
        | _ => none
      | .const name ulen =>
        if name == ``Nat.zero && ulen == 0 then
          if args.isEmpty then some (.natLit 0) else none
        else if name == ``Nat.succ && ulen == 0 then
          match args with
          | [x] =>
            match symWhnf env minBytes assump fuel x [] with
            | some (.natLit a) =>
              if Spec.numBytes (a + 1) ≤ minBytes then some (.natLit (a + 1)) else none
            | some (.natHole h) =>
              match findAssumption? assump (.app (.const ``Nat.succ 0) (.hole h)) with
              | some (.natHoleSucc h') => if h == h' then some (.natHoleSucc h) else none
              | _ => none
            | _ => none
          | _ => none
        else if ulen == 0 && isGroundNatBinName name then
          match args with
          | [x, y] =>
            match symWhnf env minBytes assump fuel x [], symWhnf env minBytes assump fuel y [] with
            | some (.natLit a), some (.natLit b) => evalGroundNatBin minBytes name a b
            | some svx, some svy =>
              match symHoleArg? svx, symHoleArg? svy with
              | some px, some py => findAssumption? assump (.app (.app (.const name 0) px) py)
              | _, _ => none
            | _, _ => none
          | _ => none
        else if name == ``Eq.rec && ulen == 2 && Spec.hasEqRec env then
          match args with
          | ty :: _ :: _ :: refl :: _ :: pf :: extra =>
            if pf.isAppOfArity ``Eq.refl 2 || ty.isProp env 0 then
              symWhnf env minBytes assump fuel refl extra
            else none
          | _ => none
        else if isPrimitiveConst name ulen == false then
          match env.find? name with
          | some info =>
            if info.levelParams.length == ulen then
              match info with
              | .defnInfo d =>
                if d.safety == .safe && exprSize d.value ≤ 512 then
                  symWhnf env minBytes assump fuel (Pattern.ofTerm (Spec.term d.value)) args
                else none
              | .ctorInfo ci =>
                if args.length == ci.numParams + ci.numFields &&
                    name != ``Nat.zero && name != ``Nat.succ then
                  some (.ctor name (args.drop ci.numParams))
                else none
              | .recInfo r =>
                if hLen : args.length ≥ r.getMajorIdx + 1 then
                  match env.find? r.getMajorInduct with
                  | some (.inductInfo ind) =>
                    match ind.type.getForallBody with
                    | .sort u =>
                      if Spec.canReduceRec r ind u && r.getFirstIndexIdx ≤ r.getMajorIdx + 1 then
                        let major := args[r.getMajorIdx]'(by omega)
                        match symWhnf env minBytes assump fuel major [] with
                        | some vmaj =>
                          match symUnpack? vmaj with
                          | some (cname, fields) =>
                            match r.rules.find? (·.ctor == cname) with
                            | some rule =>
                              if rule.nfields == fields.length && exprSize rule.rhs ≤ 512 then
                                let nextArgs := args.take r.getFirstIndexIdx ++ fields ++
                                  args.drop (r.getMajorIdx + 1)
                                symWhnf env minBytes assump fuel
                                  (Pattern.ofTerm (Spec.term rule.rhs)) nextArgs
                              else none
                            | none => none
                          | none => none
                        | none => none
                      else none
                    | _ => none
                  | _ => none
                else none
              | _ => none
            else none
          | none => none
        else none
      | _ => none

theorem list_closed_map_fill {σ : Nat → Spec.Term} (hσ : ∀ i, Spec.Term.Closed (σ i))
    {ps : List Pattern} (hps : ∀ q ∈ ps, q.closedAt 0 = true) :
    ∀ t ∈ ps.map (Pattern.fill σ), Spec.Term.Closed t := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  exact Pattern.fill_closedAt hσ (hps q hq)

theorem list_mem_of_mem_take {x : α} {n : Nat} {xs : List α} (h : x ∈ xs.take n) : x ∈ xs := by
  rw [← list_take_append_drop n xs]
  exact List.mem_append_left _ h

theorem list_mem_of_mem_drop {x : α} {n : Nat} {xs : List α} (h : x ∈ xs.drop n) : x ∈ xs := by
  rw [← list_take_append_drop n xs]
  exact List.mem_append_right _ h

theorem list_map_drop (f : α → β) : ∀ (n : Nat) (xs : List α),
    (xs.drop n).map f = (xs.map f).drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => list_map_drop f n xs

theorem list_map_take (f : α → β) : ∀ (n : Nat) (xs : List α),
    (xs.take n).map f = (xs.map f).take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (f x :: ·) (list_map_take f n xs)

theorem list_take_take_le : ∀ {m n : Nat} (_ : m ≤ n) (xs : List α),
    (xs.take n).take m = xs.take m
  | 0, _, _, _ => by simp
  | _ + 1, 0, h, _ => by omega
  | _ + 1, _ + 1, _, [] => rfl
  | _ + 1, _ + 1, h, x :: xs => congrArg (x :: ·) (list_take_take_le (by omega) xs)

theorem list_getElem?_take : ∀ {n i : Nat} (_ : i < n) (xs : List α),
    (xs.take n)[i]? = xs[i]?
  | 0, _, h, _ => by omega
  | _ + 1, _, _, [] => by simp
  | _ + 1, 0, _, _ :: _ => rfl
  | _ + 1, _ + 1, h, _ :: xs => list_getElem?_take (by omega) xs

theorem reducesTo_proj_eval {env : Decls} {maxBytes : Nat}
    {s cname : Name} {idx : Nat} {ci : ConstructorVal}
    {e fld : Spec.Term} {fs : List Spec.Term}
    (he : EvalTo env maxBytes e (.ctor cname fs))
    (hc : env.find? cname = some (.ctorInfo ci))
    (hind : ci.induct = s)
    (hidx : fs[idx]? = some fld)
    (hfldClosed : Spec.Term.Closed fld)
    (heClosed : Spec.Term.Closed e) :
    ReducesTo env maxBytes (.proj s idx e) fld := by
  refine ⟨heClosed, hfldClosed, fun fuel extra sv hev => ?_⟩
  obtain ⟨fe, hfe⟩ := he
  let F := max fuel fe
  refine ⟨F + 1, ?_⟩
  have hfe' : Spec.eval env maxBytes F e [] = some (.ctor cname fs) :=
    ValRep.eval_mono (Nat.le_max_right fuel fe) hfe
  have hev' : Spec.eval env maxBytes F fld extra = some sv :=
    ValRep.eval_mono (Nat.le_max_left fuel fe) hev
  simp [Spec.eval, Spec.step, Option.bind, hfe', Spec.project, hc, hind, hidx, hev',
    guard, pure, bind]

theorem isGroundNatBinName_primitive {env : Decls} {maxBytes : Nat} {name : Name}
    (h : isGroundNatBinName name = true) :
    ∃ fn : Nat → Nat → Option Spec.Value,
      ∀ fuel, Spec.primitive? env maxBytes fuel name 0 = some (Spec.binary fn) := by
  unfold isGroundNatBinName at h
  split at h <;> try contradiction
  all_goals exact ⟨_, fun _ => rfl⟩

theorem evalGroundBin_transfer {env : Decls} {maxBytes : Nat} {σ : Nat → Spec.Term}
    {name : Name} {tx₁ tx₂ ty₁ ty₂ : Spec.Term} {a b : Nat} {sv : SymVal}
    (hBin : isGroundNatBinName name = true)
    (hx₁ : EvalTo env maxBytes tx₁ (.nat a))
    (hx₂ : EvalTo env maxBytes tx₂ (.nat a))
    (hy₁ : EvalTo env maxBytes ty₁ (.nat b))
    (hy₂ : EvalTo env maxBytes ty₂ (.nat b))
    (h : sv.Holds env maxBytes σ (.app (.app (.const name 0) tx₁) ty₁)) :
    sv.Holds env maxBytes σ (.app (.app (.const name 0) tx₂) ty₂) := by
  obtain ⟨fn, hprim⟩ := isGroundNatBinName_primitive (env := env) (maxBytes := maxBytes) hBin
  obtain ⟨v, f₀, hf₀⟩ := SymVal.holds_evalTo h
  obtain ⟨fx₁, hfx₁⟩ := hx₁
  obtain ⟨fy₁, hfy₁⟩ := hy₁
  let F₁ := max f₀ (max fx₁ fy₁)
  have hf₀' : Spec.eval env maxBytes (F₁ + 3) (.app (.app (.const name 0) tx₁) ty₁) [] = some v :=
    ValRep.eval_mono (by omega) hf₀
  have hfx₁' : Spec.eval env maxBytes F₁ tx₁ [] = some (.nat a) :=
    ValRep.eval_mono (by omega) hfx₁
  have hfy₁' : Spec.eval env maxBytes F₁ ty₁ [] = some (.nat b) :=
    ValRep.eval_mono (by omega) hfy₁
  have happ₁ := Spec.Term.eval_appList (env := env) (limit := maxBytes) (F₁ + 1)
    (.const name 0) [tx₁, ty₁] []
  simp only [Spec.Term.appList_cons, Spec.Term.appList_nil, List.length_cons, List.length_nil,
    List.append_nil] at happ₁
  rw [show F₁ + 3 = (F₁ + 1) + 2 by omega, happ₁] at hf₀'
  simp only [Spec.eval, Spec.step, Spec.constant, hprim F₁, Spec.binary, hfx₁', hfy₁',
    bind, Option.bind] at hf₀'
  obtain ⟨fx₂, hfx₂⟩ := hx₂
  obtain ⟨fy₂, hfy₂⟩ := hy₂
  let F₂ := max fx₂ fy₂
  have hfx₂' : Spec.eval env maxBytes F₂ tx₂ [] = some (.nat a) :=
    ValRep.eval_mono (by omega) hfx₂
  have hfy₂' : Spec.eval env maxBytes F₂ ty₂ [] = some (.nat b) :=
    ValRep.eval_mono (by omega) hfy₂
  have he₂ : EvalTo env maxBytes (.app (.app (.const name 0) tx₂) ty₂) v := by
    refine ⟨F₂ + 3, ?_⟩
    have happ₂ := Spec.Term.eval_appList (env := env) (limit := maxBytes) (F₂ + 1)
      (.const name 0) [tx₂, ty₂] []
    simp only [Spec.Term.appList_cons, Spec.Term.appList_nil, List.length_cons, List.length_nil,
      List.append_nil] at happ₂
    rw [show F₂ + 3 = (F₂ + 1) + 2 by omega, happ₂]
    simp [Spec.eval, Spec.step, Spec.constant, hprim F₂, Spec.binary, hfx₂', hfy₂', hf₀',
      bind, Option.bind]
  exact SymVal.holds_transfer ⟨f₀, hf₀⟩ he₂ h

theorem symWhnf_sound {env : Decls} {minBytes maxBytes : Nat} {σ : Nat → Spec.Term}
    {assump : List Assumption} {fuel : Nat} {p : Pattern} {args : List Pattern} {sv : SymVal}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hBytes : minBytes ≤ maxBytes)
    (hp : p.closedAt 0 = true)
    (hargs : ∀ q ∈ args, q.closedAt 0 = true)
    (hWhnf : symWhnf env minBytes assump fuel p args = some sv) :
    sv.Holds env maxBytes σ ((Pattern.appList p args).fill σ) := by
  induction fuel generalizing p args sv with
  | zero => simp [symWhnf] at hWhnf
  | succ fuel ih =>
    unfold symWhnf at hWhnf
    cases hfa : findAssumption? assump (Pattern.appList p args) with
    | some sv₀ =>
      rw [hfa] at hWhnf
      simp only [Option.some.injEq] at hWhnf
      subst hWhnf
      exact findAssumption?_sound hAssump hfa
    | none =>
      rw [hfa] at hWhnf
      clear hfa
      dsimp only at hWhnf
      cases p with
      | app f x =>
        dsimp only at hWhnf
        simp only [Pattern.closedAt, Bool.and_eq_true] at hp
        exact ih (p := f) (args := x :: args) hp.1 (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hp.2
          · exact hargs q hm) hWhnf
      | lam body =>
        dsimp only at hWhnf
        cases args with
        | nil => simp at hWhnf
        | cons x rest =>
          dsimp only at hWhnf
          split at hWhnf <;> try contradiction
          next hcond =>
            have hx0 : x.closedAt 0 = true := (Bool.and_eq_true_iff.mp hcond).1
            have hsub := ih (Pattern.closedAt_subst hp hx0)
              (fun q hq => hargs q (List.mem_cons_of_mem x hq)) hWhnf
            rw [Pattern.fill_appList, Pattern.fill_subst hσ] at hsub
            rw [Pattern.appList_cons, Pattern.fill_appList]
            refine SymVal.of_reducesTo ?_ hsub
            exact (ReducesTo.beta (Pattern.fill_closedAt hσ hp)
              (Pattern.fill_closedAt hσ hx0)).appList
              (list_closed_map_fill hσ fun q hq => hargs q (List.mem_cons_of_mem x hq))
      | letE x body =>
        dsimp only at hWhnf
        split at hWhnf <;> try contradiction
        next hcond =>
          simp only [Pattern.closedAt, Bool.and_eq_true] at hp
          have hsub := ih (Pattern.closedAt_subst hp.2 hp.1) hargs hWhnf
          rw [Pattern.fill_appList, Pattern.fill_subst hσ] at hsub
          rw [Pattern.fill_appList]
          refine SymVal.of_reducesTo ?_ hsub
          exact (ReducesTo.letE (Pattern.fill_closedAt hσ hp.1)
            (Pattern.fill_closedAt hσ hp.2)).appList (list_closed_map_fill hσ hargs)
      | lit l =>
        dsimp only at hWhnf
        cases l with
        | natVal n =>
          cases args with
          | nil =>
            simp only [List.isEmpty_nil, ite_true, Option.some.injEq] at hWhnf
            subst hWhnf
            exact ⟨1, rfl⟩
          | cons _ _ => simp at hWhnf
        | _ => simp at hWhnf
      | proj s idx e =>
        dsimp only at hWhnf
        cases he : symWhnf env minBytes assump fuel e [] with
        | none => simp [he] at hWhnf
        | some sve =>
          rw [he] at hWhnf
          cases sve with
          | ctor cname fs =>
            dsimp only at hWhnf
            cases hc : env.find? cname with
            | none => simp [hc] at hWhnf
            | some cinfo =>
              rw [hc] at hWhnf
              cases cinfo with
              | ctorInfo ci =>
                dsimp only at hWhnf
                split at hWhnf <;> try contradiction
                next hind =>
                  cases hfi : fs[idx]? with
                  | none => simp [hfi] at hWhnf
                  | some fld =>
                    rw [hfi] at hWhnf
                    have he0 : e.closedAt 0 = true := hp
                    have heHolds := ih (p := e) (args := []) he0 (fun _ hq => nomatch hq) he
                    have hfld0 : fld.closedAt 0 = true :=
                      heHolds.1 fld (List.mem_of_getElem? hfi)
                    have hfldHolds := ih hfld0 hargs hWhnf
                    rw [Pattern.fill_appList] at hfldHolds ⊢
                    refine SymVal.of_reducesTo ?_ hfldHolds
                    have hmap_idx : (fs.map (Pattern.fill σ))[idx]? = some (fld.fill σ) := by
                      simp [List.getElem?_map, hfi]
                    exact (reducesTo_proj_eval heHolds.2 hc (beq_iff_eq.mp hind) hmap_idx
                      (Pattern.fill_closedAt hσ hfld0)
                      (Pattern.fill_closedAt hσ hp)).appList (list_closed_map_fill hσ hargs)
              | _ => simp at hWhnf
          | _ => simp at hWhnf
      | const name ulen =>
        by_cases hZero : (name == ``Nat.zero && ulen == 0) = true
        · simp only [hZero, ite_true] at hWhnf
          have hnm : name = ``Nat.zero := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hZero).1
          have hul : ulen = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hZero).2
          subst hnm hul
          cases args with
          | nil =>
            simp only [List.isEmpty_nil, ite_true, Option.some.injEq] at hWhnf
            subst hWhnf
            exact ⟨1, rfl⟩
          | cons _ _ => simp at hWhnf
        · simp only [hZero, Bool.false_eq_true, ite_false] at hWhnf
          by_cases hSucc : (name == ``Nat.succ && ulen == 0) = true
          · simp only [hSucc, ite_true] at hWhnf
            have hnm : name = ``Nat.succ := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hSucc).1
            have hul : ulen = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hSucc).2
            subst hnm hul
            match args with
            | [x] =>
              dsimp only at hWhnf
              cases hx : symWhnf env minBytes assump fuel x [] with
              | none => simp [hx] at hWhnf
              | some svx =>
                rw [hx] at hWhnf
                cases svx with
                | natLit a =>
                  dsimp only at hWhnf
                  split at hWhnf <;> simp at hWhnf
                  next hnb =>
                    subst hWhnf
                    obtain ⟨fx, hfx⟩ := ih (hargs x List.mem_cons_self) (fun _ hq => by simp at hq) hx
                    rw [Pattern.appList_nil] at hfx
                    refine ⟨fx + 2, ?_⟩
                    simp [Pattern.fill, Spec.eval, Spec.step, Spec.constant, Spec.primitive?,
                      hfx, Spec.numeral, Nat.le_trans hnb hBytes, bind, Option.bind]
                | natHole h =>
                  dsimp only at hWhnf
                  cases hfaSucc : findAssumption? assump (.app (.const ``Nat.succ 0) (.hole h)) with
                  | none => simp [hfaSucc] at hWhnf
                  | some svs =>
                    rw [hfaSucc] at hWhnf
                    cases svs with
                    | natHoleSucc h' =>
                      dsimp only at hWhnf
                      split at hWhnf <;> simp at hWhnf
                      next hEq =>
                      have hh : h' = h := (beq_iff_eq.mp hEq).symm
                      subst hh hWhnf
                      obtain ⟨k, hσk, ⟨fx, hfx⟩⟩ :=
                        ih (hargs x List.mem_cons_self) (fun _ hq => by simp at hq) hx
                      rw [Pattern.appList_nil] at hfx
                      obtain ⟨k', hnb', hσk', _⟩ := findAssumption?_sound hAssump hfaSucc
                      have hkeq : k = k' := by
                        cases EvalTo.det hσk hσk'; rfl
                      subst hkeq
                      refine ⟨k, hnb', hσk, fx + 2, ?_⟩
                      simp [Pattern.fill, Spec.eval, Spec.step, Spec.constant, Spec.primitive?,
                        hfx, Spec.numeral, hnb', bind, Option.bind]
                    | _ => simp at hWhnf
                | _ => simp at hWhnf
            | [] | _ :: _ :: _ => simp at hWhnf
          · simp only [hSucc, Bool.false_eq_true, ite_false] at hWhnf
            by_cases hBin : (ulen == 0 && isGroundNatBinName name) = true
            · simp only [hBin, ite_true] at hWhnf
              have hul : ulen = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hBin).1
              have hBinName : isGroundNatBinName name = true := (Bool.and_eq_true_iff.mp hBin).2
              subst hul
              match args with
              | [x, y] =>
                dsimp only at hWhnf
                cases hx : symWhnf env minBytes assump fuel x [] with
                | none => simp [hx] at hWhnf
                | some svx =>
                  rw [hx] at hWhnf
                  cases hy : symWhnf env minBytes assump fuel y [] with
                  | none =>
                    cases svx <;> simp [hy] at hWhnf
                  | some svy =>
                    rw [hy] at hWhnf
                    have hHoleTransfer :
                        (match symHoleArg? svx, symHoleArg? svy with
                         | some px, some py =>
                           findAssumption? assump (.app (.app (.const name 0) px) py)
                         | _, _ => none) = some sv →
                        sv.Holds env maxBytes σ
                          ((Pattern.appList (.const name 0) [x, y]).fill σ) := by
                      intro hm
                      cases hpx : symHoleArg? svx with
                      | none => simp [hpx] at hm
                      | some px =>
                        rw [hpx] at hm
                        cases hpy : symHoleArg? svy with
                        | none => simp [hpy] at hm
                        | some py =>
                          rw [hpy] at hm
                          have hsvx := ih (hargs x List.mem_cons_self) (fun _ hq => by simp at hq) hx
                          have hsvy := ih (hargs y (List.mem_cons_of_mem x List.mem_cons_self))
                            (fun _ hq => by simp at hq) hy
                          rw [Pattern.appList_nil] at hsvx hsvy
                          obtain ⟨a, hpa, hxa⟩ := symHoleArg?_sound hsvx hpx
                          obtain ⟨b, hpb, hyb⟩ := symHoleArg?_sound hsvy hpy
                          have hfa := findAssumption?_sound hAssump hm
                          simpa [Pattern.fill] using
                            evalGroundBin_transfer hBinName hpa hxa hpb hyb hfa
                    cases svx with
                    | natLit a =>
                      cases svy with
                      | natLit b =>
                        exact evalGroundNatBin_sound hBytes
                          (ih (hargs x List.mem_cons_self) (fun _ hq => by simp at hq) hx)
                          (ih (hargs y (List.mem_cons_of_mem x List.mem_cons_self))
                            (fun _ hq => by simp at hq) hy)
                          hWhnf
                      | _ => exact hHoleTransfer hWhnf
                    | _ => exact hHoleTransfer hWhnf
              | [] | [_] | _ :: _ :: _ :: _ => simp at hWhnf
            · simp only [hBin, Bool.false_eq_true, ite_false] at hWhnf
              by_cases hEqRec : (name == ``Eq.rec && ulen == 2 && Spec.hasEqRec env) = true
              · simp only [hEqRec, ite_true] at hWhnf
                have he12 := (Bool.and_eq_true_iff.mp hEqRec).1
                have hHas := (Bool.and_eq_true_iff.mp hEqRec).2
                have hnm : name = ``Eq.rec := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he12).1
                have hul : ulen = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he12).2
                subst hnm hul
                match args with
                | ty :: x :: m :: refl :: y :: pf :: extra =>
                  dsimp only at hWhnf
                  split at hWhnf <;> try contradiction
                  next hskip =>
                    have hrefl0 : refl.closedAt 0 = true :=
                      hargs refl (by simp)
                    have hextra0 : ∀ q ∈ extra, q.closedAt 0 = true :=
                      fun q hq => hargs q (by simp [hq])
                    have hsub := ih hrefl0 hextra0 hWhnf
                    have hskipSpec : ((pf.fill σ).isAppOfArity ``Eq.refl 2 ||
                        (ty.fill σ).isProp env 0) = true := by
                      rcases Bool.or_eq_true_iff.mp hskip with h1 | h2
                      · simp [Pattern.isAppOfArity_fill σ h1]
                      · simp [Pattern.isProp_fill env σ h2]
                    have hRed := ValRep.reducesTo_eqRec_skip (maxBytes := maxBytes)
                      hHas hskipSpec (list_closed_map_fill hσ hargs)
                    rw [Pattern.fill_appList] at hsub ⊢
                    exact SymVal.of_reducesTo hRed hsub
                | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
                  simp at hWhnf
              · simp only [hEqRec, Bool.false_eq_true, ite_false] at hWhnf
                by_cases hNotPrim : (isPrimitiveConst name ulen == false) = true
                · simp only [hNotPrim, ite_true] at hWhnf
                  have hnp := not_primitive? (env := env) (maxBytes := maxBytes)
                    (by simpa using hNotPrim)
                  cases hf : env.find? name with
                  | none => simp [hf] at hWhnf
                  | some info =>
                    rw [hf] at hWhnf
                    dsimp only at hWhnf
                    split at hWhnf <;> try contradiction
                    next hlvlB =>
                      have hlvl : info.levelParams.length = ulen := beq_iff_eq.mp hlvlB
                      cases hinfo : info with
                      | defnInfo d =>
                        rw [hinfo] at hWhnf
                        dsimp only at hWhnf
                        split at hWhnf <;> try contradiction
                        next hds =>
                          have hsafe : (d.safety == .safe) = true :=
                            (Bool.and_eq_true_iff.mp hds).1
                          have hd0 : (Pattern.ofTerm (Spec.term d.value)).closedAt 0 = true :=
                            Pattern.ofTerm_closedAt (Spec.Term.closed_term d.value)
                          have hsub := ih hd0 hargs hWhnf
                          rw [Pattern.fill_appList, Pattern.fill_ofTerm] at hsub
                          rw [Pattern.fill_appList]
                          exact SymVal.of_reducesTo
                            ((ValRep.reducesTo_defn (hinfo ▸ hf) hnp (hinfo ▸ hlvl) hsafe).appList
                              (list_closed_map_fill hσ hargs))
                            hsub
                      | ctorInfo ci =>
                        rw [hinfo] at hWhnf
                        dsimp only at hWhnf
                        split at hWhnf <;> try contradiction
                        next hci =>
                          simp only [Option.some.injEq] at hWhnf
                          subst hWhnf
                          have har : args.length = ci.numParams + ci.numFields :=
                            beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hci).1).1
                          refine ⟨fun q hq => hargs q (list_mem_of_mem_drop hq), ?_⟩
                          rw [Pattern.fill_appList, list_map_drop]
                          refine ⟨1 + (args.map (Pattern.fill σ)).length, ?_⟩
                          rw [Spec.Term.eval_appList, List.append_nil]
                          simp [Pattern.fill, Spec.eval, Spec.step, Spec.constant, hnp 0,
                            hinfo ▸ hf, hinfo ▸ hlvl, har, guard, pure, bind, Option.bind]
                      | recInfo r =>
                        rw [hinfo] at hWhnf
                        dsimp only at hWhnf
                        split at hWhnf <;> try contradiction
                        next hge =>
                          cases hind : env.find? r.getMajorInduct with
                          | none => simp [hind] at hWhnf
                          | some iinfo =>
                            rw [hind] at hWhnf
                            cases iinfo with
                            | inductInfo ind =>
                              dsimp only at hWhnf
                              cases hsort : ind.type.getForallBody with
                              | sort u =>
                                rw [hsort] at hWhnf
                                dsimp only at hWhnf
                                split at hWhnf <;> try contradiction
                                next hcr =>
                                  have hcan : Spec.canReduceRec r ind u = true :=
                                    (Bool.and_eq_true_iff.mp hcr).1
                                  have hfirst : r.getFirstIndexIdx ≤ r.getMajorIdx + 1 := by
                                    have := (Bool.and_eq_true_iff.mp hcr).2
                                    simpa [decide_eq_true_eq] using this
                                  cases hmaj : symWhnf env minBytes assump fuel
                                      (args[r.getMajorIdx]'(by omega)) [] with
                                  | none => simp [hmaj] at hWhnf
                                  | some vmaj =>
                                    rw [hmaj] at hWhnf
                                    dsimp only at hWhnf
                                    cases hunpEq : symUnpack? vmaj with
                                    | none => simp [hunpEq] at hWhnf
                                    | some cf =>
                                      rcases cf with ⟨cname, fields⟩
                                      rw [hunpEq] at hWhnf
                                      dsimp only at hWhnf
                                      cases hrule : r.rules.find? (·.ctor == cname) with
                                      | none => simp [hrule] at hWhnf
                                      | some rule =>
                                        rw [hrule] at hWhnf
                                        dsimp only at hWhnf
                                        split at hWhnf <;> try contradiction
                                        next hrf =>
                                          have hnf : rule.nfields = fields.length :=
                                            beq_iff_eq.mp (Bool.and_eq_true_iff.mp hrf).1
                                          have hmaj0 : (args[r.getMajorIdx]'(by omega)).closedAt 0 = true :=
                                            hargs _ (List.getElem_mem _)
                                          have hvmaj := ih hmaj0 (fun _ hq => by simp at hq) hmaj
                                          obtain ⟨hflds0, specVal, hevalMaj, hunpack⟩ :=
                                            symUnpack?_sound ind hvmaj hunpEq
                                          let recArgs := args.take (r.getMajorIdx + 1)
                                          let extraArgs := args.drop (r.getMajorIdx + 1)
                                          let nextArgs := args.take r.getFirstIndexIdx ++
                                            fields ++ extraArgs
                                          have hnext0 : ∀ q ∈ nextArgs, q.closedAt 0 = true := by
                                            intro q hq
                                            rcases List.mem_append.mp hq with h12 | h3
                                            · rcases List.mem_append.mp h12 with h1 | h2
                                              · exact hargs q (list_mem_of_mem_take h1)
                                              · exact hflds0 q h2
                                            · exact hargs q (list_mem_of_mem_drop h3)
                                          have hrhs0 : (Pattern.ofTerm (Spec.term rule.rhs)).closedAt 0 = true :=
                                            Pattern.ofTerm_closedAt (Spec.Term.closed_term rule.rhs)
                                          have hsub := ih hrhs0 hnext0 hWhnf
                                          rw [Pattern.fill_appList, Pattern.fill_ofTerm] at hsub
                                          have hsplit : args = recArgs ++ extraArgs :=
                                            (list_take_append_drop (r.getMajorIdx + 1) args).symm
                                          have htake_eq : recArgs.take r.getFirstIndexIdx =
                                              args.take r.getFirstIndexIdx :=
                                            list_take_take_le hfirst args
                                          have hrecLen : (recArgs.map (Pattern.fill σ)).length =
                                              r.getMajorIdx + 1 := by
                                            simp [recArgs, list_length_take, Nat.min_eq_left hge]
                                          have hmaj_idx : (recArgs.map (Pattern.fill σ))[r.getMajorIdx]? =
                                              some ((args[r.getMajorIdx]'(by omega)).fill σ) := by
                                            dsimp only [recArgs]
                                            rw [List.getElem?_map, list_getElem?_take (by omega),
                                              List.getElem?_eq_getElem (by omega)]
                                            rfl
                                          have hRed := (ValRep.reducesTo_recursor
                                            (hinfo ▸ hf) hnp (hinfo ▸ hlvl) hind hsort hcan hfirst
                                            hrecLen
                                            (list_closed_map_fill hσ fun q hq => hargs q (list_mem_of_mem_take hq))
                                            hmaj_idx hevalMaj hunpack
                                            (list_closed_map_fill hσ hflds0) hrule
                                            (by simp [hnf])).appList
                                            (list_closed_map_fill (ps := extraArgs) hσ
                                              fun q hq => hargs q (list_mem_of_mem_drop hq))
                                          simp only [appList_append] at hRed
                                          rw [Pattern.fill_appList, hsplit]
                                          dsimp only [Pattern.fill]
                                          dsimp only [nextArgs] at hsub
                                          simp only [List.map_append] at hsub ⊢
                                          rw [← htake_eq, list_map_take] at hsub
                                          have hsub' : sv.Holds env maxBytes σ
                                              (Spec.Term.appList (Spec.term rule.rhs)
                                                (((recArgs.map (Pattern.fill σ)).take r.getFirstIndexIdx ++
                                                  List.map (Pattern.fill σ) fields) ++
                                                  List.map (Pattern.fill σ) extraArgs)) := by
                                            simpa [List.append_assoc] using hsub
                                          exact SymVal.of_reducesTo hRed hsub'
                              | _ => simp [hsort] at hWhnf
                            | _ => simp at hWhnf
                      | _ => rw [hinfo] at hWhnf; simp at hWhnf
                · simp [hNotPrim] at hWhnf
      | _ => simp at hWhnf

/-! ## Algebraic `NatExpr` / `BoolExpr` symbolic normalizers -/

inductive NatArithOp where
  | add | sub | mul | div | mod | gcd
  | land | lor | xor | pow | shiftLeft | shiftRight
  deriving DecidableEq, Repr, Inhabited

namespace NatArithOp

def constName : NatArithOp → Name
  | .add => ``Nat.add
  | .sub => ``Nat.sub
  | .mul => ``Nat.mul
  | .div => ``Nat.div
  | .mod => ``Nat.mod
  | .gcd => ``Nat.gcd
  | .land => ``Nat.land
  | .lor => ``Nat.lor
  | .xor => ``Nat.xor
  | .pow => ``Nat.pow
  | .shiftLeft => ``Nat.shiftLeft
  | .shiftRight => ``Nat.shiftRight

def ofName? : Name → Option NatArithOp
  | ``Nat.add => some .add
  | ``Nat.sub => some .sub
  | ``Nat.mul => some .mul
  | ``Nat.div => some .div
  | ``Nat.mod => some .mod
  | ``Nat.gcd => some .gcd
  | ``Nat.land => some .land
  | ``Nat.lor => some .lor
  | ``Nat.xor => some .xor
  | ``Nat.pow => some .pow
  | ``Nat.shiftLeft => some .shiftLeft
  | ``Nat.shiftRight => some .shiftRight
  | _ => none

theorem ofName?_constName {n : Name} {op : NatArithOp}
    (h : ofName? n = some op) : op.constName = n := by
  unfold ofName? at h
  split at h <;> simp at h <;> subst h <;> rfl

def eval (limit : Nat) (op : NatArithOp) (a b : Nat) : Option Nat :=
  let check (n : Nat) : Option Nat :=
    if Spec.numBytes n ≤ limit then some n else none
  match op with
  | .add => check (a + b)
  | .sub => check (a - b)
  | .mul => check (a * b)
  | .div => check (a / b)
  | .mod => check (a % b)
  | .gcd => check (a.gcd b)
  | .land => check (a &&& b)
  | .lor => check (a ||| b)
  | .xor => check (a ^^^ b)
  | .pow =>
    if b > 0xffffffff || (a > 1 && Spec.numBytes a * b > limit) then none else check (a ^ b)
  | .shiftLeft =>
    if b > 0xffffffff || Spec.numBytes a + b / 8 + 1 > limit then none else check (a <<< b)
  | .shiftRight => check (a >>> b)

theorem eval_sound {env : Decls} {maxBytes : Nat} (op : NatArithOp)
    {tx ty : Spec.Term} {a b res : Nat}
    (hx : EvalTo env maxBytes tx (.nat a))
    (hy : EvalTo env maxBytes ty (.nat b))
    (hev : op.eval maxBytes a b = some res) :
    EvalTo env maxBytes (.app (.app (.const op.constName 0) tx) ty) (.nat res) := by
  obtain ⟨fx, hfx⟩ := hx
  obtain ⟨fy, hfy⟩ := hy
  let F := max fx fy
  have hfx' : Spec.eval env maxBytes F tx [] = some (.nat a) :=
    ValRep.eval_mono (Nat.le_max_left fx fy) hfx
  have hfy' : Spec.eval env maxBytes F ty [] = some (.nat b) :=
    ValRep.eval_mono (Nat.le_max_right fx fy) hfy
  refine ⟨F + 3, ?_⟩
  have happ := Spec.Term.eval_appList (env := env) (limit := maxBytes) (F + 1)
    (.const op.constName 0) [tx, ty] []
  simp only [Spec.Term.appList_cons, Spec.Term.appList_nil, List.length_cons, List.length_nil,
    List.append_nil] at happ
  rw [show F + 3 = (F + 1) + 2 by omega, happ]
  cases op <;> unfold eval at hev <;> dsimp [constName] at *
  all_goals
    try (split at hev; · contradiction)
    try dsimp only at hev
    split at hev <;> simp at hev
    subst hev
    simp_all [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, Spec.binary, Spec.numeral,
      bind, Option.bind]

end NatArithOp

inductive NatExpr where
  | hole (id : Nat)
  | lit (n : Nat)
  | succ (a : NatExpr)
  | bin (op : NatArithOp) (a b : NatExpr)
  deriving DecidableEq, Repr, Inhabited

namespace NatExpr

def eval (limit : Nat) (ν : Nat → Nat) : NatExpr → Option Nat
  | .hole id => some (ν id)
  | .lit n => some n
  | .succ a => do
    let va ← eval limit ν a
    if Spec.numBytes (va + 1) ≤ limit then some (va + 1) else none
  | .bin op a b => do
    let va ← eval limit ν a
    let vb ← eval limit ν b
    op.eval limit va vb

def HolesOk (env : Decls) (maxBytes : Nat) (σ : Nat → Spec.Term) (ν : Nat → Nat) :
    NatExpr → Prop
  | .hole id => EvalTo env maxBytes (σ id) (.nat (ν id))
  | .lit _ => True
  | .succ a => HolesOk env maxBytes σ ν a
  | .bin _ a b => HolesOk env maxBytes σ ν a ∧ HolesOk env maxBytes σ ν b

end NatExpr

def symToNatExpr (env : Decls) (minBytes : Nat) (assump : List Assumption) (whnfFuel : Nat) :
    Nat → Pattern → List Pattern → Option NatExpr
  | 0, _, _ => none
  | fuel + 1, p, args =>
    if args.isEmpty then
      match findAssumption? assump p with
      | some (.natLit n) => some (.lit n)
      | some .natZero => some (.lit 0)
      | some (.natVar id) => some (.hole id)
      | _ =>
        match p with
        | .hole id => some (.hole id)
        | .lit l =>
          match l with
          | .natVal n => some (.lit n)
          | _ => none
        | .app f x => symToNatExpr env minBytes assump whnfFuel fuel f [x]
        | .letE x body =>
          if x.closedAt 0 && body.withinSize 2048 then
            symToNatExpr env minBytes assump whnfFuel fuel (body.subst x 0) []
          else none
        | .proj s idx e =>
          match symWhnf env minBytes assump whnfFuel e [] with
          | some (.ctor cname fs) =>
            match env.find? cname with
            | some (.ctorInfo ci) =>
              if ci.induct == s then
                match fs[idx]? with
                | some fld => symToNatExpr env minBytes assump whnfFuel fuel fld []
                | none => none
              else none
            | _ => none
          | _ => none
        | .const name ulen =>
          if name == ``Nat.zero && ulen == 0 then
            some (.lit 0)
          else if isPrimitiveConst name ulen == false then
            match env.find? name with
            | some info =>
              if info.levelParams.length == ulen then
                match info with
                | .defnInfo d =>
                  if d.safety == .safe && exprSize d.value ≤ 512 then
                    symToNatExpr env minBytes assump whnfFuel fuel (Pattern.ofTerm (Spec.term d.value)) []
                  else none
                | _ => none
              else none
            | none => none
          else none
        | _ => none
    else
      match p with
      | .app f x => symToNatExpr env minBytes assump whnfFuel fuel f (x :: args)
      | .lam body =>
        match args with
        | [] => none
        | x :: rest =>
          if x.closedAt 0 && body.withinSize 2048 then
            symToNatExpr env minBytes assump whnfFuel fuel (body.subst x 0) rest
          else none
      | .letE x body =>
        if x.closedAt 0 && body.withinSize 2048 then
          symToNatExpr env minBytes assump whnfFuel fuel (body.subst x 0) args
        else none
      | .proj s idx e =>
        match symWhnf env minBytes assump whnfFuel e [] with
        | some (.ctor cname fs) =>
          match env.find? cname with
          | some (.ctorInfo ci) =>
            if ci.induct == s then
              match fs[idx]? with
              | some fld => symToNatExpr env minBytes assump whnfFuel fuel fld args
              | none => none
            else none
          | _ => none
        | _ => none
      | .const name ulen =>
        if name == ``Nat.succ && ulen == 0 then
          match args with
          | [x] => do
            let a ← symToNatExpr env minBytes assump whnfFuel fuel x []
            match a with
            | .lit n =>
              if Spec.numBytes (n + 1) ≤ minBytes then some (.lit (n + 1)) else some (.succ a)
            | _ => some (.succ a)
          | _ => none
        else if ulen == 0 && (NatArithOp.ofName? name).isSome then
          match NatArithOp.ofName? name, args with
          | some op, [x, y] => do
            let a ← symToNatExpr env minBytes assump whnfFuel fuel x []
            let b ← symToNatExpr env minBytes assump whnfFuel fuel y []
            match a, b with
            | .lit na, .lit nb =>
              match evalGroundNatBin minBytes name na nb with
              | some (.natLit r) => some (.lit r)
              | _ => some (.bin op a b)
            | _, _ => some (.bin op a b)
          | _, _ => none
        else if name == ``Eq.rec && ulen == 2 && Spec.hasEqRec env then
          match args with
          | ty :: _ :: _ :: refl :: _ :: pf :: extra =>
            if pf.isAppOfArity ``Eq.refl 2 || ty.isProp env 0 then
              symToNatExpr env minBytes assump whnfFuel fuel refl extra
            else none
          | _ => none
        else if isPrimitiveConst name ulen == false then
          match env.find? name with
          | some info =>
            if info.levelParams.length == ulen then
              match info with
              | .defnInfo d =>
                if d.safety == .safe && exprSize d.value ≤ 512 then
                  symToNatExpr env minBytes assump whnfFuel fuel
                    (Pattern.ofTerm (Spec.term d.value)) args
                else none
              | .recInfo r =>
                if hLen : args.length ≥ r.getMajorIdx + 1 then
                  match env.find? r.getMajorInduct with
                  | some (.inductInfo ind) =>
                    match ind.type.getForallBody with
                    | .sort u =>
                      if Spec.canReduceRec r ind u && r.getFirstIndexIdx ≤ r.getMajorIdx + 1 then
                        let major := args[r.getMajorIdx]'(by omega)
                        match symWhnf env minBytes assump whnfFuel major [] with
                        | some vmaj =>
                          match symUnpack? vmaj with
                          | some (cname, fields) =>
                            match r.rules.find? (·.ctor == cname) with
                            | some rule =>
                              if rule.nfields == fields.length && exprSize rule.rhs ≤ 512 then
                                let nextArgs := args.take r.getFirstIndexIdx ++ fields ++
                                  args.drop (r.getMajorIdx + 1)
                                symToNatExpr env minBytes assump whnfFuel fuel
                                  (Pattern.ofTerm (Spec.term rule.rhs)) nextArgs
                              else none
                            | none => none
                          | none => none
                        | none => none
                      else none
                    | _ => none
                  | _ => none
                else none
              | _ => none
            else none
          | none => none
        else none
      | _ => none

theorem symToNatExpr_sound {env : Decls} {minBytes maxBytes : Nat}
    {σ : Nat → Spec.Term} {ν : Nat → Nat} {assump : List Assumption}
    {whnfFuel fuel : Nat} {p : Pattern} {args : List Pattern} {ne : NatExpr} {res : Nat}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hBytes : minBytes ≤ maxBytes)
    (hp : p.closedAt 0 = true)
    (hargs : ∀ q ∈ args, q.closedAt 0 = true)
    (hSym : symToNatExpr env minBytes assump whnfFuel fuel p args = some ne)
    (hHoles : ne.HolesOk env maxBytes σ ν)
    (hEval : ne.eval maxBytes ν = some res) :
    EvalTo env maxBytes ((Pattern.appList p args).fill σ) (.nat res) := by
  induction fuel generalizing p args ne res with
  | zero => simp [symToNatExpr] at hSym
  | succ fuel ih =>
    unfold symToNatExpr at hSym
    by_cases hEmpty : args.isEmpty = true
    · simp only [hEmpty, ite_true] at hSym
      have hnil : args = [] := List.isEmpty_iff.mp hEmpty
      subst hnil
      have hFallback : ∀ (q : Pattern), q.closedAt 0 = true →
          (match q with
           | .hole id => some (.hole id)
           | .lit l =>
             match l with
             | .natVal n => some (.lit n)
             | _ => none
           | .app f x => symToNatExpr env minBytes assump whnfFuel fuel f [x]
           | .letE x body =>
             if x.closedAt 0 && body.withinSize 2048 then
               symToNatExpr env minBytes assump whnfFuel fuel (body.subst x 0) []
             else none
           | .proj s idx e =>
             match symWhnf env minBytes assump whnfFuel e [] with
             | some (.ctor cname fs) =>
               match env.find? cname with
               | some (.ctorInfo ci) =>
                 if ci.induct == s then
                   match fs[idx]? with
                   | some fld => symToNatExpr env minBytes assump whnfFuel fuel fld []
                   | none => none
                 else none
               | _ => none
             | _ => none
           | .const name ulen =>
             if name == ``Nat.zero && ulen == 0 then
               some (.lit 0)
             else if isPrimitiveConst name ulen == false then
               match env.find? name with
               | some info =>
                 if info.levelParams.length == ulen then
                   match info with
                   | .defnInfo d =>
                     if d.safety == .safe && exprSize d.value ≤ 512 then
                       symToNatExpr env minBytes assump whnfFuel fuel (Pattern.ofTerm (Spec.term d.value)) []
                     else none
                   | _ => none
                 else none
               | none => none
             else none
           | _ => none) = some ne →
          EvalTo env maxBytes ((Pattern.appList q []).fill σ) (.nat res) := by
        intro q hq0 hSym0
        cases q with
        | hole id =>
          dsimp only at hSym0
          simp only [Option.some.injEq] at hSym0; subst hSym0
          simp only [NatExpr.eval, Option.some.injEq] at hEval; subst hEval
          exact hHoles
        | lit l =>
          dsimp only at hSym0
          cases l <;> simp at hSym0
          subst hSym0; simp [NatExpr.eval] at hEval; subst hEval; exact ⟨1, rfl⟩
        | app f x =>
          dsimp only at hSym0
          simp only [Pattern.closedAt, Bool.and_eq_true] at hq0
          exact ih (p := f) (args := [x]) hq0.1
            (fun r hr => by simp at hr; subst hr; exact hq0.2) hSym0 hHoles hEval
        | letE x body =>
          dsimp only at hSym0
          split at hSym0 <;> try contradiction
          next _ =>
            simp only [Pattern.closedAt, Bool.and_eq_true] at hq0
            have hsub := ih (args := []) (Pattern.closedAt_subst hq0.2 hq0.1) (fun _ hr => nomatch hr)
              hSym0 hHoles hEval
            rw [Pattern.appList_nil, Pattern.fill_subst hσ] at hsub
            exact (ReducesTo.letE (Pattern.fill_closedAt hσ hq0.1)
              (Pattern.fill_closedAt hσ hq0.2)).evalTo hsub
        | proj s idx e =>
          dsimp only at hSym0
          cases he : symWhnf env minBytes assump whnfFuel e [] with
          | none => simp [he] at hSym0
          | some sve =>
            rw [he] at hSym0
            cases sve with
            | ctor cname fs =>
              dsimp only at hSym0
              cases hc : env.find? cname with
              | none => simp [hc] at hSym0
              | some cinfo =>
                rw [hc] at hSym0
                cases cinfo with
                | ctorInfo ci =>
                  dsimp only at hSym0
                  split at hSym0 <;> try contradiction
                  next hind =>
                    cases hfi : fs[idx]? with
                    | none => simp [hfi] at hSym0
                    | some fld =>
                      rw [hfi] at hSym0
                      have he0 : e.closedAt 0 = true := hq0
                      have heH := symWhnf_sound (args := []) hσ hAssump hBytes he0
                        (fun _ hr => nomatch hr) he
                      have hfld0 := heH.1 fld (List.mem_of_getElem? hfi)
                      have hsub := ih (args := []) hfld0 (fun _ hr => nomatch hr) hSym0 hHoles hEval
                      have hmap_idx : (fs.map (Pattern.fill σ))[idx]? = some (fld.fill σ) := by
                        simp [List.getElem?_map, hfi]
                      exact (reducesTo_proj_eval heH.2 hc (beq_iff_eq.mp hind) hmap_idx
                        (Pattern.fill_closedAt hσ hfld0) (Pattern.fill_closedAt hσ hq0)).evalTo hsub
                | _ => simp at hSym0
            | _ => simp at hSym0
        | const name ulen =>
          dsimp only at hSym0
          by_cases hZero : (name == ``Nat.zero && ulen == 0) = true
          · simp only [hZero, ite_true, Option.some.injEq] at hSym0
            have hnm : name = ``Nat.zero := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hZero).1
            have hul : ulen = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hZero).2
            subst hnm hul hSym0
            simp only [NatExpr.eval, Option.some.injEq] at hEval; subst hEval
            exact ⟨1, rfl⟩
          · simp only [hZero, Bool.false_eq_true, ite_false] at hSym0
            split at hSym0 <;> try contradiction
            next hNotPrim =>
              cases hf : env.find? name with
              | none => simp [hf] at hSym0
              | some info =>
                rw [hf] at hSym0
                dsimp only at hSym0
                split at hSym0 <;> try contradiction
                next hlvlB =>
                  have hlvl : info.levelParams.length = ulen := beq_iff_eq.mp hlvlB
                  cases hinfo : info with
                  | defnInfo d =>
                    rw [hinfo] at hSym0; dsimp only at hSym0
                    split at hSym0 <;> try contradiction
                    next hcond =>
                      have hsafe : (d.safety == .safe) = true :=
                        (Bool.and_eq_true_iff.mp hcond).1
                      have hsub := ih (args := []) (Pattern.ofTerm_closedAt (Spec.Term.closed_term d.value))
                        (fun _ hr => nomatch hr) hSym0 hHoles hEval
                      rw [Pattern.appList_nil, Pattern.fill_ofTerm] at hsub
                      exact (ValRep.reducesTo_defn (hinfo ▸ hf)
                        (not_primitive? (by simpa using hNotPrim)) (hinfo ▸ hlvl) hsafe).evalTo hsub
                  | _ => rw [hinfo] at hSym0; simp at hSym0
        | _ => simp at hSym0
      cases hfa : findAssumption? assump p with
      | some sv =>
        rw [hfa] at hSym
        have hsv := findAssumption?_sound hAssump hfa
        clear hfa
        cases sv with
        | natLit n =>
          simp only [Option.some.injEq] at hSym; subst hSym
          simp only [NatExpr.eval, Option.some.injEq] at hEval; subst hEval
          exact hsv
        | natZero =>
          simp only [Option.some.injEq] at hSym; subst hSym
          simp only [NatExpr.eval, Option.some.injEq] at hEval; subst hEval
          exact hsv
        | natVar id =>
          simp only [Option.some.injEq] at hSym; subst hSym
          simp only [NatExpr.eval, Option.some.injEq] at hEval; subst hEval
          obtain ⟨k, hσ_id, he_p⟩ := hsv
          have hlit_ev : EvalTo env maxBytes (σ id) (.nat k) := by rw [hσ_id]; exact ⟨1, rfl⟩
          have hk_eq : k = ν id := by
            have := EvalTo.det hlit_ev hHoles
            injection this
          subst hk_eq
          exact he_p
        | natSucc _ | natHole _ | natHoleSucc _ | ctor _ _ =>
          dsimp only at hSym
          exact hFallback p hp hSym
      | none =>
        rw [hfa] at hSym
        dsimp only at hSym
        exact hFallback p hp hSym
    · simp only [hEmpty, Bool.false_eq_true, ite_false] at hSym
      cases p with
      | app f x =>
        dsimp only at hSym
        simp only [Pattern.closedAt, Bool.and_eq_true] at hp
        exact ih (p := f) (args := x :: args) hp.1 (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hp.2
          · exact hargs q hm) hSym hHoles hEval
      | lam body =>
        dsimp only at hSym
        cases args with
        | nil => simp at hEmpty
        | cons x rest =>
          dsimp only at hSym
          split at hSym <;> try contradiction
          next hcond =>
            have hx0 := (Bool.and_eq_true_iff.mp hcond).1
            have hsub := ih (Pattern.closedAt_subst hp hx0)
              (fun q hq => hargs q (List.mem_cons_of_mem x hq)) hSym hHoles hEval
            rw [Pattern.fill_appList, Pattern.fill_subst hσ] at hsub
            rw [Pattern.appList_cons, Pattern.fill_appList]
            exact ((ReducesTo.beta (Pattern.fill_closedAt hσ hp)
              (Pattern.fill_closedAt hσ hx0)).appList
              (list_closed_map_fill hσ fun q hq => hargs q (List.mem_cons_of_mem x hq))).evalTo hsub
      | letE x body =>
        dsimp only at hSym
        split at hSym <;> try contradiction
        next _ =>
          simp only [Pattern.closedAt, Bool.and_eq_true] at hp
          have hsub := ih (Pattern.closedAt_subst hp.2 hp.1) hargs hSym hHoles hEval
          rw [Pattern.fill_appList, Pattern.fill_subst hσ] at hsub
          rw [Pattern.fill_appList]
          exact ((ReducesTo.letE (Pattern.fill_closedAt hσ hp.1)
            (Pattern.fill_closedAt hσ hp.2)).appList (list_closed_map_fill hσ hargs)).evalTo hsub
      | proj s idx e =>
        dsimp only at hSym
        cases he : symWhnf env minBytes assump whnfFuel e [] with
        | none => simp [he] at hSym
        | some sve =>
          rw [he] at hSym
          cases sve with
          | ctor cname fs =>
            dsimp only at hSym
            cases hc : env.find? cname with
            | none => simp [hc] at hSym
            | some cinfo =>
              rw [hc] at hSym
              cases cinfo with
              | ctorInfo ci =>
                dsimp only at hSym
                split at hSym <;> try contradiction
                next hind =>
                  cases hfi : fs[idx]? with
                  | none => simp [hfi] at hSym
                  | some fld =>
                    rw [hfi] at hSym
                    have he0 : e.closedAt 0 = true := hp
                    have heH := symWhnf_sound (args := []) hσ hAssump hBytes he0
                      (fun _ hq => nomatch hq) he
                    have hfld0 := heH.1 fld (List.mem_of_getElem? hfi)
                    have hsub := ih hfld0 hargs hSym hHoles hEval
                    rw [Pattern.fill_appList] at hsub ⊢
                    have hmap_idx : (fs.map (Pattern.fill σ))[idx]? = some (fld.fill σ) := by
                      simp [List.getElem?_map, hfi]
                    exact ((reducesTo_proj_eval heH.2 hc (beq_iff_eq.mp hind) hmap_idx
                      (Pattern.fill_closedAt hσ hfld0)
                      (Pattern.fill_closedAt hσ hp)).appList
                      (list_closed_map_fill hσ hargs)).evalTo hsub
              | _ => simp at hSym
          | _ => simp at hSym
      | const name ulen =>
        dsimp only at hSym
        by_cases hSucc : (name == ``Nat.succ && ulen == 0) = true
        · simp only [hSucc, ite_true] at hSym
          have hnm : name = ``Nat.succ := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hSucc).1
          have hul : ulen = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hSucc).2
          subst hnm hul
          match args with
          | [x] =>
            dsimp only [bind, Option.bind] at hSym
            cases ha : symToNatExpr env minBytes assump whnfFuel fuel x [] with
            | none => simp [ha] at hSym
            | some a =>
              rw [ha] at hSym; dsimp only at hSym
              have hx0 : x.closedAt 0 = true := hargs x List.mem_cons_self
              have hSuccStep : ∀ va, EvalTo env maxBytes (x.fill σ) (.nat va) →
                  Spec.numBytes (va + 1) ≤ maxBytes →
                  EvalTo env maxBytes (.app (.const ``Nat.succ 0) (x.fill σ)) (.nat (va + 1)) := by
                intro va ⟨fx, hfx⟩ hnb
                exact ⟨fx + 2, by
                  simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hfx,
                    Spec.numeral, hnb, bind, Option.bind]⟩
              have hSuccCase : ne = .succ a →
                  EvalTo env maxBytes (.app (.const ``Nat.succ 0) (x.fill σ)) (.nat res) := by
                intro hne
                subst hne
                simp only [NatExpr.eval, bind, Option.bind] at hEval
                cases hva : a.eval maxBytes ν with
                | none => simp [hva] at hEval
                | some va =>
                  rw [hva] at hEval; dsimp only at hEval
                  split at hEval <;> simp at hEval
                  next hnb2 =>
                    subst hEval
                    have hxa := ih hx0 (fun _ hq => by simp at hq) ha hHoles hva
                    exact hSuccStep va hxa hnb2
              cases a with
              | lit n =>
                by_cases hnb : Spec.numBytes (n + 1) ≤ minBytes
                · simp only [hnb, ite_true, Option.some.injEq] at hSym
                  subst hSym
                  simp only [NatExpr.eval, Option.some.injEq] at hEval; subst hEval
                  have hxa := ih hx0 (fun _ hq => by simp at hq) ha trivial rfl
                  exact hSuccStep n hxa (Nat.le_trans hnb hBytes)
                · simp only [hnb, ite_false, Option.some.injEq] at hSym
                  exact hSuccCase hSym.symm
              | _ =>
                simp only [Option.some.injEq] at hSym
                exact hSuccCase hSym.symm
          | [] | _ :: _ :: _ => simp at hSym
        · simp only [hSucc, Bool.false_eq_true, ite_false] at hSym
          by_cases hArith : (ulen == 0 && (NatArithOp.ofName? name).isSome) = true
          · simp only [hArith, ite_true] at hSym
            have hul : ulen = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hArith).1
            subst hul
            cases hop : NatArithOp.ofName? name with
            | none => simp [hop] at hArith
            | some op =>
              rw [hop] at hSym
              have hopName : op.constName = name := NatArithOp.ofName?_constName hop
              match args with
              | [x, y] =>
                dsimp only [bind, Option.bind] at hSym
                cases ha : symToNatExpr env minBytes assump whnfFuel fuel x [] with
                | none => simp [ha] at hSym
                | some a =>
                  rw [ha] at hSym; dsimp only at hSym
                  cases hb : symToNatExpr env minBytes assump whnfFuel fuel y [] with
                  | none => simp [hb] at hSym
                  | some b =>
                    rw [hb] at hSym; dsimp only at hSym
                    have hx0 : x.closedAt 0 = true := hargs x List.mem_cons_self
                    have hy0 : y.closedAt 0 = true :=
                      hargs y (List.mem_cons_of_mem x List.mem_cons_self)
                    have hBinCase : ne = .bin op a b →
                        EvalTo env maxBytes (.app (.app (.const name 0) (x.fill σ)) (y.fill σ))
                          (.nat res) := by
                      intro hne
                      subst hne
                      simp only [NatExpr.eval, bind, Option.bind] at hEval
                      cases hva : a.eval maxBytes ν with
                      | none => simp [hva] at hEval
                      | some va =>
                        rw [hva] at hEval; dsimp only at hEval
                        cases hvb : b.eval maxBytes ν with
                        | none => simp [hvb] at hEval
                        | some vb =>
                          rw [hvb] at hEval; dsimp only at hEval
                          rw [← hopName]
                          exact NatArithOp.eval_sound op
                            (ih hx0 (fun _ hq => by simp at hq) ha hHoles.1 hva)
                            (ih hy0 (fun _ hq => by simp at hq) hb hHoles.2 hvb)
                            hEval
                    cases a with
                    | lit na =>
                      cases b with
                      | lit nb =>
                        dsimp only at hSym
                        cases hg : evalGroundNatBin minBytes name na nb with
                        | some sv =>
                          rw [hg] at hSym
                          cases sv with
                          | natLit r =>
                            simp only [Option.some.injEq] at hSym; subst hSym
                            simp only [NatExpr.eval, Option.some.injEq] at hEval; subst hEval
                            exact evalGroundNatBin_sound (σ := σ) hBytes
                              (ih hx0 (fun _ hq => by simp at hq) ha trivial rfl)
                              (ih hy0 (fun _ hq => by simp at hq) hb trivial rfl)
                              hg
                          | _ =>
                            simp only [Option.some.injEq] at hSym
                            exact hBinCase hSym.symm
                        | none =>
                          rw [hg] at hSym
                          simp only [Option.some.injEq] at hSym
                          exact hBinCase hSym.symm
                      | _ =>
                        simp only [Option.some.injEq] at hSym
                        exact hBinCase hSym.symm
                    | _ =>
                      simp only [Option.some.injEq] at hSym
                      exact hBinCase hSym.symm
              | [] | [_] | _ :: _ :: _ :: _ => simp at hSym
          · simp only [hArith, Bool.false_eq_true, ite_false] at hSym
            by_cases hEqRec : (name == ``Eq.rec && ulen == 2 && Spec.hasEqRec env) = true
            · simp only [hEqRec, ite_true] at hSym
              have he12 := (Bool.and_eq_true_iff.mp hEqRec).1
              have hHas := (Bool.and_eq_true_iff.mp hEqRec).2
              have hnm : name = ``Eq.rec := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he12).1
              have hul : ulen = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he12).2
              subst hnm hul
              match args with
              | ty :: x :: m :: refl :: y :: pf :: extra =>
                dsimp only at hSym
                split at hSym <;> try contradiction
                next hskip =>
                  have hsub := ih (hargs refl (by simp))
                    (fun q hq => hargs q (by simp [hq])) hSym hHoles hEval
                  have hskipSpec : ((pf.fill σ).isAppOfArity ``Eq.refl 2 ||
                      (ty.fill σ).isProp env 0) = true := by
                    rcases Bool.or_eq_true_iff.mp hskip with h1 | h2
                    · simp [Pattern.isAppOfArity_fill σ h1]
                    · simp [Pattern.isProp_fill env σ h2]
                  have hRed := ValRep.reducesTo_eqRec_skip (maxBytes := maxBytes)
                    hHas hskipSpec (list_closed_map_fill hσ hargs)
                  rw [Pattern.fill_appList] at hsub ⊢
                  exact hRed.evalTo hsub
              | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
                simp at hSym
            · simp only [hEqRec, Bool.false_eq_true, ite_false] at hSym
              by_cases hNotPrim : (isPrimitiveConst name ulen == false) = true
              · simp only [hNotPrim, ite_true] at hSym
                have hnp := not_primitive? (env := env) (maxBytes := maxBytes)
                  (by simpa using hNotPrim)
                cases hf : env.find? name with
                | none => simp [hf] at hSym
                | some info =>
                  rw [hf] at hSym
                  dsimp only at hSym
                  split at hSym <;> try contradiction
                  next hlvlB =>
                    have hlvl : info.levelParams.length = ulen := beq_iff_eq.mp hlvlB
                    cases hinfo : info with
                    | defnInfo d =>
                      rw [hinfo] at hSym; dsimp only at hSym
                      split at hSym <;> try contradiction
                      next hds =>
                        have hsafe : (d.safety == .safe) = true :=
                          (Bool.and_eq_true_iff.mp hds).1
                        have hsub := ih (Pattern.ofTerm_closedAt (Spec.Term.closed_term d.value))
                          hargs hSym hHoles hEval
                        rw [Pattern.fill_appList, Pattern.fill_ofTerm] at hsub
                        rw [Pattern.fill_appList]
                        exact ((ValRep.reducesTo_defn (hinfo ▸ hf) hnp (hinfo ▸ hlvl) hsafe).appList
                          (list_closed_map_fill hσ hargs)).evalTo hsub
                    | recInfo r =>
                      rw [hinfo] at hSym; dsimp only at hSym
                      split at hSym <;> try contradiction
                      next hge =>
                        cases hind : env.find? r.getMajorInduct with
                        | none => simp [hind] at hSym
                        | some iinfo =>
                          rw [hind] at hSym
                          cases iinfo with
                          | inductInfo ind =>
                            dsimp only at hSym
                            cases hsort : ind.type.getForallBody with
                            | sort u =>
                              rw [hsort] at hSym; dsimp only at hSym
                              split at hSym <;> try contradiction
                              next hcr =>
                                have hcan := (Bool.and_eq_true_iff.mp hcr).1
                                have hfirst : r.getFirstIndexIdx ≤ r.getMajorIdx + 1 := by
                                  have := (Bool.and_eq_true_iff.mp hcr).2
                                  simpa [decide_eq_true_eq] using this
                                cases hmaj : symWhnf env minBytes assump whnfFuel
                                    (args[r.getMajorIdx]'(by omega)) [] with
                                | none => simp [hmaj] at hSym
                                | some vmaj =>
                                  rw [hmaj] at hSym; dsimp only at hSym
                                  cases hunpEq : symUnpack? vmaj with
                                  | none => simp [hunpEq] at hSym
                                  | some cf =>
                                    rcases cf with ⟨cname, fields⟩
                                    rw [hunpEq] at hSym; dsimp only at hSym
                                    cases hrule : r.rules.find? (·.ctor == cname) with
                                    | none => simp [hrule] at hSym
                                    | some rule =>
                                      rw [hrule] at hSym; dsimp only at hSym
                                      split at hSym <;> try contradiction
                                      next hrf =>
                                        have hnf : rule.nfields = fields.length :=
                                          beq_iff_eq.mp (Bool.and_eq_true_iff.mp hrf).1
                                        have hvmaj := symWhnf_sound (args := []) hσ hAssump hBytes
                                          (hargs _ (List.getElem_mem _)) (fun _ hq => nomatch hq) hmaj
                                        obtain ⟨hflds0, specVal, hevalMaj, hunpack⟩ :=
                                          symUnpack?_sound ind hvmaj hunpEq
                                        let recArgs := args.take (r.getMajorIdx + 1)
                                        let extraArgs := args.drop (r.getMajorIdx + 1)
                                        let nextArgs := args.take r.getFirstIndexIdx ++
                                          fields ++ extraArgs
                                        have hnext0 : ∀ q ∈ nextArgs, q.closedAt 0 = true := by
                                          intro q hq
                                          rcases List.mem_append.mp hq with h12 | h3
                                          · rcases List.mem_append.mp h12 with h1 | h2
                                            · exact hargs q (list_mem_of_mem_take h1)
                                            · exact hflds0 q h2
                                          · exact hargs q (list_mem_of_mem_drop h3)
                                        have hsub := ih (Pattern.ofTerm_closedAt (Spec.Term.closed_term rule.rhs))
                                          hnext0 hSym hHoles hEval
                                        rw [Pattern.fill_appList, Pattern.fill_ofTerm] at hsub
                                        have hsplit : args = recArgs ++ extraArgs :=
                                          (list_take_append_drop (r.getMajorIdx + 1) args).symm
                                        have htake_eq : recArgs.take r.getFirstIndexIdx =
                                            args.take r.getFirstIndexIdx :=
                                          list_take_take_le hfirst args
                                        have hrecLen : (recArgs.map (Pattern.fill σ)).length =
                                            r.getMajorIdx + 1 := by
                                          simp [recArgs, list_length_take, Nat.min_eq_left hge]
                                        have hmaj_idx : (recArgs.map (Pattern.fill σ))[r.getMajorIdx]? =
                                            some ((args[r.getMajorIdx]'(by omega)).fill σ) := by
                                          dsimp only [recArgs]
                                          rw [List.getElem?_map, list_getElem?_take (by omega),
                                            List.getElem?_eq_getElem (by omega)]
                                          rfl
                                        have hRed := (ValRep.reducesTo_recursor
                                          (hinfo ▸ hf) hnp (hinfo ▸ hlvl) hind hsort hcan hfirst
                                          hrecLen
                                          (list_closed_map_fill hσ fun q hq => hargs q (list_mem_of_mem_take hq))
                                          hmaj_idx hevalMaj hunpack
                                          (list_closed_map_fill hσ hflds0) hrule
                                          (by simp [hnf])).appList
                                          (list_closed_map_fill (ps := extraArgs) hσ
                                            fun q hq => hargs q (list_mem_of_mem_drop hq))
                                        simp only [appList_append] at hRed
                                        rw [Pattern.fill_appList, hsplit]
                                        dsimp only [Pattern.fill]
                                        dsimp only [nextArgs] at hsub
                                        simp only [List.map_append] at hsub ⊢
                                        rw [← htake_eq, list_map_take] at hsub
                                        have hsub' : EvalTo env maxBytes
                                            (Spec.Term.appList (Spec.term rule.rhs)
                                              (((recArgs.map (Pattern.fill σ)).take r.getFirstIndexIdx ++
                                                List.map (Pattern.fill σ) fields) ++
                                                List.map (Pattern.fill σ) extraArgs))
                                            (.nat res) := by
                                          simpa [List.append_assoc] using hsub
                                        exact hRed.evalTo hsub'
                            | _ => simp [hsort] at hSym
                          | _ => simp at hSym
                    | _ => rw [hinfo] at hSym; simp at hSym
              · simp [hNotPrim] at hSym
      | _ => simp at hSym

def boolCtorName (b : Bool) : Name :=
  if b then ``Bool.true else ``Bool.false

/-! ## `WordKind` constructor chain assumptions and unwrapping -/

/--
Generates symbolic hole assumptions for an input of `WordKind` `k`:
`baseHole` represents the input term, `valHole` represents its inner `Nat` term,
and `baseHole + 1 .. baseHole + 4` hold intermediate wrapper/proof terms.
-/
def wordAssumptions (k : WordKind) (baseHole valHole : Nat) : List Assumption :=
  match k with
  | .fin =>
    [⟨.hole baseHole, .ctor ``Fin.mk [.hole valHole, .hole (baseHole + 1)]⟩]
  | .bitvec =>
    [⟨.hole baseHole, .ctor ``BitVec.ofFin [.hole (baseHole + 1)]⟩,
     ⟨.hole (baseHole + 1), .ctor ``Fin.mk [.hole valHole, .hole (baseHole + 2)]⟩]
  | .u8 | .u16 | .u32 | .u64 =>
    [⟨.hole baseHole, .ctor k.ctorName [.hole (baseHole + 1)]⟩,
     ⟨.hole (baseHole + 1), .ctor ``BitVec.ofFin [.hole (baseHole + 2)]⟩,
     ⟨.hole (baseHole + 2), .ctor ``Fin.mk [.hole valHole, .hole (baseHole + 3)]⟩]
  | .i8 | .i16 | .i32 | .i64 =>
    [⟨.hole baseHole, .ctor k.ctorName [.hole (baseHole + 1)]⟩,
     ⟨.hole (baseHole + 1), .ctor k.unsignedKind.ctorName [.hole (baseHole + 2)]⟩,
     ⟨.hole (baseHole + 2), .ctor ``BitVec.ofFin [.hole (baseHole + 3)]⟩,
     ⟨.hole (baseHole + 3), .ctor ``Fin.mk [.hole valHole, .hole (baseHole + 4)]⟩]

/-- Symbolically unwraps a `WordKind` result down to its inner `Nat` `Pattern`. -/
def symUnwrapWord (env : Decls) (minBytes : Nat) (assump : List Assumption) (whnfFuel : Nat)
    (k : WordKind) (p : Pattern) : Option Pattern :=
  match k with
  | .fin =>
    match symWhnf env minBytes assump whnfFuel p [] with
    | some (.ctor ``Fin.mk [pNat, _]) => some pNat
    | _ => none
  | .bitvec =>
    match symWhnf env minBytes assump whnfFuel p [] with
    | some (.ctor ``BitVec.ofFin [pFin]) =>
      match symWhnf env minBytes assump whnfFuel pFin [] with
      | some (.ctor ``Fin.mk [pNat, _]) => some pNat
      | _ => none
    | _ => none
  | .u8 | .u16 | .u32 | .u64 =>
    match symWhnf env minBytes assump whnfFuel p [] with
    | some (.ctor cname [pBv]) =>
      if cname == k.ctorName then
        match symWhnf env minBytes assump whnfFuel pBv [] with
        | some (.ctor ``BitVec.ofFin [pFin]) =>
          match symWhnf env minBytes assump whnfFuel pFin [] with
          | some (.ctor ``Fin.mk [pNat, _]) => some pNat
          | _ => none
        | _ => none
      else none
    | _ => none
  | .i8 | .i16 | .i32 | .i64 =>
    match symWhnf env minBytes assump whnfFuel p [] with
    | some (.ctor icname [pU]) =>
      if icname == k.ctorName then
        match symWhnf env minBytes assump whnfFuel pU [] with
        | some (.ctor ucname [pBv]) =>
          if ucname == k.unsignedKind.ctorName then
            match symWhnf env minBytes assump whnfFuel pBv [] with
            | some (.ctor ``BitVec.ofFin [pFin]) =>
              match symWhnf env minBytes assump whnfFuel pFin [] with
              | some (.ctor ``Fin.mk [pNat, _]) => some pNat
              | _ => none
            | _ => none
          else none
        | _ => none
      else none
    | _ => none

theorem symUnwrapWord_sound {env : Decls} {minBytes maxBytes : Nat}
    {σ : Nat → Spec.Term} {assump : List Assumption} {whnfFuel : Nat}
    {k : WordKind} {p pNat : Pattern} {n : Nat}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hBytes : minBytes ≤ maxBytes)
    (hp : p.closedAt 0 = true)
    (hUnw : symUnwrapWord env minBytes assump whnfFuel k p = some pNat)
    (hNat : EvalTo env maxBytes (pNat.fill σ) (.nat n)) :
    pNat.closedAt 0 = true ∧ WordSpec env maxBytes k n (p.fill σ) := by
  have hFinHelper : ∀ (q : Pattern), q.closedAt 0 = true →
      (match symWhnf env minBytes assump whnfFuel q [] with
       | some (.ctor ``Fin.mk [qNat, _]) => some qNat
       | _ => none) = some pNat →
      pNat.closedAt 0 = true ∧ FinSpec env maxBytes n (q.fill σ) := by
    intro q hq0 hm
    cases hw : symWhnf env minBytes assump whnfFuel q [] with
    | none => simp [hw] at hm
    | some sv =>
      rw [hw] at hm
      have hsv := symWhnf_sound hσ hAssump hBytes hq0 (fun _ h => by simp at h) hw
      cases sv with
      | ctor cname fs =>
        by_cases hc : cname = ``Fin.mk
        · subst hc
          match fs with
          | [qNat, qPf] =>
            simp only [Option.some.injEq] at hm; subst qNat
            have hqNat0 : pNat.closedAt 0 = true := hsv.1 pNat (by simp)
            have hqPf0 : qPf.closedAt 0 = true := hsv.1 qPf (by simp)
            exact ⟨hqNat0, Pattern.fill_closedAt hσ hq0, pNat.fill σ, qPf.fill σ,
              Pattern.fill_closedAt hσ hqNat0, Pattern.fill_closedAt hσ hqPf0, hNat, hsv.2⟩
          | [] | [_] | _ :: _ :: _ :: _ => simp at hm
        · have : False := by
            split at hm
            · simp [hc] at *
            · contradiction
          exact False.elim this
      | _ => simp at hm
  have hBvHelper : ∀ (q : Pattern), q.closedAt 0 = true →
      (match symWhnf env minBytes assump whnfFuel q [] with
       | some (.ctor ``BitVec.ofFin [pFin]) =>
         match symWhnf env minBytes assump whnfFuel pFin [] with
         | some (.ctor ``Fin.mk [qNat, _]) => some qNat
         | _ => none
       | _ => none) = some pNat →
      pNat.closedAt 0 = true ∧ BvSpec env maxBytes n (q.fill σ) := by
    intro q hq0 hm
    cases hw : symWhnf env minBytes assump whnfFuel q [] with
    | none => simp [hw] at hm
    | some sv =>
      rw [hw] at hm
      have hsv := symWhnf_sound hσ hAssump hBytes hq0 (fun _ h => by simp at h) hw
      cases sv with
      | ctor cname fs =>
        by_cases hc : cname = ``BitVec.ofFin
        · subst hc
          match fs with
          | [pFin] =>
            try dsimp only at hm
            have hpFin0 : pFin.closedAt 0 = true := hsv.1 pFin (by simp)
            obtain ⟨hpNat0, hFinSpec⟩ := hFinHelper pFin hpFin0 hm
            exact ⟨hpNat0, Pattern.fill_closedAt hσ hq0, pFin.fill σ, hFinSpec, hsv.2⟩
          | [] | _ :: _ :: _ => simp at hm
        · have : False := by
            split at hm
            · simp [hc] at *
            · contradiction
          exact False.elim this
      | _ => simp at hm
  have hUHelper : ∀ (uCtor : Name) (q : Pattern), q.closedAt 0 = true →
      (match symWhnf env minBytes assump whnfFuel q [] with
       | some (.ctor cname [pBv]) =>
         if cname == uCtor then
           match symWhnf env minBytes assump whnfFuel pBv [] with
           | some (.ctor ``BitVec.ofFin [pFin]) =>
             match symWhnf env minBytes assump whnfFuel pFin [] with
             | some (.ctor ``Fin.mk [qNat, _]) => some qNat
             | _ => none
           | _ => none
         else none
       | _ => none) = some pNat →
      pNat.closedAt 0 = true ∧ UWordSpec env maxBytes uCtor n (q.fill σ) := by
    intro uCtor q hq0 hm
    cases hw : symWhnf env minBytes assump whnfFuel q [] with
    | none => simp [hw] at hm
    | some sv =>
      rw [hw] at hm
      have hsv := symWhnf_sound hσ hAssump hBytes hq0 (fun _ h => by simp at h) hw
      cases sv with
      | ctor cname fs =>
        match fs with
        | [pBv] =>
          try dsimp only at hm
          split at hm <;> try contradiction
          next hceq =>
            have hcname : cname = uCtor := beq_iff_eq.mp hceq
            subst hcname
            have hpBv0 : pBv.closedAt 0 = true := hsv.1 pBv (by simp)
            obtain ⟨hpNat0, hBvSpec⟩ := hBvHelper pBv hpBv0 hm
            exact ⟨hpNat0, Pattern.fill_closedAt hσ hq0, pBv.fill σ, hBvSpec, hsv.2⟩
        | [] | _ :: _ :: _ => simp at hm
      | _ => simp at hm
  cases k with
  | fin => exact hFinHelper p hp hUnw
  | bitvec => exact hBvHelper p hp hUnw
  | u8 | u16 | u32 | u64 => exact hUHelper _ p hp hUnw
  | i8 | i16 | i32 | i64 =>
    unfold symUnwrapWord at hUnw
    cases hw : symWhnf env minBytes assump whnfFuel p [] with
    | none => simp [hw] at hUnw
    | some sv =>
      rw [hw] at hUnw
      have hsv := symWhnf_sound hσ hAssump hBytes hp (fun _ h => by simp at h) hw
      cases sv with
      | ctor icname fs =>
        match fs with
        | [pU] =>
          try dsimp only at hUnw
          split at hUnw <;> try contradiction
          next hiceq =>
            have hic : icname = _ := beq_iff_eq.mp hiceq
            subst hic
            have hpU0 : pU.closedAt 0 = true := hsv.1 pU (by simp)
            obtain ⟨hpNat0, hUSpec⟩ := hUHelper _ pU hpU0 hUnw
            exact ⟨hpNat0, Pattern.fill_closedAt hσ hp, pU.fill σ, hUSpec, hsv.2⟩
        | [] | _ :: _ :: _ => simp at hUnw
      | _ => simp at hUnw

theorem exists_wordSlot {env : Decls} {maxBytes : Nat} {k : WordKind} {n : Nat} {t : Spec.Term}
    (baseHole valHole : Nat) (hDisj : valHole < baseHole)
    (h : WordSpec env maxBytes k n t) :
    ∃ (slot : Nat → Spec.Term),
      (∀ i, Spec.Term.Closed (slot i)) ∧
      slot baseHole = t ∧
      EvalTo env maxBytes (slot valHole) (.nat n) ∧
      ∀ (σ : Nat → Spec.Term),
        σ valHole = slot valHole →
        (∀ j, j < 5 → σ (baseHole + j) = slot (baseHole + j)) →
        AssumptionsHold env maxBytes σ (wordAssumptions k baseHole valHole) := by
  have hClosedFlds : ∀ (a b : Nat), ∀ q ∈ [Pattern.hole a, Pattern.hole b], q.closedAt 0 = true := by
    intro a b q hq; rcases List.mem_cons.mp hq with rfl | hq2
    · rfl
    · simp at hq2; subst hq2; rfl
  have hClosed1 : ∀ (a : Nat), ∀ q ∈ [Pattern.hole a], q.closedAt 0 = true := by
    intro a q hq; simp at hq; subst hq; rfl
  cases k with
  | fin =>
    obtain ⟨ht, tNat, tPf, hcNat, hcPf, heNat, he⟩ := h
    let slot : Nat → Spec.Term := fun i =>
      if i == valHole then tNat
      else if i == baseHole then t
      else if i == baseHole + 1 then tPf
      else .stuck
    refine ⟨slot, fun i => ?_, ?_, ?_, fun σ hv hb a ha => ?_⟩
    · dsimp [slot]
      split; · exact hcNat
      split; · exact ht
      split; · exact hcPf
      trivial
    · simp [slot, show baseHole ≠ valHole by omega]
    · simp [slot, heNat]
    · simp [wordAssumptions] at ha; subst ha
      have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
      have h1 := hb 1 (by omega)
      have hs0 : slot baseHole = t := by simp [slot, show baseHole ≠ valHole by omega]
      have hs1 : slot (baseHole + 1) = tPf := by simp [slot, show baseHole + 1 ≠ valHole by omega]
      have hsv : slot valHole = tNat := by simp [slot]
      exact ⟨hClosedFlds _ _, by simpa [Pattern.fill, hv, h0, h1, hs0, hs1, hsv] using he⟩
  | bitvec =>
    obtain ⟨ht, tFin, ⟨htFin, tNat, tPf, hcNat, hcPf, heNat, heFin⟩, heBv⟩ := h
    let slot : Nat → Spec.Term := fun i =>
      if i == valHole then tNat
      else if i == baseHole then t
      else if i == baseHole + 1 then tFin
      else if i == baseHole + 2 then tPf
      else .stuck
    refine ⟨slot, fun i => ?_, ?_, ?_, fun σ hv hb a ha => ?_⟩
    · dsimp [slot]
      split; · exact hcNat
      split; · exact ht
      split; · exact htFin
      split; · exact hcPf
      trivial
    · simp [slot, show baseHole ≠ valHole by omega]
    · simp [slot, heNat]
    · have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
      have h1 := hb 1 (by omega)
      have h2 := hb 2 (by omega)
      have hs0 : slot baseHole = t := by simp [slot, show baseHole ≠ valHole by omega]
      have hs1 : slot (baseHole + 1) = tFin := by simp [slot, show baseHole + 1 ≠ valHole by omega]
      have hs2 : slot (baseHole + 2) = tPf := by simp [slot, show baseHole + 2 ≠ valHole by omega]
      have hsv : slot valHole = tNat := by simp [slot]
      simp [wordAssumptions] at ha
      rcases ha with rfl | rfl
      · exact ⟨hClosed1 _, by simpa [Pattern.fill, h0, h1, hs0, hs1] using heBv⟩
      · exact ⟨hClosedFlds _ _, by simpa [Pattern.fill, hv, h1, h2, hs1, hs2, hsv] using heFin⟩
  | u8 | u16 | u32 | u64 =>
    obtain ⟨ht, tBv, ⟨htBv, tFin, ⟨htFin, tNat, tPf, hcNat, hcPf, heNat, heFin⟩, heBv⟩, heU⟩ := h
    let slot : Nat → Spec.Term := fun i =>
      if i == valHole then tNat
      else if i == baseHole then t
      else if i == baseHole + 1 then tBv
      else if i == baseHole + 2 then tFin
      else if i == baseHole + 3 then tPf
      else .stuck
    refine ⟨slot, fun i => ?_, ?_, ?_, fun σ hv hb a ha => ?_⟩
    · dsimp [slot]
      split; · exact hcNat
      split; · exact ht
      split; · exact htBv
      split; · exact htFin
      split; · exact hcPf
      trivial
    · simp [slot, show baseHole ≠ valHole by omega]
    · simp [slot, heNat]
    · have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
      have h1 := hb 1 (by omega)
      have h2 := hb 2 (by omega)
      have h3 := hb 3 (by omega)
      have hs0 : slot baseHole = t := by simp [slot, show baseHole ≠ valHole by omega]
      have hs1 : slot (baseHole + 1) = tBv := by simp [slot, show baseHole + 1 ≠ valHole by omega]
      have hs2 : slot (baseHole + 2) = tFin := by simp [slot, show baseHole + 2 ≠ valHole by omega]
      have hs3 : slot (baseHole + 3) = tPf := by simp [slot, show baseHole + 3 ≠ valHole by omega]
      have hsv : slot valHole = tNat := by simp [slot]
      simp [wordAssumptions] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨hClosed1 _, by simpa [Pattern.fill, h0, h1, hs0, hs1, WordKind.ctorName] using heU⟩
      · exact ⟨hClosed1 _, by simpa [Pattern.fill, h1, h2, hs1, hs2] using heBv⟩
      · exact ⟨hClosedFlds _ _, by simpa [Pattern.fill, hv, h2, h3, hs2, hs3, hsv] using heFin⟩
  | i8 | i16 | i32 | i64 =>
    obtain ⟨ht, tU, ⟨htU, tBv, ⟨htBv, tFin, ⟨htFin, tNat, tPf, hcNat, hcPf, heNat, heFin⟩, heBv⟩, heU⟩, heI⟩ := h
    let slot : Nat → Spec.Term := fun i =>
      if i == valHole then tNat
      else if i == baseHole then t
      else if i == baseHole + 1 then tU
      else if i == baseHole + 2 then tBv
      else if i == baseHole + 3 then tFin
      else if i == baseHole + 4 then tPf
      else .stuck
    refine ⟨slot, fun i => ?_, ?_, ?_, fun σ hv hb a ha => ?_⟩
    · dsimp [slot]
      split; · exact hcNat
      split; · exact ht
      split; · exact htU
      split; · exact htBv
      split; · exact htFin
      split; · exact hcPf
      trivial
    · simp [slot, show baseHole ≠ valHole by omega]
    · simp [slot, heNat]
    · have h0 := hb 0 (by omega); simp only [Nat.add_zero] at h0
      have h1 := hb 1 (by omega)
      have h2 := hb 2 (by omega)
      have h3 := hb 3 (by omega)
      have h4 := hb 4 (by omega)
      have hs0 : slot baseHole = t := by simp [slot, show baseHole ≠ valHole by omega]
      have hs1 : slot (baseHole + 1) = tU := by simp [slot, show baseHole + 1 ≠ valHole by omega]
      have hs2 : slot (baseHole + 2) = tBv := by simp [slot, show baseHole + 2 ≠ valHole by omega]
      have hs3 : slot (baseHole + 3) = tFin := by simp [slot, show baseHole + 3 ≠ valHole by omega]
      have hs4 : slot (baseHole + 4) = tPf := by simp [slot, show baseHole + 4 ≠ valHole by omega]
      have hsv : slot valHole = tNat := by simp [slot]
      simp [wordAssumptions] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨hClosed1 _, by simpa [Pattern.fill, h0, h1, hs0, hs1, WordKind.ctorName] using heI⟩
      · exact ⟨hClosed1 _, by simpa [Pattern.fill, h1, h2, hs1, hs2, WordKind.unsignedKind, WordKind.ctorName] using heU⟩
      · exact ⟨hClosed1 _, by simpa [Pattern.fill, h2, h3, hs2, hs3] using heBv⟩
      · exact ⟨hClosedFlds _ _, by simpa [Pattern.fill, hv, h3, h4, hs3, hs4, hsv] using heFin⟩

end

end Lean.Kernel.VM.Symbolic
