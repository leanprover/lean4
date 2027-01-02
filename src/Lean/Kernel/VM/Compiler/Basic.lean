/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.ValRep

/-!
# Shared VM compiler types, lexical bindings, and syntactic helpers

Defines the core types and invariants shared across the VM compiler modules:
1. `CacheState` for threading `Cache` updates with conditional `Cache.Valid` proofs.
2. `BindKind`, `LexRel`, `SpineArg`, `ArgRel`, `ArgsRel`, `CompiledOk`, and `SpineOk`
   connecting open `Expr`s and compile-time beta-inlined arguments to `Spec.read`.
3. `ArgMode` and syntactic occurrence/lambda analysis helpers (`resolveArg`, `bvarCount`,
   `bvarUnderLam`, `exprSize`, `countHeadLams`, `stripHeadLams`).
-/

namespace Lean.Kernel.VM

@[expose] public section

/-! ## `CacheState` and `Spec.primitive?` classification -/

structure CacheState (env : Decls) (maxBytes : Nat) (cRoot : Cache) where
  cache : Cache
  valid : Cache.Valid env maxBytes cRoot → Cache.Valid env maxBytes cache

structure UnknownUpdateRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache) where
  cs  : CacheState env maxBytes cRoot
  ext : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache

namespace CacheState

def init (env : Decls) (maxBytes : Nat) (c : Cache) : CacheState env maxBytes c :=
  ⟨c, id⟩

def addUnknown {env : Decls} {maxBytes : Nat} {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (n : Name) :
    UnknownUpdateRes env maxBytes cRoot cs.cache :=
  { cs := ⟨cs.cache.addUnknown n, fun hRoot => Cache.valid_addUnknown (cs.valid hRoot) n⟩
    ext := fun _ => CacheExt.addUnknown cs.cache n }

end CacheState

def isPrimitiveConst (n : Name) (ulen : Nat) : Bool :=
  match n, ulen with
  | ``Nat.zero, 0 | ``Nat.succ, 0
  | ``Nat.beq, 0 | ``Nat.ble, 0
  | ``Nat.add, 0 | ``Nat.sub, 0 | ``Nat.mul, 0 | ``Nat.div, 0 | ``Nat.mod, 0 | ``Nat.gcd, 0
  | ``Nat.land, 0 | ``Nat.lor, 0 | ``Nat.xor, 0 | ``Nat.pow, 0
  | ``Nat.shiftLeft, 0 | ``Nat.shiftRight, 0
  | ``Eq.rec, 2
  | ``ByteArray.size, 0 | ``ByteArray.getAsNat!, 0 => true
  | _, _ => false

theorem not_primitive? {env : Decls} {maxBytes : Nat} {n : Name} {ulen : Nat}
    (h : isPrimitiveConst n ulen = false) :
    ∀ fuel, Spec.primitive? env maxBytes fuel n ulen = none := by
  intro fuel
  unfold isPrimitiveConst at h
  unfold Spec.primitive?
  split at h <;> simp_all

theorem appList_append (fn : Spec.Term) (xs ys : List Spec.Term) :
    Spec.Term.appList (Spec.Term.appList fn xs) ys = Spec.Term.appList fn (xs ++ ys) := by
  induction xs generalizing fn with
  | nil => rfl
  | cons x xs ih => exact ih (.app fn x)

theorem list_take_append_drop : ∀ (n : Nat) (xs : List α), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (x :: ·) (list_take_append_drop n xs)

theorem list_length_take : ∀ (n : Nat) (xs : List α), (xs.take n).length = min n xs.length
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | n + 1, _ :: xs => by
    simp only [List.take_succ_cons, List.length_cons, list_length_take n xs]
    omega

theorem list_length_drop : ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | n + 1, _ :: xs => by
    simp only [List.drop_succ_cons, List.length_cons, list_length_drop n xs]
    omega

theorem list_getElem?_drop {α : Type u} :
    ∀ (n : Nat) (xs : List α) (i : Nat), (xs.drop n)[i]? = xs[n + i]?
  | 0, _, _ => by simp [Nat.zero_add]
  | _ + 1, [], _ => by simp
  | n + 1, _ :: xs, i => by
    rw [List.drop_succ_cons, list_getElem?_drop n xs i, Nat.succ_add]
    rfl

theorem list_getElem_drop {α : Type u} (n : Nat) (xs : List α) (i : Nat)
    (h1 : i < (xs.drop n).length) (h2 : n + i < xs.length) :
    (xs.drop n)[i]'h1 = xs[n + i]'h2 := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem h1, ← List.getElem?_eq_getElem h2]
  exact list_getElem?_drop n xs i

/-! ## Lexical bindings and `Spec.read` relation -/

inductive BindKind where
  | slot (idx : Nat)
  | erased
  | stuck (reason : Name)
  | inline (e : Expr) (lex : List BindKind)

def termAt : List Spec.Term → Nat → Spec.Term
  | [], _ => .stuck
  | t :: _, 0 => t
  | _ :: ts, j + 1 => termAt ts j

theorem termAt_nil : termAt [] = fun _ => Spec.Term.stuck := by
  funext _; rfl

def readTerms (e : Expr) (bterms : List Spec.Term) : Spec.Term :=
  Spec.read e 0 (termAt bterms)

theorem readTerms_nil (e : Expr) : readTerms e [] = Spec.term e := by
  simp [readTerms, Spec.term, termAt_nil]

theorem readTerms_bvar (i : Nat) (bterms : List Spec.Term) :
    readTerms (.bvar i) bterms = termAt bterms i := by
  simp [readTerms, Spec.read]

mutual
inductive BindRel (termEnv : List Spec.Term) : BindKind → Spec.Term → Prop where
  | slot {idx : Nat} {t : Spec.Term} (h : idx < termEnv.length) (heq : t = termEnv[idx]'h) :
      BindRel termEnv (.slot idx) t
  | erased {t : Spec.Term} :
      BindRel termEnv .erased t
  | stuck {r : Name} {t : Spec.Term} :
      BindRel termEnv (.stuck r) t
  | inline {e : Expr} {savedLex : List BindKind} {savedTerms : List Spec.Term} {t : Spec.Term}
      (hsaved : LexRel termEnv savedLex savedTerms) (heq : t = readTerms e savedTerms) :
      BindRel termEnv (.inline e savedLex) t

inductive LexRel (termEnv : List Spec.Term) : List BindKind → List Spec.Term → Prop where
  | nil : LexRel termEnv [] []
  | cons {k : BindKind} {t : Spec.Term} {ks : List BindKind} {ts : List Spec.Term} :
      Spec.Term.Closed t →
      BindRel termEnv k t →
      LexRel termEnv ks ts →
      LexRel termEnv (k :: ks) (t :: ts)
end

theorem LexRel.closed_termAt {termEnv : List Spec.Term} {lex : List BindKind}
    {bterms : List Spec.Term} :
    LexRel termEnv lex bterms → ∀ j, Spec.Term.Closed (termAt bterms j)
  | .nil, _ => trivial
  | .cons ht _ _, 0 => ht
  | .cons _ _ htl, m + 1 => htl.closed_termAt m

theorem readTerms_closed (e : Expr) {termEnv : List Spec.Term}
    {lex : List BindKind} {bterms : List Spec.Term}
    (h : LexRel termEnv lex bterms) :
    Spec.Term.Closed (readTerms e bterms) :=
  ValRep.read_closedAt e 0 (termAt bterms) h.closed_termAt

theorem read_depth1_closed (e : Expr) {termEnv : List Spec.Term}
    {lex : List BindKind} {bterms : List Spec.Term}
    (h : LexRel termEnv lex bterms) :
    Spec.Term.ClosedAt 1 (Spec.read e 1 (termAt bterms)) :=
  ValRep.read_closedAt e 1 (termAt bterms) h.closed_termAt

theorem subst_readTerms (e : Expr) {termEnv : List Spec.Term}
    {lex : List BindKind} {bterms : List Spec.Term}
    (h : LexRel termEnv lex bterms) (x : Spec.Term) :
    Spec.subst (Spec.read e 1 (termAt bterms)) x 0 = readTerms e (x :: bterms) := by
  rw [ValRep.subst_read e 0 (termAt bterms) x h.closed_termAt]
  unfold readTerms
  congr 1
  funext j
  cases j with
  | zero => rfl
  | succ _ => rfl

mutual
theorem BindRel.mono_env {termEnv : List Spec.Term} (extra : List Spec.Term)
    {k : BindKind} {t : Spec.Term} :
    BindRel termEnv k t → BindRel (termEnv ++ extra) k t
  | .slot (idx := idx) hlt heq =>
    have hlt' : idx < (termEnv ++ extra).length := by simp; omega
    have happ : (termEnv ++ extra)[idx]'hlt' = termEnv[idx]'hlt :=
      List.getElem_append_left hlt
    BindRel.slot hlt' (heq.trans happ.symm)
  | .erased => BindRel.erased
  | .stuck => BindRel.stuck
  | .inline hsaved heq => BindRel.inline (LexRel.mono_env extra hsaved) heq

theorem LexRel.mono_env {termEnv : List Spec.Term} (extra : List Spec.Term)
    {lex : List BindKind} {bterms : List Spec.Term} :
    LexRel termEnv lex bterms → LexRel (termEnv ++ extra) lex bterms
  | .nil => LexRel.nil
  | .cons ht hb htl =>
    LexRel.cons ht (BindRel.mono_env extra hb) (LexRel.mono_env extra htl)
end

theorem LexRel.lookup {termEnv : List Spec.Term} {lex : List BindKind}
    {bterms : List Spec.Term} :
    LexRel termEnv lex bterms →
    ∀ {i : Nat} {k : BindKind}, lex[i]? = some k →
      Spec.Term.Closed (termAt bterms i) ∧ BindRel termEnv k (termAt bterms i)
  | .nil, _, _, hget => by simp at hget
  | .cons ht hb _, 0, _, hget => by
    simp at hget; subst hget; exact ⟨ht, hb⟩
  | .cons _ _ htl, _ + 1, _, hget => htl.lookup hget

/-! ## Spine arguments (`Expr × List BindKind`) and synthesized slot arguments -/

abbrev SpineArg := Expr × List BindKind

def ArgRel (termEnv : List Spec.Term) (arg : SpineArg) (t : Spec.Term) : Prop :=
  ∃ bterms, LexRel termEnv arg.2 bterms ∧ t = readTerms arg.1 bterms

theorem ArgRel.closed {termEnv : List Spec.Term} {arg : SpineArg} {t : Spec.Term}
    (h : ArgRel termEnv arg t) : Spec.Term.Closed t := by
  obtain ⟨bterms, hrel, rfl⟩ := h
  exact readTerms_closed arg.1 hrel

theorem ArgRel.mono_env {termEnv : List Spec.Term} (extra : List Spec.Term)
    {arg : SpineArg} {t : Spec.Term} (h : ArgRel termEnv arg t) :
    ArgRel (termEnv ++ extra) arg t := by
  obtain ⟨bterms, hrel, heq⟩ := h
  exact ⟨bterms, hrel.mono_env extra, heq⟩

inductive ArgsRel (termEnv : List Spec.Term) : List SpineArg → List Spec.Term → Prop where
  | nil : ArgsRel termEnv [] []
  | cons {a : SpineArg} {t : Spec.Term} {as : List SpineArg} {ts : List Spec.Term} :
      ArgRel termEnv a t →
      ArgsRel termEnv as ts →
      ArgsRel termEnv (a :: as) (t :: ts)

namespace ArgsRel

theorem length_eq {termEnv : List Spec.Term} {as : List SpineArg} {ts : List Spec.Term}
    (h : ArgsRel termEnv as ts) : as.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem closed {termEnv : List Spec.Term} {as : List SpineArg} {ts : List Spec.Term}
    (h : ArgsRel termEnv as ts) : ∀ x ∈ ts, Spec.Term.Closed x := by
  induction h with
  | nil => intro x hx; simp at hx
  | cons ha _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact ha.closed
    · exact ih x htl

theorem mono_env {termEnv : List Spec.Term} (extra : List Spec.Term)
    {as : List SpineArg} {ts : List Spec.Term} (h : ArgsRel termEnv as ts) :
    ArgsRel (termEnv ++ extra) as ts := by
  induction h with
  | nil => exact nil
  | cons ha _ ih => exact cons (ha.mono_env extra) ih

theorem append {termEnv : List Spec.Term}
    {as₁ as₂ : List SpineArg} {ts₁ ts₂ : List Spec.Term}
    (h₁ : ArgsRel termEnv as₁ ts₁) (h₂ : ArgsRel termEnv as₂ ts₂) :
    ArgsRel termEnv (as₁ ++ as₂) (ts₁ ++ ts₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact cons ha ih

theorem take {termEnv : List Spec.Term} (n : Nat)
    {as : List SpineArg} {ts : List Spec.Term} (h : ArgsRel termEnv as ts) :
    ArgsRel termEnv (as.take n) (ts.take n) := by
  induction h generalizing n with
  | nil => simp; exact nil
  | cons ha _ ih =>
    cases n with
    | zero => exact nil
    | succ m => exact cons ha (ih m)

theorem drop {termEnv : List Spec.Term} (n : Nat)
    {as : List SpineArg} {ts : List Spec.Term} (h : ArgsRel termEnv as ts) :
    ArgsRel termEnv (as.drop n) (ts.drop n) := by
  induction h generalizing n with
  | nil => simp; exact nil
  | cons ha htl ih =>
    cases n with
    | zero => exact cons ha htl
    | succ m => exact ih m

theorem getElem_rel {termEnv : List Spec.Term}
    {as : List SpineArg} {ts : List Spec.Term} (h : ArgsRel termEnv as ts) :
    ∀ (i : Nat) (ha : i < as.length) (ht : i < ts.length),
      ArgRel termEnv as[i] ts[i] := by
  induction h with
  | nil => intro i ha; simp at ha
  | cons ha _ ih =>
    intro i hia hit
    cases i with
    | zero => exact ha
    | succ m => exact ih m (by simp at hia; omega) (by simp at hit; omega)

end ArgsRel

def slotArgs (baseSlot : Nat) : Nat → List SpineArg
  | 0 => []
  | m + 1 => (.bvar 0, [.slot baseSlot]) :: slotArgs (baseSlot + 1) m

theorem slotArgs_length (baseSlot m : Nat) : (slotArgs baseSlot m).length = m := by
  induction m generalizing baseSlot with
  | zero => rfl
  | succ m ih => simp [slotArgs, ih]

theorem slotArgs_take (base m n : Nat) (hle : m ≤ n) :
    (slotArgs base n).take m = slotArgs base m := by
  induction m generalizing base n with
  | zero => simp [slotArgs]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => simp [slotArgs, ih (base + 1) n (by omega)]

theorem slotArgs_rel {termEnv : List Spec.Term} (baseSlot : Nat) (ts : List Spec.Term)
    (hclosed : ∀ x ∈ ts, Spec.Term.Closed x)
    (hbound : baseSlot + ts.length ≤ termEnv.length)
    (hvals : ∀ (k : Nat) (hk : k < ts.length),
      termEnv[baseSlot + k]'(by omega) = ts[k]) :
    ArgsRel termEnv (slotArgs baseSlot ts.length) ts := by
  induction ts generalizing baseSlot with
  | nil => exact ArgsRel.nil
  | cons t rest ih =>
    have hlt0 : baseSlot < termEnv.length := by simp at hbound; omega
    have hval0 : termEnv[baseSlot]'hlt0 = t := by
      have hv0 := hvals 0 (Nat.zero_lt_succ rest.length)
      simpa using hv0
    have ht_closed : Spec.Term.Closed t := hclosed t List.mem_cons_self
    have hb0 : BindRel termEnv (.slot baseSlot) t := BindRel.slot hlt0 hval0.symm
    have harg0 : ArgRel termEnv (.bvar 0, [.slot baseSlot]) t :=
      ⟨[t], LexRel.cons ht_closed hb0 LexRel.nil, by simp [readTerms_bvar, termAt]⟩
    have hrest := ih (baseSlot + 1)
      (fun x hx => hclosed x (List.mem_cons_of_mem t hx))
      (by simp at hbound ⊢; omega)
      (fun k hk => by
        have hk' : k + 1 < (t :: rest).length := by simp; omega
        have hv := hvals (k + 1) hk'
        have hadd : baseSlot + 1 + k = baseSlot + (k + 1) := by omega
        simpa [hadd] using hv)
    exact ArgsRel.cons harg0 hrest

/-! ## Intrinsic compiler specifications -/

def CompiledOk (env : Decls) (maxBytes : Nat) (cache : Cache)
    (code : Code) (numSlots : Nat) (lex : List BindKind) (e : Expr) : Prop :=
  ∀ (termEnv bterms : List Spec.Term),
    termEnv.length = numSlots →
    LexRel termEnv lex bterms →
    CodeValid env maxBytes cache code termEnv (readTerms e bterms)

def SpineOk (env : Decls) (maxBytes : Nat) (cache : Cache)
    (code : Code) (numSlots : Nat)
    (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) : Prop :=
  ∀ (termEnv fnTerms argTerms : List Spec.Term),
    termEnv.length = numSlots →
    LexRel termEnv fnLex fnTerms →
    ArgsRel termEnv args argTerms →
    CodeValid env maxBytes cache code termEnv
      (Spec.Term.appList (readTerms fn fnTerms) argTerms)

/-! ## Syntactic argument modes and occurrence helpers -/

inductive ArgMode where
  | normal
  | erased
  | delayNonLam
  deriving DecidableEq

def resolveArg : Nat → SpineArg → SpineArg
  | 0, a => a
  | fuel + 1, (.mdata _ e, lex) => resolveArg fuel (e, lex)
  | fuel + 1, (.bvar i, lex) =>
    match lex[i]? with
    | some (.inline e' savedLex) => resolveArg fuel (e', savedLex)
    | _ => (.bvar i, lex)
  | _, a => a

def isCheapArg (arg : SpineArg) : Bool :=
  match (resolveArg 8 arg).1 with
  | .lam .. | .bvar _ | .lit _ | .sort _ | .forallE .. => true
  | .const _ _ => true
  | _ => false

def isLamOrSlotArg (arg : SpineArg) : Bool :=
  let r := resolveArg 8 arg
  match r.1 with
  | .lam .. => true
  | .bvar i =>
    match r.2[i]? with
    | some (.slot _) | some .erased => true
    | _ => false
  | _ => false

def bvarCount : Expr → Nat → Nat
  | .bvar i, d => if i == d then 1 else 0
  | .app f a, d => bvarCount f d + bvarCount a d
  | .lam _ _ b _, d => bvarCount b (d + 1)
  | .forallE _ dom b _, d => bvarCount dom d + bvarCount b (d + 1)
  | .letE _ _ v b _, d => bvarCount v d + bvarCount b (d + 1)
  | .proj _ _ s, d => bvarCount s d
  | .mdata _ b, d => bvarCount b d
  | _, _ => 0

def bvarUnderLam : Expr → Nat → Bool
  | .bvar _, _ => false
  | .app f a, d => bvarUnderLam f d || bvarUnderLam a d
  | .lam _ _ b _, d => b.hasLooseBVar (d + 1)
  | .forallE _ dom b _, d => bvarUnderLam dom d || b.hasLooseBVar (d + 1)
  | .letE _ _ v b _, d => bvarUnderLam v d || bvarUnderLam b (d + 1)
  | .proj _ _ s, d => bvarUnderLam s d
  | .mdata _ b, d => bvarUnderLam b d
  | _, _ => false

def exprSize : Expr → Nat
  | .app f a => 1 + exprSize f + exprSize a
  | .lam _ _ b _ => 1 + exprSize b
  | .forallE _ dom b _ => 1 + exprSize dom + exprSize b
  | .letE _ _ v b _ => 1 + exprSize v + exprSize b
  | .proj _ _ s => 1 + exprSize s
  | .mdata _ b => exprSize b
  | _ => 1

def countHeadLams : Expr → Nat
  | .lam _ _ b _ => 1 + countHeadLams b
  | .mdata _ b => countHeadLams b
  | _ => 0

def stripHeadLams : Nat → Expr → Option Expr
  | 0, e => some e
  | n + 1, .lam _ _ b _ => stripHeadLams n b
  | n + 1, .mdata _ b => stripHeadLams (n + 1) b
  | _, _ => none

end

end Lean.Kernel.VM
