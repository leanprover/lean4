/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Soundness.Recursor
import all Soundness.Recursor
import all Soundness.Basic
import all Lean.Kernel.VM.Spec
import all Lean.Declaration
import all Init.Prelude

namespace Soundness

open Lean.Kernel.VM Lean.Semantics Lean.Semantics.SetTheory
open Lean (Name)
universe u

variable {V : Type u} [SetTheory V] {M : Interpretation V} {s : Scope} {env : Decls}
  {ev : Spec.Eval} {args : Args V} {v : Spec.Value} {n : Name} {us : List Nat}
  {limit fuel : Nat} {C : ConstantInfo → Prop}

/-! Environment lookup, definition unfolding, structure η, quotients and equality. -/

public def Ordinary (env : Decls) (n : Name) (k : Nat) : Prop :=
  ∀ limit fuel, Spec.primitive? env limit fuel n k = none

/-- The body used by the evaluator is the body of a declaration in the model. -/
@[expose] public def Definition (s : Scope) (M : Interpretation V) (C : ConstantInfo → Prop)
    (n : Name) (us : List Nat) (d : Lean.DefinitionVal) : Prop :=
  ∃ ty body, translate d.type = some ty ∧ translate d.value = some body ∧
    C (.defnInfo ⟨n, d.levelParams, ty⟩ body) ∧ Valid s M (Level.assign d.levelParams us) [] body

public def ProofCtor (env : Decls) (d : Lean.TheoremVal) (k : Nat) (c : Lean.ConstructorVal) : Prop :=
  Spec.proofConstructor? env d.type k = some c

/-- A theorem of structure type is a constructor application. Its fields
are unavailable to the evaluator, so it substitutes stuck terms. -/
public def Eta (env : Decls) (M : Interpretation V) (n : Name) (us : List Nat)
    (d : Lean.TheoremVal) : Prop :=
  ∀ (xs : List V) c, ProofCtor env d xs.length c →
    SpineOk (M n us) xs → appList (M n us) xs ≠ pt →
    ∃ fs, fs.length = c.numFields ∧ Constructed env M c.name fs (appList (M n us) xs)

@[expose] public def LiftLaw (M : Interpretation V) (us : List Nat) : Prop :=
  ∀ A r B f h q a : V, SpineOk (M ``Quot.lift us) [A,r,B,f,h,q] →
    appList (M ``Quot.lift us) [A,r,B,f,h,q] ≠ pt →
    (QuotientOf M q a ∨ q = pt ∧ a = pt) →
    AppliesTo f a ∧ appList (M ``Quot.lift us) [A,r,B,f,h,q] = app f a

public inductive QuotEntry (M : Interpretation V) (us : List Nat) : Name → Lean.QuotKind → Prop where
  | ctor : us.length = 1 → QuotEntry M us ``Quot.mk .ctor
  | lift : LiftLaw M us → QuotEntry M us ``Quot.lift .lift
  | type {n : Name} : QuotEntry M us n .type
  | ind {n : Name} : QuotEntry M us n .ind

public inductive Stored (s : Scope) (env : Decls) (M : Interpretation V)
    (C : ConstantInfo → Prop) (n : Name) (us : List Nat) : Option Lean.ConstantInfo → Prop where
  | missing : Stored s env M C n us none
  | axiomInfo {a} : Stored s env M C n us (some (.axiomInfo a))
  | opaqueInfo {o} : Stored s env M C n us (some (.opaqueInfo o))
  | inductInfo {i} : Stored s env M C n us (some (.inductInfo i))
  | thmInfo {t} : Eta env M n us t → Stored s env M C n us (some (.thmInfo t))
  | defnInfo {d} : Definition s M C n us d → Stored s env M C n us (some (.defnInfo d))
  | ctorInfo {c : Lean.ConstructorVal} : Layout env n us.length c.numParams c.numFields →
      Stored s env M C n us (some (.ctorInfo c))
  | recInfo {r} : Recursor s env M n us r → Stored s env M C n us (some (.recInfo r))
  | quotInfo {q : Lean.QuotVal} : QuotEntry M us n q.kind → Stored s env M C n us (some (.quotInfo q))

theorem delta {d} (m : IsModel V M C) (hd : Definition s M C n us d)
    (hu : d.levelParams.length = us.length)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M n us) (args.map Prod.snd)) (hn : appList (M n us) (args.map Prod.snd) ≠ pt)
    (h : ev (Spec.term d.value) (args.map Prod.fst) = some v) :
    Form s env M v (appList (M n us) (args.map Prod.snd)) := by
  obtain ⟨ty, e, _, ht, hc, hv⟩ := hd
  have he : M n us = denote M (Level.assign d.levelParams us) [] e := (m _ hc us hu.symm).2
  rw [he] at hs hn ⊢
  exact ih (read ht hv) args ha hs hn h

theorem stuck (xs : List V) :
    ∃ fs : Args V, fs.map Prod.fst = List.replicate xs.length .stuck ∧
      Related s M fs ∧ fs.map Prod.snd = xs := by
  induction xs with
  | nil => exact ⟨[], rfl, .nil, rfl⟩
  | cons x xs ih =>
    obtain ⟨fs, hts, hf, he⟩ := ih
    exact ⟨(.stuck,x)::fs, by simp [hts, List.replicate_succ], hf.cons .stuck, by simp [he]⟩

def quotient (ev : Spec.Eval) (kind : Lean.QuotKind) (ts : List Spec.Term) : Option Spec.Value :=
  match kind, ts with
  | .ctor, [_, _, x] => some (.quot x)
  | .lift, _ :: _ :: _ :: f :: _ :: major :: extra => do
    let .quot x ← ev major [] | none
    ev f (x :: extra)
  | _, _ => none

theorem quotient_result {kind} (q : QuotEntry M us n kind)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M n us) (args.map Prod.snd)) (hn : appList (M n us) (args.map Prod.snd) ≠ pt)
    (h : quotient ev kind (args.map Prod.fst) = some v) :
    Form s env M v (appList (M n us) (args.map Prod.snd)) := by
  cases q with
  | type | ind => contradiction
  | ctor hu =>
    match args with
    | [a, r, x] =>
      cases h
      exact .quot (ha x (by simp)) ⟨hn, us, a.2, r.2, hu, hs, rfl⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => contradiction
  | lift law =>
    match args with
    | a :: r :: b :: f :: p :: m :: extra =>
      cases hm : ev m.1 [] with
      | none => simp [quotient, hm] at h
      | some z =>
        cases z <;> simp [quotient, hm] at h
        case quot t =>
          have hex : ∃ y, Rep s M [] t y ∧ (QuotientOf M m.2 y ∨ m.2 = pt ∧ y = pt) := by
            by_cases hx : m.2 = pt
            · exact ⟨pt, .proof, .inr ⟨hx, rfl⟩⟩
            have hv : Form s env M (.quot t) m.2 :=
              ih (ha m (by simp)) [] .nil trivial hx hm
            cases hv with
            | quot ht hq => exact ⟨_, ht, .inl hq⟩
          obtain ⟨y, ht, hq⟩ := hex
          let pre := [a,r,b,f,p,m]
          change SpineOk _ ((pre ++ extra).map Prod.snd) at hs
          change appList _ ((pre ++ extra).map Prod.snd) ≠ pt at hn
          rw [List.map_append, spine_append] at hs
          rw [List.map_append, appList_append] at hn
          obtain ⟨hy, eq⟩ := law a.2 r.2 b.2 f.2 p.2 m.2 y hs.1 (not_point hn) hq
          change appList _ (pre.map Prod.snd) = app f.2 y at eq
          have hz := hs.2
          rw [eq] at hz hn
          change Form _ _ _ _ (appList _ ((pre ++ extra).map Prod.snd))
          rw [List.map_append, appList_append, eq]
          exact ih (ha f (by simp)) ((t,y)::extra)
            (Related.cons (args := extra) (fun z hz => ha z (by simp [hz])) ht) ⟨hy, hz⟩ hn h
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => contradiction

theorem ordinary (m : IsModel V M C) (hp : Ordinary env n us.length)
    (hd : Stored s env M C n us (lookup env n))
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M n us) (args.map Prod.snd)) (hn : appList (M n us) (args.map Prod.snd) ≠ pt)
    (h : Spec.constant env limit fuel ev n us.length (args.map Prod.fst) = some v) :
    Form s env M v (appList (M n us) (args.map Prod.snd)) := by
  simp only [Spec.constant, hp limit fuel] at h
  unfold lookup at hd
  generalize he : env.find? n = res at hd h
  cases hd <;> simp [guard, failure] at h <;> split at h <;> simp_all only [Option.bind_none,
    Option.bind_some, reduceCtorEq]
  case inductInfo.isTrue =>
    split at h <;> simp at h
    subst v
    exact .type
  case thmInfo.isTrue ht hu =>
    obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.mp h
    cases hv
    obtain ⟨xs, hl, hctor⟩ := ht _ c (by simpa [ProofCtor] using hc) hs hn
    obtain ⟨fs, hfs, hf, rfl⟩ := stuck (s := s) (M := M) xs
    rw [← hl, ← hfs]
    exact .ctor fs hf hctor
  case defnInfo.isTrue hd hu =>
    split at h <;> simp at h
    exact delta m hd hu ih ha hs hn h
  case ctorInfo.isTrue c hl hu =>
    split at h <;> simp at h
    rename_i hsize
    subst v
    rw [← List.map_drop]
    refine .ctor _ (ha.drop _) ⟨us, (args.take c.numParams).map Prod.snd, ?_, ?_, ?_⟩
    · have hle : c.numParams ≤ args.length := by omega
      simpa [Nat.min_eq_left hle, hsize] using hl
    · rwa [← List.map_append, List.take_append_drop]
    · rw [← List.map_append, List.take_append_drop]
  case recInfo.isTrue hr hu => exact recursor hr ih ha hs hn h
  case quotInfo.isTrue hq hu => exact quotient_result hq ih ha hs hn h

end Soundness
