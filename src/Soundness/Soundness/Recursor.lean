/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Soundness.Basic
import all Soundness.Basic
import all Lean.Kernel.Nbe.Spec
import all Lean.Declaration
import all Init.Prelude

namespace Soundness

open Lean.Kernel.Nbe Lean.Semantics Lean.Semantics.SetTheory
open Lean (Name)
universe u

variable {V : Type u} [SetTheory V] {M : Interpretation V} {s : Scope} {env : Decls}
  {ev : Spec.Eval} {args : Args V} {v : Spec.Value} {n : Name} {us : List Nat}
  {limit : Nat} {C : ConstantInfo → Prop}

/-! The recursor sees a constructor, the expansion of a literal, or an erased proof. -/

public inductive View (env : Decls) (M : Interpretation V) : Name → List V → V → Prop where
  | ctor {c fs x} : x ≠ pt → Constructed env M c fs x → View env M c fs x
  | zero : natLitVal M 0 ≠ pt → View env M ``Nat.zero [] (natLitVal M 0)
  | succ {k} : natLitVal M (k+1) ≠ pt → View env M ``Nat.succ [natLitVal M k] (natLitVal M (k+1))
  | str {t} : strLitVal M t ≠ pt → View env M ``String.ofByteArray [byteLitVal M t.toUTF8, pt] (strLitVal M t)
  | bytes {b} : byteLitVal M b ≠ pt → View env M ``ByteArray.mk [field 1 (byteLitVal M b)] (byteLitVal M b)
  | proof {c k} : View env M c (List.replicate k pt) pt

/-- The semantic ι law at an applicable spine, as in con-leche's `RecRuleLaw`.
The prefix ends just before the indices, so the rule receives the parameters,
motives and minors followed by the fields. -/
public def RuleLaw (s : Scope) (env : Decls) (M : Interpretation V)
    (n : Name) (us : List Nat) (r : Lean.RecursorVal) (rule : Lean.RecursorRule) : Prop :=
  ∃ rhs, translate rule.rhs = some rhs ∧
    let φ := Level.assign r.levelParams us
    Valid s M φ [] rhs ∧
    ∀ (xs fs : List V) (x : V), xs.length = r.getMajorIdx → fs.length = rule.nfields →
      View env M rule.ctor fs x →
      SpineOk (M n us) (xs ++ [x]) → appList (M n us) (xs ++ [x]) ≠ pt →
      let ys := xs.take r.getFirstIndexIdx ++ fs
      let g := denote M φ [] rhs
      SpineOk g ys ∧ appList (M n us) (xs ++ [x]) = appList g ys

public def Enabled (env : Decls) (r : Lean.RecursorVal) : Prop :=
  ∃ (ind : Lean.InductiveVal) (u : Lean.Level), lookup env r.getMajorInduct = some (.inductInfo ind) ∧
    ind.type.getForallBody = .sort u ∧ Spec.canReduceRec r ind u

public structure Recursor (s : Scope) (env : Decls) (M : Interpretation V)
    (n : Name) (us : List Nat) (r : Lean.RecursorVal) : Prop where
  bytes : ∀ ind, lookup env r.getMajorInduct = some (.inductInfo ind) →
    ind.name = ``ByteArray → s.proj ``ByteArray 0
  rule : Enabled env r → ∀ rl ∈ r.rules, RuleLaw s env M n us r rl

theorem erased (ts : List Spec.Term) :
    ∃ fs : Args V, fs.map Prod.fst = ts ∧ Related s M fs ∧
      fs.map Prod.snd = List.replicate ts.length pt := by
  induction ts with
  | nil => exact ⟨[], rfl, .nil, rfl⟩
  | cons t ts ih =>
    obtain ⟨fs, rfl, hf, he⟩ := ih
    exact ⟨(t,pt)::fs, rfl, hf.cons .proof, by simp only [List.map_cons, he,
      List.length_cons, List.replicate_succ]⟩

theorem unpack {ind : Lean.InductiveVal} {c ts} {x : V}
    (hb : ind.name = ``ByteArray → s.proj ``ByteArray 0)
    (hv : x ≠ pt → Form s env M v x) (h : Spec.unpack ind v = some (c,ts)) :
    ∃ fs : Args V, fs.map Prod.fst = ts ∧ Related s M fs ∧ View env M c (fs.map Prod.snd) x := by
  by_cases hn : x = pt
  · obtain ⟨fs, hts, hf, he⟩ := erased (s := s) (M := M) ts
    exact ⟨fs, hts, hf, by rw [he, hn]; exact .proof⟩
  cases hv hn with
  | type | quot => contradiction
  | ctor fs hf hc =>
    simp [Spec.unpack] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fs, rfl, hf, .ctor hn hc⟩
  | @nat k =>
    cases k <;> simp [Spec.unpack] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact ⟨[], rfl, .nil, .zero hn⟩
    · exact ⟨[_], rfl, Related.nil.cons .lit, .succ hn⟩
  | @str t =>
    simp [Spec.unpack] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨[(_, byteLitVal M t.toUTF8), (_, pt)], rfl,
      (Related.nil.cons .proof).cons .lit, .str hn⟩
  | @bytes b =>
    simp [Spec.unpack] at h
    obtain ⟨⟨_, he⟩, rfl, rfl⟩ := h
    exact ⟨[_], rfl, Related.nil.cons (.proj (hb he) .lit), .bytes hn⟩

theorem resume {t} {x g : V} {as ys zs : Args V} (ih : Simulates s env M ev)
    (ht : Rep s M [] t g) (ha : Related s M ys) (hz : Related s M zs)
    (hs : SpineOk x ((as ++ zs).map Prod.snd)) (hn : appList x ((as ++ zs).map Prod.snd) ≠ pt)
    (he : appList x (as.map Prod.snd) = appList g (ys.map Prod.snd))
    (hf : SpineOk g (ys.map Prod.snd))
    (h : ev t ((ys ++ zs).map Prod.fst) = some v) :
    Form s env M v (appList x ((as ++ zs).map Prod.snd)) := by
  rw [List.map_append, spine_append, he] at hs
  rw [List.map_append, appList_append, he] at hn ⊢
  have res := ih ht (ys ++ zs) (ha.append hz)
    (by rw [List.map_append, spine_append]; exact ⟨hf, hs.2⟩)
    (by rwa [List.map_append, appList_append]) h
  rwa [List.map_append, appList_append] at res

variable {r : Lean.RecursorVal}

theorem branch (ok : Recursor s env M n us r) (enabled : Enabled env r)
    (ih : Simulates s env M ev)
    (ha : Related s M args) (hs : SpineOk (M n us) (args.map Prod.snd))
    (hn : appList (M n us) (args.map Prod.snd) ≠ pt) {a c} {fs : Args V}
    (hm : args[r.getMajorIdx]? = some a)
    (hf : Related s M fs) (hc : View env M c (fs.map Prod.snd) a.2)
    (h : Spec.branch ev r (args.map Prod.fst) c (fs.map Prod.fst) = some v) :
    Form s env M v (appList (M n us) (args.map Prod.snd)) := by
  cases hr : r.rules.find? (·.ctor == c) with
  | none => simp [Spec.branch, hr] at h
  | some rl =>
    by_cases hlen : rl.nfields = fs.length
    · simp [Spec.branch, hr, hlen, guard] at h
      have he : rl.ctor = c := by simpa using List.find?_some hr
      subst c
      obtain ⟨rhs, ht, hg, law⟩ := ok.rule enabled rl (List.mem_of_find?_eq_some hr)
      have hi := (List.getElem?_eq_some_iff.mp hm).choose
      have le : r.getFirstIndexIdx ≤ r.getMajorIdx := by
        unfold Lean.RecursorVal.getFirstIndexIdx Lean.RecursorVal.getMajorIdx; omega
      let as := args.take r.getMajorIdx
      let zs := args.drop (r.getMajorIdx + 1)
      have splitArgs : args = (as ++ [a]) ++ zs := by
        rw [List.append_assoc, List.singleton_append]
        unfold as zs
        have eq := (List.getElem?_eq_some_iff.mp hm).choose_spec
        rw [← eq, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
      rw [splitArgs] at hs hn ⊢
      have eq : ((as ++ [a]).map Prod.snd) = as.map Prod.snd ++ [a.2] := by simp
      obtain ⟨sp, red⟩ := law (as.map Prod.snd) _ _ (by simp [as, Nat.min_eq_left (Nat.le_of_lt hi)])
        (by simp [hlen]) hc
        (by rw [List.map_append, eq, spine_append] at hs; exact hs.1)
        (by rw [List.map_append, eq, appList_append] at hn; exact not_point hn)
      have aux : (as.map Prod.snd).take r.getFirstIndexIdx =
          (args.take r.getFirstIndexIdx).map Prod.snd := by
        unfold as
        rw [← List.map_take, List.take_take, Nat.min_eq_left le]
      rw [aux, ← List.map_append] at sp red
      rw [← eq] at red
      exact resume ih (read ht hg) ((ha.take _).append hf) (ha.drop _) hs hn red sp
        (by simpa [zs, Spec.term, List.map_append, List.append_assoc] using h)
    · simp [Spec.branch, hr, hlen, guard, failure] at h

theorem recursor (ok : Recursor s env M n us r) (ih : Simulates s env M ev)
    (ha : Related s M args) (hs : SpineOk (M n us) (args.map Prod.snd))
    (hn : appList (M n us) (args.map Prod.snd) ≠ pt)
    (h : Spec.recursor env ev r (args.map Prod.fst) = some v) :
    Form s env M v (appList (M n us) (args.map Prod.snd)) := by
  unfold Spec.recursor at h
  cases hm : args[r.getMajorIdx]? with
  | none => simp [hm] at h
  | some a =>
    simp only [List.getElem?_map, hm, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
    cases hd : env.find? r.getMajorInduct with
    | none => simp [hd] at h
    | some info =>
      cases info <;> simp [hd] at h
      case inductInfo ind =>
        cases hu : ind.type.getForallBody <;> simp [hu] at h
        case sort u =>
          by_cases hcan : Spec.canReduceRec r ind u
          · simp [guard, hcan, Option.bind_eq_some_iff] at h
            obtain ⟨w, hw, c, ts, hcf, he⟩ := h
            have hv : a.2 ≠ pt → Form s env M w a.2 := fun hne =>
              ih (ha a (List.mem_of_getElem? hm)) [] .nil trivial hne hw
            obtain ⟨fs, rfl, hf, hc⟩ := unpack (ok.bytes ind hd) hv hcf
            exact branch ok ⟨ind, u, hd, hu, hcan⟩ ih ha hs hn hm hf hc he
          · simp [guard, hcan, failure] at h

end Soundness
