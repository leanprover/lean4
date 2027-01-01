/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Soundness.Constant
import all Soundness.Constant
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

/-! Equality elimination and literal operations. -/

@[expose] public section

/-- A primitive consuming data cannot receive the proof point on a valid
application that returns data. -/
def DataArgs (f : V) (arity : Nat) : Prop :=
  ∀ xs : List V, xs.length = arity → SpineOk f xs → appList f xs ≠ pt → ∀ x ∈ xs, x ≠ pt

def NatLaw (M : Interpretation V) (n : Name) (op : Nat → Nat → V) : Prop :=
  ∀ a b, appList (M n []) [natLitVal M a, natLitVal M b] = op a b

inductive Binary (M : Interpretation V) : Name → Prop where
  | beq : NatLaw M ``Nat.beq (fun a b => M (tag (a == b)) []) →
      Binary M ``Nat.beq
  | ble : NatLaw M ``Nat.ble (fun a b => M (tag (decide (a ≤ b))) []) →
      Binary M ``Nat.ble
  | add : NatLaw M ``Nat.add (fun a b => natLitVal M (a + b)) →
      Binary M ``Nat.add
  | sub : NatLaw M ``Nat.sub (fun a b => natLitVal M (a - b)) →
      Binary M ``Nat.sub
  | mul : NatLaw M ``Nat.mul (fun a b => natLitVal M (a * b)) →
      Binary M ``Nat.mul
  | div : NatLaw M ``Nat.div (fun a b => natLitVal M (a / b)) →
      Binary M ``Nat.div
  | mod : NatLaw M ``Nat.mod (fun a b => natLitVal M (a % b)) →
      Binary M ``Nat.mod
  | gcd : NatLaw M ``Nat.gcd (fun a b => natLitVal M (a.gcd b)) →
      Binary M ``Nat.gcd
  | land : NatLaw M ``Nat.land (fun a b => natLitVal M (a &&& b)) →
      Binary M ``Nat.land
  | lor : NatLaw M ``Nat.lor (fun a b => natLitVal M (a ||| b)) →
      Binary M ``Nat.lor
  | xor : NatLaw M ``Nat.xor (fun a b => natLitVal M (a ^^^ b)) →
      Binary M ``Nat.xor
  | pow : NatLaw M ``Nat.pow (fun a b => natLitVal M (a ^ b)) →
      Binary M ``Nat.pow
  | shiftLeft : NatLaw M ``Nat.shiftLeft (fun a b => natLitVal M (a <<< b)) →
      Binary M ``Nat.shiftLeft
  | shiftRight : NatLaw M ``Nat.shiftRight (fun a b => natLitVal M (a >>> b)) →
      Binary M ``Nat.shiftRight

def Fallback (s : Scope) (env : Decls) (M : Interpretation V)
    (C : ConstantInfo → Prop) (n : Name) : Prop :=
  ∀ d, lookup env n = some (.defnInfo d) → Definition s M C n [] d

def SizeLaw (M : Interpretation V) : Prop :=
  ∀ b, app (M ``ByteArray.size []) (byteLitVal M b) = natLitVal M b.size

def GetLaw (M : Interpretation V) : Prop :=
  ∀ b i, appList (M ``ByteArray.getAsNat! []) [byteLitVal M b, natLitVal M i] =
    natLitVal M (if h : i < b.size then b[i].toNat else 0)

def KLaw (M : Interpretation V) (us : List Nat) : Prop :=
  ∀ A x motive minor y pf, SpineOk (M ``Eq.rec us) [A,x,motive,minor,y,pf] →
    appList (M ``Eq.rec us) [A,x,motive,minor,y,pf] ≠ pt →
    appList (M ``Eq.rec us) [A,x,motive,minor,y,pf] = minor

end

public def HasEqRec (env : Decls) : Prop := Spec.hasEqRec env = true

/-- Requirements on a constant at its actual universe instantiation. -/
public inductive Entry (s : Scope) (env : Decls) (M : Interpretation V)
    (C : ConstantInfo → Prop) : Name → List Nat → Prop where
  | ordinary {n : Name} {us : List Nat} : Ordinary env n us.length →
      Stored s env M C n us (lookup env n) → Entry s env M C n us
  | k {us : List Nat} : us.length = 2 → HasEqRec env → KLaw M us → Entry s env M C ``Eq.rec us
  | zero : Entry s env M C ``Nat.zero []
  | succ : DataArgs (M ``Nat.succ []) 1 → Entry s env M C ``Nat.succ []
  | binary {n : Name} : Binary M n → DataArgs (M n []) 2 → Entry s env M C n []
  | size : SizeLaw M → DataArgs (M ``ByteArray.size []) 1 → Fallback s env M C ``ByteArray.size →
      Entry s env M C ``ByteArray.size []
  | get : GetLaw M → DataArgs (M ``ByteArray.getAsNat! []) 2 →
      Fallback s env M C ``ByteArray.getAsNat! → Entry s env M C ``ByteArray.getAsNat! []

theorem numeral {k} (h : Spec.numeral limit k = some v) : v = .nat k := by
  unfold Spec.numeral at h
  split at h <;> simp_all

theorem formBool {b} (hl : ∀ b, Layout env (tag b) 0 0 0) :
    Form s env M (.ctor (tag b) []) (M (tag b) []) :=
  .ctor [] .nil ⟨[], [], hl _, trivial, rfl⟩

set_option maxHeartbeats 800000 in
theorem binaryOp (op : Binary M n) (env : Decls) (limit fuel : Nat) (s : Scope)
    (hl : ∀ b, Layout env (tag b) 0 0 0) :
    ∃ f, Spec.primitive? env limit fuel n 0 = some (Spec.binary f) ∧
      ∀ a b v, f a b = some v →
        Form s env M v (appList (M n []) [natLitVal M a, natLitVal M b]) := by
  cases op with
  | beq law =>
    refine ⟨fun a b => Spec.bool (a == b), rfl, ?_⟩
    intro a b v h
    rw [law, ← Option.some.inj h]
    exact formBool hl
  | ble law =>
    refine ⟨fun a b => Spec.bool (decide (a ≤ b)), rfl, ?_⟩
    intro a b v h
    rw [law, ← Option.some.inj h]
    exact formBool hl
  | add law =>
    refine ⟨fun a b => Spec.numeral limit (a + b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | sub law =>
    refine ⟨fun a b => Spec.numeral limit (a - b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | mul law =>
    refine ⟨fun a b => Spec.numeral limit (a * b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | div law =>
    refine ⟨fun a b => Spec.numeral limit (a / b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | mod law =>
    refine ⟨fun a b => Spec.numeral limit (a % b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | gcd law =>
    refine ⟨fun a b => Spec.numeral limit (a.gcd b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | land law =>
    refine ⟨fun a b => Spec.numeral limit (a &&& b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | lor law =>
    refine ⟨fun a b => Spec.numeral limit (a ||| b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | xor law =>
    refine ⟨fun a b => Spec.numeral limit (a ^^^ b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat
  | pow law =>
    refine ⟨fun a b => if b > 0xffffffff || (a > 1 && Spec.numBytes a * b > limit) then none else
      Spec.numeral limit (a ^ b), rfl, ?_⟩
    intro a b v h
    dsimp only at h
    split at h <;> try contradiction
    rw [law, numeral h]
    exact .nat
  | shiftLeft law =>
    refine ⟨fun a b => if b > 0xffffffff || Spec.numBytes a + b / 8 + 1 > limit then none else
      Spec.numeral limit (a <<< b), rfl, ?_⟩
    intro a b v h
    dsimp only at h
    split at h <;> try contradiction
    rw [law, numeral h]
    exact .nat
  | shiftRight law =>
    refine ⟨fun a b => Spec.numeral limit (a >>> b), rfl, ?_⟩
    intro a b v h
    rw [law, numeral h]
    exact .nat

theorem nat_eq {a : V} {n} (h : Form s env M (.nat n) a) : a = natLitVal M n := by cases h; rfl
theorem bytes_eq {a : V} {b} (h : Form s env M (.bytes b) a) : a = byteLitVal M b := by cases h; rfl

theorem binary (op : Binary M n) (hd : DataArgs (M n []) 2)
    (hl : ∀ b, Layout env (tag b) 0 0 0)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M n []) (args.map Prod.snd)) (hn : appList (M n []) (args.map Prod.snd) ≠ pt)
    (h : Spec.constant env limit fuel ev n 0 (args.map Prod.fst) = some v) :
    Form s env M v (appList (M n []) (args.map Prod.snd)) := by
  obtain ⟨f, hp, ho⟩ := binaryOp op env limit fuel s hl
  have he : Spec.binary f ev (args.map Prod.fst) = some v := by
    simpa [Spec.constant, hp] using h
  match args with
  | [x, y] =>
    simp only [Spec.binary, List.map_cons, List.map_nil, Option.bind_eq_bind] at he
    cases hx : ev x.1 [] with
    | none => simp [hx] at he
    | some a =>
      cases a <;> simp [hx] at he
      case nat a =>
        cases hy : ev y.1 [] with
        | none => simp [hy] at he
        | some b =>
          cases b <;> simp [hy] at he
          case nat b =>
            have ne := hd _ rfl hs hn
            have ex := nat_eq (a := x.2)
              (ih (ha x (by simp)) [] .nil trivial (ne _ (by simp [appList])) hx)
            have ey := nat_eq (a := y.2)
              (ih (ha y (by simp)) [] .nil trivial (ne _ (by simp [appList])) hy)
            change Form _ _ _ _ (appList _ [x.2, y.2])
            rw [ex, ey]
            exact ho a b v he
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem succ (hd : DataArgs (M ``Nat.succ []) 1)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M ``Nat.succ []) (args.map Prod.snd))
    (hn : appList (M ``Nat.succ []) (args.map Prod.snd) ≠ pt)
    (h : Spec.constant env limit fuel ev ``Nat.succ 0 (args.map Prod.fst) = some v) :
    Form s env M v (appList (M ``Nat.succ []) (args.map Prod.snd)) := by
  match args with
  | [x] =>
    change (do
      let .nat a ← ev x.1 [] | none
      Spec.numeral limit (a + 1)) = some v at h
    cases hx : ev x.1 [] with
    | none => simp [hx] at h
    | some a =>
      cases a <;> simp [hx] at h
      case nat a =>
        have ex := nat_eq (a := x.2)
          (ih (ha x (by simp)) [] .nil trivial (hd _ rfl hs hn _ (by simp [appList])) hx)
        change Form _ _ _ _ (app _ x.2)
        rw [ex, numeral h]
        exact .nat (n := a + 1)
  | [] | _ :: _ :: _ => contradiction

theorem fallback (m : IsModel V M C) (fb : Fallback s env M C n)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M n []) (args.map Prod.snd)) (hn : appList (M n []) (args.map Prod.snd) ≠ pt)
    (h : Spec.unfoldBytes env ev n (args.map Prod.fst) = some v) :
    Form s env M v (appList (M n []) (args.map Prod.snd)) := by
  cases hd : env.find? n with
  | none => simp [Spec.unfoldBytes, hd] at h
  | some info =>
    cases info <;> simp [Spec.unfoldBytes, hd] at h
    case defnInfo d =>
      by_cases hg : (d.safety == .safe) = true ∧ d.levelParams = []
      · simp [guard, hg] at h
        exact delta m (fb _ hd) (by simp [hg.2]) ih ha hs hn h
      · simp [guard, hg, failure] at h

theorem byteSize (m : IsModel V M C) (law : SizeLaw M) (hd : DataArgs (M ``ByteArray.size []) 1)
    (fb : Fallback s env M C ``ByteArray.size)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M ``ByteArray.size []) (args.map Prod.snd))
    (hn : appList (M ``ByteArray.size []) (args.map Prod.snd) ≠ pt)
    (h : Spec.constant env limit fuel ev ``ByteArray.size 0 (args.map Prod.fst) = some v) :
    Form s env M v (appList (M ``ByteArray.size []) (args.map Prod.snd)) := by
  match args with
  | [x] =>
    change (do
      let .bytes b ← ev x.1 [] | Spec.unfoldBytes env ev ``ByteArray.size [x.1]
      Spec.numeral limit b.size) = some v at h
    cases hx : ev x.1 [] with
    | none => simp [hx] at h
    | some a =>
      cases a <;> simp [hx] at h
      case bytes b =>
        have ex := bytes_eq (a := x.2)
          (ih (ha x (by simp)) [] .nil trivial (hd _ rfl hs hn _ (by simp [appList])) hx)
        change Form _ _ _ _ (app (M ``ByteArray.size []) x.2)
        rw [ex, law, numeral h]
        exact .nat
      all_goals exact fallback m fb ih ha hs hn h
  | [] | _ :: _ :: _ => contradiction

theorem byteGet (m : IsModel V M C) (law : GetLaw M) (hd : DataArgs (M ``ByteArray.getAsNat! []) 2)
    (fb : Fallback s env M C ``ByteArray.getAsNat!)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M ``ByteArray.getAsNat! []) (args.map Prod.snd))
    (hn : appList (M ``ByteArray.getAsNat! []) (args.map Prod.snd) ≠ pt)
    (h : Spec.constant env limit fuel ev ``ByteArray.getAsNat! 0 (args.map Prod.fst) = some v) :
    Form s env M v (appList (M ``ByteArray.getAsNat! []) (args.map Prod.snd)) := by
  match args with
  | [x, i] =>
    change (do
      let .bytes b ← ev x.1 [] | Spec.unfoldBytes env ev ``ByteArray.getAsNat! [x.1, i.1]
      let .nat j ← ev i.1 [] | none
      Spec.numeral limit (if h : j < b.size then b[j].toNat else 0)) = some v at h
    cases hx : ev x.1 [] with
    | none => simp [hx] at h
    | some a =>
      cases a <;> simp [hx] at h
      case bytes b =>
        cases hi : ev i.1 [] with
        | none => simp [hi] at h
        | some j =>
          cases j <;> simp [hi] at h
          case nat j =>
            have ne := hd _ rfl hs hn
            have ex := bytes_eq (a := x.2)
              (ih (ha x (by simp)) [] .nil trivial (ne _ (by simp [appList])) hx)
            have ei := nat_eq (a := i.2)
              (ih (ha i (by simp)) [] .nil trivial (ne _ (by simp [appList])) hi)
            change Form _ _ _ _ (appList (M ``ByteArray.getAsNat! []) [x.2, i.2])
            rw [ex, ei, law, numeral h]
            exact .nat
      all_goals exact fallback m fb ih ha hs hn h
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem eqRec (hu : us.length = 2) (q : HasEqRec env) (law : KLaw M us)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M ``Eq.rec us) (args.map Prod.snd))
    (hn : appList (M ``Eq.rec us) (args.map Prod.snd) ≠ pt)
    (h : Spec.constant env limit fuel ev ``Eq.rec us.length (args.map Prod.fst) = some v) :
    Form s env M v (appList (M ``Eq.rec us) (args.map Prod.snd)) := by
  have hp : Spec.primitive? env limit fuel ``Eq.rec 2 = some (Spec.eqRec env fuel) := by
    change (if Spec.hasEqRec env then some (Spec.eqRec env fuel) else none) = _
    rw [show Spec.hasEqRec env = true from q]; rfl
  rw [hu] at h
  simp [Spec.constant, hp] at h
  match args with
  | A :: X :: motive :: F :: Y :: P :: extra =>
    simp [Spec.eqRec, guard, failure] at h
    split at h <;> simp at h
    let pre := [A,X,motive,F,Y,P]
    change SpineOk _ ((pre ++ extra).map Prod.snd) at hs
    change appList _ ((pre ++ extra).map Prod.snd) ≠ pt at hn
    rw [List.map_append, spine_append] at hs
    rw [List.map_append, appList_append] at hn
    have eq : appList (M ``Eq.rec us) (pre.map Prod.snd) = F.2 :=
      law _ _ _ _ _ _ hs.1 (not_point hn)
    have hz := hs.2
    rw [eq] at hz hn
    change Form _ _ _ _ (appList _ ((pre ++ extra).map Prod.snd))
    rw [List.map_append, appList_append, eq]
    exact ih (ha F (by simp)) extra (fun x hx => ha x (by simp [hx])) hz hn h
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => contradiction

theorem constant (m : IsModel V M C) (entry : Entry s env M C n us)
    (hl : ∀ b, Layout env (tag b) 0 0 0)
    (ih : Simulates s env M ev) (ha : Related s M args)
    (hs : SpineOk (M n us) (args.map Prod.snd)) (hn : appList (M n us) (args.map Prod.snd) ≠ pt)
    (h : Spec.constant env limit fuel ev n us.length (args.map Prod.fst) = some v) :
    Form s env M v (appList (M n us) (args.map Prod.snd)) := by
  cases entry with
  | ordinary hp hd => exact ordinary m hp hd ih ha hs hn h
  | k hu q law => exact eqRec hu q law ih ha hs hn h
  | binary op hd => exact binary op hd hl ih ha hs hn h
  | succ hd => exact succ hd ih ha hs hn h
  | size law hd fb => exact byteSize m law hd fb ih ha hs hn h
  | get law hd fb => exact byteGet m law hd fb ih ha hs hn h
  | zero =>
    cases args with
    | cons => contradiction
    | nil =>
      change some (Spec.Value.nat 0) = some v at h
      cases h
      exact .nat

end Soundness
