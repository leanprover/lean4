/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Scalar
public import Lean.Kernel.VM.Compiler.Symbolic
import Init.ByCases
import Init.Data.Int.DivMod.Lemmas
import Init.Data.Int.Order
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Log2
import Init.Omega

/-!
# Environment validation, lowering, constant folding, and `CodeValid` proofs for scalar primitives

Validates standard `Init` definitions for `Nat.log2`, `Int`, `Fin`, `BitVec`, `UInt8..64`, and
`Int8..64` once per `Environment` via `Symbolic` (cached in `Cache.stdScalar`), and proves
`CodeValid` for every lowered `ScalarOp` and compile-time folded constant `Code.val`.
-/

namespace Lean.Kernel.VM

open Symbolic

@[expose] public section

/-! ## `Spec.numBytes` monotonicity, `IntSpec` / `DecSpec`, and `filterByMask` -/

theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rw [Nat.log2_def a, Nat.log2_def b]
  by_cases ha : 2 ≤ a
  · have hb : 2 ≤ b := Nat.le_trans ha h
    simp only [ha, hb, ite_true]
    exact Nat.succ_le_succ (log2_mono (Nat.div_le_div_right h))
  · simp [ha]
termination_by a
decreasing_by exact Nat.log2_terminates a ‹_›

theorem numBytes_mono {a b : Nat} (h : a ≤ b) : Spec.numBytes a ≤ Spec.numBytes b := by
  unfold Spec.numBytes
  by_cases ha : a < 2 ^ 63
  · simp only [ha, ite_true]
    by_cases hb : b < 2 ^ 63
    · simp [hb]
    · simp only [hb, ite_false]; omega
  · have hb : ¬ (b < 2 ^ 63) := by omega
    simp only [ha, hb, ite_false]
    have hlog := log2_mono h
    have hdiv : a.log2 / 64 ≤ b.log2 / 64 := Nat.div_le_div_right hlog
    omega

theorem numBytes_small {n limit : Nat} (hn : n < 2 ^ 63) (hlim : 512 ≤ limit) :
    Spec.numBytes n ≤ limit := by
  unfold Spec.numBytes
  simp only [hn, ite_true]
  omega

def IntSpec (env : Decls) (maxBytes : Nat) (i : Int) (t : Spec.Term) : Prop :=
  Spec.Term.Closed t ∧
    match i with
    | .ofNat n =>
      ∃ t₀, Spec.Term.Closed t₀ ∧
        EvalTo env maxBytes t₀ (.nat n) ∧
        EvalTo env maxBytes t (.ctor ``Int.ofNat [t₀])
    | .negSucc n =>
      ∃ t₀, Spec.Term.Closed t₀ ∧
        EvalTo env maxBytes t₀ (.nat n) ∧
        EvalTo env maxBytes t (.ctor ``Int.negSucc [t₀])

theorem IntSpec.closed {env : Decls} {maxBytes : Nat} {i : Int} {t : Spec.Term}
    (h : IntSpec env maxBytes i t) : Spec.Term.Closed t := h.1

theorem IntSpec.of_reducesTo {env : Decls} {maxBytes : Nat} {i : Int} {t' t : Spec.Term}
    (hr : ReducesTo env maxBytes t' t) (h : IntSpec env maxBytes i t) :
    IntSpec env maxBytes i t' := by
  cases i with
  | ofNat n =>
    obtain ⟨_, t₀, hc₀, he₀, he⟩ := h
    exact ⟨hr.closed_lhs, t₀, hc₀, he₀, hr.evalTo he⟩
  | negSucc n =>
    obtain ⟨_, t₀, hc₀, he₀, he⟩ := h
    exact ⟨hr.closed_lhs, t₀, hc₀, he₀, hr.evalTo he⟩

theorem valRep_of_intSpec {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {i : Int} {t : Spec.Term} (h : IntSpec cfg.env cfg.maxBytes i t) :
    ValRep cfg k W (.int i) t := by
  cases i <;> (unfold ValRep IntSpec at *; exact h)

def ValRepFlat (cfg : Run.Config) (k : Nat) (W : Array Spec.Term) (v : Value) (t : Spec.Term) : Prop :=
  match v with
  | .nat n => Spec.Term.Closed t ∧ EvalTo cfg.env cfg.maxBytes t (.nat n)
  | .int i => IntSpec cfg.env cfg.maxBytes i t
  | .word wk n => WordSpec cfg.env cfg.maxBytes wk n t
  | _ => ValRep cfg k W v t

theorem valRepFlat_of_valRep {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {v : Value} {t : Spec.Term} (h : ValRep cfg k W v t) :
    ValRepFlat cfg k W v t := by
  cases v with
  | nat _ | word _ _ => unfold ValRep at h; exact h
  | int i => cases i <;> (unfold ValRepFlat ValRep IntSpec at *; exact h)
  | _ => exact h

theorem intSpec_of_valRep {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {i : Int} {t : Spec.Term} (h : ValRepFlat cfg k W (.int i) t) :
    IntSpec cfg.env cfg.maxBytes i t := h

theorem valRep_of_wordSpec {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {wk : WordKind} {n : Nat} {t : Spec.Term}
    (h : WordSpec cfg.env cfg.maxBytes wk n t) :
    ValRep cfg k W (.word wk n) t := by
  unfold ValRep; exact h

theorem valRep_ofBool {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {b : Bool} {t : Spec.Term}
    (ht : Spec.Term.Closed t)
    (hev : EvalTo cfg.env cfg.maxBytes t (.ctor (boolCtorName b) [])) :
    ValRep cfg k W (Value.ofBool b) t := by
  cases b <;> unfold Value.ofBool ValRep <;>
    exact ⟨ht, [], hev, rfl, fun _ hi _ => by simp at hi⟩

def DecSpec (env : Decls) (maxBytes : Nat) (b : Bool) (t : Spec.Term) : Prop :=
  Spec.Term.Closed t ∧
    ∃ tBool tPf, Spec.Term.Closed tBool ∧ Spec.Term.Closed tPf ∧
      EvalTo env maxBytes tBool (.ctor (boolCtorName b) []) ∧
      EvalTo env maxBytes t (.ctor ``Decidable.intro [tBool, tPf])

theorem DecSpec.of_reducesTo {env : Decls} {maxBytes : Nat} {b : Bool} {t' t : Spec.Term}
    (hr : ReducesTo env maxBytes t' t) (h : DecSpec env maxBytes b t) :
    DecSpec env maxBytes b t' := by
  obtain ⟨_, tB, tP, hcB, hcP, heB, heD⟩ := h
  exact ⟨hr.closed_lhs, tB, tP, hcB, hcP, heB, hr.evalTo heD⟩

def hasStandardDecidable (env : Decls) : Bool :=
  match env.find? ``Decidable.intro with
  | some (.ctorInfo ci) => ci.induct == ``Decidable && ci.numFields == 2
  | _ => false

theorem valRep_mkDecOrBool {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {asBool b : Bool} {t : Spec.Term}
    (hDecEnv : hasStandardDecidable cfg.env = true)
    (h : DecSpec cfg.env cfg.maxBytes b t) :
    ValRep cfg k W (Scalar.mkDecOrBool asBool b)
      (if asBool then .proj ``Decidable 0 t else t) := by
  obtain ⟨ht, tBool, tPf, hcB, hcP, heB, heD⟩ := h
  cases asBool with
  | false =>
    simp only [Scalar.mkDecOrBool, Bool.false_eq_true, ite_false]
    unfold ValRep
    refine ⟨ht, [tBool, tPf], heD, rfl, fun j hj _ => ?_⟩
    cases j with
    | zero => exact valRep_ofBool hcB heB
    | succ m =>
      have hm0 : m = 0 := by simp at hj; omega
      subst hm0; exact ValRep.of_erased hcP
  | true =>
    simp only [Scalar.mkDecOrBool, ite_true]
    unfold hasStandardDecidable at hDecEnv
    cases hci : cfg.env.find? ``Decidable.intro with
    | none => simp [hci] at hDecEnv
    | some info =>
      rw [hci] at hDecEnv
      cases info with
      | ctorInfo ci =>
        have hind : ci.induct = ``Decidable :=
          beq_iff_eq.mp (Bool.and_eq_true_iff.mp hDecEnv).1
        have hRed : ReducesTo cfg.env cfg.maxBytes (.proj ``Decidable 0 t) tBool :=
          reducesTo_proj_eval heD hci hind rfl hcB ht
        exact valRep_ofBool ht (hRed.evalTo heB)
      | _ => simp at hDecEnv

def filterByMask {α : Type u} : List Bool → List α → List α
  | true :: ms, x :: xs => x :: filterByMask ms xs
  | false :: ms, _ :: xs => filterByMask ms xs
  | _, _ => []

theorem ArgsRel.filterByMask {termEnv : List Spec.Term} (mask : List Bool)
    {as : List SpineArg} {ts : List Spec.Term}
    (h : ArgsRel termEnv as ts) :
    ArgsRel termEnv (VM.filterByMask mask as) (VM.filterByMask mask ts) := by
  induction h generalizing mask with
  | nil =>
    cases mask with
    | nil => exact ArgsRel.nil
    | cons b _ => cases b <;> exact ArgsRel.nil
  | cons ha _ ih =>
    cases mask with
    | nil => exact ArgsRel.nil
    | cons b ms =>
      cases b with
      | true => exact ArgsRel.cons ha (ih ms)
      | false => exact ih ms

/-! ## Head-spine symbolic reducer `symHeadStep` (for compositional wrapper proofs) -/

def symHeadStep (env : Decls) (stop : List Name) :
    Nat → Pattern → List Pattern → Pattern
  | 0, p, args => Pattern.appList p args
  | fuel + 1, p, args =>
    match p with
    | .app f x => symHeadStep env stop fuel f (x :: args)
    | .lam body =>
      match args with
      | [] => .lam body
      | x :: rest =>
        if x.closedAt 0 && body.withinSize 2048 then
          symHeadStep env stop fuel (body.subst x 0) rest
        else Pattern.appList (.lam body) args
    | .letE x body =>
      if x.closedAt 0 && body.withinSize 2048 then
        symHeadStep env stop fuel (body.subst x 0) args
      else Pattern.appList (.letE x body) args
    | .proj s idx e =>
      match symWhnf env 512 [] 24 e [] with
      | some (.ctor cname fs) =>
        match env.find? cname with
        | some (.ctorInfo ci) =>
          if ci.induct == s then
            match fs[idx]? with
            | some fld => symHeadStep env stop fuel fld args
            | none => Pattern.appList (.proj s idx e) args
          else Pattern.appList (.proj s idx e) args
        | _ => Pattern.appList (.proj s idx e) args
      | _ => Pattern.appList (.proj s idx e) args
    | .const name ulen =>
      if stop.contains name then
        Pattern.appList (.const name ulen) args
      else if isPrimitiveConst name ulen == false then
        match env.find? name with
        | some info =>
          if info.levelParams.length == ulen then
            match info with
            | .defnInfo d =>
              if d.safety == .safe && exprSize d.value ≤ 256 then
                symHeadStep env stop fuel (Pattern.ofTerm (Spec.term d.value)) args
              else Pattern.appList (.const name ulen) args
            | _ => Pattern.appList (.const name ulen) args
          else Pattern.appList (.const name ulen) args
        | none => Pattern.appList (.const name ulen) args
      else Pattern.appList (.const name ulen) args
    | other => Pattern.appList other args

theorem symHeadStep_sound {env : Decls} {maxBytes : Nat} (stop : List Name)
    {σ : Nat → Spec.Term} (hσ : ∀ i, Spec.Term.Closed (σ i)) (hBytes : 512 ≤ maxBytes) :
    ∀ (fuel : Nat) {p : Pattern} {args : List Pattern},
      p.closedAt 0 = true → (∀ q ∈ args, q.closedAt 0 = true) →
      (symHeadStep env stop fuel p args).closedAt 0 = true ∧
        ReducesTo env maxBytes ((Pattern.appList p args).fill σ)
          ((symHeadStep env stop fuel p args).fill σ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p args hp hargs
    have hc := Pattern.closedAt_appList hp hargs
    exact ⟨hc, ReducesTo.refl (Pattern.fill_closedAt hσ hc)⟩
  | succ fuel ih =>
    intro p args hp hargs
    have hRefl : (Pattern.appList p args).closedAt 0 = true ∧
        ReducesTo env maxBytes ((Pattern.appList p args).fill σ) ((Pattern.appList p args).fill σ) := by
      have hc := Pattern.closedAt_appList hp hargs
      exact ⟨hc, ReducesTo.refl (Pattern.fill_closedAt hσ hc)⟩
    have hArgsFill : ∀ t ∈ args.map (Pattern.fill σ), Spec.Term.Closed t := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      exact Pattern.fill_closedAt hσ (hargs q hq)
    cases p with
    | app f x =>
      simp only [Pattern.closedAt, Bool.and_eq_true] at hp
      exact ih hp.1 (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | htl
        · exact hp.2
        · exact hargs q htl)
    | lam body =>
      cases args with
      | nil => exact hRefl
      | cons x rest =>
        simp only [symHeadStep]
        by_cases hcond : (x.closedAt 0 && body.withinSize 2048) = true
        · simp only [hcond, ite_true]
          have hx0 : x.closedAt 0 = true := (Bool.and_eq_true_iff.mp hcond).1
          have hrest0 : ∀ q ∈ rest, q.closedAt 0 = true :=
            fun q hq => hargs q (List.mem_cons_of_mem x hq)
          have hrestFill : ∀ t ∈ rest.map (Pattern.fill σ), Spec.Term.Closed t := by
            intro t ht; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
            exact Pattern.fill_closedAt hσ (hrest0 q hq)
          obtain ⟨hcSub, hRedSub⟩ := ih (Pattern.closedAt_subst hp hx0) hrest0
          refine ⟨hcSub, ?_⟩
          rw [Pattern.fill_appList] at hRedSub ⊢
          dsimp [List.map, Pattern.fill]
          rw [Pattern.fill_subst hσ] at hRedSub
          have hBeta := (ReducesTo.beta (env := env) (maxBytes := maxBytes)
            (Pattern.fill_closedAt hσ hp)
            (Pattern.fill_closedAt hσ hx0)).appList hrestFill
          exact hBeta.trans hRedSub
        · simp only [hcond, Bool.false_eq_true, ite_false]; exact hRefl
    | letE x body =>
      simp only [symHeadStep]
      simp only [Pattern.closedAt, Bool.and_eq_true] at hp
      by_cases hcond : (x.closedAt 0 && body.withinSize 2048) = true
      · simp only [hcond, ite_true]
        obtain ⟨hcSub, hRedSub⟩ := ih (Pattern.closedAt_subst hp.2 hp.1) hargs
        refine ⟨hcSub, ?_⟩
        rw [Pattern.fill_appList] at hRedSub ⊢
        rw [Pattern.fill_subst hσ] at hRedSub
        have hLet := (ReducesTo.letE (env := env) (maxBytes := maxBytes)
          (Pattern.fill_closedAt hσ hp.1)
          (Pattern.fill_closedAt hσ hp.2)).appList hArgsFill
        exact hLet.trans hRedSub
      · simp only [hcond, Bool.false_eq_true, ite_false]; exact hRefl
    | proj s idx e =>
      simp only [symHeadStep]
      cases he : symWhnf env 512 [] 24 e [] with
      | none => exact hRefl
      | some sve =>
        cases sve with
        | ctor cname fs =>
          dsimp only
          cases hc : env.find? cname with
          | none => exact hRefl
          | some cinfo =>
            cases cinfo with
            | ctorInfo ci =>
              dsimp only
              by_cases hind : (ci.induct == s) = true
              · simp only [hind, ite_true]
                cases hfi : fs[idx]? with
                | none => exact hRefl
                | some fld =>
                  have he0 : e.closedAt 0 = true := hp
                  have heH := symWhnf_sound (assump := []) (args := []) hσ
                    (fun _ h => nomatch h) hBytes he0 (fun _ h => nomatch h) he
                  have hfld0 : fld.closedAt 0 = true := heH.1 fld (List.mem_of_getElem? hfi)
                  obtain ⟨hcSub, hRedSub⟩ := ih hfld0 hargs
                  refine ⟨hcSub, ?_⟩
                  rw [Pattern.fill_appList] at hRedSub ⊢
                  have hmap : (fs.map (Pattern.fill σ))[idx]? = some (fld.fill σ) := by
                    simp [List.getElem?_map, hfi]
                  have hProj := (reducesTo_proj_eval heH.2 hc (beq_iff_eq.mp hind) hmap
                    (Pattern.fill_closedAt hσ hfld0)
                    (Pattern.fill_closedAt hσ hp)).appList hArgsFill
                  exact hProj.trans hRedSub
              · simp only [hind, Bool.false_eq_true, ite_false]; exact hRefl
            | _ => dsimp only; exact hRefl
        | _ => dsimp only; exact hRefl
    | const name ulen =>
      simp only [symHeadStep]
      by_cases hst : stop.contains name = true
      · simp only [hst, ite_true]; exact hRefl
      · simp only [hst, Bool.false_eq_true, ite_false]
        by_cases hnp : (isPrimitiveConst name ulen == false) = true
        · simp only [hnp, ite_true]
          cases hf : env.find? name with
          | none => exact hRefl
          | some info =>
            dsimp only
            by_cases hlvlB : (info.levelParams.length == ulen) = true
            · simp only [hlvlB, ite_true]
              have hlvl : info.levelParams.length = ulen := beq_iff_eq.mp hlvlB
              cases hinfo : info with
              | defnInfo d =>
                dsimp only
                by_cases hds : (d.safety == .safe && decide (exprSize d.value ≤ 256)) = true
                · simp only [hds, ite_true]
                  have hsafe : (d.safety == .safe) = true := (Bool.and_eq_true_iff.mp hds).1
                  have hd0 := Pattern.ofTerm_closedAt (Spec.Term.closed_term d.value)
                  obtain ⟨hcSub, hRedSub⟩ := ih hd0 hargs
                  refine ⟨hcSub, ?_⟩
                  rw [Pattern.fill_appList, Pattern.fill_ofTerm] at hRedSub
                  rw [Pattern.fill_appList]
                  have hDef := (ValRep.reducesTo_defn (maxBytes := maxBytes) (hinfo ▸ hf)
                    (not_primitive? (by simpa using hnp)) (hinfo ▸ hlvl) hsafe).appList hArgsFill
                  exact hDef.trans hRedSub
                · simp only [hds, Bool.false_eq_true, ite_false]; exact hRefl
              | _ => dsimp only; exact hRefl
            · simp only [hlvlB, Bool.false_eq_true, ite_false]; exact hRefl
        · simp only [hnp, Bool.false_eq_true, ite_false]; exact hRefl
    | _ => exact hRefl

/-! ## 1. `Nat.log2` validation and soundness -/

def log2RecExpr : Expr :=
  mkApp3 (.const ``Nat.rec [.succ .zero])
    (.lam `x (.const ``Nat []) (.forallE `y (.const ``Nat []) (.const ``Nat []) .default) .default)
    (.lam `x (.const ``Nat []) (.lit (.natVal 0)) .default)
    (.lam `x (.const ``Nat [])
      (.lam `ih (.forallE `y (.const ``Nat []) (.const ``Nat []) .default)
        (.lam `n (.const ``Nat [])
          (mkApp4 (.const ``Bool.rec [.succ .zero])
            (.lam `b (.const ``Bool []) (.const ``Nat []) .default)
            (.lit (.natVal 0))
            (.app (.const ``Nat.succ [])
              (.app (.bvar 1) (mkApp2 (.const ``Nat.div []) (.bvar 0) (.lit (.natVal 2)))))
            (mkApp2 (.const ``Nat.ble []) (.lit (.natVal 2)) (.bvar 0)))
          .default)
        .default)
      .default)

def log2RecPat : Pattern :=
  Pattern.ofTerm (Spec.term log2RecExpr)

def checkNatLog2 (env : Decls) : Bool :=
  match env.find? ``Nat.log2 with
  | some info =>
    info.levelParams.isEmpty &&
    match info with
    | .defnInfo d =>
      d.safety == .safe &&
      (Pattern.ofTerm (Spec.term d.value) ==
        .lam (.app (.app log2RecPat (.var 0)) (.var 0))) &&
      (symToNatExpr env 512 [⟨.hole 0, .natZero⟩] 24 24 log2RecPat [.hole 0, .hole 1] ==
        some (.lit 0)) &&
      (symToNatExpr env 512
        [⟨.hole 0, .natSucc 2⟩,
         ⟨.app (.app (.const ``Nat.ble 0) (.lit (.natVal 2))) (.hole 1), .ctor ``Bool.false []⟩]
        24 24 log2RecPat [.hole 0, .hole 1] == some (.lit 0)) &&
      (symToNatExpr env 512
        [⟨.hole 0, .natSucc 2⟩,
         ⟨.app (.app (.const ``Nat.ble 0) (.lit (.natVal 2))) (.hole 1), .ctor ``Bool.true []⟩,
         ⟨Pattern.appList log2RecPat
            [.hole 2, .app (.app (.const ``Nat.div 0) (.hole 1)) (.lit (.natVal 2))],
          .natVar 3⟩]
        24 24 log2RecPat [.hole 0, .hole 1] == some (.succ (.hole 3)))
    | _ => false
  | none => false

theorem evalNatBle_term {env : Decls} {maxBytes : Nat} {tx ty : Spec.Term} {x y : Nat}
    (hx : EvalTo env maxBytes tx (.nat x))
    (hy : EvalTo env maxBytes ty (.nat y)) :
    EvalTo env maxBytes (.app (.app (.const ``Nat.ble 0) tx) ty)
      (.ctor (boolCtorName (decide (x ≤ y))) []) := by
  obtain ⟨f1, hf1⟩ := hx
  obtain ⟨f2, hf2⟩ := hy
  have hf1' : Spec.eval env maxBytes (max f1 f2) tx [] = some (.nat x) :=
    ValRep.eval_mono (Nat.le_max_left f1 f2) hf1
  have hf2' : Spec.eval env maxBytes (max f1 f2) ty [] = some (.nat y) :=
    ValRep.eval_mono (Nat.le_max_right f1 f2) hf2
  refine ⟨max f1 f2 + 3, ?_⟩
  have happ := Spec.Term.eval_appList (env := env) (limit := maxBytes) (max f1 f2 + 1)
    (.const ``Nat.ble 0) [tx, ty] []
  simp only [Spec.Term.appList_cons, Spec.Term.appList_nil, List.length_cons, List.length_nil,
    List.append_nil] at happ
  rw [show max f1 f2 + 3 = (max f1 f2 + 1) + 2 by omega, happ]
  by_cases hle : x ≤ y <;>
    simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, Spec.binary, Spec.bool,
      hf1', hf2', hle, boolCtorName, bind, Option.bind]

theorem log2Rec_eval {env : Decls} {maxBytes : Nat}
    (hBytes : 512 ≤ maxBytes) (hCheck : checkNatLog2 env = true) :
    ∀ (k : Nat) {tK tM : Spec.Term} {m : Nat},
      Spec.Term.Closed tK → Spec.Term.Closed tM →
      EvalTo env maxBytes tK (.nat k) →
      EvalTo env maxBytes tM (.nat m) →
      m ≤ k → Spec.numBytes m ≤ maxBytes →
      EvalTo env maxBytes (Spec.Term.appList (Spec.term log2RecExpr) [tK, tM]) (.nat m.log2) := by
  unfold checkNatLog2 at hCheck
  cases hf : env.find? ``Nat.log2 with
  | none => simp [hf] at hCheck
  | some info =>
    rw [hf] at hCheck; dsimp only at hCheck
    rcases Bool.and_eq_true_iff.mp hCheck with ⟨_, hCheck⟩
    cases info with
    | defnInfo d =>
      dsimp only at hCheck
      simp only [Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨⟨⟨⟨_, _⟩, hZ0⟩, hStepF0⟩, hStepT0⟩
      have hZ := beq_iff_eq.mp hZ0
      have hStepF := beq_iff_eq.mp hStepF0
      have hStepT := beq_iff_eq.mp hStepT0
      have hRec0 : log2RecPat.closedAt 0 = true :=
        Pattern.ofTerm_closedAt (Spec.Term.closed_term log2RecExpr)
      have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
        intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
      intro k
      induction k with
      | zero =>
        intro tK tM m hcK hcM heK _ hmk _
        have hm0 : m = 0 := by omega
        subst hm0
        let σ : Nat → Spec.Term := fun | 0 => tK | 1 => tM | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcK | exact hcM | trivial
        have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .natZero⟩] := by
          intro a ha; simp at ha; subst ha; exact heK
        have hZ' := symToNatExpr_sound (ν := fun _ => 0) hσ hAss hBytes hRec0 hArgs0 hZ trivial rfl
        simpa [Pattern.fill_appList, log2RecPat, Pattern.fill_ofTerm, Pattern.fill, σ] using hZ'
      | succ k ih =>
        intro tK tM m hcK hcM heK heM hmk hnbM
        by_cases hm2 : 2 ≤ m
        · have hdiv_lt : m / 2 < m := Nat.log2_terminates m hm2
          have hdiv_le_k : m / 2 ≤ k := by omega
          have hnbDiv : Spec.numBytes (m / 2) ≤ maxBytes :=
            Nat.le_trans (numBytes_mono (Nat.div_le_self m 2)) hnbM
          let tDiv : Spec.Term := .app (.app (.const ``Nat.div 0) tM) (.lit (.natVal 2))
          have hcDiv : Spec.Term.Closed tDiv := ⟨⟨trivial, hcM⟩, trivial⟩
          have heDiv : EvalTo env maxBytes tDiv (.nat (m / 2)) :=
            NatArithOp.eval_sound .div heM ⟨1, rfl⟩ (by simp [NatArithOp.eval, hnbDiv])
          have heRec : EvalTo env maxBytes
              (Spec.Term.appList (Spec.term log2RecExpr) [.lit (.natVal k), tDiv])
              (.nat (m / 2).log2) :=
            ih trivial hcDiv ⟨1, rfl⟩ heDiv hdiv_le_k hnbDiv
          have heBle : EvalTo env maxBytes
              (.app (.app (.const ``Nat.ble 0) (.lit (.natVal 2))) tM)
              (.ctor ``Bool.true []) := by
            simpa [hm2, boolCtorName] using evalNatBle_term (x := 2) ⟨1, rfl⟩ heM
          let σ : Nat → Spec.Term := fun
            | 0 => tK
            | 1 => tM
            | 2 => .lit (.natVal k)
            | 3 => .lit (.natVal (m / 2).log2)
            | _ => .stuck
          have hσ : ∀ i, Spec.Term.Closed (σ i) := by
            intro i; dsimp [σ]; split <;> first | exact hcK | exact hcM | trivial
          have hAss : AssumptionsHold env maxBytes σ
              [⟨.hole 0, .natSucc 2⟩,
               ⟨.app (.app (.const ``Nat.ble 0) (.lit (.natVal 2))) (.hole 1),
                .ctor ``Bool.true []⟩,
               ⟨Pattern.appList log2RecPat
                  [.hole 2, .app (.app (.const ``Nat.div 0) (.hole 1)) (.lit (.natVal 2))],
                .natVar 3⟩] := by
            intro a ha
            simp at ha
            rcases ha with rfl | rfl | rfl
            · exact ⟨k, rfl, heK⟩
            · exact ⟨fun _ h => by simp at h, heBle⟩
            · refine ⟨(m / 2).log2, rfl, ?_⟩
              simpa [Pattern.fill_appList, log2RecPat, Pattern.fill_ofTerm, Pattern.fill, σ, tDiv]
                using heRec
          have hlog_eq : m.log2 = (m / 2).log2 + 1 := by rw [Nat.log2_def]; simp [hm2]
          have hnbLog : Spec.numBytes ((m / 2).log2 + 1) ≤ maxBytes := by
            rw [← hlog_eq]
            exact Nat.le_trans (numBytes_mono m.log2_le_self) hnbM
          let ν : Nat → Nat := fun | 3 => (m / 2).log2 | _ => 0
          have hHoles : (NatExpr.succ (.hole 3)).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
          have hNeEval : (NatExpr.succ (.hole 3)).eval maxBytes ν = some m.log2 := by
            simp [NatExpr.eval, bind, Option.bind, ν, hnbLog, hlog_eq]
          have hT' := symToNatExpr_sound hσ hAss hBytes hRec0 hArgs0 hStepT hHoles hNeEval
          simpa [Pattern.fill_appList, log2RecPat, Pattern.fill_ofTerm, Pattern.fill, σ] using hT'
        · have heBle : EvalTo env maxBytes
              (.app (.app (.const ``Nat.ble 0) (.lit (.natVal 2))) tM)
              (.ctor ``Bool.false []) := by
            simpa [hm2, boolCtorName] using evalNatBle_term (x := 2) ⟨1, rfl⟩ heM
          let σ : Nat → Spec.Term := fun
            | 0 => tK
            | 1 => tM
            | 2 => .lit (.natVal k)
            | _ => .stuck
          have hσ : ∀ i, Spec.Term.Closed (σ i) := by
            intro i; dsimp [σ]; split <;> first | exact hcK | exact hcM | trivial
          have hAss : AssumptionsHold env maxBytes σ
              [⟨.hole 0, .natSucc 2⟩,
               ⟨.app (.app (.const ``Nat.ble 0) (.lit (.natVal 2))) (.hole 1),
                .ctor ``Bool.false []⟩] := by
            intro a ha
            simp at ha
            rcases ha with rfl | rfl
            · exact ⟨k, rfl, heK⟩
            · exact ⟨fun _ h => by simp at h, heBle⟩
          have hlog_eq : m.log2 = 0 := by rw [Nat.log2_def]; simp [hm2]
          rw [hlog_eq]
          have hF' := symToNatExpr_sound (ν := fun _ => 0) hσ hAss hBytes hRec0 hArgs0
            hStepF trivial rfl
          simpa [Pattern.fill_appList, log2RecPat, Pattern.fill_ofTerm, Pattern.fill, σ] using hF'
    | _ => simp at hCheck

theorem evalNatLog2_sound {env : Decls} {maxBytes : Nat} {t : Spec.Term} {n : Nat}
    (hBytes : 512 ≤ maxBytes)
    (hCheck : checkNatLog2 env = true)
    (ht : Spec.Term.Closed t)
    (he : EvalTo env maxBytes t (.nat n))
    (hnb : Spec.numBytes n ≤ maxBytes) :
    EvalTo env maxBytes (.app (.const ``Nat.log2 0) t) (.nat n.log2) := by
  have hRec := log2Rec_eval hBytes hCheck n ht ht he he (Nat.le_refl n) hnb
  unfold checkNatLog2 at hCheck
  cases hf : env.find? ``Nat.log2 with
  | none => simp [hf] at hCheck
  | some info =>
    rw [hf] at hCheck; dsimp only at hCheck
    rcases Bool.and_eq_true_iff.mp hCheck with ⟨hlp, hCheck⟩
    have hlvl : info.levelParams.length = 0 := by
      simp [List.isEmpty_iff.mp hlp]
    cases hinfo : info with
    | defnInfo d =>
      rw [hinfo] at hCheck; dsimp only at hCheck
      simp only [Bool.and_eq_true] at hCheck
      rcases hCheck with ⟨⟨⟨⟨hsafe, hbody⟩, _⟩, _⟩, _⟩
      have hValEq : Spec.term d.value =
          .lam (.app (.app (Spec.term log2RecExpr) (.var 0)) (.var 0)) := by
        have hfill := congrArg (Pattern.fill (fun _ => Spec.Term.stuck)) (Pattern.beq_eq_true hbody)
        simpa [log2RecPat, Pattern.fill_ofTerm, Pattern.fill] using hfill
      have hDef := (ValRep.reducesTo_defn (maxBytes := maxBytes) (hinfo ▸ hf)
        (fun _ => rfl) (hinfo ▸ hlvl) hsafe).app ht
      rw [hValEq] at hDef
      have hBody1 : Spec.Term.ClosedAt 1
          (.app (.app (Spec.term log2RecExpr) (.var 0)) (.var 0)) := by
        refine ⟨⟨(Spec.Term.closed_term log2RecExpr).mono (Nat.zero_le 1), ?_⟩, ?_⟩ <;>
          simp [Spec.Term.ClosedAt]
      have hBeta := ReducesTo.beta (env := env) (maxBytes := maxBytes) hBody1 ht
      have hSubst : Spec.subst (.app (.app (Spec.term log2RecExpr) (.var 0)) (.var 0)) t =
          Spec.Term.appList (Spec.term log2RecExpr) [t, t] := by
        simp [Spec.subst, Spec.Term.subst_closed (Spec.Term.closed_term log2RecExpr)]
      rw [hSubst] at hBeta
      exact (hDef.trans hBeta).evalTo hRec
    | _ => rw [hinfo] at hCheck; simp at hCheck

/-! ## 2. `Int` validation and soundness -/

def checkIntBranch (env : Decls) (assump : List Assumption) (fnName : Name)
    (argPats : List Pattern) (isNegSucc : Bool) (expected : NatExpr) : Bool :=
  let ctor := if isNegSucc then ``Int.negSucc else ``Int.ofNat
  match symWhnf env 512 assump 256 (.const fnName 0) argPats with
  | some (.ctor c [pInner]) =>
    c == ctor && symToNatExpr env 512 assump 256 256 pInner [] == some expected
  | _ => false

theorem checkIntBranch_sound {env : Decls} {maxBytes : Nat}
    {σ : Nat → Spec.Term} {ν : Nat → Nat} {assump : List Assumption}
    {fnName : Name} {argPats : List Pattern} {isNegSucc : Bool}
    {expected : NatExpr} {res : Nat}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hBytes : 512 ≤ maxBytes)
    (hargs : ∀ q ∈ argPats, q.closedAt 0 = true)
    (hBr : checkIntBranch env assump fnName argPats isNegSucc expected = true)
    (hHoles : expected.HolesOk env maxBytes σ ν)
    (hEval : expected.eval maxBytes ν = some res) :
    IntSpec env maxBytes (if isNegSucc then .negSucc res else .ofNat res)
      (Spec.Term.appList (.const fnName 0) (argPats.map (Pattern.fill σ))) := by
  unfold checkIntBranch at hBr
  dsimp only at hBr
  cases hw : symWhnf env 512 assump 256 (.const fnName 0) argPats with
  | none => simp [hw] at hBr
  | some sv =>
    rw [hw] at hBr
    have hsv := symWhnf_sound hσ hAssump hBytes rfl hargs hw
    cases sv with
    | ctor c fs =>
      match fs with
      | [pInner] =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hBr
        rcases hBr with ⟨hcEq, hSym⟩
        have hpInner0 : pInner.closedAt 0 = true := hsv.1 pInner (by simp)
        have heRes := symToNatExpr_sound hσ hAssump hBytes hpInner0
          (fun _ h => by simp at h) hSym hHoles hEval
        simp only [Pattern.fill_appList, Pattern.fill] at hsv heRes
        have hcGoal : Spec.Term.Closed
            (Spec.Term.appList (.const fnName 0) (argPats.map (Pattern.fill σ))) := by
          simpa [Pattern.fill_appList, Pattern.fill] using
            Pattern.fill_closedAt hσ (Pattern.closedAt_appList (f := .const fnName 0) rfl hargs)
        have hcInner : Spec.Term.Closed (pInner.fill σ) := Pattern.fill_closedAt hσ hpInner0
        cases isNegSucc <;> (subst hcEq; exact ⟨hcGoal, pInner.fill σ, hcInner, heRes, hsv.2⟩)
      | [] | _ :: _ :: _ => simp at hBr
    | _ => simp at hBr

def checkDecBranch (env : Decls) (assump : List Assumption) (fnName : Name)
    (argPats : List Pattern) (expected : Bool) : Bool :=
  match symWhnf env 512 assump 256 (.const fnName 0) argPats with
  | some (.ctor c [pBool, _]) =>
    c == ``Decidable.intro &&
    match symWhnf env 512 assump 256 pBool [] with
    | some (.ctor cb []) => cb == boolCtorName expected
    | _ => false
  | _ => false

theorem checkDecBranch_sound {env : Decls} {maxBytes : Nat}
    {σ : Nat → Spec.Term} {assump : List Assumption}
    {fnName : Name} {argPats : List Pattern} {expected : Bool}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hBytes : 512 ≤ maxBytes)
    (hargs : ∀ q ∈ argPats, q.closedAt 0 = true)
    (hBr : checkDecBranch env assump fnName argPats expected = true) :
    DecSpec env maxBytes expected
      (Spec.Term.appList (.const fnName 0) (argPats.map (Pattern.fill σ))) := by
  unfold checkDecBranch at hBr
  cases hw : symWhnf env 512 assump 256 (.const fnName 0) argPats with
  | none => simp [hw] at hBr
  | some sv =>
    rw [hw] at hBr
    have hsv := symWhnf_sound hσ hAssump hBytes rfl hargs hw
    cases sv with
    | ctor c fs =>
      match fs with
      | [pBool, pPf] =>
        dsimp only at hBr
        rcases Bool.and_eq_true_iff.mp hBr with ⟨hcEq, hBr2⟩
        have hc : c = ``Decidable.intro := beq_iff_eq.mp hcEq
        subst hc
        have hpB0 : pBool.closedAt 0 = true := hsv.1 pBool (by simp)
        have hpP0 : pPf.closedAt 0 = true := hsv.1 pPf (by simp)
        cases hwB : symWhnf env 512 assump 256 pBool [] with
        | none => simp [hwB] at hBr2
        | some svB =>
          rw [hwB] at hBr2
          have hsvB := symWhnf_sound hσ hAssump hBytes hpB0 (fun _ h => by simp at h) hwB
          cases svB with
          | ctor cb cfs =>
            match cfs with
            | [] =>
              have hcb : cb = boolCtorName expected := beq_iff_eq.mp hBr2
              subst hcb
              simp only [Pattern.fill_appList, Pattern.fill, List.map] at hsv hsvB
              have hcGoal : Spec.Term.Closed
                  (Spec.Term.appList (.const fnName 0) (argPats.map (Pattern.fill σ))) := by
                simpa [Pattern.fill_appList, Pattern.fill] using
                  Pattern.fill_closedAt hσ
                    (Pattern.closedAt_appList (f := .const fnName 0) rfl hargs)
              exact ⟨hcGoal, pBool.fill σ, pPf.fill σ, Pattern.fill_closedAt hσ hpB0,
                Pattern.fill_closedAt hσ hpP0, hsvB.2, hsv.2⟩
            | _ :: _ => simp at hBr2
          | _ => simp at hBr2
      | [] | [_] | _ :: _ :: _ :: _ => simp at hBr
    | _ => simp at hBr

def checkIntNegOfNat (env : Decls) : Bool :=
  checkIntBranch env [⟨.hole 0, .natZero⟩] ``Int.negOfNat [.hole 0] false (.lit 0) &&
  checkIntBranch env [⟨.hole 0, .natSucc 2⟩] ``Int.negOfNat [.hole 0] true (.hole 2)

theorem evalIntNegOfNat_sound {env : Decls} {maxBytes : Nat} {t : Spec.Term} {m : Nat}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntNegOfNat env = true)
    (ht : Spec.Term.Closed t) (he : EvalTo env maxBytes t (.nat m)) :
    IntSpec env maxBytes (Int.negOfNat m) (.app (.const ``Int.negOfNat 0) t) := by
  have ⟨h0, hS⟩ := Bool.and_eq_true_iff.mp hChk
  have hArgs0 : ∀ q ∈ [Pattern.hole 0], q.closedAt 0 = true := by simp [Pattern.closedAt]
  cases m with
  | zero =>
    let σ : Nat → Spec.Term := fun | 0 => t | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by intro i; dsimp [σ]; split <;> first | exact ht | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .natZero⟩] := by
      intro a ha; simp at ha; subst ha; exact he
    simpa [Int.negOfNat, Pattern.fill, σ] using
      checkIntBranch_sound (ν := fun _ => 0) hσ hAss hBytes hArgs0 h0 trivial rfl
  | succ k =>
    let σ : Nat → Spec.Term := fun | 0 => t | 2 => .lit (.natVal k) | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact ht | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .natSucc 2⟩] := by
      intro a ha; simp at ha; subst ha; exact ⟨k, rfl, he⟩
    let ν : Nat → Nat := fun | 2 => k | _ => 0
    have hH : (NatExpr.hole 2).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
    simpa [Int.negOfNat, Pattern.fill, σ] using
      checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hS hH (res := k) rfl

def checkIntSubNatNat (env : Decls) : Bool :=
  let subPat : Pattern := .app (.app (.const ``Nat.sub 0) (.hole 1)) (.hole 0)
  checkIntBranch env [⟨subPat, .natZero⟩]
    ``Int.subNatNat [.hole 0, .hole 1] false (.bin .sub (.hole 0) (.hole 1)) &&
  checkIntBranch env [⟨subPat, .natSucc 2⟩]
    ``Int.subNatNat [.hole 0, .hole 1] true (.hole 2)

theorem evalIntSubNatNat_sound {env : Decls} {maxBytes : Nat}
    {tM tN : Spec.Term} {m n : Nat}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntSubNatNat env = true)
    (hcM : Spec.Term.Closed tM) (hcN : Spec.Term.Closed tN)
    (heM : EvalTo env maxBytes tM (.nat m)) (heN : EvalTo env maxBytes tN (.nat n))
    (hnbM : Spec.numBytes m ≤ maxBytes) (hnbN : Spec.numBytes n ≤ maxBytes) :
    IntSpec env maxBytes (Int.subNatNat m n)
      (Spec.Term.appList (.const ``Int.subNatNat 0) [tM, tN]) := by
  have ⟨h0, hS⟩ := Bool.and_eq_true_iff.mp hChk
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  have hnbNM : Spec.numBytes (n - m) ≤ maxBytes :=
    Nat.le_trans (numBytes_mono (Nat.sub_le n m)) hnbN
  have heNM : EvalTo env maxBytes (.app (.app (.const ``Nat.sub 0) tN) tM) (.nat (n - m)) :=
    NatArithOp.eval_sound .sub heN heM (by simp [NatArithOp.eval, hnbNM])
  unfold Int.subNatNat
  cases hnm : n - m with
  | zero =>
    rw [hnm] at heNM
    let σ : Nat → Spec.Term := fun | 0 => tM | 1 => tN | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact hcM | exact hcN | trivial
    have hAss : AssumptionsHold env maxBytes σ
        [⟨.app (.app (.const ``Nat.sub 0) (.hole 1)) (.hole 0), .natZero⟩] := by
      intro a ha; simp at ha; subst ha
      dsimp [SymVal.Holds, Pattern.fill, σ]; exact heNM
    let ν : Nat → Nat := fun | 0 => m | 1 => n | _ => 0
    have hnbMN : Spec.numBytes (m - n) ≤ maxBytes :=
      Nat.le_trans (numBytes_mono (Nat.sub_le m n)) hnbM
    have hEv : (NatExpr.bin .sub (.hole 0) (.hole 1)).eval maxBytes ν = some (m - n) := by
      simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbMN, bind, Option.bind]
    have hHoles : (NatExpr.bin .sub (.hole 0) (.hole 1)).HolesOk env maxBytes σ ν := ⟨heM, heN⟩
    simpa [Pattern.fill, σ] using
      checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 h0 hHoles hEv
  | succ k =>
    rw [hnm] at heNM
    let σ : Nat → Spec.Term := fun | 0 => tM | 1 => tN | 2 => .lit (.natVal k) | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact hcM | exact hcN | trivial
    have hAss : AssumptionsHold env maxBytes σ
        [⟨.app (.app (.const ``Nat.sub 0) (.hole 1)) (.hole 0), .natSucc 2⟩] := by
      intro a ha; simp at ha; subst ha; exact ⟨k, rfl, by simpa [Pattern.fill, σ] using heNM⟩
    let ν : Nat → Nat := fun | 2 => k | _ => 0
    have hH : (NatExpr.hole 2).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
    simpa [Pattern.fill, σ] using
      checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hS hH (res := k) rfl

def checkIntNeg (env : Decls) : Bool :=
  checkIntBranch env [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩, ⟨.hole 1, .natZero⟩]
    ``Int.neg [.hole 0] false (.lit 0) &&
  checkIntBranch env [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩, ⟨.hole 1, .natSucc 2⟩]
    ``Int.neg [.hole 0] true (.hole 2) &&
  checkIntBranch env [⟨.hole 0, .ctor ``Int.negSucc [.hole 1]⟩]
    ``Int.neg [.hole 0] false (.succ (.hole 1))

theorem evalIntNeg_sound {env : Decls} {maxBytes : Nat} {t : Spec.Term} {a : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntNeg env = true)
    (ha : IntSpec env maxBytes a t) (hOk : Scalar.intOk maxBytes a = true) :
    IntSpec env maxBytes (-a) (.app (.const ``Int.neg 0) t) := by
  rcases Bool.and_eq_true_iff.mp hChk with ⟨h12, hNegS⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hOf0, hOfS⟩
  have hArgs0 : ∀ q ∈ [Pattern.hole 0], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC1 : ∀ q ∈ [Pattern.hole 1], q.closedAt 0 = true := by simp [Pattern.closedAt]
  cases a with
  | ofNat m =>
    obtain ⟨ht, t₀, hc₀, he₀, he⟩ := ha
    cases m with
    | zero =>
      let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩, ⟨.hole 1, .natZero⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
        · exact he₀
      simpa [Pattern.fill, σ] using
        checkIntBranch_sound (ν := fun _ => 0) hσ hAss hBytes hArgs0 hOf0 trivial rfl
    | succ k =>
      let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | 2 => .lit (.natVal k) | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩, ⟨.hole 1, .natSucc 2⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
        · exact ⟨k, rfl, he₀⟩
      let ν : Nat → Nat := fun | 2 => k | _ => 0
      have hH : (NatExpr.hole 2).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
      change IntSpec env maxBytes (.negSucc k) _
      simpa [Pattern.fill, σ] using
        checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hOfS hH (res := k) rfl
  | negSucc m =>
    obtain ⟨ht, t₀, hc₀, he₀, he⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hOk
    let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .ctor ``Int.negSucc [.hole 1]⟩] := by
      intro x hx; simp at hx; subst hx; exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
    let ν : Nat → Nat := fun | 1 => m | _ => 0
    have hH : (NatExpr.succ (.hole 1)).HolesOk env maxBytes σ ν := he₀
    have hEv : (NatExpr.succ (.hole 1)).eval maxBytes ν = some (m + 1) := by
      simp [NatExpr.eval, bind, Option.bind, ν, hOk.2, bind, Option.bind]
    change IntSpec env maxBytes (.ofNat (m + 1)) _
    simpa [Pattern.fill, σ] using
      checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNegS hH hEv

def checkIntNatAbs (env : Decls) : Bool :=
  (symToNatExpr env 512 [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩] 48 48
    (.const ``Int.natAbs 0) [.hole 0] == some (.hole 1)) &&
  (symToNatExpr env 512 [⟨.hole 0, .ctor ``Int.negSucc [.hole 1]⟩] 48 48
    (.const ``Int.natAbs 0) [.hole 0] == some (.succ (.hole 1)))

theorem evalIntNatAbs_sound {env : Decls} {maxBytes : Nat} {t : Spec.Term} {a : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntNatAbs env = true)
    (ha : IntSpec env maxBytes a t) (hOk : Scalar.intOk maxBytes a = true) :
    EvalTo env maxBytes (.app (.const ``Int.natAbs 0) t) (.nat a.natAbs) := by
  rcases Bool.and_eq_true_iff.mp hChk with ⟨hP, hN⟩
  have hP' := beq_iff_eq.mp hP
  have hN' := beq_iff_eq.mp hN
  have hArgs0 : ∀ q ∈ [Pattern.hole 0], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC1 : ∀ q ∈ [Pattern.hole 1], q.closedAt 0 = true := by simp [Pattern.closedAt]
  cases a with
  | ofNat m =>
    obtain ⟨ht, t₀, hc₀, he₀, he⟩ := ha
    let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩] := by
      intro x hx; simp at hx; subst hx; exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
    let ν : Nat → Nat := fun | 1 => m | _ => 0
    have hHP : (NatExpr.hole 1).HolesOk env maxBytes σ ν := he₀
    simpa [Pattern.fill_appList, Pattern.fill, σ] using
      symToNatExpr_sound hσ hAss hBytes (p := .const ``Int.natAbs 0) rfl hArgs0 hP' hHP (res := m) rfl
  | negSucc m =>
    obtain ⟨ht, t₀, hc₀, he₀, he⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hOk
    let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .ctor ``Int.negSucc [.hole 1]⟩] := by
      intro x hx; simp at hx; subst hx; exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
    let ν : Nat → Nat := fun | 1 => m | _ => 0
    have hHN : (NatExpr.succ (.hole 1)).HolesOk env maxBytes σ ν := he₀
    have hEv : (NatExpr.succ (.hole 1)).eval maxBytes ν = some (m + 1) := by
      simp [NatExpr.eval, bind, Option.bind, ν, hOk.2, bind, Option.bind]
    simpa [Pattern.fill_appList, Pattern.fill, σ] using
      symToNatExpr_sound hσ hAss hBytes (p := .const ``Int.natAbs 0) rfl hArgs0 hN' hHN hEv

def checkIntToNat (env : Decls) : Bool :=
  (symToNatExpr env 512 [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩] 48 48
    (.const ``Int.toNat 0) [.hole 0] == some (.hole 1)) &&
  (symToNatExpr env 512 [⟨.hole 0, .ctor ``Int.negSucc [.hole 1]⟩] 48 48
    (.const ``Int.toNat 0) [.hole 0] == some (.lit 0))

theorem evalIntToNat_sound {env : Decls} {maxBytes : Nat} {t : Spec.Term} {a : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntToNat env = true)
    (ha : IntSpec env maxBytes a t) :
    EvalTo env maxBytes (.app (.const ``Int.toNat 0) t) (.nat a.toNat) := by
  rcases Bool.and_eq_true_iff.mp hChk with ⟨hP, hN⟩
  have hP' := beq_iff_eq.mp hP
  have hN' := beq_iff_eq.mp hN
  have hArgs0 : ∀ q ∈ [Pattern.hole 0], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC1 : ∀ q ∈ [Pattern.hole 1], q.closedAt 0 = true := by simp [Pattern.closedAt]
  cases a with
  | ofNat m =>
    obtain ⟨ht, t₀, hc₀, he₀, he⟩ := ha
    let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩] := by
      intro x hx; simp at hx; subst hx; exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
    let ν : Nat → Nat := fun | 1 => m | _ => 0
    have hHP : (NatExpr.hole 1).HolesOk env maxBytes σ ν := he₀
    simpa [Pattern.fill_appList, Pattern.fill, σ] using
      symToNatExpr_sound hσ hAss hBytes (p := .const ``Int.toNat 0) rfl hArgs0 hP' hHP (res := m) rfl
  | negSucc m =>
    obtain ⟨ht, t₀, hc₀, _, he⟩ := ha
    let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .ctor ``Int.negSucc [.hole 1]⟩] := by
      intro x hx; simp at hx; subst hx; exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
    simpa [Pattern.fill_appList, Pattern.fill, σ] using
      symToNatExpr_sound (ν := fun _ => 0) hσ hAss hBytes (p := .const ``Int.toNat 0) rfl
        hArgs0 hN' trivial (res := 0) rfl

def checkIntDecNonneg (env : Decls) : Bool :=
  checkDecBranch env [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩] ``Int.decNonneg [.hole 0] true &&
  checkDecBranch env [⟨.hole 0, .ctor ``Int.negSucc [.hole 1]⟩] ``Int.decNonneg [.hole 0] false

theorem evalIntDecNonneg_sound {env : Decls} {maxBytes : Nat} {t : Spec.Term} {a : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntDecNonneg env = true)
    (ha : IntSpec env maxBytes a t) :
    DecSpec env maxBytes (decide (0 ≤ a)) (.app (.const ``Int.decNonneg 0) t) := by
  rcases Bool.and_eq_true_iff.mp hChk with ⟨hP, hN⟩
  have hArgs0 : ∀ q ∈ [Pattern.hole 0], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC1 : ∀ q ∈ [Pattern.hole 1], q.closedAt 0 = true := by simp [Pattern.closedAt]
  cases a with
  | ofNat m =>
    obtain ⟨ht, t₀, hc₀, _, he⟩ := ha
    let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .ctor ``Int.ofNat [.hole 1]⟩] := by
      intro x hx; simp at hx; subst hx; exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
    have hdec : decide (0 ≤ Int.ofNat m) = true := by
      simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
    rw [hdec]
    simpa [Pattern.fill, σ] using checkDecBranch_sound hσ hAss hBytes hArgs0 hP
  | negSucc m =>
    obtain ⟨ht, t₀, hc₀, _, he⟩ := ha
    let σ : Nat → Spec.Term := fun | 0 => t | 1 => t₀ | _ => .stuck
    have hσ : ∀ i, Spec.Term.Closed (σ i) := by
      intro i; dsimp [σ]; split <;> first | exact ht | exact hc₀ | trivial
    have hAss : AssumptionsHold env maxBytes σ [⟨.hole 0, .ctor ``Int.negSucc [.hole 1]⟩] := by
      intro x hx; simp at hx; subst hx; exact ⟨hC1, by simpa [Pattern.fill, σ] using he⟩
    have hdec : decide (0 ≤ Int.negSucc m) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hdec]
    simpa [Pattern.fill, σ] using checkDecBranch_sound hσ hAss hBytes hArgs0 hN

def checkIntAdd (env : Decls) : Bool :=
  let succ3 := Pattern.app (.const ``Nat.succ 0) (.hole 3)
  let succ2 := Pattern.app (.const ``Nat.succ 0) (.hole 2)
  let subPN := Pattern.app (.app (.const ``Nat.sub 0) succ3) (.hole 2)
  let subNP := Pattern.app (.app (.const ``Nat.sub 0) succ2) (.hole 3)
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩]
    ``Int.add [.hole 0, .hole 1] false (.bin .add (.hole 2) (.hole 3)) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨subPN, .natZero⟩]
    ``Int.add [.hole 0, .hole 1] false (.bin .sub (.hole 2) (.succ (.hole 3))) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨subPN, .natSucc 4⟩]
    ``Int.add [.hole 0, .hole 1] true (.hole 4) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨subNP, .natZero⟩]
    ``Int.add [.hole 0, .hole 1] false (.bin .sub (.hole 3) (.succ (.hole 2))) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨subNP, .natSucc 4⟩]
    ``Int.add [.hole 0, .hole 1] true (.hole 4) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩]
    ``Int.add [.hole 0, .hole 1] true (.succ (.bin .add (.hole 2) (.hole 3)))

theorem evalIntAdd_sound {env : Decls} {maxBytes : Nat} {tA tB : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntAdd env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB)
    (hokA : Scalar.intOk maxBytes a = true) (hokB : Scalar.intOk maxBytes b = true)
    (hMid : Scalar.natOk maxBytes (a.natAbs + b.natAbs + 1) = true) :
    IntSpec env maxBytes (a + b) (Spec.Term.appList (.const ``Int.add 0) [tA, tB]) := by
  unfold checkIntAdd at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hPP, hPN0⟩, hPNS⟩, hNP0⟩, hNPS⟩, hNN⟩
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  have hC2 : ∀ q ∈ [Pattern.hole 2], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC3 : ∀ q ∈ [Pattern.hole 3], q.closedAt 0 = true := by simp [Pattern.closedAt]
  simp only [Scalar.natOk, decide_eq_true_eq] at hMid
  have hSuccEv : ∀ {t : Spec.Term} {m : Nat}, EvalTo env maxBytes t (.nat m) →
      Spec.numBytes (m + 1) ≤ maxBytes →
      EvalTo env maxBytes (.app (.const ``Nat.succ 0) t) (.nat (m + 1)) := by
    intro t m ⟨f, hf⟩ hnb
    exact ⟨f + 2, by simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hf,
      Spec.numeral, hnb, bind, Option.bind]⟩
  cases a with
  | ofNat m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, decide_eq_true_eq] at hokA
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hnbAdd : Spec.numBytes (m + n) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (by simp [Int.natAbs] at hMid ⊢)) hMid
      let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
      have hEv : (NatExpr.bin .add (.hole 2) (.hole 3)).eval maxBytes ν = some (m + n) := by
        simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbAdd]
      change IntSpec env maxBytes (.ofNat (m + n)) _
      simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPP ⟨heM, heN⟩ hEv
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokB
      have heN1 := hSuccEv heN hokB.2
      have hnbSub1 : Spec.numBytes ((n + 1) - m) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.sub_le _ _)) hokB.2
      have heSub := NatArithOp.eval_sound .sub heN1 heM (by simp [NatArithOp.eval, hnbSub1]; rfl)
      change IntSpec env maxBytes (Int.subNatNat m (n + 1)) _
      unfold Int.subNatNat
      cases hnm : (n + 1) - m with
      | zero =>
        rw [hnm] at heSub
        let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.sub 0) (.app (.const ``Nat.succ 0) (.hole 3))) (.hole 2),
              .natZero⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · simpa [SymVal.Holds, Pattern.fill, σ, NatArithOp.constName] using heSub
        have hnbDiff : Spec.numBytes (m - (n + 1)) ≤ maxBytes :=
          Nat.le_trans (numBytes_mono (Nat.sub_le _ _)) hokA
        let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
        have hEv : (NatExpr.bin .sub (.hole 2) (.succ (.hole 3))).eval maxBytes ν =
            some (m - (n + 1)) := by
          simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hokB.2, hnbDiff]
        simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPN0 ⟨heM, heN⟩ hEv
      | succ k =>
        rw [hnm] at heSub
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 4 => .lit (.natVal k) | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.sub 0) (.app (.const ``Nat.succ 0) (.hole 3))) (.hole 2),
              .natSucc 4⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨k, rfl, by simpa [Pattern.fill, σ, NatArithOp.constName] using heSub⟩
        let ν : Nat → Nat := fun | 4 => k | _ => 0
        have hH : (NatExpr.hole 4).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPNS hH (res := k) rfl
  | negSucc m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokA
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, decide_eq_true_eq] at hokB
      have heM1 := hSuccEv heM hokA.2
      have hnbSub1 : Spec.numBytes ((m + 1) - n) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.sub_le _ _)) hokA.2
      have heSub := NatArithOp.eval_sound .sub heM1 heN (by simp [NatArithOp.eval, hnbSub1]; rfl)
      change IntSpec env maxBytes (Int.subNatNat n (m + 1)) _
      unfold Int.subNatNat
      cases hmn : (m + 1) - n with
      | zero =>
        rw [hmn] at heSub
        let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.sub 0) (.app (.const ``Nat.succ 0) (.hole 2))) (.hole 3),
              .natZero⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · simpa [SymVal.Holds, Pattern.fill, σ, NatArithOp.constName] using heSub
        have hnbDiff : Spec.numBytes (n - (m + 1)) ≤ maxBytes :=
          Nat.le_trans (numBytes_mono (Nat.sub_le _ _)) hokB
        let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
        have hEv : (NatExpr.bin .sub (.hole 3) (.succ (.hole 2))).eval maxBytes ν =
            some (n - (m + 1)) := by
          simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hokA.2, hnbDiff]
        simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNP0 ⟨heN, heM⟩ hEv
      | succ k =>
        rw [hmn] at heSub
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 4 => .lit (.natVal k) | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.sub 0) (.app (.const ``Nat.succ 0) (.hole 2))) (.hole 3),
              .natSucc 4⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨k, rfl, by simpa [Pattern.fill, σ, NatArithOp.constName] using heSub⟩
        let ν : Nat → Nat := fun | 4 => k | _ => 0
        have hH : (NatExpr.hole 4).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNPS hH (res := k) rfl
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hnb1 : Spec.numBytes (m + n) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (by simp [Int.natAbs] at hMid ⊢; omega)) hMid
      have hnb2 : Spec.numBytes ((m + n) + 1) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (by simp [Int.natAbs] at hMid ⊢; omega)) hMid
      let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
      have hEv : (NatExpr.succ (.bin .add (.hole 2) (.hole 3))).eval maxBytes ν =
          some ((m + n) + 1) := by
        simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnb1, hnb2]
      change IntSpec env maxBytes (.negSucc ((m + n) + 1)) _
      simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNN ⟨heM, heN⟩ hEv

def checkIntSub (env : Decls) : Bool :=
  match symHeadStep env [``Int.add] 64 (.const ``Int.sub 0) [.hole 0, .hole 1] with
  | .app (.app (.const addN 0) (.hole 0)) pNeg =>
    addN == ``Int.add &&
    symHeadStep env [``Int.neg] 64 pNeg [] == .app (.const ``Int.neg 0) (.hole 1)
  | _ => false

theorem intOk_neg {limit : Nat} {b : Int} (h : Scalar.intOk limit b = true) :
    Scalar.intOk limit (-b) = true := by
  cases b with
  | ofNat n =>
    cases n with
    | zero => exact h
    | succ k =>
      simp only [Scalar.intOk, Scalar.natOk, decide_eq_true_eq] at h
      have hk : Spec.numBytes k ≤ limit := Nat.le_trans (numBytes_mono (Nat.le_succ k)) h
      change (Scalar.natOk limit k && Scalar.natOk limit (k + 1)) = true
      simp [Scalar.natOk, hk, h]
  | negSucc k =>
    simp only [Scalar.intOk, Bool.and_eq_true] at h
    exact h.2

theorem evalIntSub_sound {env : Decls} {maxBytes : Nat} {tA tB : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes)
    (hSub : checkIntSub env = true) (hAdd : checkIntAdd env = true) (hNeg : checkIntNeg env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB)
    (hokA : Scalar.intOk maxBytes a = true) (hokB : Scalar.intOk maxBytes b = true)
    (hMid : Scalar.natOk maxBytes (a.natAbs + b.natAbs + 1) = true) :
    IntSpec env maxBytes (a - b) (Spec.Term.appList (.const ``Int.sub 0) [tA, tB]) := by
  unfold checkIntSub at hSub
  let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | _ => .stuck
  have hσ : ∀ i, Spec.Term.Closed (σ i) := by
    intro i; dsimp [σ]; split <;> first | exact ha.closed | exact hb.closed | trivial
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  obtain ⟨hc1, hRed1⟩ := symHeadStep_sound [``Int.add] hσ hBytes 64 (p := .const ``Int.sub 0) rfl hArgs0
  cases hs1 : symHeadStep env [``Int.add] 64 (.const ``Int.sub 0) [.hole 0, .hole 1] with
  | app f pNeg =>
    rw [hs1] at hSub hc1 hRed1
    cases f with
    | app fn p0 =>
      cases fn with
      | const addN u0 =>
        cases u0 with
        | zero =>
          cases p0 with
          | hole id0 =>
            cases id0 with
            | zero =>
              rcases Bool.and_eq_true_iff.mp hSub with ⟨hAddN, hNegStep0⟩
              have hAddNEq := beq_iff_eq.mp hAddN
              subst hAddNEq
              have hNegStep := Pattern.beq_eq_true hNegStep0
              have hpNeg0 : pNeg.closedAt 0 = true := by
                simp only [Pattern.closedAt, Bool.and_eq_true] at hc1; exact hc1.2
              obtain ⟨_, hRed2⟩ := symHeadStep_sound [``Int.neg] hσ hBytes 64 hpNeg0
                (args := []) (fun _ h => nomatch h)
              rw [hNegStep] at hRed2
              simp only [Pattern.fill_appList, Pattern.fill, σ] at hRed2
              have hNegSpec : IntSpec env maxBytes (-b) (pNeg.fill σ) :=
                (evalIntNeg_sound hBytes hNeg hb hokB).of_reducesTo hRed2
              have hMid' : Scalar.natOk maxBytes (a.natAbs + (-b).natAbs + 1) = true := by
                rwa [Int.natAbs_neg]
              have hAddSpec := evalIntAdd_sound hBytes hAdd ha hNegSpec hokA (intOk_neg hokB) hMid'
              simp only [Pattern.fill_appList, List.map, Pattern.fill, σ] at hRed1
              exact hAddSpec.of_reducesTo hRed1
            | succ _ => simp at hSub
          | _ => simp at hSub
        | succ _ => simp at hSub
      | _ => simp at hSub
    | _ => simp at hSub
  | _ => rw [hs1] at hSub; simp at hSub

def checkIntMul (env : Decls) : Bool :=
  let mulPN := Pattern.app (.app (.const ``Nat.mul 0) (.hole 2))
    (.app (.const ``Nat.succ 0) (.hole 3))
  let mulNP := Pattern.app (.app (.const ``Nat.mul 0)
    (.app (.const ``Nat.succ 0) (.hole 2))) (.hole 3)
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩]
    ``Int.mul [.hole 0, .hole 1] false (.bin .mul (.hole 2) (.hole 3)) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨mulPN, .natZero⟩]
    ``Int.mul [.hole 0, .hole 1] false (.lit 0) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨mulPN, .natSucc 4⟩]
    ``Int.mul [.hole 0, .hole 1] true (.hole 4) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨mulNP, .natZero⟩]
    ``Int.mul [.hole 0, .hole 1] false (.lit 0) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨mulNP, .natSucc 4⟩]
    ``Int.mul [.hole 0, .hole 1] true (.hole 4) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩]
    ``Int.mul [.hole 0, .hole 1] false (.bin .mul (.succ (.hole 2)) (.succ (.hole 3)))

theorem evalIntMul_sound {env : Decls} {maxBytes : Nat} {tA tB : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntMul env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB)
    (hokA : Scalar.intOk maxBytes a = true) (hokB : Scalar.intOk maxBytes b = true)
    (hMid : Scalar.natOk maxBytes (a.natAbs * b.natAbs) = true) :
    IntSpec env maxBytes (a * b) (Spec.Term.appList (.const ``Int.mul 0) [tA, tB]) := by
  unfold checkIntMul at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hPP, hPN0⟩, hPNS⟩, hNP0⟩, hNPS⟩, hNN⟩
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  have hC2 : ∀ q ∈ [Pattern.hole 2], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC3 : ∀ q ∈ [Pattern.hole 3], q.closedAt 0 = true := by simp [Pattern.closedAt]
  simp only [Scalar.natOk, decide_eq_true_eq] at hMid
  have hSuccEv : ∀ {t : Spec.Term} {m : Nat}, EvalTo env maxBytes t (.nat m) →
      Spec.numBytes (m + 1) ≤ maxBytes →
      EvalTo env maxBytes (.app (.const ``Nat.succ 0) t) (.nat (m + 1)) := by
    intro t m ⟨f, hf⟩ hnb
    exact ⟨f + 2, by simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hf,
      Spec.numeral, hnb, bind, Option.bind]⟩
  cases a with
  | ofNat m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
      have hEv : (NatExpr.bin .mul (.hole 2) (.hole 3)).eval maxBytes ν = some (m * n) := by
        simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν]
        simpa [Int.natAbs] using hMid
      change IntSpec env maxBytes (.ofNat (m * n)) _
      simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPP ⟨heM, heN⟩ hEv
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokB
      have heN1 := hSuccEv heN hokB.2
      have hnbProd : Spec.numBytes (m * (n + 1)) ≤ maxBytes := by simpa [Int.natAbs] using hMid
      have heProd := NatArithOp.eval_sound .mul heM heN1 (by simp [NatArithOp.eval, hnbProd]; rfl)
      change IntSpec env maxBytes (Int.negOfNat (m * (n + 1))) _
      unfold Int.negOfNat
      cases hpr : m * (n + 1) with
      | zero =>
        rw [hpr] at heProd
        let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.mul 0) (.hole 2)) (.app (.const ``Nat.succ 0) (.hole 3)),
              .natZero⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · simpa [SymVal.Holds, Pattern.fill, σ, NatArithOp.constName] using heProd
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := fun _ => 0) hσ hAss hBytes hArgs0 hPN0 trivial rfl
      | succ k =>
        rw [hpr] at heProd
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 4 => .lit (.natVal k) | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.mul 0) (.hole 2)) (.app (.const ``Nat.succ 0) (.hole 3)),
              .natSucc 4⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨k, rfl, by simpa [Pattern.fill, σ, NatArithOp.constName] using heProd⟩
        let ν : Nat → Nat := fun | 4 => k | _ => 0
        have hH : (NatExpr.hole 4).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPNS hH (res := k) rfl
  | negSucc m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokA
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      have heM1 := hSuccEv heM hokA.2
      have hnbProd : Spec.numBytes ((m + 1) * n) ≤ maxBytes := by simpa [Int.natAbs] using hMid
      have heProd := NatArithOp.eval_sound .mul heM1 heN (by simp [NatArithOp.eval, hnbProd]; rfl)
      change IntSpec env maxBytes (Int.negOfNat ((m + 1) * n)) _
      unfold Int.negOfNat
      cases hpr : (m + 1) * n with
      | zero =>
        rw [hpr] at heProd
        let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.mul 0) (.app (.const ``Nat.succ 0) (.hole 2))) (.hole 3),
              .natZero⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · simpa [SymVal.Holds, Pattern.fill, σ, NatArithOp.constName] using heProd
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := fun _ => 0) hσ hAss hBytes hArgs0 hNP0 trivial rfl
      | succ k =>
        rw [hpr] at heProd
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 4 => .lit (.natVal k) | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.mul 0) (.app (.const ``Nat.succ 0) (.hole 2))) (.hole 3),
              .natSucc 4⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨k, rfl, by simpa [Pattern.fill, σ, NatArithOp.constName] using heProd⟩
        let ν : Nat → Nat := fun | 4 => k | _ => 0
        have hH : (NatExpr.hole 4).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNPS hH (res := k) rfl
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokB
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hnbProd : Spec.numBytes ((m + 1) * (n + 1)) ≤ maxBytes := by
        simpa [Int.natAbs] using hMid
      let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
      have hEv : (NatExpr.bin .mul (.succ (.hole 2)) (.succ (.hole 3))).eval maxBytes ν =
          some ((m + 1) * (n + 1)) := by
        simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hokA.2, hokB.2, hnbProd]
      change IntSpec env maxBytes (.ofNat ((m + 1) * (n + 1))) _
      simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNN ⟨heM, heN⟩ hEv

def checkIntEdiv (env : Decls) : Bool :=
  let divPN := Pattern.app (.app (.const ``Nat.div 0) (.hole 2))
    (.app (.const ``Nat.succ 0) (.hole 3))
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩]
    ``Int.ediv [.hole 0, .hole 1] false (.bin .div (.hole 2) (.hole 3)) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨divPN, .natZero⟩]
    ``Int.ediv [.hole 0, .hole 1] false (.lit 0) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨divPN, .natSucc 4⟩]
    ``Int.ediv [.hole 0, .hole 1] true (.hole 4) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨.hole 3, .natZero⟩]
    ``Int.ediv [.hole 0, .hole 1] false (.lit 0) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨.hole 3, .natSucc 4⟩]
    ``Int.ediv [.hole 0, .hole 1] true (.bin .div (.hole 2) (.succ (.hole 4))) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩]
    ``Int.ediv [.hole 0, .hole 1] false (.succ (.bin .div (.hole 2) (.succ (.hole 3))))

theorem evalIntEdiv_sound {env : Decls} {maxBytes : Nat} {tA tB : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntEdiv env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB)
    (hokA : Scalar.intOk maxBytes a = true) (hokB : Scalar.intOk maxBytes b = true) :
    IntSpec env maxBytes (Int.ediv a b) (Spec.Term.appList (.const ``Int.ediv 0) [tA, tB]) := by
  unfold checkIntEdiv at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hPP, hPN0⟩, hPNS⟩, hNP0⟩, hNPS⟩, hNN⟩
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  have hC2 : ∀ q ∈ [Pattern.hole 2], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC3 : ∀ q ∈ [Pattern.hole 3], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hSuccEv : ∀ {t : Spec.Term} {m : Nat}, EvalTo env maxBytes t (.nat m) →
      Spec.numBytes (m + 1) ≤ maxBytes →
      EvalTo env maxBytes (.app (.const ``Nat.succ 0) t) (.nat (m + 1)) := by
    intro t m ⟨f, hf⟩ hnb
    exact ⟨f + 2, by simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hf,
      Spec.numeral, hnb, bind, Option.bind]⟩
  cases a with
  | ofNat m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, decide_eq_true_eq] at hokA
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hnbD : Spec.numBytes (m / n) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.div_le_self m n)) hokA
      let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
      have hEv : (NatExpr.bin .div (.hole 2) (.hole 3)).eval maxBytes ν = some (m / n) := by
        simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbD]
      change IntSpec env maxBytes (.ofNat (m / n)) _
      simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPP ⟨heM, heN⟩ hEv
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokB
      have heN1 := hSuccEv heN hokB.2
      have hnbD : Spec.numBytes (m / (n + 1)) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.div_le_self m _)) hokA
      have heDiv := NatArithOp.eval_sound .div heM heN1 (by simp [NatArithOp.eval, hnbD]; rfl)
      change IntSpec env maxBytes (Int.negOfNat (m / (n + 1))) _
      unfold Int.negOfNat
      cases hq : m / (n + 1) with
      | zero =>
        rw [hq] at heDiv
        let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.div 0) (.hole 2)) (.app (.const ``Nat.succ 0) (.hole 3)),
              .natZero⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · simpa [SymVal.Holds, Pattern.fill, σ, NatArithOp.constName] using heDiv
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := fun _ => 0) hσ hAss hBytes hArgs0 hPN0 trivial rfl
      | succ k =>
        rw [hq] at heDiv
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 4 => .lit (.natVal k) | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.div 0) (.hole 2)) (.app (.const ``Nat.succ 0) (.hole 3)),
              .natSucc 4⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨k, rfl, by simpa [Pattern.fill, σ, NatArithOp.constName] using heDiv⟩
        let ν : Nat → Nat := fun | 4 => k | _ => 0
        have hH : (NatExpr.hole 4).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPNS hH (res := k) rfl
  | negSucc m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokA
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, decide_eq_true_eq] at hokB
      cases n with
      | zero =>
        let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
             ⟨.hole 3, .natZero⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact heN
        change IntSpec env maxBytes (.ofNat 0) _
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := fun _ => 0) hσ hAss hBytes hArgs0 hNP0 trivial rfl
      | succ k =>
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 4 => .lit (.natVal k) | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
             ⟨.hole 3, .natSucc 4⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨k, rfl, heN⟩
        have hnbD : Spec.numBytes (m / (k + 1)) ≤ maxBytes :=
          Nat.le_trans (numBytes_mono (Nat.div_le_self m _)) hokA.1
        let ν : Nat → Nat := fun | 2 => m | 4 => k | _ => 0
        have hEv : (NatExpr.bin .div (.hole 2) (.succ (.hole 4))).eval maxBytes ν =
            some (m / (k + 1)) := by
          simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hokB, hnbD]
        change IntSpec env maxBytes (.negSucc (m / (k + 1))) _
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNPS ⟨heM, ⟨1, rfl⟩⟩ hEv
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokB
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hnbD : Spec.numBytes (m / (n + 1)) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.div_le_self m _)) hokA.1
      have hnbD1 : Spec.numBytes ((m / (n + 1)) + 1) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.succ_le_succ (Nat.div_le_self m _))) hokA.2
      let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
      have hEv : (NatExpr.succ (.bin .div (.hole 2) (.succ (.hole 3)))).eval maxBytes ν =
          some ((m / (n + 1)) + 1) := by
        simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hokB.2, hnbD, hnbD1]
      change IntSpec env maxBytes (.ofNat ((m / (n + 1)) + 1)) _
      simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNN ⟨heM, heN⟩ hEv

def checkIntDivExact (env : Decls) : Bool :=
  symHeadStep env [``Int.ediv] 64 (.const ``Int.divExact 0) [.hole 0, .hole 1, .hole 2] ==
    Pattern.appList (.const ``Int.ediv 0) [.hole 0, .hole 1]

theorem evalIntDivExact_sound {env : Decls} {maxBytes : Nat}
    {tA tB tH : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes)
    (hDE : checkIntDivExact env = true) (hEd : checkIntEdiv env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB)
    (hcH : Spec.Term.Closed tH)
    (hokA : Scalar.intOk maxBytes a = true) (hokB : Scalar.intOk maxBytes b = true) :
    IntSpec env maxBytes (Int.ediv a b)
      (Spec.Term.appList (.const ``Int.divExact 0) [tA, tB, tH]) := by
  let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tH | _ => .stuck
  have hσ : ∀ i, Spec.Term.Closed (σ i) := by
    intro i; dsimp [σ]; split <;> first | exact ha.closed | exact hb.closed | exact hcH | trivial
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1, Pattern.hole 2], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> rfl
  obtain ⟨_, hRed⟩ := symHeadStep_sound [``Int.ediv] hσ hBytes 64 (p := .const ``Int.divExact 0) rfl hArgs0
  rw [Pattern.beq_eq_true hDE] at hRed
  simp only [Pattern.fill_appList, List.map, Pattern.fill, σ] at hRed
  exact (evalIntEdiv_sound hBytes hEd ha hb hokA hokB).of_reducesTo hRed

def checkIntEmod (env : Decls) : Bool :=
  let succ3 := Pattern.app (.const ``Nat.succ 0) (.hole 3)
  let succ5 := Pattern.app (.const ``Nat.succ 0) (.hole 5)
  let rawModNP := Pattern.app (.app (.const ``Nat.mod 0) (.hole 2)) (.hole 3)
  let rawModNN := Pattern.app (.app (.const ``Nat.mod 0) (.hole 2)) succ3
  let baseNP : List Assumption :=
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨.hole 2, .natHole 2⟩, ⟨.hole 3, .natHole 3⟩,
     ⟨rawModNP, .natHole 5⟩, ⟨succ5, .natHoleSucc 5⟩]
  let baseNN : List Assumption :=
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨.hole 2, .natHole 2⟩, ⟨.hole 3, .natHole 3⟩, ⟨succ3, .natHoleSucc 3⟩,
     ⟨rawModNN, .natHole 5⟩, ⟨succ5, .natHoleSucc 5⟩]
  let subNP := Pattern.app (.app (.const ``Nat.sub 0) succ5) (.hole 3)
  let subNN := Pattern.app (.app (.const ``Nat.sub 0) succ5) succ3
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩]
    ``Int.emod [.hole 0, .hole 1] false (.bin .mod (.hole 2) (.hole 3)) &&
  checkIntBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩]
    ``Int.emod [.hole 0, .hole 1] false (.bin .mod (.hole 2) (.succ (.hole 3))) &&
  checkIntBranch env (baseNP ++ [⟨subNP, .natZero⟩])
    ``Int.emod [.hole 0, .hole 1] false (.bin .sub (.hole 3) (.succ (.bin .mod (.hole 2) (.hole 3)))) &&
  checkIntBranch env (baseNP ++ [⟨subNP, .natSucc 4⟩])
    ``Int.emod [.hole 0, .hole 1] true (.hole 4) &&
  checkIntBranch env (baseNN ++ [⟨subNN, .natZero⟩])
    ``Int.emod [.hole 0, .hole 1] false
      (.bin .sub (.succ (.hole 3)) (.succ (.bin .mod (.hole 2) (.succ (.hole 3))))) &&
  checkIntBranch env (baseNN ++ [⟨subNN, .natSucc 4⟩])
    ``Int.emod [.hole 0, .hole 1] true (.hole 4)

theorem evalIntEmod_sound {env : Decls} {maxBytes : Nat} {tA tB : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntEmod env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB)
    (hokA : Scalar.intOk maxBytes a = true) (hokB : Scalar.intOk maxBytes b = true) :
    IntSpec env maxBytes (Int.emod a b) (Spec.Term.appList (.const ``Int.emod 0) [tA, tB]) := by
  unfold checkIntEmod at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hPP, hPN⟩, hNP0⟩, hNPS⟩, hNN0⟩, hNNS⟩
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  have hC2 : ∀ q ∈ [Pattern.hole 2], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC3 : ∀ q ∈ [Pattern.hole 3], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hSuccEv : ∀ {t : Spec.Term} {m : Nat}, EvalTo env maxBytes t (.nat m) →
      Spec.numBytes (m + 1) ≤ maxBytes →
      EvalTo env maxBytes (.app (.const ``Nat.succ 0) t) (.nat (m + 1)) := by
    intro t m ⟨f, hf⟩ hnb
    exact ⟨f + 2, by simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hf,
      Spec.numeral, hnb, bind, Option.bind]⟩
  cases a with
  | ofNat m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, decide_eq_true_eq] at hokA
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hnbR : Spec.numBytes (m % n) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.mod_le m n)) hokA
      let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
      have hEv : (NatExpr.bin .mod (.hole 2) (.hole 3)).eval maxBytes ν = some (m % n) := by
        simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR]
      change IntSpec env maxBytes (.ofNat (m % n)) _
      simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPP ⟨heM, heN⟩ hEv
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokB
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hnbR : Spec.numBytes (m % (n + 1)) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.mod_le m _)) hokA
      let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
      have hEv : (NatExpr.bin .mod (.hole 2) (.succ (.hole 3))).eval maxBytes ν =
          some (m % (n + 1)) := by
        simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hokB.2, hnbR]
      change IntSpec env maxBytes (.ofNat (m % (n + 1))) _
      simpa [Pattern.fill, σ] using checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hPN ⟨heM, heN⟩ hEv
  | negSucc m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokA
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, decide_eq_true_eq] at hokB
      have hnbR : Spec.numBytes (m % n) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.mod_le m n)) hokA.1
      have hnbR1 : Spec.numBytes ((m % n) + 1) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.succ_le_succ (Nat.mod_le m n))) hokA.2
      have heMod := NatArithOp.eval_sound .mod heM heN (by simp [NatArithOp.eval, hnbR]; rfl)
      have heMod1 := hSuccEv heMod hnbR1
      have hnbSub1 : Spec.numBytes (((m % n) + 1) - n) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.sub_le _ _)) hnbR1
      have heSub := NatArithOp.eval_sound .sub heMod1 heN (by simp [NatArithOp.eval, hnbSub1]; rfl)
      change IntSpec env maxBytes (Int.subNatNat n ((m % n) + 1)) _
      unfold Int.subNatNat
      let tMod : Spec.Term := .app (.app (.const ``Nat.mod 0) tM) tN
      have hcMod : Spec.Term.Closed tMod := ⟨⟨trivial, hcM⟩, hcN⟩
      cases hr : ((m % n) + 1) - n with
      | zero =>
        rw [hr] at heSub
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 5 => tMod | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;>
            first | exact hcA | exact hcB | exact hcM | exact hcN | exact hcMod | trivial
        have hAss : AssumptionsHold env maxBytes σ
            ([⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
              ⟨.hole 2, .natHole 2⟩, ⟨.hole 3, .natHole 3⟩,
              ⟨.app (.app (.const ``Nat.mod 0) (.hole 2)) (.hole 3), .natHole 5⟩,
              ⟨.app (.const ``Nat.succ 0) (.hole 5), .natHoleSucc 5⟩] ++
             [⟨.app (.app (.const ``Nat.sub 0) (.app (.const ``Nat.succ 0) (.hole 5))) (.hole 3),
               .natZero⟩]) := by
          intro x hx; simp at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨m, heM, heM⟩
          · exact ⟨n, heN, heN⟩
          · exact ⟨m % n, by simpa [σ, tMod, NatArithOp.constName] using heMod,
              by simpa [Pattern.fill, σ, NatArithOp.constName] using heMod⟩
          · exact ⟨m % n, hnbR1, by simpa [σ, tMod, NatArithOp.constName] using heMod,
              by simpa [Pattern.fill, σ, tMod, NatArithOp.constName] using heMod1⟩
          · simpa [SymVal.Holds, Pattern.fill, σ, tMod, NatArithOp.constName] using heSub
        have hnbDiff : Spec.numBytes (n - ((m % n) + 1)) ≤ maxBytes :=
          Nat.le_trans (numBytes_mono (Nat.sub_le _ _)) hokB
        let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
        have hEv : (NatExpr.bin .sub (.hole 3) (.succ (.bin .mod (.hole 2) (.hole 3)))).eval maxBytes ν =
            some (n - ((m % n) + 1)) := by
          simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR, hnbR1, hnbDiff]
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNP0 ⟨heN, heM, heN⟩ hEv
      | succ k =>
        rw [hr] at heSub
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 4 => .lit (.natVal k) | 5 => tMod | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;>
            first | exact hcA | exact hcB | exact hcM | exact hcN | exact hcMod | trivial
        have hAss : AssumptionsHold env maxBytes σ
            ([⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
              ⟨.hole 2, .natHole 2⟩, ⟨.hole 3, .natHole 3⟩,
              ⟨.app (.app (.const ``Nat.mod 0) (.hole 2)) (.hole 3), .natHole 5⟩,
              ⟨.app (.const ``Nat.succ 0) (.hole 5), .natHoleSucc 5⟩] ++
             [⟨.app (.app (.const ``Nat.sub 0) (.app (.const ``Nat.succ 0) (.hole 5))) (.hole 3),
               .natSucc 4⟩]) := by
          intro x hx; simp at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨m, heM, heM⟩
          · exact ⟨n, heN, heN⟩
          · exact ⟨m % n, by simpa [σ, tMod, NatArithOp.constName] using heMod,
              by simpa [Pattern.fill, σ, NatArithOp.constName] using heMod⟩
          · exact ⟨m % n, hnbR1, by simpa [σ, tMod, NatArithOp.constName] using heMod,
              by simpa [Pattern.fill, σ, tMod, NatArithOp.constName] using heMod1⟩
          · exact ⟨k, rfl, by simpa [Pattern.fill, σ, tMod, NatArithOp.constName] using heSub⟩
        let ν : Nat → Nat := fun | 4 => k | _ => 0
        have hH : (NatExpr.hole 4).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNPS hH (res := k) rfl
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      simp only [Scalar.intOk, Scalar.natOk, Bool.and_eq_true, decide_eq_true_eq] at hokB
      have heN1 := hSuccEv heN hokB.2
      have hnbR : Spec.numBytes (m % (n + 1)) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.mod_le m _)) hokA.1
      have hnbR1 : Spec.numBytes ((m % (n + 1)) + 1) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.succ_le_succ (Nat.mod_le m _))) hokA.2
      have heMod := NatArithOp.eval_sound .mod heM heN1 (by simp [NatArithOp.eval, hnbR]; rfl)
      have heMod1 := hSuccEv heMod hnbR1
      have hnbSub1 : Spec.numBytes (((m % (n + 1)) + 1) - (n + 1)) ≤ maxBytes :=
        Nat.le_trans (numBytes_mono (Nat.sub_le _ _)) hnbR1
      have heSub := NatArithOp.eval_sound .sub heMod1 heN1 (by simp [NatArithOp.eval, hnbSub1]; rfl)
      change IntSpec env maxBytes (Int.subNatNat (n + 1) ((m % (n + 1)) + 1)) _
      unfold Int.subNatNat
      let tMod : Spec.Term := .app (.app (.const ``Nat.mod 0) tM) (.app (.const ``Nat.succ 0) tN)
      have hcMod : Spec.Term.Closed tMod := ⟨⟨trivial, hcM⟩, trivial, hcN⟩
      cases hr : ((m % (n + 1)) + 1) - (n + 1) with
      | zero =>
        rw [hr] at heSub
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 5 => tMod | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;>
            first | exact hcA | exact hcB | exact hcM | exact hcN | exact hcMod | trivial
        have hAss : AssumptionsHold env maxBytes σ
            ([⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
              ⟨.hole 2, .natHole 2⟩, ⟨.hole 3, .natHole 3⟩,
              ⟨.app (.const ``Nat.succ 0) (.hole 3), .natHoleSucc 3⟩,
              ⟨.app (.app (.const ``Nat.mod 0) (.hole 2)) (.app (.const ``Nat.succ 0) (.hole 3)),
               .natHole 5⟩,
              ⟨.app (.const ``Nat.succ 0) (.hole 5), .natHoleSucc 5⟩] ++
             [⟨.app (.app (.const ``Nat.sub 0) (.app (.const ``Nat.succ 0) (.hole 5)))
                (.app (.const ``Nat.succ 0) (.hole 3)), .natZero⟩]) := by
          intro x hx; simp at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨m, heM, heM⟩
          · exact ⟨n, heN, heN⟩
          · exact ⟨n, hokB.2, heN, by simpa [Pattern.fill, σ] using heN1⟩
          · exact ⟨m % (n + 1), by simpa [σ, tMod, NatArithOp.constName] using heMod,
              by simpa [Pattern.fill, σ, NatArithOp.constName] using heMod⟩
          · exact ⟨m % (n + 1), hnbR1, by simpa [σ, tMod, NatArithOp.constName] using heMod,
              by simpa [Pattern.fill, σ, tMod, NatArithOp.constName] using heMod1⟩
          · simpa [SymVal.Holds, Pattern.fill, σ, tMod, NatArithOp.constName] using heSub
        have hnbDiff : Spec.numBytes ((n + 1) - ((m % (n + 1)) + 1)) ≤ maxBytes :=
          Nat.le_trans (numBytes_mono (Nat.sub_le _ _)) hokB.2
        let ν : Nat → Nat := fun | 2 => m | 3 => n | _ => 0
        have hEv : (NatExpr.bin .sub (.succ (.hole 3))
            (.succ (.bin .mod (.hole 2) (.succ (.hole 3))))).eval maxBytes ν =
            some ((n + 1) - ((m % (n + 1)) + 1)) := by
          simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hokB.2, hnbR, hnbR1, hnbDiff]
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNN0 ⟨heN, heM, heN⟩ hEv
      | succ k =>
        rw [hr] at heSub
        let σ : Nat → Spec.Term := fun
          | 0 => tA | 1 => tB | 2 => tM | 3 => tN | 4 => .lit (.natVal k) | 5 => tMod | _ => .stuck
        have hσ : ∀ i, Spec.Term.Closed (σ i) := by
          intro i; dsimp [σ]; split <;>
            first | exact hcA | exact hcB | exact hcM | exact hcN | exact hcMod | trivial
        have hAss : AssumptionsHold env maxBytes σ
            ([⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
              ⟨.hole 2, .natHole 2⟩, ⟨.hole 3, .natHole 3⟩,
              ⟨.app (.const ``Nat.succ 0) (.hole 3), .natHoleSucc 3⟩,
              ⟨.app (.app (.const ``Nat.mod 0) (.hole 2)) (.app (.const ``Nat.succ 0) (.hole 3)),
               .natHole 5⟩,
              ⟨.app (.const ``Nat.succ 0) (.hole 5), .natHoleSucc 5⟩] ++
             [⟨.app (.app (.const ``Nat.sub 0) (.app (.const ``Nat.succ 0) (.hole 5)))
                (.app (.const ``Nat.succ 0) (.hole 3)), .natSucc 4⟩]) := by
          intro x hx; simp at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨m, heM, heM⟩
          · exact ⟨n, heN, heN⟩
          · exact ⟨n, hokB.2, heN, by simpa [Pattern.fill, σ] using heN1⟩
          · exact ⟨m % (n + 1), by simpa [σ, tMod, NatArithOp.constName] using heMod,
              by simpa [Pattern.fill, σ, NatArithOp.constName] using heMod⟩
          · exact ⟨m % (n + 1), hnbR1, by simpa [σ, tMod, NatArithOp.constName] using heMod,
              by simpa [Pattern.fill, σ, tMod, NatArithOp.constName] using heMod1⟩
          · exact ⟨k, rfl, by simpa [Pattern.fill, σ, tMod, NatArithOp.constName] using heSub⟩
        let ν : Nat → Nat := fun | 4 => k | _ => 0
        have hH : (NatExpr.hole 4).HolesOk env maxBytes σ ν := ⟨1, rfl⟩
        simpa [Pattern.fill, σ] using
          checkIntBranch_sound (ν := ν) hσ hAss hBytes hArgs0 hNNS hH (res := k) rfl

def checkIntDecEq (env : Decls) : Bool :=
  let beq23 := Pattern.app (.app (.const ``Nat.beq 0) (.hole 2)) (.hole 3)
  checkDecBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨beq23, .ctor ``Bool.true []⟩]
    ``Int.decEq [.hole 0, .hole 1] true &&
  checkDecBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
     ⟨beq23, .ctor ``Bool.false []⟩]
    ``Int.decEq [.hole 0, .hole 1] false &&
  checkDecBranch env
    [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩]
    ``Int.decEq [.hole 0, .hole 1] false &&
  checkDecBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩]
    ``Int.decEq [.hole 0, .hole 1] false &&
  checkDecBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨beq23, .ctor ``Bool.true []⟩]
    ``Int.decEq [.hole 0, .hole 1] true &&
  checkDecBranch env
    [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
     ⟨beq23, .ctor ``Bool.false []⟩]
    ``Int.decEq [.hole 0, .hole 1] false

theorem evalNatBeq_term {env : Decls} {maxBytes : Nat} {tM tN : Spec.Term} {m n : Nat}
    (heM : EvalTo env maxBytes tM (.nat m)) (heN : EvalTo env maxBytes tN (.nat n)) :
    EvalTo env maxBytes (.app (.app (.const ``Nat.beq 0) tM) tN)
      (.ctor (boolCtorName (m == n)) []) := by
  obtain ⟨f1, hf1⟩ := heM
  obtain ⟨f2, hf2⟩ := heN
  have hf1' : Spec.eval env maxBytes (max f1 f2) tM [] = some (.nat m) :=
    ValRep.eval_mono (Nat.le_max_left f1 f2) hf1
  have hf2' : Spec.eval env maxBytes (max f1 f2) tN [] = some (.nat n) :=
    ValRep.eval_mono (Nat.le_max_right f1 f2) hf2
  refine ⟨max f1 f2 + 3, ?_⟩
  have happ := Spec.Term.eval_appList (env := env) (limit := maxBytes) (max f1 f2 + 1)
    (.const ``Nat.beq 0) [tM, tN] []
  simp only [Spec.Term.appList_cons, Spec.Term.appList_nil, List.length_cons, List.length_nil,
    List.append_nil] at happ
  rw [show max f1 f2 + 3 = (max f1 f2 + 1) + 2 by omega, happ]
  by_cases heq : m = n <;>
    simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, Spec.binary, Spec.bool,
      hf1', hf2', heq, boolCtorName, bind, Option.bind]

theorem evalIntDecEq_sound {env : Decls} {maxBytes : Nat} {tA tB : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes) (hChk : checkIntDecEq env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB) :
    DecSpec env maxBytes (a == b) (Spec.Term.appList (.const ``Int.decEq 0) [tA, tB]) := by
  unfold checkIntDecEq at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hPPT, hPPF⟩, hPN⟩, hNP⟩, hNNT⟩, hNNF⟩
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  have hC2 : ∀ q ∈ [Pattern.hole 2], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hC3 : ∀ q ∈ [Pattern.hole 3], q.closedAt 0 = true := by simp [Pattern.closedAt]
  have hCNil : ∀ q ∈ ([] : List Pattern), q.closedAt 0 = true := by simp
  cases a with
  | ofNat m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have heBeq := evalNatBeq_term heM heN
      have hbeq_eq : (Int.ofNat m == Int.ofNat n) = (m == n) := by
        by_cases h : m = n
        · subst h; simp
        · rw [beq_eq_false_iff_ne.mpr (fun h' => h (Int.ofNat.inj h')), beq_eq_false_iff_ne.mpr h]
      rw [hbeq_eq]
      cases hmn : (m == n) with
      | true =>
        rw [hmn] at heBeq
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.beq 0) (.hole 2)) (.hole 3), .ctor ``Bool.true []⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨hCNil, by simpa [Pattern.fill, σ, boolCtorName] using heBeq⟩
        simpa [Pattern.fill, σ] using checkDecBranch_sound hσ hAss hBytes hArgs0 hPPT
      | false =>
        rw [hmn] at heBeq
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.beq 0) (.hole 2)) (.hole 3), .ctor ``Bool.false []⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨hCNil, by simpa [Pattern.fill, σ, boolCtorName] using heBeq⟩
        simpa [Pattern.fill, σ] using checkDecBranch_sound hσ hAss hBytes hArgs0 hPPF
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, _, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.ofNat [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hne : (Int.ofNat m == Int.negSucc n) = false := rfl
      rw [hne]
      simpa [Pattern.fill, σ] using checkDecBranch_sound hσ hAss hBytes hArgs0 hPN
  | negSucc m =>
    obtain ⟨hcA, tM, hcM, heM, heA⟩ := ha
    cases b with
    | ofNat n =>
      obtain ⟨hcB, tN, hcN, _, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.ofNat [.hole 3]⟩] := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
        · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
      have hne : (Int.negSucc m == Int.ofNat n) = false := rfl
      rw [hne]
      simpa [Pattern.fill, σ] using checkDecBranch_sound hσ hAss hBytes hArgs0 hNP
    | negSucc n =>
      obtain ⟨hcB, tN, hcN, heN, heB⟩ := hb
      let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | 2 => tM | 3 => tN | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcA | exact hcB | exact hcM | exact hcN | trivial
      have heBeq := evalNatBeq_term heM heN
      have hbeq_eq : (Int.negSucc m == Int.negSucc n) = (m == n) := by
        by_cases h : m = n
        · subst h; simp
        · rw [beq_eq_false_iff_ne.mpr (fun h' => h (Int.negSucc.inj h')), beq_eq_false_iff_ne.mpr h]
      rw [hbeq_eq]
      cases hmn : (m == n) with
      | true =>
        rw [hmn] at heBeq
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.beq 0) (.hole 2)) (.hole 3), .ctor ``Bool.true []⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨hCNil, by simpa [Pattern.fill, σ, boolCtorName] using heBeq⟩
        simpa [Pattern.fill, σ] using checkDecBranch_sound hσ hAss hBytes hArgs0 hNNT
      | false =>
        rw [hmn] at heBeq
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 0, .ctor ``Int.negSucc [.hole 2]⟩, ⟨.hole 1, .ctor ``Int.negSucc [.hole 3]⟩,
             ⟨.app (.app (.const ``Nat.beq 0) (.hole 2)) (.hole 3), .ctor ``Bool.false []⟩] := by
          intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
          · exact ⟨hC2, by simpa [Pattern.fill, σ] using heA⟩
          · exact ⟨hC3, by simpa [Pattern.fill, σ] using heB⟩
          · exact ⟨hCNil, by simpa [Pattern.fill, σ, boolCtorName] using heBeq⟩
        simpa [Pattern.fill, σ] using checkDecBranch_sound hσ hAss hBytes hArgs0 hNNF

def checkIntDecLe (env : Decls) : Bool :=
  match symHeadStep env [``Int.decNonneg] 24 (.const ``Int.decLe 0) [.hole 0, .hole 1] with
  | .app (.const dnn 0) pSub =>
    dnn == ``Int.decNonneg &&
    symHeadStep env [``Int.sub] 24 pSub [] ==
      Pattern.appList (.const ``Int.sub 0) [.hole 1, .hole 0]
  | _ => false

theorem evalIntDecLe_sound {env : Decls} {maxBytes : Nat} {tA tB : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes)
    (hLe : checkIntDecLe env = true) (hDnn : checkIntDecNonneg env = true)
    (hSub : checkIntSub env = true) (hAdd : checkIntAdd env = true) (hNeg : checkIntNeg env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB)
    (hokA : Scalar.intOk maxBytes a = true) (hokB : Scalar.intOk maxBytes b = true)
    (hMid : Scalar.natOk maxBytes (a.natAbs + b.natAbs + 1) = true) :
    DecSpec env maxBytes (decide (a ≤ b))
      (Spec.Term.appList (.const ``Int.decLe 0) [tA, tB]) := by
  unfold checkIntDecLe at hLe
  let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | _ => .stuck
  have hσ : ∀ i, Spec.Term.Closed (σ i) := by
    intro i; dsimp [σ]; split <;> first | exact ha.closed | exact hb.closed | trivial
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  obtain ⟨hc1, hRed1⟩ := symHeadStep_sound [``Int.decNonneg] hσ hBytes 24 (p := .const ``Int.decLe 0) rfl hArgs0
  cases hs1 : symHeadStep env [``Int.decNonneg] 24 (.const ``Int.decLe 0) [.hole 0, .hole 1] with
  | app fn pSub =>
    rw [hs1] at hLe hc1 hRed1
    cases fn with
    | const dnn u0 =>
      cases u0 with
      | zero =>
        simp only [Bool.and_eq_true] at hLe
        rcases hLe with ⟨hdnn, hSubStep0⟩
        have hdnnEq := beq_iff_eq.mp hdnn
        subst hdnnEq
        have hSubStep := Pattern.beq_eq_true hSubStep0
        have hpSub0 : pSub.closedAt 0 = true := by
          simp only [Pattern.closedAt, Bool.and_eq_true] at hc1; exact hc1.2
        obtain ⟨_, hRed2⟩ := symHeadStep_sound [``Int.sub] hσ hBytes 24 hpSub0
          (args := []) (fun _ h => nomatch h)
        rw [hSubStep] at hRed2
        simp only [Pattern.fill_appList, List.map, Pattern.fill, σ] at hRed1 hRed2
        have hMid' : Scalar.natOk maxBytes (b.natAbs + a.natAbs + 1) = true := by
          rwa [Nat.add_comm b.natAbs a.natAbs]
        have hSubSpec := (evalIntSub_sound hBytes hSub hAdd hNeg hb ha hokB hokA hMid').of_reducesTo hRed2
        have hDnnSpec := evalIntDecNonneg_sound hBytes hDnn hSubSpec
        have hiff : decide (a ≤ b) = decide (0 ≤ b - a) := by
          by_cases h : a ≤ b
          · have h' : 0 ≤ b - a := by omega
            rw [decide_eq_true h, decide_eq_true h']
          · have h' : ¬ (0 ≤ b - a) := by omega
            rw [decide_eq_false h, decide_eq_false h']
        rw [hiff]
        exact hDnnSpec.of_reducesTo hRed1
      | succ _ => simp at hLe
    | _ => simp at hLe
  | _ => rw [hs1] at hLe; simp at hLe

def checkIntDecLt (env : Decls) : Bool :=
  match symHeadStep env [``Int.decNonneg] 24 (.const ``Int.decLt 0) [.hole 0, .hole 1] with
  | .app (.const dnn 0) pSub =>
    dnn == ``Int.decNonneg &&
    match symHeadStep env [``Int.sub] 24 pSub [] with
    | .app (.app (.const subN 0) (.hole 1)) pAdd =>
      subN == ``Int.sub &&
      match symHeadStep env [``Int.add] 24 pAdd [] with
      | .app (.app (.const addN 0) (.hole 0)) pOne =>
        addN == ``Int.add &&
        (match symWhnf env 512 [] 24 pOne [] with
         | some (.ctor ``Int.ofNat [p1]) => symToNatExpr env 512 [] 24 24 p1 [] == some (.lit 1)
         | _ => false)
      | _ => false
    | _ => false
  | _ => false

theorem evalIntDecLt_sound {env : Decls} {maxBytes : Nat} {tA tB : Spec.Term} {a b : Int}
    (hBytes : 512 ≤ maxBytes)
    (hLt : checkIntDecLt env = true) (hDnn : checkIntDecNonneg env = true)
    (hSub : checkIntSub env = true) (hAdd : checkIntAdd env = true) (hNeg : checkIntNeg env = true)
    (ha : IntSpec env maxBytes a tA) (hb : IntSpec env maxBytes b tB)
    (hokA : Scalar.intOk maxBytes a = true) (hokB : Scalar.intOk maxBytes b = true)
    (hokA1 : Scalar.intOk maxBytes (a + 1) = true)
    (hMid : Scalar.natOk maxBytes (a.natAbs + b.natAbs + 2) = true) :
    DecSpec env maxBytes (decide (a < b))
      (Spec.Term.appList (.const ``Int.decLt 0) [tA, tB]) := by
  unfold checkIntDecLt at hLt
  let σ : Nat → Spec.Term := fun | 0 => tA | 1 => tB | _ => .stuck
  have hσ : ∀ i, Spec.Term.Closed (σ i) := by
    intro i; dsimp [σ]; split <;> first | exact ha.closed | exact hb.closed | trivial
  have hArgs0 : ∀ q ∈ [Pattern.hole 0, Pattern.hole 1], q.closedAt 0 = true := by
    intro q hq; simp at hq; rcases hq with rfl | rfl <;> rfl
  obtain ⟨hc1, hRed1⟩ := symHeadStep_sound [``Int.decNonneg] hσ hBytes 24 (p := .const ``Int.decLt 0) rfl hArgs0
  cases hs1 : symHeadStep env [``Int.decNonneg] 24 (.const ``Int.decLt 0) [.hole 0, .hole 1] with
  | app fn1 pSub =>
    rw [hs1] at hLt hc1 hRed1
    cases fn1 with
    | const dnn u1 =>
      cases u1 with
      | zero =>
        simp only [Bool.and_eq_true] at hLt
        rcases hLt with ⟨hdnn, hLt2⟩
        have hdnnEq := beq_iff_eq.mp hdnn
        subst hdnnEq
        have hpSub0 : pSub.closedAt 0 = true := by
          simp only [Pattern.closedAt, Bool.and_eq_true] at hc1; exact hc1.2
        obtain ⟨hc2, hRed2⟩ := symHeadStep_sound [``Int.sub] hσ hBytes 24 hpSub0
          (args := []) (fun _ h => nomatch h)
        cases hs2 : symHeadStep env [``Int.sub] 24 pSub [] with
        | app fn2 pAdd =>
          rw [hs2] at hLt2 hc2 hRed2
          cases fn2 with
          | app subC pH1 =>
            cases subC with
            | const subN u2 =>
              cases u2 with
              | zero =>
                cases pH1 with
                | hole id1 =>
                  cases id1 with
                  | zero => simp at hLt2
                  | succ id1' =>
                    cases id1' with
                    | zero =>
                      simp only [Bool.and_eq_true] at hLt2
                      rcases hLt2 with ⟨hsubN, hLt3⟩
                      have hsubNEq := beq_iff_eq.mp hsubN
                      subst hsubNEq
                      have hpAdd0 : pAdd.closedAt 0 = true := by
                        simp only [Pattern.closedAt, Bool.and_eq_true] at hc2; exact hc2.2
                      obtain ⟨hc3, hRed3⟩ := symHeadStep_sound [``Int.add] hσ hBytes 24 hpAdd0
                        (args := []) (fun _ h => nomatch h)
                      cases hs3 : symHeadStep env [``Int.add] 24 pAdd [] with
                      | app fn3 pOne =>
                        rw [hs3] at hLt3 hc3 hRed3
                        cases fn3 with
                        | app addC pH0 =>
                          cases addC with
                          | const addN u3 =>
                            cases u3 with
                            | zero =>
                              cases pH0 with
                              | hole id0 =>
                                cases id0 with
                                | zero =>
                                  simp only [Bool.and_eq_true] at hLt3
                                  rcases hLt3 with ⟨haddN, hOne⟩
                                  have haddNEq := beq_iff_eq.mp haddN
                                  subst haddNEq
                                  have hpOne0 : pOne.closedAt 0 = true := by
                                    simp only [Pattern.closedAt, Bool.and_eq_true] at hc3; exact hc3.2
                                  have hOneSpec : IntSpec env maxBytes 1 (pOne.fill σ) := by
                                    cases hw1 : symWhnf env 512 [] 24 pOne [] with
                                    | none => simp [hw1] at hOne
                                    | some sv1 =>
                                      rw [hw1] at hOne
                                      have hsv1 := symWhnf_sound (assump := []) (args := []) hσ
                                        (fun _ h => nomatch h) hBytes hpOne0 (fun _ h => nomatch h) hw1
                                      cases sv1 with
                                      | ctor c1 fs1 =>
                                        by_cases hc1eq : c1 = ``Int.ofNat
                                        · subst hc1eq
                                          match fs1 with
                                          | [p1] =>
                                            try dsimp only at hOne
                                            have hp10 : p1.closedAt 0 = true := hsv1.1 p1 (by simp)
                                            have he1 := symToNatExpr_sound (assump := []) (args := [])
                                              (ν := fun _ => 0) hσ (fun _ h => nomatch h) hBytes hp10
                                              (fun _ h => nomatch h) (beq_iff_eq.mp hOne) trivial
                                              (res := 1) rfl
                                            simp only [Pattern.fill_appList] at hsv1 he1
                                            exact ⟨Pattern.fill_closedAt hσ hpOne0, p1.fill σ,
                                              Pattern.fill_closedAt hσ hp10, he1, hsv1.2⟩
                                          | [] | _ :: _ :: _ => simp at hOne
                                        · have : False := by
                                            split at hOne
                                            · simp [hc1eq] at *
                                            · contradiction
                                          exact False.elim this
                                      | _ => simp at hOne
                                  have hok1 : Scalar.intOk maxBytes 1 = true := by
                                    simp only [Scalar.intOk, Scalar.natOk, decide_eq_true_eq]
                                    exact numBytes_small (by decide) hBytes
                                  simp only [Scalar.natOk, decide_eq_true_eq] at hMid
                                  have hMidAdd : Scalar.natOk maxBytes (a.natAbs + (1 : Int).natAbs + 1) = true := by
                                    simp only [Scalar.natOk, decide_eq_true_eq]
                                    exact Nat.le_trans (numBytes_mono (by change a.natAbs + 1 + 1 ≤ _; omega)) hMid
                                  have hA1Spec : IntSpec env maxBytes (a + 1) (pAdd.fill σ) := by
                                    simp only [Pattern.fill_appList, List.map, Pattern.fill, σ] at hRed3
                                    exact (evalIntAdd_sound hBytes hAdd ha hOneSpec hokA hok1 hMidAdd).of_reducesTo hRed3
                                  have hAbsA1 : (a + 1).natAbs ≤ a.natAbs + 1 := by omega
                                  have hMidSub : Scalar.natOk maxBytes (b.natAbs + (a + 1).natAbs + 1) = true := by
                                    simp only [Scalar.natOk, decide_eq_true_eq]
                                    exact Nat.le_trans (numBytes_mono (by omega)) hMid
                                  have hSubSpec : IntSpec env maxBytes (b - (a + 1)) (pSub.fill σ) := by
                                    simp only [Pattern.fill_appList, List.map, Pattern.fill, σ] at hRed2
                                    exact (evalIntSub_sound hBytes hSub hAdd hNeg hb hA1Spec hokB hokA1 hMidSub).of_reducesTo hRed2
                                  have hDnnSpec := evalIntDecNonneg_sound hBytes hDnn hSubSpec
                                  have hiff : decide (a < b) = decide (0 ≤ b - (a + 1)) := by
                                    by_cases h : a < b
                                    · have h' : 0 ≤ b - (a + 1) := by omega
                                      rw [decide_eq_true h, decide_eq_true h']
                                    · have h' : ¬ (0 ≤ b - (a + 1)) := by omega
                                      rw [decide_eq_false h, decide_eq_false h']
                                  rw [hiff]
                                  simp only [Pattern.fill_appList, List.map, Pattern.fill, σ] at hRed1
                                  exact hDnnSpec.of_reducesTo hRed1
                                | succ _ => simp at hLt3
                              | _ => simp at hLt3
                            | succ _ => simp at hLt3
                          | _ => simp at hLt3
                        | _ => simp at hLt3
                      | _ => rw [hs3] at hLt3; simp at hLt3
                    | succ _ => simp at hLt2
                | _ => simp at hLt2
              | succ _ => simp at hLt2
            | _ => simp at hLt2
          | _ => simp at hLt2
        | _ => rw [hs2] at hLt2; simp at hLt2
      | succ _ => simp at hLt
    | _ => simp at hLt
  | _ => rw [hs1] at hLt; simp at hLt

def checkIntOps (env : Decls) : Bool :=
  checkIntNegOfNat env &&
  checkIntSubNatNat env &&
  checkIntNeg env &&
  checkIntNatAbs env &&
  checkIntToNat env &&
  checkIntDecNonneg env &&
  checkIntAdd env &&
  checkIntSub env &&
  checkIntMul env &&
  checkIntEdiv env &&
  checkIntDivExact env &&
  checkIntEmod env &&
  checkIntDecEq env &&
  checkIntDecLe env &&
  checkIntDecLt env

/-! ## 3. Generic `WordKind` & comparison schemas (`Fin`, `BitVec`, `UInt8..64`, `Int8..64`) -/

def checkNatArgsToWord (env : Decls) (fnName : Name) (argHoles : List Nat)
    (outK : WordKind) (expected : NatExpr) : Bool :=
  let argPats := argHoles.map Pattern.hole
  match symUnwrapWord env 512 [] 256 outK (Pattern.appList (.const fnName 0) argPats) with
  | some pNat => symToNatExpr env 512 [] 256 256 pNat [] == some expected
  | none => false

theorem holes_closedAt (argHoles : List Nat) :
    ∀ q ∈ argHoles.map Pattern.hole, q.closedAt 0 = true := by
  intro q hq
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
  rfl

theorem map_fill_holes (σ : Nat → Spec.Term) (argHoles : List Nat) :
    (argHoles.map Pattern.hole).map (Pattern.fill σ) = argHoles.map σ := by
  induction argHoles with
  | nil => rfl
  | cons h hs ih => simp [Pattern.fill, ih]

theorem symUnwrapWord_closedAt {env : Decls} {minBytes maxBytes : Nat}
    {σ : Nat → Spec.Term} {assump : List Assumption} {whnfFuel : Nat}
    {k : WordKind} {p pNat : Pattern}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hBytes : minBytes ≤ maxBytes)
    (hp : p.closedAt 0 = true)
    (hUnw : symUnwrapWord env minBytes assump whnfFuel k p = some pNat) :
    pNat.closedAt 0 = true := by
  have stepFin : ∀ {q : Pattern},
      q.closedAt 0 = true →
      (match symWhnf env minBytes assump whnfFuel q [] with
       | some (.ctor ``Fin.mk [qNat, _]) => some qNat
       | _ => none) = some pNat →
      pNat.closedAt 0 = true := by
    intro q hq hm
    cases hw : symWhnf env minBytes assump whnfFuel q [] with
    | none => simp [hw] at hm
    | some sv =>
      rw [hw] at hm
      have hsv := symWhnf_sound hσ hAssump hBytes hq (fun _ h => by simp at h) hw
      cases sv with
      | ctor c fs =>
        by_cases hc : c = ``Fin.mk
        · subst hc
          match fs with
          | [qNat, _] =>
            simp only [Option.some.injEq] at hm; subst qNat
            exact hsv.1 pNat (by simp)
          | [] | [_] | _ :: _ :: _ :: _ => simp at hm
        · have : False := by
            split at hm
            · simp [hc] at *
            · contradiction
          exact False.elim this
      | _ => simp at hm
  have stepBv : ∀ {q : Pattern},
      q.closedAt 0 = true →
      (match symWhnf env minBytes assump whnfFuel q [] with
       | some (.ctor ``BitVec.ofFin [pFin]) =>
         match symWhnf env minBytes assump whnfFuel pFin [] with
         | some (.ctor ``Fin.mk [qNat, _]) => some qNat
         | _ => none
       | _ => none) = some pNat →
      pNat.closedAt 0 = true := by
    intro q hq hm
    cases hw : symWhnf env minBytes assump whnfFuel q [] with
    | none => simp [hw] at hm
    | some sv =>
      rw [hw] at hm
      have hsv := symWhnf_sound hσ hAssump hBytes hq (fun _ h => by simp at h) hw
      cases sv with
      | ctor c fs =>
        by_cases hc : c = ``BitVec.ofFin
        · subst hc
          match fs with
          | [pFin] => exact stepFin (hsv.1 pFin (by simp)) hm
          | [] | _ :: _ :: _ => simp at hm
        · have : False := by
            split at hm
            · simp [hc] at *
            · contradiction
          exact False.elim this
      | _ => simp at hm
  have stepU : ∀ {uCtor : Name} {q : Pattern},
      q.closedAt 0 = true →
      (match symWhnf env minBytes assump whnfFuel q [] with
       | some (.ctor c [pBv]) =>
         if c == uCtor then
           match symWhnf env minBytes assump whnfFuel pBv [] with
           | some (.ctor ``BitVec.ofFin [pFin]) =>
             match symWhnf env minBytes assump whnfFuel pFin [] with
             | some (.ctor ``Fin.mk [qNat, _]) => some qNat
             | _ => none
           | _ => none
         else none
       | _ => none) = some pNat →
      pNat.closedAt 0 = true := by
    intro uCtor q hq hm
    cases hw : symWhnf env minBytes assump whnfFuel q [] with
    | none => simp [hw] at hm
    | some sv =>
      rw [hw] at hm
      have hsv := symWhnf_sound hσ hAssump hBytes hq (fun _ h => by simp at h) hw
      cases sv with
      | ctor c fs =>
        match fs with
        | [pBv] =>
          dsimp only at hm
          split at hm <;> try contradiction
          exact stepBv (hsv.1 pBv (by simp)) hm
        | [] | _ :: _ :: _ => simp at hm
      | _ => simp at hm
  cases k with
  | fin => exact stepFin hp hUnw
  | bitvec => exact stepBv hp hUnw
  | u8 | u16 | u32 | u64 => exact stepU hp hUnw
  | i8 | i16 | i32 | i64 =>
    unfold symUnwrapWord at hUnw
    cases hw : symWhnf env minBytes assump whnfFuel p [] with
    | none => simp [hw] at hUnw
    | some sv =>
      rw [hw] at hUnw
      have hsv := symWhnf_sound hσ hAssump hBytes hp (fun _ h => by simp at h) hw
      cases sv with
      | ctor c fs =>
        match fs with
        | [pU] =>
          dsimp only at hUnw
          split at hUnw <;> try contradiction
          exact stepU (hsv.1 pU (by simp)) hUnw
        | [] | _ :: _ :: _ => simp at hUnw
      | _ => simp at hUnw

theorem checkNatArgsToWord_sound {env : Decls} {maxBytes : Nat}
    {σ : Nat → Spec.Term} {ν : Nat → Nat}
    {fnName : Name} {argHoles : List Nat} {outK : WordKind}
    {expected : NatExpr} {res : Nat}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hBytes : 512 ≤ maxBytes)
    (hChk : checkNatArgsToWord env fnName argHoles outK expected = true)
    (hHoles : expected.HolesOk env maxBytes σ ν)
    (hEval : expected.eval maxBytes ν = some res) :
    WordSpec env maxBytes outK res
      (Spec.Term.appList (.const fnName 0) (argHoles.map σ)) := by
  unfold checkNatArgsToWord at hChk
  dsimp only at hChk
  cases hUnw : symUnwrapWord env 512 [] 256 outK
      (Pattern.appList (.const fnName 0) (argHoles.map Pattern.hole)) with
  | none => simp [hUnw] at hChk
  | some pNat =>
    rw [hUnw] at hChk
    have hAss : AssumptionsHold env maxBytes σ [] := fun _ h => by simp at h
    have hpApp : (Pattern.appList (.const fnName 0) (argHoles.map Pattern.hole)).closedAt 0 = true :=
      Pattern.closedAt_appList rfl (holes_closedAt argHoles)
    have hpNat0 : pNat.closedAt 0 = true :=
      symUnwrapWord_closedAt hσ hAss hBytes hpApp hUnw
    have heRes := symToNatExpr_sound hσ hAss hBytes hpNat0 (fun _ h => by simp at h)
      (beq_iff_eq.mp hChk) hHoles hEval
    have hWS := (symUnwrapWord_sound hσ hAss hBytes hpApp hUnw heRes).2
    simp only [Pattern.fill_appList, Pattern.fill] at hWS
    rwa [map_fill_holes] at hWS

def check1WordToNat (env : Decls) (inK : WordKind) (fnName : Name)
    (argHoles : List Nat) : Bool :=
  symToNatExpr env 512 (wordAssumptions inK 10 3) 256 256
    (.const fnName 0) (argHoles.map Pattern.hole) == some (.hole 3)

theorem map_subst_1word {extra slot : Nat → Spec.Term} {tW : Spec.Term}
    (h10 : slot 10 = tW) :
    ∀ {argHoles : List Nat},
      (∀ h ∈ argHoles, h < 3 ∨ h = 10) →
      argHoles.map (fun i => if i < 3 then extra i else slot i) =
        argHoles.map (fun i => if i < 3 then extra i else if i == 10 then tW else .stuck)
  | [], _ => rfl
  | h :: hs, hall => by
    have hh := hall h List.mem_cons_self
    have htl := map_subst_1word (extra := extra) h10
      (fun x hx => hall x (List.mem_cons_of_mem h hx))
    dsimp only [List.map]
    rw [htl]
    rcases hh with hlt | rfl
    · simp [hlt]
    · simp [h10]

theorem check1WordToNat_sound {env : Decls} {maxBytes : Nat}
    {inK : WordKind} {fnName : Name} {argHoles : List Nat}
    {extra : Nat → Spec.Term} {tW : Spec.Term} {a : Nat}
    (hExtra : ∀ i, Spec.Term.Closed (extra i))
    (hBytes : 512 ≤ maxBytes)
    (hHolesRange : ∀ h ∈ argHoles, h < 3 ∨ h = 10)
    (hChk : check1WordToNat env inK fnName argHoles = true)
    (hW : WordSpec env maxBytes inK a tW) :
    EvalTo env maxBytes
      (Spec.Term.appList (.const fnName 0)
        (argHoles.map (fun i => if i < 3 then extra i else if i == 10 then tW else .stuck)))
      (.nat a) := by
  obtain ⟨slot, hSlotC, hSlot10, heSlot3, hSlotAss⟩ :=
    exists_wordSlot 10 3 (by decide) hW
  let σ : Nat → Spec.Term := fun i => if i < 3 then extra i else slot i
  have hσ : ∀ i, Spec.Term.Closed (σ i) := by
    intro i; dsimp [σ]; split <;> first | exact hExtra i | exact hSlotC i
  have hAss : AssumptionsHold env maxBytes σ (wordAssumptions inK 10 3) :=
    hSlotAss σ (by simp [σ]) (fun j _ => by
      have : ¬ (10 + j < 3) := by omega
      simp [σ, this])
  let ν : Nat → Nat := fun _ => a
  have hHoles : (NatExpr.hole 3).HolesOk env maxBytes σ ν := by
    simpa [NatExpr.HolesOk, σ, ν] using heSlot3
  have heRes := symToNatExpr_sound hσ hAss hBytes (p := .const fnName 0) rfl
    (holes_closedAt argHoles) (beq_iff_eq.mp hChk) hHoles (res := a) rfl
  simp only [Pattern.fill_appList, Pattern.fill] at heRes
  rw [map_fill_holes] at heRes
  rwa [map_subst_1word (extra := extra) hSlot10 hHolesRange] at heRes

def check1WordToWord (env : Decls) (inK outK : WordKind) (fnName : Name)
    (argHoles : List Nat) (expected : NatExpr) : Bool :=
  let assump := wordAssumptions inK 10 3
  match symUnwrapWord env 512 assump 256 outK
      (Pattern.appList (.const fnName 0) (argHoles.map Pattern.hole)) with
  | some pNat => symToNatExpr env 512 assump 256 256 pNat [] == some expected
  | none => false

theorem holesOk_1word {env : Decls} {maxBytes : Nat}
    {extra slot : Nat → Spec.Term} {ν : Nat → Nat}
    (he3 : EvalTo env maxBytes (slot 3) (.nat (ν 3))) :
    ∀ {ne : NatExpr},
      ne.HolesOk env maxBytes
        (fun i => if i < 3 then extra i else if i == 3 then .lit (.natVal (ν 3)) else .stuck) ν →
      ne.HolesOk env maxBytes (fun i => if i < 3 then extra i else slot i) ν := by
  intro ne hh
  induction ne with
  | lit _ => trivial
  | succ _ iha => exact iha hh
  | bin _ _ _ iha ihb => exact ⟨iha hh.1, ihb hh.2⟩
  | hole id =>
    dsimp [NatExpr.HolesOk] at hh ⊢
    by_cases hlt : id < 3
    · simp only [hlt, ite_true] at hh ⊢; exact hh
    · simp only [hlt, ite_false] at hh ⊢
      by_cases h3 : (id == 3) = true
      · have hid : id = 3 := beq_iff_eq.mp h3
        subst hid; exact he3
      · simp [h3, EvalTo] at hh
        obtain ⟨f, hf⟩ := hh
        cases f <;> simp [Spec.eval, Spec.step] at hf

theorem check1WordToWord_sound {env : Decls} {maxBytes : Nat}
    {inK outK : WordKind} {fnName : Name} {argHoles : List Nat}
    {expected : NatExpr} {extra : Nat → Spec.Term} {ν : Nat → Nat}
    {tW : Spec.Term} {a res : Nat}
    (hExtra : ∀ i, Spec.Term.Closed (extra i))
    (hBytes : 512 ≤ maxBytes)
    (hHolesRange : ∀ h ∈ argHoles, h < 3 ∨ h = 10)
    (hChk : check1WordToWord env inK outK fnName argHoles expected = true)
    (hW : WordSpec env maxBytes inK a tW)
    (hν3 : ν 3 = a)
    (hHoles : expected.HolesOk env maxBytes
      (fun i => if i < 3 then extra i else if i == 3 then .lit (.natVal (ν 3)) else .stuck) ν)
    (hEval : expected.eval maxBytes ν = some res) :
    WordSpec env maxBytes outK res
      (Spec.Term.appList (.const fnName 0)
        (argHoles.map (fun i => if i < 3 then extra i else if i == 10 then tW else .stuck))) := by
  obtain ⟨slot, hSlotC, hSlot10, heSlot3, hSlotAss⟩ :=
    exists_wordSlot 10 3 (by decide) hW
  let σ : Nat → Spec.Term := fun i => if i < 3 then extra i else slot i
  have hσ : ∀ i, Spec.Term.Closed (σ i) := by
    intro i; dsimp [σ]; split <;> first | exact hExtra i | exact hSlotC i
  have hAss : AssumptionsHold env maxBytes σ (wordAssumptions inK 10 3) :=
    hSlotAss σ (by simp [σ]) (fun j _ => by
      have : ¬ (10 + j < 3) := by omega
      simp [σ, this])
  unfold check1WordToWord at hChk
  dsimp only at hChk
  cases hUnw : symUnwrapWord env 512 (wordAssumptions inK 10 3) 256 outK
      (Pattern.appList (.const fnName 0) (argHoles.map Pattern.hole)) with
  | none => simp [hUnw] at hChk
  | some pNat =>
    rw [hUnw] at hChk
    have hpApp : (Pattern.appList (.const fnName 0) (argHoles.map Pattern.hole)).closedAt 0 = true :=
      Pattern.closedAt_appList (f := .const fnName 0) rfl (holes_closedAt argHoles)
    have hpNat0 := symUnwrapWord_closedAt hσ hAss hBytes hpApp hUnw
    have he3' : EvalTo env maxBytes (slot 3) (.nat (ν 3)) := hν3 ▸ heSlot3
    have hHolesσ : expected.HolesOk env maxBytes σ ν := holesOk_1word he3' hHoles
    have heRes := symToNatExpr_sound hσ hAss hBytes hpNat0 (args := []) (fun _ h => nomatch h)
      (beq_iff_eq.mp hChk) hHolesσ hEval
    have hWS := (symUnwrapWord_sound hσ hAss hBytes hpApp hUnw heRes).2
    simp only [Pattern.fill_appList, Pattern.fill] at hWS
    rw [map_fill_holes] at hWS
    rwa [map_subst_1word (extra := extra) hSlot10 hHolesRange] at hWS

def check2WordsToWord (env : Decls) (inK₁ inK₂ outK : WordKind) (fnName : Name)
    (argHoles : List Nat) (expected : NatExpr) : Bool :=
  let assump := wordAssumptions inK₁ 10 3 ++ wordAssumptions inK₂ 20 4
  match symUnwrapWord env 512 assump 256 outK
      (Pattern.appList (.const fnName 0) (argHoles.map Pattern.hole)) with
  | some pNat => symToNatExpr env 512 assump 256 256 pNat [] == some expected
  | none => false

theorem map_subst_2words {extra slot₁ slot₂ : Nat → Spec.Term} {tW₁ tW₂ : Spec.Term}
    (h10 : slot₁ 10 = tW₁) (h20 : slot₂ 20 = tW₂) :
    ∀ {argHoles : List Nat},
      (∀ h ∈ argHoles, h < 3 ∨ h = 10 ∨ h = 20) →
      argHoles.map (fun i =>
        if i < 3 then extra i
        else if i == 3 || (10 ≤ i && i < 15) then slot₁ i
        else slot₂ i) =
      argHoles.map (fun i =>
        if i < 3 then extra i
        else if i == 10 then tW₁
        else if i == 20 then tW₂
        else .stuck)
  | [], _ => rfl
  | h :: hs, hall => by
    have hh := hall h List.mem_cons_self
    have htl := map_subst_2words (extra := extra) h10 h20
      (fun x hx => hall x (List.mem_cons_of_mem h hx))
    dsimp only [List.map]
    rw [htl]
    rcases hh with hlt | rfl | rfl
    · simp [hlt]
    · simp [h10]
    · simp [h20]

theorem holesOk_2words {env : Decls} {maxBytes : Nat}
    {extra slot₁ slot₂ : Nat → Spec.Term} {ν : Nat → Nat}
    (he3 : EvalTo env maxBytes (slot₁ 3) (.nat (ν 3)))
    (he4 : EvalTo env maxBytes (slot₂ 4) (.nat (ν 4))) :
    ∀ {ne : NatExpr},
      ne.HolesOk env maxBytes
        (fun i =>
          if i < 3 then extra i
          else if i == 3 then .lit (.natVal (ν 3))
          else if i == 4 then .lit (.natVal (ν 4))
          else .stuck) ν →
      ne.HolesOk env maxBytes
        (fun i =>
          if i < 3 then extra i
          else if i == 3 || (10 ≤ i && i < 15) then slot₁ i
          else slot₂ i) ν := by
  intro ne hh
  induction ne with
  | lit _ => trivial
  | succ _ iha => exact iha hh
  | bin _ _ _ iha ihb => exact ⟨iha hh.1, ihb hh.2⟩
  | hole id =>
    dsimp [NatExpr.HolesOk] at hh ⊢
    by_cases hlt : id < 3
    · simp only [hlt, ite_true] at hh ⊢; exact hh
    · simp only [hlt, ite_false] at hh ⊢
      by_cases h3 : (id == 3) = true
      · have hid : id = 3 := beq_iff_eq.mp h3
        subst hid; simpa using he3
      · simp only [h3, Bool.false_eq_true, ite_false, Bool.false_or] at hh ⊢
        by_cases h4 : (id == 4) = true
        · have hid : id = 4 := beq_iff_eq.mp h4
          subst hid; simpa using he4
        · simp [h4, EvalTo] at hh
          obtain ⟨f, hf⟩ := hh
          cases f <;> simp [Spec.eval, Spec.step] at hf

theorem check2WordsToWord_sound {env : Decls} {maxBytes : Nat}
    {inK₁ inK₂ outK : WordKind} {fnName : Name} {argHoles : List Nat}
    {expected : NatExpr} {extra : Nat → Spec.Term} {ν : Nat → Nat}
    {tW₁ tW₂ : Spec.Term} {a b res : Nat}
    (hExtra : ∀ i, Spec.Term.Closed (extra i))
    (hBytes : 512 ≤ maxBytes)
    (hHolesRange : ∀ h ∈ argHoles, h < 3 ∨ h = 10 ∨ h = 20)
    (hChk : check2WordsToWord env inK₁ inK₂ outK fnName argHoles expected = true)
    (hW₁ : WordSpec env maxBytes inK₁ a tW₁)
    (hW₂ : WordSpec env maxBytes inK₂ b tW₂)
    (hν3 : ν 3 = a) (hν4 : ν 4 = b)
    (hHoles : expected.HolesOk env maxBytes
      (fun i =>
        if i < 3 then extra i
        else if i == 3 then .lit (.natVal (ν 3))
        else if i == 4 then .lit (.natVal (ν 4))
        else .stuck) ν)
    (hEval : expected.eval maxBytes ν = some res) :
    WordSpec env maxBytes outK res
      (Spec.Term.appList (.const fnName 0)
        (argHoles.map (fun i =>
          if i < 3 then extra i
          else if i == 10 then tW₁
          else if i == 20 then tW₂
          else .stuck))) := by
  obtain ⟨slot₁, hSlotC₁, hSlot10, heSlot3, hSlotAss₁⟩ :=
    exists_wordSlot 10 3 (by decide) hW₁
  obtain ⟨slot₂, hSlotC₂, hSlot20, heSlot4, hSlotAss₂⟩ :=
    exists_wordSlot 20 4 (by decide) hW₂
  let σ : Nat → Spec.Term := fun i =>
    if i < 3 then extra i
    else if i == 3 || (10 ≤ i && i < 15) then slot₁ i
    else slot₂ i
  have hσ : ∀ i, Spec.Term.Closed (σ i) := by
    intro i; dsimp [σ]
    split
    · exact hExtra i
    · split
      · exact hSlotC₁ i
      · exact hSlotC₂ i
  have hAss₁ : AssumptionsHold env maxBytes σ (wordAssumptions inK₁ 10 3) :=
    hSlotAss₁ σ (by simp [σ]) (fun j hj => by
      have h1 : ¬ (10 + j < 3) := by omega
      have h2 : 10 ≤ 10 + j ∧ 10 + j < 15 := by omega
      simp [σ, h1, h2])
  have hAss₂ : AssumptionsHold env maxBytes σ (wordAssumptions inK₂ 20 4) :=
    hSlotAss₂ σ (by simp [σ]) (fun j hj => by
      have h1 : ¬ (20 + j < 3) := by omega
      have h2 : ¬ ((20 + j == 3 || (10 ≤ 20 + j && 20 + j < 15)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [σ, h1, h2, Bool.false_eq_true, ite_false])
  have hAss : AssumptionsHold env maxBytes σ
      (wordAssumptions inK₁ 10 3 ++ wordAssumptions inK₂ 20 4) := by
    intro x hx; rcases List.mem_append.mp hx with h1 | h2
    · exact hAss₁ x h1
    · exact hAss₂ x h2
  unfold check2WordsToWord at hChk
  dsimp only at hChk
  cases hUnw : symUnwrapWord env 512 (wordAssumptions inK₁ 10 3 ++ wordAssumptions inK₂ 20 4)
      256 outK (Pattern.appList (.const fnName 0) (argHoles.map Pattern.hole)) with
  | none => simp [hUnw] at hChk
  | some pNat =>
    rw [hUnw] at hChk
    have hpApp : (Pattern.appList (.const fnName 0) (argHoles.map Pattern.hole)).closedAt 0 = true :=
      Pattern.closedAt_appList (f := .const fnName 0) rfl (holes_closedAt argHoles)
    have hpNat0 := symUnwrapWord_closedAt hσ hAss hBytes hpApp hUnw
    have hHolesσ := holesOk_2words (hν3 ▸ heSlot3) (hν4 ▸ heSlot4) hHoles
    have heRes := symToNatExpr_sound hσ hAss hBytes hpNat0 (args := []) (fun _ h => nomatch h)
      (beq_iff_eq.mp hChk) hHolesσ hEval
    have hWS := (symUnwrapWord_sound hσ hAss hBytes hpApp hUnw heRes).2
    simp only [Pattern.fill_appList, Pattern.fill] at hWS
    rw [map_fill_holes] at hWS
    rwa [map_subst_2words (extra := extra) hSlot10 hSlot20 hHolesRange] at hWS

def condPat (rel : CmpRel) (pA pB : Pattern) : Pattern :=
  match rel with
  | .eq => .app (.app (.const ``Nat.beq 0) pA) pB
  | .le => .app (.app (.const ``Nat.ble 0) pA) pB
  | .lt => .app (.app (.const ``Nat.ble 0) (.app (.const ``Nat.succ 0) pA)) pB

def evalCmpRel (rel : CmpRel) (a b : Nat) : Bool :=
  match rel with
  | .eq => a == b
  | .le => decide (a ≤ b)
  | .lt => decide (a < b)

def checkBoolOrDecBranch (env : Decls) (assump : List Assumption) (fnName : Name)
    (argPats : List Pattern) (returnsDec : Bool) (expected : Bool) : Bool :=
  if returnsDec then
    match symWhnf env 512 assump 256 (.const fnName 0) argPats with
    | some (.ctor c [pBool, _]) =>
      c == ``Decidable.intro &&
      match symWhnf env 512 assump 256 pBool [] with
      | some (.ctor cb []) => cb == boolCtorName expected
      | _ => false
    | _ => false
  else
    match symWhnf env 512 assump 256 (.const fnName 0) argPats with
    | some (.ctor cb []) => cb == boolCtorName expected
    | _ => false

def wordCmpBaseAssumptions (inK : WordKind) (rel : CmpRel) : List Assumption :=
  wordAssumptions inK 10 3 ++ wordAssumptions inK 20 4 ++
    [⟨.hole 3, .natHole 3⟩, ⟨.hole 4, .natHole 4⟩] ++
    (if rel == .lt then [⟨.app (.const ``Nat.succ 0) (.hole 3), .natHoleSucc 3⟩] else [])

def check2WordsCmp (env : Decls) (inK : WordKind) (fnName : Name)
    (argHoles : List Nat) (rel : CmpRel) (returnsDec : Bool) : Bool :=
  let base := wordCmpBaseAssumptions inK rel
  let argPats := argHoles.map Pattern.hole
  let cPat := condPat rel (.hole 3) (.hole 4)
  checkBoolOrDecBranch env (base ++ [⟨cPat, .ctor ``Bool.true []⟩]) fnName argPats returnsDec true &&
  checkBoolOrDecBranch env (base ++ [⟨cPat, .ctor ``Bool.false []⟩]) fnName argPats returnsDec false

theorem evalCondPat_sound {env : Decls} {maxBytes : Nat} (rel : CmpRel)
    {tA tB : Spec.Term} {a b : Nat}
    (heA : EvalTo env maxBytes tA (.nat a))
    (heB : EvalTo env maxBytes tB (.nat b))
    (hLtOk : rel = .lt → Spec.numBytes (a + 1) ≤ maxBytes) :
    EvalTo env maxBytes
      ((condPat rel (.hole 3) (.hole 4)).fill (fun | 3 => tA | 4 => tB | _ => .stuck))
      (.ctor (boolCtorName (evalCmpRel rel a b)) []) := by
  cases rel with
  | eq =>
    simpa [condPat, Pattern.fill, evalCmpRel] using evalNatBeq_term heA heB
  | le =>
    simpa [condPat, Pattern.fill, evalCmpRel] using evalNatBle_term heA heB
  | lt =>
    obtain ⟨fA, hfA⟩ := heA
    have heA1 : EvalTo env maxBytes (.app (.const ``Nat.succ 0) tA) (.nat (a + 1)) :=
      ⟨fA + 2, by simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hfA,
        Spec.numeral, hLtOk rfl, bind, Option.bind]⟩
    have hlt_eq : decide (a + 1 ≤ b) = decide (a < b) := by
      by_cases h : a < b
      · rw [decide_eq_true (show a + 1 ≤ b from h), decide_eq_true h]
      · rw [decide_eq_false (show ¬(a + 1 ≤ b) from h), decide_eq_false h]
    simpa [condPat, Pattern.fill, evalCmpRel, hlt_eq] using evalNatBle_term heA1 heB

theorem check2WordsCmp_sound {env : Decls} {maxBytes : Nat}
    {inK : WordKind} {fnName : Name} {argHoles : List Nat}
    {rel : CmpRel} {returnsDec : Bool}
    {extra : Nat → Spec.Term} {tW₁ tW₂ : Spec.Term} {a b : Nat}
    (hExtra : ∀ i, Spec.Term.Closed (extra i))
    (hBytes : 512 ≤ maxBytes)
    (hHolesRange : ∀ h ∈ argHoles, h < 3 ∨ h = 10 ∨ h = 20)
    (hChk : check2WordsCmp env inK fnName argHoles rel returnsDec = true)
    (hW₁ : WordSpec env maxBytes inK a tW₁)
    (hW₂ : WordSpec env maxBytes inK b tW₂)
    (hLtOk : rel = .lt → Spec.numBytes (a + 1) ≤ maxBytes) :
    let tApp := Spec.Term.appList (.const fnName 0)
      (argHoles.map (fun i =>
        if i < 3 then extra i
        else if i == 10 then tW₁
        else if i == 20 then tW₂
        else .stuck))
    if returnsDec then
      DecSpec env maxBytes (evalCmpRel rel a b) tApp
    else
      Spec.Term.Closed tApp ∧
        EvalTo env maxBytes tApp (.ctor (boolCtorName (evalCmpRel rel a b)) []) := by
  obtain ⟨slot₁, hSlotC₁, hSlot10, heSlot3, hSlotAss₁⟩ :=
    exists_wordSlot 10 3 (by decide) hW₁
  obtain ⟨slot₂, hSlotC₂, hSlot20, heSlot4, hSlotAss₂⟩ :=
    exists_wordSlot 20 4 (by decide) hW₂
  let σ : Nat → Spec.Term := fun i =>
    if i < 3 then extra i
    else if i == 3 || (10 ≤ i && i < 15) then slot₁ i
    else slot₂ i
  have hσ : ∀ i, Spec.Term.Closed (σ i) := by
    intro i; dsimp [σ]
    split
    · exact hExtra i
    · split
      · exact hSlotC₁ i
      · exact hSlotC₂ i
  have hAss₁ : AssumptionsHold env maxBytes σ (wordAssumptions inK 10 3) :=
    hSlotAss₁ σ (by simp [σ]) (fun j hj => by
      have h1 : ¬ (10 + j < 3) := by omega
      have h2 : 10 ≤ 10 + j ∧ 10 + j < 15 := by omega
      simp [σ, h1, h2])
  have hAss₂ : AssumptionsHold env maxBytes σ (wordAssumptions inK 20 4) :=
    hSlotAss₂ σ (by simp [σ]) (fun j hj => by
      have h1 : ¬ (20 + j < 3) := by omega
      have h2 : ¬ ((20 + j == 3 || (10 ≤ 20 + j && 20 + j < 15)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [σ, h1, h2, Bool.false_eq_true, ite_false])
  have heCond : EvalTo env maxBytes ((condPat rel (.hole 3) (.hole 4)).fill σ)
      (.ctor (boolCtorName (evalCmpRel rel a b)) []) := by
    have he0 := evalCondPat_sound rel heSlot3 heSlot4 hLtOk
    have hfillEq : (condPat rel (.hole 3) (.hole 4)).fill σ =
        (condPat rel (.hole 3) (.hole 4)).fill (fun | 3 => slot₁ 3 | 4 => slot₂ 4 | _ => .stuck) := by
      cases rel <;> simp [condPat, Pattern.fill, σ]
    rwa [hfillEq]
  rcases Bool.and_eq_true_iff.mp hChk with ⟨hT, hF⟩
  have hAssBase : AssumptionsHold env maxBytes σ (wordCmpBaseAssumptions inK rel) := by
    intro x hx
    unfold wordCmpBaseAssumptions at hx
    rcases List.mem_append.mp hx with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hAss₁ x h1
        · exact hAss₂ x h2
      · simp at h3; rcases h3 with rfl | rfl
        · exact ⟨a, by simpa [σ] using heSlot3, by simpa [Pattern.fill, σ] using heSlot3⟩
        · exact ⟨b, by simpa [σ] using heSlot4, by simpa [Pattern.fill, σ] using heSlot4⟩
    · by_cases hlt : rel = .lt
      · subst hlt
        simp at h4; subst h4
        obtain ⟨f3, hf3⟩ := heSlot3
        have hnb1 := hLtOk rfl
        have hσ3 : σ 3 = slot₁ 3 := by simp [σ]
        exact ⟨a, hnb1, hσ3 ▸ ⟨f3, hf3⟩,
          ⟨f3 + 2, by simp [Pattern.fill, hσ3, Spec.eval, Spec.step, Spec.constant,
            Spec.primitive?, hf3, Spec.numeral, hnb1, bind, Option.bind]⟩⟩
      · have hne : (rel == .lt) = false := beq_eq_false_iff_ne.mpr hlt
        simp [hne] at h4
  have runBr : ∀ (ok : Bool),
      evalCmpRel rel a b = ok →
      checkBoolOrDecBranch env
        (wordCmpBaseAssumptions inK rel ++
          [⟨condPat rel (.hole 3) (.hole 4), .ctor (boolCtorName ok) []⟩])
        fnName (argHoles.map Pattern.hole) returnsDec ok = true →
      let tApp := Spec.Term.appList (.const fnName 0)
        (argHoles.map (fun i =>
          if i < 3 then extra i else if i == 10 then tW₁ else if i == 20 then tW₂ else .stuck))
      if returnsDec then DecSpec env maxBytes ok tApp
      else Spec.Term.Closed tApp ∧ EvalTo env maxBytes tApp (.ctor (boolCtorName ok) []) := by
    intro ok hokEq hBr
    let assAll : List Assumption :=
      wordCmpBaseAssumptions inK rel ++
        [⟨condPat rel (.hole 3) (.hole 4), .ctor (boolCtorName ok) []⟩]
    have hAssAll : AssumptionsHold env maxBytes σ assAll := by
      intro x hx
      rcases List.mem_append.mp hx with hBase | h3
      · exact hAssBase x hBase
      · simp at h3; subst h3
        exact ⟨fun _ h => by simp at h, hokEq ▸ heCond⟩
    have hcApp : Spec.Term.Closed
        (Spec.Term.appList (.const fnName 0) (argHoles.map σ)) := by
      have h0 := Pattern.fill_closedAt hσ
        (Pattern.closedAt_appList (f := .const fnName 0) rfl (holes_closedAt argHoles))
      simp only [Pattern.fill_appList, Pattern.fill] at h0
      rwa [map_fill_holes] at h0
    rw [map_subst_2words (extra := extra) hSlot10 hSlot20 hHolesRange] at hcApp
    change checkBoolOrDecBranch env assAll fnName (argHoles.map Pattern.hole) returnsDec ok = true at hBr
    unfold checkBoolOrDecBranch at hBr
    cases returnsDec with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hBr ⊢
      cases hw : symWhnf env 512 assAll 256 (.const fnName 0) (argHoles.map Pattern.hole) with
      | none => simp [hw] at hBr
      | some sv =>
        rw [hw] at hBr
        have hsv := symWhnf_sound hσ hAssAll hBytes (p := .const fnName 0) rfl
          (holes_closedAt argHoles) hw
        cases sv with
        | ctor cb cfs =>
          match cfs with
          | [] =>
            have hcb : cb = boolCtorName ok := beq_iff_eq.mp hBr
            subst hcb
            have hsv2 := hsv.2
            simp only [Pattern.fill_appList, Pattern.fill] at hsv2
            rw [map_fill_holes] at hsv2
            rw [map_subst_2words (extra := extra) hSlot10 hSlot20 hHolesRange] at hsv2
            exact ⟨hcApp, hsv2⟩
          | _ :: _ => simp at hBr
        | _ => simp at hBr
    | true =>
      simp only [ite_true] at hBr ⊢
      cases hw : symWhnf env 512 assAll 256 (.const fnName 0) (argHoles.map Pattern.hole) with
      | none => simp [hw] at hBr
      | some sv =>
        rw [hw] at hBr
        have hsv := symWhnf_sound hσ hAssAll hBytes (p := .const fnName 0) rfl
          (holes_closedAt argHoles) hw
        cases sv with
        | ctor c fs =>
          match fs with
          | [pBool, pPf] =>
            dsimp only at hBr
            rcases Bool.and_eq_true_iff.mp hBr with ⟨hcEq, hBr2⟩
            have hc : c = ``Decidable.intro := beq_iff_eq.mp hcEq
            subst hc
            have hpB0 := hsv.1 pBool (by simp)
            have hpP0 := hsv.1 pPf (by simp)
            cases hwB : symWhnf env 512 assAll 256 pBool [] with
            | none => simp [hwB] at hBr2
            | some svB =>
              rw [hwB] at hBr2
              have hsvB := symWhnf_sound hσ hAssAll hBytes hpB0 (args := [])
                (fun _ h => nomatch h) hwB
              cases svB with
              | ctor cb cfs =>
                match cfs with
                | [] =>
                  have hcb : cb = boolCtorName ok := beq_iff_eq.mp hBr2
                  subst hcb
                  have hsv2 := hsv.2
                  have hsvB2 := hsvB.2
                  simp only [Pattern.fill_appList, Pattern.fill, List.map] at hsv2 hsvB2
                  rw [map_fill_holes] at hsv2
                  rw [map_subst_2words (extra := extra) hSlot10 hSlot20 hHolesRange] at hsv2
                  exact ⟨hcApp, pBool.fill σ, pPf.fill σ,
                    Pattern.fill_closedAt hσ hpB0, Pattern.fill_closedAt hσ hpP0,
                    hsvB2, hsv2⟩
                | _ :: _ => simp at hBr2
              | _ => simp at hBr2
          | [] | [_] | _ :: _ :: _ :: _ => simp at hBr
        | _ => simp at hBr
  cases hok : evalCmpRel rel a b with
  | true => exact runBr true hok (by simpa [boolCtorName] using hT)
  | false => exact runBr false hok (by simpa [boolCtorName] using hF)

/-! ## `Fin`, `BitVec`, and `FixedKind` environment checkers -/

def finBinNatExpr : FinBinKind → NatExpr
  | .add => .bin .mod (.bin .add (.hole 3) (.hole 4)) (.hole 0)
  | .sub => .bin .mod (.bin .add (.bin .sub (.hole 0) (.hole 4)) (.hole 3)) (.hole 0)
  | .mul => .bin .mod (.bin .mul (.hole 3) (.hole 4)) (.hole 0)
  | .land => .bin .mod (.bin .land (.hole 3) (.hole 4)) (.hole 0)
  | .lor => .bin .mod (.bin .lor (.hole 3) (.hole 4)) (.hole 0)
  | .xor => .bin .mod (.bin .xor (.hole 3) (.hole 4)) (.hole 0)
  | .shiftLeft => .bin .mod (.bin .shiftLeft (.hole 3) (.hole 4)) (.hole 0)
  | .shiftRight => .bin .mod (.bin .shiftRight (.hole 3) (.hole 4)) (.hole 0)

def finBinFnName : FinBinKind → Name
  | .add => ``Fin.add
  | .sub => ``Fin.sub
  | .mul => ``Fin.mul
  | .land => ``Fin.land
  | .lor => ``Fin.lor
  | .xor => ``Fin.xor
  | .shiftLeft => ``Fin.shiftLeft
  | .shiftRight => ``Fin.shiftRight

def allFinBinKinds : List FinBinKind :=
  [.add, .sub, .mul, .land, .lor, .xor, .shiftLeft, .shiftRight]

def checkFinOps (env : Decls) : Bool :=
  checkNatArgsToWord env ``Fin.ofNat [0, 1, 2] .fin (.bin .mod (.hole 2) (.hole 0)) &&
  check1WordToNat env .fin ``Fin.val [0, 10] &&
  check1WordToNat env .fin ``Fin.toNat [0, 10] &&
  check1WordToWord env .fin .fin ``Fin.succ [0, 10] (.bin .add (.hole 3) (.lit 1)) &&
  allFinBinKinds.all (fun op =>
    check2WordsToWord env .fin .fin .fin (finBinFnName op) [0, 10, 20] (finBinNatExpr op)) &&
  check2WordsToWord env .fin .fin .fin ``Fin.div [0, 10, 20] (.bin .div (.hole 3) (.hole 4)) &&
  check2WordsToWord env .fin .fin .fin ``Fin.mod [0, 10, 20] (.bin .mod (.hole 3) (.hole 4)) &&
  check1WordToWord env .fin .fin ``Fin.modn [0, 10, 1] (.bin .mod (.hole 3) (.hole 1)) &&
  check2WordsCmp env .fin ``instDecidableEqFin [0, 10, 20] .eq true &&
  check2WordsCmp env .fin ``Fin.decLt [0, 10, 20] .lt true &&
  check2WordsCmp env .fin ``Fin.decLe [0, 10, 20] .le true

def bvPow2 : NatExpr := .bin .pow (.lit 2) (.hole 0)

def bvUnaryFnName : BvUnaryKind → Name
  | .neg => ``BitVec.neg
  | .not => ``BitVec.not

def bvUnaryNatExpr : BvUnaryKind → NatExpr
  | .neg => .bin .mod (.bin .sub bvPow2 (.hole 3)) bvPow2
  | .not => .bin .xor (.bin .sub bvPow2 (.lit 1)) (.hole 3)

def bvBinFnName : BvBinKind → Name
  | .add => ``BitVec.add
  | .sub => ``BitVec.sub
  | .mul => ``BitVec.mul

def bvBinNatExpr : BvBinKind → NatExpr
  | .add => .bin .mod (.bin .add (.hole 3) (.hole 4)) bvPow2
  | .sub => .bin .mod (.bin .add (.bin .sub bvPow2 (.hole 4)) (.hole 3)) bvPow2
  | .mul => .bin .mod (.bin .mul (.hole 3) (.hole 4)) bvPow2

def bvDirectBinFnName : BvDirectBinKind → Name
  | .udiv => ``BitVec.udiv
  | .umod => ``BitVec.umod
  | .and => ``BitVec.and
  | .or => ``BitVec.or
  | .xor => ``BitVec.xor

def bvDirectBinArith : BvDirectBinKind → NatArithOp
  | .udiv => .div
  | .umod => .mod
  | .and => .land
  | .or => .lor
  | .xor => .xor

def allBvDirectBinKinds : List BvDirectBinKind :=
  [.udiv, .umod, .and, .or, .xor]

def checkBitVecOps (env : Decls) : Bool :=
  checkNatArgsToWord env ``BitVec.ofNat [0, 1] .bitvec (.bin .mod (.hole 1) bvPow2) &&
  checkNatArgsToWord env ``BitVec.ofNatLT [0, 1, 2] .bitvec (.hole 1) &&
  check1WordToNat env .bitvec ``BitVec.toNat [0, 10] &&
  check1WordToWord env .bitvec .fin ``BitVec.toFin [0, 10] (.hole 3) &&
  check1WordToWord env .bitvec .bitvec ``BitVec.neg [0, 10] (bvUnaryNatExpr .neg) &&
  check1WordToWord env .bitvec .bitvec ``BitVec.not [0, 10] (bvUnaryNatExpr .not) &&
  check2WordsToWord env .bitvec .bitvec .bitvec ``BitVec.add [0, 10, 20] (bvBinNatExpr .add) &&
  check2WordsToWord env .bitvec .bitvec .bitvec ``BitVec.sub [0, 10, 20] (bvBinNatExpr .sub) &&
  check2WordsToWord env .bitvec .bitvec .bitvec ``BitVec.mul [0, 10, 20] (bvBinNatExpr .mul) &&
  allBvDirectBinKinds.all (fun op =>
    check2WordsToWord env .bitvec .bitvec .bitvec (bvDirectBinFnName op) [0, 10, 20]
      (.bin (bvDirectBinArith op) (.hole 3) (.hole 4))) &&
  check1WordToWord env .bitvec .bitvec ``BitVec.shiftLeft [0, 10, 1]
    (.bin .mod (.bin .shiftLeft (.hole 3) (.hole 1)) bvPow2) &&
  check1WordToWord env .bitvec .bitvec ``BitVec.ushiftRight [0, 10, 1]
    (.bin .shiftRight (.hole 3) (.hole 1)) &&
  check2WordsToWord env .bitvec .bitvec .bitvec ``BitVec.append [0, 1, 10, 20]
    (.bin .lor (.bin .shiftLeft (.hole 3) (.hole 1)) (.hole 4)) &&
  check1WordToWord env .bitvec .bitvec ``BitVec.extractLsb' [0, 1, 2, 10]
    (.bin .mod (.bin .shiftRight (.hole 3) (.hole 1)) (.bin .pow (.lit 2) (.hole 2))) &&
  check2WordsCmp env .bitvec ``BitVec.decEq [0, 10, 20] .eq true &&
  check2WordsCmp env .bitvec ``instDecidableLtBitVec [0, 10, 20] .lt true &&
  check2WordsCmp env .bitvec ``instDecidableLeBitVec [0, 10, 20] .le true &&
  check2WordsCmp env .bitvec ``BitVec.ult [0, 10, 20] .lt false &&
  check2WordsCmp env .bitvec ``BitVec.ule [0, 10, 20] .le false

namespace FixedKind

def typePrefix : FixedKind → Name
  | .u8 => `UInt8 | .u16 => `UInt16 | .u32 => `UInt32 | .u64 => `UInt64
  | .i8 => `Int8  | .i16 => `Int16  | .i32 => `Int32  | .i64 => `Int64

def fn (k : FixedKind) (sub : String) : Name :=
  .str k.typePrefix sub

def toMethodName : FixedKind → String
  | .u8 => "toUInt8"   | .u16 => "toUInt16" | .u32 => "toUInt32" | .u64 => "toUInt64"
  | .i8 => "toInt8"    | .i16 => "toInt16"  | .i32 => "toInt32"  | .i64 => "toInt64"

def castFnName (src dst : FixedKind) : Name :=
  src.fn dst.toMethodName

theorem pow2_bits_eq_modulus (k : FixedKind) : 2 ^ k.bits = k.modulus := by
  cases k <;> rfl

end FixedKind

def allFixedKinds : List FixedKind :=
  [.u8, .u16, .u32, .u64, .i8, .i16, .i32, .i64]

def unsignedFixedKinds : List FixedKind :=
  [.u8, .u16, .u32, .u64]

def fixedBinSubName : FixedBinKind → String
  | .add => "add" | .sub => "sub" | .mul => "mul"
  | .div => "div" | .mod => "mod"
  | .land => "land" | .lor => "lor" | .xor => "xor"
  | .shiftLeft => "shiftLeft" | .shiftRight => "shiftRight"

def fixedCommonBinNatExpr (k : FixedKind) : FixedBinKind → Option NatExpr
  | .add => some (.bin .mod (.bin .add (.hole 3) (.hole 4)) (.lit k.modulus))
  | .sub => some (.bin .mod (.bin .add (.bin .sub (.lit k.modulus) (.hole 4)) (.hole 3)) (.lit k.modulus))
  | .mul => some (.bin .mod (.bin .mul (.hole 3) (.hole 4)) (.lit k.modulus))
  | .land => some (.bin .land (.hole 3) (.hole 4))
  | .lor => some (.bin .lor (.hole 3) (.hole 4))
  | .xor => some (.bin .xor (.hole 3) (.hole 4))
  | _ => none

def checkFixedKind (env : Decls) (k : FixedKind) : Bool :=
  let wk := k.toWordKind
  let modLit := NatExpr.lit k.modulus
  let onesLit := NatExpr.lit (k.modulus - 1)
  let common :=
    checkNatArgsToWord env (k.fn "ofNat") [0] wk (.bin .mod (.hole 0) modLit) &&
    check1WordToWord env wk .bitvec (k.fn "toBitVec") [10] (.hole 3) &&
    check1WordToWord env wk wk (k.fn "neg") [10] (.bin .mod (.bin .sub modLit (.hole 3)) modLit) &&
    check1WordToWord env wk wk (k.fn "complement") [10] (.bin .xor onesLit (.hole 3)) &&
    check2WordsToWord env wk wk wk (k.fn "add") [10, 20]
      (.bin .mod (.bin .add (.hole 3) (.hole 4)) modLit) &&
    check2WordsToWord env wk wk wk (k.fn "sub") [10, 20]
      (.bin .mod (.bin .add (.bin .sub modLit (.hole 4)) (.hole 3)) modLit) &&
    check2WordsToWord env wk wk wk (k.fn "mul") [10, 20]
      (.bin .mod (.bin .mul (.hole 3) (.hole 4)) modLit) &&
    check2WordsToWord env wk wk wk (k.fn "land") [10, 20] (.bin .land (.hole 3) (.hole 4)) &&
    check2WordsToWord env wk wk wk (k.fn "lor") [10, 20] (.bin .lor (.hole 3) (.hole 4)) &&
    check2WordsToWord env wk wk wk (k.fn "xor") [10, 20] (.bin .xor (.hole 3) (.hole 4)) &&
    check2WordsCmp env wk (k.fn "decEq") [10, 20] .eq true
  if k.isSigned then
    common &&
    check1WordToWord env .bitvec wk (k.fn "ofBitVec") [10] (.hole 3)
  else
    common &&
    checkNatArgsToWord env (k.fn "ofNatLT") [0, 1] wk (.hole 0) &&
    check1WordToNat env wk (k.fn "toNat") [10] &&
    check2WordsToWord env wk wk wk (k.fn "div") [10, 20] (.bin .div (.hole 3) (.hole 4)) &&
    check2WordsToWord env wk wk wk (k.fn "mod") [10, 20] (.bin .mod (.hole 3) (.hole 4)) &&
    check2WordsToWord env wk wk wk (k.fn "shiftLeft") [10, 20]
      (.bin .mod (.bin .shiftLeft (.hole 3) (.bin .mod (.hole 4) (.lit k.bits))) modLit) &&
    check2WordsToWord env wk wk wk (k.fn "shiftRight") [10, 20]
      (.bin .shiftRight (.hole 3) (.bin .mod (.hole 4) (.lit k.bits))) &&
    check2WordsCmp env wk (k.fn "decLt") [10, 20] .lt true &&
    check2WordsCmp env wk (k.fn "decLe") [10, 20] .le true &&
    unsignedFixedKinds.all (fun dst =>
      if dst == k then true
      else
        let ne := if k.bits ≤ dst.bits then .hole 3 else .bin .mod (.hole 3) (.lit dst.modulus)
        check1WordToWord env wk dst.toWordKind (k.castFnName dst) [10] ne)

def checkFixedOps (env : Decls) : Bool :=
  allFixedKinds.all (checkFixedKind env)

def checkScalarEnv (env : Decls) : Bool :=
  hasStandardDecidable env &&
  checkNatLog2 env &&
  checkIntOps env &&
  checkFinOps env &&
  checkBitVecOps env &&
  checkFixedOps env

/-! ## 4. `Cache.Valid`, `CacheState`, constant folding, and `evalScalarEntry_sound` -/

namespace Cache

def Valid (env : Decls) (maxBytes : Nat) (cache : Cache) : Prop :=
  cache.decls.WF ∧
  (cache.stdInit = true → Compare.checkStdInit env = true) ∧
  (cache.stdScalar = true → checkScalarEnv env = true) ∧
  ∀ idx d, cache.getDecl? idx = some d → CompiledDecl env maxBytes cache d

theorem Valid.coreValid {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) : CoreValid env maxBytes cache :=
  ⟨h.1, h.2.1, h.2.2.2⟩

theorem valid_empty (env : Decls) (maxBytes : Nat) : Valid env maxBytes Cache.empty := by
  have hc := coreValid_empty env maxBytes
  exact ⟨hc.1, hc.2.1, fun h => by simp [Cache.empty] at h, hc.2.2⟩

theorem valid_markStdInit {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (hStd : Compare.checkStdInit env = true) :
    Valid env maxBytes cache.markStdInit := by
  have hc := coreValid_markStdInit h.coreValid hStd
  exact ⟨hc.1, hc.2.1, h.2.2.1, hc.2.2⟩

theorem valid_markStdScalar {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (hSc : checkScalarEnv env = true) :
    Valid env maxBytes cache.markStdScalar := by
  have hc := coreValid_markStdScalar h.coreValid
  exact ⟨hc.1, hc.2.1, fun _ => hSc, hc.2.2⟩

theorem valid_addUnknown {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (n : Name) :
    Valid env maxBytes (cache.addUnknown n) := by
  have hc := coreValid_addUnknown h.coreValid n
  exact ⟨hc.1, hc.2.1, h.2.2.1, hc.2.2⟩

theorem valid_addDecl {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (n : Name) (d : Decl)
    (hd : CompiledDecl env maxBytes (cache.addDecl n d).2 d) :
    Valid env maxBytes (cache.addDecl n d).2 := by
  have hc := coreValid_addDecl h.coreValid n d hd
  exact ⟨hc.1, hc.2.1, h.2.2.1, hc.2.2⟩

theorem valid_addDecls {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (ds : List (Name × Decl))
    (hds : ∀ p ∈ ds, CompiledDecl env maxBytes (cache.addDecls ds) p.2) :
    Valid env maxBytes (cache.addDecls ds) := by
  have hc := coreValid_addDecls h.coreValid ds hds
  exact ⟨hc.1, hc.2.1, fun hsc => h.2.2.1 (by rwa [stdScalar_addDecls] at hsc), hc.2.2⟩

end Cache

/--
Threads a `Cache` value together with a conditional validity proof
`Cache.Valid env maxBytes cRoot → Cache.Valid env maxBytes cache`.
-/
structure CacheState (env : Decls) (maxBytes : Nat) (cRoot : Cache) where
  cache : Cache
  valid : Cache.Valid env maxBytes cRoot → Cache.Valid env maxBytes cache

def CacheState.init (env : Decls) (maxBytes : Nat) (c : Cache) : CacheState env maxBytes c :=
  ⟨c, id⟩

structure UnknownUpdateRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache) where
  cs  : CacheState env maxBytes cRoot
  ext : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache

def CacheState.addUnknown {env : Decls} {maxBytes : Nat} {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (n : Name) :
    UnknownUpdateRes env maxBytes cRoot cs.cache :=
  { cs := ⟨cs.cache.addUnknown n, fun hR => Cache.valid_addUnknown (cs.valid hR) n⟩
    ext := fun _ => CacheExt.addUnknown cs.cache n }

def ensureStdScalarCache (env : Decls) (c : Cache) : Cache :=
  if c.stdScalar then c
  else if checkScalarEnv env then c.markStdScalar
  else c

theorem ensureStdScalarCache_valid {env : Decls} {maxBytes : Nat} {c : Cache}
    (hc : Cache.Valid env maxBytes c) :
    Cache.Valid env maxBytes (ensureStdScalarCache env c) := by
  unfold ensureStdScalarCache
  by_cases h1 : c.stdScalar = true
  · simp [h1, hc]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : checkScalarEnv env = true
    · simp [h2, Cache.valid_markStdScalar hc h2]
    · simp [h2, hc]

/-! ## Compile-time constant folding via `codeValid_of_eval1` -/

theorem worldExt_eq_of_size_eq {W₁ W₂ : Array Spec.Term}
    (hw : WorldExt W₁ W₂) (hsz : W₁.size = W₂.size) : W₁ = W₂ := by
  refine Array.ext hsz (fun i h₁ h₂ => ?_)
  have hget := hw.2 i h₁
  rw [Array.getElem?_eq_getElem h₂, Array.getElem?_eq_getElem h₁] at hget
  exact (Option.some.inj hget).symm

theorem codeValid_of_eval1 {env : Decls} {maxBytes : Nat} {cache : Cache}
    {code : Code} {vRes : Value} {termEnv : List Spec.Term} {tGoal : Spec.Term}
    (hCode : CodeValid env maxBytes cache code termEnv tGoal)
    (hEval1 : ∀ (cfg : Run.Config) (valEnv : Array Value) (s : State),
      cfg.env = env → cfg.maxBytes = maxBytes →
      Run.eval cfg 1 code valEnv s = some ⟨vRes, s, Nat.le_refl _⟩) :
    CodeValid env maxBytes cache (.val vRes) termEnv tGoal := by
  intro hclosed
  obtain ⟨htGoal, hrun⟩ := hCode hclosed
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  obtain ⟨W', hw', hh', hv'⟩ :=
    hrun cfg henv hmb hstd hce k hall W valEnv henvRep 1 s hs
      ⟨vRes, s, Nat.le_refl _⟩ hh (hEval1 cfg valEnv s henv hmb)
  have hsz1 : s.heap.size = W.size := by unfold HeapOk at hh; exact hh.1
  have hsz2 : s.heap.size = W'.size := by unfold HeapOk at hh'; exact hh'.1
  have hszW : W.size = W'.size := hsz1.symm.trans hsz2
  have hWeq : W = W' := worldExt_eq_of_size_eq hw' hszW
  subst hWeq
  exact ⟨W, WorldExt.refl W, hh', hv'⟩

def isImmediateVal : Value → Bool
  | .thunk _ => false
  | _ => true

def constArgVal? : Code → Option Value
  | .val v => if isImmediateVal v then some v else none
  | .erased => some .erased
  | _ => none

theorem eval_constArgVal {cfg : Run.Config} {forceEach : Bool}
    {c : Code} {v : Value} {valEnv : Array Value} {s : State}
    (h : constArgVal? c = some v) :
    ∃ r1 : Run.StepResult s.steps,
      Run.eval cfg 0 c valEnv s = some r1 ∧
      r1 = ⟨v, s, Nat.le_refl _⟩ ∧
      (if forceEach then Run.force cfg 0 v s else some ⟨v, s, Nat.le_refl _⟩) =
        some ⟨v, s, Nat.le_refl _⟩ := by
  cases c with
  | val w =>
    simp only [constArgVal?] at h
    split at h <;> simp at h
    next himm =>
      subst w
      refine ⟨⟨v, s, Nat.le_refl _⟩, by unfold Run.eval; rfl, rfl, ?_⟩
      cases forceEach with
      | false => rfl
      | true =>
        simp only [ite_true]
        cases v <;> first | (simp [isImmediateVal] at himm; done) | (unfold Run.force; rfl)
  | erased =>
    simp only [constArgVal?, Option.some.injEq] at h
    subst v
    refine ⟨⟨.erased, s, Nat.le_refl _⟩, by unfold Run.eval; rfl, rfl, ?_⟩
    cases forceEach with
    | false => rfl
    | true => simp only [ite_true]; unfold Run.force; rfl
  | _ => simp [constArgVal?] at h

def constArgValsLoop (codes : Array Code) (i : Nat) (acc : Array Value) : Option (Array Value) :=
  if h : i < codes.size then
    match constArgVal? codes[i] with
    | some v => constArgValsLoop codes (i + 1) (acc.push v)
    | none => none
  else
    some acc
termination_by codes.size - i

def constArgVals? (codes : Array Code) : Option (Array Value) :=
  constArgValsLoop codes 0 #[]

theorem evalArgs_of_constArgValsLoop {cfg : Run.Config} {forceEach : Bool}
    {codes : Array Code} {valEnv : Array Value} {s : State} :
    ∀ (i : Nat) (acc fvals : Array Value),
      constArgValsLoop codes i acc = some fvals →
      Run.evalArgs cfg 0 forceEach codes i acc valEnv s =
        some ⟨(fvals, s), Nat.le_refl _⟩ := by
  intro i
  induction hrem : codes.size - i using Nat.strongRecOn generalizing i with
  | ind rem ih =>
    intro acc fvals hloop
    unfold constArgValsLoop at hloop
    unfold Run.evalArgs
    by_cases hlt : i < codes.size
    · simp only [hlt, dite_true] at hloop ⊢
      cases hc : constArgVal? codes[i] with
      | none => simp [hc] at hloop
      | some v =>
        rw [hc] at hloop
        obtain ⟨r1, hev1, hr1, hforce1⟩ :=
          eval_constArgVal (cfg := cfg) (forceEach := forceEach) (valEnv := valEnv) (s := s) hc
        rw [hev1, hr1]
        dsimp only
        have hrec := ih (codes.size - (i + 1)) (by omega) (i + 1) rfl (acc.push v) fvals hloop
        cases forceEach with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [hrec]
        | true =>
          simp only [ite_true] at hforce1 ⊢
          rw [hforce1]
          dsimp only
          rw [hrec]
    · simp only [hlt, dite_false, Option.some.injEq] at hloop ⊢
      subst hloop; rfl

theorem codeValid_foldCtor {env : Decls} {maxBytes : Nat} {cache : Cache}
    {fnName : Name} {tag : Nat} {codes : Array Code}
    {fvals : Array Value} {vRes : Value}
    {termEnv : List Spec.Term} {tGoal : Spec.Term}
    (hCtor : CodeValid env maxBytes cache (.ctor fnName tag codes) termEnv tGoal)
    (hConst : constArgVals? codes = some fvals)
    (hPack : Run.packCtor maxBytes fnName tag fvals = some vRes) :
    CodeValid env maxBytes cache (.val vRes) termEnv tGoal := by
  refine codeValid_of_eval1 hCtor fun cfg valEnv s _ hmb => ?_
  subst hmb
  unfold Run.eval
  dsimp only
  have heva := evalArgs_of_constArgValsLoop (cfg := cfg) (forceEach := true)
    (valEnv := valEnv) (s := s) 0 #[] fvals hConst
  rw [Array.mkEmpty_eq, heva]
  simp [hPack]

theorem codeValid_foldScalarOp {env : Decls} {maxBytes : Nat} {cache : Cache}
    {op : ScalarOp} {codes : Array Code}
    {fvals : Array Value} {vRes : Value}
    {termEnv : List Spec.Term} {tGoal : Spec.Term}
    (hSc : CodeValid env maxBytes cache (.prim (.scalar op) codes) termEnv tGoal)
    (hConst : constArgVals? codes = some fvals)
    (hEv : Scalar.evalScalarOp maxBytes env.maxExponent? env.maxShift? op fvals = some vRes) :
    CodeValid env maxBytes cache (.val vRes) termEnv tGoal := by
  refine codeValid_of_eval1 hSc fun cfg valEnv s henv hmb => ?_
  subst henv hmb
  unfold Run.eval
  dsimp only
  have heva := evalArgs_of_constArgValsLoop (cfg := cfg) (forceEach := true)
    (valEnv := valEnv) (s := s) 0 #[] fvals hConst
  rw [Array.mkEmpty_eq, heva]
  simp [hEv]

/-! ## `ScalarEntry` table and `evalScalarEntry_sound` -/

structure ScalarEntry where
  op        : ScalarOp
  arity     : Nat
  keepMask  : List Bool
  decidable : Bool := false

def ScalarEntry.opWithBool (e : ScalarEntry) (asBool : Bool) : ScalarOp :=
  if !asBool then e.op
  else match e.op with
    | .intUnary (.decNonneg _) => .intUnary (.decNonneg true)
    | .intCmp rel _ => .intCmp rel true
    | .finCmp rel _ => .finCmp rel true
    | .bvCmp rel _ => .bvCmp rel true
    | .fixedCmp k rel _ => .fixedCmp k rel true
    | other => other

@[simp] theorem ScalarEntry.opWithBool_false (e : ScalarEntry) : e.opWithBool false = e.op := rfl

def fixedKindOfPrefix? : Name → Option FixedKind
  | `UInt8 => some .u8 | `UInt16 => some .u16 | `UInt32 => some .u32 | `UInt64 => some .u64
  | `Int8  => some .i8 | `Int16  => some .i16 | `Int32  => some .i32 | `Int64  => some .i64
  | _ => none

theorem fixedKindOfPrefix?_typePrefix {pfx : Name} {k : FixedKind}
    (h : fixedKindOfPrefix? pfx = some k) : k.typePrefix = pfx := by
  unfold fixedKindOfPrefix? at h
  split at h <;> simp at h <;> subst h <;> rfl

def unsignedDestOfSub? : String → Option FixedKind
  | "toUInt8"  => some .u8
  | "toUInt16" => some .u16
  | "toUInt32" => some .u32
  | "toUInt64" => some .u64
  | _ => none

theorem unsignedDestOfSub?_ok {sub : String} {dst : FixedKind}
    (h : unsignedDestOfSub? sub = some dst) :
    dst ∈ unsignedFixedKinds ∧ dst.isSigned = false ∧ dst.toMethodName = sub := by
  by_cases h1 : sub = "toUInt8"
  · subst h1; simp [unsignedDestOfSub?] at h; subst h; exact ⟨by simp [unsignedFixedKinds], rfl, rfl⟩
  · by_cases h2 : sub = "toUInt16"
    · subst h2; simp [unsignedDestOfSub?] at h; subst h; exact ⟨by simp [unsignedFixedKinds], rfl, rfl⟩
    · by_cases h3 : sub = "toUInt32"
      · subst h3; simp [unsignedDestOfSub?] at h; subst h; exact ⟨by simp [unsignedFixedKinds], rfl, rfl⟩
      · by_cases h4 : sub = "toUInt64"
        · subst h4; simp [unsignedDestOfSub?] at h; subst h; exact ⟨by simp [unsignedFixedKinds], rfl, rfl⟩
        · have : unsignedDestOfSub? sub = none := by
            unfold unsignedDestOfSub?; split <;> first | contradiction | rfl
          rw [this] at h; contradiction

def intSubEntry? (sub : String) : Option ScalarEntry :=
  if sub == "negOfNat" then some ⟨.intNegOfNat, 1, [true], false⟩
  else if sub == "subNatNat" then some ⟨.intSubNatNat, 2, [true, true], false⟩
  else if sub == "neg" then some ⟨.intUnary .neg, 1, [true], false⟩
  else if sub == "natAbs" then some ⟨.intUnary .natAbs, 1, [true], false⟩
  else if sub == "toNat" then some ⟨.intUnary .toNat, 1, [true], false⟩
  else if sub == "decNonneg" then some ⟨.intUnary (.decNonneg false), 1, [true], true⟩
  else if sub == "add" then some ⟨.intBin .add, 2, [true, true], false⟩
  else if sub == "sub" then some ⟨.intBin .sub, 2, [true, true], false⟩
  else if sub == "mul" then some ⟨.intBin .mul, 2, [true, true], false⟩
  else if sub == "ediv" then some ⟨.intBin .ediv, 2, [true, true], false⟩
  else if sub == "divExact" then some ⟨.intBin .ediv, 3, [true, true, false], false⟩
  else if sub == "emod" then some ⟨.intBin .emod, 2, [true, true], false⟩
  else if sub == "decEq" then some ⟨.intCmp .eq false, 2, [true, true], true⟩
  else if sub == "decLe" then some ⟨.intCmp .le false, 2, [true, true], true⟩
  else if sub == "decLt" then some ⟨.intCmp .lt false, 2, [true, true], true⟩
  else none

def finSubEntry? (sub : String) : Option ScalarEntry :=
  if sub == "ofNat" then some ⟨.finOfNat, 3, [true, false, true], false⟩
  else if sub == "val" then some ⟨.finToNat, 2, [false, true], false⟩
  else if sub == "toNat" then some ⟨.finToNat, 2, [false, true], false⟩
  else if sub == "succ" then some ⟨.finSucc, 2, [false, true], false⟩
  else if sub == "add" then some ⟨.finBin .add, 3, [true, true, true], false⟩
  else if sub == "sub" then some ⟨.finBin .sub, 3, [true, true, true], false⟩
  else if sub == "mul" then some ⟨.finBin .mul, 3, [true, true, true], false⟩
  else if sub == "land" then some ⟨.finBin .land, 3, [true, true, true], false⟩
  else if sub == "lor" then some ⟨.finBin .lor, 3, [true, true, true], false⟩
  else if sub == "xor" then some ⟨.finBin .xor, 3, [true, true, true], false⟩
  else if sub == "shiftLeft" then some ⟨.finBin .shiftLeft, 3, [true, true, true], false⟩
  else if sub == "shiftRight" then some ⟨.finBin .shiftRight, 3, [true, true, true], false⟩
  else if sub == "div" then some ⟨.finDirectBin .div, 3, [false, true, true], false⟩
  else if sub == "mod" then some ⟨.finDirectBin .mod, 3, [false, true, true], false⟩
  else if sub == "modn" then some ⟨.finModn, 3, [false, true, true], false⟩
  else if sub == "decLt" then some ⟨.finCmp .lt false, 3, [false, true, true], true⟩
  else if sub == "decLe" then some ⟨.finCmp .le false, 3, [false, true, true], true⟩
  else none

def bvSubEntry? (sub : String) : Option ScalarEntry :=
  if sub == "ofNat" then some ⟨.bvOfNat, 2, [true, true], false⟩
  else if sub == "ofNatLT" then some ⟨.bvOfNatLT, 3, [false, true, false], false⟩
  else if sub == "toNat" then some ⟨.bvToNat, 2, [false, true], false⟩
  else if sub == "toFin" then some ⟨.bvToFin, 2, [false, true], false⟩
  else if sub == "neg" then some ⟨.bvUnary .neg, 2, [true, true], false⟩
  else if sub == "not" then some ⟨.bvUnary .not, 2, [true, true], false⟩
  else if sub == "add" then some ⟨.bvBin .add, 3, [true, true, true], false⟩
  else if sub == "sub" then some ⟨.bvBin .sub, 3, [true, true, true], false⟩
  else if sub == "mul" then some ⟨.bvBin .mul, 3, [true, true, true], false⟩
  else if sub == "udiv" then some ⟨.bvDirectBin .udiv, 3, [false, true, true], false⟩
  else if sub == "umod" then some ⟨.bvDirectBin .umod, 3, [false, true, true], false⟩
  else if sub == "and" then some ⟨.bvDirectBin .and, 3, [false, true, true], false⟩
  else if sub == "or" then some ⟨.bvDirectBin .or, 3, [false, true, true], false⟩
  else if sub == "xor" then some ⟨.bvDirectBin .xor, 3, [false, true, true], false⟩
  else if sub == "shiftLeft" then some ⟨.bvShift .shl, 3, [true, true, true], false⟩
  else if sub == "ushiftRight" then some ⟨.bvShift .ushr, 3, [true, true, true], false⟩
  else if sub == "append" then some ⟨.bvAppend, 4, [false, true, true, true], false⟩
  else if sub == "extractLsb'" then some ⟨.bvExtractLsb', 4, [false, true, true, true], false⟩
  else if sub == "decEq" then some ⟨.bvCmp .eq false, 3, [true, true, true], true⟩
  else if sub == "ult" then some ⟨.bvCmp .lt true, 3, [true, true, true], false⟩
  else if sub == "ule" then some ⟨.bvCmp .le true, 3, [true, true, true], false⟩
  else none

def fixedSubEntry? (k : FixedKind) (sub : String) : Option ScalarEntry :=
  if sub == "ofNat" then some ⟨.fixedOfNat k, 1, [true], false⟩
  else if sub == "toBitVec" then some ⟨.fixedToBv k, 1, [true], false⟩
  else if sub == "neg" then some ⟨.fixedUnary k .neg, 1, [true], false⟩
  else if sub == "complement" then some ⟨.fixedUnary k .complement, 1, [true], false⟩
  else if sub == "add" then some ⟨.fixedBin k .add, 2, [true, true], false⟩
  else if sub == "sub" then some ⟨.fixedBin k .sub, 2, [true, true], false⟩
  else if sub == "mul" then some ⟨.fixedBin k .mul, 2, [true, true], false⟩
  else if sub == "land" then some ⟨.fixedBin k .land, 2, [true, true], false⟩
  else if sub == "lor" then some ⟨.fixedBin k .lor, 2, [true, true], false⟩
  else if sub == "xor" then some ⟨.fixedBin k .xor, 2, [true, true], false⟩
  else if sub == "decEq" then some ⟨.fixedCmp k .eq false, 2, [true, true], true⟩
  else if k.isSigned then
    if sub == "ofBitVec" then some ⟨.fixedOfBv k, 1, [true], false⟩
    else none
  else
    if sub == "ofNatLT" then some ⟨.fixedOfNatLT k, 2, [true, false], false⟩
    else if sub == "toNat" then some ⟨.fixedToNat k, 1, [true], false⟩
    else if sub == "div" then some ⟨.fixedBin k .div, 2, [true, true], false⟩
    else if sub == "mod" then some ⟨.fixedBin k .mod, 2, [true, true], false⟩
    else if sub == "shiftLeft" then some ⟨.fixedBin k .shiftLeft, 2, [true, true], false⟩
    else if sub == "shiftRight" then some ⟨.fixedBin k .shiftRight, 2, [true, true], false⟩
    else if sub == "decLt" then some ⟨.fixedCmp k .lt false, 2, [true, true], true⟩
    else if sub == "decLe" then some ⟨.fixedCmp k .le false, 2, [true, true], true⟩
    else match unsignedDestOfSub? sub with
      | some dst => if dst == k then none else some ⟨.fixedCast k dst, 1, [true], false⟩
      | none => none

def scalarEntry? : Name → Option ScalarEntry
  | .str pfx sub =>
    if pfx == `Nat then
      if sub == "log2" then some ⟨.natLog2, 1, [true], false⟩ else none
    else if pfx == `Int then intSubEntry? sub
    else if pfx == `Fin then finSubEntry? sub
    else if pfx == `BitVec then bvSubEntry? sub
    else if pfx == .anonymous then
      if sub == "instDecidableEqFin" then some ⟨.finCmp .eq false, 3, [false, true, true], true⟩
      else if sub == "instDecidableLtBitVec" then some ⟨.bvCmp .lt false, 3, [true, true, true], true⟩
      else if sub == "instDecidableLeBitVec" then some ⟨.bvCmp .le false, 3, [true, true, true], true⟩
      else none
    else match fixedKindOfPrefix? pfx with
      | some k => fixedSubEntry? k sub
      | none => none
  | _ => none

/-! ## `EnvRep` tuple unpackers and `Scalar.*Core` arithmetic unpackers -/

theorem unpack1Val {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vals : Array Value} {t0 : Spec.Term}
    (hRep : EnvRep cfg k W vals [t0]) :
    ∃ v0, vals = #[v0] ∧ ValRepFlat cfg k W v0 t0 := by
  rcases vals with ⟨l⟩
  have hlen : l.length = 1 := hRep.1
  match l, hlen with
  | [v0], _ =>
    exact ⟨v0, rfl, valRepFlat_of_valRep (hRep.2 0 (by simp) (by simp))⟩

theorem unpack2Vals {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vals : Array Value} {t0 t1 : Spec.Term}
    (hRep : EnvRep cfg k W vals [t0, t1]) :
    ∃ v0 v1, vals = #[v0, v1] ∧ ValRepFlat cfg k W v0 t0 ∧ ValRepFlat cfg k W v1 t1 := by
  rcases vals with ⟨l⟩
  have hlen : l.length = 2 := hRep.1
  match l, hlen with
  | [v0, v1], _ =>
    exact ⟨v0, v1, rfl,
      valRepFlat_of_valRep (hRep.2 0 (by simp) (by simp)),
      valRepFlat_of_valRep (hRep.2 1 (by simp) (by simp))⟩

theorem unpack3Vals {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vals : Array Value} {t0 t1 t2 : Spec.Term}
    (hRep : EnvRep cfg k W vals [t0, t1, t2]) :
    ∃ v0 v1 v2, vals = #[v0, v1, v2] ∧
      ValRepFlat cfg k W v0 t0 ∧ ValRepFlat cfg k W v1 t1 ∧ ValRepFlat cfg k W v2 t2 := by
  rcases vals with ⟨l⟩
  have hlen : l.length = 3 := hRep.1
  match l, hlen with
  | [v0, v1, v2], _ =>
    exact ⟨v0, v1, v2, rfl,
      valRepFlat_of_valRep (hRep.2 0 (by simp) (by simp)),
      valRepFlat_of_valRep (hRep.2 1 (by simp) (by simp)),
      valRepFlat_of_valRep (hRep.2 2 (by simp) (by simp))⟩

theorem checkNat?_eq {limit n r : Nat} (h : Scalar.checkNat? limit n = some r) :
    r = n ∧ Spec.numBytes n ≤ limit := by
  unfold Scalar.checkNat? Scalar.natOk at h
  split at h <;> simp at h
  next hnb =>
    subst h
    exact ⟨rfl, by simpa [decide_eq_true_eq] using hnb⟩

theorem checkWordVal_eq {limit : Nat} {wk : WordKind} {n : Nat} {v : Value}
    (h : Scalar.checkWordVal limit wk n = some v) :
    v = .word wk n ∧ Spec.numBytes n ≤ limit := by
  unfold Scalar.checkWordVal Scalar.natOk at h
  split at h <;> simp at h
  next hnb =>
    subst h
    exact ⟨rfl, by simpa [decide_eq_true_eq] using hnb⟩

theorem checkNatVal_eq {limit n : Nat} {v : Value}
    (h : Scalar.checkNatVal limit n = some v) :
    v = .nat n ∧ Spec.numBytes n ≤ limit := by
  unfold Scalar.checkNatVal Scalar.natOk at h
  split at h <;> simp at h
  next hnb =>
    subst h
    exact ⟨rfl, by simpa [decide_eq_true_eq] using hnb⟩

theorem checkIntVal_eq {limit : Nat} {i : Int} {v : Value}
    (h : Scalar.checkIntVal limit i = some v) :
    v = .int i ∧ Scalar.intOk limit i = true := by
  unfold Scalar.checkIntVal at h
  split at h <;> simp at h
  next hok =>
    subst h
    exact ⟨rfl, hok⟩

theorem natArith_pow {limit : Nat} {maxExp? : Option Nat} {a b p : Nat}
    (h : Scalar.evalPowNat limit maxExp? a b = some p) :
    p = a ^ b ∧ NatArithOp.pow.eval limit a b = some (a ^ b) := by
  obtain ⟨rfl, hb, hmul, hnb⟩ := Scalar.evalPowNat_val h
  refine ⟨rfl, ?_⟩
  unfold NatArithOp.eval
  have hg : (b > 0xffffffff || (a > 1 && Spec.numBytes a * b > limit)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨by omega, ?_⟩
    by_cases ha : a > 1
    · exact Or.inr fun hm => hmul ⟨ha, hm⟩
    · exact Or.inl ha
  simp [hg, hnb]

theorem natArith_shl {limit : Nat} {maxShift? : Option Nat} {a b r : Nat}
    (h : Scalar.evalShiftLeftNat limit maxShift? a b = some r) :
    r = a <<< b ∧ NatArithOp.shiftLeft.eval limit a b = some (a <<< b) := by
  obtain ⟨rfl, hb, hsh, hnb⟩ := Scalar.evalShiftLeftNat_val h
  refine ⟨rfl, ?_⟩
  unfold NatArithOp.eval
  have hg : (b > 0xffffffff || Spec.numBytes a + b / 8 + 1 > limit) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  simp [hg, hnb]

theorem bvOfNatCore_ok {limit : Nat} {maxExp? : Option Nat} {w x r : Nat}
    (h : Scalar.bvOfNatCore limit maxExp? w x = some r) :
    r = x % (2 ^ w) ∧
    NatArithOp.pow.eval limit 2 w = some (2 ^ w) ∧
    NatArithOp.mod.eval limit x (2 ^ w) = some (x % (2 ^ w)) := by
  unfold Scalar.bvOfNatCore at h
  simp only [bind, Option.bind] at h
  cases hw : Scalar.checkNat? limit w with
  | none => simp [hw] at h
  | some _ =>
    rw [hw] at h; dsimp only at h
    cases hx : Scalar.checkNat? limit x with
    | none => simp [hx] at h
    | some _ =>
      rw [hx] at h; dsimp only at h
      cases hp : Scalar.evalPowNat limit maxExp? 2 w with
      | none => simp [hp] at h
      | some p =>
        rw [hp] at h; dsimp only at h
        obtain ⟨rfl, hpow⟩ := natArith_pow hp
        obtain ⟨rfl, hnb⟩ := checkNat?_eq h
        exact ⟨rfl, hpow, by simp [NatArithOp.eval, hnb]⟩

theorem bvNegCore_ok {limit : Nat} {maxExp? : Option Nat} {w a r : Nat}
    (h : Scalar.bvNegCore limit maxExp? w a = some r) :
    r = (2 ^ w - a) % (2 ^ w) ∧
    NatArithOp.pow.eval limit 2 w = some (2 ^ w) ∧
    NatArithOp.sub.eval limit (2 ^ w) a = some (2 ^ w - a) ∧
    NatArithOp.mod.eval limit (2 ^ w - a) (2 ^ w) = some ((2 ^ w - a) % (2 ^ w)) := by
  unfold Scalar.bvNegCore at h
  simp only [bind, Option.bind] at h
  cases hw : Scalar.checkNat? limit w with
  | none => simp [hw] at h
  | some _ =>
    rw [hw] at h; dsimp only at h
    cases ha : Scalar.checkNat? limit a with
    | none => simp [ha] at h
    | some _ =>
      rw [ha] at h; dsimp only at h
      cases hp : Scalar.evalPowNat limit maxExp? 2 w with
      | none => simp [hp] at h
      | some p =>
        rw [hp] at h; dsimp only at h
        obtain ⟨rfl, hpow⟩ := natArith_pow hp
        cases hd : Scalar.checkNat? limit (2 ^ w - a) with
        | none => simp [hd] at h
        | some d =>
          rw [hd] at h; dsimp only at h
          obtain ⟨rfl, hnbD⟩ := checkNat?_eq hd
          obtain ⟨rfl, hnbR⟩ := checkNat?_eq h
          exact ⟨rfl, hpow, by simp [NatArithOp.eval, hnbD], by simp [NatArithOp.eval, hnbR]⟩

theorem bvAddCore_ok {limit : Nat} {maxExp? : Option Nat} {w a b r : Nat}
    (h : Scalar.bvAddCore limit maxExp? w a b = some r) :
    r = (a + b) % (2 ^ w) ∧
    NatArithOp.add.eval limit a b = some (a + b) ∧
    NatArithOp.pow.eval limit 2 w = some (2 ^ w) ∧
    NatArithOp.mod.eval limit (a + b) (2 ^ w) = some ((a + b) % (2 ^ w)) := by
  unfold Scalar.bvAddCore at h
  simp only [bind, Option.bind] at h
  cases ha : Scalar.checkNat? limit a with
  | none => simp [ha] at h
  | some _ =>
    rw [ha] at h; dsimp only at h
    cases hb : Scalar.checkNat? limit b with
    | none => simp [hb] at h
    | some _ =>
      rw [hb] at h; dsimp only at h
      cases hs : Scalar.checkNat? limit (a + b) with
      | none => simp [hs] at h
      | some s =>
        rw [hs] at h; dsimp only at h
        obtain ⟨rfl, hnbS⟩ := checkNat?_eq hs
        obtain ⟨rfl, hpow, hmod⟩ := bvOfNatCore_ok h
        exact ⟨rfl, by simp [NatArithOp.eval, hnbS], hpow, hmod⟩

theorem bvSubCore_ok {limit : Nat} {maxExp? : Option Nat} {w a b r : Nat}
    (h : Scalar.bvSubCore limit maxExp? w a b = some r) :
    r = ((2 ^ w - b) + a) % (2 ^ w) ∧
    NatArithOp.pow.eval limit 2 w = some (2 ^ w) ∧
    NatArithOp.sub.eval limit (2 ^ w) b = some (2 ^ w - b) ∧
    NatArithOp.add.eval limit (2 ^ w - b) a = some ((2 ^ w - b) + a) ∧
    NatArithOp.mod.eval limit ((2 ^ w - b) + a) (2 ^ w) = some (((2 ^ w - b) + a) % (2 ^ w)) := by
  unfold Scalar.bvSubCore at h
  simp only [bind, Option.bind] at h
  cases hw : Scalar.checkNat? limit w with
  | none => simp [hw] at h
  | some _ =>
    rw [hw] at h; dsimp only at h
    cases ha : Scalar.checkNat? limit a with
    | none => simp [ha] at h
    | some _ =>
      rw [ha] at h; dsimp only at h
      cases hb : Scalar.checkNat? limit b with
      | none => simp [hb] at h
      | some _ =>
        rw [hb] at h; dsimp only at h
        cases hp : Scalar.evalPowNat limit maxExp? 2 w with
        | none => simp [hp] at h
        | some p =>
          rw [hp] at h; dsimp only at h
          obtain ⟨rfl, hpow⟩ := natArith_pow hp
          cases hd : Scalar.checkNat? limit (2 ^ w - b) with
          | none => simp [hd] at h
          | some d =>
            rw [hd] at h; dsimp only at h
            obtain ⟨rfl, hnbD⟩ := checkNat?_eq hd
            cases hs : Scalar.checkNat? limit ((2 ^ w - b) + a) with
            | none => simp [hs] at h
            | some s =>
              rw [hs] at h; dsimp only at h
              obtain ⟨rfl, hnbS⟩ := checkNat?_eq hs
              obtain ⟨rfl, hnbR⟩ := checkNat?_eq h
              exact ⟨rfl, hpow,
                by simp [NatArithOp.eval, hnbD],
                by simp [NatArithOp.eval, hnbS],
                by simp [NatArithOp.eval, hnbR]⟩

theorem bvCmpCore_ok {limit : Nat} {maxExp? : Option Nat}
    {rel : CmpRel} {asBool : Bool} {w a b : Nat} {v : Value}
    (h : Scalar.bvCmpCore limit maxExp? rel asBool w a b = some v) :
    v = Scalar.mkDecOrBool asBool (evalCmpRel rel a b) ∧
      (rel = .lt → Spec.numBytes (a + 1) ≤ limit) := by
  unfold Scalar.bvCmpCore at h
  split at h
  · contradiction
  · cases rel with
    | eq =>
      dsimp only [bind, Option.bind] at h
      cases hp : Scalar.evalPowNat limit maxExp? 2 w with
      | none => simp [hp] at h
      | some _ =>
        rw [hp] at h; simp only [Option.some.injEq] at h
        exact ⟨h.symm, fun hc => nomatch hc⟩
    | lt =>
      dsimp only [bind, Option.bind] at h
      cases ha1 : Scalar.checkNat? limit (a + 1) with
      | none => simp [ha1] at h
      | some _ =>
        rw [ha1] at h; simp only [Option.some.injEq] at h
        obtain ⟨_, hnb1⟩ := checkNat?_eq ha1
        exact ⟨h.symm, fun _ => hnb1⟩
    | le =>
      simp only [Option.some.injEq] at h
      exact ⟨h.symm, fun hc => nomatch hc⟩

/-! ## Soundness of `Int`, `Fin`, `BitVec`, and `FixedKind` entries -/

theorem dite_array1 {α : Sort u} (v0 : Value)
    {t : (#[v0].size == 1) = true → α} {e : ¬((#[v0].size == 1) = true) → α} :
    (if h : (#[v0].size == 1) = true then t h else e h) = t rfl := rfl
theorem dite_array2 {α : Sort u} (v0 v1 : Value)
    {t : (#[v0, v1].size == 2) = true → α} {e : ¬((#[v0, v1].size == 2) = true) → α} :
    (if h : (#[v0, v1].size == 2) = true then t h else e h) = t rfl := rfl
theorem dite_array3 {α : Sort u} (v0 v1 v2 : Value)
    {t : (#[v0, v1, v2].size == 3) = true → α} {e : ¬((#[v0, v1, v2].size == 3) = true) → α} :
    (if h : (#[v0, v1, v2].size == 3) = true then t h else e h) = t rfl := rfl
theorem array1_get0 (v0 : Value) (h : 0 < #[v0].size) : #[v0][0]'h = v0 := rfl
theorem array2_get0 (v0 v1 : Value) (h : 0 < #[v0, v1].size) : #[v0, v1][0]'h = v0 := rfl
theorem array2_get1 (v0 v1 : Value) (h : 1 < #[v0, v1].size) : #[v0, v1][1]'h = v1 := rfl
theorem array3_get0 (v0 v1 v2 : Value) (h : 0 < #[v0, v1, v2].size) : #[v0, v1, v2][0]'h = v0 := rfl
theorem array3_get1 (v0 v1 v2 : Value) (h : 1 < #[v0, v1, v2].size) : #[v0, v1, v2][1]'h = v1 := rfl
theorem array3_get2 (v0 v1 v2 : Value) (h : 2 < #[v0, v1, v2].size) : #[v0, v1, v2][2]'h = v2 := rfl

local macro "simp_scalar_eval" hEval:ident hNotLt:ident : tactic =>
  `(tactic| (
    try simp only [ScalarEntry.opWithBool_false] at $hEval:ident
    simp only [Scalar.evalScalarOp, $hNotLt:ident, ite_false] at $hEval:ident
    try rw [dite_array1] at $hEval:ident
    try rw [dite_array2] at $hEval:ident
    try rw [dite_array3] at $hEval:ident
    try dsimp only at $hEval:ident
    try simp only [array1_get0] at $hEval:ident
    try simp only [array2_get0] at $hEval:ident
    try simp only [array2_get1] at $hEval:ident
    try simp only [array3_get0] at $hEval:ident
    try simp only [array3_get1] at $hEval:ident
    try simp only [array3_get2] at $hEval:ident))

theorem evalIntSubEntry_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {sub : String} {entry : ScalarEntry} {asBool : Bool}
    {vals : Array Value} {argTerms : List Spec.Term} {v : Value}
    (hBytes : 512 ≤ cfg.maxBytes)
    (hDecEnv : hasStandardDecidable cfg.env = true)
    (hInt : checkIntOps cfg.env = true)
    (hEntry : intSubEntry? sub = some entry)
    (hBoolOk : asBool = true → entry.decidable = true)
    (hArity : argTerms.length = entry.arity)
    (hClosed : ∀ x ∈ argTerms, Spec.Term.Closed x)
    (hRep : EnvRep cfg k W vals (filterByMask entry.keepMask argTerms))
    (hEval : Scalar.evalScalarOp cfg.maxBytes cfg.env.maxExponent? cfg.env.maxShift?
      (entry.opWithBool asBool) vals = some v) :
    ValRep cfg k W v
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `Int sub) 0) argTerms)
       else Spec.Term.appList (.const (.str `Int sub) 0) argTerms) := by
  have hNotLt : ¬ (cfg.maxBytes < Scalar.minScalarBytes) := by
    unfold Scalar.minScalarBytes; omega
  have htApp : Spec.Term.Closed (Spec.Term.appList (.const (.str `Int sub) 0) argTerms) :=
    Spec.Term.Closed.appList trivial hClosed
  have htGoal : Spec.Term.Closed
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `Int sub) 0) argTerms)
       else Spec.Term.appList (.const (.str `Int sub) 0) argTerms) := by
    cases asBool <;> exact htApp
  unfold checkIntOps at hInt
  simp only [Bool.and_eq_true] at hInt
  rcases hInt with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNegOf, hSubNN⟩, hNeg⟩, hAbs⟩, hToN⟩, hDnn⟩,
    hAdd⟩, hSub⟩, hMul⟩, hEd⟩, hDE⟩, hEm⟩, hEq⟩, hLe⟩, hLt⟩
  unfold intSubEntry? at hEntry
  by_cases hs1 : sub = "negOfNat"
  · subst hs1; simp at hEntry; subst hEntry
    have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
    subst hbF
    match argTerms, hArity with
    | [t0], _ =>
      obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
      simp_scalar_eval hEval hNotLt
      cases v0 with
      | nat m =>
        have ⟨hc0, he0⟩ := hv0
        have hIS := evalIntNegOfNat_sound hBytes hNegOf hc0 he0
        cases m with
        | zero =>
          dsimp only at hEval
          obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
          exact valRep_of_intSpec hIS
        | succ m' =>
          dsimp only at hEval
          split at hEval <;> try contradiction
          obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
          exact valRep_of_intSpec hIS
      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · simp [hs1] at hEntry
    by_cases hs2 : sub = "subNatNat"
    · subst hs2; simp at hEntry; subst hEntry
      have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
      subst hbF
      match argTerms, hArity with
      | [t0, t1], _ =>
        obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
        simp_scalar_eval hEval hNotLt
        cases v0 with
        | nat m =>
          cases v1 with
          | nat n =>
            dsimp only at hEval
            split at hEval <;> try contradiction
            next hmnOk =>
            obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
            have ⟨hnbM, hnbN⟩ := Bool.and_eq_true_iff.mp hmnOk
            exact valRep_of_intSpec (evalIntSubNatNat_sound hBytes hSubNN hv0.1 hv1.1 hv0.2 hv1.2
              (by simpa [Scalar.natOk, decide_eq_true_eq] using hnbM)
              (by simpa [Scalar.natOk, decide_eq_true_eq] using hnbN))
          | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
    · simp [hs2] at hEntry
      by_cases hs3 : sub = "neg"
      · subst hs3; simp at hEntry; subst hEntry
        have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
        subst hbF
        match argTerms, hArity with
        | [t0], _ =>
          obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
          simp_scalar_eval hEval hNotLt
          cases v0 with
          | int a =>
            dsimp only at hEval
            unfold Scalar.evalIntUnary at hEval
            dsimp only at hEval
            split at hEval; · contradiction
            next hokA =>
              have hokA' : Scalar.intOk cfg.maxBytes a = true := by
                cases h : Scalar.intOk cfg.maxBytes a <;> simp_all
              obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
              exact valRep_of_intSpec (evalIntNeg_sound hBytes hNeg (intSpec_of_valRep hv0) hokA')
          | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
      · simp [hs3] at hEntry
        by_cases hs4 : sub = "natAbs"
        · subst hs4; simp at hEntry; subst hEntry
          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
          subst hbF
          match argTerms, hArity with
          | [t0], _ =>
            obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
            simp_scalar_eval hEval hNotLt
            cases v0 with
            | int a =>
              dsimp only at hEval
              unfold Scalar.evalIntUnary at hEval
              dsimp only at hEval
              split at hEval; · contradiction
              next hokA =>
                have hokA' : Scalar.intOk cfg.maxBytes a = true := by
                  cases h : Scalar.intOk cfg.maxBytes a <;> simp_all
                obtain ⟨rfl, _⟩ := checkNatVal_eq hEval
                exact ValRep.of_nat htApp
                  (evalIntNatAbs_sound hBytes hAbs (intSpec_of_valRep hv0) hokA')
            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
        · simp [hs4] at hEntry
          by_cases hs5 : sub = "toNat"
          · subst hs5; simp at hEntry; subst hEntry
            have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
            subst hbF
            match argTerms, hArity with
            | [t0], _ =>
              obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
              simp_scalar_eval hEval hNotLt
              cases v0 with
              | int a =>
                dsimp only at hEval
                unfold Scalar.evalIntUnary at hEval
                dsimp only at hEval
                split at hEval; · contradiction
                obtain ⟨rfl, _⟩ := checkNatVal_eq hEval
                exact ValRep.of_nat htApp (evalIntToNat_sound hBytes hToN (intSpec_of_valRep hv0))
              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
          · simp [hs5] at hEntry
            by_cases hs6 : sub = "decNonneg"
            · subst hs6; simp at hEntry; subst hEntry
              match argTerms, hArity with
              | [t0], _ =>
                obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
                have hop : (ScalarEntry.mk (.intUnary (.decNonneg false)) 1 [true] true).opWithBool asBool =
                    .intUnary (.decNonneg asBool) := by cases asBool <;> rfl
                rw [hop] at hEval
                simp_scalar_eval hEval hNotLt
                cases v0 with
                | int a =>
                  dsimp only at hEval
                  unfold Scalar.evalIntUnary at hEval
                  dsimp only at hEval
                  split at hEval; · contradiction
                  simp only [Option.some.injEq] at hEval; subst hEval
                  exact valRep_mkDecOrBool hDecEnv
                    (evalIntDecNonneg_sound hBytes hDnn (intSpec_of_valRep hv0))
                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
            · simp [hs6] at hEntry
              -- Remaining `Int` binary / `divExact` / `decEq` / `decLe` / `decLt` cases
              have runIntBin2 : ∀ (bop : IntBinKind),
                  entry = ⟨.intBin bop, 2, [true, true], false⟩ →
                  (bop = .add ∧ sub = "add" ∨ bop = .sub ∧ sub = "sub" ∨
                   bop = .mul ∧ sub = "mul" ∨ bop = .ediv ∧ sub = "ediv" ∨
                   bop = .emod ∧ sub = "emod") →
                  ValRep cfg k W v
                    (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `Int sub) 0) argTerms)
                     else Spec.Term.appList (.const (.str `Int sub) 0) argTerms) := by
                intro bop hEnt hKind
                subst hEnt
                have hbF : asBool = false := by
                  cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                subst hbF
                match argTerms, hArity with
                | [t0, t1], _ =>
                  obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
                  simp_scalar_eval hEval hNotLt
                  cases v0 with
                  | int a =>
                    cases v1 with
                    | int b =>
                      dsimp only at hEval
                      unfold Scalar.evalIntBin at hEval
                      split at hEval; · contradiction
                      next hokAB =>
                        have hokA : Scalar.intOk cfg.maxBytes a = true := by
                          cases h1 : Scalar.intOk cfg.maxBytes a <;> simp_all
                        have hokB : Scalar.intOk cfg.maxBytes b = true := by
                          cases h2 : Scalar.intOk cfg.maxBytes b <;> simp_all
                        have haS := intSpec_of_valRep hv0
                        have hbS := intSpec_of_valRep hv1
                        rcases hKind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · dsimp only at hEval; split at hEval <;> try contradiction
                          next hmid =>
                            obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
                            exact valRep_of_intSpec (evalIntAdd_sound hBytes hAdd haS hbS hokA hokB hmid)
                        · dsimp only at hEval; split at hEval <;> try contradiction
                          next hmid =>
                            obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
                            exact valRep_of_intSpec (evalIntSub_sound hBytes hSub hAdd hNeg haS hbS hokA hokB hmid)
                        · dsimp only at hEval; split at hEval <;> try contradiction
                          next hmid =>
                            obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
                            exact valRep_of_intSpec (evalIntMul_sound hBytes hMul haS hbS hokA hokB
                              (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hmid).1).1)
                        · dsimp only at hEval; split at hEval <;> try contradiction
                          obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
                          exact valRep_of_intSpec (evalIntEdiv_sound hBytes hEd haS hbS hokA hokB)
                        · dsimp only at hEval; split at hEval <;> try contradiction
                          obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
                          exact valRep_of_intSpec (evalIntEmod_sound hBytes hEm haS hbS hokA hokB)
                    | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                  | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
              by_cases hs7 : sub = "add"
              · exact runIntBin2 .add (by subst hs7; simpa using hEntry.symm) (Or.inl ⟨rfl, hs7⟩)
              · simp [hs7] at hEntry
                by_cases hs8 : sub = "sub"
                · exact runIntBin2 .sub (by subst hs8; simpa using hEntry.symm) (Or.inr (Or.inl ⟨rfl, hs8⟩))
                · simp [hs8] at hEntry
                  by_cases hs9 : sub = "mul"
                  · exact runIntBin2 .mul (by subst hs9; simpa using hEntry.symm) (Or.inr (Or.inr (Or.inl ⟨rfl, hs9⟩)))
                  · simp [hs9] at hEntry
                    by_cases hs10 : sub = "ediv"
                    · exact runIntBin2 .ediv (by subst hs10; simpa using hEntry.symm) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs10⟩))))
                    · simp [hs10] at hEntry
                      by_cases hs11 : sub = "divExact"
                      · subst hs11; simp at hEntry; subst hEntry
                        have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                        subst hbF
                        match argTerms, hArity with
                        | [t0, t1, t2], _ =>
                          obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
                          simp_scalar_eval hEval hNotLt
                          cases v0 with
                          | int a =>
                            cases v1 with
                            | int b =>
                              dsimp only at hEval
                              unfold Scalar.evalIntBin at hEval
                              split at hEval; · contradiction
                              next hokAB =>
                                have hokA : Scalar.intOk cfg.maxBytes a = true := by
                                  cases h1 : Scalar.intOk cfg.maxBytes a <;> simp_all
                                have hokB : Scalar.intOk cfg.maxBytes b = true := by
                                  cases h2 : Scalar.intOk cfg.maxBytes b <;> simp_all
                                dsimp only at hEval
                                split at hEval <;> try contradiction
                                obtain ⟨rfl, _⟩ := checkIntVal_eq hEval
                                exact valRep_of_intSpec (evalIntDivExact_sound hBytes hDE hEd
                                  (intSpec_of_valRep hv0) (intSpec_of_valRep hv1)
                                  (hClosed t2 (by simp)) hokA hokB)
                            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                          | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                      · simp [hs11] at hEntry
                        by_cases hs12 : sub = "emod"
                        · exact runIntBin2 .emod (by subst hs12; simpa using hEntry.symm)
                            (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs12⟩))))
                        · simp [hs12] at hEntry
                          have runIntCmp2 : ∀ (rel : CmpRel),
                              entry = ⟨.intCmp rel false, 2, [true, true], true⟩ →
                              (rel = .eq ∧ sub = "decEq" ∨ rel = .le ∧ sub = "decLe" ∨
                               rel = .lt ∧ sub = "decLt") →
                              ValRep cfg k W v
                                (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `Int sub) 0) argTerms)
                                 else Spec.Term.appList (.const (.str `Int sub) 0) argTerms) := by
                            intro rel hEnt hKind
                            subst hEnt
                            have hop : (ScalarEntry.mk (.intCmp rel false) 2 [true, true] true).opWithBool asBool =
                                .intCmp rel asBool := by cases asBool <;> rfl
                            rw [hop] at hEval
                            match argTerms, hArity with
                            | [t0, t1], _ =>
                              obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
                              simp_scalar_eval hEval hNotLt
                              cases v0 with
                              | int a =>
                                cases v1 with
                                | int b =>
                                  dsimp only at hEval
                                  unfold Scalar.evalIntCmp at hEval
                                  split at hEval; · contradiction
                                  next hokAB =>
                                    have hokA : Scalar.intOk cfg.maxBytes a = true := by
                                      cases h1 : Scalar.intOk cfg.maxBytes a <;> simp_all
                                    have hokB : Scalar.intOk cfg.maxBytes b = true := by
                                      cases h2 : Scalar.intOk cfg.maxBytes b <;> simp_all
                                    have haS := intSpec_of_valRep hv0
                                    have hbS := intSpec_of_valRep hv1
                                    rcases hKind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                                    · simp only [Option.some.injEq] at hEval; subst hEval
                                      exact valRep_mkDecOrBool hDecEnv (evalIntDecEq_sound hBytes hEq haS hbS)
                                    · dsimp only at hEval
                                      split at hEval <;> try contradiction
                                      next hmid =>
                                      simp only [Option.some.injEq] at hEval; subst hEval
                                      exact valRep_mkDecOrBool hDecEnv (evalIntDecLe_sound hBytes hLe hDnn hSub hAdd hNeg
                                        haS hbS hokA hokB (Bool.and_eq_true_iff.mp hmid).1)
                                    · dsimp only at hEval
                                      split at hEval <;> try contradiction
                                      next hmid =>
                                      simp only [Option.some.injEq] at hEval; subst hEval
                                      have hm12 := (Bool.and_eq_true_iff.mp hmid).1
                                      exact valRep_mkDecOrBool hDecEnv (evalIntDecLt_sound hBytes hLt hDnn hSub hAdd hNeg
                                        haS hbS hokA hokB (Bool.and_eq_true_iff.mp hm12).2
                                        (Bool.and_eq_true_iff.mp hm12).1)
                                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                          by_cases hs13 : sub = "decEq"
                          · exact runIntCmp2 .eq (by subst hs13; simpa using hEntry.symm) (Or.inl ⟨rfl, hs13⟩)
                          · simp [hs13] at hEntry
                            by_cases hs14 : sub = "decLe"
                            · exact runIntCmp2 .le (by subst hs14; simpa using hEntry.symm) (Or.inr (Or.inl ⟨rfl, hs14⟩))
                            · simp [hs14] at hEntry
                              by_cases hs15 : sub = "decLt"
                              · exact runIntCmp2 .lt (by subst hs15; simpa using hEntry.symm) (Or.inr (Or.inr ⟨rfl, hs15⟩))
                              · simp [hs15] at hEntry

theorem evalFinBin_natExpr {limit : Nat} {maxShift? : Option Nat}
    {bop : FinBinKind} {n a b : Nat} {v : Value}
    {ν : Nat → Nat} (hn : ν 0 = n) (ha : ν 3 = a) (hb : ν 4 = b)
    (h : Scalar.evalFinBin limit maxShift? bop n a b = some v) :
    ∃ r, v = .word .fin r ∧ (finBinNatExpr bop).eval limit ν = some r := by
  unfold Scalar.evalFinBin at h
  split at h; · contradiction
  cases bop with
  | add =>
    dsimp only [bind, Option.bind] at h
    cases hs : Scalar.checkNat? limit (a + b) with
    | none => simp [hs] at h
    | some s =>
      rw [hs] at h; dsimp only at h
      obtain ⟨rfl, hnbS⟩ := checkNat?_eq hs
      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq h
      exact ⟨(a + b) % n, rfl, by simp [finBinNatExpr, NatExpr.eval, bind, Option.bind, NatArithOp.eval, hn, ha, hb, hnbS, hnbR]⟩
  | sub =>
    dsimp only [bind, Option.bind] at h
    cases hd : Scalar.checkNat? limit (n - b) with
    | none => simp [hd] at h
    | some d =>
      rw [hd] at h; dsimp only at h
      obtain ⟨rfl, hnbD⟩ := checkNat?_eq hd
      cases hs : Scalar.checkNat? limit ((n - b) + a) with
      | none => simp [hs] at h
      | some s =>
        rw [hs] at h; dsimp only at h
        obtain ⟨rfl, hnbS⟩ := checkNat?_eq hs
        obtain ⟨rfl, hnbR⟩ := checkWordVal_eq h
        exact ⟨((n - b) + a) % n, rfl,
          by simp [finBinNatExpr, NatExpr.eval, bind, Option.bind, NatArithOp.eval, hn, ha, hb, hnbD, hnbS, hnbR]⟩
  | mul =>
    dsimp only [bind, Option.bind] at h
    cases hm : Scalar.checkNat? limit (a * b) with
    | none => simp [hm] at h
    | some m =>
      rw [hm] at h; dsimp only at h
      obtain ⟨rfl, hnbM⟩ := checkNat?_eq hm
      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq h
      exact ⟨(a * b) % n, rfl, by simp [finBinNatExpr, NatExpr.eval, bind, Option.bind, NatArithOp.eval, hn, ha, hb, hnbM, hnbR]⟩
  | land =>
    dsimp only [bind, Option.bind] at h
    cases hx : Scalar.checkNat? limit (a &&& b) with
    | none => simp [hx] at h
    | some x =>
      rw [hx] at h; dsimp only at h
      obtain ⟨rfl, hnbX⟩ := checkNat?_eq hx
      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq h
      exact ⟨(a &&& b) % n, rfl, by simp [finBinNatExpr, NatExpr.eval, bind, Option.bind, NatArithOp.eval, hn, ha, hb, hnbX, hnbR]⟩
  | lor =>
    dsimp only [bind, Option.bind] at h
    cases hx : Scalar.checkNat? limit (a ||| b) with
    | none => simp [hx] at h
    | some x =>
      rw [hx] at h; dsimp only at h
      obtain ⟨rfl, hnbX⟩ := checkNat?_eq hx
      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq h
      exact ⟨(a ||| b) % n, rfl, by simp [finBinNatExpr, NatExpr.eval, bind, Option.bind, NatArithOp.eval, hn, ha, hb, hnbX, hnbR]⟩
  | xor =>
    dsimp only [bind, Option.bind] at h
    cases hx : Scalar.checkNat? limit (a ^^^ b) with
    | none => simp [hx] at h
    | some x =>
      rw [hx] at h; dsimp only at h
      obtain ⟨rfl, hnbX⟩ := checkNat?_eq hx
      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq h
      exact ⟨(a ^^^ b) % n, rfl, by simp [finBinNatExpr, NatExpr.eval, bind, Option.bind, NatArithOp.eval, hn, ha, hb, hnbX, hnbR]⟩
  | shiftLeft =>
    dsimp only [bind, Option.bind] at h
    cases hs : Scalar.evalShiftLeftNat limit maxShift? a b with
    | none => simp [hs] at h
    | some s =>
      rw [hs] at h; dsimp only at h
      obtain ⟨rfl, hshl⟩ := natArith_shl hs
      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq h
      have hmod : NatArithOp.mod.eval limit (a <<< b) n = some ((a <<< b) % n) := by
        simp [NatArithOp.eval, hnbR]
      exact ⟨(a <<< b) % n, rfl,
        by simp [finBinNatExpr, NatExpr.eval, bind, Option.bind, hn, ha, hb, hshl, hmod]⟩
  | shiftRight =>
    dsimp only [bind, Option.bind] at h
    cases hx : Scalar.checkNat? limit (a >>> b) with
    | none => simp [hx] at h
    | some x =>
      rw [hx] at h; dsimp only at h
      obtain ⟨rfl, hnbX⟩ := checkNat?_eq hx
      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq h
      exact ⟨(a >>> b) % n, rfl, by simp [finBinNatExpr, NatExpr.eval, bind, Option.bind, NatArithOp.eval, hn, ha, hb, hnbX, hnbR]⟩

theorem evalFinSubEntry_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {sub : String} {entry : ScalarEntry} {asBool : Bool}
    {vals : Array Value} {argTerms : List Spec.Term} {v : Value}
    (hBytes : 512 ≤ cfg.maxBytes)
    (hDecEnv : hasStandardDecidable cfg.env = true)
    (hFin : checkFinOps cfg.env = true)
    (hEntry : finSubEntry? sub = some entry)
    (hBoolOk : asBool = true → entry.decidable = true)
    (hArity : argTerms.length = entry.arity)
    (hClosed : ∀ x ∈ argTerms, Spec.Term.Closed x)
    (hRep : EnvRep cfg k W vals (filterByMask entry.keepMask argTerms))
    (hEval : Scalar.evalScalarOp cfg.maxBytes cfg.env.maxExponent? cfg.env.maxShift?
      (entry.opWithBool asBool) vals = some v) :
    ValRep cfg k W v
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `Fin sub) 0) argTerms)
       else Spec.Term.appList (.const (.str `Fin sub) 0) argTerms) := by
  have hNotLt : ¬ (cfg.maxBytes < Scalar.minScalarBytes) := by
    unfold Scalar.minScalarBytes; omega
  have htApp : Spec.Term.Closed (Spec.Term.appList (.const (.str `Fin sub) 0) argTerms) :=
    Spec.Term.Closed.appList trivial hClosed
  have htGoal : Spec.Term.Closed
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `Fin sub) 0) argTerms)
       else Spec.Term.appList (.const (.str `Fin sub) 0) argTerms) := by
    cases asBool <;> exact htApp
  unfold checkFinOps at hFin
  simp only [Bool.and_eq_true] at hFin
  rcases hFin with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hOfN, hVal⟩, hToN⟩, hSucc⟩, hAllBin⟩, hDiv⟩, hMod⟩, hModn⟩, _⟩, hLt⟩, hLe⟩
  unfold finSubEntry? at hEntry
  by_cases hs1 : sub = "ofNat"
  · subst hs1; simp at hEntry; subst hEntry
    have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
    subst hbF
    match argTerms, hArity with
    | [tN, tInst, tA], _ =>
      obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
      simp_scalar_eval hEval hNotLt
      cases v0 with
      | nat n =>
        cases v1 with
        | nat a =>
          dsimp only at hEval
          split at hEval <;> try contradiction
          obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
          let σ : Nat → Spec.Term := fun | 0 => tN | 1 => tInst | 2 => tA | _ => .stuck
          have hσ : ∀ i, Spec.Term.Closed (σ i) := by
            intro i; dsimp [σ]; split <;> first | (apply hClosed; simp; done) | trivial
          let ν : Nat → Nat := fun | 0 => n | 2 => a | _ => 0
          have hEv : (NatExpr.bin .mod (.hole 2) (.hole 0)).eval cfg.maxBytes ν = some (a % n) := by
            simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR]
          exact valRep_of_wordSpec <| checkNatArgsToWord_sound (ν := ν) hσ hBytes hOfN ⟨hv1.2, hv0.2⟩ hEv
        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · simp [hs1] at hEntry
    by_cases hs2 : sub = "val" ∨ sub = "toNat"
    · have hEnt : entry = ⟨.finToNat, 2, [false, true], false⟩ ∧
          check1WordToNat cfg.env .fin (.str `Fin sub) [0, 10] = true := by
        rcases hs2 with rfl | rfl <;> (simp at hEntry; exact ⟨hEntry.symm, by assumption⟩)
      rcases hEnt with ⟨rfl, hChkTo⟩
      have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
      subst hbF
      match argTerms, hArity with
      | [tN, tX], _ =>
        obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
        simp_scalar_eval hEval hNotLt
        cases v0 with
        | word wk a =>
          cases wk <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
          simp only [Option.some.injEq] at hEval; subst hEval
          let ex : Nat → Spec.Term := fun | 0 => tN | _ => .stuck
          have hEx : ∀ i, Spec.Term.Closed (ex i) := by
            intro i; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
          have he := check1WordToNat_sound hEx hBytes
            (by intro h hh; simp at hh; rcases hh with rfl | rfl <;> omega) hChkTo hv0
          exact ValRep.of_nat htApp (by simpa [ex] using he)
        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
    · have hs2a : sub ≠ "val" := fun h => hs2 (Or.inl h)
      have hs2b : sub ≠ "toNat" := fun h => hs2 (Or.inr h)
      simp [hs2a, hs2b] at hEntry
      by_cases hs3 : sub = "succ"
      · subst hs3; simp at hEntry; subst hEntry
        have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
        subst hbF
        match argTerms, hArity with
        | [tN, tX], _ =>
          obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
          simp_scalar_eval hEval hNotLt
          cases v0 with
          | word wk a =>
            cases wk <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
            dsimp only at hEval
            split at hEval <;> try contradiction
            obtain ⟨rfl, hnb1⟩ := checkWordVal_eq hEval
            let ex : Nat → Spec.Term := fun | 0 => tN | _ => .stuck
            have hEx : ∀ i, Spec.Term.Closed (ex i) := by
              intro i; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
            let ν : Nat → Nat := fun | 3 => a | _ => 0
            have hEv : (NatExpr.bin .add (.hole 3) (.lit 1)).eval cfg.maxBytes ν = some (a + 1) := by
              simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnb1]
            have hWS := check1WordToWord_sound hEx hBytes
              (by intro h hh; simp at hh; rcases hh with rfl | rfl <;> omega)
              hSucc hv0 (ν := ν) rfl ⟨⟨1, rfl⟩, trivial⟩ hEv
            exact valRep_of_wordSpec (by simpa [ex] using hWS)
          | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
      · simp [hs3] at hEntry
        have runFinBin : ∀ (bop : FinBinKind),
            entry = ⟨.finBin bop, 3, [true, true, true], false⟩ →
            .str `Fin sub = finBinFnName bop →
            ValRep cfg k W v
              (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `Fin sub) 0) argTerms)
               else Spec.Term.appList (.const (.str `Fin sub) 0) argTerms) := by
          intro bop hEnt hFnEq
          subst hEnt
          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
          subst hbF
          match argTerms, hArity with
          | [tN, tX, tY], _ =>
            obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
            simp_scalar_eval hEval hNotLt
            cases v0 with
            | nat n =>
              cases v1 with
              | word wk1 a =>
                cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                cases v2 with
                | word wk2 b =>
                  cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                  dsimp only at hEval
                  let ν : Nat → Nat := fun | 0 => n | 3 => a | 4 => b | _ => 0
                  obtain ⟨r, rfl, hEv⟩ := evalFinBin_natExpr (ν := ν) rfl rfl rfl hEval
                  let ex : Nat → Spec.Term := fun | 0 => tN | _ => .stuck
                  have hEx : ∀ i, Spec.Term.Closed (ex i) := by
                    intro i; dsimp [ex]; split <;> first | exact hv0.1 | trivial
                  have hBopChk : check2WordsToWord cfg.env .fin .fin .fin (finBinFnName bop)
                      [0, 10, 20] (finBinNatExpr bop) = true :=
                    (List.all_eq_true.mp hAllBin) bop (by cases bop <;> simp [allFinBinKinds])
                  have hHoles : (finBinNatExpr bop).HolesOk cfg.env cfg.maxBytes
                      (fun i => if i < 3 then ex i else if i == 3 then .lit (.natVal (ν 3))
                        else if i == 4 then .lit (.natVal (ν 4)) else .stuck) ν := by
                    cases bop <;> exact ⟨by first | exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩ | exact ⟨⟨hv0.2, ⟨1, rfl⟩⟩, ⟨1, rfl⟩⟩, hv0.2⟩
                  have hWS := check2WordsToWord_sound hEx hBytes
                    (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                    hBopChk hv1 hv2 rfl rfl hHoles hEv
                  rw [hFnEq]
                  exact valRep_of_wordSpec (by simpa [ex] using hWS)
                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
        by_cases hb1 : sub = "add"
        · exact runFinBin .add (by subst hb1; simpa using hEntry.symm) (by subst hb1; rfl)
        · simp [hb1] at hEntry
          by_cases hb2 : sub = "sub"
          · exact runFinBin .sub (by subst hb2; simpa using hEntry.symm) (by subst hb2; rfl)
          · simp [hb2] at hEntry
            by_cases hb3 : sub = "mul"
            · exact runFinBin .mul (by subst hb3; simpa using hEntry.symm) (by subst hb3; rfl)
            · simp [hb3] at hEntry
              by_cases hb4 : sub = "land"
              · exact runFinBin .land (by subst hb4; simpa using hEntry.symm) (by subst hb4; rfl)
              · simp [hb4] at hEntry
                by_cases hb5 : sub = "lor"
                · exact runFinBin .lor (by subst hb5; simpa using hEntry.symm) (by subst hb5; rfl)
                · simp [hb5] at hEntry
                  by_cases hb6 : sub = "xor"
                  · exact runFinBin .xor (by subst hb6; simpa using hEntry.symm) (by subst hb6; rfl)
                  · simp [hb6] at hEntry
                    by_cases hb7 : sub = "shiftLeft"
                    · exact runFinBin .shiftLeft (by subst hb7; simpa using hEntry.symm) (by subst hb7; rfl)
                    · simp [hb7] at hEntry
                      by_cases hb8 : sub = "shiftRight"
                      · exact runFinBin .shiftRight (by subst hb8; simpa using hEntry.symm) (by subst hb8; rfl)
                      · simp [hb8] at hEntry
                        by_cases hd1 : sub = "div" ∨ sub = "mod"
                        · rcases hd1 with rfl | rfl
                          · simp at hEntry; subst hEntry
                            have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                            subst hbF
                            match argTerms, hArity with
                            | [tN, tX, tY], _ =>
                              obtain ⟨v1, v2, rfl, hv1, hv2⟩ := unpack2Vals hRep
                              simp_scalar_eval hEval hNotLt
                              cases v1 with
                              | word wk1 a =>
                                cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                cases v2 with
                                | word wk2 b =>
                                  cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                  dsimp only at hEval
                                  split at hEval <;> try contradiction
                                  obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                                  let ex : Nat → Spec.Term := fun | 0 => tN | _ => .stuck
                                  have hEx : ∀ i, Spec.Term.Closed (ex i) := by
                                    intro i; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
                                  let ν : Nat → Nat := fun | 3 => a | 4 => b | _ => 0
                                  have hWS := check2WordsToWord_sound hEx hBytes
                                    (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                    hDiv hv1 hv2 (ν := ν) rfl rfl ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
                                    (res := a / b) (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                                  exact valRep_of_wordSpec (by simpa [ex] using hWS)
                                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                          · simp at hEntry; subst hEntry
                            have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                            subst hbF
                            match argTerms, hArity with
                            | [tN, tX, tY], _ =>
                              obtain ⟨v1, v2, rfl, hv1, hv2⟩ := unpack2Vals hRep
                              simp_scalar_eval hEval hNotLt
                              cases v1 with
                              | word wk1 a =>
                                cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                cases v2 with
                                | word wk2 b =>
                                  cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                  dsimp only at hEval
                                  split at hEval <;> try contradiction
                                  obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                                  let ex : Nat → Spec.Term := fun | 0 => tN | _ => .stuck
                                  have hEx : ∀ i, Spec.Term.Closed (ex i) := by
                                    intro i; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
                                  let ν : Nat → Nat := fun | 3 => a | 4 => b | _ => 0
                                  have hWS := check2WordsToWord_sound hEx hBytes
                                    (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                    hMod hv1 hv2 (ν := ν) rfl rfl ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
                                    (res := a % b) (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                                  exact valRep_of_wordSpec (by simpa [ex] using hWS)
                                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                        · have hd1a : sub ≠ "div" := fun h => hd1 (Or.inl h)
                          have hd1b : sub ≠ "mod" := fun h => hd1 (Or.inr h)
                          simp [hd1a, hd1b] at hEntry
                          by_cases hm1 : sub = "modn"
                          · subst hm1; simp at hEntry; subst hEntry
                            have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                            subst hbF
                            match argTerms, hArity with
                            | [tN, tX, tM], _ =>
                              obtain ⟨v1, v2, rfl, hv1, hv2⟩ := unpack2Vals hRep
                              simp_scalar_eval hEval hNotLt
                              cases v1 with
                              | word wk1 a =>
                                cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                cases v2 with
                                | nat m =>
                                  dsimp only at hEval
                                  split at hEval <;> try contradiction
                                  obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                                  let ex : Nat → Spec.Term := fun | 0 => tN | 1 => tM | _ => .stuck
                                  have hEx : ∀ i, Spec.Term.Closed (ex i) := by
                                    intro i; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
                                  let ν : Nat → Nat := fun | 1 => m | 3 => a | _ => 0
                                  have hWS := check1WordToWord_sound hEx hBytes
                                    (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                    hModn hv1 (ν := ν) rfl ⟨⟨1, rfl⟩, hv2.2⟩
                                    (res := a % m) (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                                  exact valRep_of_wordSpec (by simpa [ex] using hWS)
                                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                          · simp [hm1] at hEntry
                            have runFinCmp : ∀ (rel : CmpRel),
                                entry = ⟨.finCmp rel false, 3, [false, true, true], true⟩ →
                                check2WordsCmp cfg.env .fin (.str `Fin sub) [0, 10, 20] rel true = true →
                                ValRep cfg k W v
                                  (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `Fin sub) 0) argTerms)
                                   else Spec.Term.appList (.const (.str `Fin sub) 0) argTerms) := by
                              intro rel hEnt hCmpChk
                              subst hEnt
                              have hop : (ScalarEntry.mk (.finCmp rel false) 3 [false, true, true] true).opWithBool asBool =
                                  .finCmp rel asBool := by cases asBool <;> rfl
                              rw [hop] at hEval
                              match argTerms, hArity with
                              | [tN, tX, tY], _ =>
                                obtain ⟨v1, v2, rfl, hv1, hv2⟩ := unpack2Vals hRep
                                simp_scalar_eval hEval hNotLt
                                cases v1 with
                                | word wk1 a =>
                                  cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                  cases v2 with
                                  | word wk2 b =>
                                    cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                    dsimp only at hEval
                                    split at hEval <;> try contradiction
                                    next hnbAll =>
                                    simp only [Option.some.injEq] at hEval; subst hEval
                                    have hnbA1 : Spec.numBytes (a + 1) ≤ cfg.maxBytes := by
                                      simpa [Scalar.natOk, decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hnbAll).2
                                    let ex : Nat → Spec.Term := fun | 0 => tN | _ => .stuck
                                    have hEx : ∀ i, Spec.Term.Closed (ex i) := by
                                      intro i; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
                                    have hDS := check2WordsCmp_sound hEx hBytes
                                      (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                      hCmpChk hv1 hv2 (fun _ => hnbA1)
                                    cases rel <;> exact valRep_mkDecOrBool hDecEnv (by simpa [ex, evalCmpRel] using hDS)
                                  | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                            by_cases hc1 : sub = "decLt"
                            · exact runFinCmp .lt (by subst hc1; simpa using hEntry.symm) (by subst hc1; exact hLt)
                            · simp [hc1] at hEntry
                              by_cases hc2 : sub = "decLe"
                              · exact runFinCmp .le (by subst hc2; simpa using hEntry.symm) (by subst hc2; exact hLe)
                              · simp [hc2] at hEntry

theorem evalBvSubEntry_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {sub : String} {entry : ScalarEntry} {asBool : Bool}
    {vals : Array Value} {argTerms : List Spec.Term} {v : Value}
    (hBytes : 512 ≤ cfg.maxBytes)
    (hDecEnv : hasStandardDecidable cfg.env = true)
    (hBv : checkBitVecOps cfg.env = true)
    (hEntry : bvSubEntry? sub = some entry)
    (hBoolOk : asBool = true → entry.decidable = true)
    (hArity : argTerms.length = entry.arity)
    (hClosed : ∀ x ∈ argTerms, Spec.Term.Closed x)
    (hRep : EnvRep cfg k W vals (filterByMask entry.keepMask argTerms))
    (hEval : Scalar.evalScalarOp cfg.maxBytes cfg.env.maxExponent? cfg.env.maxShift?
      (entry.opWithBool asBool) vals = some v) :
    ValRep cfg k W v
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms)
       else Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms) := by
  have hNotLt : ¬ (cfg.maxBytes < Scalar.minScalarBytes) := by
    unfold Scalar.minScalarBytes; omega
  have htApp : Spec.Term.Closed (Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms) :=
    Spec.Term.Closed.appList trivial hClosed
  have htGoal : Spec.Term.Closed
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms)
       else Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms) := by
    cases asBool <;> exact htApp
  unfold checkBitVecOps at hBv
  simp only [Bool.and_eq_true] at hBv
  rcases hBv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hOfN, hOfNLT⟩, hToN⟩, hToF⟩, hNeg⟩, hNot⟩,
    hAdd⟩, hSub⟩, hMul⟩, hAllDir⟩, hShl⟩, hUshr⟩, hApp⟩, hExt⟩, hDecEq⟩, _⟩, _⟩, hUlt⟩, hUle⟩
  unfold bvSubEntry? at hEntry
  by_cases hs1 : sub = "ofNat"
  · subst hs1; simp at hEntry; subst hEntry
    have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
    subst hbF
    match argTerms, hArity with
    | [tW, tI], _ =>
      obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
      simp_scalar_eval hEval hNotLt
      cases v0 with
      | nat w =>
        cases v1 with
        | nat i =>
          dsimp only [bind, Option.bind, pure] at hEval
          cases hcore : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? w i with
          | none => simp [hcore] at hEval
          | some r =>
            rw [hcore] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
            obtain ⟨rfl, hpow, hmod⟩ := bvOfNatCore_ok hcore
            let σ : Nat → Spec.Term := fun | 0 => tW | 1 => tI | _ => .stuck
            have hσ : ∀ i, Spec.Term.Closed (σ i) := by
              intro j; dsimp [σ]; split <;> first | exact hv0.1 | exact hv1.1 | trivial
            let ν : Nat → Nat := fun | 0 => w | 1 => i | _ => 0
            exact valRep_of_wordSpec <| checkNatArgsToWord_sound (ν := ν) hσ hBytes hOfN ⟨hv1.2, trivial, hv0.2⟩
              (by simp [bvPow2, NatExpr.eval, bind, Option.bind, ν, hpow, hmod])
        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · simp [hs1] at hEntry
    by_cases hs2 : sub = "ofNatLT"
    · subst hs2; simp at hEntry; subst hEntry
      have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
      subst hbF
      match argTerms, hArity with
      | [tW, tI, tP], _ =>
        obtain ⟨v1, rfl, hv1⟩ := unpack1Val hRep
        simp_scalar_eval hEval hNotLt
        cases v1 with
        | nat i =>
          simp only [Option.some.injEq] at hEval; subst hEval
          let σ : Nat → Spec.Term := fun | 0 => tW | 1 => tI | 2 => tP | _ => .stuck
          have hσ : ∀ j, Spec.Term.Closed (σ j) := by
            intro j; dsimp [σ]; split <;> first | (apply hClosed; simp; done) | trivial
          let ν : Nat → Nat := fun | 1 => i | _ => 0
          exact valRep_of_wordSpec <| checkNatArgsToWord_sound (ν := ν) hσ hBytes hOfNLT hv1.2 (res := i) rfl
        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
    · simp [hs2] at hEntry
      by_cases hs3 : sub = "toNat"
      · subst hs3; simp at hEntry; subst hEntry
        have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
        subst hbF
        match argTerms, hArity with
        | [tW, tX], _ =>
          obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
          simp_scalar_eval hEval hNotLt
          cases v0 with
          | word wk a =>
            cases wk <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
            simp only [Option.some.injEq] at hEval; subst hEval
            let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
            have hEx : ∀ j, Spec.Term.Closed (ex j) := by
              intro j; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
            have he := check1WordToNat_sound hEx hBytes
              (by intro h hh; simp at hh; rcases hh with rfl | rfl <;> omega) hToN hv0
            exact ValRep.of_nat htApp (by simpa [ex] using he)
          | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
      · simp [hs3] at hEntry
        by_cases hs4 : sub = "toFin"
        · subst hs4; simp at hEntry; subst hEntry
          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
          subst hbF
          match argTerms, hArity with
          | [tW, tX], _ =>
            obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
            simp_scalar_eval hEval hNotLt
            cases v0 with
            | word wk a =>
              cases wk <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
              simp only [Option.some.injEq] at hEval; subst hEval
              let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
              have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                intro j; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
              let ν : Nat → Nat := fun | 3 => a | _ => 0
              have hWS := check1WordToWord_sound hEx hBytes
                (by intro h hh; simp at hh; rcases hh with rfl | rfl <;> omega)
                hToF hv0 (ν := ν) rfl ⟨1, rfl⟩ (res := a) rfl
              exact valRep_of_wordSpec (by simpa [ex] using hWS)
            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
        · simp [hs4] at hEntry
          by_cases hs5 : sub = "neg" ∨ sub = "not"
          · rcases hs5 with rfl | rfl
            · simp at hEntry; subst hEntry
              have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
              subst hbF
              match argTerms, hArity with
              | [tW, tX], _ =>
                obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
                simp_scalar_eval hEval hNotLt
                cases v0 with
                | nat w =>
                  cases v1 with
                  | word wk a =>
                    cases wk <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                    dsimp only at hEval
                    split at hEval; · contradiction
                    dsimp only [bind, Option.bind, pure] at hEval
                    cases hcore : Scalar.bvNegCore cfg.maxBytes cfg.env.maxExponent? w a with
                    | none => simp [hcore] at hEval
                    | some r =>
                      rw [hcore] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                      obtain ⟨rfl, hpow, hsub, hmod⟩ := bvNegCore_ok hcore
                      let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
                      have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                        intro j; dsimp [ex]; split <;> first | exact hv0.1 | trivial
                      let ν : Nat → Nat := fun | 0 => w | 3 => a | _ => 0
                      have hWS := check1WordToWord_sound hEx hBytes
                        (by intro h hh; simp at hh; rcases hh with rfl | rfl <;> omega)
                        hNeg hv1 (ν := ν) rfl ⟨⟨⟨trivial, hv0.2⟩, ⟨1, rfl⟩⟩, trivial, hv0.2⟩
                        (res := (2 ^ w - a) % (2 ^ w))
                        (by simp [bvUnaryNatExpr, bvPow2, NatExpr.eval, bind, Option.bind, ν, hpow, hsub, hmod])
                      exact valRep_of_wordSpec (by simpa [ex] using hWS)
                  | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
            · simp at hEntry; subst hEntry
              have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
              subst hbF
              match argTerms, hArity with
              | [tW, tX], _ =>
                obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
                simp_scalar_eval hEval hNotLt
                cases v0 with
                | nat w =>
                  cases v1 with
                  | word wk a =>
                    cases wk <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                    dsimp only at hEval
                    split at hEval; · contradiction
                    dsimp only [bind, Option.bind] at hEval
                    cases hp : Scalar.evalPowNat cfg.maxBytes cfg.env.maxExponent? 2 w with
                    | none => simp [hp] at hEval
                    | some p =>
                      rw [hp] at hEval; dsimp only at hEval
                      obtain ⟨rfl, hpow⟩ := natArith_pow hp
                      cases hones : Scalar.checkNat? cfg.maxBytes (2 ^ w - 1) with
                      | none => simp [hones] at hEval
                      | some ones =>
                        rw [hones] at hEval; dsimp only at hEval
                        obtain ⟨rfl, hnbOnes⟩ := checkNat?_eq hones
                        obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                        let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
                        have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                          intro j; dsimp [ex]; split <;> first | exact hv0.1 | trivial
                        let ν : Nat → Nat := fun | 0 => w | 3 => a | _ => 0
                        have hsub1 : NatArithOp.sub.eval cfg.maxBytes (2 ^ w) 1 = some (2 ^ w - 1) := by
                          simp [NatArithOp.eval, hnbOnes]
                        have hxor : NatArithOp.xor.eval cfg.maxBytes (2 ^ w - 1) a = some ((2 ^ w - 1) ^^^ a) := by
                          simp [NatArithOp.eval, hnbR]
                        have hWS := check1WordToWord_sound hEx hBytes
                          (by intro h hh; simp at hh; rcases hh with rfl | rfl <;> omega)
                          hNot hv1 (ν := ν) rfl ⟨⟨⟨trivial, hv0.2⟩, trivial⟩, ⟨1, rfl⟩⟩
                          (res := (2 ^ w - 1) ^^^ a)
                          (by simp [bvUnaryNatExpr, bvPow2, NatExpr.eval, bind, Option.bind, ν, hpow, hsub1, hxor])
                        exact valRep_of_wordSpec (by simpa [ex] using hWS)
                  | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
          · have hs5a : sub ≠ "neg" := fun h => hs5 (Or.inl h)
            have hs5b : sub ≠ "not" := fun h => hs5 (Or.inr h)
            simp [hs5a, hs5b] at hEntry
            have runBvBin : ∀ (bop : BvBinKind),
                entry = ⟨.bvBin bop, 3, [true, true, true], false⟩ →
                .str `BitVec sub = bvBinFnName bop →
                check2WordsToWord cfg.env .bitvec .bitvec .bitvec (bvBinFnName bop) [0, 10, 20]
                  (bvBinNatExpr bop) = true →
                ValRep cfg k W v
                  (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms)
                   else Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms) := by
              intro bop hEnt hFnEq hBopChk
              subst hEnt
              have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
              subst hbF
              match argTerms, hArity with
              | [tW, tX, tY], _ =>
                obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                simp_scalar_eval hEval hNotLt
                cases v0 with
                | nat w =>
                  cases v1 with
                  | word wk1 a =>
                    cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                    cases v2 with
                    | word wk2 b =>
                      cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                      dsimp only at hEval
                      split at hEval; · contradiction
                      let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
                      have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                        intro j; dsimp [ex]; split <;> first | exact hv0.1 | trivial
                      let ν : Nat → Nat := fun | 0 => w | 3 => a | 4 => b | _ => 0
                      have hHolesRange : ∀ h ∈ [0, 10, 20], h < 3 ∨ h = 10 ∨ h = 20 := by
                        intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega
                      cases bop with
                      | add =>
                        dsimp only [bind, Option.bind, pure] at hEval
                        cases hc : Scalar.bvAddCore cfg.maxBytes cfg.env.maxExponent? w a b with
                        | none => simp [hc] at hEval
                        | some r =>
                          rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                          obtain ⟨rfl, hadd, hpow, hmod⟩ := bvAddCore_ok hc
                          have hWS := check2WordsToWord_sound hEx hBytes hHolesRange hBopChk hv1 hv2
                            (ν := ν) rfl rfl ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, trivial, hv0.2⟩
                            (res := (a + b) % (2 ^ w))
                            (by simp [bvBinNatExpr, bvPow2, NatExpr.eval, bind, Option.bind, ν, hadd, hpow, hmod])
                          rw [hFnEq]; exact valRep_of_wordSpec (by simpa [ex] using hWS)
                      | sub =>
                        dsimp only [bind, Option.bind, pure] at hEval
                        cases hc : Scalar.bvSubCore cfg.maxBytes cfg.env.maxExponent? w a b with
                        | none => simp [hc] at hEval
                        | some r =>
                          rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                          obtain ⟨rfl, hpow, hsub, hadd, hmod⟩ := bvSubCore_ok hc
                          have hWS := check2WordsToWord_sound hEx hBytes hHolesRange hBopChk hv1 hv2
                            (ν := ν) rfl rfl ⟨⟨⟨⟨trivial, hv0.2⟩, ⟨1, rfl⟩⟩, ⟨1, rfl⟩⟩, trivial, hv0.2⟩
                            (res := ((2 ^ w - b) + a) % (2 ^ w))
                            (by simp [bvBinNatExpr, bvPow2, NatExpr.eval, bind, Option.bind, ν, hpow, hsub, hadd, hmod])
                          rw [hFnEq]; exact valRep_of_wordSpec (by simpa [ex] using hWS)
                      | mul =>
                        dsimp only [bind, Option.bind, pure] at hEval
                        cases hm : Scalar.checkNat? cfg.maxBytes (a * b) with
                        | none => simp [hm] at hEval
                        | some m =>
                          rw [hm] at hEval; dsimp only at hEval
                          obtain ⟨rfl, hnbM⟩ := checkNat?_eq hm
                          cases hc : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? w (a * b) with
                          | none => simp [hc] at hEval
                          | some r =>
                            rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                            obtain ⟨rfl, hpow, hmod⟩ := bvOfNatCore_ok hc
                            have hmul : NatArithOp.mul.eval cfg.maxBytes a b = some (a * b) := by
                              simp [NatArithOp.eval, hnbM]
                            have hWS := check2WordsToWord_sound hEx hBytes hHolesRange hBopChk hv1 hv2
                              (ν := ν) rfl rfl ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, trivial, hv0.2⟩
                              (res := (a * b) % (2 ^ w))
                              (by simp [bvBinNatExpr, bvPow2, NatExpr.eval, bind, Option.bind, ν, hmul, hpow, hmod])
                            rw [hFnEq]; exact valRep_of_wordSpec (by simpa [ex] using hWS)
                    | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                  | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
            by_cases hb1 : sub = "add"
            · exact runBvBin .add (by subst hb1; simpa using hEntry.symm) (by subst hb1; rfl) hAdd
            · simp [hb1] at hEntry
              by_cases hb2 : sub = "sub"
              · exact runBvBin .sub (by subst hb2; simpa using hEntry.symm) (by subst hb2; rfl) hSub
              · simp [hb2] at hEntry
                by_cases hb3 : sub = "mul"
                · exact runBvBin .mul (by subst hb3; simpa using hEntry.symm) (by subst hb3; rfl) hMul
                · simp [hb3] at hEntry
                  have runBvDirect : ∀ (dop : BvDirectBinKind),
                      entry = ⟨.bvDirectBin dop, 3, [false, true, true], false⟩ →
                      .str `BitVec sub = bvDirectBinFnName dop →
                      ValRep cfg k W v
                        (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms)
                         else Spec.Term.appList (.const (.str `BitVec sub) 0) argTerms) := by
                    intro dop hEnt hFnEq
                    subst hEnt
                    have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                    subst hbF
                    match argTerms, hArity with
                    | [tW, tX, tY], _ =>
                      obtain ⟨v1, v2, rfl, hv1, hv2⟩ := unpack2Vals hRep
                      simp_scalar_eval hEval hNotLt
                      cases v1 with
                      | word wk1 a =>
                        cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                        cases v2 with
                        | word wk2 b =>
                          cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                          dsimp only at hEval
                          split at hEval; · contradiction
                          let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
                          have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                            intro j; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
                          let ν : Nat → Nat := fun | 3 => a | 4 => b | _ => 0
                          have hDopChk : check2WordsToWord cfg.env .bitvec .bitvec .bitvec
                              (bvDirectBinFnName dop) [0, 10, 20] (.bin (bvDirectBinArith dop) (.hole 3) (.hole 4)) = true :=
                            (List.all_eq_true.mp hAllDir) dop (by cases dop <;> simp [allBvDirectBinKinds])
                          have hRange : ∀ h ∈ [0, 10, 20], h < 3 ∨ h = 10 ∨ h = 20 := by
                            intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega
                          rw [hFnEq]
                          cases dop <;> (
                            obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                            have hWS := check2WordsToWord_sound hEx hBytes hRange hDopChk hv1 hv2
                              (ν := ν) rfl rfl ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
                              (by simp [bvDirectBinArith, NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR]; rfl)
                            exact valRep_of_wordSpec (by simpa [ex] using hWS))
                        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                  by_cases hd1 : sub = "udiv"
                  · exact runBvDirect .udiv (by subst hd1; simpa using hEntry.symm) (by subst hd1; rfl)
                  · simp [hd1] at hEntry
                    by_cases hd2 : sub = "umod"
                    · exact runBvDirect .umod (by subst hd2; simpa using hEntry.symm) (by subst hd2; rfl)
                    · simp [hd2] at hEntry
                      by_cases hd3 : sub = "and"
                      · exact runBvDirect .and (by subst hd3; simpa using hEntry.symm) (by subst hd3; rfl)
                      · simp [hd3] at hEntry
                        by_cases hd4 : sub = "or"
                        · exact runBvDirect .or (by subst hd4; simpa using hEntry.symm) (by subst hd4; rfl)
                        · simp [hd4] at hEntry
                          by_cases hd5 : sub = "xor"
                          · exact runBvDirect .xor (by subst hd5; simpa using hEntry.symm) (by subst hd5; rfl)
                          · simp [hd5] at hEntry
                            by_cases hsh1 : sub = "shiftLeft"
                            · subst hsh1; simp at hEntry; subst hEntry
                              have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                              subst hbF
                              match argTerms, hArity with
                              | [tW, tX, tS], _ =>
                                obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                                simp_scalar_eval hEval hNotLt
                                cases v0 with
                                | nat w =>
                                  cases v1 with
                                  | word wk1 a =>
                                    cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                    cases v2 with
                                    | nat s =>
                                      dsimp only [bind, Option.bind, pure] at hEval
                                      split at hEval; · contradiction
                                      cases hsh : Scalar.evalShiftLeftNat cfg.maxBytes cfg.env.maxShift? a s with
                                      | none => simp [hsh] at hEval
                                      | some sh =>
                                        rw [hsh] at hEval; dsimp only at hEval
                                        obtain ⟨rfl, hshOp⟩ := natArith_shl hsh
                                        cases hc : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? w (a <<< s) with
                                        | none => simp [hc] at hEval
                                        | some r =>
                                          rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                                          obtain ⟨rfl, hpow, hmod⟩ := bvOfNatCore_ok hc
                                          let ex : Nat → Spec.Term := fun | 0 => tW | 1 => tS | _ => .stuck
                                          have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                                            intro j; dsimp [ex]; split <;> first | exact hv0.1 | exact hv2.1 | trivial
                                          let ν : Nat → Nat := fun | 0 => w | 1 => s | 3 => a | _ => 0
                                          have hWS := check1WordToWord_sound hEx hBytes
                                            (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                            hShl hv1 (ν := ν) rfl ⟨⟨⟨1, rfl⟩, hv2.2⟩, trivial, hv0.2⟩
                                            (res := (a <<< s) % (2 ^ w))
                                            (by simp [bvPow2, NatExpr.eval, bind, Option.bind, ν, hshOp, hpow, hmod])
                                          exact valRep_of_wordSpec (by simpa [ex] using hWS)
                                    | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                  | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                            · simp [hsh1] at hEntry
                              by_cases hsh2 : sub = "ushiftRight"
                              · subst hsh2; simp at hEntry; subst hEntry
                                have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                                subst hbF
                                match argTerms, hArity with
                                | [tW, tX, tS], _ =>
                                  obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                                  simp_scalar_eval hEval hNotLt
                                  cases v0 with
                                  | nat w =>
                                    cases v1 with
                                    | word wk1 a =>
                                      cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                      cases v2 with
                                      | nat s =>
                                        dsimp only at hEval
                                        split at hEval <;> try contradiction
                                        obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                                        let ex : Nat → Spec.Term := fun | 0 => tW | 1 => tS | _ => .stuck
                                        have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                                          intro j; dsimp [ex]; split <;> first | exact hv0.1 | exact hv2.1 | trivial
                                        let ν : Nat → Nat := fun | 1 => s | 3 => a | _ => 0
                                        have hWS := check1WordToWord_sound hEx hBytes
                                          (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                          hUshr hv1 (ν := ν) rfl ⟨⟨1, rfl⟩, hv2.2⟩
                                          (res := a >>> s)
                                          (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                                        exact valRep_of_wordSpec (by simpa [ex] using hWS)
                                      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                    | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                  | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                              · simp [hsh2] at hEntry
                                by_cases hap : sub = "append"
                                · subst hap; simp at hEntry; subst hEntry
                                  have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                                  subst hbF
                                  match argTerms, hArity with
                                  | [tN, tM, tX, tY], _ =>
                                    obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                                    simp_scalar_eval hEval hNotLt
                                    cases v0 with
                                    | nat m =>
                                      cases v1 with
                                      | word wk1 a =>
                                        cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                        cases v2 with
                                        | word wk2 b =>
                                          cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                          dsimp only [bind, Option.bind] at hEval
                                          split at hEval; · contradiction
                                          cases hsh : Scalar.evalShiftLeftNat cfg.maxBytes cfg.env.maxShift? a m with
                                          | none => simp [hsh] at hEval
                                          | some sh =>
                                            rw [hsh] at hEval; dsimp only at hEval
                                            obtain ⟨rfl, hshOp⟩ := natArith_shl hsh
                                            obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                                            let ex : Nat → Spec.Term := fun | 0 => tN | 1 => tM | _ => .stuck
                                            have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                                              intro j; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
                                            let ν : Nat → Nat := fun | 1 => m | 3 => a | 4 => b | _ => 0
                                            have hlor : NatArithOp.lor.eval cfg.maxBytes (a <<< m) b = some ((a <<< m) ||| b) := by
                                              simp [NatArithOp.eval, hnbR]
                                            have hWS := check2WordsToWord_sound hEx hBytes
                                              (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl | rfl <;> omega)
                                              hApp hv1 hv2 (ν := ν) rfl rfl ⟨⟨⟨1, rfl⟩, hv0.2⟩, ⟨1, rfl⟩⟩
                                              (res := (a <<< m) ||| b)
                                              (by simp [NatExpr.eval, bind, Option.bind, ν, hshOp, hlor])
                                            exact valRep_of_wordSpec (by simpa [ex] using hWS)
                                        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                    | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                · simp [hap] at hEntry
                                  by_cases hex : sub = "extractLsb'"
                                  · subst hex; simp at hEntry; subst hEntry
                                    have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                                    subst hbF
                                    match argTerms, hArity with
                                    | [tN, tStart, tLen, tX], _ =>
                                      obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                                      simp_scalar_eval hEval hNotLt
                                      cases v0 with
                                      | nat start =>
                                        cases v1 with
                                        | nat len =>
                                          cases v2 with
                                          | word wk1 a =>
                                            cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                            dsimp only [bind, Option.bind, pure] at hEval
                                            split at hEval; · contradiction
                                            cases hsh : Scalar.checkNat? cfg.maxBytes (a >>> start) with
                                            | none => simp [hsh] at hEval
                                            | some sh =>
                                              rw [hsh] at hEval; dsimp only at hEval
                                              obtain ⟨rfl, hnbSh⟩ := checkNat?_eq hsh
                                              cases hc : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? len (a >>> start) with
                                              | none => simp [hc] at hEval
                                              | some r =>
                                                rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                                                obtain ⟨rfl, hpow, hmod⟩ := bvOfNatCore_ok hc
                                                let ex : Nat → Spec.Term := fun | 0 => tN | 1 => tStart | 2 => tLen | _ => .stuck
                                                have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                                                  intro j; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
                                                let ν : Nat → Nat := fun | 1 => start | 2 => len | 3 => a | _ => 0
                                                have hshr : NatArithOp.shiftRight.eval cfg.maxBytes a start = some (a >>> start) := by
                                                  simp [NatArithOp.eval, hnbSh]
                                                have hWS := check1WordToWord_sound hEx hBytes
                                                  (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl | rfl <;> omega)
                                                  hExt hv2 (ν := ν) rfl ⟨⟨⟨1, rfl⟩, hv0.2⟩, trivial, hv1.2⟩
                                                  (res := (a >>> start) % (2 ^ len))
                                                  (by simp [NatExpr.eval, bind, Option.bind, ν, hshr, hpow, hmod])
                                                exact valRep_of_wordSpec (by simpa [ex] using hWS)
                                          | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                  · simp [hex] at hEntry
                                    by_cases hde : sub = "decEq"
                                    · subst hde; simp at hEntry; subst hEntry
                                      have hop : (ScalarEntry.mk (.bvCmp .eq false) 3 [true, true, true] true).opWithBool asBool =
                                          .bvCmp .eq asBool := by cases asBool <;> rfl
                                      rw [hop] at hEval
                                      match argTerms, hArity with
                                      | [tW, tX, tY], _ =>
                                        obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                                        simp_scalar_eval hEval hNotLt
                                        cases v0 with
                                        | nat w =>
                                          cases v1 with
                                          | word wk1 a =>
                                            cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                            cases v2 with
                                            | word wk2 b =>
                                              cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                              obtain ⟨rfl, hLtOk⟩ := bvCmpCore_ok hEval
                                              let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
                                              have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                                                intro j; dsimp [ex]; split <;> first | exact hv0.1 | trivial
                                              have hDS := check2WordsCmp_sound hEx hBytes
                                                (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                                hDecEq hv1 hv2 hLtOk
                                              exact valRep_mkDecOrBool hDecEnv (by simpa [ex] using hDS)
                                            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                          | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                    · simp [hde] at hEntry
                                      by_cases hu1 : sub = "ult" ∨ sub = "ule"
                                      · rcases hu1 with rfl | rfl
                                        · simp at hEntry; subst hEntry
                                          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                                          subst hbF
                                          match argTerms, hArity with
                                          | [tW, tX, tY], _ =>
                                            obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                                            simp_scalar_eval hEval hNotLt
                                            cases v0 with
                                            | nat w =>
                                              cases v1 with
                                              | word wk1 a =>
                                                cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                                cases v2 with
                                                | word wk2 b =>
                                                  cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                                  obtain ⟨rfl, hLtOk⟩ := bvCmpCore_ok hEval
                                                  let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
                                                  have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                                                    intro j; dsimp [ex]; split <;> first | exact hv0.1 | trivial
                                                  have hBS := check2WordsCmp_sound hEx hBytes
                                                    (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                                    hUlt hv1 hv2 hLtOk
                                                  dsimp at hBS
                                                  exact valRep_ofBool htApp (by simpa [ex] using hBS.2)
                                                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                        · simp at hEntry; subst hEntry
                                          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                                          subst hbF
                                          match argTerms, hArity with
                                          | [tW, tX, tY], _ =>
                                            obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                                            simp_scalar_eval hEval hNotLt
                                            cases v0 with
                                            | nat w =>
                                              cases v1 with
                                              | word wk1 a =>
                                                cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                                cases v2 with
                                                | word wk2 b =>
                                                  cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                                                  obtain ⟨rfl, hLtOk⟩ := bvCmpCore_ok hEval
                                                  let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
                                                  have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                                                    intro j; dsimp [ex]; split <;> first | exact hv0.1 | trivial
                                                  have hBS := check2WordsCmp_sound hEx hBytes
                                                    (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                                                    hUle hv1 hv2 hLtOk
                                                  dsimp at hBS
                                                  exact valRep_ofBool htApp (by simpa [ex] using hBS.2)
                                                | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                                      · have hu1a : sub ≠ "ult" := fun h => hu1 (Or.inl h)
                                        have hu1b : sub ≠ "ule" := fun h => hu1 (Or.inr h)
                                        simp [hu1a, hu1b] at hEntry

theorem evalFixedSubEntry_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {fk : FixedKind} {sub : String} {entry : ScalarEntry} {asBool : Bool}
    {vals : Array Value} {argTerms : List Spec.Term} {v : Value}
    (hBytes : 512 ≤ cfg.maxBytes)
    (hDecEnv : hasStandardDecidable cfg.env = true)
    (hFixed : checkFixedOps cfg.env = true)
    (hEntry : fixedSubEntry? fk sub = some entry)
    (hBoolOk : asBool = true → entry.decidable = true)
    (hArity : argTerms.length = entry.arity)
    (hClosed : ∀ x ∈ argTerms, Spec.Term.Closed x)
    (hRep : EnvRep cfg k W vals (filterByMask entry.keepMask argTerms))
    (hEval : Scalar.evalScalarOp cfg.maxBytes cfg.env.maxExponent? cfg.env.maxShift?
      (entry.opWithBool asBool) vals = some v) :
    ValRep cfg k W v
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (fk.fn sub) 0) argTerms)
       else Spec.Term.appList (.const (fk.fn sub) 0) argTerms) := by
  have hNotLt : ¬ (cfg.maxBytes < Scalar.minScalarBytes) := by
    unfold Scalar.minScalarBytes; omega
  have htApp : Spec.Term.Closed (Spec.Term.appList (.const (fk.fn sub) 0) argTerms) :=
    Spec.Term.Closed.appList trivial hClosed
  have htGoal : Spec.Term.Closed
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (fk.fn sub) 0) argTerms)
       else Spec.Term.appList (.const (fk.fn sub) 0) argTerms) := by
    cases asBool <;> exact htApp
  have hFk : checkFixedKind cfg.env fk = true :=
    (List.all_eq_true.mp hFixed) fk (by cases fk <;> simp [allFixedKinds])
  have hPowMod : 2 ^ fk.bits = fk.modulus := fk.pow2_bits_eq_modulus
  have hEx0 : ∀ i : Nat, Spec.Term.Closed (Spec.Term.stuck) := fun _ => trivial
  have hR10 : ∀ h ∈ [10], h < 3 ∨ h = 10 := by simp
  have hR1020 : ∀ h ∈ [10, 20], h < 3 ∨ h = 10 ∨ h = 20 := by
    intro h hh; simp at hh; rcases hh with rfl | rfl <;> omega
  have hCommon :
      checkNatArgsToWord cfg.env (fk.fn "ofNat") [0] fk.toWordKind (.bin .mod (.hole 0) (.lit fk.modulus)) = true ∧
      check1WordToWord cfg.env fk.toWordKind .bitvec (fk.fn "toBitVec") [10] (.hole 3) = true ∧
      check1WordToWord cfg.env fk.toWordKind fk.toWordKind (fk.fn "neg") [10]
        (.bin .mod (.bin .sub (.lit fk.modulus) (.hole 3)) (.lit fk.modulus)) = true ∧
      check1WordToWord cfg.env fk.toWordKind fk.toWordKind (fk.fn "complement") [10]
        (.bin .xor (.lit (fk.modulus - 1)) (.hole 3)) = true ∧
      check2WordsToWord cfg.env fk.toWordKind fk.toWordKind fk.toWordKind (fk.fn "add") [10, 20]
        (.bin .mod (.bin .add (.hole 3) (.hole 4)) (.lit fk.modulus)) = true ∧
      check2WordsToWord cfg.env fk.toWordKind fk.toWordKind fk.toWordKind (fk.fn "sub") [10, 20]
        (.bin .mod (.bin .add (.bin .sub (.lit fk.modulus) (.hole 4)) (.hole 3)) (.lit fk.modulus)) = true ∧
      check2WordsToWord cfg.env fk.toWordKind fk.toWordKind fk.toWordKind (fk.fn "mul") [10, 20]
        (.bin .mod (.bin .mul (.hole 3) (.hole 4)) (.lit fk.modulus)) = true ∧
      check2WordsToWord cfg.env fk.toWordKind fk.toWordKind fk.toWordKind (fk.fn "land") [10, 20]
        (.bin .land (.hole 3) (.hole 4)) = true ∧
      check2WordsToWord cfg.env fk.toWordKind fk.toWordKind fk.toWordKind (fk.fn "lor") [10, 20]
        (.bin .lor (.hole 3) (.hole 4)) = true ∧
      check2WordsToWord cfg.env fk.toWordKind fk.toWordKind fk.toWordKind (fk.fn "xor") [10, 20]
        (.bin .xor (.hole 3) (.hole 4)) = true ∧
      check2WordsCmp cfg.env fk.toWordKind (fk.fn "decEq") [10, 20] .eq true = true := by
    cases hs : fk.isSigned
    · unfold checkFixedKind at hFk
      simp only [hs, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hFk
      rcases hFk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    · unfold checkFixedKind at hFk
      simp only [hs, ite_true, Bool.and_eq_true] at hFk
      rcases hFk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, _⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  rcases hCommon with ⟨hOfN, hToBv, hNeg, hComp, hAdd, hSub, hMul, hLand, hLor, hXor, hDecEq⟩
  unfold fixedSubEntry? at hEntry
  by_cases hs1 : sub = "ofNat"
  · subst hs1; simp at hEntry; subst hEntry
    have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
    subst hbF
    match argTerms, hArity with
    | [t0], _ =>
      obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
      simp_scalar_eval hEval hNotLt
      cases v0 with
      | nat n =>
        dsimp only [bind, Option.bind, pure] at hEval
        cases hc : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? fk.bits n with
        | none => simp [hc] at hEval
        | some r =>
          rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
          obtain ⟨rfl, _, hmod⟩ := bvOfNatCore_ok hc
          rw [hPowMod] at hmod ⊢
          let σ : Nat → Spec.Term := fun | 0 => t0 | _ => .stuck
          have hσ : ∀ j, Spec.Term.Closed (σ j) := by intro j; dsimp [σ]; split <;> first | exact hv0.1 | trivial
          let ν : Nat → Nat := fun | 0 => n | _ => 0
          exact valRep_of_wordSpec <| checkNatArgsToWord_sound (ν := ν) hσ hBytes hOfN ⟨hv0.2, trivial⟩
            (by simp [NatExpr.eval, bind, Option.bind, ν, hmod])
      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · simp [hs1] at hEntry
    by_cases hs2 : sub = "toBitVec"
    · subst hs2; simp at hEntry; subst hEntry
      have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
      subst hbF
      match argTerms, hArity with
      | [t0], _ =>
        obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
        simp_scalar_eval hEval hNotLt
        cases v0 with
        | word wk a =>
          dsimp only at hEval
          by_cases hwk : (wk == fk.toWordKind) = true
          · simp only [hwk, ite_true, Option.some.injEq] at hEval; subst hEval
            have hwkEq : wk = fk.toWordKind := beq_iff_eq.mp hwk
            subst hwkEq
            let ν : Nat → Nat := fun | 3 => a | _ => 0
            exact valRep_of_wordSpec <| check1WordToWord_sound hEx0 hBytes hR10 hToBv hv0 (ν := ν) rfl ⟨1, rfl⟩ (res := a) rfl
          · simp only [hwk, Bool.false_eq_true, ite_false, Option.some.injEq] at hEval; subst hEval
            exact ValRep.of_stuck htGoal
        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
    · simp [hs2] at hEntry
      by_cases hs3 : sub = "neg" ∨ sub = "complement"
      · rcases hs3 with rfl | rfl
        · simp at hEntry; subst hEntry
          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
          subst hbF
          match argTerms, hArity with
          | [t0], _ =>
            obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
            simp_scalar_eval hEval hNotLt
            cases v0 with
            | word wk a =>
              dsimp only at hEval
              by_cases hwk : (wk == fk.toWordKind) = true
              · simp only [hwk, ite_true] at hEval
                have hwkEq : wk = fk.toWordKind := beq_iff_eq.mp hwk; subst hwkEq
                unfold Scalar.evalFixedUnary at hEval
                split at hEval; · contradiction
                dsimp only [bind, Option.bind, pure] at hEval
                cases hc : Scalar.bvNegCore cfg.maxBytes cfg.env.maxExponent? fk.bits a with
                | none => simp [hc] at hEval
                | some r =>
                  rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                  obtain ⟨rfl, _, hsub, hmod⟩ := bvNegCore_ok hc
                  rw [hPowMod] at hsub hmod ⊢
                  let ν : Nat → Nat := fun | 3 => a | _ => 0
                  exact valRep_of_wordSpec <| check1WordToWord_sound hEx0 hBytes hR10 hNeg hv0 (ν := ν) rfl
                    ⟨⟨trivial, ⟨1, rfl⟩⟩, trivial⟩ (by simp [NatExpr.eval, bind, Option.bind, ν, hsub, hmod])
              · simp only [hwk, Bool.false_eq_true, ite_false, Option.some.injEq] at hEval; subst hEval
                exact ValRep.of_stuck htGoal
            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
        · simp at hEntry; subst hEntry
          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
          subst hbF
          match argTerms, hArity with
          | [t0], _ =>
            obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
            simp_scalar_eval hEval hNotLt
            cases v0 with
            | word wk a =>
              dsimp only at hEval
              by_cases hwk : (wk == fk.toWordKind) = true
              · simp only [hwk, ite_true] at hEval
                have hwkEq : wk = fk.toWordKind := beq_iff_eq.mp hwk; subst hwkEq
                unfold Scalar.evalFixedUnary at hEval
                split at hEval; · contradiction
                dsimp only [bind, Option.bind] at hEval
                cases hp : Scalar.evalPowNat cfg.maxBytes cfg.env.maxExponent? 2 fk.bits with
                | none => simp [hp] at hEval
                | some p =>
                  rw [hp] at hEval; dsimp only at hEval
                  obtain ⟨rfl, _⟩ := natArith_pow hp
                  rw [hPowMod] at hEval
                  cases ho : Scalar.checkNat? cfg.maxBytes (fk.modulus - 1) with
                  | none => simp [ho] at hEval
                  | some ones =>
                    rw [ho] at hEval; dsimp only at hEval
                    obtain ⟨rfl, _⟩ := checkNat?_eq ho
                    obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                    let ν : Nat → Nat := fun | 3 => a | _ => 0
                    exact valRep_of_wordSpec <| check1WordToWord_sound hEx0 hBytes hR10 hComp hv0 (ν := ν) rfl
                      ⟨trivial, ⟨1, rfl⟩⟩ (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
              · simp only [hwk, Bool.false_eq_true, ite_false, Option.some.injEq] at hEval; subst hEval
                exact ValRep.of_stuck htGoal
            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
      · have hs3a : sub ≠ "neg" := fun h => hs3 (Or.inl h)
        have hs3b : sub ≠ "complement" := fun h => hs3 (Or.inr h)
        simp [hs3a, hs3b] at hEntry
        have runFixedBin : ∀ (bop : FixedBinKind),
            entry = ⟨.fixedBin fk bop, 2, [true, true], false⟩ →
            sub = fixedBinSubName bop →
            ValRep cfg k W v
              (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (fk.fn sub) 0) argTerms)
               else Spec.Term.appList (.const (fk.fn sub) 0) argTerms) := by
          intro bop hEnt hSubEq
          subst hEnt
          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
          subst hbF
          match argTerms, hArity with
          | [tX, tY], _ =>
            obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
            simp_scalar_eval hEval hNotLt
            cases v0 with
            | word wk1 a =>
              cases v1 with
              | word wk2 b =>
                dsimp only at hEval
                by_cases hwk : (wk1 == fk.toWordKind && wk2 == fk.toWordKind) = true
                · simp only [hwk, ite_true] at hEval
                  have hwk1 : wk1 = fk.toWordKind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hwk).1
                  have hwk2 : wk2 = fk.toWordKind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hwk).2
                  subst hwk1 hwk2
                  unfold Scalar.evalFixedBin at hEval
                  split at hEval; · contradiction
                  let ν : Nat → Nat := fun | 3 => a | 4 => b | _ => 0
                  subst hSubEq
                  cases bop with
                  | add =>
                    dsimp only [bind, Option.bind, pure] at hEval
                    cases hc : Scalar.bvAddCore cfg.maxBytes cfg.env.maxExponent? fk.bits a b with
                    | none => simp [hc] at hEval
                    | some r =>
                      rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                      obtain ⟨rfl, hadd, _, hmod⟩ := bvAddCore_ok hc
                      rw [hPowMod] at hmod ⊢
                      exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hAdd hv0 hv1 (ν := ν) rfl rfl
                        ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, trivial⟩ (by simp [NatExpr.eval, bind, Option.bind, ν, hadd, hmod])
                  | sub =>
                    dsimp only [bind, Option.bind, pure] at hEval
                    cases hc : Scalar.bvSubCore cfg.maxBytes cfg.env.maxExponent? fk.bits a b with
                    | none => simp [hc] at hEval
                    | some r =>
                      rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                      obtain ⟨rfl, _, hsub, hadd, hmod⟩ := bvSubCore_ok hc
                      rw [hPowMod] at hsub hadd hmod ⊢
                      exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hSub hv0 hv1 (ν := ν) rfl rfl
                        ⟨⟨⟨trivial, ⟨1, rfl⟩⟩, ⟨1, rfl⟩⟩, trivial⟩
                        (by simp [NatExpr.eval, bind, Option.bind, ν, hsub, hadd, hmod])
                  | mul =>
                    dsimp only [bind, Option.bind, pure] at hEval
                    cases hm : Scalar.checkNat? cfg.maxBytes (a * b) with
                    | none => simp [hm] at hEval
                    | some m =>
                      rw [hm] at hEval; dsimp only at hEval
                      obtain ⟨rfl, hnbM⟩ := checkNat?_eq hm
                      cases hc : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? fk.bits (a * b) with
                      | none => simp [hc] at hEval
                      | some r =>
                        rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                        obtain ⟨rfl, _, hmod⟩ := bvOfNatCore_ok hc
                        rw [hPowMod] at hmod ⊢
                        have hmul : NatArithOp.mul.eval cfg.maxBytes a b = some (a * b) := by
                          simp [NatArithOp.eval, hnbM]
                        exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hMul hv0 hv1 (ν := ν) rfl rfl
                          ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, trivial⟩
                          (by simp [NatExpr.eval, bind, Option.bind, ν, hmul, hmod])
                  | land =>
                    obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                    exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hLand hv0 hv1 (ν := ν) rfl rfl
                      ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩ (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                  | lor =>
                    obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                    exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hLor hv0 hv1 (ν := ν) rfl rfl
                      ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩ (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                  | xor =>
                    obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                    exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hXor hv0 hv1 (ν := ν) rfl rfl
                      ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩ (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                  | div =>
                    dsimp only at hEval
                    cases hSig : fk.isSigned
                    · simp only [hSig, Bool.false_eq_true, ite_false] at hEval
                      have hUnsig : _ := hFk
                      unfold checkFixedKind at hUnsig
                      simp only [hSig, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hUnsig
                      rcases hUnsig with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hDivU⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                      exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hDivU hv0 hv1
                        (ν := ν) rfl rfl ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
                        (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                    · simp [hSig] at hEval
                  | mod =>
                    dsimp only at hEval
                    cases hSig : fk.isSigned
                    · simp only [hSig, Bool.false_eq_true, ite_false] at hEval
                      have hUnsig : _ := hFk
                      unfold checkFixedKind at hUnsig
                      simp only [hSig, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hUnsig
                      rcases hUnsig with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hModU⟩, _⟩, _⟩, _⟩, _⟩, _⟩
                      obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                      exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hModU hv0 hv1
                        (ν := ν) rfl rfl ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
                        (by simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnbR])
                    · simp [hSig] at hEval
                  | shiftLeft =>
                    dsimp only at hEval
                    cases hSig : fk.isSigned
                    · simp only [hSig, Bool.false_eq_true, ite_false, bind, Option.bind, pure] at hEval
                      have hUnsig : _ := hFk
                      unfold checkFixedKind at hUnsig
                      simp only [hSig, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hUnsig
                      rcases hUnsig with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hShlU⟩, _⟩, _⟩, _⟩, _⟩
                      cases hww : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? fk.bits fk.bits with
                      | none => simp [hww] at hEval
                      | some _ =>
                        rw [hww] at hEval; dsimp only at hEval
                        cases hsh : Scalar.checkNat? cfg.maxBytes (b % fk.bits) with
                        | none => simp [hsh] at hEval
                        | some sh =>
                          rw [hsh] at hEval; dsimp only at hEval
                          obtain ⟨rfl, hnbSh⟩ := checkNat?_eq hsh
                          cases hsft : Scalar.evalShiftLeftNat cfg.maxBytes cfg.env.maxShift? a (b % fk.bits) with
                          | none => simp [hsft] at hEval
                          | some shifted =>
                            rw [hsft] at hEval; dsimp only at hEval
                            obtain ⟨rfl, hshlOp⟩ := natArith_shl hsft
                            cases hfin : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? fk.bits (a <<< (b % fk.bits)) with
                            | none => simp [hfin] at hEval
                            | some r =>
                              rw [hfin] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                              obtain ⟨rfl, _, hmod⟩ := bvOfNatCore_ok hfin
                              rw [hPowMod] at hmod ⊢
                              have hmodW : NatArithOp.mod.eval cfg.maxBytes b fk.bits = some (b % fk.bits) := by
                                simp [NatArithOp.eval, hnbSh]
                              exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hShlU hv0 hv1
                                (ν := ν) rfl rfl ⟨⟨⟨1, rfl⟩, ⟨1, rfl⟩, trivial⟩, trivial⟩
                                (by simp [NatExpr.eval, bind, Option.bind, ν, hmodW, hshlOp, hmod])
                    · simp [hSig] at hEval
                  | shiftRight =>
                    dsimp only at hEval
                    cases hSig : fk.isSigned
                    · simp only [hSig, Bool.false_eq_true, ite_false, bind, Option.bind] at hEval
                      have hUnsig : _ := hFk
                      unfold checkFixedKind at hUnsig
                      simp only [hSig, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hUnsig
                      rcases hUnsig with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hShrU⟩, _⟩, _⟩, _⟩
                      cases hww : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? fk.bits fk.bits with
                      | none => simp [hww] at hEval
                      | some _ =>
                        rw [hww] at hEval; dsimp only at hEval
                        cases hsh : Scalar.checkNat? cfg.maxBytes (b % fk.bits) with
                        | none => simp [hsh] at hEval
                        | some sh =>
                          rw [hsh] at hEval; dsimp only at hEval
                          obtain ⟨rfl, hnbSh⟩ := checkNat?_eq hsh
                          obtain ⟨rfl, hnbR⟩ := checkWordVal_eq hEval
                          have hmodW : NatArithOp.mod.eval cfg.maxBytes b fk.bits = some (b % fk.bits) := by
                            simp [NatArithOp.eval, hnbSh]
                          have hshrOp : NatArithOp.shiftRight.eval cfg.maxBytes a (b % fk.bits) = some (a >>> (b % fk.bits)) := by
                            simp [NatArithOp.eval, hnbR]
                          exact valRep_of_wordSpec <| check2WordsToWord_sound hEx0 hBytes hR1020 hShrU hv0 hv1
                            (ν := ν) rfl rfl ⟨⟨1, rfl⟩, ⟨1, rfl⟩, trivial⟩
                            (by simp [NatExpr.eval, bind, Option.bind, ν, hmodW, hshrOp])
                    · simp [hSig] at hEval
                · simp only [hwk, Bool.false_eq_true, ite_false, Option.some.injEq] at hEval; subst hEval
                  exact ValRep.of_stuck htGoal
              | _ =>
                dsimp only at hEval; split at hEval <;>
                  (simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
        by_cases hb1 : sub = "add"
        · exact runFixedBin .add (by subst hb1; simpa using hEntry.symm) hb1
        · simp [hb1] at hEntry
          by_cases hb2 : sub = "sub"
          · exact runFixedBin .sub (by subst hb2; simpa using hEntry.symm) hb2
          · simp [hb2] at hEntry
            by_cases hb3 : sub = "mul"
            · exact runFixedBin .mul (by subst hb3; simpa using hEntry.symm) hb3
            · simp [hb3] at hEntry
              by_cases hb4 : sub = "land"
              · exact runFixedBin .land (by subst hb4; simpa using hEntry.symm) hb4
              · simp [hb4] at hEntry
                by_cases hb5 : sub = "lor"
                · exact runFixedBin .lor (by subst hb5; simpa using hEntry.symm) hb5
                · simp [hb5] at hEntry
                  by_cases hb6 : sub = "xor"
                  · exact runFixedBin .xor (by subst hb6; simpa using hEntry.symm) hb6
                  · simp [hb6] at hEntry
                    have runFixedCmp : ∀ (rel : CmpRel),
                        entry = ⟨.fixedCmp fk rel false, 2, [true, true], true⟩ →
                        check2WordsCmp cfg.env fk.toWordKind (fk.fn sub) [10, 20] rel true = true →
                        ValRep cfg k W v
                          (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (fk.fn sub) 0) argTerms)
                           else Spec.Term.appList (.const (fk.fn sub) 0) argTerms) := by
                      intro rel hEnt hCmpChk
                      subst hEnt
                      have hop : (ScalarEntry.mk (.fixedCmp fk rel false) 2 [true, true] true).opWithBool asBool =
                          .fixedCmp fk rel asBool := by cases asBool <;> rfl
                      rw [hop] at hEval
                      match argTerms, hArity with
                      | [tX, tY], _ =>
                        obtain ⟨v0, v1, rfl, hv0, hv1⟩ := unpack2Vals hRep
                        simp_scalar_eval hEval hNotLt
                        cases v0 with
                        | word wk1 a =>
                          cases v1 with
                          | word wk2 b =>
                            dsimp only at hEval
                            by_cases hcOk : (wk1 == fk.toWordKind && wk2 == fk.toWordKind &&
                                (!fk.isSigned || rel == .eq)) = true
                            · simp only [hcOk, ite_true] at hEval
                              have hc12 := (Bool.and_eq_true_iff.mp hcOk).1
                              have hwk1 : wk1 = fk.toWordKind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc12).1
                              have hwk2 : wk2 = fk.toWordKind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc12).2
                              subst hwk1 hwk2
                              obtain ⟨rfl, hLtOk⟩ := bvCmpCore_ok hEval
                              have hDS := check2WordsCmp_sound hEx0 hBytes hR1020 hCmpChk hv0 hv1 hLtOk
                              exact valRep_mkDecOrBool hDecEnv hDS
                            · simp only [hcOk, Bool.false_eq_true, ite_false] at hEval
                              split at hEval
                              · contradiction
                              · simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                          | _ =>
                            dsimp only at hEval; split at hEval <;>
                              (simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                    by_cases hde : sub = "decEq"
                    · exact runFixedCmp .eq (by subst hde; simpa using hEntry.symm) (by subst hde; exact hDecEq)
                    · simp [hde] at hEntry
                      cases hSig : fk.isSigned
                      · simp only [hSig, Bool.false_eq_true, ite_false] at hEntry
                        have hUnsig : _ := hFk
                        unfold checkFixedKind at hUnsig
                        simp only [hSig, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hUnsig
                        rcases hUnsig with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hOfNLT⟩, hToN⟩, _⟩, _⟩, _⟩, _⟩, hLtU⟩, hLeU⟩, hCasts⟩
                        by_cases hu1 : sub = "ofNatLT"
                        · subst hu1; simp at hEntry; subst hEntry
                          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                          subst hbF
                          match argTerms, hArity with
                          | [tN, tH], _ =>
                            obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
                            simp_scalar_eval hEval hNotLt
                            cases v0 with
                            | nat n =>
                              simp only [Option.some.injEq] at hEval; subst hEval
                              let σ : Nat → Spec.Term := fun | 0 => tN | 1 => tH | _ => .stuck
                              have hσ : ∀ j, Spec.Term.Closed (σ j) := by
                                intro j; dsimp [σ]; split <;> first | (apply hClosed; simp; done) | trivial
                              let ν : Nat → Nat := fun | 0 => n | _ => 0
                              exact valRep_of_wordSpec <| checkNatArgsToWord_sound (ν := ν) hσ hBytes hOfNLT hv0.2 (res := n) rfl
                            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                        · simp [hu1] at hEntry
                          by_cases hu2 : sub = "toNat"
                          · subst hu2; simp at hEntry; subst hEntry
                            have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                            subst hbF
                            match argTerms, hArity with
                            | [t0], _ =>
                              obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
                              simp_scalar_eval hEval hNotLt
                              cases v0 with
                              | word wk a =>
                                dsimp only at hEval
                                by_cases hwk : (wk == fk.toWordKind) = true
                                · simp only [hwk, ite_true, Option.some.injEq] at hEval; subst hEval
                                  have hwkEq : wk = fk.toWordKind := beq_iff_eq.mp hwk; subst hwkEq
                                  exact ValRep.of_nat htApp (check1WordToNat_sound hEx0 hBytes hR10 hToN hv0)
                                · simp only [hwk, Bool.false_eq_true, ite_false, Option.some.injEq] at hEval; subst hEval
                                  exact ValRep.of_stuck htGoal
                              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                          · simp [hu2] at hEntry
                            by_cases hu3 : sub = "div"
                            · exact runFixedBin .div (by subst hu3; simpa using hEntry.symm) hu3
                            · simp [hu3] at hEntry
                              by_cases hu4 : sub = "mod"
                              · exact runFixedBin .mod (by subst hu4; simpa using hEntry.symm) hu4
                              · simp [hu4] at hEntry
                                by_cases hu5 : sub = "shiftLeft"
                                · exact runFixedBin .shiftLeft (by subst hu5; simpa using hEntry.symm) hu5
                                · simp [hu5] at hEntry
                                  by_cases hu6 : sub = "shiftRight"
                                  · exact runFixedBin .shiftRight (by subst hu6; simpa using hEntry.symm) hu6
                                  · simp [hu6] at hEntry
                                    by_cases hu7 : sub = "decLt"
                                    · exact runFixedCmp .lt (by subst hu7; simpa using hEntry.symm) (by subst hu7; exact hLtU)
                                    · simp [hu7] at hEntry
                                      by_cases hu8 : sub = "decLe"
                                      · exact runFixedCmp .le (by subst hu8; simpa using hEntry.symm) (by subst hu8; exact hLeU)
                                      · simp [hu8] at hEntry
                                        cases hDst : unsignedDestOfSub? sub with
                                        | none => simp [hDst] at hEntry
                                        | some dst =>
                                          rw [hDst] at hEntry
                                          by_cases hSame : (dst == fk) = true
                                          · have hSameEq : dst = fk := beq_iff_eq.mp hSame
                                            simp [hSameEq] at hEntry
                                          · have hSameNe : dst ≠ fk := fun h => hSame (beq_iff_eq.mpr h)
                                            simp only [hSameNe, ite_false, Option.some.injEq] at hEntry
                                            subst hEntry
                                            have hbF : asBool = false := by
                                              cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                                            subst hbF
                                            obtain ⟨hDstMem, hDstUnsig, hDstMeth⟩ := unsignedDestOfSub?_ok hDst
                                            have hCastChk := (List.all_eq_true.mp hCasts) dst hDstMem
                                            simp only [hSame, Bool.false_eq_true, ite_false] at hCastChk
                                            have hFnCast : fk.castFnName dst = fk.fn sub := by
                                              simp [FixedKind.castFnName, hDstMeth]
                                            rw [hFnCast] at hCastChk
                                            match argTerms, hArity with
                                            | [t0], _ =>
                                              obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
                                              simp_scalar_eval hEval hNotLt
                                              cases v0 with
                                              | word wk a =>
                                                dsimp only at hEval
                                                by_cases hwk : (wk == fk.toWordKind) = true
                                                · simp only [hwk, ite_true] at hEval
                                                  have hwkEq : wk = fk.toWordKind := beq_iff_eq.mp hwk; subst hwkEq
                                                  unfold Scalar.evalFixedCast at hEval
                                                  have hGuardF : (!Scalar.natOk cfg.maxBytes a || fk.isSigned || dst.isSigned || fk == dst) =
                                                      !Scalar.natOk cfg.maxBytes a := by
                                                    have hfkNe : (fk == dst) = false := by
                                                      cases hfd : fk == dst
                                                      · rfl
                                                      · have := (beq_iff_eq.mp hfd).symm
                                                        simp [this] at hSame
                                                    simp [hSig, hDstUnsig, hfkNe]
                                                  rw [hGuardF] at hEval
                                                  split at hEval; · contradiction
                                                  by_cases hleBits : fk.bits ≤ dst.bits
                                                  · simp only [hleBits, ite_true, bind, Option.bind] at hEval hCastChk
                                                    cases hp : Scalar.evalPowNat cfg.maxBytes cfg.env.maxExponent? 2 dst.bits with
                                                    | none => simp [hp] at hEval
                                                    | some _ =>
                                                      rw [hp] at hEval; dsimp only at hEval
                                                      obtain ⟨rfl, _⟩ := checkWordVal_eq hEval
                                                      let ν : Nat → Nat := fun | 3 => a | _ => 0
                                                      exact valRep_of_wordSpec <| check1WordToWord_sound hEx0 hBytes hR10 hCastChk hv0
                                                        (ν := ν) rfl ⟨1, rfl⟩ (res := a) rfl
                                                  · simp only [hleBits, ite_false, bind, Option.bind, pure] at hEval hCastChk
                                                    cases hc : Scalar.bvOfNatCore cfg.maxBytes cfg.env.maxExponent? dst.bits a with
                                                    | none => simp [hc] at hEval
                                                    | some r =>
                                                      rw [hc] at hEval; simp only [Option.some.injEq] at hEval; subst hEval
                                                      obtain ⟨rfl, _, hmod⟩ := bvOfNatCore_ok hc
                                                      rw [dst.pow2_bits_eq_modulus] at hmod ⊢
                                                      let ν : Nat → Nat := fun | 3 => a | _ => 0
                                                      exact valRep_of_wordSpec <| check1WordToWord_sound hEx0 hBytes hR10 hCastChk hv0
                                                        (ν := ν) rfl ⟨⟨1, rfl⟩, trivial⟩
                                                        (by simp [NatExpr.eval, bind, Option.bind, ν, hmod])
                                                · simp only [hwk, Bool.false_eq_true, ite_false, Option.some.injEq] at hEval; subst hEval
                                                  exact ValRep.of_stuck htGoal
                                              | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                      · simp only [hSig, ite_true] at hEntry
                        have hSigChk : _ := hFk
                        unfold checkFixedKind at hSigChk
                        simp only [hSig, ite_true] at hSigChk
                        have hOfBv := (Bool.and_eq_true_iff.mp hSigChk).2
                        by_cases hsBv : sub = "ofBitVec"
                        · subst hsBv; simp at hEntry; subst hEntry
                          have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
                          subst hbF
                          match argTerms, hArity with
                          | [t0], _ =>
                            obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
                            simp_scalar_eval hEval hNotLt
                            cases v0 with
                            | word wk a =>
                              cases wk <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                              simp only [Option.some.injEq] at hEval; subst hEval
                              let ν : Nat → Nat := fun | 3 => a | _ => 0
                              exact valRep_of_wordSpec <| check1WordToWord_sound hEx0 hBytes hR10 hOfBv hv0 (ν := ν) rfl ⟨1, rfl⟩ (res := a) rfl
                            | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                        · simp [hsBv] at hEntry

theorem evalScalarEntry_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {fnName : Name} {entry : ScalarEntry} {asBool : Bool}
    {vals : Array Value} {argTerms : List Spec.Term} {v : Value}
    (hScalarEnv : checkScalarEnv cfg.env = true)
    (hEntry : scalarEntry? fnName = some entry)
    (hBoolOk : asBool = true → entry.decidable = true)
    (hArity : argTerms.length = entry.arity)
    (hClosed : ∀ x ∈ argTerms, Spec.Term.Closed x)
    (hRep : EnvRep cfg k W vals (filterByMask entry.keepMask argTerms))
    (hEval : Scalar.evalScalarOp cfg.maxBytes cfg.env.maxExponent? cfg.env.maxShift?
      (entry.opWithBool asBool) vals = some v) :
    ValRep cfg k W v
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const fnName 0) argTerms)
       else Spec.Term.appList (.const fnName 0) argTerms) := by
  have hBytes : 512 ≤ cfg.maxBytes := by
    by_cases hlt : cfg.maxBytes < Scalar.minScalarBytes
    · simp [Scalar.evalScalarOp, hlt] at hEval
    · unfold Scalar.minScalarBytes at hlt; omega
  have hNotLt : ¬ (cfg.maxBytes < Scalar.minScalarBytes) := by
    unfold Scalar.minScalarBytes; omega
  have htApp : Spec.Term.Closed (Spec.Term.appList (.const fnName 0) argTerms) :=
    Spec.Term.Closed.appList trivial hClosed
  have htGoal : Spec.Term.Closed
      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const fnName 0) argTerms)
       else Spec.Term.appList (.const fnName 0) argTerms) := by
    cases asBool <;> exact htApp
  unfold checkScalarEnv at hScalarEnv
  simp only [Bool.and_eq_true] at hScalarEnv
  rcases hScalarEnv with ⟨⟨⟨⟨⟨hDecEnv, hLog2⟩, hInt⟩, hFin⟩, hBv⟩, hFixed⟩
  cases fnName with
  | anonymous | num _ _ => simp [scalarEntry?] at hEntry
  | str pfx sub =>
    unfold scalarEntry? at hEntry
    by_cases hp1 : pfx = `Nat
    · subst hp1; simp at hEntry
      by_cases hs : sub = "log2"
      · subst hs; simp at hEntry; subst hEntry
        have hbF : asBool = false := by cases asBool with | false => rfl | true => nomatch hBoolOk rfl
        subst hbF
        match argTerms, hArity with
        | [t0], _ =>
          obtain ⟨v0, rfl, hv0⟩ := unpack1Val hRep
          simp_scalar_eval hEval hNotLt
          cases v0 with
          | nat n =>
            dsimp only at hEval
            split at hEval <;> try contradiction
            next hnbN =>
            obtain ⟨rfl, _⟩ := checkNatVal_eq hEval
            exact ValRep.of_nat htApp (evalNatLog2_sound hBytes hLog2 hv0.1 hv0.2
              (by simpa [Scalar.natOk, decide_eq_true_eq] using hnbN))
          | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
      · simp [hs] at hEntry
    · simp [hp1] at hEntry
      by_cases hp2 : pfx = `Int
      · subst hp2; simp at hEntry
        exact evalIntSubEntry_sound hBytes hDecEnv hInt hEntry hBoolOk hArity hClosed hRep hEval
      · simp [hp2] at hEntry
        by_cases hp3 : pfx = `Fin
        · subst hp3; simp at hEntry
          exact evalFinSubEntry_sound hBytes hDecEnv hFin hEntry hBoolOk hArity hClosed hRep hEval
        · simp [hp3] at hEntry
          by_cases hp4 : pfx = `BitVec
          · subst hp4; simp at hEntry
            exact evalBvSubEntry_sound hBytes hDecEnv hBv hEntry hBoolOk hArity hClosed hRep hEval
          · simp [hp4] at hEntry
            by_cases hp5 : pfx = .anonymous
            · subst hp5; simp at hEntry
              by_cases ha1 : sub = "instDecidableEqFin"
              · subst ha1; simp at hEntry; subst hEntry
                have hop : (ScalarEntry.mk (.finCmp .eq false) 3 [false, true, true] true).opWithBool asBool =
                    .finCmp .eq asBool := by cases asBool <;> rfl
                rw [hop] at hEval
                have hFinEq : check2WordsCmp cfg.env .fin ``instDecidableEqFin [0, 10, 20] .eq true = true := by
                  unfold checkFinOps at hFin; simp only [Bool.and_eq_true] at hFin
                  exact hFin.1.1.2
                match argTerms, hArity with
                | [tN, tX, tY], _ =>
                  obtain ⟨v1, v2, rfl, hv1, hv2⟩ := unpack2Vals hRep
                  simp_scalar_eval hEval hNotLt
                  cases v1 with
                  | word wk1 a =>
                    cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                    cases v2 with
                    | word wk2 b =>
                      cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                      dsimp only at hEval
                      split at hEval <;> try contradiction
                      simp only [Option.some.injEq] at hEval; subst hEval
                      let ex : Nat → Spec.Term := fun | 0 => tN | _ => .stuck
                      have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                        intro j; dsimp [ex]; split <;> first | (apply hClosed; simp; done) | trivial
                      have hDS := check2WordsCmp_sound hEx hBytes
                        (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                        hFinEq hv1 hv2 (fun hc => nomatch hc)
                      exact valRep_mkDecOrBool hDecEnv (by simpa [ex, evalCmpRel] using hDS)
                    | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                  | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
              · simp [ha1] at hEntry
                have runAnonBvCmp : ∀ (rel : CmpRel),
                    entry = ⟨.bvCmp rel false, 3, [true, true, true], true⟩ →
                    check2WordsCmp cfg.env .bitvec (.str .anonymous sub) [0, 10, 20] rel true = true →
                    ValRep cfg k W v
                      (if asBool then .proj ``Decidable 0 (Spec.Term.appList (.const (.str .anonymous sub) 0) argTerms)
                       else Spec.Term.appList (.const (.str .anonymous sub) 0) argTerms) := by
                  intro rel hEnt hCmpChk
                  subst hEnt
                  have hop : (ScalarEntry.mk (.bvCmp rel false) 3 [true, true, true] true).opWithBool asBool =
                      .bvCmp rel asBool := by cases asBool <;> rfl
                  rw [hop] at hEval
                  match argTerms, hArity with
                  | [tW, tX, tY], _ =>
                    obtain ⟨v0, v1, v2, rfl, hv0, hv1, hv2⟩ := unpack3Vals hRep
                    simp_scalar_eval hEval hNotLt
                    cases v0 with
                    | nat w =>
                      cases v1 with
                      | word wk1 a =>
                        cases wk1 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                        cases v2 with
                        | word wk2 b =>
                          cases wk2 <;> try (dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal)
                          obtain ⟨rfl, hLtOk⟩ := bvCmpCore_ok hEval
                          let ex : Nat → Spec.Term := fun | 0 => tW | _ => .stuck
                          have hEx : ∀ j, Spec.Term.Closed (ex j) := by
                            intro j; dsimp [ex]; split <;> first | exact hv0.1 | trivial
                          have hDS := check2WordsCmp_sound hEx hBytes
                            (by intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> omega)
                            hCmpChk hv1 hv2 hLtOk
                          exact valRep_mkDecOrBool hDecEnv (by simpa [ex] using hDS)
                        | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                      | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                    | _ => dsimp only at hEval; simp only [Option.some.injEq] at hEval; subst hEval; exact ValRep.of_stuck htGoal
                have hBvLtLe : check2WordsCmp cfg.env .bitvec ``instDecidableLtBitVec [0, 10, 20] .lt true = true ∧
                    check2WordsCmp cfg.env .bitvec ``instDecidableLeBitVec [0, 10, 20] .le true = true := by
                  unfold checkBitVecOps at hBv; simp only [Bool.and_eq_true] at hBv
                  exact ⟨hBv.1.1.1.2, hBv.1.1.2⟩
                by_cases ha2 : sub = "instDecidableLtBitVec"
                · exact runAnonBvCmp .lt (by subst ha2; simpa using hEntry.symm) (by subst ha2; exact hBvLtLe.1)
                · simp [ha2] at hEntry
                  by_cases ha3 : sub = "instDecidableLeBitVec"
                  · exact runAnonBvCmp .le (by subst ha3; simpa using hEntry.symm) (by subst ha3; exact hBvLtLe.2)
                  · simp [ha3] at hEntry
            · simp [hp5] at hEntry
              cases hFkPfx : fixedKindOfPrefix? pfx with
              | none => simp [hFkPfx] at hEntry
              | some fk =>
                rw [hFkPfx] at hEntry
                have hPfxEq := fixedKindOfPrefix?_typePrefix hFkPfx
                rw [← hPfxEq]
                exact evalFixedSubEntry_sound hBytes hDecEnv hFixed hEntry hBoolOk hArity hClosed hRep hEval

end

end Lean.Kernel.VM
