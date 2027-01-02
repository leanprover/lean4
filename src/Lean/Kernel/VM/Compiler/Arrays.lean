/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Arrays
public import Lean.Kernel.VM.Compiler.Scalar
import Init.ByCases
import Init.Data.Array.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop
import Init.Omega

/-!
# Environment validation, lowering, constant folding, and `CodeValid` proofs for arrays and literals

Validates standard `Init` definitions for `List`, `Array`, `Vector`, and `ByteArray` once per
`Environment` via `Symbolic` (cached in `Cache.stdArray`), defines `Cache.Valid` and `CacheState`,
and proves `CodeValid` for `ArrayOp` entries, `ByteArray` / `String` literals, iterative syntactic
`List` / `Array` / `Vector` literal lowering, and compile-time constant folding.
-/

namespace Lean.Kernel.VM

open Symbolic

@[expose] public section

/-! ## 1. Symbolic weak-head stepping with assumptions (`symStepOne` / `symStepLoop`) -/

namespace Symbolic.Pattern

def holesBelow (bound : Nat) : Pattern → Bool
  | .hole i => i < bound
  | .app f x | .letE f x | .pi _ f x => holesBelow bound f && holesBelow bound x
  | .lam b | .proj _ _ b => holesBelow bound b
  | _ => true

theorem fill_eq_of_holesBelow {bound : Nat} {p : Pattern} {σ₁ σ₂ : Nat → Spec.Term}
    (hb : p.holesBelow bound = true) (hEq : ∀ i, i < bound → σ₁ i = σ₂ i) :
    p.fill σ₁ = p.fill σ₂ := by
  induction p with
  | hole i =>
    simp only [holesBelow, decide_eq_true_eq] at hb
    exact hEq i hb
  | app f x ihf ihx =>
    simp only [holesBelow, Bool.and_eq_true] at hb
    simp [Pattern.fill, ihf hb.1, ihx hb.2]
  | lam b ih =>
    simp only [holesBelow] at hb
    simp [Pattern.fill, ih hb]
  | letE v b ihv ihb =>
    simp only [holesBelow, Bool.and_eq_true] at hb
    simp [Pattern.fill, ihv hb.1, ihb hb.2]
  | pi d a b iha ihb =>
    simp only [holesBelow, Bool.and_eq_true] at hb
    simp [Pattern.fill, iha hb.1, ihb hb.2]
  | proj s idx e ih =>
    simp only [holesBelow] at hb
    simp [Pattern.fill, ih hb]
  | _ => rfl

def substHoles (m : List (Nat × Pattern)) : Pattern → Pattern
  | .hole i =>
    match m.lookup i with
    | some q => q
    | none => .hole i
  | .app f x => .app (substHoles m f) (substHoles m x)
  | .lam b => .lam (substHoles m b)
  | .letE v b => .letE (substHoles m v) (substHoles m b)
  | .pi d a b => .pi d (substHoles m a) (substHoles m b)
  | .proj s idx e => .proj s idx (substHoles m e)
  | other => other

theorem fill_substHoles (m : List (Nat × Pattern)) (σ : Nat → Spec.Term) (p : Pattern) :
    (p.substHoles m).fill σ =
      p.fill (fun i => match m.lookup i with | some q => q.fill σ | none => σ i) := by
  induction p with
  | hole i =>
    simp only [substHoles, Pattern.fill]
    cases m.lookup i <;> rfl
  | app f x ihf ihx => simp [substHoles, Pattern.fill, ihf, ihx]
  | lam b ih => simp [substHoles, Pattern.fill, ih]
  | letE v b ihv ihb => simp [substHoles, Pattern.fill, ihv, ihb]
  | pi d a b iha ihb => simp [substHoles, Pattern.fill, iha, ihb]
  | proj s idx e ih => simp [substHoles, Pattern.fill, ih]
  | _ => rfl

end Symbolic.Pattern

def symStepOne (env : Decls) (minBytes : Nat) (assump : List Assumption)
    (stop : List Name) (whnfFuel : Nat) (p : Pattern) (args : List Pattern) : Option Pattern :=
  match p with
  | .app f x => symStepOne env minBytes assump stop whnfFuel f (x :: args)
  | .lam body =>
    match args with
    | [] => none
    | x :: rest =>
      if x.closedAt 0 && body.withinSize 2048 then
        some (Pattern.appList (body.subst x 0) rest)
      else none
  | .letE x body =>
    if x.closedAt 0 && body.withinSize 2048 then
      some (Pattern.appList (body.subst x 0) args)
    else none
  | .proj s idx e =>
    match symWhnf env minBytes assump whnfFuel e [] with
    | some (.ctor cname fs) =>
      match env.find? cname with
      | some (.ctorInfo ci) =>
        if ci.induct == s then
          match fs[idx]? with
          | some fld => some (Pattern.appList fld args)
          | none => none
        else none
      | _ => none
    | _ =>
      match symStepOne env minBytes assump stop whnfFuel e [] with
      | some e' => some (Pattern.appList (.proj s idx e') args)
      | none => none
  | .const name ulen =>
    if stop.contains name then none
    else if name == ``Eq.rec && ulen == 2 && Spec.hasEqRec env then
      match args with
      | ty :: _ :: _ :: refl :: _ :: pf :: extra =>
        if pf.isAppOfArity ``Eq.refl 2 || ty.isProp env 0 then
          some (Pattern.appList refl extra)
        else none
      | _ => none
    else if isPrimitiveConst name ulen == false then
      match env.find? name with
      | some info =>
        if info.levelParams.length == ulen then
          match info with
          | .defnInfo d =>
            if d.safety == .safe && exprSize d.value ≤ 512 then
              some (Pattern.appList (Pattern.ofTerm (Spec.term d.value)) args)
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
                            some (Pattern.appList (Pattern.ofTerm (Spec.term rule.rhs)) nextArgs)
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

theorem symStepOne_sound {env : Decls} {minBytes maxBytes : Nat}
    {σ : Nat → Spec.Term} {assump : List Assumption} {stop : List Name} {whnfFuel : Nat}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hBytes : minBytes ≤ maxBytes) :
    ∀ {p : Pattern} {args : List Pattern} {p' : Pattern},
      p.closedAt 0 = true →
      (∀ q ∈ args, q.closedAt 0 = true) →
      symStepOne env minBytes assump stop whnfFuel p args = some p' →
      p'.closedAt 0 = true ∧
        ReducesTo env maxBytes ((Pattern.appList p args).fill σ) (p'.fill σ) := by
  intro p
  induction p with
  | app f x ihf _ =>
    intro args p' hp hargs hStep
    simp only [Pattern.closedAt, Bool.and_eq_true] at hp
    exact ihf hp.1 (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | htl
      · exact hp.2
      · exact hargs q htl) hStep
  | lam body _ =>
    intro args p' hp hargs hStep
    cases args with
    | nil => simp [symStepOne] at hStep
    | cons x rest =>
      simp only [symStepOne] at hStep
      split at hStep <;> simp at hStep
      next hcond =>
        subst hStep
        have hx0 : x.closedAt 0 = true := (Bool.and_eq_true_iff.mp hcond).1
        have hrest0 : ∀ q ∈ rest, q.closedAt 0 = true :=
          fun q hq => hargs q (List.mem_cons_of_mem x hq)
        refine ⟨Pattern.closedAt_appList (Pattern.closedAt_subst hp hx0) hrest0, ?_⟩
        rw [Pattern.fill_appList, Pattern.fill_appList]
        dsimp only [List.map, Pattern.fill]
        rw [Pattern.fill_subst hσ]
        exact (ReducesTo.beta (Pattern.fill_closedAt hσ hp)
          (Pattern.fill_closedAt hσ hx0)).appList (list_closed_map_fill hσ hrest0)
  | letE x body _ _ =>
    intro args p' hp hargs hStep
    simp only [Pattern.closedAt, Bool.and_eq_true] at hp
    simp only [symStepOne] at hStep
    split at hStep <;> simp at hStep
    next =>
      subst hStep
      refine ⟨Pattern.closedAt_appList (Pattern.closedAt_subst hp.2 hp.1) hargs, ?_⟩
      rw [Pattern.fill_appList, Pattern.fill_appList, Pattern.fill_subst hσ]
      exact (ReducesTo.letE (Pattern.fill_closedAt hσ hp.1)
        (Pattern.fill_closedAt hσ hp.2)).appList (list_closed_map_fill hσ hargs)
  | proj s idx e ihe =>
    intro args p' hp hargs hStep
    unfold symStepOne at hStep
    have hInner :
        (match symStepOne env minBytes assump stop whnfFuel e [] with
         | some e' => some (Pattern.appList (.proj s idx e') args)
         | none => none) = some p' →
        p'.closedAt 0 = true ∧
          ReducesTo env maxBytes ((Pattern.appList (.proj s idx e) args).fill σ) (p'.fill σ) := by
      intro hIn
      cases hs1 : symStepOne env minBytes assump stop whnfFuel e [] with
      | none => simp [hs1] at hIn
      | some e' =>
        simp only [hs1, Option.some.injEq] at hIn
        subst hIn
        obtain ⟨he'0, hRedE⟩ := ihe hp (fun _ h => by simp at h) hs1
        refine ⟨Pattern.closedAt_appList he'0 hargs, ?_⟩
        rw [Pattern.fill_appList, Pattern.fill_appList]
        exact (ReducesTo.proj s idx hRedE).appList (list_closed_map_fill hσ hargs)
    cases hw : symWhnf env minBytes assump whnfFuel e [] with
    | none => rw [hw] at hStep; exact hInner hStep
    | some sve =>
      rw [hw] at hStep
      cases sve with
      | ctor cname fs =>
        dsimp only at hStep
        cases hc : env.find? cname with
        | none => simp [hc] at hStep
        | some cinfo =>
          rw [hc] at hStep
          cases cinfo with
          | ctorInfo ci =>
            dsimp only at hStep
            split at hStep <;> try contradiction
            next hind =>
              cases hfi : fs[idx]? with
              | none => simp [hfi] at hStep
              | some fld =>
                simp only [hfi, Option.some.injEq] at hStep
                subst hStep
                have heH := symWhnf_sound (p := e) (args := []) hσ hAssump hBytes hp
                  (fun _ h => by simp at h) hw
                have hfld0 : fld.closedAt 0 = true := heH.1 fld (List.mem_of_getElem? hfi)
                refine ⟨Pattern.closedAt_appList hfld0 hargs, ?_⟩
                rw [Pattern.fill_appList, Pattern.fill_appList]
                have hmap : (fs.map (Pattern.fill σ))[idx]? = some (fld.fill σ) := by
                  simp [List.getElem?_map, hfi]
                exact (reducesTo_proj_eval heH.2 hc (beq_iff_eq.mp hind) hmap
                  (Pattern.fill_closedAt hσ hfld0)
                  (Pattern.fill_closedAt hσ hp)).appList (list_closed_map_fill hσ hargs)
          | _ => simp at hStep
      | _ => exact hInner hStep
  | const name ulen =>
    intro args p' _ hargs hStep
    unfold symStepOne at hStep
    by_cases hStop : stop.contains name = true
    · simp only [hStop, ite_true] at hStep; contradiction
    · simp only [hStop, Bool.false_eq_true, ite_false] at hStep
      by_cases hEqRec : (name == ``Eq.rec && ulen == 2 && Spec.hasEqRec env) = true
      · simp only [hEqRec, ite_true] at hStep
        have he12 := (Bool.and_eq_true_iff.mp hEqRec).1
        have hHas := (Bool.and_eq_true_iff.mp hEqRec).2
        have hnm : name = ``Eq.rec := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he12).1
        have hul : ulen = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he12).2
        subst hnm hul
        match args with
        | ty :: x :: m :: refl :: y :: pf :: extra =>
          dsimp only at hStep
          split at hStep <;> simp at hStep
          next hskip =>
            subst hStep
            have hrefl0 : refl.closedAt 0 = true := hargs refl (by simp)
            have hex0 : ∀ q ∈ extra, q.closedAt 0 = true := fun q hq => hargs q (by simp [hq])
            refine ⟨Pattern.closedAt_appList hrefl0 hex0, ?_⟩
            have hskipSpec : ((pf.fill σ).isAppOfArity ``Eq.refl 2 ||
                (ty.fill σ).isProp env 0) = true := by
              rcases Bool.or_eq_true_iff.mp hskip with h1 | h2
              · simp [Pattern.isAppOfArity_fill σ h1]
              · simp [Pattern.isProp_fill env σ h2]
            rw [Pattern.fill_appList, Pattern.fill_appList]
            exact ValRep.reducesTo_eqRec_skip hHas hskipSpec (list_closed_map_fill hσ hargs)
        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => simp at hStep
      · simp only [hEqRec, Bool.false_eq_true, ite_false] at hStep
        by_cases hNotPrim : (isPrimitiveConst name ulen == false) = true
        · simp only [hNotPrim, ite_true] at hStep
          have hnp := not_primitive? (env := env) (maxBytes := maxBytes) (by simpa using hNotPrim)
          cases hf : env.find? name with
          | none => simp [hf] at hStep
          | some info =>
            rw [hf] at hStep; dsimp only at hStep
            split at hStep <;> try contradiction
            next hlvlB =>
              have hlvl : info.levelParams.length = ulen := beq_iff_eq.mp hlvlB
              cases hinfo : info with
              | defnInfo d =>
                rw [hinfo] at hStep; dsimp only at hStep
                split at hStep <;> simp at hStep
                next hds =>
                  subst hStep
                  have hsafe : (d.safety == .safe) = true := (Bool.and_eq_true_iff.mp hds).1
                  have hd0 := Pattern.ofTerm_closedAt (Spec.Term.closed_term d.value)
                  refine ⟨Pattern.closedAt_appList hd0 hargs, ?_⟩
                  rw [Pattern.fill_appList, Pattern.fill_appList, Pattern.fill_ofTerm]
                  exact (ValRep.reducesTo_defn (hinfo ▸ hf) hnp (hinfo ▸ hlvl) hsafe).appList
                    (list_closed_map_fill hσ hargs)
              | recInfo r =>
                rw [hinfo] at hStep; dsimp only at hStep
                split at hStep <;> try contradiction
                next hge =>
                  cases hind : env.find? r.getMajorInduct with
                  | none => simp [hind] at hStep
                  | some iinfo =>
                    rw [hind] at hStep
                    cases iinfo with
                    | inductInfo ind =>
                      dsimp only at hStep
                      cases hsort : ind.type.getForallBody with
                      | sort u =>
                        rw [hsort] at hStep; dsimp only at hStep
                        split at hStep <;> try contradiction
                        next hcr =>
                          have hcan := (Bool.and_eq_true_iff.mp hcr).1
                          have hfirst : r.getFirstIndexIdx ≤ r.getMajorIdx + 1 := by
                            have := (Bool.and_eq_true_iff.mp hcr).2
                            simpa [decide_eq_true_eq] using this
                          cases hmaj : symWhnf env minBytes assump whnfFuel
                              (args[r.getMajorIdx]'(by omega)) [] with
                          | none => simp [hmaj] at hStep
                          | some vmaj =>
                            rw [hmaj] at hStep; dsimp only at hStep
                            cases hunpEq : symUnpack? vmaj with
                            | none => simp [hunpEq] at hStep
                            | some cf =>
                              rcases cf with ⟨cname, fields⟩
                              rw [hunpEq] at hStep; dsimp only at hStep
                              cases hrule : r.rules.find? (·.ctor == cname) with
                              | none => simp [hrule] at hStep
                              | some rule =>
                                rw [hrule] at hStep; dsimp only at hStep
                                split at hStep <;> try contradiction
                                next hrf =>
                                  injection hStep with hStep
                                  subst hStep
                                  have hnf : rule.nfields = fields.length :=
                                    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hrf).1
                                  have hvmaj := symWhnf_sound (args := []) hσ hAssump hBytes
                                    (hargs _ (List.getElem_mem _)) (fun _ hq => by simp at hq) hmaj
                                  obtain ⟨hflds0, specVal, hevalMaj, hunpack⟩ :=
                                    symUnpack?_sound ind hvmaj hunpEq
                                  let recArgs := args.take (r.getMajorIdx + 1)
                                  let extraArgs := args.drop (r.getMajorIdx + 1)
                                  let nextArgs := args.take r.getFirstIndexIdx ++ fields ++ extraArgs
                                  have hnext0 : ∀ q ∈ nextArgs, q.closedAt 0 = true := by
                                    intro q hq
                                    rcases List.mem_append.mp hq with h12 | h3
                                    · rcases List.mem_append.mp h12 with h1 | h2
                                      · exact hargs q (list_mem_of_mem_take h1)
                                      · exact hflds0 q h2
                                    · exact hargs q (list_mem_of_mem_drop h3)
                                  have hrhs0 := Pattern.ofTerm_closedAt (Spec.Term.closed_term rule.rhs)
                                  refine ⟨Pattern.closedAt_appList hrhs0 hnext0, ?_⟩
                                  have hsplit : args = recArgs ++ extraArgs :=
                                    (list_take_append_drop (r.getMajorIdx + 1) args).symm
                                  have htake_eq : recArgs.take r.getFirstIndexIdx =
                                      args.take r.getFirstIndexIdx :=
                                    list_take_take_le hfirst args
                                  have hrecLen : (recArgs.map (Pattern.fill σ)).length =
                                      r.getMajorIdx + 1 := by
                                    simp [recArgs, Nat.min_eq_left hge]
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
                                  rw [Pattern.fill_appList, Pattern.fill_appList, Pattern.fill_ofTerm]
                                  simp only [List.map_append]
                                  rw [← htake_eq, list_map_take]
                                  conv => lhs; rw [hsplit]; simp only [List.map_append]
                                  simpa [Pattern.fill, List.append_assoc, extraArgs] using hRed
                      | _ => simp [hsort] at hStep
                    | _ => simp at hStep
              | _ => rw [hinfo] at hStep; simp at hStep
        · simp [hNotPrim] at hStep
  | _ => intro _ _ _ _ hStep; simp [symStepOne] at hStep

def symStepLoop (env : Decls) (minBytes : Nat) (assump : List Assumption)
    (stop : List Name) (whnfFuel : Nat) : Nat → Pattern → Pattern
  | 0, p => p
  | fuel + 1, p =>
    match symStepOne env minBytes assump stop whnfFuel p [] with
    | some p' => symStepLoop env minBytes assump stop whnfFuel fuel p'
    | none => p

theorem symStepLoop_sound {env : Decls} {minBytes maxBytes : Nat}
    {σ : Nat → Spec.Term} {assump : List Assumption} {stop : List Name} {whnfFuel : Nat}
    (hσ : ∀ i, Spec.Term.Closed (σ i))
    (hAssump : AssumptionsHold env maxBytes σ assump)
    (hBytes : minBytes ≤ maxBytes) :
    ∀ (fuel : Nat) {p : Pattern},
      p.closedAt 0 = true →
      (symStepLoop env minBytes assump stop whnfFuel fuel p).closedAt 0 = true ∧
        ReducesTo env maxBytes (p.fill σ)
          ((symStepLoop env minBytes assump stop whnfFuel fuel p).fill σ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hp
    exact ⟨hp, ReducesTo.refl (Pattern.fill_closedAt hσ hp)⟩
  | succ fuel ih =>
    intro p hp
    unfold symStepLoop
    cases hs : symStepOne env minBytes assump stop whnfFuel p [] with
    | none => exact ⟨hp, ReducesTo.refl (Pattern.fill_closedAt hσ hp)⟩
    | some p' =>
      obtain ⟨hp'0, hRed1⟩ := symStepOne_sound hσ hAssump hBytes hp (fun _ h => by simp at h) hs
      obtain ⟨hOut0, hRed2⟩ := ih hp'0
      exact ⟨hOut0, hRed1.trans hRed2⟩

@[inline] def arrSymStep (env : Decls) (assump : List Assumption) (stop : List Name)
    (p : Pattern) : Pattern :=
  symStepLoop env 512 assump stop 128 128 p

/-! ## 2. Environment validation (`checkArrayEnv`) -/

def checkCtorInfo (env : Decls) (cname induct : Name)
    (ulen cidx numParams numFields : Nat) : Bool :=
  isPrimitiveConst cname ulen == false &&
  match env.find? cname with
  | some info =>
    info.levelParams.length == ulen &&
    match info with
    | .ctorInfo ci =>
      ci.induct == induct && ci.cidx == cidx &&
      ci.numParams == numParams && ci.numFields == numFields
    | _ => false
  | none => false

theorem checkCtorInfo_evalTo {env : Decls} {maxBytes : Nat}
    {cname induct : Name} {ulen cidx numParams numFields : Nat}
    {paramTerms fieldTerms : List Spec.Term}
    (hChk : checkCtorInfo env cname induct ulen cidx numParams numFields = true)
    (hPLen : paramTerms.length = numParams)
    (hFLen : fieldTerms.length = numFields) :
    EvalTo env maxBytes
      (Spec.Term.appList (.const cname ulen) (paramTerms ++ fieldTerms))
      (.ctor cname fieldTerms) := by
  unfold checkCtorInfo at hChk
  obtain ⟨hnpB, hrest⟩ := Bool.and_eq_true_iff.mp hChk
  have hnp := not_primitive? (env := env) (maxBytes := maxBytes) (by simpa using hnpB)
  cases hf : env.find? cname with
  | none => simp [hf] at hrest
  | some info =>
    rw [hf] at hrest
    obtain ⟨hlvlB, hci⟩ := Bool.and_eq_true_iff.mp hrest
    have hlvl : info.levelParams.length = ulen := beq_iff_eq.mp hlvlB
    cases hinfo : info with
    | ctorInfo ci =>
      rw [hinfo] at hci
      simp only [Bool.and_eq_true, beq_iff_eq] at hci
      rcases hci with ⟨⟨⟨_, _⟩, hNP⟩, hNF⟩
      refine ⟨1 + (paramTerms ++ fieldTerms).length, ?_⟩
      rw [ValRep.eval_appList, List.append_nil]
      have hdrop : (paramTerms ++ fieldTerms).drop numParams = fieldTerms := by
        rw [← hPLen]; exact List.drop_left
      simp [Spec.eval, Spec.step, Spec.constant, hnp 0, hinfo ▸ hf, hinfo ▸ hlvl,
        hNP, hNF, hPLen, hFLen, hdrop, guard, pure, bind, Option.bind]
    | _ => rw [hinfo] at hci; simp at hci

def checkArrayCtors (env : Decls) : Bool :=
  checkCtorInfo env ``List.nil ``List 1 0 1 0 &&
  checkCtorInfo env ``List.cons ``List 1 1 1 2 &&
  checkCtorInfo env ``Array.mk ``Array 1 0 1 1 &&
  checkCtorInfo env ``Vector.mk ``Vector 1 0 2 2 &&
  checkCtorInfo env ``Fin.mk ``Fin 0 0 1 2 &&
  checkNatArgsToWord env ``UInt8.ofNat [0] .u8 (.bin .mod (.hole 0) (.lit 256))

def checkArrayProjections (env : Decls) : Bool :=
  arrSymStep env [⟨.hole 1, .ctor ``Array.mk [.hole 2]⟩] []
    (Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1]) == .hole 2 &&
  arrSymStep env [] []
    (Pattern.appList (.const ``List.toArray 1) [.hole 0, .hole 1]) ==
      Pattern.appList (.const ``Array.mk 1) [.hole 0, .hole 1] &&
  arrSymStep env
    [⟨.hole 0, .ctor ``ByteArray.mk [.hole 1]⟩, ⟨.hole 1, .ctor ``Array.mk [.hole 2]⟩] []
    (Pattern.appList (.const ``Array.toList 1)
      [.const ``UInt8 0, .app (.const ``ByteArray.data 0) (.hole 0)]) == .hole 2

def checkListReplicate (env : Decls) : Bool :=
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.replicate 1) [.hole 0, .hole 1, .hole 2])
  let r0 := arrSymStep env [⟨.hole 1, .natZero⟩] [] core
  let rS := arrSymStep env
    [⟨.hole 1, .natSucc 5⟩, ⟨.app (.const ``Nat.succ 0) (.hole 5), .natSucc 5⟩] [] core
  core.holesBelow 3 &&
  r0 == .app (.const ``List.nil 1) (.hole 0) &&
  rS == Pattern.appList (.const ``List.cons 1)
    [.hole 0, .hole 2, core.substHoles [(1, .hole 5)]]

def checkListLength (env : Decls) : Bool :=
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.length 1) [.hole 0, .hole 1])
  let l0 := symWhnf env 512 [⟨.hole 1, .ctor ``List.nil []⟩] 128 core []
  let lS := arrSymStep env [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩] [] core
  core.holesBelow 2 &&
  (l0 matches some (.natLit 0)) &&
  match lS with
  | .app (.app (.const c u) recPat) onePat =>
    c == ``Nat.add && u == 0 &&
    recPat == core.substHoles [(1, .hole 4)] &&
    (symWhnf env 512 [] 128 onePat [] matches some (.natLit 1))
  | _ => false

def checkListGet (env : Decls) : Bool :=
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.get 1) [.hole 0, .hole 1, .hole 2])
  let g0 := arrSymStep env
    [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩,
     ⟨.hole 2, .ctor ``Fin.mk [.hole 8, .hole 6]⟩,
     ⟨.hole 8, .natZero⟩] [] core
  let gS := arrSymStep env
    [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩,
     ⟨.hole 2, .ctor ``Fin.mk [.hole 8, .hole 6]⟩,
     ⟨.hole 8, .natSucc 9⟩] [] core
  core.holesBelow 3 &&
  g0 == .hole 3 &&
  match gS with
  | .app fn finArg =>
    core.substHoles [(1, .hole 4), (2, finArg)] == Pattern.app fn finArg &&
    match finArg with
    | .app (.app (.app (.const c u) _) (.hole 9)) _ => c == ``Fin.mk && u == 0
    | _ => false
  | _ => false

def checkListSet (env : Decls) : Bool :=
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.set 1) [.hole 0, .hole 1, .hole 2, .hole 3])
  let sNil := arrSymStep env [⟨.hole 1, .ctor ``List.nil []⟩] [] core
  let s0 := arrSymStep env
    [⟨.hole 1, .ctor ``List.cons [.hole 4, .hole 5]⟩, ⟨.hole 2, .natZero⟩] [] core
  let sS := arrSymStep env
    [⟨.hole 1, .ctor ``List.cons [.hole 4, .hole 5]⟩, ⟨.hole 2, .natSucc 7⟩] [] core
  core.holesBelow 4 &&
  sNil == .app (.const ``List.nil 1) (.hole 0) &&
  s0 == Pattern.appList (.const ``List.cons 1) [.hole 0, .hole 3, .hole 5] &&
  sS == Pattern.appList (.const ``List.cons 1)
    [.hole 0, .hole 4, core.substHoles [(1, .hole 5), (2, .hole 7)]]

def checkListConcat (env : Decls) : Bool :=
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.concat 1) [.hole 0, .hole 1, .hole 2])
  let cNil := arrSymStep env [⟨.hole 1, .ctor ``List.nil []⟩] [] core
  let cCons := arrSymStep env [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩] [] core
  core.holesBelow 3 &&
  cNil == Pattern.appList (.const ``List.cons 1)
    [.hole 0, .hole 2, .app (.const ``List.nil 1) (.hole 0)] &&
  cCons == Pattern.appList (.const ``List.cons 1)
    [.hole 0, .hole 3, core.substHoles [(1, .hole 4)]]

def checkListDropLast (env : Decls) : Bool :=
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.dropLast 1) [.hole 0, .hole 1])
  let dNil := arrSymStep env [⟨.hole 1, .ctor ``List.nil []⟩] [] core
  let dOne := arrSymStep env
    [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩, ⟨.hole 4, .ctor ``List.nil []⟩] [] core
  let dTwo := arrSymStep env
    [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩,
     ⟨.hole 4, .ctor ``List.cons [.hole 5, .hole 6]⟩] [] core
  core.holesBelow 2 &&
  dNil == .app (.const ``List.nil 1) (.hole 0) &&
  dOne == .app (.const ``List.nil 1) (.hole 0) &&
  dTwo == Pattern.appList (.const ``List.cons 1)
    [.hole 0, .hole 3, core.substHoles [(1, .hole 4)]]

def checkByteArrayGo (env : Decls) : Bool :=
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``ByteArray.getAsNat!.go 0) [.hole 1, .hole 2])
  let bNil := symWhnf env 512 [⟨.hole 1, .ctor ``List.nil []⟩] 128 core []
  let b0 := arrSymStep env
    ([⟨.hole 1, .ctor ``List.cons [.hole 10, .hole 5]⟩, ⟨.hole 2, .natZero⟩] ++
      wordAssumptions .u8 10 3) [] core
  let bS := arrSymStep env
    [⟨.hole 1, .ctor ``List.cons [.hole 10, .hole 5]⟩, ⟨.hole 2, .natSucc 7⟩] [] core
  core.holesBelow 3 &&
  (bNil matches some (.natLit 0)) &&
  b0 == .hole 3 &&
  bS == core.substHoles [(1, .hole 5), (2, .hole 7)]

def arraySetIfAssump (b : Bool) : List Assumption :=
  let szPat := Pattern.appList (.const ``Array.size 1) [.hole 0, .hole 1]
  [⟨.hole 2, .natHole 2⟩,
   ⟨.app (.const ``Nat.succ 0) (.hole 2), .natHoleSucc 2⟩,
   ⟨szPat, .natHole 9⟩,
   ⟨Pattern.appList (.const ``Nat.ble 0) [.app (.const ``Nat.succ 0) (.hole 2), .hole 9],
    .ctor (boolCtorName b) []⟩]

def arraySwapIfAssump (bi bj : Bool) : List Assumption :=
  let szPat := Pattern.appList (.const ``Array.size 1) [.hole 0, .hole 1]
  [⟨.hole 2, .natHole 2⟩,
   ⟨.app (.const ``Nat.succ 0) (.hole 2), .natHoleSucc 2⟩,
   ⟨.hole 3, .natHole 3⟩,
   ⟨.app (.const ``Nat.succ 0) (.hole 3), .natHoleSucc 3⟩,
   ⟨szPat, .natHole 9⟩,
   ⟨Pattern.appList (.const ``Nat.ble 0) [.app (.const ``Nat.succ 0) (.hole 2), .hole 9],
    .ctor (boolCtorName bi) []⟩,
   ⟨Pattern.appList (.const ``Nat.ble 0) [.app (.const ``Nat.succ 0) (.hole 3), .hole 9],
    .ctor (boolCtorName bj) []⟩]

def checkArraySimpleWrappers (env : Decls) : Bool :=
  arrSymStep env [] [] (Pattern.appList (.const ``Array.mkEmpty 1) [.hole 0, .hole 1]) ==
    Pattern.appList (.const ``Array.mk 1) [.hole 0, .app (.const ``List.nil 1) (.hole 0)] &&
  arrSymStep env [] [] (Pattern.appList (.const ``Array.emptyWithCapacity 1) [.hole 0, .hole 1]) ==
    Pattern.appList (.const ``Array.mk 1) [.hole 0, .app (.const ``List.nil 1) (.hole 0)] &&
  arrSymStep env [] [``List.replicate]
    (Pattern.appList (.const ``Array.replicate 1) [.hole 0, .hole 1, .hole 2]) ==
    Pattern.appList (.const ``Array.mk 1)
      [.hole 0, Pattern.appList (.const ``List.replicate 1) [.hole 0, .hole 1, .hole 2]] &&
  arrSymStep env [] [``List.length, ``Array.toList]
    (Pattern.appList (.const ``Array.size 1) [.hole 0, .hole 1]) ==
    Pattern.appList (.const ``List.length 1)
      [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1]] &&
  arrSymStep env [] [``List.get, ``List.length, ``Array.toList]
    (Pattern.appList (.const ``Array.getInternal 1) [.hole 0, .hole 1, .hole 2, .hole 3]) ==
    Pattern.appList (.const ``List.get 1)
      [.hole 0,
       Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1],
       Pattern.appList (.const ``Fin.mk 0)
         [Pattern.appList (.const ``List.length 1)
            [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1]],
          .hole 2, .hole 3]] &&
  arrSymStep env [] [``List.set, ``Array.toList]
    (Pattern.appList (.const ``Array.set 1) [.hole 0, .hole 1, .hole 2, .hole 3, .hole 4]) ==
    Pattern.appList (.const ``Array.mk 1)
      [.hole 0, Pattern.appList (.const ``List.set 1)
        [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1], .hole 2, .hole 3]] &&
  arrSymStep env [] [``List.concat, ``Array.toList]
    (Pattern.appList (.const ``Array.push 1) [.hole 0, .hole 1, .hole 2]) ==
    Pattern.appList (.const ``Array.mk 1)
      [.hole 0, Pattern.appList (.const ``List.concat 1)
        [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1], .hole 2]] &&
  arrSymStep env [] [``List.dropLast, ``Array.toList]
    (Pattern.appList (.const ``Array.pop 1) [.hole 0, .hole 1]) ==
    Pattern.appList (.const ``Array.mk 1)
      [.hole 0, Pattern.appList (.const ``List.dropLast 1)
        [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1]]]

def checkArraySetIfAndSwap (env : Decls) : Bool :=
  let setIfT := arrSymStep env (arraySetIfAssump true) [``Array.set, ``Array.size]
    (Pattern.appList (.const ``Array.setIfInBounds 1) [.hole 0, .hole 1, .hole 2, .hole 3])
  let setIfF := arrSymStep env (arraySetIfAssump false) [``Array.set, ``Array.size]
    (Pattern.appList (.const ``Array.setIfInBounds 1) [.hole 0, .hole 1, .hole 2, .hole 3])
  let setBang := arrSymStep env [] [``Array.setIfInBounds]
    (Pattern.appList (.const ``Array.set! 1) [.hole 0, .hole 1, .hole 2, .hole 3])
  let swapP := arrSymStep env [] [``Array.set, ``Array.getInternal]
    (Pattern.appList (.const ``Array.swap 1) [.hole 0, .hole 1, .hole 2, .hole 3, .hole 4, .hole 5])
  let swapIfTT := arrSymStep env (arraySwapIfAssump true true) [``Array.swap, ``Array.size]
    (Pattern.appList (.const ``Array.swapIfInBounds 1) [.hole 0, .hole 1, .hole 2, .hole 3])
  let swapIfTF := arrSymStep env (arraySwapIfAssump true false) [``Array.swap, ``Array.size]
    (Pattern.appList (.const ``Array.swapIfInBounds 1) [.hole 0, .hole 1, .hole 2, .hole 3])
  let swapIfF := arrSymStep env (arraySetIfAssump false) [``Array.swap, ``Array.size]
    (Pattern.appList (.const ``Array.swapIfInBounds 1) [.hole 0, .hole 1, .hole 2, .hole 3])
  (match setIfT with
   | .app (.app (.app (.app (.app (.const c u) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)) _ =>
     c == ``Array.set && u == 1
   | _ => false) &&
  setIfF == .hole 1 &&
  setBang == Pattern.appList (.const ``Array.setIfInBounds 1) [.hole 0, .hole 1, .hole 2, .hole 3] &&
  (match swapP with
   | .app (.app (.app (.app (.app (.const c1 u1) (.hole 0))
       (.app (.app (.app (.app (.app (.const c2 u2) (.hole 0)) (.hole 1)) (.hole 2)) getJ) _))
       (.hole 3)) getI) _ =>
     c1 == ``Array.set && u1 == 1 && c2 == ``Array.set && u2 == 1 &&
     (match arrSymStep env [] [``Array.getInternal] getI,
            arrSymStep env [] [``Array.getInternal] getJ with
      | .app (.app (.app (.app (.const g1 gu1) (.hole 0)) (.hole 1)) (.hole 2)) _,
        .app (.app (.app (.app (.const g2 gu2) (.hole 0)) (.hole 1)) (.hole 3)) _ =>
        g1 == ``Array.getInternal && gu1 == 1 && g2 == ``Array.getInternal && gu2 == 1
      | _, _ => false)
   | _ => false) &&
  (match swapIfTT with
   | .app (.app (.app (.app (.app (.app (.const c u) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)) _) _ =>
     c == ``Array.swap && u == 1
   | _ => false) &&
  swapIfTF == .hole 1 &&
  swapIfF == .hole 1

def checkByteArrayWrappers (env : Decls) : Bool :=
  (match env.find? ``ByteArray.size with
   | some (.defnInfo d) =>
     d.safety == .safe &&
     d.levelParams.isEmpty &&
     arrSymStep env [⟨.hole 0, .ctor ``ByteArray.mk [.hole 1]⟩] [``Array.size]
       (.app (Pattern.ofTerm (Spec.term d.value)) (.hole 0)) ==
       Pattern.appList (.const ``Array.size 1) [.const ``UInt8 0, .hole 1]
   | _ => false) &&
  (match env.find? ``ByteArray.getAsNat! with
   | some (.defnInfo d) =>
     d.safety == .safe &&
     d.levelParams.isEmpty &&
     arrSymStep env [] [``ByteArray.getAsNat!.go, ``Array.toList, ``ByteArray.data]
       (Pattern.appList (Pattern.ofTerm (Spec.term d.value)) [.hole 0, .hole 1]) ==
       Pattern.appList (.const ``ByteArray.getAsNat!.go 0)
         [Pattern.appList (.const ``Array.toList 1)
            [.const ``UInt8 0, .app (.const ``ByteArray.data 0) (.hole 0)],
          .hole 1]
   | _ => false)

def checkArrayEnv (env : Decls) : Bool :=
  checkArrayCtors env &&
  checkArrayProjections env &&
  checkListReplicate env &&
  checkListLength env &&
  checkListGet env &&
  checkListSet env &&
  checkListConcat env &&
  checkListDropLast env &&
  checkByteArrayGo env &&
  checkArraySimpleWrappers env &&
  checkArraySetIfAndSwap env &&
  checkByteArrayWrappers env

/-! ## 3. `Cache.Valid` and `CacheState` -/

namespace Cache

def Valid (env : Decls) (maxBytes : Nat) (cache : Cache) : Prop :=
  cache.decls.WF ∧
  (cache.stdInit = true → Compare.checkStdInit env = true) ∧
  (cache.stdScalar = true → checkScalarEnv env = true) ∧
  (cache.stdArray = true → checkArrayEnv env = true) ∧
  ∀ idx d, cache.getDecl? idx = some d → CompiledDecl env maxBytes cache d

theorem Valid.coreValid {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) : CoreValid env maxBytes cache :=
  ⟨h.1, h.2.1, h.2.2.2.2⟩

theorem valid_empty (env : Decls) (maxBytes : Nat) : Valid env maxBytes Cache.empty := by
  have hc := coreValid_empty env maxBytes
  exact ⟨hc.1, hc.2.1, fun h => by simp [Cache.empty] at h,
    fun h => by simp [Cache.empty] at h, hc.2.2⟩

theorem valid_markStdInit {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (hStd : Compare.checkStdInit env = true) :
    Valid env maxBytes cache.markStdInit := by
  have hc := coreValid_markStdInit h.coreValid hStd
  exact ⟨hc.1, hc.2.1, h.2.2.1, h.2.2.2.1, hc.2.2⟩

theorem valid_markStdScalar {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (hSc : checkScalarEnv env = true) :
    Valid env maxBytes cache.markStdScalar := by
  have hc := coreValid_markStdScalar h.coreValid
  exact ⟨hc.1, hc.2.1, fun _ => hSc, h.2.2.2.1, hc.2.2⟩

theorem valid_markStdArray {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (hArr : checkArrayEnv env = true) :
    Valid env maxBytes cache.markStdArray := by
  have hc := coreValid_markStdArray h.coreValid
  exact ⟨hc.1, hc.2.1, h.2.2.1, fun _ => hArr, hc.2.2⟩

theorem valid_addUnknown {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (n : Name) :
    Valid env maxBytes (cache.addUnknown n) := by
  have hc := coreValid_addUnknown h.coreValid n
  exact ⟨hc.1, hc.2.1, h.2.2.1, h.2.2.2.1, hc.2.2⟩

theorem valid_addDecl {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (n : Name) (d : Decl)
    (hd : CompiledDecl env maxBytes (cache.addDecl n d).2 d) :
    Valid env maxBytes (cache.addDecl n d).2 := by
  have hc := coreValid_addDecl h.coreValid n d hd
  exact ⟨hc.1, hc.2.1, h.2.2.1, h.2.2.2.1, hc.2.2⟩

theorem valid_addDecls {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : Valid env maxBytes cache) (ds : List (Name × Decl))
    (hds : ∀ p ∈ ds, CompiledDecl env maxBytes (cache.addDecls ds) p.2) :
    Valid env maxBytes (cache.addDecls ds) := by
  have hc := coreValid_addDecls h.coreValid ds hds
  exact ⟨hc.1, hc.2.1,
    fun hsc => h.2.2.1 (by rwa [stdScalar_addDecls] at hsc),
    fun harr => h.2.2.2.1 (by rwa [stdArray_addDecls] at harr),
    hc.2.2⟩

end Cache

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

def ensureStdArrayCache (env : Decls) (c : Cache) : Cache :=
  if c.stdArray then c
  else if checkArrayEnv env then c.markStdArray
  else c

theorem ensureStdArrayCache_valid {env : Decls} {maxBytes : Nat} {c : Cache}
    (hc : Cache.Valid env maxBytes c) :
    Cache.Valid env maxBytes (ensureStdArrayCache env c) := by
  unfold ensureStdArrayCache
  by_cases h1 : c.stdArray = true
  · simp [h1, hc]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : checkArrayEnv env = true
    · simp [h2, Cache.valid_markStdArray hc h2]
    · simp [h2, hc]

/-! ## 4. Compile-time constant folding & `ByteArray` / `String` literal lowering -/

theorem codeValid_foldArrayOp {env : Decls} {maxBytes : Nat} {cache : Cache}
    {op : ArrayOp} {codes : Array Code}
    {fvals : Array Value} {vRes : Value}
    {termEnv : List Spec.Term} {tGoal : Spec.Term}
    (hOp : CodeValid env maxBytes cache (.prim (.array op) codes) termEnv tGoal)
    (hConst : constArgVals? codes = some fvals)
    (hEv : Arrays.evalArrayOp maxBytes op fvals = some vRes) :
    CodeValid env maxBytes cache (.val vRes) termEnv tGoal := by
  refine codeValid_of_eval1 hOp fun cfg valEnv s _ hmb => ?_
  subst hmb
  unfold Run.eval
  dsimp only
  have heva := evalArgs_of_constArgValsLoop (cfg := cfg) (forceEach := true)
    (valEnv := valEnv) (s := s) 0 #[] fvals hConst
  rw [Array.mkEmpty_eq, heva]
  simp [hEv]

theorem codeValid_foldList {env : Decls} {maxBytes : Nat} {cache : Cache}
    {codes : Array Code} {fvals : Array Value}
    {termEnv : List Spec.Term} {tGoal : Spec.Term}
    (hList : CodeValid env maxBytes cache (.list codes) termEnv tGoal)
    (hSize : codes.size ≤ maxItems)
    (hConst : constArgVals? codes = some fvals) :
    CodeValid env maxBytes cache (.val (Value.ofList fvals.toList)) termEnv tGoal := by
  refine codeValid_of_eval1 hList fun cfg valEnv s _ _ => ?_
  unfold Run.eval
  have hNotGt : ¬ (codes.size > maxItems) := by omega
  simp only [hNotGt, ite_false]
  have heva := evalArgs_of_constArgValsLoop (cfg := cfg) (forceEach := true)
    (valEnv := valEnv) (s := s) 0 #[] fvals hConst
  rw [Array.mkEmpty_eq, heva]

theorem codeValid_foldArray {env : Decls} {maxBytes : Nat} {cache : Cache}
    {isVec : Bool} {codes : Array Code} {fvals : Array Value}
    {termEnv : List Spec.Term} {tGoal : Spec.Term}
    (hArr : CodeValid env maxBytes cache (.array isVec codes) termEnv tGoal)
    (hSize : codes.size ≤ maxItems)
    (hConst : constArgVals? codes = some fvals) :
    CodeValid env maxBytes cache (.val (.array isVec (PArray.ofArray fvals))) termEnv tGoal := by
  refine codeValid_of_eval1 hArr fun cfg valEnv s _ _ => ?_
  unfold Run.eval
  have hNotGt : ¬ (codes.size > maxItems) := by omega
  simp only [hNotGt, ite_false]
  have heva := evalArgs_of_constArgValsLoop (cfg := cfg) (forceEach := true)
    (valEnv := valEnv) (s := s) 0 #[] fvals hConst
  rw [Array.mkEmpty_eq, heva]

def mkByteTermArray (b : ByteArray) : Array Spec.Term :=
  Array.ofFn fun (i : Fin b.size) =>
    Spec.Term.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b[i.1]'i.2).toNat))

theorem byteList_listSpec_drop {env : Decls} {maxBytes : Nat} (b : ByteArray) :
    ∀ (idx : Nat), idx ≤ b.size →
      ListSpec env maxBytes ((mkByteTermArray b).toList.drop idx) (.byteList b idx) := by
  intro idx hle
  induction hrem : b.size - idx generalizing idx with
  | zero =>
    have heq : idx = b.size := by omega
    subst heq
    have hdrop : (mkByteTermArray b).toList.drop b.size = [] := by
      apply List.drop_eq_nil_of_le
      simp [mkByteTermArray]
    rw [hdrop]
    refine ⟨trivial, 1, ?_⟩
    simp [Spec.eval, Spec.step]
  | succ rem ih =>
    have hlt : idx < b.size := by omega
    have hltL : idx < (mkByteTermArray b).toList.length := by simp [mkByteTermArray, hlt]
    have hdrop : (mkByteTermArray b).toList.drop idx =
        (mkByteTermArray b)[idx]'(by simpa [mkByteTermArray] using hlt) ::
          (mkByteTermArray b).toList.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons hltL, Array.getElem_toList]
    rw [hdrop]
    have hElem : (mkByteTermArray b)[idx]'(by simpa [mkByteTermArray] using hlt) =
        .app (.const ``UInt8.ofNat 0) (.lit (.natVal (b[idx]'hlt).toNat)) := by
      simp [mkByteTermArray]
    rw [hElem]
    refine ⟨trivial, ⟨trivial, trivial⟩, .byteList b (idx + 1), ih (idx + 1) (by omega) (by omega), 1, ?_⟩
    simp [Spec.eval, Spec.step, hlt]

theorem byte_wordSpec {env : Decls} {maxBytes : Nat}
    (hBytes : 512 ≤ maxBytes)
    (hU8 : checkNatArgsToWord env ``UInt8.ofNat [0] .u8 (.bin .mod (.hole 0) (.lit 256)) = true)
    (b : ByteArray) (i : Nat) (hi : i < b.size) :
    WordSpec env maxBytes .u8 (b[i]'hi).toNat
      (.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b[i]'hi).toNat))) := by
  let n := (b[i]'hi).toNat
  have hn_lt : n < 256 := (b[i]'hi).toBitVec.isLt
  let σ : Nat → Spec.Term := fun _ => .lit (.natVal n)
  let ν : Nat → Nat := fun _ => n
  have hnb : Spec.numBytes n ≤ maxBytes :=
    numBytes_small (by omega : n < 2 ^ 63) hBytes
  have hEv : (NatExpr.bin .mod (.hole 0) (.lit 256)).eval maxBytes ν = some n := by
    simp [NatExpr.eval, bind, Option.bind, NatArithOp.eval, ν, hnb, Nat.mod_eq_of_lt hn_lt]
  exact checkNatArgsToWord_sound (σ := σ) (ν := ν) (fun _ => trivial) hBytes hU8
    ⟨⟨1, rfl⟩, trivial⟩ hEv

theorem byteArrayLit_valRep {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {b : ByteArray} {v : Value}
    (hArrEnv : checkArrayEnv cfg.env = true)
    (hBytes : Arrays.minArrayBytes ≤ cfg.maxBytes)
    (hMk : Arrays.mkByteArrayLitVal b = some v) :
    ValRep cfg k W v (.lit (.byteArrayVal b)) := by
  have h512 : 512 ≤ cfg.maxBytes := hBytes
  have hU8 : checkNatArgsToWord cfg.env ``UInt8.ofNat [0] .u8
      (.bin .mod (.hole 0) (.lit 256)) = true := by
    unfold checkArrayEnv at hArrEnv
    have hCtors : checkArrayCtors cfg.env = true := by
      simp only [Bool.and_eq_true] at hArrEnv
      exact hArrEnv.1.1.1.1.1.1.1.1.1.1.1
    unfold checkArrayCtors at hCtors
    simp only [Bool.and_eq_true] at hCtors
    exact hCtors.2
  unfold Arrays.mkByteArrayLitVal at hMk
  split at hMk <;> simp at hMk
  subst hMk
  let pa := PArray.ofArray (Arrays.mkByteValArray b)
  let tField := Spec.Term.proj ``ByteArray 0 (.lit (.byteArrayVal b))
  unfold ValRep
  refine ⟨trivial, [tField],
    .inr (.inl ⟨rfl, b, rfl, ⟨1, rfl⟩, fun i hi => byte_wordSpec h512 hU8 b i hi⟩),
    rfl, fun idx hidx _ => ?_⟩
  have hidx0 : idx = 0 := by simp at hidx; omega
  subst hidx0
  dsimp only [List.getElem_cons_zero]
  have hArr0 : #[Value.array false pa][0]'(by simp) = Value.array false pa := rfl
  rw [hArr0]
  unfold ValRep
  refine ⟨trivial, PArray.wf_ofArray _, .byteList b 0, (mkByteTermArray b).toList,
    ⟨2, by simp [tField, Spec.eval, Spec.step, Spec.project]⟩,
    by simpa using byteList_listSpec_drop (env := cfg.env) (maxBytes := cfg.maxBytes) b 0 (Nat.zero_le _),
    by simp [pa, PArray.toList_ofArray, mkByteTermArray, Arrays.mkByteValArray],
    fun j hj htj => ?_⟩
  have hjB : j < b.size := by
    simp [pa, PArray.toList_ofArray, Arrays.mkByteValArray] at hj
    exact hj
  have hValJ : pa.toList[j]'hj = .word .u8 (b[j]'hjB).toNat := by
    simp [pa, PArray.toList_ofArray, Arrays.mkByteValArray]
  have hTermJ : (mkByteTermArray b).toList[j]'htj =
      .app (.const ``UInt8.ofNat 0) (.lit (.natVal (b[j]'hjB).toNat)) := by
    simp [mkByteTermArray]
  dsimp only
  rw [hValJ, hTermJ]
  unfold ValRep
  exact byte_wordSpec h512 hU8 b j hjB

theorem codeValid_byteArrayLit {env : Decls} {maxBytes : Nat} {cache : Cache}
    {b : ByteArray} {v : Value} {termEnv : List Spec.Term}
    (hArrEnv : checkArrayEnv env = true)
    (hBytes : Arrays.minArrayBytes ≤ maxBytes)
    (hMk : Arrays.mkByteArrayLitVal b = some v) :
    CodeValid env maxBytes cache (.val v) termEnv (.lit (.byteArrayVal b)) := by
  intro _
  refine ⟨trivial, fun cfg henv hmb _ _ _ _ W _ _ _ s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  exact ⟨W, WorldExt.refl W, ValRep.heapOk_mono_steps hs hh, byteArrayLit_valRep hArrEnv hBytes hMk⟩

theorem codeValid_stringLit {env : Decls} {maxBytes : Nat} {cache : Cache}
    {s : String} {v : Value} {termEnv : List Spec.Term}
    (hArrEnv : checkArrayEnv env = true)
    (hBytes : Arrays.minArrayBytes ≤ maxBytes)
    (hMk : Arrays.mkStringLitVal s = some v) :
    CodeValid env maxBytes cache (.val v) termEnv (.lit (.strVal s)) := by
  intro _
  refine ⟨trivial, fun cfg henv hmb _ _ _ _ W _ _ _ st hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  unfold Arrays.mkStringLitVal at hMk
  cases hBa : Arrays.mkByteArrayLitVal s.toUTF8 with
  | none => rw [hBa] at hMk; contradiction
  | some baVal =>
    rw [hBa] at hMk
    simp only [Option.some.injEq] at hMk
    subst hMk
    refine ⟨W, WorldExt.refl W, ValRep.heapOk_mono_steps hs hh, ?_⟩
    unfold ValRep
    refine ⟨trivial, [.lit (.byteArrayVal s.toUTF8), .proj ``String 1 (.lit (.strVal s))],
      .inr (.inr ⟨rfl, s, rfl, ⟨1, rfl⟩⟩), rfl, fun idx hidx _ => ?_⟩
    cases idx with
    | zero => exact byteArrayLit_valRep hArrEnv hBytes hBa
    | succ m =>
      have hm0 : m = 0 := by simp at hidx; omega
      subst hm0
      exact ValRep.of_erased trivial

/-! ## 5. `List` / `Array` / `ByteArray` semantic soundness and `evalArrayEntry_sound` -/

def mkSig2 (t0 t1 : Spec.Term) : Nat → Spec.Term
  | 0 => t0
  | 1 => t1
  | _ => .stuck

def mkSig3 (t0 t1 t2 : Spec.Term) : Nat → Spec.Term
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | _ => .stuck

def mkSig4 (t0 t1 t2 t3 : Spec.Term) : Nat → Spec.Term
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3
  | _ => .stuck

theorem closed_mkSig2 {t0 t1 : Spec.Term} (h0 : Spec.Term.Closed t0) (h1 : Spec.Term.Closed t1) :
    ∀ i, Spec.Term.Closed (mkSig2 t0 t1 i)
  | 0 => h0 | 1 => h1 | _ + 2 => trivial

theorem closed_mkSig3 {t0 t1 t2 : Spec.Term}
    (h0 : Spec.Term.Closed t0) (h1 : Spec.Term.Closed t1) (h2 : Spec.Term.Closed t2) :
    ∀ i, Spec.Term.Closed (mkSig3 t0 t1 t2 i)
  | 0 => h0 | 1 => h1 | 2 => h2 | _ + 3 => trivial

theorem closed_mkSig4 {t0 t1 t2 t3 : Spec.Term}
    (h0 : Spec.Term.Closed t0) (h1 : Spec.Term.Closed t1)
    (h2 : Spec.Term.Closed t2) (h3 : Spec.Term.Closed t3) :
    ∀ i, Spec.Term.Closed (mkSig4 t0 t1 t2 t3 i)
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | _ + 4 => trivial

theorem evalTo_natSucc {env : Decls} {maxBytes a : Nat} {t : Spec.Term}
    (ha : EvalTo env maxBytes t (.nat a)) (hnb : Spec.numBytes (a + 1) ≤ maxBytes) :
    EvalTo env maxBytes (.app (.const ``Nat.succ 0) t) (.nat (a + 1)) := by
  obtain ⟨f, hf⟩ := ha
  exact ⟨f + 2, by
    simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hf, Spec.numeral, hnb,
      bind, Option.bind]⟩

theorem evalTo_natAdd {env : Decls} {maxBytes a b : Nat} {tx ty : Spec.Term}
    (ha : EvalTo env maxBytes tx (.nat a)) (hb : EvalTo env maxBytes ty (.nat b))
    (hnb : Spec.numBytes (a + b) ≤ maxBytes) :
    EvalTo env maxBytes (.app (.app (.const ``Nat.add 0) tx) ty) (.nat (a + b)) := by
  obtain ⟨fx, hfx⟩ := ha
  obtain ⟨fy, hfy⟩ := hb
  let F := max fx fy
  have hfx' : Spec.eval env maxBytes F tx [] = some (.nat a) :=
    ValRep.eval_mono (Nat.le_max_left fx fy) hfx
  have hfy' : Spec.eval env maxBytes F ty [] = some (.nat b) :=
    ValRep.eval_mono (Nat.le_max_right fx fy) hfy
  refine ⟨(F + 1) + [tx, ty].length, ?_⟩
  change Spec.eval env maxBytes ((F + 1) + [tx, ty].length)
    (Spec.Term.appList (.const ``Nat.add 0) [tx, ty]) [] = some (.nat (a + b))
  rw [ValRep.eval_appList, List.append_nil]
  simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, Spec.binary, Spec.numeral,
    hfx', hfy', hnb, bind, Option.bind]

theorem evalTo_natBle {env : Decls} {maxBytes a b : Nat} {tx ty : Spec.Term}
    (ha : EvalTo env maxBytes tx (.nat a)) (hb : EvalTo env maxBytes ty (.nat b)) :
    EvalTo env maxBytes (.app (.app (.const ``Nat.ble 0) tx) ty)
      (.ctor (boolCtorName (decide (a ≤ b))) []) := by
  obtain ⟨fx, hfx⟩ := ha
  obtain ⟨fy, hfy⟩ := hb
  let F := max fx fy
  have hfx' : Spec.eval env maxBytes F tx [] = some (.nat a) :=
    ValRep.eval_mono (Nat.le_max_left fx fy) hfx
  have hfy' : Spec.eval env maxBytes F ty [] = some (.nat b) :=
    ValRep.eval_mono (Nat.le_max_right fx fy) hfy
  refine ⟨(F + 1) + [tx, ty].length, ?_⟩
  change Spec.eval env maxBytes ((F + 1) + [tx, ty].length)
    (Spec.Term.appList (.const ``Nat.ble 0) [tx, ty]) [] =
    some (.ctor (boolCtorName (decide (a ≤ b))) [])
  rw [ValRep.eval_appList, List.append_nil]
  by_cases h : a ≤ b <;>
    simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, Spec.binary, Spec.bool,
      boolCtorName, hfx', hfy', h, bind, Option.bind]

theorem reducesTo_arrayToList {env : Decls} {maxBytes : Nat}
    {tTy tArr tList : Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hProj : checkArrayProjections env = true)
    (hcTy : Spec.Term.Closed tTy) (hcArr : Spec.Term.Closed tArr) (hcList : Spec.Term.Closed tList)
    (heArr : EvalTo env maxBytes tArr (.ctor ``Array.mk [tList])) :
    ReducesTo env maxBytes (Spec.Term.appList (.const ``Array.toList 1) [tTy, tArr]) tList := by
  unfold checkArrayProjections at hProj
  simp only [Bool.and_eq_true] at hProj
  let σ := mkSig3 tTy tArr tList
  have hσ := closed_mkSig3 hcTy hcArr hcList
  have hAss : AssumptionsHold env maxBytes σ [⟨.hole 1, .ctor ``Array.mk [.hole 2]⟩] := by
    intro a ha; simp at ha; subst ha
    exact ⟨fun q hq => by simp at hq; subst hq; rfl, by simpa [Pattern.fill, σ, mkSig3] using heArr⟩
  obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128
    (p := Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1]) rfl
  change ReducesTo _ _ _ ((arrSymStep env _ _ _).fill σ) at hRed
  rw [Pattern.beq_eq_true hProj.1.1] at hRed
  simpa [Pattern.fill_appList, Pattern.fill, σ, mkSig3] using hRed

theorem reducesTo_listToArray {env : Decls} {maxBytes : Nat}
    {tTy tList : Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hProj : checkArrayProjections env = true)
    (hcTy : Spec.Term.Closed tTy) (hcList : Spec.Term.Closed tList) :
    ReducesTo env maxBytes
      (Spec.Term.appList (.const ``List.toArray 1) [tTy, tList])
      (Spec.Term.appList (.const ``Array.mk 1) [tTy, tList]) := by
  unfold checkArrayProjections at hProj
  simp only [Bool.and_eq_true] at hProj
  let σ := mkSig2 tTy tList
  have hσ := closed_mkSig2 hcTy hcList
  obtain ⟨_, hRed⟩ := symStepLoop_sound (assump := []) (stop := []) (whnfFuel := 128)
    hσ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``List.toArray 1) [.hole 0, .hole 1]) rfl
  change ReducesTo _ _ _ ((arrSymStep env [] [] _).fill σ) at hRed
  rw [Pattern.beq_eq_true hProj.1.2] at hRed
  simpa [Pattern.fill_appList, Pattern.fill, σ, mkSig2] using hRed

theorem reducesTo_byteArrayToList {env : Decls} {maxBytes : Nat}
    {tBA tArr tList : Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hProj : checkArrayProjections env = true)
    (hcBA : Spec.Term.Closed tBA) (hcArr : Spec.Term.Closed tArr) (hcList : Spec.Term.Closed tList)
    (heBA : EvalTo env maxBytes tBA (.ctor ``ByteArray.mk [tArr]))
    (heArr : EvalTo env maxBytes tArr (.ctor ``Array.mk [tList])) :
    ReducesTo env maxBytes
      (Spec.Term.appList (.const ``Array.toList 1)
        [.const ``UInt8 0, .app (.const ``ByteArray.data 0) tBA])
      tList := by
  unfold checkArrayProjections at hProj
  simp only [Bool.and_eq_true] at hProj
  let σ := mkSig3 tBA tArr tList
  have hσ := closed_mkSig3 hcBA hcArr hcList
  have hAss : AssumptionsHold env maxBytes σ
      [⟨.hole 0, .ctor ``ByteArray.mk [.hole 1]⟩, ⟨.hole 1, .ctor ``Array.mk [.hole 2]⟩] := by
    intro a ha; simp at ha; rcases ha with rfl | rfl
    · exact ⟨fun q hq => by simp at hq; subst hq; rfl, by simpa [Pattern.fill, σ, mkSig3] using heBA⟩
    · exact ⟨fun q hq => by simp at hq; subst hq; rfl, by simpa [Pattern.fill, σ, mkSig3] using heArr⟩
  obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128
    (p := Pattern.appList (.const ``Array.toList 1)
      [.const ``UInt8 0, .app (.const ``ByteArray.data 0) (.hole 0)]) rfl
  change ReducesTo _ _ _ ((arrSymStep env _ [] _).fill σ) at hRed
  rw [Pattern.beq_eq_true hProj.2] at hRed
  simpa [Pattern.fill_appList, Pattern.fill, σ, mkSig3] using hRed

theorem evalListReplicate_sound {env : Decls} {maxBytes n : Nat}
    {tTy tN tVal : Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hCtors : checkArrayCtors env = true)
    (hRep : checkListReplicate env = true)
    (hcTy : Spec.Term.Closed tTy) (hcN : Spec.Term.Closed tN) (hcVal : Spec.Term.Closed tVal)
    (hnMax : n ≤ maxItems)
    (heN : EvalTo env maxBytes tN (.nat n)) :
    ListSpec env maxBytes (List.replicate n tVal)
      (Spec.Term.appList (.const ``List.replicate 1) [tTy, tN, tVal]) := by
  have ⟨hNilCtor, hConsCtor⟩ :
      checkCtorInfo env ``List.nil ``List 1 0 1 0 = true ∧
      checkCtorInfo env ``List.cons ``List 1 1 1 2 = true := by
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact ⟨hCtors.1.1.1.1.1, hCtors.1.1.1.1.2⟩
  unfold checkListReplicate at hRep
  simp only [Bool.and_eq_true] at hRep
  rcases hRep with ⟨⟨hBelow, hR0⟩, hRS⟩
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.replicate 1) [.hole 0, .hole 1, .hole 2])
  have hCore0 : core.closedAt 0 = true :=
    (symStepLoop_sound (σ := fun _ => .stuck) (assump := []) (stop := []) (whnfFuel := 128)
      (fun _ => trivial) (fun _ h => nomatch h) hBytes 128
      (p := Pattern.appList (.const ``List.replicate 1) [.hole 0, .hole 1, .hole 2]) rfl).1
  have hCoreSpec : ∀ (m : Nat) (tm : Spec.Term),
      m ≤ maxItems → Spec.Term.Closed tm → EvalTo env maxBytes tm (.nat m) →
      ListSpec env maxBytes (List.replicate m tVal) (core.fill (mkSig3 tTy tm tVal)) := by
    intro m
    induction m with
    | zero =>
      intro tm _ hctm hetm
      let σ := mkSig3 tTy tm tVal
      have hσ := closed_mkSig3 hcTy hctm hcVal
      have hAss : AssumptionsHold env maxBytes σ [⟨.hole 1, .natZero⟩] := by
        intro a ha; simp at ha; subst ha; exact hetm
      obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
      change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
      rw [Pattern.beq_eq_true hR0] at hRed
      have heNil := checkCtorInfo_evalTo (maxBytes := maxBytes) hNilCtor
        (paramTerms := [tTy]) (fieldTerms := []) rfl rfl
      refine ListSpec.of_reducesTo hRed ⟨⟨trivial, hcTy⟩, ?_⟩
      simpa [Pattern.fill, σ, mkSig3, Spec.Term.appList] using heNil
    | succ k ih =>
      intro tm hkMax hctm hetm
      let σ : Nat → Spec.Term := fun
        | 0 => tTy | 1 => tm | 2 => tVal | 5 => .lit (.natVal k) | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;> first | exact hcTy | exact hctm | exact hcVal | trivial
      have hnbK1 : Spec.numBytes (k + 1) ≤ maxBytes :=
        numBytes_small (by unfold maxItems at hkMax; omega) hBytes
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 1, .natSucc 5⟩, ⟨.app (.const ``Nat.succ 0) (.hole 5), .natSucc 5⟩] := by
        intro a ha; simp at ha; rcases ha with rfl | rfl
        · exact ⟨k, rfl, hetm⟩
        · exact ⟨k, rfl, evalTo_natSucc ⟨1, rfl⟩ hnbK1⟩
      obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
      change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
      rw [Pattern.beq_eq_true hRS] at hRed
      have hFillL : core.fill σ = core.fill (mkSig3 tTy tm tVal) :=
        Pattern.fill_eq_of_holesBelow hBelow fun i hi => by
          match i with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      have hFillR : (core.substHoles [(1, .hole 5)]).fill σ =
          core.fill (mkSig3 tTy (.lit (.natVal k)) tVal) := by
        rw [Pattern.fill_substHoles]
        exact Pattern.fill_eq_of_holesBelow hBelow fun i hi => by
          match i with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      rw [hFillL] at hRed
      simp only [Pattern.fill_appList, List.map, Pattern.fill] at hRed
      rw [hFillR] at hRed
      have hSub := ih (.lit (.natVal k)) (by omega) trivial ⟨1, rfl⟩
      have heCons := checkCtorInfo_evalTo (maxBytes := maxBytes) hConsCtor
        (paramTerms := [tTy])
        (fieldTerms := [tVal, core.fill (mkSig3 tTy (.lit (.natVal k)) tVal)]) rfl rfl
      refine ListSpec.of_reducesTo hRed ⟨⟨⟨⟨trivial, hcTy⟩, hcVal⟩, hSub.closed⟩,
        hcVal, core.fill (mkSig3 tTy (.lit (.natVal k)) tVal), hSub, ?_⟩
      simpa [σ, Spec.Term.appList] using heCons
  have hσ₀ := closed_mkSig3 hcTy hcN hcVal
  obtain ⟨_, hRed₀⟩ := symStepLoop_sound (σ := mkSig3 tTy tN tVal) (assump := []) (stop := [])
    (whnfFuel := 128) hσ₀ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``List.replicate 1) [.hole 0, .hole 1, .hole 2]) rfl
  simpa [Pattern.fill_appList, Pattern.fill, mkSig3] using
    ListSpec.of_reducesTo hRed₀ (hCoreSpec n tN hnMax hcN heN)

theorem evalListLength_sound {env : Decls} {maxBytes : Nat}
    {tTy tList : Spec.Term} {xs : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hLen : checkListLength env = true)
    (hcTy : Spec.Term.Closed tTy)
    (hList : ListSpec env maxBytes xs tList)
    (hnb : Spec.numBytes xs.length ≤ maxBytes) :
    EvalTo env maxBytes (Spec.Term.appList (.const ``List.length 1) [tTy, tList])
      (.nat xs.length) := by
  unfold checkListLength at hLen
  simp only [Bool.and_eq_true] at hLen
  rcases hLen with ⟨⟨hBelow, hL0⟩, hLS⟩
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.length 1) [.hole 0, .hole 1])
  have hCore0 : core.closedAt 0 = true :=
    (symStepLoop_sound (σ := fun _ => .stuck) (assump := []) (stop := []) (whnfFuel := 128)
      (fun _ => trivial) (fun _ h => nomatch h) hBytes 128
      (p := Pattern.appList (.const ``List.length 1) [.hole 0, .hole 1]) rfl).1
  have hCoreSpec : ∀ (ys : List Spec.Term) (tL : Spec.Term),
      ListSpec env maxBytes ys tL → Spec.numBytes ys.length ≤ maxBytes →
      EvalTo env maxBytes (core.fill (mkSig2 tTy tL)) (.nat ys.length) := by
    intro ys
    induction ys with
    | nil =>
      intro tL ⟨hcL, heL⟩ _
      let σ := mkSig2 tTy tL
      have hσ := closed_mkSig2 hcTy hcL
      have hAss : AssumptionsHold env maxBytes σ [⟨.hole 1, .ctor ``List.nil []⟩] := by
        intro a ha; simp at ha; subst ha
        exact ⟨(fun _ h => by simp at h), by simpa [Pattern.fill, σ, mkSig2] using heL⟩
      cases hw : symWhnf env 512 [⟨.hole 1, .ctor ``List.nil []⟩] 128 core [] with
      | none =>
        have hL0' : (symWhnf env 512 [⟨.hole 1, .ctor ``List.nil []⟩] 128 core [] matches some (.natLit 0)) = true := hL0
        rw [hw] at hL0'; contradiction
      | some sv =>
        have hL0' : (symWhnf env 512 [⟨.hole 1, .ctor ``List.nil []⟩] 128 core [] matches some (.natLit 0)) = true := hL0
        rw [hw] at hL0'
        cases sv with
        | natLit z =>
          cases z with
          | zero =>
            exact symWhnf_sound hσ hAss hBytes hCore0 (fun _ h => by simp at h) hw
          | succ _ => simp at hL0'
        | _ => simp at hL0'
    | cons hd tl ih =>
      intro tL ⟨hcL, hcHd, tTail, hTlSpec, heL⟩ hnbCons
      let σ : Nat → Spec.Term := fun
        | 0 => tTy | 1 => tL | 3 => hd | 4 => tTail | _ => .stuck
      have hσ : ∀ i, Spec.Term.Closed (σ i) := by
        intro i; dsimp [σ]; split <;>
          first | exact hcTy | exact hcL | exact hcHd | exact hTlSpec.closed | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩] := by
        intro a ha; simp at ha; subst ha
        refine ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl, ?_⟩
        simpa [Pattern.fill, σ] using heL
      obtain ⟨hStep0, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
      change (arrSymStep env _ [] core).closedAt 0 = true at hStep0
      change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
      have hFillL : core.fill σ = core.fill (mkSig2 tTy tL) :=
        Pattern.fill_eq_of_holesBelow hBelow fun i hi => by
          match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
      rw [hFillL] at hRed
      cases hlS_eq : arrSymStep env [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩] [] core with
      | app f1 onePat =>
        cases f1 with
        | app f2 recPat =>
          cases f2 with
          | const c u =>
            rw [hlS_eq] at hLS hStep0 hRed
            simp only [Bool.and_eq_true, beq_iff_eq] at hLS
            rcases hLS with ⟨⟨⟨rfl, rfl⟩, hRecEq⟩, hOneW⟩
            rw [Pattern.beq_eq_true hRecEq] at hRed
            have hOne0 : onePat.closedAt 0 = true := by
              simp only [Pattern.closedAt, Bool.and_eq_true] at hStep0
              exact hStep0.2
            have heOne : EvalTo env maxBytes (onePat.fill σ) (.nat 1) := by
              cases hw1 : symWhnf env 512 [] 128 onePat [] with
              | none => simp [hw1] at hOneW
              | some sv1 =>
                rw [hw1] at hOneW
                cases sv1 with
                | natLit z =>
                  match z with
                  | 1 =>
                    exact symWhnf_sound hσ (fun _ h => by simp at h) hBytes hOne0
                      (fun _ h => by simp at h) hw1
                  | 0 | _ + 2 => simp at hOneW
                | _ => simp at hOneW
            have hFillR : (core.substHoles [(1, .hole 4)]).fill σ = core.fill (mkSig2 tTy tTail) := by
              rw [Pattern.fill_substHoles]
              exact Pattern.fill_eq_of_holesBelow hBelow fun i hi => by
                match i with | 0 => rfl | 1 => rfl | _ + 2 => omega
            have hnbTl : Spec.numBytes tl.length ≤ maxBytes :=
              Nat.le_trans (numBytes_mono (by simp)) hnbCons
            have heRec := ih tTail hTlSpec hnbTl
            dsimp only [Pattern.fill] at hRed
            rw [hFillR] at hRed
            exact hRed.evalTo (evalTo_natAdd heRec heOne (by simpa using hnbCons))
          | _ => rw [hlS_eq] at hLS; simp at hLS
        | _ => rw [hlS_eq] at hLS; simp at hLS
      | _ => rw [hlS_eq] at hLS; simp at hLS
  have hσ₀ := closed_mkSig2 hcTy hList.closed
  obtain ⟨_, hRed₀⟩ := symStepLoop_sound (σ := mkSig2 tTy tList) (assump := []) (stop := [])
    (whnfFuel := 128) hσ₀ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``List.length 1) [.hole 0, .hole 1]) rfl
  have heCore := hCoreSpec xs tList hList hnb
  simpa [Pattern.fill_appList, Pattern.fill, mkSig2] using hRed₀.evalTo heCore

theorem evalListGet_sound {env : Decls} {maxBytes i : Nat}
    {tTy tList tFin tIdx tPf : Spec.Term} {xs : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hCtors : checkArrayCtors env = true)
    (hGet : checkListGet env = true)
    (hcTy : Spec.Term.Closed tTy) (hcFin : Spec.Term.Closed tFin)
    (hcIdx : Spec.Term.Closed tIdx) (hcPf : Spec.Term.Closed tPf)
    (hList : ListSpec env maxBytes xs tList)
    (hlt : i < xs.length)
    (heFin : EvalTo env maxBytes tFin (.ctor ``Fin.mk [tIdx, tPf]))
    (heIdx : EvalTo env maxBytes tIdx (.nat i)) :
    ReducesTo env maxBytes
      (Spec.Term.appList (.const ``List.get 1) [tTy, tList, tFin])
      (xs[i]'hlt) := by
  have hFinCtor : checkCtorInfo env ``Fin.mk ``Fin 0 0 1 2 = true := by
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact hCtors.1.2
  unfold checkListGet at hGet
  simp only [Bool.and_eq_true] at hGet
  rcases hGet with ⟨⟨hBelow, hG0⟩, hGS⟩
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.get 1) [.hole 0, .hole 1, .hole 2])
  have hCore0 : core.closedAt 0 = true :=
    (symStepLoop_sound (σ := fun _ => .stuck) (assump := []) (stop := []) (whnfFuel := 128)
      (fun _ => trivial) (fun _ h => nomatch h) hBytes 128
      (p := Pattern.appList (.const ``List.get 1) [.hole 0, .hole 1, .hole 2]) rfl).1
  have hCoreSpec : ∀ (ys : List Spec.Term) (j : Nat) (tL tF tI tP : Spec.Term)
      (hj : j < ys.length),
      Spec.Term.Closed tF → Spec.Term.Closed tI → Spec.Term.Closed tP →
      ListSpec env maxBytes ys tL →
      EvalTo env maxBytes tF (.ctor ``Fin.mk [tI, tP]) →
      EvalTo env maxBytes tI (.nat j) →
      ReducesTo env maxBytes (core.fill (mkSig3 tTy tL tF)) (ys[j]'hj) := by
    intro ys
    induction ys with
    | nil => intro _ _ _ _ _ hj; exact False.elim (Nat.not_lt_zero _ hj)
    | cons hd tl ih =>
      intro j tL tF tI tP hj hcF hcI hcP ⟨hcL, hcHd, tTail, hTlSpec, heL⟩ heF heI
      cases j with
      | zero =>
        let σ : Nat → Spec.Term := fun
          | 0 => tTy | 1 => tL | 2 => tF | 3 => hd | 4 => tTail
          | 6 => tP | 8 => tI | _ => .stuck
        have hσ : ∀ m, Spec.Term.Closed (σ m) := by
          intro m; dsimp [σ]; split <;>
            first | exact hcTy | exact hcL | exact hcF | exact hcHd
                  | exact hTlSpec.closed | exact hcP | exact hcI | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩,
             ⟨.hole 2, .ctor ``Fin.mk [.hole 8, .hole 6]⟩,
             ⟨.hole 8, .natZero⟩] := by
          intro a ha; simp at ha; rcases ha with rfl | rfl | rfl
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heL⟩
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heF⟩
          · exact heI
        obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
        change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
        rw [Pattern.beq_eq_true hG0] at hRed
        have hFillL : core.fill σ = core.fill (mkSig3 tTy tL tF) :=
          Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
        rw [hFillL] at hRed
        simpa [Pattern.fill, σ] using hRed
      | succ k =>
        let σ : Nat → Spec.Term := fun
          | 0 => tTy | 1 => tL | 2 => tF | 3 => hd | 4 => tTail
          | 6 => tP | 8 => tI | 9 => .lit (.natVal k) | _ => .stuck
        have hσ : ∀ m, Spec.Term.Closed (σ m) := by
          intro m; dsimp [σ]; split <;>
            first | exact hcTy | exact hcL | exact hcF | exact hcHd
                  | exact hTlSpec.closed | exact hcP | exact hcI | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩,
             ⟨.hole 2, .ctor ``Fin.mk [.hole 8, .hole 6]⟩,
             ⟨.hole 8, .natSucc 9⟩] := by
          intro a ha; simp at ha; rcases ha with rfl | rfl | rfl
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heL⟩
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heF⟩
          · exact ⟨k, rfl, heI⟩
        obtain ⟨hStep0, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
        change (arrSymStep env _ [] core).closedAt 0 = true at hStep0
        change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
        have hFillL : core.fill σ = core.fill (mkSig3 tTy tL tF) :=
          Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
        rw [hFillL] at hRed
        cases hgS_eq : arrSymStep env
            [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩,
             ⟨.hole 2, .ctor ``Fin.mk [.hole 8, .hole 6]⟩,
             ⟨.hole 8, .natSucc 9⟩] [] core with
        | app fn finArg =>
          rw [hgS_eq] at hGS hStep0 hRed
          simp only [Bool.and_eq_true] at hGS
          rcases hGS with ⟨hSubEq, hFinPat⟩
          rw [← Pattern.beq_eq_true hSubEq] at hRed
          cases hfa : finArg with
          | app fa1 pfPat =>
            cases fa1 with
            | app fa2 hole9Pat =>
              cases fa2 with
              | app fa3 lenPat =>
                cases fa3 with
                | const c u =>
                  cases hole9Pat with
                  | hole hid =>
                    by_cases h9 : hid = 9
                    · subst h9
                      rw [hfa] at hFinPat hStep0
                      simp only [Bool.and_eq_true, beq_iff_eq] at hFinPat
                      rcases hFinPat with ⟨rfl, rfl⟩
                      simp only [Pattern.closedAt, Bool.and_eq_true] at hStep0
                      have hFinArg0 : finArg.closedAt 0 = true := by
                        rw [hfa]; simp [Pattern.closedAt, hStep0.2.1.1, hStep0.2.2]
                      have hcFin' : Spec.Term.Closed (finArg.fill σ) :=
                        Pattern.fill_closedAt hσ hFinArg0
                      have hcPf' : Spec.Term.Closed (pfPat.fill σ) :=
                        Pattern.fill_closedAt hσ hStep0.2.2
                      have heFin' : EvalTo env maxBytes (finArg.fill σ)
                          (.ctor ``Fin.mk [.lit (.natVal k), pfPat.fill σ]) := by
                        have he := checkCtorInfo_evalTo (maxBytes := maxBytes) hFinCtor
                          (paramTerms := [lenPat.fill σ])
                          (fieldTerms := [.lit (.natVal k), pfPat.fill σ]) rfl rfl
                        simpa [hfa, Pattern.fill, σ, Spec.Term.appList] using he
                      have hFillR : (core.substHoles [(1, .hole 4), (2, finArg)]).fill σ =
                          core.fill (mkSig3 tTy tTail (finArg.fill σ)) := by
                        rw [Pattern.fill_substHoles]
                        exact Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
                          match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
                      rw [hFillR] at hRed
                      have hkLt : k < tl.length := by simp at hj; omega
                      exact hRed.trans (ih k tTail (finArg.fill σ) (.lit (.natVal k)) (pfPat.fill σ)
                        hkLt hcFin' trivial hcPf' hTlSpec heFin' ⟨1, rfl⟩)
                    · rw [hfa] at hFinPat; simp [h9] at hFinPat
                  | _ => rw [hfa] at hFinPat; simp at hFinPat
                | _ => rw [hfa] at hFinPat; simp at hFinPat
              | _ => rw [hfa] at hFinPat; simp at hFinPat
            | _ => rw [hfa] at hFinPat; simp at hFinPat
          | _ => rw [hfa] at hFinPat; simp at hFinPat
        | _ => rw [hgS_eq] at hGS; simp at hGS
  have hσ₀ := closed_mkSig3 hcTy hList.closed hcFin
  obtain ⟨_, hRed₀⟩ := symStepLoop_sound (σ := mkSig3 tTy tList tFin) (assump := []) (stop := [])
    (whnfFuel := 128) hσ₀ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``List.get 1) [.hole 0, .hole 1, .hole 2]) rfl
  have hRedCore := hCoreSpec xs i tList tFin tIdx tPf hlt hcFin hcIdx hcPf hList heFin heIdx
  simpa [Pattern.fill_appList, Pattern.fill, mkSig3] using hRed₀.trans hRedCore

theorem evalListSet_sound {env : Decls} {maxBytes i : Nat}
    {tTy tList tIdx tVal : Spec.Term} {xs : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hCtors : checkArrayCtors env = true)
    (hSet : checkListSet env = true)
    (hcTy : Spec.Term.Closed tTy) (hcIdx : Spec.Term.Closed tIdx) (hcVal : Spec.Term.Closed tVal)
    (hList : ListSpec env maxBytes xs tList)
    (heIdx : EvalTo env maxBytes tIdx (.nat i)) :
    ListSpec env maxBytes (xs.set i tVal)
      (Spec.Term.appList (.const ``List.set 1) [tTy, tList, tIdx, tVal]) := by
  have ⟨hNilCtor, hConsCtor⟩ :
      checkCtorInfo env ``List.nil ``List 1 0 1 0 = true ∧
      checkCtorInfo env ``List.cons ``List 1 1 1 2 = true := by
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact ⟨hCtors.1.1.1.1.1, hCtors.1.1.1.1.2⟩
  unfold checkListSet at hSet
  simp only [Bool.and_eq_true] at hSet
  rcases hSet with ⟨⟨⟨hBelow, hSNil⟩, hS0⟩, hSS⟩
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.set 1) [.hole 0, .hole 1, .hole 2, .hole 3])
  have hCore0 : core.closedAt 0 = true :=
    (symStepLoop_sound (σ := fun _ => .stuck) (assump := []) (stop := []) (whnfFuel := 128)
      (fun _ => trivial) (fun _ h => nomatch h) hBytes 128
      (p := Pattern.appList (.const ``List.set 1) [.hole 0, .hole 1, .hole 2, .hole 3]) rfl).1
  have hCoreSpec : ∀ (ys : List Spec.Term) (j : Nat) (tL tI : Spec.Term),
      Spec.Term.Closed tI → ListSpec env maxBytes ys tL → EvalTo env maxBytes tI (.nat j) →
      ListSpec env maxBytes (ys.set j tVal) (core.fill (mkSig4 tTy tL tI tVal)) := by
    intro ys
    induction ys with
    | nil =>
      intro j tL tI hcI ⟨hcL, heL⟩ _
      let σ := mkSig4 tTy tL tI tVal
      have hσ := closed_mkSig4 hcTy hcL hcI hcVal
      have hAss : AssumptionsHold env maxBytes σ [⟨.hole 1, .ctor ``List.nil []⟩] := by
        intro a ha; simp at ha; subst ha
        exact ⟨(fun _ h => by simp at h), by simpa [Pattern.fill, σ, mkSig4] using heL⟩
      obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
      change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
      rw [Pattern.beq_eq_true hSNil] at hRed
      have heNil := checkCtorInfo_evalTo (maxBytes := maxBytes) hNilCtor
        (paramTerms := [tTy]) (fieldTerms := []) rfl rfl
      simp only [List.set_nil]
      refine ListSpec.of_reducesTo hRed ⟨⟨trivial, hcTy⟩, ?_⟩
      simpa [Pattern.fill, σ, mkSig4, Spec.Term.appList] using heNil
    | cons hd tl ih =>
      intro j tL tI hcI ⟨hcL, hcHd, tTail, hTlSpec, heL⟩ heI
      cases j with
      | zero =>
        let σ : Nat → Spec.Term := fun
          | 0 => tTy | 1 => tL | 2 => tI | 3 => tVal | 4 => hd | 5 => tTail | _ => .stuck
        have hσ : ∀ m, Spec.Term.Closed (σ m) := by
          intro m; dsimp [σ]; split <;>
            first | exact hcTy | exact hcL | exact hcI | exact hcVal
                  | exact hcHd | exact hTlSpec.closed | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 1, .ctor ``List.cons [.hole 4, .hole 5]⟩, ⟨.hole 2, .natZero⟩] := by
          intro a ha; simp at ha; rcases ha with rfl | rfl
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heL⟩
          · exact heI
        obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
        change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
        rw [Pattern.beq_eq_true hS0] at hRed
        have hFillL : core.fill σ = core.fill (mkSig4 tTy tL tI tVal) :=
          Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
        rw [hFillL] at hRed
        have heCons := checkCtorInfo_evalTo (maxBytes := maxBytes) hConsCtor
          (paramTerms := [tTy]) (fieldTerms := [tVal, tTail]) rfl rfl
        refine ListSpec.of_reducesTo hRed ⟨⟨⟨⟨trivial, hcTy⟩, hcVal⟩, hTlSpec.closed⟩,
          hcVal, tTail, hTlSpec, ?_⟩
        simpa [Pattern.fill_appList, Pattern.fill, σ, Spec.Term.appList] using heCons
      | succ k =>
        let σ : Nat → Spec.Term := fun
          | 0 => tTy | 1 => tL | 2 => tI | 3 => tVal
          | 4 => hd | 5 => tTail | 7 => .lit (.natVal k) | _ => .stuck
        have hσ : ∀ m, Spec.Term.Closed (σ m) := by
          intro m; dsimp [σ]; split <;>
            first | exact hcTy | exact hcL | exact hcI | exact hcVal
                  | exact hcHd | exact hTlSpec.closed | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 1, .ctor ``List.cons [.hole 4, .hole 5]⟩, ⟨.hole 2, .natSucc 7⟩] := by
          intro a ha; simp at ha; rcases ha with rfl | rfl
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heL⟩
          · exact ⟨k, rfl, heI⟩
        obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
        change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
        rw [Pattern.beq_eq_true hSS] at hRed
        have hFillL : core.fill σ = core.fill (mkSig4 tTy tL tI tVal) :=
          Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
        have hFillR : (core.substHoles [(1, .hole 5), (2, .hole 7)]).fill σ =
            core.fill (mkSig4 tTy tTail (.lit (.natVal k)) tVal) := by
          rw [Pattern.fill_substHoles]
          exact Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
        rw [hFillL] at hRed
        simp only [Pattern.fill_appList, List.map, Pattern.fill] at hRed
        rw [hFillR] at hRed
        have hSub := ih k tTail (.lit (.natVal k)) trivial hTlSpec ⟨1, rfl⟩
        have heCons := checkCtorInfo_evalTo (maxBytes := maxBytes) hConsCtor
          (paramTerms := [tTy])
          (fieldTerms := [hd, core.fill (mkSig4 tTy tTail (.lit (.natVal k)) tVal)]) rfl rfl
        refine ListSpec.of_reducesTo hRed ⟨⟨⟨⟨trivial, hcTy⟩, hcHd⟩, hSub.closed⟩,
          hcHd, core.fill (mkSig4 tTy tTail (.lit (.natVal k)) tVal), hSub, ?_⟩
        simpa [σ, Spec.Term.appList] using heCons
  have hσ₀ := closed_mkSig4 hcTy hList.closed hcIdx hcVal
  obtain ⟨_, hRed₀⟩ := symStepLoop_sound (σ := mkSig4 tTy tList tIdx tVal) (assump := []) (stop := [])
    (whnfFuel := 128) hσ₀ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``List.set 1) [.hole 0, .hole 1, .hole 2, .hole 3]) rfl
  simpa [Pattern.fill_appList, Pattern.fill, mkSig4] using
    ListSpec.of_reducesTo hRed₀ (hCoreSpec xs i tList tIdx hcIdx hList heIdx)

theorem evalListConcat_sound {env : Decls} {maxBytes : Nat}
    {tTy tList tVal : Spec.Term} {xs : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hCtors : checkArrayCtors env = true)
    (hCat : checkListConcat env = true)
    (hcTy : Spec.Term.Closed tTy) (hcVal : Spec.Term.Closed tVal)
    (hList : ListSpec env maxBytes xs tList) :
    ListSpec env maxBytes (xs ++ [tVal])
      (Spec.Term.appList (.const ``List.concat 1) [tTy, tList, tVal]) := by
  have ⟨hNilCtor, hConsCtor⟩ :
      checkCtorInfo env ``List.nil ``List 1 0 1 0 = true ∧
      checkCtorInfo env ``List.cons ``List 1 1 1 2 = true := by
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact ⟨hCtors.1.1.1.1.1, hCtors.1.1.1.1.2⟩
  unfold checkListConcat at hCat
  simp only [Bool.and_eq_true] at hCat
  rcases hCat with ⟨⟨hBelow, hCNil⟩, hCCons⟩
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.concat 1) [.hole 0, .hole 1, .hole 2])
  have hCore0 : core.closedAt 0 = true :=
    (symStepLoop_sound (σ := fun _ => .stuck) (assump := []) (stop := []) (whnfFuel := 128)
      (fun _ => trivial) (fun _ h => nomatch h) hBytes 128
      (p := Pattern.appList (.const ``List.concat 1) [.hole 0, .hole 1, .hole 2]) rfl).1
  have hCoreSpec : ∀ (ys : List Spec.Term) (tL : Spec.Term),
      ListSpec env maxBytes ys tL →
      ListSpec env maxBytes (ys ++ [tVal]) (core.fill (mkSig3 tTy tL tVal)) := by
    intro ys
    induction ys with
    | nil =>
      intro tL ⟨hcL, heL⟩
      let σ := mkSig3 tTy tL tVal
      have hσ := closed_mkSig3 hcTy hcL hcVal
      have hAss : AssumptionsHold env maxBytes σ [⟨.hole 1, .ctor ``List.nil []⟩] := by
        intro a ha; simp at ha; subst ha
        exact ⟨(fun _ h => by simp at h), by simpa [Pattern.fill, σ, mkSig3] using heL⟩
      obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
      change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
      rw [Pattern.beq_eq_true hCNil] at hRed
      have heNil := checkCtorInfo_evalTo (maxBytes := maxBytes) hNilCtor
        (paramTerms := [tTy]) (fieldTerms := []) rfl rfl
      have hNilSpec : ListSpec env maxBytes [] (.app (.const ``List.nil 1) tTy) :=
        ⟨⟨trivial, hcTy⟩, by simpa [Spec.Term.appList] using heNil⟩
      have heCons := checkCtorInfo_evalTo (maxBytes := maxBytes) hConsCtor
        (paramTerms := [tTy]) (fieldTerms := [tVal, .app (.const ``List.nil 1) tTy]) rfl rfl
      refine ListSpec.of_reducesTo hRed ⟨⟨⟨⟨trivial, hcTy⟩, hcVal⟩, ⟨trivial, hcTy⟩⟩,
        hcVal, .app (.const ``List.nil 1) tTy, hNilSpec, ?_⟩
      simpa [Pattern.fill_appList, Pattern.fill, σ, mkSig3, Spec.Term.appList] using heCons
    | cons hd tl ih =>
      intro tL ⟨hcL, hcHd, tTail, hTlSpec, heL⟩
      let σ : Nat → Spec.Term := fun
        | 0 => tTy | 1 => tL | 2 => tVal | 3 => hd | 4 => tTail | _ => .stuck
      have hσ : ∀ m, Spec.Term.Closed (σ m) := by
        intro m; dsimp [σ]; split <;>
          first | exact hcTy | exact hcL | exact hcVal | exact hcHd | exact hTlSpec.closed | trivial
      have hAss : AssumptionsHold env maxBytes σ
          [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩] := by
        intro a ha; simp at ha; subst ha
        exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
          by simpa [Pattern.fill, σ] using heL⟩
      obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
      change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
      rw [Pattern.beq_eq_true hCCons] at hRed
      have hFillL : core.fill σ = core.fill (mkSig3 tTy tL tVal) :=
        Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
          match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      have hFillR : (core.substHoles [(1, .hole 4)]).fill σ = core.fill (mkSig3 tTy tTail tVal) := by
        rw [Pattern.fill_substHoles]
        exact Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
          match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
      rw [hFillL] at hRed
      simp only [Pattern.fill_appList, List.map, Pattern.fill] at hRed
      rw [hFillR] at hRed
      have hSub := ih tTail hTlSpec
      have heCons := checkCtorInfo_evalTo (maxBytes := maxBytes) hConsCtor
        (paramTerms := [tTy])
        (fieldTerms := [hd, core.fill (mkSig3 tTy tTail tVal)]) rfl rfl
      refine ListSpec.of_reducesTo hRed ⟨⟨⟨⟨trivial, hcTy⟩, hcHd⟩, hSub.closed⟩,
        hcHd, core.fill (mkSig3 tTy tTail tVal), hSub, ?_⟩
      simpa [σ, Spec.Term.appList] using heCons
  have hσ₀ := closed_mkSig3 hcTy hList.closed hcVal
  obtain ⟨_, hRed₀⟩ := symStepLoop_sound (σ := mkSig3 tTy tList tVal) (assump := []) (stop := [])
    (whnfFuel := 128) hσ₀ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``List.concat 1) [.hole 0, .hole 1, .hole 2]) rfl
  simpa [Pattern.fill_appList, Pattern.fill, mkSig3] using
    ListSpec.of_reducesTo hRed₀ (hCoreSpec xs tList hList)

theorem evalListDropLast_sound {env : Decls} {maxBytes : Nat}
    {tTy tList : Spec.Term} {xs : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hCtors : checkArrayCtors env = true)
    (hDrop : checkListDropLast env = true)
    (hcTy : Spec.Term.Closed tTy)
    (hList : ListSpec env maxBytes xs tList) :
    ListSpec env maxBytes xs.dropLast
      (Spec.Term.appList (.const ``List.dropLast 1) [tTy, tList]) := by
  have ⟨hNilCtor, hConsCtor⟩ :
      checkCtorInfo env ``List.nil ``List 1 0 1 0 = true ∧
      checkCtorInfo env ``List.cons ``List 1 1 1 2 = true := by
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact ⟨hCtors.1.1.1.1.1, hCtors.1.1.1.1.2⟩
  unfold checkListDropLast at hDrop
  simp only [Bool.and_eq_true] at hDrop
  rcases hDrop with ⟨⟨⟨hBelow, hDNil⟩, hDOne⟩, hDTwo⟩
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``List.dropLast 1) [.hole 0, .hole 1])
  have hCore0 : core.closedAt 0 = true :=
    (symStepLoop_sound (σ := fun _ => .stuck) (assump := []) (stop := []) (whnfFuel := 128)
      (fun _ => trivial) (fun _ h => nomatch h) hBytes 128
      (p := Pattern.appList (.const ``List.dropLast 1) [.hole 0, .hole 1]) rfl).1
  have hCoreSpec : ∀ (ys : List Spec.Term) (tL : Spec.Term),
      ListSpec env maxBytes ys tL →
      ListSpec env maxBytes ys.dropLast (core.fill (mkSig2 tTy tL)) := by
    intro ys
    induction ys with
    | nil =>
      intro tL ⟨hcL, heL⟩
      let σ := mkSig2 tTy tL
      have hσ := closed_mkSig2 hcTy hcL
      have hAss : AssumptionsHold env maxBytes σ [⟨.hole 1, .ctor ``List.nil []⟩] := by
        intro a ha; simp at ha; subst ha
        exact ⟨(fun _ h => by simp at h), by simpa [Pattern.fill, σ, mkSig2] using heL⟩
      obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
      change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
      rw [Pattern.beq_eq_true hDNil] at hRed
      have heNil := checkCtorInfo_evalTo (maxBytes := maxBytes) hNilCtor
        (paramTerms := [tTy]) (fieldTerms := []) rfl rfl
      refine ListSpec.of_reducesTo hRed ⟨⟨trivial, hcTy⟩, ?_⟩
      simpa [Pattern.fill, σ, mkSig2, Spec.Term.appList] using heNil
    | cons hd tl ih =>
      intro tL ⟨hcL, hcHd, tTail, hTlSpec, heL⟩
      cases tl with
      | nil =>
        obtain ⟨hcTail, heTail⟩ := hTlSpec
        let σ : Nat → Spec.Term := fun
          | 0 => tTy | 1 => tL | 3 => hd | 4 => tTail | _ => .stuck
        have hσ : ∀ m, Spec.Term.Closed (σ m) := by
          intro m; dsimp [σ]; split <;>
            first | exact hcTy | exact hcL | exact hcHd | exact hcTail | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩,
             ⟨.hole 4, .ctor ``List.nil []⟩] := by
          intro a ha; simp at ha; rcases ha with rfl | rfl
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heL⟩
          · exact ⟨(fun _ h => by simp at h), by simpa [Pattern.fill, σ] using heTail⟩
        obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
        change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
        rw [Pattern.beq_eq_true hDOne] at hRed
        have hFillL : core.fill σ = core.fill (mkSig2 tTy tL) :=
          Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | _ + 2 => omega
        rw [hFillL] at hRed
        have heNil := checkCtorInfo_evalTo (maxBytes := maxBytes) hNilCtor
          (paramTerms := [tTy]) (fieldTerms := []) rfl rfl
        refine ListSpec.of_reducesTo hRed ⟨⟨trivial, hcTy⟩, ?_⟩
        simpa [Pattern.fill, σ, Spec.Term.appList] using heNil
      | cons hd2 tl2 =>
        have ⟨hcTail, hcHd2, tTail2, hTl2Spec, heTail⟩ := hTlSpec
        let σ : Nat → Spec.Term := fun
          | 0 => tTy | 1 => tL | 3 => hd | 4 => tTail | 5 => hd2 | 6 => tTail2 | _ => .stuck
        have hσ : ∀ m, Spec.Term.Closed (σ m) := by
          intro m; dsimp [σ]; split <;>
            first | exact hcTy | exact hcL | exact hcHd | exact hcTail
                  | exact hcHd2 | exact hTl2Spec.closed | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 1, .ctor ``List.cons [.hole 3, .hole 4]⟩,
             ⟨.hole 4, .ctor ``List.cons [.hole 5, .hole 6]⟩] := by
          intro a ha; simp at ha; rcases ha with rfl | rfl
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heL⟩
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heTail⟩
        obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
        change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
        rw [Pattern.beq_eq_true hDTwo] at hRed
        have hFillL : core.fill σ = core.fill (mkSig2 tTy tL) :=
          Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | _ + 2 => omega
        have hFillR : (core.substHoles [(1, .hole 4)]).fill σ = core.fill (mkSig2 tTy tTail) := by
          rw [Pattern.fill_substHoles]
          exact Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | _ + 2 => omega
        rw [hFillL] at hRed
        simp only [Pattern.fill_appList, List.map, Pattern.fill] at hRed
        rw [hFillR] at hRed
        have hSub := ih tTail hTlSpec
        have heCons := checkCtorInfo_evalTo (maxBytes := maxBytes) hConsCtor
          (paramTerms := [tTy])
          (fieldTerms := [hd, core.fill (mkSig2 tTy tTail)]) rfl rfl
        refine ListSpec.of_reducesTo hRed ⟨⟨⟨⟨trivial, hcTy⟩, hcHd⟩, hSub.closed⟩,
          hcHd, core.fill (mkSig2 tTy tTail), hSub, ?_⟩
        simpa [σ, Spec.Term.appList] using heCons
  have hσ₀ := closed_mkSig2 hcTy hList.closed
  obtain ⟨_, hRed₀⟩ := symStepLoop_sound (σ := mkSig2 tTy tList) (assump := []) (stop := [])
    (whnfFuel := 128) hσ₀ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``List.dropLast 1) [.hole 0, .hole 1]) rfl
  simpa [Pattern.fill_appList, Pattern.fill, mkSig2] using
    ListSpec.of_reducesTo hRed₀ (hCoreSpec xs tList hList)

theorem evalByteArrayGo_sound {env : Decls} {maxBytes j n : Nat}
    {tList tIdx : Spec.Term} {xs : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hGo : checkByteArrayGo env = true)
    (hcIdx : Spec.Term.Closed tIdx)
    (hList : ListSpec env maxBytes xs tList)
    (heIdx : EvalTo env maxBytes tIdx (.nat j))
    (hElem : (xs.length ≤ j ∧ n = 0) ∨
      ∃ hlt : j < xs.length, WordSpec env maxBytes .u8 n (xs[j]'hlt)) :
    EvalTo env maxBytes (Spec.Term.appList (.const ``ByteArray.getAsNat!.go 0) [tList, tIdx])
      (.nat n) := by
  unfold checkByteArrayGo at hGo
  simp only [Bool.and_eq_true] at hGo
  rcases hGo with ⟨⟨⟨hBelow, hBNil⟩, hB0⟩, hBS⟩
  let core := arrSymStep env [] []
    (Pattern.appList (.const ``ByteArray.getAsNat!.go 0) [.hole 1, .hole 2])
  have hCore0 : core.closedAt 0 = true :=
    (symStepLoop_sound (σ := fun _ => .stuck) (assump := []) (stop := []) (whnfFuel := 128)
      (fun _ => trivial) (fun _ h => nomatch h) hBytes 128
      (p := Pattern.appList (.const ``ByteArray.getAsNat!.go 0) [.hole 1, .hole 2]) rfl).1
  have hCoreSpec : ∀ (ys : List Spec.Term) (idx : Nat) (tL tI : Spec.Term),
      Spec.Term.Closed tI → ListSpec env maxBytes ys tL → EvalTo env maxBytes tI (.nat idx) →
      ((ys.length ≤ idx ∧ n = 0) ∨
        ∃ hlt : idx < ys.length, WordSpec env maxBytes .u8 n (ys[idx]'hlt)) →
      EvalTo env maxBytes (core.fill (mkSig3 .stuck tL tI)) (.nat n) := by
    intro ys
    induction ys with
    | nil =>
      intro idx tL tI hcI ⟨hcL, heL⟩ _ hCase
      rcases hCase with ⟨_, rfl⟩ | ⟨hlt, _⟩
      · let σ := mkSig3 .stuck tL tI
        have hσ := closed_mkSig3 (t0 := .stuck) trivial hcL hcI
        have hAss : AssumptionsHold env maxBytes σ [⟨.hole 1, .ctor ``List.nil []⟩] := by
          intro a ha; simp at ha; subst ha
          exact ⟨(fun _ h => by simp at h), by simpa [Pattern.fill, σ, mkSig3] using heL⟩
        cases hw : symWhnf env 512 [⟨.hole 1, .ctor ``List.nil []⟩] 128 core [] with
        | none =>
          have hBNil' : (symWhnf env 512 [⟨.hole 1, .ctor ``List.nil []⟩] 128 core [] matches some (.natLit 0)) = true := hBNil
          rw [hw] at hBNil'; contradiction
        | some sv =>
          have hBNil' : (symWhnf env 512 [⟨.hole 1, .ctor ``List.nil []⟩] 128 core [] matches some (.natLit 0)) = true := hBNil
          rw [hw] at hBNil'
          cases sv with
          | natLit z =>
            cases z with
            | zero => exact symWhnf_sound hσ hAss hBytes hCore0 (fun _ h => by simp at h) hw
            | succ _ => simp at hBNil'
          | _ => simp at hBNil'
      · exact False.elim (Nat.not_lt_zero _ hlt)
    | cons hd tl ih =>
      intro idx tL tI hcI ⟨hcL, hcHd, tTail, hTlSpec, heL⟩ heI hCase
      cases idx with
      | zero =>
        rcases hCase with ⟨hle, _⟩ | ⟨_, hWord⟩
        · simp at hle
        · obtain ⟨slot, hSlotC, hSlot10, heSlot3, hSlotAss⟩ :=
            exists_wordSlot 10 3 (by decide) hWord
          let σ : Nat → Spec.Term := fun m =>
            if m == 0 then .stuck
            else if m == 1 then tL
            else if m == 2 then tI
            else if m == 5 then tTail
            else slot m
          have hσ : ∀ m, Spec.Term.Closed (σ m) := by
            intro m; dsimp [σ]
            repeat (first | split | exact hcL | exact hcI | exact hTlSpec.closed | exact hSlotC _ | trivial)
          have hAss1 : AssumptionsHold env maxBytes σ
              [⟨.hole 1, .ctor ``List.cons [.hole 10, .hole 5]⟩, ⟨.hole 2, .natZero⟩] := by
            intro a ha; simp at ha; rcases ha with rfl | rfl
            · refine ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl, ?_⟩
              have h10 : σ 10 = hd := by simp [σ, hSlot10]
              have h5 : σ 5 = tTail := by simp [σ]
              have h1 : σ 1 = tL := by simp [σ]
              simpa [Pattern.fill, h1, h10, h5] using heL
            · have h2 : σ 2 = tI := rfl
              dsimp only [SymVal.Holds, Pattern.fill]
              rwa [h2]
          have hAss2 : AssumptionsHold env maxBytes σ (wordAssumptions .u8 10 3) :=
            hSlotAss σ (by simp [σ]) (fun m _ => by
              have hne1 : 10 + m ≠ 1 := by omega
              have hne2 : 10 + m ≠ 2 := by omega
              have hne5 : 10 + m ≠ 5 := by omega
              simp [σ, hne1, hne2, hne5])
          obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128)
            hσ (hAss1.append hAss2) hBytes 128 hCore0
          change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
          rw [Pattern.beq_eq_true hB0] at hRed
          have hFillL : core.fill σ = core.fill (mkSig3 .stuck tL tI) :=
            Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
              match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
          rw [hFillL] at hRed
          have he3 : EvalTo env maxBytes (σ 3) (.nat n) := by simpa [σ] using heSlot3
          exact hRed.evalTo he3
      | succ k =>
        let σ : Nat → Spec.Term := fun
          | 0 => .stuck | 1 => tL | 2 => tI | 5 => tTail
          | 7 => .lit (.natVal k) | 10 => hd | _ => .stuck
        have hσ : ∀ m, Spec.Term.Closed (σ m) := by
          intro m; dsimp [σ]; split <;>
            first | exact hcL | exact hcI | exact hTlSpec.closed | exact hcHd | trivial
        have hAss : AssumptionsHold env maxBytes σ
            [⟨.hole 1, .ctor ``List.cons [.hole 10, .hole 5]⟩, ⟨.hole 2, .natSucc 7⟩] := by
          intro a ha; simp at ha; rcases ha with rfl | rfl
          · exact ⟨fun q hq => by simp at hq; rcases hq with rfl | rfl <;> rfl,
              by simpa [Pattern.fill, σ] using heL⟩
          · exact ⟨k, rfl, heI⟩
        obtain ⟨_, hRed⟩ := symStepLoop_sound (stop := []) (whnfFuel := 128) hσ hAss hBytes 128 hCore0
        change ReducesTo _ _ _ ((arrSymStep env _ [] core).fill σ) at hRed
        rw [Pattern.beq_eq_true hBS] at hRed
        have hFillL : core.fill σ = core.fill (mkSig3 .stuck tL tI) :=
          Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
        have hFillR : (core.substHoles [(1, .hole 5), (2, .hole 7)]).fill σ =
            core.fill (mkSig3 .stuck tTail (.lit (.natVal k))) := by
          rw [Pattern.fill_substHoles]
          exact Pattern.fill_eq_of_holesBelow hBelow fun m hm => by
            match m with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
        rw [hFillL, hFillR] at hRed
        have hSubCase : (tl.length ≤ k ∧ n = 0) ∨
            ∃ hlt' : k < tl.length, WordSpec env maxBytes .u8 n (tl[k]'hlt') := by
          rcases hCase with ⟨hle, hn0⟩ | ⟨hlt, hW⟩
          · exact .inl ⟨by simp at hle; omega, hn0⟩
          · exact .inr ⟨by simp at hlt; omega, hW⟩
        exact hRed.evalTo (ih k tTail (.lit (.natVal k)) trivial hTlSpec ⟨1, rfl⟩ hSubCase)
  have hσ₀ := closed_mkSig3 (t0 := .stuck) trivial hList.closed hcIdx
  obtain ⟨_, hRed₀⟩ := symStepLoop_sound (σ := mkSig3 .stuck tList tIdx) (assump := []) (stop := [])
    (whnfFuel := 128) hσ₀ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``ByteArray.getAsNat!.go 0) [.hole 1, .hole 2]) rfl
  simpa [Pattern.fill_appList, Pattern.fill, mkSig3] using
    hRed₀.evalTo (hCoreSpec xs j tList tIdx hcIdx hList heIdx hElem)

/-! ### `ArrayEntry` / `byteArrayEntry?` tables and soundness -/

structure ArrayEntry where
  op       : ArrayOp
  arity    : Nat
  keepMask : List Bool

def arrayEntry? : Name → Option ArrayEntry
  | ``Array.mkEmpty           => some ⟨.mkEmpty, 2, [false, true]⟩
  | ``Array.emptyWithCapacity => some ⟨.mkEmpty, 2, [false, true]⟩
  | ``Array.replicate         => some ⟨.replicate, 3, [false, true, true]⟩
  | ``Array.size              => some ⟨.size, 2, [false, true]⟩
  | ``Array.getInternal       => some ⟨.getInternal, 4, [false, true, true, false]⟩
  | ``Array.set               => some ⟨.set, 5, [false, true, true, true, false]⟩
  | ``Array.setIfInBounds     => some ⟨.set, 4, [false, true, true, true]⟩
  | ``Array.set!              => some ⟨.set, 4, [false, true, true, true]⟩
  | ``Array.push              => some ⟨.push, 3, [false, true, true]⟩
  | ``Array.pop               => some ⟨.pop, 2, [false, true]⟩
  | ``Array.swap              => some ⟨.swap, 6, [false, true, true, true, false, false]⟩
  | ``Array.swapIfInBounds    => some ⟨.swapIfInBounds, 4, [false, true, true, true]⟩
  | _                         => none

def byteArrayEntry? : Name → Option ArrayEntry
  | ``ByteArray.size      => some ⟨.byteArraySize, 1, [true]⟩
  | ``ByteArray.getAsNat! => some ⟨.byteArrayGetAsNat, 2, [true, true]⟩
  | _                     => none

theorem unpack1ValRep {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vals : Array Value} {t0 : Spec.Term}
    (hRep : EnvRep cfg k W vals [t0]) :
    ∃ v0, vals = #[v0] ∧ ValRep cfg k W v0 t0 := by
  rcases vals with ⟨l⟩
  have hlen : l.length = 1 := hRep.1
  match l, hlen with
  | [v0], _ => exact ⟨v0, rfl, hRep.2 0 (by simp) (by simp)⟩

theorem unpack2ValReps {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vals : Array Value} {t0 t1 : Spec.Term}
    (hRep : EnvRep cfg k W vals [t0, t1]) :
    ∃ v0 v1, vals = #[v0, v1] ∧ ValRep cfg k W v0 t0 ∧ ValRep cfg k W v1 t1 := by
  rcases vals with ⟨l⟩
  have hlen : l.length = 2 := hRep.1
  match l, hlen with
  | [v0, v1], _ =>
    exact ⟨v0, v1, rfl, hRep.2 0 (by simp) (by simp), hRep.2 1 (by simp) (by simp)⟩

theorem unpack3ValReps {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vals : Array Value} {t0 t1 t2 : Spec.Term}
    (hRep : EnvRep cfg k W vals [t0, t1, t2]) :
    ∃ v0 v1 v2, vals = #[v0, v1, v2] ∧
      ValRep cfg k W v0 t0 ∧ ValRep cfg k W v1 t1 ∧ ValRep cfg k W v2 t2 := by
  rcases vals with ⟨l⟩
  have hlen : l.length = 3 := hRep.1
  match l, hlen with
  | [v0, v1, v2], _ =>
    exact ⟨v0, v1, v2, rfl,
      hRep.2 0 (by simp) (by simp),
      hRep.2 1 (by simp) (by simp),
      hRep.2 2 (by simp) (by simp)⟩

theorem arraysCheckNatVal_eq {limit n : Nat} {v : Value}
    (h : Arrays.checkNatVal limit n = some v) :
    v = .nat n ∧ Spec.numBytes n ≤ limit := by
  unfold Arrays.checkNatVal at h
  split at h <;> simp at h
  next hnb => subst h; exact ⟨rfl, hnb⟩

theorem evalArraySizeTerm_sound {env : Decls} {maxBytes : Nat}
    {tTy tArr tList : Spec.Term} {elemTerms : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hProj : checkArrayProjections env = true)
    (hLen : checkListLength env = true)
    (hSimple : checkArraySimpleWrappers env = true)
    (hcTy : Spec.Term.Closed tTy) (hcArr : Spec.Term.Closed tArr)
    (heArr : EvalTo env maxBytes tArr (.ctor ``Array.mk [tList]))
    (hList : ListSpec env maxBytes elemTerms tList)
    (hnb : Spec.numBytes elemTerms.length ≤ maxBytes) :
    EvalTo env maxBytes (Spec.Term.appList (.const ``Array.size 1) [tTy, tArr])
      (.nat elemTerms.length) := by
  have hSzStep : arrSymStep env [] [``List.length, ``Array.toList]
      (Pattern.appList (.const ``Array.size 1) [.hole 0, .hole 1]) ==
      Pattern.appList (.const ``List.length 1)
        [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1]] := by
    unfold checkArraySimpleWrappers at hSimple
    simp only [Bool.and_eq_true] at hSimple
    exact hSimple.1.1.1.1.2
  let σ := mkSig2 tTy tArr
  have hσ := closed_mkSig2 hcTy hcArr
  obtain ⟨_, hRed⟩ := symStepLoop_sound (assump := []) (stop := [``List.length, ``Array.toList])
    (whnfFuel := 128) hσ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``Array.size 1) [.hole 0, .hole 1]) rfl
  change ReducesTo _ _ _ ((arrSymStep env [] _ _).fill σ) at hRed
  rw [Pattern.beq_eq_true hSzStep] at hRed
  simp only [Pattern.fill_appList, List.map, Pattern.fill, σ, mkSig2] at hRed
  have hRedTL := reducesTo_arrayToList hBytes hProj hcTy hcArr hList.closed heArr
  have hList' := ListSpec.of_reducesTo hRedTL hList
  exact hRed.evalTo (evalListLength_sound hBytes hLen hcTy hList' hnb)

theorem evalArrayGetInternalTerm_sound {env : Decls} {maxBytes i : Nat}
    {tTy tArr tIdx tPf tList : Spec.Term} {elemTerms : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hCtors : checkArrayCtors env = true)
    (hProj : checkArrayProjections env = true)
    (hGet : checkListGet env = true)
    (hSimple : checkArraySimpleWrappers env = true)
    (hcTy : Spec.Term.Closed tTy) (hcArr : Spec.Term.Closed tArr)
    (hcIdx : Spec.Term.Closed tIdx) (hcPf : Spec.Term.Closed tPf)
    (heArr : EvalTo env maxBytes tArr (.ctor ``Array.mk [tList]))
    (hList : ListSpec env maxBytes elemTerms tList)
    (hlt : i < elemTerms.length)
    (heIdx : EvalTo env maxBytes tIdx (.nat i)) :
    ReducesTo env maxBytes
      (Spec.Term.appList (.const ``Array.getInternal 1) [tTy, tArr, tIdx, tPf])
      (elemTerms[i]'hlt) := by
  have hFinCtor : checkCtorInfo env ``Fin.mk ``Fin 0 0 1 2 = true := by
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact hCtors.1.2
  have hGetStep : arrSymStep env [] [``List.get, ``List.length, ``Array.toList]
      (Pattern.appList (.const ``Array.getInternal 1) [.hole 0, .hole 1, .hole 2, .hole 3]) ==
      Pattern.appList (.const ``List.get 1)
        [.hole 0,
         Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1],
         Pattern.appList (.const ``Fin.mk 0)
           [Pattern.appList (.const ``List.length 1)
              [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1]],
            .hole 2, .hole 3]] := by
    unfold checkArraySimpleWrappers at hSimple
    simp only [Bool.and_eq_true] at hSimple
    exact hSimple.1.1.1.2
  let σ := mkSig4 tTy tArr tIdx tPf
  have hσ := closed_mkSig4 hcTy hcArr hcIdx hcPf
  obtain ⟨_, hRed⟩ := symStepLoop_sound (assump := [])
    (stop := [``List.get, ``List.length, ``Array.toList])
    (whnfFuel := 128) hσ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``Array.getInternal 1) [.hole 0, .hole 1, .hole 2, .hole 3]) rfl
  change ReducesTo _ _ _ ((arrSymStep env [] _ _).fill σ) at hRed
  rw [Pattern.beq_eq_true hGetStep] at hRed
  simp only [Pattern.fill_appList, List.map, Pattern.fill, σ, mkSig4] at hRed
  let tTL := Spec.Term.appList (.const ``Array.toList 1) [tTy, tArr]
  let tLen := Spec.Term.appList (.const ``List.length 1) [tTy, tTL]
  let tFin := Spec.Term.appList (.const ``Fin.mk 0) [tLen, tIdx, tPf]
  have hcTL : Spec.Term.Closed tTL := ⟨⟨trivial, hcTy⟩, hcArr⟩
  have hcLen : Spec.Term.Closed tLen := ⟨⟨trivial, hcTy⟩, hcTL⟩
  have hcFin : Spec.Term.Closed tFin := ⟨⟨⟨trivial, hcLen⟩, hcIdx⟩, hcPf⟩
  have hList' := ListSpec.of_reducesTo
    (reducesTo_arrayToList hBytes hProj hcTy hcArr hList.closed heArr) hList
  have heFin := checkCtorInfo_evalTo (maxBytes := maxBytes) hFinCtor
    (paramTerms := [tLen]) (fieldTerms := [tIdx, tPf]) rfl rfl
  exact hRed.trans (evalListGet_sound hBytes hCtors hGet hcTy hcFin hcIdx hcPf
    hList' hlt (by simpa [tFin, Spec.Term.appList] using heFin) heIdx)

theorem evalArraySetTerm_sound {env : Decls} {maxBytes i : Nat}
    {tTy tArr tIdx tVal tPf tList : Spec.Term} {elemTerms : List Spec.Term}
    (hBytes : 512 ≤ maxBytes)
    (hCtors : checkArrayCtors env = true)
    (hProj : checkArrayProjections env = true)
    (hSet : checkListSet env = true)
    (hSimple : checkArraySimpleWrappers env = true)
    (hcTy : Spec.Term.Closed tTy) (hcArr : Spec.Term.Closed tArr)
    (hcIdx : Spec.Term.Closed tIdx) (hcVal : Spec.Term.Closed tVal) (hcPf : Spec.Term.Closed tPf)
    (heArr : EvalTo env maxBytes tArr (.ctor ``Array.mk [tList]))
    (hList : ListSpec env maxBytes elemTerms tList)
    (heIdx : EvalTo env maxBytes tIdx (.nat i)) :
    ∃ tList',
      EvalTo env maxBytes
        (Spec.Term.appList (.const ``Array.set 1) [tTy, tArr, tIdx, tVal, tPf])
        (.ctor ``Array.mk [tList']) ∧
      ListSpec env maxBytes (elemTerms.set i tVal) tList' := by
  have hArrCtor : checkCtorInfo env ``Array.mk ``Array 1 0 1 1 = true := by
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact hCtors.1.1.1.2
  have hSetStep : arrSymStep env [] [``List.set, ``Array.toList]
      (Pattern.appList (.const ``Array.set 1) [.hole 0, .hole 1, .hole 2, .hole 3, .hole 4]) ==
      Pattern.appList (.const ``Array.mk 1)
        [.hole 0, Pattern.appList (.const ``List.set 1)
          [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1], .hole 2, .hole 3]] := by
    unfold checkArraySimpleWrappers at hSimple
    simp only [Bool.and_eq_true] at hSimple
    exact hSimple.1.1.2
  let σ : Nat → Spec.Term := fun
    | 0 => tTy | 1 => tArr | 2 => tIdx | 3 => tVal | 4 => tPf | _ => .stuck
  have hσ : ∀ m, Spec.Term.Closed (σ m) := by
    intro m; dsimp [σ]; split <;>
      first | exact hcTy | exact hcArr | exact hcIdx | exact hcVal | exact hcPf | trivial
  obtain ⟨_, hRed⟩ := symStepLoop_sound (assump := []) (stop := [``List.set, ``Array.toList])
    (whnfFuel := 128) hσ (fun _ h => nomatch h) hBytes 128
    (p := Pattern.appList (.const ``Array.set 1) [.hole 0, .hole 1, .hole 2, .hole 3, .hole 4]) rfl
  change ReducesTo _ _ _ ((arrSymStep env [] _ _).fill σ) at hRed
  rw [Pattern.beq_eq_true hSetStep] at hRed
  simp only [Pattern.fill_appList, List.map, Pattern.fill, σ] at hRed
  let tTL := Spec.Term.appList (.const ``Array.toList 1) [tTy, tArr]
  let tList' := Spec.Term.appList (.const ``List.set 1) [tTy, tTL, tIdx, tVal]
  have hListTL := ListSpec.of_reducesTo
    (reducesTo_arrayToList hBytes hProj hcTy hcArr hList.closed heArr) hList
  have hSetSpec := evalListSet_sound hBytes hCtors hSet hcTy hcIdx hcVal hListTL heIdx
  have heMk := checkCtorInfo_evalTo (maxBytes := maxBytes) hArrCtor
    (paramTerms := [tTy]) (fieldTerms := [tList']) rfl rfl
  exact ⟨tList', hRed.evalTo (by simpa [tList', tTL, Spec.Term.appList] using heMk), hSetSpec⟩

theorem evalArraySetValRep {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {xs : PArray Value} {i : Nat} {vVal : Value}
    {tGoal tList' tVal : Spec.Term} {elemTerms : List Spec.Term}
    (hcGoal : Spec.Term.Closed tGoal)
    (hwf : xs.WF)
    (heGoal : EvalTo cfg.env cfg.maxBytes tGoal (.ctor ``Array.mk [tList']))
    (hSetSpec : ListSpec cfg.env cfg.maxBytes (elemTerms.set i tVal) tList')
    (hlen : elemTerms.length = xs.toList.length)
    (hElems : ∀ (m : Nat) (hm : m < xs.toList.length) (htm : m < elemTerms.length),
      ValRep cfg k W xs.toList[m] elemTerms[m])
    (hVal : ValRep cfg k W vVal tVal) :
    ValRep cfg k W (.array false (xs.set i vVal)) tGoal := by
  unfold ValRep
  refine ⟨hcGoal, PArray.wf_set hwf, tList', elemTerms.set i tVal, heGoal, hSetSpec,
    by simp [PArray.toList_set hwf, hlen], fun m hm htm => ?_⟩
  have hmL : m < xs.toList.length := by simpa [PArray.toList_set hwf] using hm
  have htmL : m < elemTerms.length := by omega
  have hV : (xs.set i vVal).toList[m]'hm = (xs.toList.set i vVal)[m]'(by simpa using hmL) := by
    simp [PArray.toList_set hwf]
  dsimp only
  rw [hV, List.getElem_set, List.getElem_set]
  split
  · exact hVal
  · exact hElems m hmL htmL

theorem evalArraySwapTerm_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {xs : PArray Value} {i j : Nat}
    {tTy tArr tI tJ tHi tHj tList : Spec.Term} {elemTerms : List Spec.Term}
    (hBytes : 512 ≤ cfg.maxBytes)
    (hCtors : checkArrayCtors cfg.env = true)
    (hProj : checkArrayProjections cfg.env = true)
    (hGet : checkListGet cfg.env = true)
    (hSet : checkListSet cfg.env = true)
    (hSimple : checkArraySimpleWrappers cfg.env = true)
    (hSetSwap : checkArraySetIfAndSwap cfg.env = true)
    (hcTy : Spec.Term.Closed tTy) (hcArr : Spec.Term.Closed tArr)
    (hcI : Spec.Term.Closed tI) (hcJ : Spec.Term.Closed tJ)
    (hcHi : Spec.Term.Closed tHi) (hcHj : Spec.Term.Closed tHj)
    (hwf : xs.WF)
    (heArr : EvalTo cfg.env cfg.maxBytes tArr (.ctor ``Array.mk [tList]))
    (hList : ListSpec cfg.env cfg.maxBytes elemTerms tList)
    (hlen : elemTerms.length = xs.toList.length)
    (hElems : ∀ (m : Nat) (hm : m < xs.toList.length) (htm : m < elemTerms.length),
      ValRep cfg k W xs.toList[m] elemTerms[m])
    (heI : EvalTo cfg.env cfg.maxBytes tI (.nat i))
    (heJ : EvalTo cfg.env cfg.maxBytes tJ (.nat j))
    (hiLt : i < xs.toList.length)
    (hjLt : j < xs.toList.length) :
    ValRep cfg k W (.array false (xs.swap i j))
      (Spec.Term.appList (.const ``Array.swap 1) [tTy, tArr, tI, tJ, tHi, tHj]) := by
  have hSetSwap' := hSetSwap
  unfold checkArraySetIfAndSwap at hSetSwap'
  simp only [Bool.and_eq_true] at hSetSwap'
  have hSwapChk := hSetSwap'.1.1.1.2
  let σ : Nat → Spec.Term := fun
    | 0 => tTy | 1 => tArr | 2 => tI | 3 => tJ | 4 => tHi | 5 => tHj | _ => .stuck
  have hσ : ∀ m, Spec.Term.Closed (σ m) := by
    intro m; dsimp [σ]; split <;>
      first | exact hcTy | exact hcArr | exact hcI | exact hcJ | exact hcHi | exact hcHj | trivial
  let swapPat := Pattern.appList (.const ``Array.swap 1)
    [.hole 0, .hole 1, .hole 2, .hole 3, .hole 4, .hole 5]
  obtain ⟨hStep0, hRed⟩ := symStepLoop_sound (assump := [])
    (stop := [``Array.set, ``Array.getInternal])
    (whnfFuel := 128) hσ (fun _ h => nomatch h) hBytes 128 (p := swapPat) rfl
  change (arrSymStep cfg.env [] _ swapPat).closedAt 0 = true at hStep0
  change ReducesTo _ _ _ ((arrSymStep cfg.env [] _ swapPat).fill σ) at hRed
  generalize hsp : arrSymStep cfg.env [] [``Array.set, ``Array.getInternal] swapPat = sp at hSwapChk hStep0 hRed
  revert hStep0 hRed
  split at hSwapChk <;> try contradiction
  next c1 u1 c2 u2 getJ pf1 getI pf2 =>
      intro hStep0 hRed
      simp only [Bool.and_eq_true, beq_iff_eq] at hSwapChk
      rcases hSwapChk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hGetsChk⟩
      simp only [Pattern.closedAt, Bool.and_eq_true] at hStep0
      have hGetJ0 : getJ.closedAt 0 = true := hStep0.1.1.1.2.1.2
      have hPf10 : pf1.closedAt 0 = true := hStep0.1.1.1.2.2
      have hGetI0 : getI.closedAt 0 = true := hStep0.1.2
      have hPf20 : pf2.closedAt 0 = true := hStep0.2
      split at hGetsChk <;> try contradiction
      next g1 gu1 pfI g2 gu2 pfJ hgi hgj =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hGetsChk
        rcases hGetsChk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨hGIOut0, hRedGI⟩ := symStepLoop_sound (assump := []) (stop := [``Array.getInternal])
          (whnfFuel := 128) hσ (fun _ h => nomatch h) hBytes 128 hGetI0
        obtain ⟨hGJOut0, hRedGJ⟩ := symStepLoop_sound (assump := []) (stop := [``Array.getInternal])
          (whnfFuel := 128) hσ (fun _ h => nomatch h) hBytes 128 hGetJ0
        change (arrSymStep cfg.env [] [``Array.getInternal] getI).closedAt 0 = true at hGIOut0
        change (arrSymStep cfg.env [] [``Array.getInternal] getJ).closedAt 0 = true at hGJOut0
        change ReducesTo _ _ _ ((arrSymStep cfg.env [] [``Array.getInternal] getI).fill σ) at hRedGI
        change ReducesTo _ _ _ ((arrSymStep cfg.env [] [``Array.getInternal] getJ).fill σ) at hRedGJ
        rw [hgi] at hGIOut0 hRedGI
        rw [hgj] at hGJOut0 hRedGJ
        simp only [Pattern.closedAt, Bool.and_eq_true] at hGIOut0 hGJOut0
        have hRedElemI : ReducesTo cfg.env cfg.maxBytes (getI.fill σ) (elemTerms[i]'(by omega)) :=
          hRedGI.trans (by
            simpa [Pattern.fill, σ, Spec.Term.appList] using
              evalArrayGetInternalTerm_sound hBytes hCtors hProj hGet hSimple
                hcTy hcArr hcI (Pattern.fill_closedAt hσ hGIOut0.2) heArr hList (by omega) heI)
        have hRedElemJ : ReducesTo cfg.env cfg.maxBytes (getJ.fill σ) (elemTerms[j]'(by omega)) :=
          hRedGJ.trans (by
            simpa [Pattern.fill, σ, Spec.Term.appList] using
              evalArrayGetInternalTerm_sound hBytes hCtors hProj hGet hSimple
                hcTy hcArr hcJ (Pattern.fill_closedAt hσ hGJOut0.2) heArr hList (by omega) heJ)
        have hRepI : ValRep cfg k W (xs.toList[i]'hiLt) (getI.fill σ) :=
          ValRep.of_reducesTo hRedElemI (hElems i hiLt (by omega))
        have hRepJ : ValRep cfg k W (xs.toList[j]'hjLt) (getJ.fill σ) :=
          ValRep.of_reducesTo hRedElemJ (hElems j hjLt (by omega))
        let tInner := Spec.Term.appList (.const ``Array.set 1)
          [tTy, tArr, tI, getJ.fill σ, pf1.fill σ]
        let tOuter := Spec.Term.appList (.const ``Array.set 1)
          [tTy, tInner, tJ, getI.fill σ, pf2.fill σ]
        have hcGI : Spec.Term.Closed (getI.fill σ) := Pattern.fill_closedAt hσ hGetI0
        have hcGJ : Spec.Term.Closed (getJ.fill σ) := Pattern.fill_closedAt hσ hGetJ0
        have hcPf1 : Spec.Term.Closed (pf1.fill σ) := Pattern.fill_closedAt hσ hPf10
        have hcPf2 : Spec.Term.Closed (pf2.fill σ) := Pattern.fill_closedAt hσ hPf20
        have hcInner : Spec.Term.Closed tInner := ⟨⟨⟨⟨⟨trivial, hcTy⟩, hcArr⟩, hcI⟩, hcGJ⟩, hcPf1⟩
        have hcOuter : Spec.Term.Closed tOuter := ⟨⟨⟨⟨⟨trivial, hcTy⟩, hcInner⟩, hcJ⟩, hcGI⟩, hcPf2⟩
        obtain ⟨tList₁, heSet₁, hSpec₁⟩ :=
          evalArraySetTerm_sound hBytes hCtors hProj hSet hSimple
            hcTy hcArr hcI hcGJ hcPf1 heArr hList heI
        obtain ⟨tList₂, heSet₂, hSpec₂⟩ :=
          evalArraySetTerm_sound hBytes hCtors hProj hSet hSimple
            hcTy hcInner hcJ hcGI hcPf2 heSet₁ hSpec₁ heJ
        have hRedSwap : ReducesTo cfg.env cfg.maxBytes
            (Spec.Term.appList (.const ``Array.swap 1) [tTy, tArr, tI, tJ, tHi, tHj]) tOuter := by
          simpa [swapPat, Pattern.fill_appList, Pattern.fill, σ, tOuter, tInner, Spec.Term.appList] using hRed
        refine ValRep.of_reducesTo hRedSwap ?_
        unfold ValRep
        refine ⟨hcOuter, PArray.wf_swap hwf, tList₂, (elemTerms.set i (getJ.fill σ)).set j (getI.fill σ),
          heSet₂, hSpec₂, by simp [PArray.toList_swap hwf hiLt hjLt, hlen], fun m hm htm => ?_⟩
        have hmL : m < xs.toList.length := by simpa [PArray.toList_swap hwf hiLt hjLt] using hm
        have htmL : m < elemTerms.length := by omega
        have hV : (xs.swap i j).toList[m]'hm =
            ((xs.toList.set i (xs.toList[j]'hjLt)).set j (xs.toList[i]'hiLt))[m]'(by simpa using hmL) := by
          simp [PArray.toList_swap hwf hiLt hjLt]
        dsimp only
        rw [hV]
        simp only [List.getElem_set]
        split
        · exact hRepI
        · split
          · exact hRepJ
          · exact hElems m hmL htmL

theorem evalArraySetIfInBoundsTerm_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {xs : PArray Value} {i : Nat} {vVal : Value}
    {tTy tArr tIdx tVal tList : Spec.Term} {elemTerms : List Spec.Term}
    (hBytes : 512 ≤ cfg.maxBytes)
    (hCtors : checkArrayCtors cfg.env = true)
    (hProj : checkArrayProjections cfg.env = true)
    (hLen : checkListLength cfg.env = true)
    (hSet : checkListSet cfg.env = true)
    (hSimple : checkArraySimpleWrappers cfg.env = true)
    (hSetSwap : checkArraySetIfAndSwap cfg.env = true)
    (hcTy : Spec.Term.Closed tTy) (hcArr : Spec.Term.Closed tArr)
    (hcIdx : Spec.Term.Closed tIdx) (hcVal : Spec.Term.Closed tVal)
    (hwf : xs.WF)
    (heArr : EvalTo cfg.env cfg.maxBytes tArr (.ctor ``Array.mk [tList]))
    (hList : ListSpec cfg.env cfg.maxBytes elemTerms tList)
    (hlen : elemTerms.length = xs.toList.length)
    (hElems : ∀ (m : Nat) (hm : m < xs.toList.length) (htm : m < elemTerms.length),
      ValRep cfg k W xs.toList[m] elemTerms[m])
    (heIdx : EvalTo cfg.env cfg.maxBytes tIdx (.nat i))
    (hVal : ValRep cfg k W vVal tVal)
    (hnbI1 : Spec.numBytes (i + 1) ≤ cfg.maxBytes)
    (hnbSz : Spec.numBytes xs.size ≤ cfg.maxBytes) :
    ValRep cfg k W (.array false (xs.set i vVal))
      (Spec.Term.appList (.const ``Array.setIfInBounds 1) [tTy, tArr, tIdx, tVal]) := by
  have hSzEq : elemTerms.length = xs.size := hlen.trans (PArray.size_eq hwf).symm
  have heSz : EvalTo cfg.env cfg.maxBytes
      (Spec.Term.appList (.const ``Array.size 1) [tTy, tArr]) (.nat xs.size) := by
    rw [← hSzEq]
    exact evalArraySizeTerm_sound hBytes hProj hLen hSimple hcTy hcArr heArr hList (hSzEq ▸ hnbSz)
  let b := decide (i + 1 ≤ xs.size)
  let σ : Nat → Spec.Term := fun
    | 0 => tTy | 1 => tArr | 2 => tIdx | 3 => tVal | 9 => .lit (.natVal xs.size) | _ => .stuck
  have hσ : ∀ m, Spec.Term.Closed (σ m) := by
    intro m; dsimp [σ]; split <;>
      first | exact hcTy | exact hcArr | exact hcIdx | exact hcVal | trivial
  have hAss : AssumptionsHold cfg.env cfg.maxBytes σ (arraySetIfAssump b) := by
    intro a ha
    simp only [arraySetIfAssump, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨i, heIdx, heIdx⟩
    · exact ⟨i, hnbI1, heIdx, evalTo_natSucc heIdx hnbI1⟩
    · exact ⟨xs.size, ⟨1, rfl⟩, by simpa [Pattern.fill_appList, Pattern.fill, σ] using heSz⟩
    · refine ⟨(fun _ h => by simp at h), ?_⟩
      have heBle := evalTo_natBle (evalTo_natSucc heIdx hnbI1) (⟨1, rfl⟩ : EvalTo cfg.env cfg.maxBytes (.lit (.natVal xs.size)) (.nat xs.size))
      simpa [Pattern.fill_appList, Pattern.fill, σ, b] using heBle
  let pat := Pattern.appList (.const ``Array.setIfInBounds 1) [.hole 0, .hole 1, .hole 2, .hole 3]
  obtain ⟨hStep0, hRed⟩ := symStepLoop_sound (stop := [``Array.set, ``Array.size])
    (whnfFuel := 128) hσ hAss hBytes 128 (p := pat) rfl
  change (arrSymStep cfg.env (arraySetIfAssump b) _ pat).closedAt 0 = true at hStep0
  change ReducesTo _ _ _ ((arrSymStep cfg.env (arraySetIfAssump b) _ pat).fill σ) at hRed
  have hSetSwap' := hSetSwap
  unfold checkArraySetIfAndSwap at hSetSwap'
  simp only [Bool.and_eq_true] at hSetSwap'
  have hSetIfT := hSetSwap'.1.1.1.1.1.1
  have hSetIfF := hSetSwap'.1.1.1.1.1.2
  cases hb : b with
  | false =>
    rw [hb] at hStep0 hRed
    rw [Pattern.beq_eq_true hSetIfF] at hRed
    have hGe : xs.toList.length ≤ i := by
      have : ¬ (i + 1 ≤ xs.size) := of_decide_eq_false hb
      rw [PArray.size_eq hwf] at this
      omega
    have hRedArr : ReducesTo cfg.env cfg.maxBytes
        (Spec.Term.appList (.const ``Array.setIfInBounds 1) [tTy, tArr, tIdx, tVal]) tArr := by
      simpa [pat, Pattern.fill_appList, Pattern.fill, σ] using hRed
    refine ValRep.of_reducesTo hRedArr ?_
    unfold ValRep
    have hNoop : (xs.set i vVal).toList = xs.toList := by
      rw [PArray.toList_set hwf, List.set_eq_of_length_le hGe]
    refine ⟨hcArr, PArray.wf_set hwf, tList, elemTerms, heArr, hList,
      by rw [hNoop, hlen], fun m hm htm => ?_⟩
    have hmL : m < xs.toList.length := by rwa [← hNoop]
    have hEqM : (xs.set i vVal).toList[m]'hm = xs.toList[m]'hmL := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hNoop]
    dsimp only
    rw [hEqM]
    exact hElems m hmL htm
  | true =>
    rw [hb] at hStep0 hRed
    generalize hst : arrSymStep cfg.env (arraySetIfAssump true) [``Array.set, ``Array.size] pat = st at hSetIfT hStep0 hRed
    cases st with
    | app s1 pfPat =>
      cases s1 with
      | app s2 p3 =>
        cases s2 with
        | app s3 p2 =>
          cases s3 with
          | app s4 p1 =>
            cases s4 with
            | app s5 p0 =>
              cases s5 with
              | const c u =>
                cases p0 with
                | hole a0 =>
                  cases p1 with
                  | hole a1 =>
                    cases p2 with
                    | hole a2 =>
                      cases p3 with
                      | hole a3 =>
                        by_cases ha : a0 = 0 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 3
                        · rcases ha with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [Bool.and_eq_true, beq_iff_eq] at hSetIfT
                          rcases hSetIfT with ⟨rfl, rfl⟩
                          simp only [Pattern.closedAt, Bool.and_eq_true] at hStep0
                          have hcPf : Spec.Term.Closed (pfPat.fill σ) :=
                            Pattern.fill_closedAt hσ hStep0.2
                          obtain ⟨tList', heSet, hSetSpec⟩ :=
                            evalArraySetTerm_sound hBytes hCtors hProj hSet hSimple
                              hcTy hcArr hcIdx hcVal hcPf heArr hList heIdx
                          have hcSet : Spec.Term.Closed
                              (Spec.Term.appList (.const ``Array.set 1)
                                [tTy, tArr, tIdx, tVal, pfPat.fill σ]) :=
                            ⟨⟨⟨⟨⟨trivial, hcTy⟩, hcArr⟩, hcIdx⟩, hcVal⟩, hcPf⟩
                          have hRedSet : ReducesTo cfg.env cfg.maxBytes
                              (Spec.Term.appList (.const ``Array.setIfInBounds 1)
                                [tTy, tArr, tIdx, tVal])
                              (Spec.Term.appList (.const ``Array.set 1)
                                [tTy, tArr, tIdx, tVal, pfPat.fill σ]) := by
                            simpa [pat, Pattern.fill_appList, Pattern.fill, σ, Spec.Term.appList] using hRed
                          exact ValRep.of_reducesTo hRedSet
                            (evalArraySetValRep hcSet hwf heSet hSetSpec hlen hElems hVal)
                        · have : False := by
                            rcases Decidable.em (a0 = 0) with rfl | hne
                            · rcases Decidable.em (a1 = 1) with rfl | hne
                              · rcases Decidable.em (a2 = 2) with rfl | hne
                                · have hne3 : a3 ≠ 3 := fun h => ha ⟨rfl, rfl, rfl, h⟩
                                  simp [hne3] at hSetIfT
                                · simp [hne] at hSetIfT
                              · simp [hne] at hSetIfT
                            · simp [hne] at hSetIfT
                          exact False.elim this
                      | _ => simp at hSetIfT
                    | _ => simp at hSetIfT
                  | _ => simp at hSetIfT
                | _ => simp at hSetIfT
              | _ => simp at hSetIfT
            | _ => simp at hSetIfT
          | _ => simp at hSetIfT
        | _ => simp at hSetIfT
      | _ => simp at hSetIfT
    | _ => simp at hSetIfT

theorem evalArrayEntry_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {fnName : Name} {entry : ArrayEntry}
    {vals : Array Value} {argTerms : List Spec.Term} {v : Value}
    (hArrEnv : checkArrayEnv cfg.env = true)
    (hEntry : arrayEntry? fnName = some entry)
    (hArity : argTerms.length = entry.arity)
    (hClosed : ∀ x ∈ argTerms, Spec.Term.Closed x)
    (hRep : EnvRep cfg k W vals (filterByMask entry.keepMask argTerms))
    (hEval : Arrays.evalArrayOp cfg.maxBytes entry.op vals = some v) :
    ValRep cfg k W v (Spec.Term.appList (.const fnName 1) argTerms) := by
  have hBytes : 512 ≤ cfg.maxBytes := by
    by_cases hlt : cfg.maxBytes < Arrays.minArrayBytes
    · simp [Arrays.evalArrayOp, hlt] at hEval
    · unfold Arrays.minArrayBytes at hlt; omega
  have hNotLt : ¬ (cfg.maxBytes < Arrays.minArrayBytes) := by
    unfold Arrays.minArrayBytes; omega
  have htGoal : Spec.Term.Closed (Spec.Term.appList (.const fnName 1) argTerms) :=
    Spec.Term.Closed.appList trivial hClosed
  have hSplitEnv : _ := hArrEnv
  unfold checkArrayEnv at hSplitEnv
  simp only [Bool.and_eq_true] at hSplitEnv
  rcases hSplitEnv with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCtors, hProj⟩, hRepL⟩, hLenL⟩, hGetL⟩, hSetL⟩, hCatL⟩, hDropL⟩, _⟩, hSimple⟩, hSetSwap⟩, _⟩
  have ⟨hNilCtor, hConsCtor, hArrCtor⟩ :
      checkCtorInfo cfg.env ``List.nil ``List 1 0 1 0 = true ∧
      checkCtorInfo cfg.env ``List.cons ``List 1 1 1 2 = true ∧
      checkCtorInfo cfg.env ``Array.mk ``Array 1 0 1 1 = true := by
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact ⟨hCtors.1.1.1.1.1, hCtors.1.1.1.1.2, hCtors.1.1.1.2⟩
  unfold arrayEntry? at hEntry
  split at hEntry <;> first | contradiction | simp only [Option.some.injEq] at hEntry
  · -- Array.mkEmpty
    subst hEntry
    match argTerms, hArity with
    | [tTy, tCap], _ =>
      obtain ⟨v0, rfl, _⟩ := unpack1ValRep hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false] at hEval
      have hv : v = .array false .empty := (Option.some.inj hEval).symm
      subst hv
      have hStep : arrSymStep cfg.env [] []
          (Pattern.appList (.const ``Array.mkEmpty 1) [.hole 0, .hole 1]) ==
          Pattern.appList (.const ``Array.mk 1) [.hole 0, .app (.const ``List.nil 1) (.hole 0)] := by
        unfold checkArraySimpleWrappers at hSimple; simp only [Bool.and_eq_true] at hSimple
        exact hSimple.1.1.1.1.1.1.1
      have hcTy : Spec.Term.Closed tTy := hClosed tTy (by simp)
      have hcCap : Spec.Term.Closed tCap := hClosed tCap (by simp)
      obtain ⟨_, hRed⟩ := symStepLoop_sound (σ := mkSig2 tTy tCap) (assump := []) (stop := [])
        (whnfFuel := 128) (closed_mkSig2 hcTy hcCap) (fun _ h => nomatch h) hBytes 128
        (p := Pattern.appList (.const ``Array.mkEmpty 1) [.hole 0, .hole 1]) rfl
      change ReducesTo _ _ _ ((arrSymStep cfg.env [] [] _).fill _) at hRed
      rw [Pattern.beq_eq_true hStep] at hRed
      have heNil := checkCtorInfo_evalTo (maxBytes := cfg.maxBytes) hNilCtor
        (paramTerms := [tTy]) (fieldTerms := []) rfl rfl
      have heArr := checkCtorInfo_evalTo (maxBytes := cfg.maxBytes) hArrCtor
        (paramTerms := [tTy]) (fieldTerms := [.app (.const ``List.nil 1) tTy]) rfl rfl
      unfold ValRep
      refine ⟨htGoal, PArray.wf_empty, .app (.const ``List.nil 1) tTy, [],
        hRed.evalTo (by simpa [Pattern.fill_appList, Pattern.fill, mkSig2, Spec.Term.appList] using heArr),
        ⟨⟨trivial, hcTy⟩, by simpa [Spec.Term.appList] using heNil⟩,
        rfl, fun _ h => by simp [PArray.empty, PArray.toList, PNode.toList] at h⟩
  · -- Array.emptyWithCapacity
    subst hEntry
    match argTerms, hArity with
    | [tTy, tCap], _ =>
      obtain ⟨v0, rfl, _⟩ := unpack1ValRep hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false] at hEval
      have hv : v = .array false .empty := (Option.some.inj hEval).symm
      subst hv
      have hStep : arrSymStep cfg.env [] []
          (Pattern.appList (.const ``Array.emptyWithCapacity 1) [.hole 0, .hole 1]) ==
          Pattern.appList (.const ``Array.mk 1) [.hole 0, .app (.const ``List.nil 1) (.hole 0)] := by
        unfold checkArraySimpleWrappers at hSimple; simp only [Bool.and_eq_true] at hSimple
        exact hSimple.1.1.1.1.1.1.2
      have hcTy : Spec.Term.Closed tTy := hClosed tTy (by simp)
      have hcCap : Spec.Term.Closed tCap := hClosed tCap (by simp)
      obtain ⟨_, hRed⟩ := symStepLoop_sound (σ := mkSig2 tTy tCap) (assump := []) (stop := [])
        (whnfFuel := 128) (closed_mkSig2 hcTy hcCap) (fun _ h => nomatch h) hBytes 128
        (p := Pattern.appList (.const ``Array.emptyWithCapacity 1) [.hole 0, .hole 1]) rfl
      change ReducesTo _ _ _ ((arrSymStep cfg.env [] [] _).fill _) at hRed
      rw [Pattern.beq_eq_true hStep] at hRed
      have heNil := checkCtorInfo_evalTo (maxBytes := cfg.maxBytes) hNilCtor
        (paramTerms := [tTy]) (fieldTerms := []) rfl rfl
      have heArr := checkCtorInfo_evalTo (maxBytes := cfg.maxBytes) hArrCtor
        (paramTerms := [tTy]) (fieldTerms := [.app (.const ``List.nil 1) tTy]) rfl rfl
      unfold ValRep
      refine ⟨htGoal, PArray.wf_empty, .app (.const ``List.nil 1) tTy, [],
        hRed.evalTo (by simpa [Pattern.fill_appList, Pattern.fill, mkSig2, Spec.Term.appList] using heArr),
        ⟨⟨trivial, hcTy⟩, by simpa [Spec.Term.appList] using heNil⟩,
        rfl, fun _ h => by simp [PArray.empty, PArray.toList, PNode.toList] at h⟩
  · -- Array.replicate
    subst hEntry
    match argTerms, hArity with
    | [tTy, tN, tVal], _ =>
      obtain ⟨vN, vVal, rfl, hvN, hvVal⟩ := unpack2ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array2, array2_get0, array2_get1] at hEval
      cases vN with
      | nat n =>
        dsimp only at hEval
        split at hEval <;> simp at hEval
        next hnMax =>
          subst hEval
          unfold ValRep at hvN
          have hcTy : Spec.Term.Closed tTy := hClosed tTy (by simp)
          have hStep : arrSymStep cfg.env [] [``List.replicate]
              (Pattern.appList (.const ``Array.replicate 1) [.hole 0, .hole 1, .hole 2]) ==
              Pattern.appList (.const ``Array.mk 1)
                [.hole 0, Pattern.appList (.const ``List.replicate 1) [.hole 0, .hole 1, .hole 2]] := by
            unfold checkArraySimpleWrappers at hSimple; simp only [Bool.and_eq_true] at hSimple
            exact hSimple.1.1.1.1.1.2
          obtain ⟨_, hRed⟩ := symStepLoop_sound (σ := mkSig3 tTy tN tVal) (assump := [])
            (stop := [``List.replicate]) (whnfFuel := 128)
            (closed_mkSig3 hcTy hvN.1 hvVal.closed) (fun _ h => nomatch h) hBytes 128
            (p := Pattern.appList (.const ``Array.replicate 1) [.hole 0, .hole 1, .hole 2]) rfl
          change ReducesTo _ _ _ ((arrSymStep cfg.env [] _ _).fill _) at hRed
          rw [Pattern.beq_eq_true hStep] at hRed
          let tList := Spec.Term.appList (.const ``List.replicate 1) [tTy, tN, tVal]
          have hLSpec := evalListReplicate_sound hBytes hCtors hRepL hcTy hvN.1 hvVal.closed hnMax hvN.2
          have heArr := checkCtorInfo_evalTo (maxBytes := cfg.maxBytes) hArrCtor
            (paramTerms := [tTy]) (fieldTerms := [tList]) rfl rfl
          unfold ValRep
          refine ⟨htGoal, PArray.wf_ofArray _, tList, List.replicate n tVal,
            hRed.evalTo (by simpa [Pattern.fill_appList, Pattern.fill, mkSig3, tList, Spec.Term.appList] using heArr),
            hLSpec, by simp [PArray.toList_ofArray], fun m hm htm => ?_⟩
          have hV : (PArray.ofArray (Array.replicate n vVal)).toList[m]'hm = vVal := by
            simp [PArray.toList_ofArray]
          have hT : (List.replicate n tVal)[m]'htm = tVal := List.getElem_replicate _
          dsimp only
          rw [hV, hT]
          exact hvVal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.size
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr], _ =>
      obtain ⟨vArr, rfl, hvArr⟩ := unpack1ValRep hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array1, array1_get0] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          dsimp only at hEval
          obtain ⟨rfl, hnb⟩ := arraysCheckNatVal_eq hEval
          unfold ValRep at hvArr
          obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, _⟩ := hvArr
          have hcTy : Spec.Term.Closed tTy := hClosed tTy (by simp)
          have hSzEq : elemTerms.length = xs.size := hlen.trans (PArray.size_eq hwf).symm
          have heSz := evalArraySizeTerm_sound hBytes hProj hLenL hSimple hcTy hcArr
            heArr hList (hSzEq ▸ hnb)
          exact ValRep.of_nat htGoal (hSzEq ▸ heSz)
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.getInternal
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr, tIdx, tPf], _ =>
      obtain ⟨vArr, vIdx, rfl, hvArr, hvIdx⟩ := unpack2ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array2, array2_get0, array2_get1] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          cases vIdx with
          | nat i =>
            dsimp only at hEval
            unfold ValRep at hvArr hvIdx
            obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩ := hvArr
            cases hgi : xs.get? i with
            | none =>
              rw [hgi] at hEval; simp only [Option.some.injEq] at hEval
              subst hEval; exact ValRep.of_stuck htGoal
            | some elem =>
              rw [hgi] at hEval; simp only [Option.some.injEq] at hEval
              subst hEval
              rw [PArray.get?_eq hwf] at hgi
              have hiL : i < xs.toList.length := by
                by_cases h : i < xs.toList.length
                · exact h
                · simp [List.getElem?_eq_none (by omega : xs.toList.length ≤ i)] at hgi
              have hElemEq : xs.toList[i]'hiL = elem := by
                simpa [List.getElem?_eq_getElem hiL] using hgi
              have hiT : i < elemTerms.length := by omega
              have hRedGet := evalArrayGetInternalTerm_sound hBytes hCtors hProj hGetL hSimple
                (hClosed tTy (by simp)) hcArr hvIdx.1 (hClosed tPf (by simp))
                heArr hList hiT hvIdx.2
              rw [← hElemEq]
              exact ValRep.of_reducesTo hRedGet (hElems i hiL hiT)
          | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.set
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr, tIdx, tVal, tPf], _ =>
      obtain ⟨vArr, vIdx, vVal, rfl, hvArr, hvIdx, hvVal⟩ := unpack3ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array3, array3_get0, array3_get1, array3_get2] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          cases vIdx with
          | nat i =>
            dsimp only at hEval
            split at hEval <;> simp at hEval
            subst hEval
            unfold ValRep at hvArr hvIdx
            obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩ := hvArr
            obtain ⟨tList', heSet, hSetSpec⟩ :=
              evalArraySetTerm_sound hBytes hCtors hProj hSetL hSimple
                (hClosed tTy (by simp)) hcArr hvIdx.1 hvVal.closed (hClosed tPf (by simp))
                heArr hList hvIdx.2
            exact evalArraySetValRep htGoal hwf heSet hSetSpec hlen hElems hvVal
          | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.setIfInBounds
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr, tIdx, tVal], _ =>
      obtain ⟨vArr, vIdx, vVal, rfl, hvArr, hvIdx, hvVal⟩ := unpack3ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array3, array3_get0, array3_get1, array3_get2] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          cases vIdx with
          | nat i =>
            dsimp only at hEval
            split at hEval <;> simp at hEval
            next hnbBoth =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hnbBoth
              subst hEval
              unfold ValRep at hvArr hvIdx
              obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩ := hvArr
              exact evalArraySetIfInBoundsTerm_sound hBytes hCtors hProj hLenL hSetL hSimple hSetSwap
                (hClosed tTy (by simp)) hcArr hvIdx.1 hvVal.closed
                hwf heArr hList hlen hElems hvIdx.2 hvVal hnbBoth.1 hnbBoth.2
          | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.set!
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr, tIdx, tVal], _ =>
      obtain ⟨vArr, vIdx, vVal, rfl, hvArr, hvIdx, hvVal⟩ := unpack3ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array3, array3_get0, array3_get1, array3_get2] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          cases vIdx with
          | nat i =>
            dsimp only at hEval
            split at hEval <;> simp at hEval
            next hnbBoth =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hnbBoth
              subst hEval
              unfold ValRep at hvArr hvIdx
              obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩ := hvArr
              have hcTy := hClosed tTy (by simp)
              have hcVal := hvVal.closed
              have hBangChk : arrSymStep cfg.env [] [``Array.setIfInBounds]
                  (Pattern.appList (.const ``Array.set! 1) [.hole 0, .hole 1, .hole 2, .hole 3]) ==
                  Pattern.appList (.const ``Array.setIfInBounds 1) [.hole 0, .hole 1, .hole 2, .hole 3] := by
                unfold checkArraySetIfAndSwap at hSetSwap
                simp only [Bool.and_eq_true] at hSetSwap
                exact hSetSwap.1.1.1.1.2
              obtain ⟨_, hRed⟩ := symStepLoop_sound (σ := mkSig4 tTy tArr tIdx tVal) (assump := [])
                (stop := [``Array.setIfInBounds]) (whnfFuel := 128)
                (closed_mkSig4 hcTy hcArr hvIdx.1 hcVal) (fun _ h => nomatch h) hBytes 128
                (p := Pattern.appList (.const ``Array.set! 1) [.hole 0, .hole 1, .hole 2, .hole 3]) rfl
              change ReducesTo _ _ _ ((arrSymStep cfg.env [] _ _).fill _) at hRed
              rw [Pattern.beq_eq_true hBangChk] at hRed
              have hRedBang : ReducesTo cfg.env cfg.maxBytes
                  (Spec.Term.appList (.const ``Array.set! 1) [tTy, tArr, tIdx, tVal])
                  (Spec.Term.appList (.const ``Array.setIfInBounds 1) [tTy, tArr, tIdx, tVal]) := by
                simpa [Pattern.fill_appList, Pattern.fill, mkSig4] using hRed
              exact ValRep.of_reducesTo hRedBang
                (evalArraySetIfInBoundsTerm_sound hBytes hCtors hProj hLenL hSetL hSimple hSetSwap
                  hcTy hcArr hvIdx.1 hcVal hwf heArr hList hlen hElems hvIdx.2 hvVal
                  hnbBoth.1 hnbBoth.2)
          | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.push
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr, tVal], _ =>
      obtain ⟨vArr, vVal, rfl, hvArr, hvVal⟩ := unpack2ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array2, array2_get0, array2_get1] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          dsimp only at hEval
          split at hEval <;> simp at hEval
          subst hEval
          unfold ValRep at hvArr
          obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩ := hvArr
          have hcTy := hClosed tTy (by simp)
          have hcVal := hvVal.closed
          have hStep : arrSymStep cfg.env [] [``List.concat, ``Array.toList]
              (Pattern.appList (.const ``Array.push 1) [.hole 0, .hole 1, .hole 2]) ==
              Pattern.appList (.const ``Array.mk 1)
                [.hole 0, Pattern.appList (.const ``List.concat 1)
                  [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1], .hole 2]] := by
            unfold checkArraySimpleWrappers at hSimple; simp only [Bool.and_eq_true] at hSimple
            exact hSimple.1.2
          obtain ⟨_, hRed⟩ := symStepLoop_sound (σ := mkSig3 tTy tArr tVal) (assump := [])
            (stop := [``List.concat, ``Array.toList]) (whnfFuel := 128)
            (closed_mkSig3 hcTy hcArr hcVal) (fun _ h => nomatch h) hBytes 128
            (p := Pattern.appList (.const ``Array.push 1) [.hole 0, .hole 1, .hole 2]) rfl
          change ReducesTo _ _ _ ((arrSymStep cfg.env [] _ _).fill _) at hRed
          rw [Pattern.beq_eq_true hStep] at hRed
          let tTL := Spec.Term.appList (.const ``Array.toList 1) [tTy, tArr]
          let tList' := Spec.Term.appList (.const ``List.concat 1) [tTy, tTL, tVal]
          have hListTL := ListSpec.of_reducesTo
            (reducesTo_arrayToList hBytes hProj hcTy hcArr hList.closed heArr) hList
          have hCatSpec := evalListConcat_sound hBytes hCtors hCatL hcTy hcVal hListTL
          have heMk := checkCtorInfo_evalTo (maxBytes := cfg.maxBytes) hArrCtor
            (paramTerms := [tTy]) (fieldTerms := [tList']) rfl rfl
          unfold ValRep
          refine ⟨htGoal, PArray.wf_push hwf, tList', elemTerms ++ [tVal],
            hRed.evalTo (by simpa [Pattern.fill_appList, Pattern.fill, mkSig3, tList', tTL, Spec.Term.appList] using heMk),
            hCatSpec, by simp [PArray.toList_push hwf, hlen], fun m hm htm => ?_⟩
          by_cases hltM : m < xs.toList.length
          · have hltT : m < elemTerms.length := by omega
            have hV : (xs.push vVal).toList[m]'hm = xs.toList[m]'hltM := by
              simp [PArray.toList_push hwf, List.getElem_append_left hltM]
            have hT : (elemTerms ++ [tVal])[m]'htm = elemTerms[m]'hltT :=
              List.getElem_append_left hltT
            rw [hV, hT]; exact hElems m hltM hltT
          · have hmEq : m = xs.toList.length := by
              simp [PArray.toList_push hwf] at hm; omega
            subst hmEq
            have hV : (xs.push vVal).toList[xs.toList.length]'hm = vVal := by
              simp [PArray.toList_push hwf]
            have hT : (elemTerms ++ [tVal])[xs.toList.length]'htm = tVal := by
              simp [hlen]
            rw [hV, hT]; exact hvVal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.pop
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr], _ =>
      obtain ⟨vArr, rfl, hvArr⟩ := unpack1ValRep hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array1, array1_get0] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          simp only [Option.some.injEq] at hEval
          subst hEval
          unfold ValRep at hvArr
          obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩ := hvArr
          have hcTy := hClosed tTy (by simp)
          have hStep : arrSymStep cfg.env [] [``List.dropLast, ``Array.toList]
              (Pattern.appList (.const ``Array.pop 1) [.hole 0, .hole 1]) ==
              Pattern.appList (.const ``Array.mk 1)
                [.hole 0, Pattern.appList (.const ``List.dropLast 1)
                  [.hole 0, Pattern.appList (.const ``Array.toList 1) [.hole 0, .hole 1]]] := by
            unfold checkArraySimpleWrappers at hSimple; simp only [Bool.and_eq_true] at hSimple
            exact hSimple.2
          obtain ⟨_, hRed⟩ := symStepLoop_sound (σ := mkSig2 tTy tArr) (assump := [])
            (stop := [``List.dropLast, ``Array.toList]) (whnfFuel := 128)
            (closed_mkSig2 hcTy hcArr) (fun _ h => nomatch h) hBytes 128
            (p := Pattern.appList (.const ``Array.pop 1) [.hole 0, .hole 1]) rfl
          change ReducesTo _ _ _ ((arrSymStep cfg.env [] _ _).fill _) at hRed
          rw [Pattern.beq_eq_true hStep] at hRed
          let tTL := Spec.Term.appList (.const ``Array.toList 1) [tTy, tArr]
          let tList' := Spec.Term.appList (.const ``List.dropLast 1) [tTy, tTL]
          have hListTL := ListSpec.of_reducesTo
            (reducesTo_arrayToList hBytes hProj hcTy hcArr hList.closed heArr) hList
          have hDropSpec := evalListDropLast_sound hBytes hCtors hDropL hcTy hListTL
          have heMk := checkCtorInfo_evalTo (maxBytes := cfg.maxBytes) hArrCtor
            (paramTerms := [tTy]) (fieldTerms := [tList']) rfl rfl
          unfold ValRep
          refine ⟨htGoal, PArray.wf_pop hwf, tList', elemTerms.dropLast,
            hRed.evalTo (by simpa [Pattern.fill_appList, Pattern.fill, mkSig2, tList', tTL, Spec.Term.appList] using heMk),
            hDropSpec, by simp [PArray.toList_pop hwf, hlen], fun m hm htm => ?_⟩
          have hmL : m < xs.toList.length := by
            simp [PArray.toList_pop hwf] at hm; omega
          have htmL : m < elemTerms.length := by omega
          have hV : xs.pop.toList[m]'hm = xs.toList[m]'hmL := by
            simp [PArray.toList_pop hwf, List.getElem_dropLast]
          have hT : elemTerms.dropLast[m]'htm = elemTerms[m]'htmL := List.getElem_dropLast ..
          dsimp only; rw [hV, hT]; exact hElems m hmL htmL
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.swap
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr, tI, tJ, tHi, tHj], _ =>
      obtain ⟨vArr, vI, vJ, rfl, hvArr, hvI, hvJ⟩ := unpack3ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array3, array3_get0, array3_get1, array3_get2] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          cases vI with
          | nat i =>
            cases vJ with
            | nat j =>
              dsimp only at hEval
              split at hEval <;> try contradiction
              by_cases hInB : (decide (i < xs.size) && decide (j < xs.size)) = true
              · simp only [hInB, ite_true, Option.some.injEq] at hEval
                subst hEval
                unfold ValRep at hvArr hvI hvJ
                obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩ := hvArr
                simp only [Bool.and_eq_true, decide_eq_true_eq, PArray.size_eq hwf] at hInB
                exact evalArraySwapTerm_sound hBytes hCtors hProj hGetL hSetL hSimple hSetSwap
                  (hClosed tTy (by simp)) hcArr hvI.1 hvJ.1
                  (hClosed tHi (by simp)) (hClosed tHj (by simp))
                  hwf heArr hList hlen hElems hvI.2 hvJ.2 hInB.1 hInB.2
              · simp only [hInB, Bool.false_eq_true, ite_false, Option.some.injEq] at hEval
                subst hEval; exact ValRep.of_stuck htGoal
            | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
          | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- Array.swapIfInBounds
    subst hEntry
    match argTerms, hArity with
    | [tTy, tArr, tI, tJ], _ =>
      obtain ⟨vArr, vI, vJ, rfl, hvArr, hvI, hvJ⟩ := unpack3ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array3, array3_get0, array3_get1, array3_get2] at hEval
      cases vArr with
      | array isVec xs =>
        cases isVec with
        | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        | false =>
          cases vI with
          | nat i =>
            cases vJ with
            | nat j =>
              dsimp only at hEval
              split at hEval <;> simp at hEval
              next hnbAll =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hnbAll
                subst hEval
                rcases hnbAll with ⟨⟨hnbI1, hnbJ1⟩, hnbSz⟩
                unfold ValRep at hvArr hvI hvJ
                obtain ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩ := hvArr
                have hcTy := hClosed tTy (by simp)
                have hSzEq : elemTerms.length = xs.size := hlen.trans (PArray.size_eq hwf).symm
                have heSz : EvalTo cfg.env cfg.maxBytes
                    (Spec.Term.appList (.const ``Array.size 1) [tTy, tArr]) (.nat xs.size) := by
                  rw [← hSzEq]
                  exact evalArraySizeTerm_sound hBytes hProj hLenL hSimple hcTy hcArr
                    heArr hList (hSzEq ▸ hnbSz)
                let bi := decide (i + 1 ≤ xs.size)
                let bjReal := decide (j + 1 ≤ xs.size)
                let σ : Nat → Spec.Term := fun
                  | 0 => tTy | 1 => tArr | 2 => tI | 3 => tJ
                  | 9 => .lit (.natVal xs.size) | _ => .stuck
                have hσ : ∀ m, Spec.Term.Closed (σ m) := by
                  intro m; dsimp [σ]; split <;>
                    first | exact hcTy | exact hcArr | exact hvI.1 | exact hvJ.1 | trivial
                let pat := Pattern.appList (.const ``Array.swapIfInBounds 1)
                  [.hole 0, .hole 1, .hole 2, .hole 3]
                have hSetSwap' := hSetSwap
                unfold checkArraySetIfAndSwap at hSetSwap'
                simp only [Bool.and_eq_true] at hSetSwap'
                have hSwTT := hSetSwap'.1.1.2
                have hSwTF := hSetSwap'.1.2
                have hSwIF := hSetSwap'.2
                cases hbi : bi with
                | false =>
                  have hAssIF : AssumptionsHold cfg.env cfg.maxBytes σ (arraySetIfAssump false) := by
                    intro a ha
                    simp only [arraySetIfAssump, List.mem_cons, List.mem_nil_iff, or_false] at ha
                    rcases ha with rfl | rfl | rfl | rfl
                    · exact ⟨i, hvI.2, hvI.2⟩
                    · exact ⟨i, hnbI1, hvI.2, evalTo_natSucc hvI.2 hnbI1⟩
                    · exact ⟨xs.size, ⟨1, rfl⟩, by simpa [Pattern.fill_appList, Pattern.fill, σ] using heSz⟩
                    · refine ⟨(fun _ h => by simp at h), ?_⟩
                      have heBle := evalTo_natBle (evalTo_natSucc hvI.2 hnbI1)
                        (⟨1, rfl⟩ : EvalTo cfg.env cfg.maxBytes (.lit (.natVal xs.size)) (.nat xs.size))
                      rw [← hbi]
                      simpa [Pattern.fill_appList, Pattern.fill, σ, bi] using heBle
                  have hNoop : xs.swap i j = xs := by
                    apply PArray.swap_oob hwf
                    left
                    have : ¬ (i + 1 ≤ xs.size) := of_decide_eq_false hbi
                    rw [PArray.size_eq hwf] at this; omega
                  rw [hNoop]
                  obtain ⟨_, hRedF⟩ := symStepLoop_sound (stop := [``Array.swap, ``Array.size])
                    (whnfFuel := 128) hσ hAssIF hBytes 128 (p := pat) rfl
                  change ReducesTo _ _ _ ((arrSymStep cfg.env (arraySetIfAssump false) _ pat).fill σ) at hRedF
                  rw [Pattern.beq_eq_true hSwIF] at hRedF
                  have hRedArr : ReducesTo cfg.env cfg.maxBytes
                      (Spec.Term.appList (.const ``Array.swapIfInBounds 1) [tTy, tArr, tI, tJ]) tArr := by
                    simpa [pat, Pattern.fill_appList, Pattern.fill, σ] using hRedF
                  refine ValRep.of_reducesTo hRedArr ?_
                  unfold ValRep
                  exact ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩
                | true =>
                  have hAssReal : AssumptionsHold cfg.env cfg.maxBytes σ (arraySwapIfAssump true bjReal) := by
                    intro a ha
                    simp only [arraySwapIfAssump, List.mem_cons, List.mem_nil_iff, or_false] at ha
                    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact ⟨i, hvI.2, hvI.2⟩
                    · exact ⟨i, hnbI1, hvI.2, evalTo_natSucc hvI.2 hnbI1⟩
                    · exact ⟨j, hvJ.2, hvJ.2⟩
                    · exact ⟨j, hnbJ1, hvJ.2, evalTo_natSucc hvJ.2 hnbJ1⟩
                    · exact ⟨xs.size, ⟨1, rfl⟩, by simpa [Pattern.fill_appList, Pattern.fill, σ] using heSz⟩
                    · refine ⟨(fun _ h => by simp at h), ?_⟩
                      have heBle := evalTo_natBle (evalTo_natSucc hvI.2 hnbI1)
                        (⟨1, rfl⟩ : EvalTo cfg.env cfg.maxBytes (.lit (.natVal xs.size)) (.nat xs.size))
                      rw [← hbi]
                      simpa [Pattern.fill_appList, Pattern.fill, σ, bi] using heBle
                    · refine ⟨(fun _ h => by simp at h), ?_⟩
                      have heBle := evalTo_natBle (evalTo_natSucc hvJ.2 hnbJ1)
                        (⟨1, rfl⟩ : EvalTo cfg.env cfg.maxBytes (.lit (.natVal xs.size)) (.nat xs.size))
                      simpa [Pattern.fill_appList, Pattern.fill, σ, bjReal] using heBle
                  obtain ⟨hStep0, hRed⟩ := symStepLoop_sound (stop := [``Array.swap, ``Array.size])
                    (whnfFuel := 128) hσ hAssReal hBytes 128 (p := pat) rfl
                  change (arrSymStep cfg.env (arraySwapIfAssump true bjReal) _ pat).closedAt 0 = true at hStep0
                  change ReducesTo _ _ _ ((arrSymStep cfg.env (arraySwapIfAssump true bjReal) _ pat).fill σ) at hRed
                  cases hbj : bjReal with
                  | false =>
                    rw [hbj] at hRed
                    rw [Pattern.beq_eq_true hSwTF] at hRed
                    have hNoop : xs.swap i j = xs := by
                      apply PArray.swap_oob hwf
                      right
                      have : ¬ (j + 1 ≤ xs.size) := of_decide_eq_false hbj
                      rw [PArray.size_eq hwf] at this; omega
                    rw [hNoop]
                    have hRedArr : ReducesTo cfg.env cfg.maxBytes
                        (Spec.Term.appList (.const ``Array.swapIfInBounds 1) [tTy, tArr, tI, tJ]) tArr := by
                      simpa [pat, Pattern.fill_appList, Pattern.fill, σ] using hRed
                    refine ValRep.of_reducesTo hRedArr ?_
                    unfold ValRep
                    exact ⟨hcArr, hwf, tList, elemTerms, heArr, hList, hlen, hElems⟩
                  | true =>
                    rw [hbj] at hStep0 hRed
                    generalize hsw : arrSymStep cfg.env (arraySwapIfAssump true true) [``Array.swap, ``Array.size] pat = sw at hSwTT hStep0 hRed
                    cases sw with
                    | app s1 pfJPat =>
                      cases s1 with
                      | app s2 pfIPat =>
                        cases s2 with
                        | app s3 p3 =>
                          cases s3 with
                          | app s4 p2 =>
                            cases s4 with
                            | app s5 p1 =>
                              cases s5 with
                              | app s6 p0 =>
                                cases s6 with
                                | const c u =>
                                  cases p0 with
                                  | hole a0 =>
                                    cases p1 with
                                    | hole a1 =>
                                      cases p2 with
                                      | hole a2 =>
                                        cases p3 with
                                        | hole a3 =>
                                          by_cases ha : a0 = 0 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 3
                                          · rcases ha with ⟨rfl, rfl, rfl, rfl⟩
                                            simp only [Bool.and_eq_true, beq_iff_eq] at hSwTT
                                            rcases hSwTT with ⟨rfl, rfl⟩
                                            simp only [Pattern.closedAt, Bool.and_eq_true] at hStep0
                                            have hiLt : i < xs.toList.length := by
                                              have := of_decide_eq_true hbi
                                              rw [PArray.size_eq hwf] at this; omega
                                            have hjLt : j < xs.toList.length := by
                                              have := of_decide_eq_true hbj
                                              rw [PArray.size_eq hwf] at this; omega
                                            have hSwapVal := evalArraySwapTerm_sound
                                              hBytes hCtors hProj hGetL hSetL hSimple hSetSwap
                                              hcTy hcArr hvI.1 hvJ.1
                                              (Pattern.fill_closedAt hσ hStep0.1.2)
                                              (Pattern.fill_closedAt hσ hStep0.2)
                                              hwf heArr hList hlen hElems hvI.2 hvJ.2 hiLt hjLt
                                            have hRedSw : ReducesTo cfg.env cfg.maxBytes
                                                (Spec.Term.appList (.const ``Array.swapIfInBounds 1) [tTy, tArr, tI, tJ])
                                                (Spec.Term.appList (.const ``Array.swap 1)
                                                  [tTy, tArr, tI, tJ, pfIPat.fill σ, pfJPat.fill σ]) := by
                                              simpa [pat, Pattern.fill_appList, Pattern.fill, σ, Spec.Term.appList] using hRed
                                            exact ValRep.of_reducesTo hRedSw hSwapVal
                                          · have : False := by
                                              rcases Decidable.em (a0 = 0) with rfl | hne
                                              · rcases Decidable.em (a1 = 1) with rfl | hne
                                                · rcases Decidable.em (a2 = 2) with rfl | hne
                                                  · have hne3 : a3 ≠ 3 := fun h => ha ⟨rfl, rfl, rfl, h⟩
                                                    simp [hne3] at hSwTT
                                                  · simp [hne] at hSwTT
                                                · simp [hne] at hSwTT
                                              · simp [hne] at hSwTT
                                            exact False.elim this
                                        | _ => simp at hSwTT
                                      | _ => simp at hSwTT
                                    | _ => simp at hSwTT
                                  | _ => simp at hSwTT
                                | _ => simp at hSwTT
                              | _ => simp at hSwTT
                            | _ => simp at hSwTT
                          | _ => simp at hSwTT
                        | _ => simp at hSwTT
                      | _ => simp at hSwTT
                    | _ => simp at hSwTT
            | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
          | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal

/-! ### `ByteArray.size` and `ByteArray.getAsNat!` soundness across both `CtorEvalTo` branches -/

theorem u8_wordSpec_det {env : Decls} {maxBytes n₁ n₂ : Nat} {t : Spec.Term}
    (h₁ : WordSpec env maxBytes .u8 n₁ t) (h₂ : WordSpec env maxBytes .u8 n₂ t) :
    n₁ = n₂ := by
  obtain ⟨_, tBv₁, ⟨_, tFin₁, ⟨_, tNat₁, _, _, _, heNat₁, heFin₁⟩, heBv₁⟩, heU₁⟩ := h₁
  obtain ⟨_, tBv₂, ⟨_, tFin₂, ⟨_, tNat₂, _, _, _, heNat₂, heFin₂⟩, heBv₂⟩, heU₂⟩ := h₂
  cases EvalTo.det heU₁ heU₂
  cases EvalTo.det heBv₁ heBv₂
  cases EvalTo.det heFin₁ heFin₂
  cases EvalTo.det heNat₁ heNat₂
  rfl

theorem byteList_listSpec_inv {env : Decls} {maxBytes : Nat} (b : ByteArray) :
    ∀ (idx : Nat) (ys : List Spec.Term),
      idx ≤ b.size →
      ListSpec env maxBytes ys (.byteList b idx) →
      ys = (mkByteTermArray b).toList.drop idx := by
  intro idx ys hle hSpec
  induction hrem : b.size - idx generalizing idx ys with
  | zero =>
    have heq : idx = b.size := by omega
    subst heq
    have heNil : EvalTo env maxBytes (.byteList b b.size) (.ctor ``List.nil []) :=
      ⟨1, by simp [Spec.eval, Spec.step]⟩
    have hdrop : (mkByteTermArray b).toList.drop b.size = [] := by
      apply List.drop_eq_nil_of_le; simp [mkByteTermArray]
    rw [hdrop]
    cases ys with
    | nil => rfl
    | cons y ys' =>
      obtain ⟨_, _, _, _, heCons⟩ := hSpec
      have hdet := EvalTo.det heNil heCons
      exact False.elim (name_str_ne (by decide) (Spec.Value.ctor.inj hdet).1)
  | succ rem ih =>
    have hlt : idx < b.size := by omega
    let x := Spec.Term.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b[idx]'hlt).toNat))
    have heCons₀ : EvalTo env maxBytes (.byteList b idx)
        (.ctor ``List.cons [x, .byteList b (idx + 1)]) :=
      ⟨1, by simp [Spec.eval, Spec.step, hlt, x]⟩
    cases ys with
    | nil =>
      have hdet := EvalTo.det hSpec.2 heCons₀
      exact False.elim (name_str_ne (by decide) (Spec.Value.ctor.inj hdet).1)
    | cons y ys' =>
      obtain ⟨_, _, tTail, hTlSpec, heCons⟩ := hSpec
      have hFields := (Spec.Value.ctor.inj (EvalTo.det heCons heCons₀)).2
      injection hFields with hy ht
      injection ht with hTailEq _
      subst hy hTailEq
      have hltL : idx < (mkByteTermArray b).toList.length := by simp [mkByteTermArray, hlt]
      rw [List.drop_eq_getElem_cons hltL, Array.getElem_toList]
      have hElem : (mkByteTermArray b)[idx]'(by simpa [mkByteTermArray] using hlt) = x := by
        simp [mkByteTermArray, x]
      rw [hElem, ih (idx + 1) ys' (by omega) hTlSpec (by omega)]

theorem evalByteArrayEntry_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {fnName : Name} {entry : ArrayEntry}
    {vals : Array Value} {argTerms : List Spec.Term} {v : Value}
    (hArrEnv : checkArrayEnv cfg.env = true)
    (hEntry : byteArrayEntry? fnName = some entry)
    (hArity : argTerms.length = entry.arity)
    (hClosed : ∀ x ∈ argTerms, Spec.Term.Closed x)
    (hRep : EnvRep cfg k W vals (filterByMask entry.keepMask argTerms))
    (hEval : Arrays.evalArrayOp cfg.maxBytes entry.op vals = some v) :
    ValRep cfg k W v (Spec.Term.appList (.const fnName 0) argTerms) := by
  have hBytes : 512 ≤ cfg.maxBytes := by
    by_cases hlt : cfg.maxBytes < Arrays.minArrayBytes
    · simp [Arrays.evalArrayOp, hlt] at hEval
    · unfold Arrays.minArrayBytes at hlt; omega
  have hNotLt : ¬ (cfg.maxBytes < Arrays.minArrayBytes) := by
    unfold Arrays.minArrayBytes; omega
  have htGoal : Spec.Term.Closed (Spec.Term.appList (.const fnName 0) argTerms) :=
    Spec.Term.Closed.appList trivial hClosed
  have hSplitEnv : _ := hArrEnv
  unfold checkArrayEnv at hSplitEnv
  simp only [Bool.and_eq_true] at hSplitEnv
  rcases hSplitEnv with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hProj⟩, _⟩, hLenL⟩, _⟩, _⟩, _⟩, _⟩, hGo⟩, hSimple⟩, _⟩, hBAWrap⟩
  unfold checkByteArrayWrappers at hBAWrap
  simp only [Bool.and_eq_true] at hBAWrap
  rcases hBAWrap with ⟨hBASzChk, hBAGetChk⟩
  unfold byteArrayEntry? at hEntry
  split at hEntry <;> first | contradiction | simp only [Option.some.injEq] at hEntry
  · -- ByteArray.size
    subst hEntry
    match argTerms, hArity with
    | [tBA], _ =>
      obtain ⟨vBA, rfl, hvBA⟩ := unpack1ValRep hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array1, array1_get0] at hEval
      cases vBA with
      | ctor cname tag fields =>
        dsimp only at hEval
        by_cases h1 : (cname == ``ByteArray.mk && fields.size == 1) = true
        · simp only [h1, dite_true] at hEval
          have ⟨hcnB, hfszB⟩ := Bool.and_eq_true_iff.mp h1
          have hcn : cname = ``ByteArray.mk := beq_iff_eq.mp hcnB
          have hfsz : fields.size = 1 := beq_iff_eq.mp hfszB
          subst hcn
          unfold ValRep at hvBA
          obtain ⟨hcBA, ts, hce, htsLen, hfsRep⟩ := hvBA
          have hts1 : ts.length = 1 := htsLen.trans hfsz
          match ts, hts1 with
          | [tField0], _ =>
            have hf0 : 0 < fields.size := by omega
            have hvF0 : ValRep cfg k W (fields[0]'hf0) tField0 := hfsRep 0 hf0 (by simp)
            cases hvf0 : fields[0]'hf0 with
            | array isVec xs =>
              rw [hvf0] at hEval hvF0
              cases isVec with
              | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
              | false =>
                dsimp only at hEval
                obtain ⟨rfl, hnb⟩ := arraysCheckNatVal_eq hEval
                unfold ValRep at hvF0
                obtain ⟨hcF0, hwf, tList, elemTerms, heF0, hList, hlen, _⟩ := hvF0
                have hSzEq : elemTerms.length = xs.size := hlen.trans (PArray.size_eq hwf).symm
                rcases hce with heBA | ⟨_, b, htsEq, ⟨fBA, hfBA⟩, _⟩ | ⟨hStr, _⟩
                · obtain ⟨fBA, hfBA⟩ := heBA
                  cases hFind : cfg.env.find? ``ByteArray.size with
                  | none => simp [hFind] at hBASzChk
                  | some info =>
                    cases hinfo : info with
                    | defnInfo d =>
                      rw [hFind, hinfo] at hBASzChk
                      simp only [Bool.and_eq_true] at hBASzChk
                      obtain ⟨⟨hsafe, hdlp⟩, hStep⟩ := hBASzChk
                      let σ := mkSig2 tBA tField0
                      have hσ := closed_mkSig2 hcBA hcF0
                      have hAss : AssumptionsHold cfg.env cfg.maxBytes σ
                          [⟨.hole 0, .ctor ``ByteArray.mk [.hole 1]⟩] := by
                        intro a ha; simp at ha; subst ha
                        exact ⟨fun q hq => by simp at hq; subst hq; rfl,
                          by simpa [Pattern.fill, σ, mkSig2] using ⟨fBA, hfBA⟩⟩
                      have hd0 := Pattern.ofTerm_closedAt (Spec.Term.closed_term d.value)
                      obtain ⟨_, hRedBody⟩ := symStepLoop_sound (stop := [``Array.size])
                        (whnfFuel := 128) hσ hAss hBytes 128
                        (p := .app (Pattern.ofTerm (Spec.term d.value)) (.hole 0))
                        (Bool.and_eq_true_iff.mpr ⟨hd0, rfl⟩)
                      change ReducesTo _ _ _ ((arrSymStep cfg.env _ _ _).fill σ) at hRedBody
                      rw [Pattern.beq_eq_true hStep] at hRedBody
                      have heArrSz := evalArraySizeTerm_sound (tTy := .const ``UInt8 0)
                        hBytes hProj hLenL hSimple trivial hcF0 heF0 hList (hSzEq ▸ hnb)
                      have heBody : EvalTo cfg.env cfg.maxBytes
                          (.app (Spec.term d.value) tBA) (.nat xs.size) := by
                        rw [hSzEq] at heArrSz
                        simpa [Pattern.fill, Pattern.fill_ofTerm, σ, mkSig2] using
                          hRedBody.evalTo (by simpa [Pattern.fill_appList, Pattern.fill, σ, mkSig2] using heArrSz)
                      obtain ⟨fBody, hfBody⟩ := heBody
                      let F := max fBA fBody
                      have hfBA' : Spec.eval cfg.env cfg.maxBytes F tBA [] = _ :=
                        ValRep.eval_mono (Nat.le_max_left fBA fBody) hfBA
                      have hfBody' : Spec.eval cfg.env cfg.maxBytes F (Spec.term d.value) [tBA] =
                          some (.nat xs.size) :=
                        ValRep.eval_of_eval_appList (args := [tBA]) (extra := []) hfBody
                          (Nat.le_max_right fBA fBody)
                      refine ValRep.of_nat htGoal ⟨F + 2, ?_⟩
                      have hev := ValRep.eval_appList cfg.env cfg.maxBytes (F + 1)
                        (.const ``ByteArray.size 0) [tBA] []
                      simp only [List.length_cons, List.length_nil, List.append_nil] at hev
                      rw [show F + 2 = (F + 1) + 1 by omega, hev]
                      simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hfBA',
                        Spec.unfoldBytes, hinfo ▸ hFind, hsafe, hdlp, guard, pure, bind, Option.bind, hfBody']
                    | _ => rw [hFind, hinfo] at hBASzChk; simp at hBASzChk
                · injection htsEq with htF0Eq _
                  subst htF0Eq
                  have heProjB : EvalTo cfg.env cfg.maxBytes
                      (.proj ``ByteArray 0 (.lit (.byteArrayVal b)))
                      (.ctor ``Array.mk [.byteList b 0]) :=
                    ⟨2, by simp [Spec.eval, Spec.step, Spec.project]⟩
                  have hFlds := (Spec.Value.ctor.inj (EvalTo.det heF0 heProjB)).2
                  injection hFlds with htListEq _
                  subst htListEq
                  have hElemEq := byteList_listSpec_inv b 0 elemTerms (Nat.zero_le _) hList
                  have hbSz : xs.size = b.size := by
                    have := congrArg List.length hElemEq
                    simp [mkByteTermArray] at this
                    omega
                  refine ValRep.of_nat htGoal ⟨fBA + 2, ?_⟩
                  simp [Spec.Term.appList, Spec.eval, Spec.step, Spec.constant, Spec.primitive?,
                    hfBA, Spec.numeral, ← hbSz, hnb, bind, Option.bind]
                · exact False.elim (name_str_ne (by decide) hStr)
            | _ => rw [hvf0] at hEval; simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
        · simp only [h1, Bool.false_eq_true, dite_false, Option.some.injEq] at hEval
          subst hEval; exact ValRep.of_stuck htGoal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
  · -- ByteArray.getAsNat!
    subst hEntry
    match argTerms, hArity with
    | [tBA, tIdx], _ =>
      obtain ⟨vBA, vIdx, rfl, hvBA, hvIdx⟩ := unpack2ValReps hRep
      unfold Arrays.evalArrayOp at hEval
      simp only [hNotLt, ite_false, dite_array2, array2_get0, array2_get1] at hEval
      cases vBA with
      | ctor cname tag fields =>
        cases vIdx with
        | nat j =>
          dsimp only at hEval
          by_cases h1 : (cname == ``ByteArray.mk && fields.size == 1) = true
          · simp only [h1, dite_true] at hEval
            have ⟨hcnB, hfszB⟩ := Bool.and_eq_true_iff.mp h1
            have hcn : cname = ``ByteArray.mk := beq_iff_eq.mp hcnB
            have hfsz : fields.size = 1 := beq_iff_eq.mp hfszB
            subst hcn
            unfold ValRep at hvBA hvIdx
            obtain ⟨hcBA, ts, hce, htsLen, hfsRep⟩ := hvBA
            have hts1 : ts.length = 1 := htsLen.trans hfsz
            match ts, hts1 with
            | [tField0], _ =>
              have hf0 : 0 < fields.size := by omega
              have hvF0 : ValRep cfg k W (fields[0]'hf0) tField0 := hfsRep 0 hf0 (by simp)
              cases hvf0 : fields[0]'hf0 with
              | array isVec xs =>
                rw [hvf0] at hEval hvF0
                cases isVec with
                | true => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
                | false =>
                  dsimp only at hEval
                  unfold ValRep at hvF0
                  obtain ⟨hcF0, hwf, tList, elemTerms, heF0, hList, hlen, hElems⟩ := hvF0
                  have hSzEq : elemTerms.length = xs.size := hlen.trans (PArray.size_eq hwf).symm
                  have finishGet : ∀ (res : Nat),
                      Spec.numBytes res ≤ cfg.maxBytes →
                      ((xs.size ≤ j ∧ res = 0) ∨
                        ∃ (hltL : j < xs.toList.length) (hltT : j < elemTerms.length),
                          xs.toList[j]'hltL = .word .u8 res ∧
                          WordSpec cfg.env cfg.maxBytes .u8 res (elemTerms[j]'hltT)) →
                      ValRep cfg k W (.nat res)
                        (Spec.Term.appList (.const ``ByteArray.getAsNat! 0) [tBA, tIdx]) := by
                    intro res hnbRes hResCase
                    rcases hce with heBA | ⟨_, b, htsEq, ⟨fBA, hfBA⟩, hBytesSpec⟩ | ⟨hStr, _⟩
                    · obtain ⟨fBA, hfBA⟩ := heBA
                      cases hFind : cfg.env.find? ``ByteArray.getAsNat! with
                      | none => simp [hFind] at hBAGetChk
                      | some info =>
                        cases hinfo : info with
                        | defnInfo d =>
                          rw [hFind, hinfo] at hBAGetChk
                          simp only [Bool.and_eq_true] at hBAGetChk
                          obtain ⟨⟨hsafe, hdlp⟩, hStep⟩ := hBAGetChk
                          let σ := mkSig2 tBA tIdx
                          have hσ := closed_mkSig2 hcBA hvIdx.1
                          have hd0 := Pattern.ofTerm_closedAt (Spec.Term.closed_term d.value)
                          obtain ⟨_, hRedBody⟩ := symStepLoop_sound (assump := [])
                            (stop := [``ByteArray.getAsNat!.go, ``Array.toList, ``ByteArray.data])
                            (whnfFuel := 128) hσ (fun _ h => nomatch h) hBytes 128
                            (p := Pattern.appList (Pattern.ofTerm (Spec.term d.value)) [.hole 0, .hole 1])
                            (Pattern.closedAt_appList hd0 fun q hq => by
                              simp at hq; rcases hq with rfl | rfl <;> rfl)
                          change ReducesTo _ _ _ ((arrSymStep cfg.env [] _ _).fill σ) at hRedBody
                          rw [Pattern.beq_eq_true hStep] at hRedBody
                          have hListBA := ListSpec.of_reducesTo
                            (reducesTo_byteArrayToList hBytes hProj hcBA hcF0 hList.closed ⟨fBA, hfBA⟩ heF0)
                            hList
                          have hGoCase : (elemTerms.length ≤ j ∧ res = 0) ∨
                              ∃ hltT : j < elemTerms.length,
                                WordSpec cfg.env cfg.maxBytes .u8 res (elemTerms[j]'hltT) := by
                            rcases hResCase with ⟨hle, hr0⟩ | ⟨_, hltT, _, hW⟩
                            · exact .inl ⟨by omega, hr0⟩
                            · exact .inr ⟨hltT, hW⟩
                          have heGo := evalByteArrayGo_sound hBytes hGo hvIdx.1 hListBA hvIdx.2 hGoCase
                          have heBody : EvalTo cfg.env cfg.maxBytes
                              (Spec.Term.appList (Spec.term d.value) [tBA, tIdx]) (.nat res) := by
                            simpa [Pattern.fill_appList, Pattern.fill, Pattern.fill_ofTerm, σ, mkSig2] using
                              hRedBody.evalTo (by simpa [Pattern.fill_appList, Pattern.fill, σ, mkSig2] using heGo)
                          obtain ⟨fBody, hfBody⟩ := heBody
                          let F := max fBA fBody
                          have hfBA' : Spec.eval cfg.env cfg.maxBytes F tBA [] = _ :=
                            ValRep.eval_mono (Nat.le_max_left fBA fBody) hfBA
                          have hfBody' : Spec.eval cfg.env cfg.maxBytes F (Spec.term d.value) [tBA, tIdx] =
                              some (.nat res) :=
                            ValRep.eval_of_eval_appList (args := [tBA, tIdx]) (extra := []) hfBody
                              (Nat.le_max_right fBA fBody)
                          refine ValRep.of_nat htGoal ⟨F + 3, ?_⟩
                          have hev := ValRep.eval_appList cfg.env cfg.maxBytes (F + 1)
                            (.const ``ByteArray.getAsNat! 0) [tBA, tIdx] []
                          simp only [List.length_cons, List.length_nil, List.append_nil] at hev
                          rw [show F + 3 = (F + 1) + 2 by omega, hev]
                          simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hfBA',
                            Spec.unfoldBytes, hinfo ▸ hFind, hsafe, hdlp, guard, pure, bind, Option.bind, hfBody']
                        | _ => rw [hFind, hinfo] at hBAGetChk; simp at hBAGetChk
                    · injection htsEq with htF0Eq _
                      subst htF0Eq
                      have heProjB : EvalTo cfg.env cfg.maxBytes
                          (.proj ``ByteArray 0 (.lit (.byteArrayVal b)))
                          (.ctor ``Array.mk [.byteList b 0]) :=
                        ⟨2, by simp [Spec.eval, Spec.step, Spec.project]⟩
                      have hFlds := (Spec.Value.ctor.inj (EvalTo.det heF0 heProjB)).2
                      injection hFlds with htListEq _
                      subst htListEq
                      have hElemEq := byteList_listSpec_inv b 0 elemTerms (Nat.zero_le _) hList
                      have hbSz : xs.size = b.size := by
                        have := congrArg List.length hElemEq
                        simp [mkByteTermArray] at this
                        omega
                      obtain ⟨fIdx, hfIdx⟩ := hvIdx.2
                      let F := max fBA fIdx
                      have hfBA' : Spec.eval cfg.env cfg.maxBytes F tBA [] = _ :=
                        ValRep.eval_mono (Nat.le_max_left fBA fIdx) hfBA
                      have hfIdx' : Spec.eval cfg.env cfg.maxBytes F tIdx [] = _ :=
                        ValRep.eval_mono (Nat.le_max_right fBA fIdx) hfIdx
                      have hIfEq : (if h : j < b.size then (b[j]'h).toNat else 0) = res := by
                        rcases hResCase with ⟨hle, rfl⟩ | ⟨_, hltT, _, hW⟩
                        · have hNot : ¬ (j < b.size) := by omega
                          simp [hNot]
                        · have hjB : j < b.size := by omega
                          simp only [hjB, dite_true]
                          have hTermJ : elemTerms[j]'hltT =
                              .app (.const ``UInt8.ofNat 0) (.lit (.natVal (b[j]'hjB).toNat)) := by
                            simp [hElemEq, mkByteTermArray]
                          rw [hTermJ] at hW
                          exact (u8_wordSpec_det hW (hBytesSpec j hjB)).symm
                      refine ValRep.of_nat htGoal ⟨F + 3, ?_⟩
                      have hev := ValRep.eval_appList cfg.env cfg.maxBytes (F + 1)
                        (.const ``ByteArray.getAsNat! 0) [tBA, tIdx] []
                      simp only [List.length_cons, List.length_nil, List.append_nil] at hev
                      rw [show F + 3 = (F + 1) + 2 by omega, hev]
                      simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hfBA', hfIdx',
                        hIfEq, Spec.numeral, hnbRes, bind, Option.bind]
                    · exact False.elim (name_str_ne (by decide) hStr)
                  by_cases hjLt : j < xs.size
                  · simp only [hjLt, ite_true] at hEval
                    cases hgj : xs.get? j with
                    | none =>
                      rw [hgj] at hEval; simp only [Option.some.injEq] at hEval
                      subst hEval; exact ValRep.of_stuck htGoal
                    | some elem =>
                      rw [hgj] at hEval
                      cases elem with
                      | word wk n =>
                        cases wk with
                        | u8 =>
                          dsimp only at hEval
                          obtain ⟨rfl, hnbN⟩ := arraysCheckNatVal_eq hEval
                          have hltL : j < xs.toList.length := by rwa [← PArray.size_eq hwf]
                          have hltT : j < elemTerms.length := by omega
                          rw [PArray.get?_eq hwf, List.getElem?_eq_getElem hltL] at hgj
                          have hValJ : xs.toList[j]'hltL = .word .u8 n := Option.some.inj hgj
                          have hRepJ := hElems j hltL hltT
                          rw [hValJ] at hRepJ
                          unfold ValRep at hRepJ
                          exact finishGet n hnbN (.inr ⟨hltL, hltT, hValJ, hRepJ⟩)
                        | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
                      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
                  · simp only [hjLt, ite_false] at hEval
                    obtain ⟨rfl, hnb0⟩ := arraysCheckNatVal_eq hEval
                    exact finishGet 0 hnb0 (.inl ⟨by omega, rfl⟩)
              | _ => rw [hvf0] at hEval; simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
          · simp only [h1, Bool.false_eq_true, dite_false, Option.some.injEq] at hEval
            subst hEval; exact ValRep.of_stuck htGoal
        | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal
      | _ => simp at hEval; subst hEval; exact ValRep.of_stuck htGoal

/-! ## 6. Tail-recursive syntactic `List` / `Array` / `Vector` literal extraction -/

def peelMData : Expr → Expr
  | .mdata _ b => peelMData b
  | e => e

@[simp] theorem readTerms_peelMData (e : Expr) (bterms : List Spec.Term) :
    readTerms (peelMData e) bterms = readTerms e bterms := by
  induction e with
  | mdata _ _ ih => simpa [peelMData, readTerms, Spec.read] using ih
  | _ => rfl

theorem resolveArg_rel : ∀ (fuel : Nat) {termEnv : List Spec.Term} {arg : SpineArg} {t : Spec.Term},
    ArgRel termEnv arg t → ArgRel termEnv (resolveArg fuel arg) t
  | 0, _, _, _, h => h
  | fuel + 1, _, (.mdata _ e, lex), _, ⟨bterms, hrel, rfl⟩ =>
    resolveArg_rel fuel ⟨bterms, hrel, rfl⟩
  | fuel + 1, _, (.bvar i, lex), _, ⟨bterms, hrel, rfl⟩ => by
    unfold resolveArg
    cases hget : lex[i]? with
    | none => exact ⟨bterms, hrel, rfl⟩
    | some bk =>
      cases bk with
      | inline e' savedLex =>
        simp only
        obtain ⟨_, hb⟩ := hrel.lookup hget
        cases hb with
        | inline hsaved heq =>
          rw [readTerms_bvar, heq]
          exact resolveArg_rel fuel ⟨_, hsaved, rfl⟩
      | _ => exact ⟨bterms, hrel, rfl⟩
  | _ + 1, _, (.app _ _, _), _, h
  | _ + 1, _, (.lam .., _), _, h
  | _ + 1, _, (.forallE .., _), _, h
  | _ + 1, _, (.letE .., _), _, h
  | _ + 1, _, (.lit _, _), _, h
  | _ + 1, _, (.sort _, _), _, h
  | _ + 1, _, (.const _ _, _), _, h
  | _ + 1, _, (.proj .., _), _, h
  | _ + 1, _, (.fvar _, _), _, h
  | _ + 1, _, (.mvar _, _), _, h => h

def extractListLitLoop : Nat → SpineArg → Array SpineArg → Option (Array SpineArg)
  | 0, _, _ => none
  | rem + 1, cur, acc =>
    let r := resolveArg 16 cur
    match peelMData r.1 with
    | .app f1 a1 =>
      match peelMData f1 with
      | .const n [_] =>
        if n == ``List.nil then some acc else none
      | .app f2 hd =>
        match peelMData f2 with
        | .app f3 _ =>
          match peelMData f3 with
          | .const n [_] =>
            if n == ``List.cons then
              extractListLitLoop rem (a1, r.2) (acc.push (hd, r.2))
            else none
          | _ => none
        | _ => none
      | _ => none
    | _ => none

theorem extractListLitLoop_sound {env : Decls} {maxBytes : Nat}
    (hNilCtor : checkCtorInfo env ``List.nil ``List 1 0 1 0 = true)
    (hConsCtor : checkCtorInfo env ``List.cons ``List 1 1 1 2 = true) :
    ∀ (rem : Nat) (cur : SpineArg) (acc out : Array SpineArg),
      extractListLitLoop rem cur acc = some out →
      ∃ suffix : List SpineArg,
        out.toList = acc.toList ++ suffix ∧
        ∀ (termEnv : List Spec.Term) (tCur : Spec.Term),
          ArgRel termEnv cur tCur →
          ∃ suffixTerms : List Spec.Term,
            ArgsRel termEnv suffix suffixTerms ∧
            ListSpec env maxBytes suffixTerms tCur := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; simp [extractListLitLoop] at h
  | succ rem ih =>
    intro cur acc out hLoop
    unfold extractListLitLoop at hLoop
    dsimp only at hLoop
    cases hp0 : peelMData (resolveArg 16 cur).1 with
    | app f1 a1 =>
      rw [hp0] at hLoop; dsimp only at hLoop
      cases hp1 : peelMData f1 with
      | const n us =>
        rw [hp1] at hLoop
        cases us with
        | nil => simp at hLoop
        | cons u0 usRest =>
          cases usRest with
          | cons _ _ => simp at hLoop
          | nil =>
            dsimp only at hLoop
            split at hLoop <;> simp at hLoop
            next hNilNm =>
              subst hLoop
              have hnEq : n = ``List.nil := beq_iff_eq.mp hNilNm
              subst hnEq
              refine ⟨[], by simp, fun termEnv tCur hCur => ?_⟩
              obtain ⟨bterms, hlex, htEq⟩ := resolveArg_rel 16 hCur
              have hf1 : readTerms f1 bterms = .const ``List.nil 1 := by
                rw [← readTerms_peelMData f1 bterms, hp1]; rfl
              have hTermEq : tCur = .app (.const ``List.nil 1) (readTerms a1 bterms) := by
                rw [htEq, ← readTerms_peelMData (resolveArg 16 cur).1 bterms, hp0]
                exact congrFun (congrArg Spec.Term.app hf1) _
              have hcA1 : Spec.Term.Closed (readTerms a1 bterms) := readTerms_closed a1 hlex
              have heNil := checkCtorInfo_evalTo (maxBytes := maxBytes) hNilCtor
                (paramTerms := [readTerms a1 bterms]) (fieldTerms := []) rfl rfl
              rw [hTermEq]
              exact ⟨[], ArgsRel.nil, ⟨trivial, hcA1⟩, by simpa [Spec.Term.appList] using heNil⟩
      | app f2 hd =>
        rw [hp1] at hLoop; dsimp only at hLoop
        cases hp2 : peelMData f2 with
        | app f3 ty =>
          rw [hp2] at hLoop; dsimp only at hLoop
          cases hp3 : peelMData f3 with
          | const n us =>
            rw [hp3] at hLoop
            cases us with
            | nil => simp at hLoop
            | cons u0 usRest =>
              cases usRest with
              | cons _ _ => simp at hLoop
              | nil =>
                dsimp only at hLoop
                split at hLoop <;> try contradiction
                next hConsNm =>
                  have hnEq : n = ``List.cons := beq_iff_eq.mp hConsNm
                  subst hnEq
                  obtain ⟨suffix', houtEq, hSub⟩ :=
                    ih (a1, (resolveArg 16 cur).2) (acc.push (hd, (resolveArg 16 cur).2)) out hLoop
                  refine ⟨(hd, (resolveArg 16 cur).2) :: suffix', ?_,
                    fun termEnv tCur hCur => ?_⟩
                  · simp [houtEq, Array.push, List.concat_eq_append, List.append_assoc]
                  · obtain ⟨bterms, hlex, htEq⟩ := resolveArg_rel 16 hCur
                    have hf3 : readTerms f3 bterms = .const ``List.cons 1 := by
                      rw [← readTerms_peelMData f3 bterms, hp3]; rfl
                    have hf2 : readTerms f2 bterms =
                        .app (.const ``List.cons 1) (readTerms ty bterms) := by
                      rw [← readTerms_peelMData f2 bterms, hp2]
                      exact congrFun (congrArg Spec.Term.app hf3) _
                    have hf1 : readTerms f1 bterms =
                        .app (.app (.const ``List.cons 1) (readTerms ty bterms))
                          (readTerms hd bterms) := by
                      rw [← readTerms_peelMData f1 bterms, hp1]
                      exact congrFun (congrArg Spec.Term.app hf2) _
                    have hTermEq : tCur = Spec.Term.appList (.const ``List.cons 1)
                        [readTerms ty bterms, readTerms hd bterms, readTerms a1 bterms] := by
                      rw [htEq, ← readTerms_peelMData (resolveArg 16 cur).1 bterms, hp0]
                      exact congrFun (congrArg Spec.Term.app hf1) _
                    let tTy := readTerms ty bterms
                    let tHd := readTerms hd bterms
                    let tTl := readTerms a1 bterms
                    have hcTy : Spec.Term.Closed tTy := readTerms_closed ty hlex
                    have hcHd : Spec.Term.Closed tHd := readTerms_closed hd hlex
                    have hcTl : Spec.Term.Closed tTl := readTerms_closed a1 hlex
                    obtain ⟨tailTerms, hTailRel, hTailSpec⟩ :=
                      hSub termEnv tTl ⟨bterms, hlex, rfl⟩
                    have heCons := checkCtorInfo_evalTo (maxBytes := maxBytes) hConsCtor
                      (paramTerms := [tTy]) (fieldTerms := [tHd, tTl]) rfl rfl
                    rw [hTermEq]
                    exact ⟨tHd :: tailTerms,
                      ArgsRel.cons ⟨bterms, hlex, rfl⟩ hTailRel,
                      ⟨⟨⟨trivial, hcTy⟩, hcHd⟩, hcTl⟩, hcHd, tTl, hTailSpec,
                      by simpa [tTy, tHd, tTl, Spec.Term.appList] using heCons⟩
          | _ => rw [hp3] at hLoop; simp at hLoop
        | _ => rw [hp2] at hLoop; simp at hLoop
      | _ => rw [hp1] at hLoop; simp at hLoop
    | _ => rw [hp0] at hLoop; simp at hLoop

def extractListLit? (arg : SpineArg) : Option (Array SpineArg) :=
  match extractListLitLoop (maxItems + 1) arg #[] with
  | some elems => if elems.size ≤ maxItems then some elems else none
  | none => none

def extractConsListLit? (hd tl : SpineArg) : Option (Array SpineArg) :=
  match extractListLitLoop (maxItems + 1) tl #[hd] with
  | some elems => if elems.size ≤ maxItems then some elems else none
  | none => none

def extractArrayLit? (arg : SpineArg) : Option (Array SpineArg) :=
  let r := resolveArg 16 arg
  match peelMData r.1 with
  | .app f1 listExpr =>
    match peelMData f1 with
    | .app f2 _ =>
      match peelMData f2 with
      | .const n [_] =>
        if n == ``Array.mk || n == ``List.toArray then
          extractListLit? (listExpr, r.2)
        else none
      | _ => none
    | _ => none
  | _ => none

theorem extractListLit?_sound {env : Decls} {maxBytes : Nat}
    {arg : SpineArg} {elems : Array SpineArg}
    {termEnv : List Spec.Term} {tList : Spec.Term}
    (hArrEnv : checkArrayEnv env = true)
    (hEx : extractListLit? arg = some elems)
    (hArg : ArgRel termEnv arg tList) :
    elems.size ≤ maxItems ∧
      ∃ elemTerms : List Spec.Term,
        ArgsRel termEnv elems.toList elemTerms ∧
        ListSpec env maxBytes elemTerms tList := by
  have ⟨hNilCtor, hConsCtor⟩ :
      checkCtorInfo env ``List.nil ``List 1 0 1 0 = true ∧
      checkCtorInfo env ``List.cons ``List 1 1 1 2 = true := by
    unfold checkArrayEnv at hArrEnv
    have hCtors : checkArrayCtors env = true := by
      simp only [Bool.and_eq_true] at hArrEnv
      exact hArrEnv.1.1.1.1.1.1.1.1.1.1.1
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact ⟨hCtors.1.1.1.1.1, hCtors.1.1.1.1.2⟩
  unfold extractListLit? at hEx
  cases hLoop : extractListLitLoop (maxItems + 1) arg #[] with
  | none => simp [hLoop] at hEx
  | some out =>
    rw [hLoop] at hEx; dsimp only at hEx
    split at hEx <;> simp at hEx
    next hle =>
      subst out
      obtain ⟨suffix, houtEq, hSpec⟩ :=
        extractListLitLoop_sound (maxBytes := maxBytes) hNilCtor hConsCtor
          (maxItems + 1) arg #[] elems hLoop
      have houtEq' : elems.toList = suffix := by simpa using houtEq
      rw [← houtEq'] at hSpec
      exact ⟨hle, hSpec termEnv tList hArg⟩

theorem extractConsListLit?_sound {env : Decls} {maxBytes : Nat}
    {hd tl : SpineArg} {elems : Array SpineArg}
    {termEnv : List Spec.Term} {tTy tHd tTl : Spec.Term}
    (hArrEnv : checkArrayEnv env = true)
    (hEx : extractConsListLit? hd tl = some elems)
    (hcTy : Spec.Term.Closed tTy)
    (hHd : ArgRel termEnv hd tHd)
    (hTl : ArgRel termEnv tl tTl) :
    elems.size ≤ maxItems ∧
      ∃ elemTerms : List Spec.Term,
        ArgsRel termEnv elems.toList elemTerms ∧
        ListSpec env maxBytes elemTerms
          (Spec.Term.appList (.const ``List.cons 1) [tTy, tHd, tTl]) := by
  have ⟨hNilCtor, hConsCtor⟩ :
      checkCtorInfo env ``List.nil ``List 1 0 1 0 = true ∧
      checkCtorInfo env ``List.cons ``List 1 1 1 2 = true := by
    unfold checkArrayEnv at hArrEnv
    have hCtors : checkArrayCtors env = true := by
      simp only [Bool.and_eq_true] at hArrEnv
      exact hArrEnv.1.1.1.1.1.1.1.1.1.1.1
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact ⟨hCtors.1.1.1.1.1, hCtors.1.1.1.1.2⟩
  unfold extractConsListLit? at hEx
  cases hLoop : extractListLitLoop (maxItems + 1) tl #[hd] with
  | none => simp [hLoop] at hEx
  | some out =>
    rw [hLoop] at hEx; dsimp only at hEx
    split at hEx <;> simp at hEx
    next hle =>
      subst out
      obtain ⟨suffix, houtEq, hSpec⟩ :=
        extractListLitLoop_sound (maxBytes := maxBytes) hNilCtor hConsCtor
          (maxItems + 1) tl #[hd] elems hLoop
      obtain ⟨tailTerms, hTailRel, hTailSpec⟩ := hSpec termEnv tTl hTl
      have hcHd : Spec.Term.Closed tHd := hHd.closed
      have hcTl : Spec.Term.Closed tTl := hTl.closed
      have heCons := checkCtorInfo_evalTo (maxBytes := maxBytes) hConsCtor
        (paramTerms := [tTy]) (fieldTerms := [tHd, tTl]) rfl rfl
      refine ⟨hle, tHd :: tailTerms, ?_,
        ⟨⟨⟨trivial, hcTy⟩, hcHd⟩, hcTl⟩, hcHd, tTl, hTailSpec,
        by simpa [Spec.Term.appList] using heCons⟩
      have hListEq : elems.toList = hd :: suffix := by simpa using houtEq
      rw [hListEq]
      exact ArgsRel.cons hHd hTailRel

theorem arrayOrToArray_evalTo {env : Decls} {maxBytes : Nat}
    {fnName : Name} {tTy tList : Spec.Term}
    (hArrEnv : checkArrayEnv env = true)
    (hBytes : 512 ≤ maxBytes)
    (hName : (fnName == ``Array.mk || fnName == ``List.toArray) = true)
    (hcTy : Spec.Term.Closed tTy) (hcList : Spec.Term.Closed tList) :
    EvalTo env maxBytes (Spec.Term.appList (.const fnName 1) [tTy, tList])
      (.ctor ``Array.mk [tList]) := by
  have ⟨hArrCtor, hProj⟩ :
      checkCtorInfo env ``Array.mk ``Array 1 0 1 1 = true ∧
      checkArrayProjections env = true := by
    unfold checkArrayEnv at hArrEnv
    simp only [Bool.and_eq_true] at hArrEnv
    have hCtors := hArrEnv.1.1.1.1.1.1.1.1.1.1.1
    have hPr := hArrEnv.1.1.1.1.1.1.1.1.1.1.2
    unfold checkArrayCtors at hCtors; simp only [Bool.and_eq_true] at hCtors
    exact ⟨hCtors.1.1.1.2, hPr⟩
  have heMk : EvalTo env maxBytes
      (Spec.Term.appList (.const ``Array.mk 1) [tTy, tList])
      (.ctor ``Array.mk [tList]) := by
    simpa [Spec.Term.appList] using
      checkCtorInfo_evalTo (maxBytes := maxBytes) hArrCtor
        (paramTerms := [tTy]) (fieldTerms := [tList]) rfl rfl
  rcases Bool.or_eq_true_iff.mp hName with h1 | h2
  · rw [beq_iff_eq.mp h1]; exact heMk
  · rw [beq_iff_eq.mp h2]
    exact (reducesTo_listToArray hBytes hProj hcTy hcList).evalTo heMk

theorem extractArrayLit?_sound {env : Decls} {maxBytes : Nat}
    {arg : SpineArg} {elems : Array SpineArg}
    {termEnv : List Spec.Term} {tArr : Spec.Term}
    (hArrEnv : checkArrayEnv env = true)
    (hBytes : 512 ≤ maxBytes)
    (hEx : extractArrayLit? arg = some elems)
    (hArg : ArgRel termEnv arg tArr) :
    elems.size ≤ maxItems ∧
      ∃ (tList : Spec.Term) (elemTerms : List Spec.Term),
        ArgsRel termEnv elems.toList elemTerms ∧
        EvalTo env maxBytes tArr (.ctor ``Array.mk [tList]) ∧
        ListSpec env maxBytes elemTerms tList := by
  unfold extractArrayLit? at hEx
  dsimp only at hEx
  cases hp0 : peelMData (resolveArg 16 arg).1 with
  | app f1 listExpr =>
    rw [hp0] at hEx; dsimp only at hEx
    cases hp1 : peelMData f1 with
    | app f2 tyExpr =>
      rw [hp1] at hEx; dsimp only at hEx
      cases hp2 : peelMData f2 with
      | const n us =>
        rw [hp2] at hEx
        cases us with
        | nil => simp at hEx
        | cons u0 usRest =>
          cases usRest with
          | cons _ _ => simp at hEx
          | nil =>
            dsimp only at hEx
            split at hEx <;> try contradiction
            next hName =>
              obtain ⟨bterms, hlex, htEq⟩ := resolveArg_rel 16 hArg
              have hf2 : readTerms f2 bterms = .const n 1 := by
                rw [← readTerms_peelMData f2 bterms, hp2]; rfl
              have hf1 : readTerms f1 bterms = .app (.const n 1) (readTerms tyExpr bterms) := by
                rw [← readTerms_peelMData f1 bterms, hp1]
                exact congrFun (congrArg Spec.Term.app hf2) _
              have hTermEq : tArr = Spec.Term.appList (.const n 1)
                  [readTerms tyExpr bterms, readTerms listExpr bterms] := by
                rw [htEq, ← readTerms_peelMData (resolveArg 16 arg).1 bterms, hp0]
                exact congrFun (congrArg Spec.Term.app hf1) _
              let tTy := readTerms tyExpr bterms
              let tList := readTerms listExpr bterms
              have hcTy : Spec.Term.Closed tTy := readTerms_closed tyExpr hlex
              have hcList : Spec.Term.Closed tList := readTerms_closed listExpr hlex
              obtain ⟨hle, elemTerms, hElemRel, hLSpec⟩ :=
                extractListLit?_sound (maxBytes := maxBytes) hArrEnv hEx ⟨bterms, hlex, rfl⟩
              have heArr := arrayOrToArray_evalTo hArrEnv hBytes hName hcTy hcList
              rw [hTermEq]
              exact ⟨hle, tList, elemTerms, hElemRel, heArr, hLSpec⟩
      | _ => rw [hp2] at hEx; simp at hEx
    | _ => rw [hp1] at hEx; simp at hEx
  | _ => rw [hp0] at hEx; simp at hEx

inductive SeqLitMatch where
  | list (elems : Array SpineArg)
  | array (elems : Array SpineArg)
  | vector (elems : Array SpineArg)

def matchSeqLit? (fnName : Name) (ulen : Nat) (args : List SpineArg) : Option SeqLitMatch :=
  if ulen != 1 then
    none
  else if fnName == ``List.cons then
    match args with
    | [_, hd, tl] => (extractConsListLit? hd tl).map .list
    | _ => none
  else if fnName == ``Array.mk || fnName == ``List.toArray then
    match args with
    | [_, listArg] => (extractListLit? listArg).map .array
    | _ => none
  else if fnName == ``Vector.mk then
    match args with
    | [_, _, arrArg, _] => (extractArrayLit? arrArg).map .vector
    | _ => none
  else
    none

end

end Lean.Kernel.VM

