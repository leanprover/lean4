module

public import Verif.VerifiedLcnfImpure.Passes.CoalesceRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Semantics.Impure.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
import all Lean.Compiler.LCNF.Semantics.Generic.All
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
Pure passes `Code.borrowProj` (top-down `borrowProjectionChain?`) and `Code.borrowDiscr`
(bottom-up `borrowDiscr?`), their relational characterizations, syntactic invariants
(`binders`, `fv`, `jfv`, `CasesWF`, `ImpureTypesKnown`, `NullaryIn`, `NGenFresh`), and
Impure-level semantic preservation (`Impure.Code.Wp`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.CoalSpec

open Sem ImpureType

/-! ## Pure passes `Code.borrowProj` and `Code.borrowDiscr` -/

/-- Top-down application of `borrowProjectionChain?`. -/
def Code.borrowProj (code : Code .impure) : Code .impure :=
  match code with
  | .let decl k =>
    let k' := (borrowProjectionChain? decl k).getD k
    have : sizeOf k' < sizeOf (Code.let decl k) :=
      Nat.lt_of_le_of_lt borrowProjectionChain?_sizeOf (by simp; omega)
    .let decl (Code.borrowProj k')
  | .letValues rs f as k h => .letValues rs f as (Code.borrowProj k) h
  | .jp decl k =>
    .jp ⟨decl.fvarId, decl.binderName, decl.params, decl.type, Code.borrowProj decl.value⟩
      (Code.borrowProj k)
  | .cases c =>
    .cases (c.updateAlts (c.alts.attach.map fun ⟨alt, _⟩ =>
      alt.updateCode (Code.borrowProj alt.getCode)))
  | .inc x n chk p k h => .inc x n chk p (Code.borrowProj k) h
  | .dec x n chk p o k h => .dec x n chk p o (Code.borrowProj k) h
  | .del x k h => .del x (Code.borrowProj k) h
  | .oset x i y k h => .oset x i y (Code.borrowProj k) h
  | .uset x i y k h => .uset x i y (Code.borrowProj k) h
  | .sset x i o y ty k h => .sset x i o y ty (Code.borrowProj k) h
  | .setTag x i k h => .setTag x i (Code.borrowProj k) h
  | .return .. | .returnValues .. | .jmp .. | .unreach .. | .fun .. => code
termination_by sizeOf code

def Decl.borrowProj (decl : Decl .impure) : Decl .impure :=
  { decl with value := decl.value.mapCode Code.borrowProj }

/-- Bottom-up application of `borrowDiscr?`. -/
def Code.borrowDiscr (code : Code .impure) : Code .impure :=
  match code with
  | .let decl k =>
    let k' := Code.borrowDiscr k
    .let decl ((borrowDiscr? decl k').getD k')
  | .letValues rs f as k h => .letValues rs f as (Code.borrowDiscr k) h
  | .jp decl k =>
    .jp ⟨decl.fvarId, decl.binderName, decl.params, decl.type, Code.borrowDiscr decl.value⟩
      (Code.borrowDiscr k)
  | .cases c =>
    .cases (c.updateAlts (c.alts.attach.map fun ⟨alt, _⟩ =>
      alt.updateCode (Code.borrowDiscr alt.getCode)))
  | .inc x n chk p k h => .inc x n chk p (Code.borrowDiscr k) h
  | .dec x n chk p o k h => .dec x n chk p o (Code.borrowDiscr k) h
  | .del x k h => .del x (Code.borrowDiscr k) h
  | .oset x i y k h => .oset x i y (Code.borrowDiscr k) h
  | .uset x i y k h => .uset x i y (Code.borrowDiscr k) h
  | .sset x i o y ty k h => .sset x i o y ty (Code.borrowDiscr k) h
  | .setTag x i k h => .setTag x i (Code.borrowDiscr k) h
  | .return .. | .returnValues .. | .jmp .. | .unreach .. | .fun .. => code
termination_by sizeOf code

def Decl.borrowDiscr (decl : Decl .impure) : Decl .impure :=
  { decl with value := decl.value.mapCode Code.borrowDiscr }

/-! ## Relational specification of `borrowProjectionChain?` -/

/-- A scalar or unbox projection reading from `parent`. -/
def IsScalarRead (v : LetValue .impure) (parent : FVarId) : Prop :=
  (∃ h, v = .unbox parent h) ∨
  (∃ i h, v = .uproj i parent h) ∨
  (∃ n off h, v = .sproj n off parent h)

/-- Relational specification of `borrowProjectionChain?.go`. -/
inductive BorrowProjTail (root : FVarId) (dropChk : Bool) (dropObjs? : Option Nat) :
    FVarId → Code .impure → Code .impure → Prop
  | oprojLast {parent : FVarId} {next : LetDecl .impure} {i n : Nat}
      {chk dchk : Bool} {dobjs? : Option Nat} {rest : Code .impure} {h1 h2 h3}
      (hv : next.value = .oproj i parent h1) :
      BorrowProjTail root dropChk dropObjs? parent
        (.let next (.inc next.fvarId n chk false (.dec parent 1 dchk false dobjs? rest h3) h2))
        (.let next (.inc next.fvarId n chk false (.dec root 1 dropChk false dropObjs? rest h3) h2))
  | oprojChain {parent : FVarId} {next : LetDecl .impure} {i : Nat}
      {chk dchk : Bool} {dobjs? : Option Nat} {rest tail' : Code .impure} {h1 h2 h3}
      (hv : next.value = .oproj i parent h1)
      (htail : BorrowProjTail root dropChk dropObjs? next.fvarId rest tail') :
      BorrowProjTail root dropChk dropObjs? parent
        (.let next (.inc next.fvarId 1 chk false (.dec parent 1 dchk false dobjs? rest h3) h2))
        (.let next tail')
  | scalarRead {parent : FVarId} {next : LetDecl .impure}
      {dchk : Bool} {dobjs? : Option Nat} {rest : Code .impure} {h3}
      (hv : IsScalarRead next.value parent) :
      BorrowProjTail root dropChk dropObjs? parent
        (.let next (.dec parent 1 dchk false dobjs? rest h3))
        (.let next (.dec root 1 dropChk false dropObjs? rest h3))

/-- Relational specification of `borrowProjectionChain? d k = some k'`. -/
inductive BorrowProjStep (d : LetDecl .impure) : Code .impure → Code .impure → Prop
  | mk {root : FVarId} {i : Nat} {chk dropChk : Bool} {dropObjs? : Option Nat}
      {rest k' : Code .impure} {h1 h2 h3}
      (hv : d.value = .oproj i root h1)
      (htail : BorrowProjTail root dropChk dropObjs? d.fvarId rest k') :
      BorrowProjStep d
        (.inc d.fvarId 1 chk false (.dec root 1 dropChk false dropObjs? rest h3) h2)
        k'

private theorem borrowProjectionChain?_go_spec
    {root : FVarId} {dropChk : Bool} {dropObjs? : Option Nat} {dropRest : Code .impure}
    {parent : FVarId} {code out : Code .impure}
    (h : borrowProjectionChain?.go (.dec root 1 dropChk false dropObjs? dropRest) parent code = some out) :
    BorrowProjTail root dropChk dropObjs? parent code out := by
  match code with
  | .let next k =>
    unfold borrowProjectionChain?.go at h
    cases hv : next.value <;> simp only [hv] at h
    case oproj i x h1 =>
      cases k with
      | inc y n chk pers k' h2 =>
        cases pers
        · cases k' with
          | dec z m dchk dpers dobjs? rest h3 =>
            cases m with
            | zero => simp at h
            | succ m =>
              cases m with
              | succ _ => simp at h
              | zero =>
                cases dpers
                · simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
                  split at h
                  · rename_i hg
                    simp only [Bool.and_eq_true, beq_iff_eq] at hg
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hg
                    simp only [Option.bind_some] at h
                    split at h
                    · rename_i hn1
                      have hn1' : n = 1 := beq_iff_eq.1 hn1
                      subst hn1'
                      cases htail : borrowProjectionChain?.go (.dec root 1 dropChk false dropObjs? dropRest) next.fvarId rest with
                      | some tail =>
                        simp only [htail, Option.some.injEq] at h
                        subst h
                        exact .oprojChain hv (borrowProjectionChain?_go_spec htail)
                      | none =>
                        simp only [htail, Option.some.injEq] at h
                        subst h
                        simpa [Code.updateCont!] using BorrowProjTail.oprojLast hv
                    · simp only [Option.some.injEq] at h
                      subst h
                      simpa [Code.updateCont!] using BorrowProjTail.oprojLast hv
                  · cases h
                · simp at h
          | _ => simp at h
        · simp at h
      | _ => simp at h
    case uproj i x h1 =>
      cases k with
      | dec z m dchk dpers dobjs? rest h3 =>
        cases m with
        | zero => simp at h
        | succ m =>
          cases m with
          | succ _ => simp at h
          | zero =>
            cases dpers
            · simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
              split at h
              · rename_i hg
                simp only [Bool.and_eq_true, beq_iff_eq] at hg
                obtain ⟨rfl, rfl⟩ := hg
                simp only [Option.bind_some, Option.some.injEq] at h
                subst h
                simpa [Code.updateCont!] using BorrowProjTail.scalarRead (.inr (.inl ⟨i, h1, hv⟩))
              · cases h
            · simp at h
      | _ => simp at h
    case sproj n off x h1 =>
      cases k with
      | dec z m dchk dpers dobjs? rest h3 =>
        cases m with
        | zero => simp at h
        | succ m =>
          cases m with
          | succ _ => simp at h
          | zero =>
            cases dpers
            · simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
              split at h
              · rename_i hg
                simp only [Bool.and_eq_true, beq_iff_eq] at hg
                obtain ⟨rfl, rfl⟩ := hg
                simp only [Option.bind_some, Option.some.injEq] at h
                subst h
                simpa [Code.updateCont!] using BorrowProjTail.scalarRead (.inr (.inr ⟨n, off, h1, hv⟩))
              · cases h
            · simp at h
      | _ => simp at h
    case unbox x h1 =>
      cases k with
      | dec z m dchk dpers dobjs? rest h3 =>
        cases m with
        | zero => simp at h
        | succ m =>
          cases m with
          | succ _ => simp at h
          | zero =>
            cases dpers
            · simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
              split at h
              · rename_i hg
                simp only [Bool.and_eq_true, beq_iff_eq] at hg
                obtain ⟨rfl, rfl⟩ := hg
                simp only [Option.bind_some, Option.some.injEq] at h
                subst h
                simpa [Code.updateCont!] using BorrowProjTail.scalarRead (.inl ⟨h1, hv⟩)
              · cases h
            · simp at h
      | _ => simp at h
    all_goals simp at h
  | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach ..
  | .oset .. | .uset .. | .sset .. | .setTag .. | .inc .. | .dec .. | .del ..
  | .letValues .. | .returnValues .. =>
    simp [borrowProjectionChain?.go] at h
termination_by sizeOf code

theorem borrowProjectionChain?_spec {d : LetDecl .impure} {k k' : Code .impure}
    (h : borrowProjectionChain? d k = some k') :
    BorrowProjStep d k k' := by
  unfold borrowProjectionChain? at h
  cases hv : d.value <;> simp only [hv] at h
  case oproj i x h1 =>
    cases k with
    | inc y n chk pers drop h2 =>
      cases n with
      | zero => simp at h
      | succ n =>
        cases n with
        | succ _ => simp at h
        | zero =>
          cases pers
          · cases drop with
            | dec z m dropChk dpers dropObjs? rest h3 =>
              cases m with
              | zero => simp at h
              | succ m =>
                cases m with
                | succ _ => simp at h
                | zero =>
                  cases dpers
                  · simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
                    split at h
                    · rename_i hg
                      simp only [Bool.and_eq_true, beq_iff_eq] at hg
                      obtain ⟨rfl, rfl⟩ := hg
                      simp only [Option.bind_some] at h
                      exact .mk hv (borrowProjectionChain?_go_spec h)
                    · cases h
                  · simp at h
            | _ => simp at h
          · simp at h
    | _ => simp at h
  all_goals simp at h

/-! ## Relational specification of `borrowDiscr?` -/

/-- Relational specification of `borrowDiscr?.project`. -/
inductive BorrowDiscrProject (root : FVarId) (dropChk : Bool) (discr : FVarId) :
    FVarId → Code .impure → Code .impure → Prop
  | last {x : FVarId} {d : LetDecl .impure} {i n : Nat}
      {chk dchk : Bool} {dobjs? : Option Nat} {rest : Code .impure} {h1 h2 h3}
      (hv : d.value = .oproj i x h1) :
      BorrowDiscrProject root dropChk discr x
        (.let d (.inc d.fvarId n chk false (.dec discr 1 dchk false dobjs? rest h3) h2))
        (.let d (.inc d.fvarId n chk false (.dec root 1 dropChk false none rest h3) h2))
  | step {x : FVarId} {d : LetDecl .impure} {i : Nat} {k k' : Code .impure} {h1}
      (hv : d.value = .oproj i x h1)
      (hk : BorrowDiscrProject root dropChk discr d.fvarId k k') :
      BorrowDiscrProject root dropChk discr x (.let d k) (.let d k')

/-- Relational specification of the `cases` alternatives rewritten by `borrowDiscr?`. -/
inductive BorrowDiscrAlts (root : FVarId) (dropChk : Bool) (discr : FVarId) :
    List (Alt .impure) → List (Alt .impure) → Prop
  | nil : BorrowDiscrAlts root dropChk discr [] []
  | scalar {info : CtorInfo} {arm : Code .impure} {h hdec as as'}
      (hsc : info.isScalar = true)
      (hrest : BorrowDiscrAlts root dropChk discr as as') :
      BorrowDiscrAlts root dropChk discr
        (.ctorAlt info arm h :: as)
        (.ctorAlt info (.dec root 1 dropChk false none arm hdec) h :: as')
  | heap {info : CtorInfo} {arm arm' : Code .impure} {h as as'}
      (hsc : info.isScalar = false)
      (harm : BorrowDiscrProject root dropChk discr discr arm arm')
      (hrest : BorrowDiscrAlts root dropChk discr as as') :
      BorrowDiscrAlts root dropChk discr
        (.ctorAlt info arm h :: as)
        (.ctorAlt info arm' h :: as')

/-- Relational specification of `borrowDiscr?.before`. -/
inductive BorrowDiscrBefore (root : FVarId) :
    FVarId → Code .impure → Code .impure → Prop
  | proj {x : FVarId} {d : LetDecl .impure} {i : Nat} {k k' : Code .impure} {h1}
      (hv : d.value = .oproj i x h1)
      (hk : BorrowDiscrBefore root d.fvarId k k') :
      BorrowDiscrBefore root x (.let d k) (.let d k')
  | split {x : FVarId} {chk dropChk : Bool} {cs : Cases .impure} {alts' : Array (Alt .impure)}
      {h2 h3}
      (hdiscr : cs.discr = x)
      (halts : BorrowDiscrAlts root dropChk x cs.alts.toList alts'.toList) :
      BorrowDiscrBefore root x
        (.inc x 1 chk false (.dec root 1 dropChk false none (.cases cs) h3) h2)
        (.cases (cs.updateAlts alts'))

/-- Relational specification of `borrowDiscr? d k = some k'`. -/
inductive BorrowDiscrStep (d : LetDecl .impure) : Code .impure → Code .impure → Prop
  | mk {root : FVarId} {i : Nat} {k k' : Code .impure} {h1}
      (hv : d.value = .oproj i root h1)
      (hbefore : BorrowDiscrBefore root d.fvarId k k') :
      BorrowDiscrStep d k k'

private theorem borrowDiscr?_project_spec
    {root : FVarId} {dropChk : Bool} {dropCont : Code .impure} {hdec}
    {discr x : FVarId} {code out : Code .impure}
    (h : borrowDiscr?.project (.dec root 1 dropChk false none dropCont hdec) discr x code = some out) :
    BorrowDiscrProject root dropChk discr x code out := by
  match code with
  | .let d k =>
    unfold borrowDiscr?.project at h
    cases hv : d.value <;> simp only [hv] at h
    case oproj i y h1 =>
      simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
      split at h
      · rename_i hyx
        have hyx' : y = x := beq_iff_eq.1 hyx
        subst hyx'
        simp only [Option.bind_some] at h
        cases k with
        | inc field n chk pers k' h2 =>
          cases pers
          · cases k' with
            | dec z m dchk dpers dobjs? rest h3 =>
              cases m with
              | zero =>
                simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
                obtain ⟨k', hk', rfl⟩ := h
                exact .step hv (borrowDiscr?_project_spec hk')
              | succ m =>
                cases m with
                | succ _ =>
                  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
                  obtain ⟨k', hk', rfl⟩ := h
                  exact .step hv (borrowDiscr?_project_spec hk')
                | zero =>
                  cases dpers
                  · simp only [Nat.zero_add] at h
                    split at h
                    · rename_i hfz
                      simp only [Bool.and_eq_true, beq_iff_eq] at hfz
                      obtain ⟨rfl, rfl⟩ := hfz
                      simp only [Option.bind_some, Option.some.injEq,
                        Code.updateCont!] at h
                      subst h
                      exact .last hv
                    · simp [failure, Alternative.failure] at h
                  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
                    obtain ⟨k', hk', rfl⟩ := h
                    exact .step hv (borrowDiscr?_project_spec hk')
            | _ =>
              simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
              obtain ⟨k', hk', rfl⟩ := h
              exact .step hv (borrowDiscr?_project_spec hk')
          · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨k', hk', rfl⟩ := h
            exact .step hv (borrowDiscr?_project_spec hk')
        | _ =>
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨k', hk', rfl⟩ := h
          exact .step hv (borrowDiscr?_project_spec hk')
      · cases h
    all_goals simp at h
  | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach ..
  | .oset .. | .uset .. | .sset .. | .setTag .. | .inc .. | .dec .. | .del ..
  | .letValues .. | .returnValues .. =>
    simp [borrowDiscr?.project] at h
termination_by sizeOf code

private theorem borrowDiscr?_forIn_alts
    {root : FVarId} {dropChk : Bool} {dropCont : Code .impure} {hdec} {x : FVarId}
    (alts : List (Alt .impure)) (acc out : Array (Alt .impure))
    (h : forIn (m := Option) alts acc (fun alt r =>
      match alt with
      | .ctorAlt i arm _ =>
        if i.isScalar = true then
          some (ForInStep.yield (r.push (alt.updateCode ((Code.dec root 1 dropChk false none dropCont hdec).updateCont! arm))))
        else
          (borrowDiscr?.project (.dec root 1 dropChk false none dropCont hdec) x x arm).bind fun arm' =>
            some (ForInStep.yield (r.push (alt.updateCode arm')))
      | _ => none) = some out) :
    ∃ newAlts : List (Alt .impure),
      out.toList = acc.toList ++ newAlts ∧ BorrowDiscrAlts root dropChk x alts newAlts := by
  induction alts generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, .nil⟩
  | cons alt rest ih =>
    simp only [List.forIn_cons, bind] at h
    cases alt with
    | ctorAlt info arm hh =>
      by_cases hsc : info.isScalar = true
      · simp only [hsc, ↓reduceIte, Option.bind_some] at h
        obtain ⟨newRest, hout, hrel⟩ := ih (acc.push _) h
        refine ⟨.ctorAlt info (.dec root 1 dropChk false none arm hdec) hh :: newRest, ?_,
          .scalar hsc hrel⟩
        simpa [Array.toList_push, List.append_assoc, Alt.updateCode, Code.updateCont!] using hout
      · simp only [hsc, ↓reduceIte, Bool.false_eq_true] at h
        rw [Option.bind_assoc, Option.bind_eq_some_iff] at h
        obtain ⟨arm', harm', hrest⟩ := h
        simp only [Option.bind_some] at hrest
        obtain ⟨newRest, hout, hrel⟩ := ih (acc.push _) hrest
        have hsc' : info.isScalar = false := Bool.eq_false_iff.2 hsc
        refine ⟨.ctorAlt info arm' hh :: newRest, ?_,
          .heap hsc' (borrowDiscr?_project_spec harm') hrel⟩
        simpa [Array.toList_push, List.append_assoc, Alt.updateCode] using hout
    | default _ => simp at h
    | alt _ _ _ hh => nomatch hh

private theorem borrowDiscr?_before_spec
    {root x : FVarId} {code out : Code .impure}
    (h : borrowDiscr?.before root x code = some out) :
    BorrowDiscrBefore root x code out := by
  match code with
  | .let d k =>
    unfold borrowDiscr?.before at h
    cases hv : d.value <;> simp only [hv] at h
    case oproj i y h1 =>
      simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
      split at h
      · rename_i hyx
        have hyx' : y = x := beq_iff_eq.1 hyx
        subst hyx'
        simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨k', hk', rfl⟩ := h
        simp only [Code.updateCont!]
        exact .proj hv (borrowDiscr?_before_spec hk')
      · cases h
    all_goals simp at h
  | .inc y n chk pers drop h2 =>
    unfold borrowDiscr?.before at h
    cases n with
    | zero => simp at h
    | succ n =>
      cases n with
      | succ _ => simp at h
      | zero =>
        cases pers
        · cases drop with
          | dec z m dropChk dpers dobjs? branches h3 =>
            cases m with
            | zero => simp at h
            | succ m =>
              cases m with
              | succ _ => simp at h
              | zero =>
                cases dpers
                · cases dobjs? with
                  | some _ => simp at h
                  | none =>
                    cases branches with
                    | cases cs =>
                      simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
                      split at h
                      · rename_i hg
                        simp only [Bool.and_eq_true, beq_iff_eq] at hg
                        obtain ⟨⟨⟨hyx, hzr⟩, hdiscr⟩, -⟩ := hg
                        subst hyx; subst hzr
                        simp only [Option.bind_some, Option.bind_eq_some_iff,
                          Option.some.injEq] at h
                        obtain ⟨alts', hfor, hupd⟩ := h
                        simp only [Code.updateAlts!] at hupd
                        subst hupd
                        rw [← Array.forIn_toList] at hfor
                        have hfor' : forIn (m := Option) cs.alts.toList #[] (fun alt r =>
                          match alt with
                          | .ctorAlt i arm _ =>
                            if i.isScalar = true then
                              some (ForInStep.yield (r.push (alt.updateCode ((Code.dec z 1 dropChk false none (.cases cs) h3).updateCont! arm))))
                            else
                              (borrowDiscr?.project (.dec z 1 dropChk false none (.cases cs) h3) y y arm).bind fun arm' =>
                                some (ForInStep.yield (r.push (alt.updateCode arm')))
                          | _ => none) = some alts' := by
                          rw [← hfor]
                          congr 1
                          funext alt r
                          cases alt with
                          | ctorAlt i arm hh => simp
                          | default k => rfl
                          | alt _ _ _ hh => nomatch hh
                        obtain ⟨newAlts, hto, halts⟩ := borrowDiscr?_forIn_alts cs.alts.toList #[] alts' hfor'
                        simp only [List.nil_append] at hto
                        exact .split hdiscr (hto ▸ halts)
                      · cases h
                    | _ => simp at h
                · simp at h
          | _ => simp at h
        · simp at h
  | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach ..
  | .oset .. | .uset .. | .sset .. | .setTag .. | .dec .. | .del ..
  | .letValues .. | .returnValues .. =>
    simp [borrowDiscr?.before] at h
termination_by sizeOf code

theorem borrowDiscr?_spec {d : LetDecl .impure} {k k' : Code .impure}
    (h : borrowDiscr? d k = some k') :
    BorrowDiscrStep d k k' := by
  unfold borrowDiscr? at h
  cases hv : d.value <;> simp only [hv] at h
  case oproj i root h1 =>
    exact .mk hv (borrowDiscr?_before_spec h)
  all_goals simp at h

/-! ## Syntactic invariants and Impure semantics of `BorrowProjStep` -/

theorem BorrowProjTail.binders {root dropChk dropObjs? parent k k'}
    (h : BorrowProjTail root dropChk dropObjs? parent k k') :
    Code.binders k' = Code.binders k := by
  induction h with
  | oprojLast _ => simp [Code.binders]
  | oprojChain _ _ ih => simp [Code.binders, ih]
  | scalarRead _ => simp [Code.binders]

theorem BorrowProjStep.binders {d k k'} (h : BorrowProjStep d k k') :
    Code.binders k' = Code.binders k := by
  cases h with
  | mk _ htail => simpa [Code.binders] using htail.binders

theorem BorrowProjTail.fv {root dropChk dropObjs? parent k k'}
    (h : BorrowProjTail root dropChk dropObjs? parent k k') (x : FVarId) (hx : Code.fv k' x) :
    x = root ∨ Code.fv k x := by
  induction h with
  | oprojLast _ =>
    simp only [Code.fv] at hx ⊢
    rcases hx with hx | ⟨hne, rfl | rfl | hx⟩
    · exact .inr (.inl hx)
    · exact .inr (.inr ⟨hne, .inl rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨hne, .inr (.inr hx)⟩)
  | oprojChain _ _ ih =>
    simp only [Code.fv] at hx ⊢
    rcases hx with hx | ⟨hne, hk'⟩
    · exact .inr (.inl hx)
    · rcases ih hk' with rfl | hk
      · exact .inl rfl
      · exact .inr (.inr ⟨hne, .inr (.inr hk)⟩)
  | scalarRead _ =>
    simp only [Code.fv] at hx ⊢
    rcases hx with hx | ⟨hne, rfl | hx⟩
    · exact .inr (.inl hx)
    · exact .inl rfl
    · exact .inr (.inr ⟨hne, .inr hx⟩)

theorem BorrowProjStep.fv {d k k'} (h : BorrowProjStep d k k') (x : FVarId) (hx : Code.fv k' x) :
    Code.fv k x := by
  cases h with
  | mk _ htail =>
    simp only [Code.fv]
    rcases htail.fv x hx with rfl | hk
    · exact .inr (.inl rfl)
    · exact .inr (.inr hk)

theorem BorrowProjTail.jfv {root dropChk dropObjs? parent k k'}
    (h : BorrowProjTail root dropChk dropObjs? parent k k') (x : FVarId) (hx : Code.jfv k' x) :
    Code.jfv k x := by
  induction h with
  | oprojLast _ => simpa [Code.jfv] using hx
  | oprojChain _ _ ih => simpa [Code.jfv] using ih hx
  | scalarRead _ => simpa [Code.jfv] using hx

theorem BorrowProjStep.jfv {d k k'} (h : BorrowProjStep d k k') (x : FVarId) (hx : Code.jfv k' x) :
    Code.jfv k x := by
  cases h with
  | mk _ htail => simpa [Code.jfv] using htail.jfv x hx

theorem BorrowProjTail.allH {H : Head → Prop}
    (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    {root dropChk dropObjs? parent k k'}
    (h : BorrowProjTail root dropChk dropObjs? parent k k') (hc : Code.AllH H k) :
    Code.AllH H k' := by
  induction h with
  | oprojLast _ =>
    simp only [Code.all_let, Code.all_inc, Code.all_dec, Head.lift, Code.head] at hc ⊢
    exact ⟨hc.1, hc.2.1, hdec .., hc.2.2.2⟩
  | oprojChain _ _ ih =>
    simp only [Code.all_let, Code.all_inc, Code.all_dec] at hc ⊢
    exact ⟨hc.1, ih hc.2.2.2⟩
  | scalarRead _ =>
    simp only [Code.all_let, Code.all_dec, Head.lift, Code.head] at hc ⊢
    exact ⟨hc.1, hdec .., hc.2.2⟩

theorem BorrowProjStep.allH {H : Head → Prop}
    (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    {d k k'} (h : BorrowProjStep d k k') (hc : Code.AllH H k) :
    Code.AllH H k' := by
  cases h with
  | mk _ htail =>
    simp only [Code.all_inc, Code.all_dec] at hc
    exact htail.allH hdec hc.2.2

theorem BorrowProjTail.impureWp {sig : Sigs} {Δ : Impure.Env} {root dropChk dropObjs? parent k k'}
    (h : BorrowProjTail root dropChk dropObjs? parent k k') :
    ∀ J ρ t Q, Impure.Code.Wp sig Δ J ρ t Q k → Impure.Code.Wp sig Δ J ρ t Q k' := by
  induction h with
  | oprojLast _ =>
    intro J ρ t Q hw
    cases hw with | «let» K hK hty hk =>
    refine .let K hK hty fun t' r hr => ?_
    have h1 := hk t' r hr
    cases h1 with | inc h2 =>
    cases h2 with | dec h3 =>
    exact .inc (.dec h3)
  | oprojChain _ _ ih =>
    intro J ρ t Q hw
    cases hw with | «let» K hK hty hk =>
    refine .let K hK hty fun t' r hr => ?_
    have h1 := hk t' r hr
    cases h1 with | inc h2 =>
    cases h2 with | dec h3 =>
    exact ih _ _ _ _ h3
  | scalarRead _ =>
    intro J ρ t Q hw
    cases hw with | «let» K hK hty hk =>
    refine .let K hK hty fun t' r hr => ?_
    have h1 := hk t' r hr
    cases h1 with | dec h2 =>
    exact .dec h2

theorem BorrowProjStep.impureWp {sig : Sigs} {Δ : Impure.Env} {d k k'}
    (h : BorrowProjStep d k k') :
    ∀ J ρ t Q, Impure.Code.Wp sig Δ J ρ t Q k → Impure.Code.Wp sig Δ J ρ t Q k' := by
  cases h with
  | mk _ htail =>
    intro J ρ t Q hw
    cases hw with | inc h1 =>
    cases h1 with | dec h2 =>
    exact htail.impureWp _ _ _ _ h2

/-! ## Syntactic invariants and Impure semantics of `BorrowDiscrStep` -/

theorem BorrowDiscrProject.binders {root dropChk discr x k k'}
    (h : BorrowDiscrProject root dropChk discr x k k') :
    Code.binders k' = Code.binders k := by
  induction h with
  | last _ => simp [Code.binders]
  | step _ _ ih => simp [Code.binders, ih]

theorem BorrowDiscrAlts.binders {root dropChk discr as as'}
    (h : BorrowDiscrAlts root dropChk discr as as') :
    Alts.binders as' = Alts.binders as := by
  induction h with
  | nil => rfl
  | scalar _ _ ih => simp [Alts.binders, Code.binders, ih]
  | heap _ h1 _ ih => simp [Alts.binders, h1.binders, ih]

theorem BorrowDiscrBefore.binders {root x k k'} (h : BorrowDiscrBefore root x k k') :
    Code.binders k' = Code.binders k := by
  induction h with
  | proj _ _ ih => simp [Code.binders, ih]
  | @split _ _ _ cs alts' _ _ _ halts =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rcases alts' with ⟨alts'⟩
    simp only [Cases.updateAlts, Code.binders]
    exact halts.binders

theorem BorrowDiscrStep.binders {d k k'} (h : BorrowDiscrStep d k k') :
    Code.binders k' = Code.binders k := by
  cases h with | mk _ hb => exact hb.binders

theorem BorrowDiscrProject.fv {root dropChk discr x k k'}
    (h : BorrowDiscrProject root dropChk discr x k k') (y : FVarId) (hy : Code.fv k' y) :
    y = root ∨ Code.fv k y := by
  induction h with
  | last _ =>
    simp only [Code.fv] at hy ⊢
    rcases hy with hy | ⟨hne, rfl | rfl | hy⟩
    · exact .inr (.inl hy)
    · exact .inr (.inr ⟨hne, .inl rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨hne, .inr (.inr hy)⟩)
  | step _ _ ih =>
    simp only [Code.fv] at hy ⊢
    rcases hy with hy | ⟨hne, hk'⟩
    · exact .inr (.inl hy)
    · rcases ih hk' with rfl | hk
      · exact .inl rfl
      · exact .inr (.inr ⟨hne, hk⟩)

theorem BorrowDiscrAlts.fv {root dropChk discr as as'}
    (h : BorrowDiscrAlts root dropChk discr as as') (y : FVarId) (hy : Alts.fv as' y) :
    y = root ∨ Alts.fv as y := by
  induction h with
  | nil => exact .inr hy
  | scalar _ _ ih =>
    simp only [Alts.fv, Code.fv] at hy ⊢
    rcases hy with (rfl | hy) | hy
    · exact .inl rfl
    · exact .inr (.inl hy)
    · exact (ih hy).imp_right .inr
  | heap _ h1 _ ih =>
    simp only [Alts.fv] at hy ⊢
    rcases hy with hy | hy
    · exact (h1.fv y hy).imp_right .inl
    · exact (ih hy).imp_right .inr

theorem BorrowDiscrBefore.fv {root x k k'} (h : BorrowDiscrBefore root x k k') (y : FVarId)
    (hy : Code.fv k' y) : Code.fv k y := by
  induction h with
  | proj _ _ ih =>
    simp only [Code.fv] at hy ⊢
    exact hy.imp id fun ⟨hne, hk'⟩ => ⟨hne, ih hk'⟩
  | @split _ _ _ cs alts' _ _ _ halts =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rcases alts' with ⟨alts'⟩
    simp only [Cases.updateAlts, Code.fv] at hy ⊢
    rcases hy with rfl | hy
    · exact .inr (.inr (.inl rfl))
    · rcases halts.fv y hy with rfl | has
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr has))

theorem BorrowDiscrStep.fv {d k k'} (h : BorrowDiscrStep d k k') (y : FVarId) (hy : Code.fv k' y) :
    Code.fv k y := by
  cases h with | mk _ hb => exact hb.fv y hy

theorem BorrowDiscrProject.jfv {root dropChk discr x k k'}
    (h : BorrowDiscrProject root dropChk discr x k k') (y : FVarId) (hy : Code.jfv k' y) :
    Code.jfv k y := by
  induction h with
  | last _ => simpa [Code.jfv] using hy
  | step _ _ ih => simpa [Code.jfv] using ih hy

theorem BorrowDiscrAlts.jfv {root dropChk discr as as'}
    (h : BorrowDiscrAlts root dropChk discr as as') (y : FVarId) (hy : Alts.jfv as' y) :
    Alts.jfv as y := by
  induction h with
  | nil => exact hy
  | scalar _ _ ih =>
    simp only [Alts.jfv, Code.jfv] at hy ⊢
    exact hy.imp id ih
  | heap _ h1 _ ih =>
    simp only [Alts.jfv] at hy ⊢
    exact hy.imp (h1.jfv y) ih

theorem BorrowDiscrBefore.jfv {root x k k'} (h : BorrowDiscrBefore root x k k') (y : FVarId)
    (hy : Code.jfv k' y) : Code.jfv k y := by
  induction h with
  | proj _ _ ih => simpa [Code.jfv] using ih hy
  | @split _ _ _ cs alts' _ _ _ halts =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rcases alts' with ⟨alts'⟩
    simp only [Cases.updateAlts, Code.jfv] at hy ⊢
    exact halts.jfv y hy

theorem BorrowDiscrStep.jfv {d k k'} (h : BorrowDiscrStep d k k') (y : FVarId) (hy : Code.jfv k' y) :
    Code.jfv k y := by
  cases h with | mk _ hb => exact hb.jfv y hy

theorem BorrowDiscrAlts.infos {root dropChk discr as as'}
    (h : BorrowDiscrAlts root dropChk discr as as') :
    as'.map Alt.info? = as.map Alt.info? := by
  induction h with
  | nil => rfl
  | scalar _ _ ih => simp [Alt.info?, ih]
  | heap _ _ _ ih => simp [Alt.info?, ih]

theorem BorrowDiscrProject.allH {H : Head → Prop}
    (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    {root dropChk discr x k k'}
    (h : BorrowDiscrProject root dropChk discr x k k') (hc : Code.AllH H k) :
    Code.AllH H k' := by
  induction h with
  | last _ =>
    simp only [Code.all_let, Code.all_inc, Code.all_dec, Head.lift, Code.head] at hc ⊢
    exact ⟨hc.1, hc.2.1, hdec .., hc.2.2.2⟩
  | step _ _ ih =>
    simp only [Code.all_let] at hc ⊢
    exact ⟨hc.1, ih hc.2⟩

theorem BorrowDiscrAlts.allH {H : Head → Prop}
    (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    {root dropChk discr as as'}
    (h : BorrowDiscrAlts root dropChk discr as as') (hc : ∀ a ∈ as, Code.AllH H a.getCode) :
    ∀ a' ∈ as', Code.AllH H a'.getCode := by
  induction h with
  | nil => intro a' ha'; cases ha'
  | scalar _ _ ih =>
    intro a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · simp only [Alt.getCode, Code.all_dec, Head.lift, Code.head]
      exact ⟨hdec .., hc _ List.mem_cons_self⟩
    · exact ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)) a' ha'
  | heap _ h1 _ ih =>
    intro a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact h1.allH hdec (hc _ List.mem_cons_self)
    · exact ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)) a' ha'

theorem BorrowDiscrBefore.allH {H : Head → Prop}
    (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    {root x k k'} (h : BorrowDiscrBefore root x k k') (hc : Code.AllH H k) :
    Code.AllH H k' := by
  induction h with
  | proj _ _ ih =>
    simp only [Code.all_let] at hc ⊢
    exact ⟨hc.1, ih hc.2⟩
  | @split _ _ _ cs alts' _ _ _ halts =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rcases alts' with ⟨alts'⟩
    simp only [Code.all_inc, Code.all_dec] at hc
    have hcs := (Code.all_cases _).1 hc.2.2
    refine (Code.all_cases _).2 ⟨?_, fun a' ha' => ?_⟩
    · simpa only [Cases.updateAlts, Head.lift_cases, Cases.typeName, Cases.resultType,
        Cases.discr, Cases.alts, halts.infos] using hcs.1
    · exact halts.allH hdec (fun a ha => hcs.2 a (Array.mem_toList_iff.1 ha)) a'
        (Array.mem_toList_iff.2 ha')

theorem BorrowDiscrStep.allH {H : Head → Prop}
    (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    {d k k'} (h : BorrowDiscrStep d k k') (hc : Code.AllH H k) :
    Code.AllH H k' := by
  cases h with | mk _ hb => exact hb.allH hdec hc

theorem BorrowDiscrProject.impureWp {sig : Sigs} {Δ : Impure.Env} {root dropChk discr x k k'}
    (h : BorrowDiscrProject root dropChk discr x k k') :
    ∀ J ρ t Q, Impure.Code.Wp sig Δ J ρ t Q k → Impure.Code.Wp sig Δ J ρ t Q k' := by
  induction h with
  | last _ =>
    intro J ρ t Q hw
    cases hw with | «let» K hK hty hk =>
    refine .let K hK hty fun t' r hr => ?_
    have h1 := hk t' r hr
    cases h1 with | inc h2 =>
    cases h2 with | dec h3 =>
    exact .inc (.dec h3)
  | step _ _ ih =>
    intro J ρ t Q hw
    cases hw with | «let» K hK hty hk =>
    exact .let K hK hty fun t' r hr => ih _ _ _ _ (hk t' r hr)

theorem BorrowDiscrAlts.altsRel {sig : Sigs} {Δ : Impure.Env} {root dropChk discr as as'}
    (h : BorrowDiscrAlts root dropChk discr as as') :
    AltsRel (fun _ k k' => ∀ J ρ t Q,
      Impure.Code.Wp sig Δ J ρ t Q k → Impure.Code.Wp sig Δ J ρ t Q k') as as' := by
  induction h with
  | nil => trivial
  | scalar _ _ ih => exact ⟨⟨rfl, fun _ _ _ _ hw => .dec hw⟩, ih⟩
  | heap _ h1 _ ih => exact ⟨⟨rfl, fun _ _ _ _ hw => h1.impureWp _ _ _ _ hw⟩, ih⟩

theorem BorrowDiscrBefore.impureWp {sig : Sigs} {Δ : Impure.Env} {root x k k'}
    (h : BorrowDiscrBefore root x k k') :
    ∀ J ρ t Q, Impure.Code.Wp sig Δ J ρ t Q k → Impure.Code.Wp sig Δ J ρ t Q k' := by
  induction h with
  | proj _ _ ih =>
    intro J ρ t Q hw
    cases hw with | «let» K hK hty hk =>
    exact .let K hK hty fun t' r hr => ih _ _ _ _ (hk t' r hr)
  | @split _ _ _ cs alts' _ _ _ halts =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rcases alts' with ⟨alts'⟩
    intro J ρ t Q hw
    cases hw with | inc h1 =>
    cases h1 with | dec h2 =>
    simp only [Cases.updateAlts]
    exact Impure.Code.Wp.cases_of_altsRel (c := ⟨tn, rt, d, ⟨alts⟩⟩) (c' := ⟨tn, rt, d, ⟨alts'⟩⟩)
      (R := fun k k' => ∀ J ρ t Q, Impure.Code.Wp sig Δ J ρ t Q k → Impure.Code.Wp sig Δ J ρ t Q k')
      rfl rfl (halts.altsRel (sig := sig) (Δ := Δ))
      (fun _ _ _ _ hrel hw' => hrel J ρ t Q hw') h2

theorem BorrowDiscrStep.impureWp {sig : Sigs} {Δ : Impure.Env} {d k k'}
    (h : BorrowDiscrStep d k k') :
    ∀ J ρ t Q, Impure.Code.Wp sig Δ J ρ t Q k → Impure.Code.Wp sig Δ J ρ t Q k' := by
  cases h with | mk _ hb => exact hb.impureWp

/-! ## Lifting syntactic invariants & Impure Wp to `Code.borrowProj` and `Code.borrowDiscr` -/

private theorem alts_map_binders (f : Code .impure → Code .impure)
    (alts : List (Alt .impure))
    (ih : ∀ a ∈ alts, Code.binders (f a.getCode) = Code.binders a.getCode) :
    Alts.binders (alts.map fun a => a.updateCode (f a.getCode)) = Alts.binders alts := by
  induction alts with
  | nil => rfl
  | cons a as ih' =>
    have h1 := ih a List.mem_cons_self
    have h2 := ih' fun b hb => ih b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons]
    cases a with
    | ctorAlt info k hh =>
      change Alts.binders (.ctorAlt info (f k) hh :: _) = Alts.binders (.ctorAlt info k hh :: as)
      simp only [Alts.binders]
      simp only [Alt.getCode] at h1
      rw [h1, h2]
    | default k =>
      change Alts.binders (.default (f k) :: _) = Alts.binders (.default k :: as)
      simp only [Alts.binders]
      simp only [Alt.getCode] at h1
      rw [h1, h2]
    | alt _ _ _ hh => nomatch hh

private theorem alts_map_fv (f : Code .impure → Code .impure)
    (alts : List (Alt .impure))
    (ih : ∀ a ∈ alts, ∀ x, Code.fv (f a.getCode) x → Code.fv a.getCode x) :
    ∀ x, Alts.fv (alts.map fun a => a.updateCode (f a.getCode)) x → Alts.fv alts x := by
  induction alts with
  | nil => exact fun _ h => h
  | cons a as ih' =>
    intro x hx
    have h1 := ih a List.mem_cons_self x
    have h2 := ih' (fun b hb => ih b (List.mem_cons_of_mem _ hb)) x
    rw [List.map_cons] at hx
    cases a with
    | ctorAlt info k hh =>
      simp only [Alt.updateCode, Alt.getCode, Alts.fv] at h1 hx ⊢
      exact hx.imp h1 h2
    | default k =>
      simp only [Alt.updateCode, Alt.getCode, Alts.fv] at h1 hx ⊢
      exact hx.imp h1 h2
    | alt _ _ _ hh => nomatch hh

private theorem alts_map_jfv (f : Code .impure → Code .impure)
    (alts : List (Alt .impure))
    (ih : ∀ a ∈ alts, ∀ x, Code.jfv (f a.getCode) x → Code.jfv a.getCode x) :
    ∀ x, Alts.jfv (alts.map fun a => a.updateCode (f a.getCode)) x → Alts.jfv alts x := by
  induction alts with
  | nil => exact fun _ h => h
  | cons a as ih' =>
    intro x hx
    have h1 := ih a List.mem_cons_self x
    have h2 := ih' (fun b hb => ih b (List.mem_cons_of_mem _ hb)) x
    rw [List.map_cons] at hx
    cases a with
    | ctorAlt info k hh =>
      simp only [Alt.updateCode, Alt.getCode, Alts.jfv] at h1 hx ⊢
      exact hx.imp h1 h2
    | default k =>
      simp only [Alt.updateCode, Alt.getCode, Alts.jfv] at h1 hx ⊢
      exact hx.imp h1 h2
    | alt _ _ _ hh => nomatch hh

private theorem alts_map_infos (f : Code .impure → Code .impure) (alts : List (Alt .impure)) :
    (alts.map fun a => a.updateCode (f a.getCode)).map Alt.info? = alts.map Alt.info? := by
  induction alts with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, List.map_cons]
    cases a with
    | ctorAlt | default => rw [ih]; rfl
    | alt _ _ _ hh => nomatch hh

private theorem alts_map_altsRel (f : Code .impure → Code .impure) (alts : List (Alt .impure)) :
    AltsRel (fun _ k k' => k' = f k) alts (alts.map fun a => a.updateCode (f a.getCode)) := by
  induction alts with
  | nil => trivial
  | cons a as ih =>
    rw [List.map_cons]
    cases a with
    | ctorAlt info k hh =>
      simp only [Alt.updateCode, Alt.getCode]
      exact ⟨⟨rfl, rfl⟩, ih⟩
    | default k =>
      simp only [Alt.updateCode, Alt.getCode]
      exact ⟨rfl, ih⟩
    | alt _ _ _ hh => nomatch hh

private theorem attach_map_alts_eq (f : Code .impure → Code .impure) (alts : List (Alt .impure)) :
    (Array.map (fun x : { x // x ∈ ({ toList := alts } : Array (Alt .impure)) } =>
        x.val.updateCode (f x.val.getCode))
      ({ toList := alts } : Array (Alt .impure)).attach) =
    ⟨alts.map fun a => a.updateCode (f a.getCode)⟩ := by
  apply Array.ext'; simp

private theorem alt_updateCode_getCode (a : Alt .impure) (k' : Code .impure) :
    (a.updateCode k').getCode = k' := by
  cases a with
  | ctorAlt | default => simp [Alt.updateCode, Alt.getCode]
  | alt _ _ _ hh => nomatch hh

/-! ### `Code.borrowProj` properties -/

theorem Code.borrowProj_binders (c : Code .impure) :
    Code.binders (Code.borrowProj c) = Code.binders c := by
  induction c using Code.borrowProj.induct with
  | case1 decl k k' _ ih =>
    rw [Code.borrowProj]; simp only [Code.binders]; congr 1
    cases h : borrowProjectionChain? decl k with
    | none => simpa [k', h] using ih
    | some k'' =>
      simp only [k', h, Option.getD_some] at ih ⊢
      rw [ih, (borrowProjectionChain?_spec h).binders]
  | case2 rs f as k h ih =>
    rw [Code.borrowProj]; simp only [Code.binders, ih]
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    rw [Code.borrowProj]; simp only [Code.binders, FunDecl.fvarId, FunDecl.params, FunDecl.value] at ihb ⊢
    rw [ihb, ihk]
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rw [Code.borrowProj]
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq, Code.binders]
    exact alts_map_binders Code.borrowProj alts fun a ha => ih a (Array.mem_def.2 ha)
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ ih
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih | case11 _ _ _ _ ih =>
    rw [Code.borrowProj]; simpa [Code.binders] using ih
  | case12 | case13 | case14 | case15 => rw [Code.borrowProj]
  | case16 _ _ h => cases h

theorem Code.borrowProj_fv (c : Code .impure) :
    ∀ x, Code.fv (Code.borrowProj c) x → Code.fv c x := by
  induction c using Code.borrowProj.induct with
  | case1 decl k k' _ ih =>
    intro x hx
    rw [Code.borrowProj] at hx
    simp only [Code.fv] at hx ⊢
    refine hx.imp id fun ⟨hne, hk'⟩ => ⟨hne, ?_⟩
    cases h : borrowProjectionChain? decl k with
    | none => simp only [k', h, Option.getD_none] at hk' ih; exact ih x hk'
    | some k'' =>
      simp only [k', h, Option.getD_some] at hk' ih
      exact (borrowProjectionChain?_spec h).fv x (ih x hk')
  | case2 rs f as k h ih =>
    intro x hx
    rw [Code.borrowProj] at hx
    simp only [Code.fv] at hx ⊢
    exact hx.imp id fun ⟨hnm, hk⟩ => ⟨hnm, ih x hk⟩
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro x hx
    rw [Code.borrowProj] at hx
    simp only [Code.fv, FunDecl.params, FunDecl.value] at ihb hx ⊢
    exact hx.imp (fun ⟨hp, hb⟩ => ⟨hp, ihb x hb⟩) (ihk x)
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro x hx
    rw [Code.borrowProj] at hx
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq, Code.fv] at hx ⊢
    exact hx.imp id (alts_map_fv Code.borrowProj alts (fun a ha => ih a (Array.mem_def.2 ha)) x)
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ ih | case11 _ _ _ _ ih =>
    intro x hx; rw [Code.borrowProj] at hx; simp only [Code.fv] at hx ⊢
    exact hx.imp id (ih x)
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    intro x hx; rw [Code.borrowProj] at hx; simp only [Code.fv] at hx ⊢
    exact hx.imp id (fun h => h.imp id (ih x))
  | case12 | case13 | case14 | case15 => intro x hx; rw [Code.borrowProj] at hx; exact hx
  | case16 _ _ h => cases h

theorem Code.borrowProj_jfv (c : Code .impure) :
    ∀ x, Code.jfv (Code.borrowProj c) x → Code.jfv c x := by
  induction c using Code.borrowProj.induct with
  | case1 decl k k' _ ih =>
    intro x hx
    rw [Code.borrowProj] at hx
    simp only [Code.jfv] at hx ⊢
    cases h : borrowProjectionChain? decl k with
    | none => simp only [k', h, Option.getD_none] at hx ih; exact ih x hx
    | some k'' =>
      simp only [k', h, Option.getD_some] at hx ih
      exact (borrowProjectionChain?_spec h).jfv x (ih x hx)
  | case2 rs f as k h ih =>
    intro x hx; rw [Code.borrowProj] at hx; simp only [Code.jfv] at hx ⊢; exact ih x hx
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro x hx
    rw [Code.borrowProj] at hx
    simp only [Code.jfv, FunDecl.fvarId, FunDecl.value] at ihb hx ⊢
    exact hx.imp (ihb x) (fun ⟨hne, hk⟩ => ⟨hne, ihk x hk⟩)
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro x hx
    rw [Code.borrowProj] at hx
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq, Code.jfv] at hx ⊢
    exact alts_map_jfv Code.borrowProj alts (fun a ha => ih a (Array.mem_def.2 ha)) x hx
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ ih | case11 _ _ _ _ ih
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    intro x hx; rw [Code.borrowProj] at hx; simp only [Code.jfv] at hx ⊢
    exact ih x hx
  | case12 | case13 | case14 | case15 => intro x hx; rw [Code.borrowProj] at hx; exact hx
  | case16 _ _ h => cases h

theorem Code.borrowProj_allH {H : Head → Prop}
    (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    (c : Code .impure) : Code.AllH H c → Code.AllH H (Code.borrowProj c) := by
  induction c using Code.borrowProj.induct with
  | case1 decl k k' _ ih =>
    intro hc
    rw [Code.borrowProj]
    simp only [Code.all_let] at hc ⊢
    refine ⟨hc.1, ?_⟩
    cases h : borrowProjectionChain? decl k with
    | none => simp only [k', h, Option.getD_none] at ih ⊢; exact ih hc.2
    | some k'' =>
      simp only [k', h, Option.getD_some] at ih ⊢
      exact ih ((borrowProjectionChain?_spec h).allH hdec hc.2)
  | case2 rs f as k h ih =>
    intro hc; rw [Code.borrowProj]; simp only [Code.all_letValues] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro hc
    rw [Code.borrowProj]
    have hc := (Code.all_jp _ _).1 hc
    exact (Code.all_jp _ _).2 ⟨hc.1, ihb hc.2.1, ihk hc.2.2⟩
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro hc
    rw [Code.borrowProj]
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq]
    have hc := (Code.all_cases _).1 hc
    refine (Code.all_cases _).2 ⟨?_, fun a' ha' => ?_⟩
    · simpa only [Head.lift_cases, Cases.typeName, Cases.resultType, Cases.discr, Cases.alts,
        alts_map_infos] using hc.1
    · simp only [Cases.alts, Array.mem_def, List.mem_map] at ha'
      obtain ⟨a, ha, rfl⟩ := ha'
      rw [alt_updateCode_getCode]
      exact ih a (Array.mem_def.2 ha) (hc.2 a (Array.mem_def.2 ha))
  | case5 _ _ _ _ _ _ ih => intro hc; rw [Code.borrowProj]; simp only [Code.all_inc] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case6 _ _ _ _ _ _ _ ih => intro hc; rw [Code.borrowProj]; simp only [Code.all_dec] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case7 _ _ _ ih => intro hc; rw [Code.borrowProj]; simp only [Code.all_del] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case8 _ _ _ _ _ ih => intro hc; rw [Code.borrowProj]; simp only [Code.all_oset] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case9 _ _ _ _ _ ih => intro hc; rw [Code.borrowProj]; simp only [Code.all_uset] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case10 _ _ _ _ _ _ _ ih => intro hc; rw [Code.borrowProj]; simp only [Code.all_sset] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case11 _ _ _ _ ih => intro hc; rw [Code.borrowProj]; simp only [Code.all_setTag] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case12 | case13 | case14 | case15 => intro hc; rw [Code.borrowProj]; exact hc
  | case16 _ _ h => cases h

theorem Code.borrowProj_impureWp {sig : Sigs} {Δ : Impure.Env} (c : Code .impure) :
    ∀ J ρ t Q, Impure.Code.Wp sig Δ J ρ t Q c → Impure.Code.Wp sig Δ J ρ t Q (Code.borrowProj c) := by
  induction c using Code.borrowProj.induct with
  | case1 decl k k' _ ih =>
    intro J ρ t Q hw
    rw [Code.borrowProj]
    cases hw with | «let» K hK hty hk =>
    refine .let K hK hty fun t' r hr => ?_
    cases h : borrowProjectionChain? decl k with
    | none => simp only [k', h, Option.getD_none] at ih ⊢; exact ih _ _ _ _ (hk t' r hr)
    | some k'' =>
      simp only [k', h, Option.getD_some] at ih ⊢
      exact ih _ _ _ _ ((borrowProjectionChain?_spec h).impureWp _ _ _ _ (hk t' r hr))
  | case2 rs f as k h ih =>
    intro J ρ t Q hw
    rw [Code.borrowProj]
    cases hw with | letValues K hev hvc hk =>
    exact .letValues K hev hvc fun t' rvs hr => ih _ _ _ _ (hk t' rvs hr)
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro J ρ t Q hw
    rw [Code.borrowProj]
    simp only [impureWp_unfold] at hw ⊢
    intro Jj hJj
    exact ihk _ _ _ _ (hw Jj fun t' vs hl ht hb => hJj t' vs hl ht (ihb _ _ _ _ hb))
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro J ρ t Q hw
    rw [Code.borrowProj]
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq]
    exact Impure.Code.Wp.cases_of_altsRel (c := ⟨tn, rt, d, ⟨alts⟩⟩)
      (R := fun k k' => k' = Code.borrowProj k) rfl rfl
      (alts_map_altsRel Code.borrowProj alts)
      (fun a ha _ _ hrel hw' => hrel ▸ ih a (Array.mem_def.2 ha) J ρ t Q hw') hw
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ ih | case11 _ _ _ _ ih
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    intro J ρ t Q hw
    rw [Code.borrowProj]
    cases hw <;> constructor <;> first | assumption | exact ih _ _ _ _ ‹_›
  | case12 | case13 | case14 | case15 => intro _ _ _ _ hw; rw [Code.borrowProj]; exact hw
  | case16 _ _ h => cases h

/-! ### `Code.borrowDiscr` properties -/

theorem Code.borrowDiscr_binders (c : Code .impure) :
    Code.binders (Code.borrowDiscr c) = Code.binders c := by
  induction c using Code.borrowDiscr.induct with
  | case1 decl k ih =>
    rw [Code.borrowDiscr]; simp only [Code.binders]; congr 1
    cases h : borrowDiscr? decl (Code.borrowDiscr k) with
    | none => simpa using ih
    | some k' =>
      simp only [Option.getD_some]
      rw [(borrowDiscr?_spec h).binders, ih]
  | case2 rs f as k h ih =>
    rw [Code.borrowDiscr]; simp only [Code.binders, ih]
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    rw [Code.borrowDiscr]; simp only [Code.binders, FunDecl.fvarId, FunDecl.params, FunDecl.value] at ihb ⊢
    rw [ihb, ihk]
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rw [Code.borrowDiscr]
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq, Code.binders]
    exact alts_map_binders Code.borrowDiscr alts fun a ha => ih a (Array.mem_def.2 ha)
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ ih
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih | case11 _ _ _ _ ih =>
    rw [Code.borrowDiscr]; simpa [Code.binders] using ih
  | case12 | case13 | case14 | case15 => rw [Code.borrowDiscr]
  | case16 _ _ h => cases h

theorem Code.borrowDiscr_fv (c : Code .impure) :
    ∀ x, Code.fv (Code.borrowDiscr c) x → Code.fv c x := by
  induction c using Code.borrowDiscr.induct with
  | case1 decl k ih =>
    intro x hx
    rw [Code.borrowDiscr] at hx
    simp only [Code.fv] at hx ⊢
    refine hx.imp id fun ⟨hne, hk'⟩ => ⟨hne, ?_⟩
    cases h : borrowDiscr? decl (Code.borrowDiscr k) with
    | none => rw [h, Option.getD_none] at hk'; exact ih x hk'
    | some k' => rw [h, Option.getD_some] at hk'; exact ih x ((borrowDiscr?_spec h).fv x hk')
  | case2 rs f as k h ih =>
    intro x hx
    rw [Code.borrowDiscr] at hx
    simp only [Code.fv] at hx ⊢
    exact hx.imp id fun ⟨hnm, hk⟩ => ⟨hnm, ih x hk⟩
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro x hx
    rw [Code.borrowDiscr] at hx
    simp only [Code.fv, FunDecl.params, FunDecl.value] at ihb hx ⊢
    exact hx.imp (fun ⟨hp, hb⟩ => ⟨hp, ihb x hb⟩) (ihk x)
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro x hx
    rw [Code.borrowDiscr] at hx
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq, Code.fv] at hx ⊢
    exact hx.imp id (alts_map_fv Code.borrowDiscr alts (fun a ha => ih a (Array.mem_def.2 ha)) x)
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ ih | case11 _ _ _ _ ih =>
    intro x hx; rw [Code.borrowDiscr] at hx; simp only [Code.fv] at hx ⊢
    exact hx.imp id (ih x)
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    intro x hx; rw [Code.borrowDiscr] at hx; simp only [Code.fv] at hx ⊢
    exact hx.imp id (fun h => h.imp id (ih x))
  | case12 | case13 | case14 | case15 => intro x hx; rw [Code.borrowDiscr] at hx; exact hx
  | case16 _ _ h => cases h

theorem Code.borrowDiscr_jfv (c : Code .impure) :
    ∀ x, Code.jfv (Code.borrowDiscr c) x → Code.jfv c x := by
  induction c using Code.borrowDiscr.induct with
  | case1 decl k ih =>
    intro x hx
    rw [Code.borrowDiscr] at hx
    simp only [Code.jfv] at hx ⊢
    cases h : borrowDiscr? decl (Code.borrowDiscr k) with
    | none => rw [h, Option.getD_none] at hx; exact ih x hx
    | some k' => rw [h, Option.getD_some] at hx; exact ih x ((borrowDiscr?_spec h).jfv x hx)
  | case2 rs f as k h ih =>
    intro x hx; rw [Code.borrowDiscr] at hx; simp only [Code.jfv] at hx ⊢; exact ih x hx
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro x hx
    rw [Code.borrowDiscr] at hx
    simp only [Code.jfv, FunDecl.fvarId, FunDecl.value] at ihb hx ⊢
    exact hx.imp (ihb x) (fun ⟨hne, hk⟩ => ⟨hne, ihk x hk⟩)
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro x hx
    rw [Code.borrowDiscr] at hx
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq, Code.jfv] at hx ⊢
    exact alts_map_jfv Code.borrowDiscr alts (fun a ha => ih a (Array.mem_def.2 ha)) x hx
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ ih | case11 _ _ _ _ ih
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    intro x hx; rw [Code.borrowDiscr] at hx; simp only [Code.jfv] at hx ⊢
    exact ih x hx
  | case12 | case13 | case14 | case15 => intro x hx; rw [Code.borrowDiscr] at hx; exact hx
  | case16 _ _ h => cases h

theorem Code.borrowDiscr_allH {H : Head → Prop}
    (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    (c : Code .impure) : Code.AllH H c → Code.AllH H (Code.borrowDiscr c) := by
  induction c using Code.borrowDiscr.induct with
  | case1 decl k ih =>
    intro hc
    rw [Code.borrowDiscr]
    simp only [Code.all_let] at hc ⊢
    refine ⟨hc.1, ?_⟩
    have hk := ih hc.2
    cases h : borrowDiscr? decl (Code.borrowDiscr k) with
    | none => simp only [Option.getD_none]; exact hk
    | some k' => simp only [Option.getD_some]; exact (borrowDiscr?_spec h).allH hdec hk
  | case2 rs f as k h ih =>
    intro hc; rw [Code.borrowDiscr]; simp only [Code.all_letValues] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro hc
    rw [Code.borrowDiscr]
    have hc := (Code.all_jp _ _).1 hc
    exact (Code.all_jp _ _).2 ⟨hc.1, ihb hc.2.1, ihk hc.2.2⟩
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro hc
    rw [Code.borrowDiscr]
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq]
    have hc := (Code.all_cases _).1 hc
    refine (Code.all_cases _).2 ⟨?_, fun a' ha' => ?_⟩
    · simpa only [Head.lift_cases, Cases.typeName, Cases.resultType, Cases.discr, Cases.alts,
        alts_map_infos] using hc.1
    · simp only [Cases.alts, Array.mem_def, List.mem_map] at ha'
      obtain ⟨a, ha, rfl⟩ := ha'
      rw [alt_updateCode_getCode]
      exact ih a (Array.mem_def.2 ha) (hc.2 a (Array.mem_def.2 ha))
  | case5 _ _ _ _ _ _ ih => intro hc; rw [Code.borrowDiscr]; simp only [Code.all_inc] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case6 _ _ _ _ _ _ _ ih => intro hc; rw [Code.borrowDiscr]; simp only [Code.all_dec] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case7 _ _ _ ih => intro hc; rw [Code.borrowDiscr]; simp only [Code.all_del] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case8 _ _ _ _ _ ih => intro hc; rw [Code.borrowDiscr]; simp only [Code.all_oset] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case9 _ _ _ _ _ ih => intro hc; rw [Code.borrowDiscr]; simp only [Code.all_uset] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case10 _ _ _ _ _ _ _ ih => intro hc; rw [Code.borrowDiscr]; simp only [Code.all_sset] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case11 _ _ _ _ ih => intro hc; rw [Code.borrowDiscr]; simp only [Code.all_setTag] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | case12 | case13 | case14 | case15 => intro hc; rw [Code.borrowDiscr]; exact hc
  | case16 _ _ h => cases h

theorem Code.borrowDiscr_impureWp {sig : Sigs} {Δ : Impure.Env} (c : Code .impure) :
    ∀ J ρ t Q, Impure.Code.Wp sig Δ J ρ t Q c → Impure.Code.Wp sig Δ J ρ t Q (Code.borrowDiscr c) := by
  induction c using Code.borrowDiscr.induct with
  | case1 decl k ih =>
    intro J ρ t Q hw
    rw [Code.borrowDiscr]
    cases hw with | «let» K hK hty hk =>
    refine .let K hK hty fun t' r hr => ?_
    have hk' := ih _ _ _ _ (hk t' r hr)
    cases h : borrowDiscr? decl (Code.borrowDiscr k) with
    | none => simp only [Option.getD_none]; exact hk'
    | some k' => simp only [Option.getD_some]; exact (borrowDiscr?_spec h).impureWp _ _ _ _ hk'
  | case2 rs f as k h ih =>
    intro J ρ t Q hw
    rw [Code.borrowDiscr]
    cases hw with | letValues K hev hvc hk =>
    exact .letValues K hev hvc fun t' rvs hr => ih _ _ _ _ (hk t' rvs hr)
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro J ρ t Q hw
    rw [Code.borrowDiscr]
    simp only [impureWp_unfold] at hw ⊢
    intro Jj hJj
    exact ihk _ _ _ _ (hw Jj fun t' vs hl ht hb => hJj t' vs hl ht (ihb _ _ _ _ hb))
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro J ρ t Q hw
    rw [Code.borrowDiscr]
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq]
    exact Impure.Code.Wp.cases_of_altsRel (c := ⟨tn, rt, d, ⟨alts⟩⟩)
      (R := fun k k' => k' = Code.borrowDiscr k) rfl rfl
      (alts_map_altsRel Code.borrowDiscr alts)
      (fun a ha _ _ hrel hw' => hrel ▸ ih a (Array.mem_def.2 ha) J ρ t Q hw') hw
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ ih | case11 _ _ _ _ ih
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    intro J ρ t Q hw
    rw [Code.borrowDiscr]
    cases hw <;> constructor <;> first | assumption | exact ih _ _ _ _ ‹_›
  | case12 | case13 | case14 | case15 => intro _ _ _ _ hw; rw [Code.borrowDiscr]; exact hw
  | case16 _ _ h => cases h

/-! ## Declaration-level wrappers for `Decl.borrowProj` and `Decl.borrowDiscr` -/

theorem Decl.borrowProj_wf {decl : Decl .impure} (hwf : Decl.WF decl) :
    Decl.WF (Decl.borrowProj decl) := by
  have hu := hwf.uniqueBinders
  have hcl := hwf.closed
  unfold Decl.UniqueBinders at hu
  unfold Decl.Closed at hcl
  have hcw : Decl.CasesWF (Decl.borrowProj decl) :=
    Decl.All.of_value
      (fun c' hc' => by
        cases hv : decl.value with
        | code c =>
          simp only [Decl.borrowProj, DeclValue.mapCode, hv, DeclValue.code.injEq] at hc'
          subst hc'
          exact ⟨c, rfl, Code.borrowProj_allH (fun _ _ _ _ _ => trivial) c⟩
        | extern e => simp [Decl.borrowProj, DeclValue.mapCode, hv] at hc')
      hwf.casesWF
  refine ⟨?_, ?_, hcw⟩
  · unfold Decl.UniqueBinders
    cases hv : decl.value with
    | extern e =>
      simp only [hv] at hu
      simpa [Decl.borrowProj, DeclValue.mapCode, hv, Decl.paramIds] using hu
    | code c =>
      simp only [hv] at hu
      simpa [Decl.borrowProj, DeclValue.mapCode, hv, Decl.paramIds, Code.borrowProj_binders] using hu
  · unfold Decl.Closed
    cases hv : decl.value with
    | extern e => simp [Decl.borrowProj, DeclValue.mapCode, hv]
    | code c =>
      simp only [hv] at hcl
      simp only [Decl.borrowProj, DeclValue.mapCode, hv]
      exact ⟨fun x hx => hcl.1 x (Code.borrowProj_fv c x hx),
        fun x hx => hcl.2 x (Code.borrowProj_jfv c x hx)⟩

theorem Decl.borrowProj_impureTypesKnown {decl : Decl .impure} (h : Decl.ImpureTypesKnown decl) :
    Decl.ImpureTypesKnown (Decl.borrowProj decl) :=
  ⟨h.1, h.2.1, Decl.All.of_value
    (fun c' hc' => by
      cases hv : decl.value with
      | code c =>
        simp only [Decl.borrowProj, DeclValue.mapCode, hv, DeclValue.code.injEq] at hc'
        subst hc'
        exact ⟨c, rfl, Code.borrowProj_allH (fun _ _ _ _ _ => trivial) c⟩
      | extern e => simp [Decl.borrowProj, DeclValue.mapCode, hv] at hc')
    h.2.2⟩

theorem Decl.borrowProj_impureWp {sig : Sigs} {Δ : Impure.Env} {decl : Decl .impure}
    {args : List Impure.Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : Impure.Decl.wp sig Δ decl args t Q) :
    Impure.Decl.wp sig Δ (Decl.borrowProj decl) args t Q :=
  Impure.Decl.wp_of_mapCode (decl₁ := decl) rfl rfl rfl rfl (fun _ => id)
    (fun c _ _ => Code.borrowProj_impureWp c _ _ _ _) rfl h

theorem Decl.borrowDiscr_wf {decl : Decl .impure} (hwf : Decl.WF decl) :
    Decl.WF (Decl.borrowDiscr decl) := by
  have hu := hwf.uniqueBinders
  have hcl := hwf.closed
  unfold Decl.UniqueBinders at hu
  unfold Decl.Closed at hcl
  have hcw : Decl.CasesWF (Decl.borrowDiscr decl) :=
    Decl.All.of_value
      (fun c' hc' => by
        cases hv : decl.value with
        | code c =>
          simp only [Decl.borrowDiscr, DeclValue.mapCode, hv, DeclValue.code.injEq] at hc'
          subst hc'
          exact ⟨c, rfl, Code.borrowDiscr_allH (fun _ _ _ _ _ => trivial) c⟩
        | extern e => simp [Decl.borrowDiscr, DeclValue.mapCode, hv] at hc')
      hwf.casesWF
  refine ⟨?_, ?_, hcw⟩
  · unfold Decl.UniqueBinders
    cases hv : decl.value with
    | extern e =>
      simp only [hv] at hu
      simpa [Decl.borrowDiscr, DeclValue.mapCode, hv, Decl.paramIds] using hu
    | code c =>
      simp only [hv] at hu
      simpa [Decl.borrowDiscr, DeclValue.mapCode, hv, Decl.paramIds, Code.borrowDiscr_binders] using hu
  · unfold Decl.Closed
    cases hv : decl.value with
    | extern e => simp [Decl.borrowDiscr, DeclValue.mapCode, hv]
    | code c =>
      simp only [hv] at hcl
      simp only [Decl.borrowDiscr, DeclValue.mapCode, hv]
      exact ⟨fun x hx => hcl.1 x (Code.borrowDiscr_fv c x hx),
        fun x hx => hcl.2 x (Code.borrowDiscr_jfv c x hx)⟩

theorem Decl.borrowDiscr_impureTypesKnown {decl : Decl .impure} (h : Decl.ImpureTypesKnown decl) :
    Decl.ImpureTypesKnown (Decl.borrowDiscr decl) :=
  ⟨h.1, h.2.1, Decl.All.of_value
    (fun c' hc' => by
      cases hv : decl.value with
      | code c =>
        simp only [Decl.borrowDiscr, DeclValue.mapCode, hv, DeclValue.code.injEq] at hc'
        subst hc'
        exact ⟨c, rfl, Code.borrowDiscr_allH (fun _ _ _ _ _ => trivial) c⟩
      | extern e => simp [Decl.borrowDiscr, DeclValue.mapCode, hv] at hc')
    h.2.2⟩

theorem Decl.borrowDiscr_impureWp {sig : Sigs} {Δ : Impure.Env} {decl : Decl .impure}
    {args : List Impure.Val} {t : Impure.Trace} {Q : Impure.Post}
    (h : Impure.Decl.wp sig Δ decl args t Q) :
    Impure.Decl.wp sig Δ (Decl.borrowDiscr decl) args t Q :=
  Impure.Decl.wp_of_mapCode (decl₁ := decl) rfl rfl rfl rfl (fun _ => id)
    (fun c _ _ => Code.borrowDiscr_impureWp c _ _ _ _) rfl h

/-! ## Preservation of `IndicesInBounds` and `DecsDead` -/

theorem Decl.borrowProj_indicesInBounds {decl : Decl .impure} (h : Decl.IndicesInBounds decl) :
    Decl.IndicesInBounds (Decl.borrowProj decl) :=
  Decl.All.of_value
    (fun c' hc' => by
      cases hv : decl.value with
      | code c =>
        simp only [Decl.borrowProj, DeclValue.mapCode, hv, DeclValue.code.injEq] at hc'
        subst hc'
        exact ⟨c, rfl, Code.borrowProj_allH (fun _ _ _ _ _ => trivial) c⟩
      | extern e => simp [Decl.borrowProj, DeclValue.mapCode, hv] at hc')
    h

theorem Decl.borrowDiscr_indicesInBounds {decl : Decl .impure} (h : Decl.IndicesInBounds decl) :
    Decl.IndicesInBounds (Decl.borrowDiscr decl) :=
  Decl.All.of_value
    (fun c' hc' => by
      cases hv : decl.value with
      | code c =>
        simp only [Decl.borrowDiscr, DeclValue.mapCode, hv, DeclValue.code.injEq] at hc'
        subst hc'
        exact ⟨c, rfl, Code.borrowDiscr_allH (fun _ _ _ _ _ => trivial) c⟩
      | extern e => simp [Decl.borrowDiscr, DeclValue.mapCode, hv] at hc')
    h

private theorem BorrowProjTail.decsDead
    {root : FVarId} {dropChk : Bool} {dropObjs? : Option Nat}
    {parent : FVarId} {c c' : Code .impure}
    (h : BorrowProjTail root dropChk dropObjs? parent c c')
    (hnb : root ∉ Code.binders c)
    (hnfv : ¬ Code.fv c root)
    (hdd : Code.DecsDead c) :
    Code.DecsDead c' := by
  induction h with
  | oprojLast hv =>
    rename_i next i n chk dchk dobjs? rest h1 h2 h3
    simp only [Code.binders, List.mem_cons, not_or] at hnb
    simp only [Code.fv, not_or] at hnfv
    have hrest_nfv : ¬ Code.fv rest root := fun hf =>
      hnfv.2 ⟨hnb.1, .inr (.inr hf)⟩
    exact ⟨hrest_nfv, hdd.2⟩
  | oprojChain hv htail ih =>
    rename_i next i chk dchk dobjs? rest tail' h1 h2 h3
    simp only [Code.binders, List.mem_cons, not_or] at hnb
    simp only [Code.fv, not_or] at hnfv
    have hrest_nfv : ¬ Code.fv rest root := fun hf =>
      hnfv.2 ⟨hnb.1, .inr (.inr hf)⟩
    exact ih hnb.2 hrest_nfv hdd.2
  | scalarRead hv =>
    rename_i next dchk dobjs? rest h3
    simp only [Code.binders, List.mem_cons, not_or] at hnb
    simp only [Code.fv, not_or] at hnfv
    have hrest_nfv : ¬ Code.fv rest root := fun hf =>
      hnfv.2 ⟨hnb.1, .inr hf⟩
    exact ⟨hrest_nfv, hdd.2⟩

private theorem BorrowProjStep.decsDead
    {d : LetDecl .impure} {k k' : Code .impure}
    (h : BorrowProjStep d k k')
    (hhyg : Code.Hygienic k)
    (hdd : Code.DecsDead k) :
    Code.DecsDead k' := by
  cases h with
  | mk hv htail =>
    rename_i root i chk dropChk dropObjs? rest h1 h2 h3
    have hnb : root ∉ Code.binders rest := fun hm =>
      hhyg.2 root (.inl (.inr (.inl rfl))) (by simpa [Code.binders] using hm)
    exact htail.decsDead hnb hdd.1 hdd.2

private theorem alts_map_decsDead (f : Code .impure → Code .impure) (L : List (Alt .impure))
    (hih : ∀ a ∈ L, Code.Hygienic a.getCode → Code.DecsDead a.getCode → Code.DecsDead (f a.getCode))
    (hh : ∀ a ∈ L, Code.Hygienic a.getCode)
    (hL : Alts.DecsDead L) :
    Alts.DecsDead (L.map fun a => a.updateCode (f a.getCode)) := by
  induction L with
  | nil => trivial
  | cons a as iha =>
    rw [List.map_cons]
    cases a with
    | ctorAlt i k' hh' =>
      rw [Alt.updateCode, Alt.getCode]
      exact ⟨hih _ List.mem_cons_self (hh _ List.mem_cons_self) hL.1,
        iha (fun b hb => hih b (List.mem_cons_of_mem _ hb))
          (fun b hb => hh b (List.mem_cons_of_mem _ hb)) hL.2⟩
    | default k' =>
      rw [Alt.updateCode, Alt.getCode]
      exact ⟨hih _ List.mem_cons_self (hh _ List.mem_cons_self) hL.1,
        iha (fun b hb => hih b (List.mem_cons_of_mem _ hb))
          (fun b hb => hh b (List.mem_cons_of_mem _ hb)) hL.2⟩
    | alt _ _ _ hh' => nomatch hh'

theorem Code.borrowProj_decsDead (c : Code .impure) :
    Code.Hygienic c → Code.DecsDead c → Code.DecsDead (Code.borrowProj c) := by
  induction c using Code.borrowProj.induct with
  | case1 decl k k' _ ih =>
    intro hhyg hdd
    rw [Code.borrowProj]
    cases h : borrowProjectionChain? decl k with
    | none =>
      simp only [k', h, Option.getD_none] at ih ⊢
      exact ih hhyg.let_cont hdd
    | some k'' =>
      simp only [k', h, Option.getD_some] at ih ⊢
      have hspec := borrowProjectionChain?_spec h
      have hhyg'' : Code.Hygienic k'' :=
        hhyg.let_cont.cont hspec.binders hspec.fv hspec.jfv
      exact ih hhyg'' (hspec.decsDead hhyg.let_cont hdd)
  | case2 rs f as k h ih =>
    intro hhyg hdd; rw [Code.borrowProj]; exact ih hhyg.letValues_cont hdd
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro hhyg hdd
    rw [Code.borrowProj]
    exact ⟨ihb hhyg.jp_value hdd.1, ihk hhyg.jp_cont hdd.2⟩
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro hhyg hdd
    rw [Code.borrowProj]
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq, Code.DecsDead]
    exact alts_map_decsDead Code.borrowProj alts
      (fun a ha => ih a (Array.mem_def.2 ha))
      (fun a ha => hhyg.alt (Array.mem_def.2 ha)) hdd
  | case5 _ _ _ _ _ _ ih =>
    intro hhyg hdd; rw [Code.borrowProj]
    exact ih (hhyg.cont rfl (fun _ hx => by simp [Code.fv, hx]) (fun _ hx => hx)) hdd
  | case6 x _ _ _ _ k _ ih =>
    intro hhyg hdd; rw [Code.borrowProj]
    exact ⟨fun hfv => hdd.1 (Code.borrowProj_fv k x hfv),
      ih (hhyg.cont rfl (fun _ hx => by simp [Code.fv, hx]) (fun _ hx => hx)) hdd.2⟩
  | case7 _ _ _ ih | case11 _ _ _ _ ih =>
    intro hhyg hdd; rw [Code.borrowProj]
    exact ih (hhyg.cont rfl (fun _ hx => by simp [Code.fv, hx]) (fun _ hx => hx)) hdd
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    intro hhyg hdd; rw [Code.borrowProj]
    exact ih (hhyg.cont rfl (fun _ hx => by simp [Code.fv, hx]) (fun _ hx => hx)) hdd
  | case12 | case13 | case14 | case15 => intro _ hdd; rw [Code.borrowProj]; exact hdd
  | case16 _ _ h => cases h

private theorem BorrowDiscrProject.decsDead
    {root : FVarId} {dropChk : Bool} {discr x : FVarId} {c c' : Code .impure}
    (h : BorrowDiscrProject root dropChk discr x c c')
    (hnb : root ∉ Code.binders c)
    (hnfv : ¬ Code.fv c root)
    (hdd : Code.DecsDead c) :
    Code.DecsDead c' := by
  induction h with
  | last hv =>
    rename_i d i n chk dchk dobjs? rest h1 h2 h3
    simp only [Code.binders, List.mem_cons, not_or] at hnb
    simp only [Code.fv, not_or] at hnfv
    have hrest_nfv : ¬ Code.fv rest root := fun hf =>
      hnfv.2 ⟨hnb.1, .inr (.inr hf)⟩
    exact ⟨hrest_nfv, hdd.2⟩
  | step hv hp ih =>
    rename_i d i k k' h1
    simp only [Code.binders, List.mem_cons, not_or] at hnb
    simp only [Code.fv, not_or] at hnfv
    have hk_nfv : ¬ Code.fv k root := fun hf => hnfv.2 ⟨hnb.1, hf⟩
    exact ih hnb.2 hk_nfv hdd

private theorem BorrowDiscrAlts.decsDead
    {root : FVarId} {dropChk : Bool} {x : FVarId} {as as' : List (Alt .impure)}
    (h : BorrowDiscrAlts root dropChk x as as')
    (hnb : root ∉ Alts.binders as)
    (hnfv : ¬ Alts.fv as root)
    (hdd : Alts.DecsDead as) :
    Alts.DecsDead as' := by
  induction h with
  | nil => trivial
  | scalar hsc hrest ih =>
    rename_i info arm as₁ as₂ hh
    simp only [Alts.binders, List.mem_append, not_or] at hnb
    simp only [Alts.fv, not_or] at hnfv
    exact ⟨⟨hnfv.1, hdd.1⟩, ih hnb.2 hnfv.2 hdd.2⟩
  | heap hsc hp hrest ih =>
    rename_i info arm arm' as₁ as₂ hh
    simp only [Alts.binders, List.mem_append, not_or] at hnb
    simp only [Alts.fv, not_or] at hnfv
    exact ⟨hp.decsDead hnb.1 hnfv.1 hdd.1, ih hnb.2 hnfv.2 hdd.2⟩

private theorem BorrowDiscrBefore.decsDead
    {root x : FVarId} {c c' : Code .impure}
    (h : BorrowDiscrBefore root x c c')
    (hhyg : Code.Hygienic c)
    (hdd : Code.DecsDead c) :
    Code.DecsDead c' := by
  induction h with
  | proj hv hb ih => exact ih hhyg.let_cont hdd
  | @split x chk dropChk cs alts' h2 h3 hdiscr halts =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    rcases alts' with ⟨alts'⟩
    have hnb : root ∉ Alts.binders alts := fun hm =>
      hhyg.2 root (.inl (.inr (.inl rfl))) (by simpa [Code.binders] using hm)
    have hnfv : ¬ Alts.fv alts root := fun hf => hdd.1 (.inr hf)
    exact halts.decsDead hnb hnfv hdd.2

private theorem BorrowDiscrStep.decsDead
    {d : LetDecl .impure} {k k' : Code .impure}
    (h : BorrowDiscrStep d k k')
    (hhyg : Code.Hygienic k)
    (hdd : Code.DecsDead k) :
    Code.DecsDead k' := by
  cases h with
  | mk _ hb => exact hb.decsDead hhyg hdd

theorem Code.borrowDiscr_decsDead (c : Code .impure) :
    Code.Hygienic c → Code.DecsDead c → Code.DecsDead (Code.borrowDiscr c) := by
  induction c using Code.borrowDiscr.induct with
  | case1 decl k ih =>
    intro hhyg hdd
    rw [Code.borrowDiscr]
    dsimp only
    have hdd' := ih hhyg.let_cont hdd
    have hhyg' : Code.Hygienic (Code.borrowDiscr k) :=
      hhyg.let_cont.cont (Code.borrowDiscr_binders k) (Code.borrowDiscr_fv k) (Code.borrowDiscr_jfv k)
    cases h : borrowDiscr? decl (Code.borrowDiscr k) with
    | none => exact hdd'
    | some k' => exact (borrowDiscr?_spec h).decsDead hhyg' hdd'
  | case2 rs f as k h ih =>
    intro hhyg hdd; rw [Code.borrowDiscr]; exact ih hhyg.letValues_cont hdd
  | case3 decl k ihb ihk =>
    rcases decl with ⟨f, bn, ps, ty, b⟩
    intro hhyg hdd
    rw [Code.borrowDiscr]
    exact ⟨ihb hhyg.jp_value hdd.1, ihk hhyg.jp_cont hdd.2⟩
  | case4 cs ih =>
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    intro hhyg hdd
    rw [Code.borrowDiscr]
    simp only [Cases.updateAlts, Cases.alts, attach_map_alts_eq, Code.DecsDead]
    exact alts_map_decsDead Code.borrowDiscr alts
      (fun a ha => ih a (Array.mem_def.2 ha))
      (fun a ha => hhyg.alt (Array.mem_def.2 ha)) hdd
  | case5 _ _ _ _ _ _ ih =>
    intro hhyg hdd; rw [Code.borrowDiscr]
    exact ih (hhyg.cont rfl (fun _ hx => by simp [Code.fv, hx]) (fun _ hx => hx)) hdd
  | case6 x _ _ _ _ k _ ih =>
    intro hhyg hdd; rw [Code.borrowDiscr]
    exact ⟨fun hfv => hdd.1 (Code.borrowDiscr_fv k x hfv),
      ih (hhyg.cont rfl (fun _ hx => by simp [Code.fv, hx]) (fun _ hx => hx)) hdd.2⟩
  | case7 _ _ _ ih | case11 _ _ _ _ ih =>
    intro hhyg hdd; rw [Code.borrowDiscr]
    exact ih (hhyg.cont rfl (fun _ hx => by simp [Code.fv, hx]) (fun _ hx => hx)) hdd
  | case8 _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ _ _ ih =>
    intro hhyg hdd; rw [Code.borrowDiscr]
    exact ih (hhyg.cont rfl (fun _ hx => by simp [Code.fv, hx]) (fun _ hx => hx)) hdd
  | case12 | case13 | case14 | case15 => intro _ hdd; rw [Code.borrowDiscr]; exact hdd
  | case16 _ _ h => cases h

theorem Decl.borrowProj_decsDead {decl : Decl .impure}
    (hwf : Decl.WF decl) (hdd : Decl.DecsDead decl) :
    Decl.DecsDead (Decl.borrowProj decl) := by
  unfold Decl.DecsDead at hdd ⊢
  unfold Decl.borrowProj
  cases hv : decl.value with
  | extern e => simp [DeclValue.mapCode]
  | code c =>
    rw [hv] at hdd
    simp only [DeclValue.mapCode]
    exact Code.borrowProj_decsDead c (hwf.hygienic hv) hdd

theorem Decl.borrowDiscr_decsDead {decl : Decl .impure}
    (hwf : Decl.WF decl) (hdd : Decl.DecsDead decl) :
    Decl.DecsDead (Decl.borrowDiscr decl) := by
  unfold Decl.DecsDead at hdd ⊢
  unfold Decl.borrowDiscr
  cases hv : decl.value with
  | extern e => simp [DeclValue.mapCode]
  | code c =>
    rw [hv] at hdd
    simp only [DeclValue.mapCode]
    exact Code.borrowDiscr_decsDead c (hwf.hygienic hv) hdd

end Lean.Compiler.LCNF.CoalSpec
