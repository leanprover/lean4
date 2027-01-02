module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.BorrowSyntax
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Exchange
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
import all Lean.Compiler.LCNF.Basic
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
Relational factorization of the monadic `coalesceRC` pass (`Passes/CoalesceRC.lean`):
running `coalesceRC` produces code related by `CoalSpec.DeclsExchRel` (covering
`coalesceRefField?` and `coalesceArrayExchange?`) to the pure Stage 1 pipeline
`CoalSpec.Decl.stage1 := Decl.borrowDiscr ∘ Decl.coal ∘ Decl.borrowProj`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open CoalSpec CoalesceRC

/-- Stage 1 pure transformation on impure code: `borrowProj` → `coal` → `borrowDiscr`. -/
def CoalSpec.Code.stage1 (c : Code .impure) : Code .impure :=
  Code.borrowDiscr (Code.coal (fun _ => 0) (fun _ => 0) (Code.borrowProj c))

/-- Stage 1 pure transformation on impure declarations. -/
def CoalSpec.Decl.stage1 (decl : Decl .impure) : Decl .impure :=
  Decl.borrowDiscr (Decl.coal (Decl.borrowProj decl))

/-- The local state of the pass in terms of functions. -/
def StRel (I A D : FVarId → Nat) (P : FVarId → Bool) (st : CoalesceRC.State) : Prop :=
  (∀ x, st.incTotal.getD x 0 = I x) ∧ (∀ x, st.incAccum.getD x 0 = A x)
    ∧ (∀ x, st.decTotal.getD x 0 = D x) ∧ (∀ x, st.decPlaced.contains x = P x)

theorem getD_alter_add (m : Std.HashMap FVarId Nat) (x y : FVarId) (n : Nat)
    : (m.alter x fun v? => some (v?.getD 0 + n)).getD y 0
      = if y = x then m.getD x 0 + n else m.getD y 0 := by
  rw [Std.HashMap.getD_alter]
  by_cases h : y = x
  · subst h; simp [Std.HashMap.getD_eq_getD_getElem?]
  · simp [beq_iff_eq, Ne.symm h, h]

theorem getElem!_nat (m : Std.HashMap FVarId Nat) (x : FVarId) : m[x]! = m.getD x 0 :=
  Std.HashMap.getElem!_eq_getD_default

theorem decsB_of_hasDecB {x : FVarId}
    : ∀ {c : Code .impure}, Code.hasDecB x c = false → Code.decsB x c = 0
  | .inc .., h
  | .let .., h
  | .letValues .., h
  | .jp .., h
  | .del .., h
  | .oset .., h
  | .uset .., h
  | .sset .., h
  | .setTag .., h => by
    simp only [Code.hasDecB, Code.decsB] at h ⊢; exact decsB_of_hasDecB h
  | .dec y .., h => by
    simp only [Code.hasDecB, Code.decsB, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h ⊢
    simp [h.1, decsB_of_hasDecB h.2]
  | .cases .., _
  | .return .., _
  | .returnValues .., _
  | .jmp .., _
  | .unreach .., _
  | .fun .., _ =>
    rfl

theorem fbeq (a b : FVarId) : (a == b) = decide (a = b) := by by_cases h : a = b <;> simp [h]

abbrev CoalGoExchRel (c : Code .impure) : Prop :=
  ∀ I D st, StRel I (fun _ => 0) D (fun _ => false) st →
  ∀ ctx s,
    ∃ r st' s',
      Code.coalesceRC.go c st ctx s = .ok ((r, st'), s') ∧
      ExchRel s.ngen s'.ngen (Code.borrowDiscr (Code.coal I D (Code.borrowProj c))) r ∧
      StoreEq s s' ∧
      StRel
        (fun x => I x + Code.incsB x (Code.borrowProj c))
        (fun x => Code.incsB x (Code.borrowProj c))
        (fun x => D x + Code.decsB x (Code.borrowProj c))
        (fun x => Code.hasDecB x (Code.borrowProj c))
        st'

abbrev CoalCodeExchRel (c : Code .impure) : Prop :=
  ∀ ctx s,
    ∃ r s',
      Code.coalesceRC c ctx s = .ok (r, s') ∧
      ExchRel s.ngen s'.ngen (Code.stage1 c) r ∧
      StoreEq s s'

private theorem stRel_empty :
    StRel (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => false) ({} : CoalesceRC.State) := by
  simp [StRel]

theorem go_inc_rel
    {x : FVarId} {n : Nat} {chk p : Bool} {k : Code .impure} {h : Purity.impure = .impure}
    (ih : CoalGoExchRel k) :
    CoalGoExchRel (.inc x n chk p k h) := by
  intro I D st hst ctx s
  let st₁ : CoalesceRC.State :=
    { st with incTotal := st.incTotal.alter x (fun v? => some (v?.getD 0 + n)) }
  have hst₁ : StRel (upd I x n) (fun _ => 0) D (fun _ => false) st₁ := by
    refine ⟨fun y => ?_, hst.2.1, hst.2.2.1, hst.2.2.2⟩
    simp only [st₁, getD_alter_add, upd, hst.1]
  obtain ⟨r, st₂, s₂, hgo, hrel, hst_s, hst₂⟩ := ih (upd I x n) D st₁ hst₁ ctx s
  let st₃ : CoalesceRC.State :=
    { st₂ with incAccum := st₂.incAccum.alter x (fun v? => some (v?.getD 0 + n)) }
  have hbp : Code.borrowProj (.inc x n chk p k h) = .inc x n chk p (Code.borrowProj k) h := by
    rw [Code.borrowProj]
  have hst₃ : StRel
      (fun y => I y + Code.incsB y (Code.borrowProj (.inc x n chk p k h)))
      (fun y => Code.incsB y (Code.borrowProj (.inc x n chk p k h)))
      (fun y => D y + Code.decsB y (Code.borrowProj (.inc x n chk p k h)))
      (fun y => Code.hasDecB y (Code.borrowProj (.inc x n chk p k h))) st₃ := by
    rw [hbp]
    refine ⟨fun y => ?_, fun y => ?_, hst₂.2.2.1, hst₂.2.2.2⟩
    · simp only [st₃, hst₂.1, upd, Code.incsB]
      by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, Ne.symm hy]
    · simp only [st₃, getD_alter_add, hst₂.2.1, Code.incsB]
      by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, Ne.symm hy]
  have hacc : st₃.incAccum[x]! = n + Code.incsB x (Code.borrowProj k) := by
    rw [getElem!_nat, hst₃.2.1, hbp]; simp [Code.incsB]
  have htot : st₃.incTotal[x]! = I x + n + Code.incsB x (Code.borrowProj k) := by
    rw [getElem!_nat, hst₃.1, hbp]; simp [Code.incsB]; omega
  have hgo_unfold : Code.coalesceRC.go (.inc x n chk p k h) st ctx s =
      .ok ((if st₃.incAccum[x]! == st₃.incTotal[x]! then
              .inc x st₃.incTotal[x]! chk p r h
            else r, st₃), s₂) := by
    unfold Code.coalesceRC.go
    simp only [bind, StateT.bind, ReaderT.bind, Except.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, ReaderT.pure, Except.pure]
    have hgo' : Code.coalesceRC.go k
        { incTotal := st.incTotal.alter x (fun v? => some (v?.getD 0 + n)),
          decTotal := st.decTotal, incAccum := st.incAccum, decPlaced := st.decPlaced }
        ctx s = Except.ok ((r, st₂), s₂) := hgo
    rw [hgo']
    dsimp only
    split <;> rfl
  rw [hgo_unfold, hacc, htot, hbp]
  rw [hbp] at hst₃
  unfold Code.coal
  by_cases hI : I x = 0
  · simp only [hI, Nat.zero_add, beq_self_eq_true, ↓reduceIte]
    have hbd : Code.borrowDiscr
        (.inc x (n + Code.incsB x (Code.borrowProj k)) chk p
          (Code.coal (upd I x n) D (Code.borrowProj k)) h) =
        .inc x (n + Code.incsB x (Code.borrowProj k)) chk p
          (Code.borrowDiscr (Code.coal (upd I x n) D (Code.borrowProj k))) h := by
      rw [Code.borrowDiscr]
    rw [hbd]
    exact ⟨.inc x (n + Code.incsB x (Code.borrowProj k)) chk p r h, st₃, s₂,
      rfl, .inc hrel, hst_s, hst₃⟩
  · have hcond : (n + Code.incsB x (Code.borrowProj k) == I x + n + Code.incsB x (Code.borrowProj k)) = false := by
      simp [beq_eq_false_iff_ne]; omega
    exact ⟨r, st₃, s₂, by simp [hcond], by simp only [hI, ↓reduceIte]; exact hrel, hst_s, hst₃⟩

theorem go_dec_rel
    {x : FVarId} {n : Nat} {chk p : Bool} {o : Option Nat} {k : Code .impure}
    {h : Purity.impure = .impure} (ih : CoalGoExchRel k) :
    CoalGoExchRel (.dec x n chk p o k h) := by
  intro I D st hst ctx s
  let st₁ : CoalesceRC.State :=
    { st with decTotal := st.decTotal.alter x (fun v? => some (v?.getD 0 + n)) }
  have hst₁ : StRel I (fun _ => 0) (upd D x n) (fun _ => false) st₁ := by
    refine ⟨hst.1, hst.2.1, fun y => ?_, hst.2.2.2⟩
    simp only [st₁, getD_alter_add, upd, hst.2.2.1]
  obtain ⟨r, st₂, s₂, hgo, hrel, hst_s, hst₂⟩ := ih I (upd D x n) st₁ hst₁ ctx s
  have hbp : Code.borrowProj (.dec x n chk p o k h) = .dec x n chk p o (Code.borrowProj k) h := by
    rw [Code.borrowProj]
  have hgo_unfold : Code.coalesceRC.go (.dec x n chk p o k h) st ctx s =
      if !st₂.decPlaced.contains x then
        .ok ((.dec x st₂.decTotal[x]! chk p o r h,
          { st₂ with decPlaced := st₂.decPlaced.insert x }), s₂)
      else
        .ok ((r, st₂), s₂) := by
    unfold Code.coalesceRC.go
    simp only [bind, StateT.bind, ReaderT.bind, Except.bind, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, ReaderT.pure, Except.pure]
    have hgo' : Code.coalesceRC.go k
        { incTotal := st.incTotal,
          decTotal := st.decTotal.alter x (fun v? => some (v?.getD 0 + n)),
          incAccum := st.incAccum, decPlaced := st.decPlaced }
        ctx s = Except.ok ((r, st₂), s₂) := hgo
    rw [hgo']
    dsimp only
    split <;> rfl
  rw [hgo_unfold, hst₂.2.2.2, hbp]
  unfold Code.coal
  cases hhd : Code.hasDecB x (Code.borrowProj k)
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hdecs0 : Code.decsB x (Code.borrowProj k) = 0 := decsB_of_hasDecB hhd
    have hdt : st₂.decTotal[x]! = D x + n := by
      rw [getElem!_nat, hst₂.2.2.1]; simp [upd, hdecs0]
    have hbd : Code.borrowDiscr
        (.dec x (D x + n) chk p o (Code.coal I (upd D x n) (Code.borrowProj k)) h) =
        .dec x (D x + n) chk p o (Code.borrowDiscr (Code.coal I (upd D x n) (Code.borrowProj k))) h := by
      rw [Code.borrowDiscr]
    rw [hbd]
    refine ⟨.dec x (D x + n) chk p o r h, { st₂ with decPlaced := st₂.decPlaced.insert x }, s₂,
      by simp [hhd, hdt], .dec hrel, hst_s, ?_⟩
    refine ⟨hst₂.1, hst₂.2.1, fun y => ?_, fun y => ?_⟩
    · simp only [hst₂.2.2.1, upd, Code.decsB]
      by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, Ne.symm hy]
    · simp only [Std.HashSet.contains_insert, hst₂.2.2.2, Code.hasDecB, fbeq]
  · simp only [↓reduceIte]
    refine ⟨r, st₂, s₂, by simp [hhd], hrel, hst_s, ?_⟩
    refine ⟨hst₂.1, hst₂.2.1, fun y => ?_, fun y => ?_⟩
    · simp only [hst₂.2.2.1, upd, Code.decsB]
      by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy, Ne.symm hy]
    · simp only [hst₂.2.2.2, Code.hasDecB]
      by_cases hy : y = x
      · subst hy; simp [hhd]
      · simp [Ne.symm hy]

theorem go_let_rel {decl : LetDecl .impure} {k : Code .impure}
    (ih : CoalGoExchRel ((borrowProjectionChain? decl k).getD k)) :
    CoalGoExchRel (.let decl k) := by
  intro I D st hst ctx s
  let k' := (borrowProjectionChain? decl k).getD k
  obtain ⟨r, st₁, s₁, hgo, hrel, hst_s₁, hst₁⟩ := ih I D st hst ctx s
  have hbp : Code.borrowProj (.let decl k) = .let decl (Code.borrowProj k') := by
    rw [Code.borrowProj]
  have hcoal : Code.coal I D (Code.borrowProj (.let decl k)) =
      .let decl (Code.coal I D (Code.borrowProj k')) := by
    rw [hbp, Code.coal]
  have hbd : Code.borrowDiscr (Code.coal I D (Code.borrowProj (.let decl k))) =
      .let decl ((borrowDiscr? decl (Code.borrowDiscr (Code.coal I D (Code.borrowProj k')))).getD
        (Code.borrowDiscr (Code.coal I D (Code.borrowProj k')))) := by
    rw [hcoal, Code.borrowDiscr]
  have hgo_unfold : Code.coalesceRC.go (.let decl k) st ctx s =
      match coalesceRefField? decl r with
      | some action =>
        match action ctx s₁ with
        | .ok (out, s₂) => .ok ((out, st₁), s₂)
        | .error e => .error e
      | none =>
        let r_d := (borrowDiscr? decl r).getD r
        match coalesceArrayExchange? decl r_d with
        | some action =>
          match action ctx s₁ with
          | .ok (out, s₂) => .ok ((out, st₁), s₂)
          | .error e => .error e
        | none => .ok (((Code.let decl k).updateCont! r_d, st₁), s₁) := by
    unfold Code.coalesceRC.go
    simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure,
      liftM, monadLift, MonadLift.monadLift]
    have hgo' : Code.coalesceRC.go k' st ctx s = .ok ((r, st₁), s₁) := hgo
    rw [hgo']
    dsimp only
    cases coalesceRefField? decl r with
    | some action =>
      dsimp only
      unfold StateT.lift
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure]
      cases action ctx s₁ <;> rfl
    | none =>
      dsimp only
      cases coalesceArrayExchange? decl ((borrowDiscr? decl r).getD r) with
      | none => rfl
      | some action =>
        dsimp only
        unfold StateT.lift
        simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
          Except.pure]
        cases action ctx s₁ <;> rfl
  have hst_let : StRel
      (fun x => I x + Code.incsB x (Code.borrowProj (.let decl k)))
      (fun x => Code.incsB x (Code.borrowProj (.let decl k)))
      (fun x => D x + Code.decsB x (Code.borrowProj (.let decl k)))
      (fun x => Code.hasDecB x (Code.borrowProj (.let decl k))) st₁ := by
    simpa [hbp, Code.incsB, Code.decsB, Code.hasDecB] using hst₁
  rw [hgo_unfold, hbd]
  cases href : coalesceRefField? decl r with
  | some action =>
    obtain ⟨out, s₂, hact, hstep, hng₂, hst_s₂⟩ :=
      CompilerM.run_of_triple (coalesceRefField?_spec href s₁ s₁.ngen) (ctx := ctx)
        ⟨StoreEq.refl s₁, rfl⟩
    dsimp only
    rw [hact]
    have hbd_none : borrowDiscr? decl (Code.borrowDiscr (Code.coal I D (Code.borrowProj k'))) = none := by
      generalize hEq : Code.let decl r = lhs at hstep
      cases hstep with
      | mk hread _ =>
        cases hEq
        unfold borrowDiscr?
        simp [hread]
    rw [hbd_none, Option.getD_none]
    exact ⟨out, st₁, s₂, rfl, hng₂ ▸ .letRefField hrel hstep, hst_s₁.trans hst_s₂, hst_let⟩
  | none =>
    dsimp only
    let r_d := (borrowDiscr? decl r).getD r
    have hrel_d : ExchRel s.ngen s₁.ngen
        ((borrowDiscr? decl (Code.borrowDiscr (Code.coal I D (Code.borrowProj k')))).getD
          (Code.borrowDiscr (Code.coal I D (Code.borrowProj k')))) r_d :=
      hrel.borrowDiscr
    cases hex : coalesceArrayExchange? decl r_d with
    | none =>
      exact ⟨.let decl r_d, st₁, s₁, by simp [Code.updateCont!, r_d], .let_ hrel_d, hst_s₁, hst_let⟩
    | some action =>
      obtain ⟨out, s₂, hact, hstep, hng₂, hst_s₂⟩ :=
        CompilerM.run_of_triple (coalesceArrayExchange?_spec hex s₁ s₁.ngen) (ctx := ctx)
          ⟨StoreEq.refl s₁, rfl⟩
      dsimp only
      rw [hact]
      exact ⟨out, st₁, s₂, rfl, hng₂ ▸ .letExch hrel_d hstep, hst_s₁.trans hst_s₂, hst_let⟩

theorem go_jp_rel {decl : FunDecl .impure} {k : Code .impure}
    (ihb : CoalCodeExchRel decl.value) (ihk : CoalGoExchRel k) :
    CoalGoExchRel (.jp decl k) := by
  cases decl with | mk fvarId binderName params type val =>
  intro I D st hst ctx s
  obtain ⟨b', s₁, hcb, hrel_b, hst_s₁⟩ := ihb ctx s
  let decl' : FunDecl .impure := ⟨fvarId, binderName, params, type, b'⟩
  let s₁' : CompilerM.State := { s₁ with lctx := s₁.lctx.addFunDecl decl' }
  obtain ⟨k', st₂, s₂, hgk, hrel_k, hst_s₂, hst₂⟩ := ihk I D st hst ctx s₁'
  have hupd1 : (FunDecl.mk fvarId binderName params type val).updateValue b' ctx s₁ =
      .ok (decl', s₁') := rfl
  have hbp : Code.borrowProj (.jp ⟨fvarId, binderName, params, type, val⟩ k) =
      .jp ⟨fvarId, binderName, params, type, Code.borrowProj val⟩ (Code.borrowProj k) := by
    rw [Code.borrowProj]; rfl
  have hstage : Code.borrowDiscr (Code.coal I D (Code.borrowProj (.jp ⟨fvarId, binderName, params, type, val⟩ k))) =
      .jp ⟨fvarId, binderName, params, type, Code.stage1 val⟩
        (Code.borrowDiscr (Code.coal I D (Code.borrowProj k))) := by
    rw [hbp, Code.coal, Code.borrowDiscr]; rfl
  refine ⟨.jp decl' k', st₂, s₂, ?_, ?_, hst_s₁.trans hst_s₂, ?_⟩
  · unfold Code.coalesceRC.go
    simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure, ReaderT.pure,
      Except.pure, liftM, monadLift, MonadLift.monadLift, StateT.lift]
    rw [hcb]
    dsimp only
    rw [hupd1]
    dsimp only
    rw [hgk]
    simp [Code.updateFun!]
  · rw [hstage]
    exact ExchRel.jp (decl := ⟨fvarId, binderName, params, type, Code.stage1 val⟩) hrel_b hrel_k
  · simpa [hbp, Code.incsB, Code.decsB, Code.hasDecB] using hst₂

private theorem map_updateCode_comp (f g : Code .impure → Code .impure) (alts : List (Alt .impure)) :
    (alts.map fun a => a.updateCode (f a.getCode)).map (fun a => a.updateCode (g a.getCode)) =
    alts.map fun a => a.updateCode (g (f a.getCode)) := by
  induction alts with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih]
    congr 1
    cases a with
    | ctorAlt | default => simp [Alt.updateCode, Alt.getCode]
    | alt _ _ _ hh => nomatch hh

private theorem attach_map_toList (f : Code .impure → Code .impure) (alts : List (Alt .impure)) :
    (Array.map (fun x : { x // x ∈ ({ toList := alts } : Array (Alt .impure)) } =>
        x.val.updateCode (f x.val.getCode))
      ({ toList := alts } : Array (Alt .impure)).attach) =
    ⟨alts.map fun a => a.updateCode (f a.getCode)⟩ := by
  apply Array.ext'; simp

private theorem list_mapM_cases_rel (alts : List (Alt .impure))
    (ih : ∀ alt ∈ alts, CoalCodeExchRel alt.getCode) (st : CoalesceRC.State)
    (ctx : CompilerM.Context) (s : CompilerM.State) :
    ∃ alts' s',
      alts.mapM (fun alt => alt.mapCodeM (fun c => (Code.coalesceRC c : M (Code .impure)))) st ctx s =
        .ok ((alts', st), s') ∧
      AltsExchRel s.ngen s'.ngen
        (alts.map fun alt => alt.updateCode (Code.stage1 alt.getCode)) alts' ∧
      StoreEq s s' := by
  induction alts generalizing s with
  | nil => exact ⟨[], s, rfl, .nil, StoreEq.refl s⟩
  | cons a as iha =>
    obtain ⟨k', s₁, hck, hrel₁, hst₁⟩ := ih a List.mem_cons_self ctx s
    obtain ⟨as', s₂, hcas, hrel₂, hst₂⟩ := iha (fun alt ha => ih alt (List.mem_cons_of_mem _ ha)) s₁
    have hm1 : a.mapCodeM (fun c => (Code.coalesceRC c : M (Code .impure))) st ctx s =
        .ok ((a.updateCode k', st), s₁) := by
      rw [Alt.mapCodeM_eq]
      simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure, ReaderT.pure,
        Except.pure, liftM, monadLift, MonadLift.monadLift, StateT.lift]
      rw [hck]
    refine ⟨a.updateCode k' :: as', s₂, ?_, ?_, hst₁.trans hst₂⟩
    · rw [List.mapM_cons]
      simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure, ReaderT.pure,
        Except.pure]
      rw [hm1]; dsimp only; rw [hcas]
    · rw [List.map_cons]
      cases a with
      | ctorAlt info k hh =>
        exact .ctor hrel₁ hrel₂
      | default k =>
        exact .default hrel₁ hrel₂
      | alt _ _ _ hh => nomatch hh

theorem go_cases_rel {c : Cases .impure}
    (ih : ∀ alt ∈ c.alts, CoalCodeExchRel alt.getCode) :
    CoalGoExchRel (.cases c) := by
  intro I D st hst ctx s
  rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
  obtain ⟨alts', s', h1, hrel, hst_s⟩ :=
    list_mapM_cases_rel alts (fun alt ha => ih alt (Array.mem_def.2 ha)) st ctx s
  have hbp : Code.borrowProj (.cases ⟨tn, rt, d, ⟨alts⟩⟩) =
      .cases ⟨tn, rt, d, ⟨alts.map fun a => a.updateCode (Code.borrowProj a.getCode)⟩⟩ := by
    rw [Code.borrowProj]; simp only [Cases.updateAlts, Cases.alts, attach_map_toList]
  have hstage : Code.borrowDiscr (Code.coal I D (Code.borrowProj (.cases ⟨tn, rt, d, ⟨alts⟩⟩))) =
      .cases ⟨tn, rt, d, ⟨alts.map fun a => a.updateCode (Code.stage1 a.getCode)⟩⟩ := by
    rw [hbp, Code.coal]
    simp only [Cases.updateAlts, Cases.alts, attach_map_toList]
    rw [Code.borrowDiscr]
    simp only [Cases.updateAlts, Cases.alts, attach_map_toList, map_updateCode_comp]
    rw [map_updateCode_comp (f := fun c => Code.coal (fun _ => 0) (fun _ => 0) (Code.borrowProj c))
      (g := Code.borrowDiscr)]
    rfl
  refine ⟨.cases ⟨tn, rt, d, alts'.toArray⟩, st, s', ?_, ?_, hst_s, ?_⟩
  · unfold Code.coalesceRC.go
    rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList]
    simp only [Cases.alts, bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure,
      ReaderT.pure, Except.pure]
    have hmap : (List.toArray <$> alts.mapM (m := M)
        (fun (alt : Alt .impure) => alt.mapCodeM (fun c => (Code.coalesceRC c : M (Code .impure))))) st ctx s =
        Except.ok ((alts'.toArray, st), s') := by
      show (alts.mapM (m := M) (fun (alt : Alt .impure) => alt.mapCodeM (fun c => (Code.coalesceRC c : M (Code .impure)))) st ctx s).map
        (fun p => ((p.1.1.toArray, p.1.2), p.2)) = _
      rw [h1]; rfl
    rw [hmap]
    simp [Code.updateAlts!, Cases.updateAlts]
  · rw [hstage]
    exact ExchRel.cases (c := ⟨tn, rt, d, ⟨alts.map fun a => a.updateCode (Code.stage1 a.getCode)⟩⟩)
      (alts' := alts'.toArray) hrel
  · simpa [hbp, Code.incsB, Code.decsB, Code.hasDecB] using hst

theorem coal_exchRel_all : ∀ c : Code .impure, CoalCodeExchRel c := by
  apply Code.coalesceRC.induct (motive1 := CoalGoExchRel) (motive2 := CoalCodeExchRel)
  case case1 => exact fun _ _ _ _ _ _ ih => go_inc_rel ih
  case case2 => exact fun _ _ _ _ _ _ _ ih => go_dec_rel ih
  case case3 => exact fun _ _ _ ih => go_let_rel ih
  case case4 => exact fun _ _ ihb ihk => go_jp_rel ihb ihk
  case case5 => exact fun _ ih => go_cases_rel ih
  case case16 =>
    intro code ih ctx s
    obtain ⟨r, st', s', hgo, hrel, hst_s, -⟩ := ih (fun _ => 0) (fun _ => 0) {} stRel_empty ctx s
    refine ⟨r, s', ?_, hrel, hst_s⟩
    unfold Code.coalesceRC
    show (Code.coalesceRC.go code {} ctx s).map (fun p => (p.1.1, p.2)) = _
    rw [hgo]; rfl
  case case12 =>
    intro xs h I D st hst ctx s
    exact ⟨.returnValues xs h, st, s, by rw [Code.coalesceRC.go]; rfl,
      by rw [Code.borrowProj, Code.coal, Code.borrowDiscr]; exact .refl, StoreEq.refl s,
      by simpa [Code.borrowProj, Code.incsB, Code.decsB, Code.hasDecB] using hst⟩
  case case13 =>
    intro x I D st hst ctx s
    exact ⟨.return x, st, s, by rw [Code.coalesceRC.go]; rfl,
      by rw [Code.borrowProj, Code.coal, Code.borrowDiscr]; exact .refl, StoreEq.refl s,
      by simpa [Code.borrowProj, Code.incsB, Code.decsB, Code.hasDecB] using hst⟩
  case case14 =>
    intro x args I D st hst ctx s
    exact ⟨.jmp x args, st, s, by rw [Code.coalesceRC.go]; rfl,
      by rw [Code.borrowProj, Code.coal, Code.borrowDiscr]; exact .refl, StoreEq.refl s,
      by simpa [Code.borrowProj, Code.incsB, Code.decsB, Code.hasDecB] using hst⟩
  case case15 =>
    intro ty I D st hst ctx s
    exact ⟨.unreach ty, st, s, by rw [Code.coalesceRC.go]; rfl,
      by rw [Code.borrowProj, Code.coal, Code.borrowDiscr]; exact .refl, StoreEq.refl s,
      by simpa [Code.borrowProj, Code.incsB, Code.decsB, Code.hasDecB] using hst⟩
  all_goals
    intros
    rename_i ih
    intro I D st hst ctx s
    obtain ⟨r, st', s', hgo, hrel, hst_s, hst'⟩ := ih I D st hst ctx s
    apply Exists.intro
    refine ⟨st', s', ?_, ?_, hst_s, ?_⟩
    · unfold Code.coalesceRC.go
      simp only [bind, StateT.bind, ReaderT.bind, Except.bind, pure, StateT.pure, ReaderT.pure,
        Except.pure]
      rw [hgo]
    · rw [Code.borrowProj, Code.coal, Code.borrowDiscr]
      simp only [Code.updateCont!]
      first | exact .letValues hrel | exact .del hrel | exact .oset hrel | exact .uset hrel | exact .sset hrel | exact .setTag hrel
    · rw [Code.borrowProj]
      simpa [Code.incsB, Code.decsB, Code.hasDecB] using hst'

theorem Decl.coalesceRC_exchRel (decl : Decl .impure) (ctx : CompilerM.Context) (s : CompilerM.State) :
    ∃ r s',
      decl.coalesceRC ctx s = .ok (r, s') ∧
      DeclExchRel s.ngen s'.ngen (CoalSpec.Decl.stage1 decl) r ∧
      StoreEq s s' := by
  unfold Decl.coalesceRC CoalSpec.Decl.stage1 CoalSpec.Decl.borrowDiscr CoalSpec.Decl.coal CoalSpec.Decl.borrowProj
  cases hv : decl.value with
  | code c =>
    rw [DeclValue.mapCodeM_code]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    obtain ⟨c', s', hc', hrel, hst⟩ := coal_exchRel_all c ctx s
    rw [hc']
    exact ⟨{ decl with value := .code c' }, s', rfl,
      ⟨rfl, rfl, rfl, by simpa [DeclValue.mapCode, hv, Code.stage1] using hrel⟩, hst⟩
  | extern e =>
    rw [DeclValue.mapCodeM_extern]
    exact ⟨{ decl with value := .extern e }, s, rfl,
      ⟨rfl, rfl, rfl, by simp [DeclValue.mapCode]⟩, StoreEq.refl s⟩

private theorem list_mapM_coalesceRC_exchRel (ds : List (Decl .impure))
    (ctx : CompilerM.Context) (s : CompilerM.State) :
    ∃ ds' s',
      ds.mapM (m := CompilerM) (fun decl => do checkSystem "LCNF compiler"; decl.coalesceRC) ctx s =
        .ok (ds', s') ∧
      DeclsExchRel s.ngen s'.ngen (ds.map CoalSpec.Decl.stage1) ds' ∧
      StoreEq s s' := by
  induction ds generalizing s with
  | nil => exact ⟨[], s, rfl, .nil, StoreEq.refl s⟩
  | cons d ds ih =>
    rw [List.map_cons, List.mapM_cons]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    have hchk : checkSystem "LCNF compiler" ctx s = .ok ((), s) := by
      obtain ⟨_, _, h, hpost⟩ :=
        CompilerM.run_of_triple
          (checkSystem_spec "LCNF compiler" (post := fun r _ s' => r = () ∧ s' = s))
          (ctx := ctx) (s := s) ⟨rfl, rfl⟩
      rcases hpost with ⟨rfl, rfl⟩
      exact h
    rw [hchk]
    dsimp only
    obtain ⟨d', s₁, hd', hrel₁, hst₁⟩ := Decl.coalesceRC_exchRel d ctx s
    rw [hd']
    dsimp only
    obtain ⟨ds', s₂, hds', hrel₂, hst₂⟩ := ih s₁
    simp only [bind] at hds' ⊢
    rw [hds']
    exact ⟨d' :: ds', s₂, rfl, .cons hrel₁ hrel₂, hst₁.trans hst₂⟩

/--
Running `coalesceRC` succeeds and produces declarations related by `DeclsExchRel` to the
Stage 1 pure module `decls.map CoalSpec.Decl.stage1`.
-/
theorem coalesceRC_run_exchRel
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : coalesceRC.run decls ctx s = .ok (decls', s')) :
    DeclsExchRel s.ngen s'.ngen (decls.map CoalSpec.Decl.stage1).toList decls'.toList ∧
    StoreEq s s' := by
  have hrun : decls.mapM (m := CompilerM)
      (fun decl => do checkSystem "LCNF compiler"; decl.coalesceRC) ctx s = .ok (decls', s') := h
  rw [Array.mapM_eq_mapM_toList] at hrun
  obtain ⟨ds', s₁, hds', hrel, hst⟩ := list_mapM_coalesceRC_exchRel decls.toList ctx s
  have hmap : (List.toArray <$> decls.toList.mapM (m := CompilerM)
      (fun decl => do checkSystem "LCNF compiler"; decl.coalesceRC)) ctx s = .ok (ds'.toArray, s₁) := by
    show (decls.toList.mapM (m := CompilerM)
      (fun decl => do checkSystem "LCNF compiler"; decl.coalesceRC) ctx s).map
      (fun p => (p.1.toArray, p.2)) = _
    rw [hds']; rfl
  rw [hmap] at hrun
  cases hrun
  simpa using ⟨hrel, hst⟩

end Lean.Compiler.LCNF
