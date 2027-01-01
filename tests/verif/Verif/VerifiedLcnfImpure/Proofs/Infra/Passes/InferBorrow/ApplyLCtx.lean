module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Borrows
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.MapM
import all Lean.Compiler.LCNF.Basic

/-!
The local context after `apply decls map` (`apply_lctx`): `apply.updateParams` records the
parameters with their new borrow annotations and `FunDecl.update` records the join points with their
new parameters and bodies, in the order of `Code.goLCtx`.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

/-! ## The local context, computed -/

/-- The effect of `p.updateBorrow b.borrow` on the local context. -/
def updStep (l : LCtx) (pb : Param .impure × Param .impure) : LCtx :=
  if pb.2.borrow = pb.1.borrow then
    l
  else
    l.addParam (pu := .impure) { pb.1 with borrow := pb.2.borrow }

/-- The effect of `apply.updateParams ps bs` on the local context. -/
def updLCtx (ps bs : Array (Param .impure)) (l : LCtx) : LCtx := (ps.zip bs).toList.foldl updStep l

mutual

/-- The effect of `apply.go` on the code `c` of the declaration `dn` on the local context. -/
def Code.goLCtx (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    : Code .impure → LCtx → LCtx
  | .jp ⟨j, bn, ps, t, b⟩ k, l =>
    Code.goLCtx M dn k
      ((Code.goLCtx M dn b (updLCtx ps M[ParamMap.Key.jp dn j]! l)).addFunDecl
        ⟨j, bn, updParamsF ps M[ParamMap.Key.jp dn j]!, t, Code.applyF M dn b⟩)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, l =>
    Alts.goLCtx M dn alts l
  | .letValues _ _ _ k _, l
  | .let _ k, l
  | .uset _ _ _ k _, l
  | .sset _ _ _ _ _ k _, l =>
    Code.goLCtx M dn k l
  | _, l => l

def Alts.goLCtx (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    : List (Alt .impure) → LCtx → LCtx
  | [], l => l
  | .ctorAlt _ k _ :: alts, l
  | .default k :: alts, l
  | .alt _ _ k _ :: alts, l =>
    Alts.goLCtx M dn alts (Code.goLCtx M dn k l)

end

/-- The effect of `apply` on a declaration on the local context. -/
def declLCtx (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (l : LCtx) (d : Decl .impure)
    : LCtx :=
  match d.value with
  | .code c => updLCtx d.params M[ParamMap.Key.decl d.name]! (Code.goLCtx M d.name c l)
  | .extern .. => l

/-! ## The monadic code -/

theorem SameExceptLCtx.trans
    {s₁ s₂ s₃ : CompilerM.State} (h₁ : SameExceptLCtx s₁ s₂) (h₂ : SameExceptLCtx s₂ s₃)
    : SameExceptLCtx s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem SameExceptLCtx.refl (s : CompilerM.State) : SameExceptLCtx s s := ⟨StoreEq.refl s, rfl⟩

theorem cm_array_mapM_fold
    {α β : Type} (g : α → β) (step : LCtx → α → LCtx) (f : α → CompilerM β) (xs : Array α)
    (hf : ∀ x ∈ xs, ∀ post : β → CompilerM.Assn,
      ⦃fun c s => ∀ s', SameExceptLCtx s s' → s'.lctx = step s.lctx x → post (g x) c s'⦄ f x ⦃post⦄)
    (post : Array β → CompilerM.Assn)
    : ⦃fun c s =>
      ∀ s', SameExceptLCtx s s' → s'.lctx = xs.toList.foldl step s.lctx → post (xs.map g) c s'⦄
      xs.mapM f
      ⦃post⦄ :=
  ⟨fun c s h =>
    (Array.mapM_pp f ⊥
        (fun _ _ _ => True)
        (fun _ _ _ => True)
        (fun x _ s y s' => y = g x ∧ SameExceptLCtx s s' ∧ s'.lctx = step s.lctx x)
        (fun l _ s ys s' => ys = l.map g ∧ SameExceptLCtx s s' ∧ s'.lctx = l.foldl step s.lctx)
        (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ _ => trivial)
        (fun _ s _ => ⟨rfl, SameExceptLCtx.refl s, rfl⟩)
        (fun _ _ _ _ _ _ _ _ _ h h' =>
          ⟨by rw [h.1, h'.1]; rfl, h.2.1.trans h'.2.1, by rw [h'.2.2, h.2.2]; rfl⟩)
        xs
        (fun x hx post =>
          ⟨fun c s h => (hf x hx post).le_wp c s fun s' hs he => h.2 _ s' ⟨rfl, hs, he⟩⟩)
        post).le_wp c s ⟨
      trivial,
      fun ys s' ho => by
        rw [show ys = xs.map g from Array.ext' (by simpa using ho.1)]; exact h s' ho.2.1 ho.2.2
    ⟩⟩

theorem updateParams_lctx
    (ps bs : Array (Param .impure)) (post : Array (Param .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      ∀ s', SameExceptLCtx s s' → s'.lctx = updLCtx ps bs s.lctx → post (updParamsF ps bs) c s'⦄
      apply.updateParams ps bs
      ⦃post⦄ := by
  rw [updateParams_eq]
  exact cm_array_mapM_fold
    (fun pb => { pb.1 with borrow := pb.2.borrow })
    updStep
    (fun x => x.1.updateBorrow x.2.borrow)
    (ps.zip bs)
    (fun ⟨p, b⟩ _ post' => by
      refine ⟨fun c s h =>
        (Param.updateBorrow_spec (post := post') (epost := ⊥) p b.borrow).le_wp c s ?_⟩
      split
      · rename_i hb
        have : ({ p with borrow := b.borrow } : Param .impure) = p := by cases p; simp_all
        rw [← this]
        exact h s (SameExceptLCtx.refl s) (by simp [updStep, hb])
      · rename_i hb
        exact h _ (SameExceptLCtx.refl s) (by simp [updStep, hb]))
    post

theorem Alts.goLCtx_eq (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    : ∀ (alts : List (Alt .impure)) (l : LCtx),
      alts.foldl (fun l a => Code.goLCtx M dn a.getCode l) l = Alts.goLCtx M dn alts l
  | [], _ => rfl
  | .ctorAlt _ k _ :: alts, l
  | .default k :: alts, l
  | .alt _ _ k _ :: alts, l => by
    rw [List.foldl_cons]; exact Alts.goLCtx_eq M dn alts _

theorem Alts.applyF_eq_map (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    : ∀ alts : List (Alt .impure),
      Code.NoRC (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
        → alts.map (fun a => Alt.updateCode a (Code.applyF M dn a.getCode))
          = Alts.applyF M dn alts
  | [], _ => rfl
  | a :: alts, h => by
    have h' : Code.NoRC (.cases ⟨tn, rt, d, ⟨alts⟩⟩) := ⟨trivial, ((Alts.all_cons a alts).1 h.2).2⟩
    cases a with
    | ctorAlt | default =>
      simp only [List.map_cons, Alts.applyF, Alts.applyF_eq_map M dn alts h']; rfl
    | alt _ _ _ h => nomatch h

theorem applyGo_lctx (map : ParamMap) (dn : Name)
    : ∀ code : Code .impure,
      Code.NoRC code
        → ∀ post : Code .impure → CompilerM.Assn,
          ⦃fun ctx s =>
            ∀ s',
              SameExceptLCtx s s' → s'.lctx = Code.goLCtx map.map dn code s.lctx
                → post (Code.applyF map.map dn code) ctx s'⦄
          apply.go map dn code
          ⦃post⦄ := by
  intro code
  induction code using apply.go.induct with
  | case1 decl k ihv ihk =>
    intro hrc post
    rcases decl with ⟨j, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := (Code.noRC_jp _ _).1 hrc
    simp only [FunDecl.value] at hrc'
    have hv := ihv hrc'.1
    have hk := ihk hrc'.2
    have hps := updateParams_lctx ps map.map[ParamMap.Key.jp dn j]!
    clear ihv ihk
    rw [apply.go]
    simp only [FunDecl.value, FunDecl.params, FunDecl.type, FunDecl.fvarId]
    vcgen
    rename_i hpost s₁ hs₁ he₁ s₂ hs₂ he₂ s₃ hs₃ he₃
    simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
    refine hpost _ (hs₁.trans (hs₂.trans hs₃)) ?_
    simp only [he₃, he₂, he₁, Code.goLCtx]
    rfl
  | case2 cs ih =>
    intro hrc post
    rcases cs with ⟨tn, rt, discr, ⟨alts⟩⟩
    have hm :=
      cm_array_mapM_fold
        (fun a => Alt.updateCode a (Code.applyF map.map dn a.getCode))
        (fun l a => Code.goLCtx map.map dn a.getCode l)
        (·.mapCodeM (apply.go map dn)) (Cases.mk tn rt discr ⟨alts⟩).alts
        (fun a ha post' => by
          have iha := ih a ha ((Code.noRC_cases _).1 hrc a ha)
          clear ih
          rw [Alt.mapCodeM_eq]
          cases a with
          | ctorAlt | default =>
            simp only [Alt.getCode] at iha ⊢
            vcgen
            rename_i h s' hs' he
            exact h _ hs' he
          | alt _ _ _ h => nomatch h)
    rw [apply.go, Array.mapMonoM_eq_mapM]
    vcgen
    rename_i h s' hs' he
    simp only [Code.updateAlts!, Cases.updateAlts]
    have e1 := Alts.applyF_eq_map map.map dn alts hrc
    have e2 := Alts.goLCtx_eq map.map dn alts
    simp only [Cases.alts, List.map_toArray, e1] at h ⊢
    refine h _ hs' ?_
    rw [he]
    simp only [Cases.alts, e2, Code.goLCtx]
  | case3 _ _ _ k ih | case4 decl k ih | case5 _ _ _ k _ ih | case6 _ _ _ _ _ k _ ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [apply.go]
    vcgen
    rename_i h s' hs' he
    simp only [Code.updateCont!]
    exact h _ hs' (by rw [he]; simp only [Code.goLCtx])
  | case7 | case8 | case9 | case10 =>
    intro _ post
    rw [apply.go]
    vcgen
    rename_i h
    exact h _ (SameExceptLCtx.refl _) (by simp only [Code.goLCtx])
  | case11 | case12 | case13 | case14 | case15 => intro hrc; exact nomatch hrc.root

/--
`apply` returns the declarations with the borrow annotations of the parameter map, in the local
context `declLCtx`.
-/
theorem apply_lctx
    (decls : Array (Decl .impure)) (hrc : ∀ d ∈ decls, Decl.NoRC d)
    (map : ParamMap) (post : Array (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      ∀ s',
        SameExceptLCtx s s' → s'.lctx = decls.toList.foldl (declLCtx map.map) s.lctx
          → post (decls.map (Decl.applyF map.map)) c s'⦄
      apply decls map
      ⦃post⦄ := by
  unfold apply
  refine
    cm_array_mapM_fold (Decl.applyF map.map) (declLCtx map.map) _ decls (fun d hd post' => ?_) post
  split
  · rename_i c hc
    have hrc' : Code.NoRC c := (hrc d hd).code hc
    have hgo := applyGo_lctx map d.name c hrc'
    have hps := updateParams_lctx d.params map.map[ParamMap.Key.decl d.name]!
    vcgen
    rename_i h s₁ hs₁ he₁ s₂ hs₂ he₂
    have e
        : Decl.applyF map.map d
          = {
            d with
            params := updParamsF d.params map.map[ParamMap.Key.decl d.name]!
            value := .code (Code.applyF map.map d.name c)
          } := by
      simp only [Decl.applyF, hc]
    rw [← e]
    exact h _ (hs₁.trans hs₂) (by rw [he₂, he₁]; simp only [declLCtx, hc])
  · rename_i hc
    vcgen
    rename_i h
    have e : Decl.applyF map.map d = d := by
      unfold Decl.applyF
      split
      · rename_i c hv; exact absurd hv (hc c)
      · rfl
    rw [← e]
    refine h _ (SameExceptLCtx.refl _) ?_
    unfold declLCtx
    split
    · rename_i c hv; exact absurd hv (hc c)
    · rfl

/-! ## The computed local context -/

section Pure

theorem updStep_lets (l : LCtx) (pb : Param .impure × Param .impure)
    : (updStep l pb).letDecls .impure = l.letDecls .impure := by
  unfold updStep; split <;> rfl

theorem updStep_funs (l : LCtx) (pb : Param .impure × Param .impure)
    : (updStep l pb).funDecls .impure = l.funDecls .impure := by
  unfold updStep; split <;> rfl

theorem updStep_params
    (l : LCtx) (pb : Param .impure × Param .impure) (x : FVarId) (hx : x ≠ pb.1.fvarId)
    : ((updStep l pb).params .impure)[x]? = (l.params .impure)[x]? := by
  unfold updStep
  split
  · rfl
  · rw [LCtx.params_addParam, Std.HashMap.getElem?_insert]
    simp only [beq_iff_eq]
    split
    · rename_i h; exact absurd h.symm hx
    · rfl

theorem foldl_updStep_lets
    : ∀ (zs : List (Param .impure × Param .impure)) (l : LCtx),
      (zs.foldl updStep l).letDecls .impure = l.letDecls .impure
  | [], _ => rfl
  | z :: zs, l => by rw [List.foldl_cons, foldl_updStep_lets zs, updStep_lets]

theorem foldl_updStep_funs
    : ∀ (zs : List (Param .impure × Param .impure)) (l : LCtx),
      (zs.foldl updStep l).funDecls .impure = l.funDecls .impure
  | [], _ => rfl
  | z :: zs, l => by rw [List.foldl_cons, foldl_updStep_funs zs, updStep_funs]

theorem foldl_updStep_params
    : ∀ (zs : List (Param .impure × Param .impure)) (l : LCtx) (x : FVarId),
      x ∉ zs.map (·.1.fvarId) → ((zs.foldl updStep l).params .impure)[x]? = (l.params .impure)[x]?
  | [], _, _, _ => rfl
  | z :: zs, l, x, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [List.foldl_cons, foldl_updStep_params zs _ x hx.2, updStep_params l z x hx.1]

theorem zip_fst_fvarIds
    {ps bs : List (Param .impure)} {x : FVarId} (h : x ∈ (ps.zip bs).map (·.1.fvarId))
    : x ∈ ps.map (·.fvarId) := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨a, List.of_mem_zip hab |>.1, rfl⟩

theorem updLCtx_lets (ps bs : Array (Param .impure)) (l : LCtx)
    : (updLCtx ps bs l).letDecls .impure = l.letDecls .impure :=
  foldl_updStep_lets _ _

theorem updLCtx_funs (ps bs : Array (Param .impure)) (l : LCtx)
    : (updLCtx ps bs l).funDecls .impure = l.funDecls .impure :=
  foldl_updStep_funs _ _

theorem updLCtx_params
    (ps bs : Array (Param .impure)) (l : LCtx) (x : FVarId) (hx : x ∉ ps.toList.map (·.fvarId))
    : ((updLCtx ps bs l).params .impure)[x]? = (l.params .impure)[x]? := by
  unfold updLCtx
  rw [Array.toList_zip]
  exact foldl_updStep_params _ _ x fun h => hx (zip_fst_fvarIds h)

theorem updLCtx_get_list
    : ∀ {ps ms : List (Param .impure)} (l : LCtx),
      AlphaEqv.ListRel Param.BorrowEq ps ms → (ps.map (·.fvarId)).Nodup
        → (∀ p ∈ ps, (l.params .impure)[p.fvarId]? = some p)
        → ∀ m ∈ ms, (((ps.zip ms).foldl updStep l).params .impure)[m.fvarId]? = some m
  | [], [], _, _, _, _, m, hm => by cases hm
  | p :: ps, m :: ms, l, hr, hn, hl, m', hm' => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have he : m = { p with borrow := m.borrow } := hr.1
    have hfv : m.fvarId = p.fvarId := by rw [he]
    have hstep : ((updStep l (p, m)).params .impure)[p.fvarId]? = some m := by
      unfold updStep
      split
      · rename_i hb
        rw [hl p List.mem_cons_self, he, hb]
      · rw [LCtx.params_addParam, Std.HashMap.getElem?_insert_self, ← he]
    rw [List.zip_cons_cons, List.foldl_cons]
    rcases List.mem_cons.1 hm' with rfl | hm'
    · rw [hfv, foldl_updStep_params _ _ _ fun h => hn.1 (zip_fst_fvarIds h), hstep]
    · refine updLCtx_get_list _ hr.2 hn.2 (fun q hq => ?_) m' hm'
      have hq' : q.fvarId ≠ p.fvarId := fun h => hn.1 (h ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
      rw [updStep_params l (p, m) q.fvarId hq', hl q (List.mem_cons_of_mem _ hq)]
  | [], _ :: _, _, hr, _, _, _, _
  | _ :: _, [], _, hr, _, _, _, _ =>
    hr.elim

theorem updLCtx_get
    {ps ms : Array (Param .impure)}
    (l : LCtx)
    (hr : Params.BorrowEq ps ms) (hn : (ps.toList.map (·.fvarId)).Nodup)
    (hl : ∀ p ∈ ps.toList, (l.params .impure)[p.fvarId]? = some p)
    : ∀ m ∈ ms.toList, ((updLCtx ps ms l).params .impure)[m.fvarId]? = some m := by
  unfold updLCtx
  rw [Array.toList_zip]
  exact updLCtx_get_list l hr hn hl

end Pure

/-! ## Frames of the computed local context -/

/--
`l'` agrees with `l` outside of `B`, has the same `let` declarations, and keeps the join points.
-/
structure GoFr (B : List FVarId) (l l' : LCtx) : Prop where
  lets : l'.letDecls .impure = l.letDecls .impure
  mem : ∀ x, x ∈ l.funDecls .impure → x ∈ l'.funDecls .impure
  params : ∀ x, x ∉ B → (l'.params .impure)[x]? = (l.params .impure)[x]?
  funs : ∀ x, x ∉ B → (l'.funDecls .impure)[x]? = (l.funDecls .impure)[x]?

theorem GoFr.refl (l : LCtx) : GoFr [] l l := ⟨rfl, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem GoFr.trans
    {B₁ B₂ B : List FVarId} {l₁ l₂ l₃ : LCtx}
    (h₁ : GoFr B₁ l₁ l₂) (h₂ : GoFr B₂ l₂ l₃) (hB₁ : ∀ x ∈ B₁, x ∈ B) (hB₂ : ∀ x ∈ B₂, x ∈ B)
    : GoFr B l₁ l₃ := ⟨
  h₂.lets.trans h₁.lets,
  fun x h => h₂.mem x (h₁.mem x h),
  fun x hx => (h₂.params x fun h => hx (hB₂ x h)).trans (h₁.params x fun h => hx (hB₁ x h)),
  fun x hx => (h₂.funs x fun h => hx (hB₂ x h)).trans (h₁.funs x fun h => hx (hB₁ x h))
⟩

theorem GoFr.mono {B B' : List FVarId} {l l' : LCtx} (h : GoFr B l l') (hB : ∀ x ∈ B, x ∈ B')
    : GoFr B' l l' :=
  h.trans (GoFr.refl l') hB (by simp)

theorem GoFr.updLCtx (ps bs : Array (Param .impure)) (l : LCtx)
    : GoFr (ps.toList.map (·.fvarId)) l (updLCtx ps bs l) := ⟨
  updLCtx_lets ps bs l,
  fun x h => by rw [updLCtx_funs]; exact h,
  updLCtx_params ps bs l,
  fun x _ => by rw [updLCtx_funs]
⟩

theorem GoFr.addFunDecl (l : LCtx) (d : FunDecl .impure) : GoFr [d.fvarId] l (l.addFunDecl d) := ⟨
  rfl,
  fun x h => by rw [LCtx.funDecls_addFunDecl]; exact Std.HashMap.mem_insert.2 (.inr h),
  fun _ _ => rfl,
  fun x hx => by
    rw [LCtx.funDecls_addFunDecl, Std.HashMap.getElem?_insert]
    simp only [beq_iff_eq]
    split
    · rename_i h; exact absurd (h ▸ List.mem_singleton_self _) hx
    · rfl
⟩

variable {M : Std.HashMap ParamMap.Key (Array (Param .impure))} {dn : Name}

mutual

theorem Code.goLCtx_fr
    : ∀ (c : Code .impure) (l : LCtx), GoFr (Code.binders c) l (Code.goLCtx M dn c l)
  | .jp ⟨j, n, ps, t, b⟩ k, l => by
    simp only [Code.goLCtx]
    have hB
        : ∀ x,
          (x = j ∨ x ∈ ps.toList.map (·.fvarId) ∨ x ∈ Code.binders b ∨ x ∈ Code.binders k)
            → x ∈ Code.binders (.jp ⟨j, n, ps, t, b⟩ k) := fun x h =>
      Code.mem_binders_jp.2 h
    exact (((GoFr.updLCtx ps _ l).trans (Code.goLCtx_fr b _)
          (fun x hx => hB x (.inr (.inl hx)))
          (fun x hx => hB x (.inr (.inr (.inl hx))))).trans
        (GoFr.addFunDecl _ ⟨j, n, updParamsF ps M[ParamMap.Key.jp dn j]!, t, Code.applyF M dn b⟩)
        (fun x hx => hx)
        (fun x hx => hB x (.inl (List.mem_singleton.1 hx)))).trans (Code.goLCtx_fr k _)
      (fun x hx => hx)
      (fun x hx => hB x (.inr (.inr (.inr hx))))
  | .cases ⟨_, _, _, ⟨alts⟩⟩, l => by
    simp only [Code.goLCtx, Code.binders]; exact Alts.goLCtx_fr alts l
  | .letValues _ _ _ k _, l =>
    (Code.goLCtx_fr k l).mono fun x hx => by simp [Code.binders, hx]
  | .let decl k, l =>
    (Code.goLCtx_fr k l).mono fun x hx => by simp [Code.binders, hx]
  | .uset _ _ _ k _, l
  | .sset _ _ _ _ _ k _, l =>
    (Code.goLCtx_fr k l).mono fun x hx => by simpa [Code.binders] using hx
  | .jmp .., l
  | .return .., l
  | .returnValues .., l
  | .unreach .., l
  | .oset .., l
  | .setTag .., l
  | .inc .., l
  | .dec .., l
  | .del .., l
  | .fun .., l =>
    (GoFr.refl l).mono (by simp)

theorem Alts.goLCtx_fr
    : ∀ (alts : List (Alt .impure)) (l : LCtx), GoFr (Alts.binders alts) l (Alts.goLCtx M dn alts l)
  | [], l => GoFr.refl l
  | .ctorAlt _ k _ :: alts, l
  | .default k :: alts, l
  | .alt _ _ k _ :: alts, l => by
    simp only [Alts.goLCtx, Alts.binders]
    exact (Code.goLCtx_fr k l).trans (Alts.goLCtx_fr alts _)
      (fun x hx => List.mem_append_left _ hx)
      (fun x hx => List.mem_append_right _ hx)

end

theorem Code.InLCtx.of_fr
    {B : List FVarId} {l l' : LCtx} (h : GoFr B l l')
    {c : Code .impure} (hB : ∀ x ∈ Code.binders c, x ∉ B) (hl : Code.InLCtx l c)
    : Code.InLCtx l' c :=
  hl.congr c fun x hx => ⟨by rw [h.lets], h.funs x (hB x hx), h.params x (hB x hx)⟩

theorem Alts.InLCtx.of_fr
    {B : List FVarId} {l l' : LCtx} (h : GoFr B l l')
    {alts : List (Alt .impure)} (hB : ∀ x ∈ Alts.binders alts, x ∉ B) (hl : Alts.InLCtx l alts)
    : Alts.InLCtx l' alts :=
  hl.congr alts fun x hx => ⟨by rw [h.lets], h.funs x (hB x hx), h.params x (hB x hx)⟩

mutual

theorem Code.binders_applyF
    : ∀ {c : Code .impure}, JpsInM M dn c → Code.binders (Code.applyF M dn c) = Code.binders c
  | .jp ⟨j, n, ps, t, b⟩ k, hM => by
    obtain ⟨ms, -, hb, he⟩ := hM.applyF_jp
    rw [he]
    simp only [Code.binders, Params.BorrowEq.fvarIds hb, Code.binders_applyF hM.jp.2.1,
      Code.binders_applyF hM.jp.2.2]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hM => by
    simp only [Code.applyF, Code.binders]; exact Alts.binders_applyF hM.alts
  | .letValues _ _ _ k _, hM
  | .let _ k, hM
  | .sset _ _ _ _ _ k _, hM
  | .uset _ _ _ k _, hM => by
    simp only [Code.applyF, Code.binders]
    rw [Code.binders_applyF (c := k) (hM.next fun _ h => by simpa [Code.jps] using h)]
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .oset .., _
  | .setTag .., _
  | .inc .., _
  | .dec .., _
  | .del .., _
  | .fun .., _ => by
    simp only [Code.applyF]

theorem Alts.binders_applyF
    : ∀ {alts : List (Alt .impure)},
      (∀ a ∈ alts, JpsInM M dn a.getCode) → Alts.binders (Alts.applyF M dn alts) = Alts.binders alts
  | [], _ => rfl
  | .ctorAlt _ k _ :: alts, hM
  | .default k :: alts, hM => by
    simp only [Alts.applyF, Alts.binders, Code.binders_applyF (c := k) (hM _ List.mem_cons_self),
      Alts.binders_applyF fun a ha => hM a (List.mem_cons_of_mem _ ha)]
  | .alt _ _ _ h :: _, _ => nomatch h

end

theorem foldl_updStep_typesClosed
    : ∀ (zs : List (Param .impure × Param .impure)) (l : LCtx),
      LCtx.TypesClosed l → (∀ z ∈ zs, z.1.type.hasFVar = false)
        → LCtx.TypesClosed (zs.foldl updStep l)
  | [], _, h, _ => h
  | z :: zs, l, h, hz => by
    rw [List.foldl_cons]
    refine foldl_updStep_typesClosed zs _ ?_ fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')
    unfold updStep
    split
    · exact h
    · exact LCtx.TypesClosed.addParam h (hz z List.mem_cons_self)

theorem updLCtx_typesClosed
    {ps bs : Array (Param .impure)} {l : LCtx}
    (h : LCtx.TypesClosed l) (hp : ∀ p ∈ ps.toList, p.type.hasFVar = false)
    : LCtx.TypesClosed (updLCtx ps bs l) := by
  unfold updLCtx
  rw [Array.toList_zip]
  exact foldl_updStep_typesClosed _ _ h fun z hz => hp z.1 (List.of_mem_zip hz).1

theorem jp_nodup
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    (hn : (Code.binders (.jp ⟨j, n, ps, t, b⟩ k)).Nodup)
    : (ps.toList.map (·.fvarId)).Nodup ∧ (Code.binders b).Nodup ∧ (Code.binders k).Nodup
      ∧ (∀ x ∈ Code.binders b, x ≠ j ∧ x ∉ ps.toList.map (·.fvarId))
      ∧ (∀ x ∈ Code.binders k, x ≠ j ∧ x ∉ ps.toList.map (·.fvarId) ∧ x ∉ Code.binders b)
      ∧ (∀ x ∈ ps.toList.map (·.fvarId), x ≠ j) := by
  simp only [Code.binders] at hn
  rw [List.nodup_append, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨⟨⟨hjP, hP⟩, hB, hPB⟩, hK, hPBK⟩ := hn
  refine ⟨
    hP,
    hB,
    hK,
    fun x hx => ⟨
      fun h => hPB j List.mem_cons_self x hx h.symm,
      fun h => hPB x (List.mem_cons_of_mem _ h) x hx rfl
    ⟩,
    fun x hx => ⟨
      fun h => hPBK j (List.mem_append_left _ List.mem_cons_self) x hx h.symm,
      fun h => hPBK x (List.mem_append_left _ (List.mem_cons_of_mem _ h)) x hx rfl,
      fun h => hPBK x (List.mem_append_right _ h) x hx rfl
    ⟩,
    fun x hx h => hjP (h ▸ hx)
  ⟩

mutual

/--
The computed local context records the output of `apply.go` on hygienic code recorded in the local
context, and keeps the types closed.
-/
theorem Code.goLCtx_ok
    : ∀ (c : Code .impure) (l : LCtx),
      (Code.binders c).Nodup → JpsInM M dn c → Code.TypesClosed c → Code.InLCtx l c
        → LCtx.TypesClosed l
        → Code.InLCtx (Code.goLCtx M dn c l) (Code.applyF M dn c)
          ∧ LCtx.TypesClosed (Code.goLCtx M dn c l)
  | .jp ⟨j, n, ps, t, b⟩ k, l, hn, hM, htc, hl, hlt => by
    obtain ⟨ms, hms, hb, he⟩ := hM.applyF_jp
    obtain ⟨-, hMb, hMk⟩ := hM.jp
    have hg
        : Code.goLCtx M dn (.jp ⟨j, n, ps, t, b⟩ k) l
          = Code.goLCtx M dn k
            ((Code.goLCtx M dn b (updLCtx ps ms l)).addFunDecl
              ⟨j, n, ms, t, Code.applyF M dn b⟩) := by
      simp only [Code.goLCtx, Std.HashMap.getElem!_eq_get!_getElem?, hms, Option.get!_some,
        updParamsF_of_borrowEq hb]
    rw [he, hg]
    obtain ⟨hnps, hnb, hnk, hdb, hdk, hdp⟩ := jp_nodup hn
    simp only [Code.TypesClosed] at htc
    obtain ⟨hlf, hlp, hlb, hlk⟩ := Code.inLCtx_jp.1 hl
    have F1 := GoFr.updLCtx ps ms l
    have hl1b : Code.InLCtx (updLCtx ps ms l) b :=
      Code.InLCtx.of_fr F1 (fun x hx => (hdb x hx).2) hlb
    obtain ⟨ihb, tcb⟩ := Code.goLCtx_ok b _ hnb hMb htc.2.1 hl1b (updLCtx_typesClosed hlt htc.1.2)
    have F2 := Code.goLCtx_fr (M := M) (dn := dn) b (updLCtx ps ms l)
    have F3 :=
      GoFr.addFunDecl (Code.goLCtx M dn b (updLCtx ps ms l)) ⟨j, n, ms, t, Code.applyF M dn b⟩
    have F13 :=
      (F1.trans F2 (B := ps.toList.map (·.fvarId) ++ Code.binders b ++ [j])
          (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
          (fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))).trans F3
        (fun x hx => hx)
        (fun x hx => List.mem_append_right _ hx)
    have hl3k :=
      Code.InLCtx.of_fr F13
        (fun x hx hx' => by
          simp only [List.mem_append, List.mem_singleton] at hx'
          obtain ⟨h1, h2, h3⟩ := hdk x hx
          rcases hx' with (h | h) | h
          · exact h2 h
          · exact h3 h
          · exact h1 h)
        hlk
    have tc3 :=
      LCtx.TypesClosed.addFunDecl tcb (d := ⟨j, n, ms, t, Code.applyF M dn b⟩) fun m hm => by
        obtain ⟨p, hp, hpm⟩ := AlphaEqv.ListRel.exists_of_mem_right hb hm
        rw [hpm.type]
        exact htc.1.2 p hp
    obtain ⟨ihk, tck⟩ := Code.goLCtx_ok k _ hnk hMk htc.2.2 hl3k tc3
    have F4 :=
      Code.goLCtx_fr (M := M) (dn := dn) k
        ((Code.goLCtx M dn b (updLCtx ps ms l)).addFunDecl ⟨j, n, ms, t, Code.applyF M dn b⟩)
    refine ⟨?_, tck⟩
    have hmk : ∀ m ∈ ms.toList, m.fvarId ∈ ps.toList.map (·.fvarId) := fun m hm => by
      rw [← Params.BorrowEq.fvarIds hb]; exact List.mem_map.2 ⟨m, hm, rfl⟩
    refine Code.inLCtx_jp.2 ⟨?_, fun m hm => ⟨?_, ?_⟩, ?_, ihk⟩
    · exact (F4.funs j fun h => (hdk j h).1 rfl).trans Std.HashMap.getElem?_insert_self
    · rw [F4.params _ fun h => (hdk _ h).2.1 (hmk m hm)]
      change ((Code.goLCtx M dn b (updLCtx ps ms l)).params .impure)[m.fvarId]? = _
      rw [F2.params _ fun h => (hdb _ h).2 (hmk m hm)]
      exact updLCtx_get l hb hnps (fun p hp => (hlp p hp).1) m hm
    · rw [F4.lets, F3.lets, F2.lets, F1.lets]
      obtain ⟨p, hp, hpm⟩ := AlphaEqv.ListRel.exists_of_mem_right hb hm
      rw [hpm.fvarId]
      exact (hlp p hp).2
    · refine Code.InLCtx.of_fr
        (F3.trans F4 (B := j :: Code.binders k)
          (fun x hx => List.mem_cons.2 (.inl (List.mem_singleton.1 hx)))
          (fun x hx => List.mem_cons_of_mem _ hx))
        (fun x hx hx' => ?_)
        ihb
      have hx : x ∈ Code.binders b := by
        have := hx
        change x ∈ Code.binders (Code.applyF M dn b) at this
        rwa [Code.binders_applyF hMb] at this
      rcases List.mem_cons.1 hx' with h | h
      · exact (hdb x hx).1 h
      · exact (hdk x h).2.2 hx
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, l, hn, hM, htc, hl, hlt => by
    simp only [Code.goLCtx, Code.applyF, Code.binders, Code.TypesClosed] at hn htc ⊢
    obtain ⟨ih, tc⟩ := Alts.goLCtx_ok alts l hn hM.alts htc.2 hl.2 hlt
    exact ⟨⟨trivial, ih⟩, tc⟩
  | .letValues ps f as k _, l, hn, hM, htc, hl, hlt => by
    simp only [Code.goLCtx, Code.applyF, Code.binders, Code.TypesClosed] at hl hn htc ⊢
    obtain ⟨_, hnk, hdisj⟩ := List.nodup_append.1 hn
    obtain ⟨ih, tc⟩ :=
      Code.goLCtx_ok k l hnk (hM.next fun _ h => by simpa [Code.jps] using h) htc.2 hl.2 hlt
    have Fk := Code.goLCtx_fr (M := M) (dn := dn) k l
    refine ⟨⟨fun p hp => ?_, ih⟩, tc⟩
    have hne : p.fvarId ∉ Code.binders k := fun hk =>
      hdisj p.fvarId (List.mem_map_of_mem hp) p.fvarId hk rfl
    rw [Fk.params _ hne, Fk.lets]
    exact hl.1 p hp
  | .let decl k, l, hn, hM, htc, hl, hlt => by
    simp only [Code.goLCtx, Code.applyF, Code.inLCtx_let, Code.binders, Code.TypesClosed]
      at hl hn htc ⊢
    obtain ⟨ih, tc⟩ :=
      Code.goLCtx_ok k l (List.nodup_cons.1 hn).2 (hM.next fun _ h => by simpa [Code.jps] using h)
        htc.2 hl.2 hlt
    exact ⟨⟨by rw [(Code.goLCtx_fr (M := M) (dn := dn) k l).lets]; exact hl.1, ih⟩, tc⟩
  | .sset x i o y ty k _, l, hn, hM, htc, hl, hlt
  | .uset x i y k _, l, hn, hM, htc, hl, hlt => by
    simp only [Code.goLCtx, Code.applyF, Code.binders] at hn ⊢
    obtain ⟨ih, tc⟩ :=
      Code.goLCtx_ok k l hn (hM.next fun _ h => by simpa [Code.jps] using h) htc.2 hl.2 hlt
    exact ⟨⟨trivial, ih⟩, tc⟩
  | .fun _ _ h, _, _, _, _, _, _ =>
    nomatch h
  | .jmp .., l, _, _, _, _, hlt
  | .return .., l, _, _, _, _, hlt
  | .returnValues .., l, _, _, _, _, hlt
  | .unreach .., l, _, _, _, _, hlt => by
    simp only [Code.goLCtx, Code.applyF]
    exact ⟨trivial, hlt⟩
  | .oset .., l, _, _, _, hl, hlt
  | .setTag .., l, _, _, _, hl, hlt
  | .inc .., l, _, _, _, hl, hlt
  | .dec .., l, _, _, _, hl, hlt
  | .del .., l, _, _, _, hl, hlt => by
    simp only [Code.goLCtx, Code.applyF]
    exact ⟨hl, hlt⟩

theorem Alts.goLCtx_ok
    : ∀ (alts : List (Alt .impure)) (l : LCtx),
      (Alts.binders alts).Nodup → (∀ a ∈ alts, JpsInM M dn a.getCode) → Alts.TypesClosed alts
        → Alts.InLCtx l alts → LCtx.TypesClosed l
        → Alts.InLCtx (Alts.goLCtx M dn alts l) (Alts.applyF M dn alts)
          ∧ LCtx.TypesClosed (Alts.goLCtx M dn alts l)
  | [], l, _, _, _, _, hlt => ⟨trivial, hlt⟩
  | .alt _ _ _ h :: _, _, _, _, _, _, _ => nomatch h
  | .ctorAlt _ k _ :: alts, l, hn, hM, htc, hl, hlt
  | .default k :: alts, l, hn, hM, htc, hl, hlt => by
    simp only [Alts.goLCtx, Alts.applyF, Alts.binders, Alts.TypesClosed] at hn htc ⊢
    obtain ⟨hnk, hna, hd⟩ := List.nodup_append.1 hn
    obtain ⟨ihk, tck⟩ := Code.goLCtx_ok k l hnk (hM _ List.mem_cons_self) htc.1 hl.1 hlt
    have Fk := Code.goLCtx_fr (M := M) (dn := dn) k l
    obtain ⟨iha, tca⟩ :=
      Alts.goLCtx_ok alts _ hna
        (fun a ha => hM a (List.mem_cons_of_mem _ ha))
        htc.2 (Alts.InLCtx.of_fr Fk (fun x hx hx' => hd x hx' x hx rfl) hl.2) tck
    have Fa := Alts.goLCtx_fr (M := M) (dn := dn) alts (Code.goLCtx M dn k l)
    refine ⟨⟨Code.InLCtx.of_fr Fa (fun x hx hx' => ?_) ihk, iha⟩, tca⟩
    rw [Code.binders_applyF (c := k) (hM _ List.mem_cons_self)] at hx
    exact hd x hx x hx' rfl

end

end Lean.Compiler.LCNF.InferBorrowSpec
