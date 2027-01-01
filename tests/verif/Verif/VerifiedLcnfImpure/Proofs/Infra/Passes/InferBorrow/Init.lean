module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Infer
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM

/-!
`mkInitParamMap` computes the initial parameter map of the analysis, a pure function of the
declarations and the environment (`initMap`), which satisfies `PMInv` and records only annotated
borrowed parameters.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem ImpureType

/-! ## The pure computation -/

def annAdd (ps : Array (Param .impure)) (acc : FVarIdHashSet) : FVarIdHashSet :=
  ps.foldl (init := acc) fun acc p => if p.borrow then acc.insert p.fvarId else acc

def annAddRef (ps : Array (Param .impure)) (acc : FVarIdHashSet) : FVarIdHashSet :=
  ps.foldl (init := acc) fun acc p =>
    if p.borrow && p.type.isPossibleRef then acc.insert p.fvarId else acc

def addJp (declName : Name) (decl : FunDecl .impure) (m : ParamMap) : ParamMap := {
  m with
  map := m.map.insert (.jp declName decl.fvarId) (mkInitParamMap.initParams decl.params)
  annotatedBorrows := annAdd decl.params m.annotatedBorrows
}

def addDecl (exported : Bool) (decl : Decl .impure) (m : ParamMap) : ParamMap := {
  m with
  map :=
    m.map.insert (.decl decl.name) (mkInitParamMap.initParamsIfNotExported exported decl.params)
  annotatedBorrows := annAddRef decl.params m.annotatedBorrows
}

def goCodeF (declName : Name) (code : Code .impure) (m : ParamMap) : ParamMap :=
  match code with
  | .jp decl k => goCodeF declName k (goCodeF declName decl.value (addJp declName decl m))
  | .cases cs => cs.alts.foldl (fun m a => goCodeF declName a.getCode m) m
  | .letValues _ _ _ k _ | .let _ k | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => goCodeF declName k m
  | _ => m
termination_by sizeOf code

def declF (env : Environment) (decl : Decl .impure) (m : ParamMap) : ParamMap :=
  match decl.value with
  | .code c => goCodeF decl.name c (addDecl (isExport env decl.name) decl m)
  | .extern .. => m

def initMap (env : Environment) (decls : Array (Decl .impure)) : ParamMap :=
  decls.foldl (fun m d => declF env d m) {}

/-! ## The monadic computation -/

abbrev MAssn := ParamMap → CompilerM.Context → CompilerM.State → Prop

@[spec]
theorem panic_init_spec
    {α : Type} [Inhabited α]
    (m d : String) (l c : Nat) (msg : String)
    {post : α → MAssn} {epost : Exception → Prop}
    : ⦃fun _ _ _ => False⦄ (panicWithPosWithDecl m d l c msg : InitM α) ⦃post; epost⦄ :=
  ⟨fun _ _ _ h => h.elim⟩

theorem InferM.Triple.of_pre'
    {α : Type} {x : InitM α} {P P' : MAssn} {Q : α → MAssn} {E : Exception → Prop}
    (h : ⦃P'⦄ x ⦃Q; E⦄) (hp : ∀ m c s, P m c s → P' m c s)
    : ⦃P⦄ x ⦃Q; E⦄ :=
  ⟨fun m c s h' => h.le_wp m c s (hp m c s h')⟩

theorem array_forM_fold
    {α : Type}
    (R : CompilerM.Assn) (xs : Array α) (f : α → InitM PUnit) (g : α → ParamMap → ParamMap)
    {epost : Exception → Prop}
    (hf : ∀ a ∈ xs, ∀ post : PUnit → MAssn,
      ⦃fun m c s => R c s ∧ post ⟨⟩ (g a m) c s⦄ f a ⦃post; epost⦄)
    (post : PUnit → MAssn)
    : ⦃fun m c s => R c s ∧ post ⟨⟩ (xs.foldl (fun m a => g a m) m) c s⦄
      xs.forM f
      ⦃post; epost⦄ := by
  rcases xs with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  simp only [List.foldl_toArray]
  induction l generalizing post with
  | nil => simp only [List.forM, List.foldl_nil]; vcgen with finish
  | cons a l ih =>
    have hl := ih post (fun b hb => hf b (by simp at hb ⊢; simp [hb]))
    have ha := hf a (by simp) (fun _ m c s => R c s ∧ post ⟨⟩ (l.foldl (fun m a => g a m) m) c s)
    clear ih hf
    simp only [List.forM, List.foldl_cons]
    vcgen with finish

theorem goCode_spec (declName : Name) {epost : Exception → Prop}
    : ∀ code : Code .impure,
      Code.NoRC code
        → ∀ post : PUnit → MAssn,
          ⦃fun m c s => post ⟨⟩ (goCodeF declName code m) c s⦄
          mkInitParamMap.goCode declName code
          ⦃post; epost⦄ := by
  intro code
  induction code using mkInitParamMap.goCode.induct with
  | case1 decl k ihv ihk =>
    intro hrc post
    have hrc' := (Code.noRC_jp _ _).1 hrc
    have hk := ihk hrc'.2 post
    have hv := ihv hrc'.1 (fun _ m c s => post ⟨⟩ (goCodeF declName k m) c s)
    clear ihv ihk
    rw [mkInitParamMap.goCode]
    vcgen
    rename_i h
    rw [goCodeF] at h
    exact h
  | case2 cs ih =>
    intro hrc post
    have hf :=
      array_forM_fold (epost := epost)
        (fun _ _ => True)
        cs.alts (·.forCodeM (mkInitParamMap.goCode declName))
        (fun a m => goCodeF declName a.getCode m)
        (fun a ha post => by
          rw [Alt.forCodeM_wf_preprocess]
          exact InferM.Triple.of_pre' (ih a ha ((Code.noRC_cases cs).1 hrc a ha) post)
            fun _ _ _ h => h.2)
        post
    rw [mkInitParamMap.goCode]
    refine ⟨fun m c s h => hf.le_wp m c s ⟨trivial, ?_⟩⟩
    rw [goCodeF] at h
    exact h
  | case3 | case4 | case5 | case6 =>
    rename_i k _ ih
    intro hrc post
    have hk := ih hrc.2 post
    clear ih
    rw [mkInitParamMap.goCode]
    vcgen
    rename_i h
    rw [goCodeF] at h
    exact h
  | case7 | case8 | case9 | case10 =>
    intro _ post
    rw [mkInitParamMap.goCode]
    vcgen
    rename_i h
    unfold goCodeF at h
    exact h
  | case11 | case12 | case13 | case14 | case15 => intro h; exact nomatch h.root

@[spec]
theorem getEnv_init_spec {post : Environment → MAssn} {epost : Exception → Prop}
    : ⦃fun m c s => post s.env m c s⦄ (getEnv : InitM Environment) ⦃post; epost⦄ := by
  vcgen [getEnv] with finish

theorem initGo_spec
    (decls : Array (Decl .impure)) (hrc : ∀ d ∈ decls, Decl.NoRC d)
    (env : Environment) (post : PUnit → MAssn)
    {epost : Exception → Prop}
    : ⦃fun m c s => s.env = env ∧ post ⟨⟩ (decls.foldl (fun m d => declF env d m) m) c s⦄
      mkInitParamMap.go decls
      ⦃post; epost⦄ := by
  unfold mkInitParamMap.go
  refine array_forM_fold
    (fun _ s => s.env = env)
    decls _
    (fun d m => declF env d m)
    (fun d hd post => ?_)
    post
  split
  · rename_i c hc
    have hrc' : Code.NoRC c := (hrc d hd).code hc
    have := goCode_spec (epost := epost) d.name c hrc' post
    vcgen
    rename_i h1 h2
    unfold declF at h2
    rw [hc] at h2
    simp only at h2
    have he : exported = isExport env d.name := by simp only [exported, h1]
    rw [he]
    exact h2
  · rename_i hc
    vcgen
    rename_i h
    unfold declF at h
    rw [hc] at h
    exact h

theorem mkInitParamMap_spec
    (decls : Array (Decl .impure)) (hrc : ∀ d ∈ decls, Decl.NoRC d)
    (post : ParamMap → CompilerM.Assn)
    {epost : Exception → Prop}
    : ⦃fun c s => post (initMap s.env decls) c s⦄ mkInitParamMap decls ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]
  intro c s h
  have hrun :=
    StateTCompilerM.run_triple (mkInitParamMap.go decls) {}
      (initGo_spec decls hrc s.env (fun _ m c s => post m c s) (epost := epost))
  have hrun'
      : ⦃fun c' s' => s'.env = s.env ∧ post ((decls.foldl (fun m d => declF s.env d m) {})) c' s'⦄
        (mkInitParamMap.go decls {} : CompilerM (PUnit × ParamMap))
        ⦃fun p c s => post p.2 c s; epost⦄ :=
    hrun
  clear hrun
  have : ⦃fun c' s' => s'.env = s.env ∧ post (initMap s.env decls) c' s'⦄
      mkInitParamMap decls
      ⦃post; epost⦄ := by
    unfold mkInitParamMap
    vcgen
    all_goals assumption
  exact CompilerM.triple_iff.1 this c s ⟨rfl, h⟩

/-! ## Properties of the initial parameter map -/

section

variable (decls : Array (Decl .impure))

def ValInv (m : ParamMap) : Prop :=
  ∀ k ps, m.map[k]? = some ps → ∃ qs, (k, qs) ∈ Src decls ∧ Params.BorrowEq qs ps

def AnnInv (m : ParamMap) : Prop :=
  ∀ x, m.annotatedBorrows.contains x = true → BorrowAnnotated decls x

variable {decls}

theorem annAdd_contains
    (ps : Array (Param .impure)) (acc : FVarIdHashSet) (x : FVarId)
    (h : (annAdd ps acc).contains x = true)
    : acc.contains x = true ∨ ∃ p ∈ ps, p.borrow = true ∧ p.fvarId = x := by
  unfold annAdd at h
  rw [← Array.foldl_toList] at h
  rcases ps with ⟨l⟩
  simp only at h ⊢
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons p l ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with h | ⟨q, hq, hb, hx⟩ <;> grind

theorem annAddRef_contains
    (ps : Array (Param .impure)) (acc : FVarIdHashSet) (x : FVarId)
    (h : (annAddRef ps acc).contains x = true)
    : acc.contains x = true ∨ ∃ p ∈ ps, p.borrow = true ∧ p.fvarId = x := by
  unfold annAddRef at h
  rw [← Array.foldl_toList] at h
  rcases ps with ⟨l⟩
  simp only at h ⊢
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons p l ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with h | ⟨q, hq, hb, hx⟩ <;> grind

theorem borrowEq_map_borrow (ps : Array (Param .impure)) (f : Param .impure → Bool)
    : Params.BorrowEq ps (ps.map fun p => { p with borrow := f p }) := by
  rcases ps with ⟨l⟩
  simp only [Params.BorrowEq, List.map_toArray]
  induction l with
  | nil => trivial
  | cons p l ih => exact ⟨by cases p; rfl, ih⟩

theorem borrowEq_initParams (ps : Array (Param .impure))
    : Params.BorrowEq ps (mkInitParamMap.initParams ps) :=
  borrowEq_map_borrow ps _

theorem borrowEq_initParamsIfNotExported (b : Bool) (ps : Array (Param .impure))
    : Params.BorrowEq ps (mkInitParamMap.initParamsIfNotExported b ps) := by
  unfold mkInitParamMap.initParamsIfNotExported
  split
  · exact borrowEq_map_borrow ps _
  · exact borrowEq_initParams ps

theorem ValInv.insert
    {m : ParamMap} (h : ValInv decls m)
    {k : ParamMap.Key} {qs ps : Array (Param .impure)}
    (hq : (k, qs) ∈ Src decls) (hb : Params.BorrowEq qs ps)
    : ∀ k' ps',
      (m.map.insert k ps)[k']? = some ps'
        → ∃ qs, (k', qs) ∈ Src decls ∧ Params.BorrowEq qs ps' := by
  intro k' ps' hk'
  rw [Std.HashMap.getElem?_insert] at hk'
  by_cases he : k = k'
  · grind
  · simp only [beq_false_of_ne he] at hk'
    exact h k' ps' (by simpa using hk')

/-- The facts about `goCodeF` on a subterm `code` of the body `c` of `d`. -/
theorem goCodeF_inv {d : Decl .impure} {c : Code .impure} (hd : d ∈ decls) (hc : d.value = .code c)
    : ∀ code m,
      Code.NoRC code → (∀ jp ∈ Code.jps code, jp ∈ Code.jps c)
        → (ValInv decls m → ValInv decls (goCodeF d.name code m))
          ∧ (AnnInv decls m → AnnInv decls (goCodeF d.name code m))
          ∧ (∀ k, k ∈ m.map → k ∈ (goCodeF d.name code m).map)
          ∧ (∀ jp ∈ Code.jps code, ParamMap.Key.jp d.name jp.1 ∈ (goCodeF d.name code m).map) := by
  intro code m
  induction code, m using goCodeF.induct d.name with
  | case1 m decl k ihv ihk =>
    intro hrc hjps
    have hrc' := (Code.noRC_jp _ _).1 hrc
    rcases decl with ⟨j, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv ihk hrc' ⊢
    have hjb : ∀ jp ∈ Code.jps b, jp ∈ Code.jps c := fun jp h => hjps jp (by simp [Code.jps, h])
    have hjk : ∀ jp ∈ Code.jps k, jp ∈ Code.jps c := fun jp h => hjps jp (by simp [Code.jps, h])
    have hjp : (j, ps) ∈ Code.jps c := hjps _ (by simp [Code.jps])
    obtain ⟨v1, a1, m1, k1⟩ := ihv hrc'.1 hjb
    obtain ⟨v2, a2, m2, k2⟩ := ihk hrc'.2 hjk
    rw [goCodeF]
    simp only [FunDecl.value]
    refine ⟨fun hv => v2 (v1 ?_), fun ha => a2 (a1 ?_), fun k' hk' => m2 _ (m1 _ ?_), ?_⟩
    · exact ValInv.insert hv ((mem_Src decls).2 ⟨d, hd, c, hc, Or.inr ⟨j, rfl, hjp⟩⟩)
        (borrowEq_initParams ps)
    · intro x hx
      rcases annAdd_contains ps _ x hx with hx | ⟨p, hp, hb, rfl⟩
      · exact ha x hx
      · exact
          ⟨d, hd, c, hc, p, List.mem_append_right _ (Code.jpParams_of_jps c _ hjp p hp), hb, rfl⟩
    · simp only [addJp, FunDecl.fvarId]
      rw [Std.HashMap.mem_insert]
      exact Or.inr hk'
    · intro jp hjp'
      simp only [Code.jps, List.mem_cons, List.mem_append] at hjp'
      rcases hjp' with rfl | h | h
      · refine m2 _ (m1 _ ?_)
        simp only [addJp, FunDecl.fvarId]
        rw [Std.HashMap.mem_insert]
        exact Or.inl BEq.rfl
      · exact m2 _ (k1 jp h)
      · exact k2 jp h
  | case2 m cs ih =>
    intro hrc hjps
    rw [goCodeF]
    have hgen
        : ∀ (l : List (Alt .impure)),
          (∀ a ∈ l, a ∈ cs.alts)
            → ∀ m,
              (ValInv decls m → ValInv decls (l.foldl (fun m a => goCodeF d.name a.getCode m) m))
                ∧ (AnnInv decls m
                  → AnnInv decls (l.foldl (fun m a => goCodeF d.name a.getCode m) m))
                ∧ (∀ k, k ∈ m.map → k ∈ (l.foldl (fun m a => goCodeF d.name a.getCode m) m).map)
                ∧ (∀ a ∈ l, ∀ jp ∈ Code.jps a.getCode,
                  ParamMap.Key.jp d.name jp.1
                    ∈ (l.foldl (fun m a => goCodeF d.name a.getCode m) m).map) := by
      intro l hl
      induction l with
      | nil => intro m; simp
      | cons a l ihl =>
        intro m
        have ha := hl a (by simp)
        obtain ⟨v1, a1, m1, k1⟩ :=
          ih m a ha ((Code.noRC_cases cs).1 hrc a ha) fun jp h =>
            hjps jp ((Code.jps_cases cs jp).2 ⟨a, ha, h⟩)
        obtain ⟨v2, a2, m2, k2⟩ :=
          ihl (fun b hb => hl b (by simp [hb])) (goCodeF d.name a.getCode m)
        simp only [List.foldl_cons]
        refine ⟨fun h => v2 (v1 h), fun h => a2 (a1 h), fun k h => m2 _ (m1 _ h), ?_⟩
        intro b hb jp hjp
        rcases List.mem_cons.1 hb with rfl | hb
        · exact m2 _ (k1 jp hjp)
        · exact k2 b hb jp hjp
    obtain ⟨v, a, mo, ks⟩ := hgen cs.alts.toList (fun a h => Array.mem_toList_iff.1 h) m
    rw [← Array.foldl_toList]
    refine ⟨v, a, mo, fun jp hjp => ?_⟩
    obtain ⟨b, hb, hjp⟩ := (Code.jps_cases cs jp).1 hjp
    exact ks b (Array.mem_toList_iff.2 hb) jp hjp
  | case3 m _ _ _ k _ ih | case4 m decl k ih | case5 m _ _ _ k _ ih | case6 m _ _ _ _ _ k _ ih =>
    intro hrc hjps
    rw [goCodeF]
    exact ih hrc.2 fun jp h => hjps jp (by simpa [Code.jps] using h)
  | case7 code m h1 h2 h3 h4 h5 h6 =>
    intro hrc hjps
    unfold goCodeF
    split
    · exact absurd rfl (h1 _ _)
    · exact absurd rfl (h2 _)
    · exact absurd rfl (h3 _ _ _ _ _)
    · exact absurd rfl (h4 _ _)
    · exact absurd rfl (h5 _ _ _ _ _)
    · exact absurd rfl (h6 _ _ _ _ _ _ _)
    · refine ⟨id, id, fun _ h => h, fun jp hjp => ?_⟩
      cases code <;> first
        | exact absurd rfl (h1 _ _)
        | exact absurd rfl (h2 _)
        | exact absurd rfl (h3 _ _ _ _ _)
        | exact absurd rfl (h4 _ _)
        | exact absurd rfl (h5 _ _ _ _ _)
        | exact absurd rfl (h6 _ _ _ _ _ _ _)
        | simp_all [Code.jps, Head.NoRC]

theorem declF_inv
    {d : Decl .impure} (hd : d ∈ decls) (hrc : Decl.NoRC d) (env : Environment) (m : ParamMap)
    : (ValInv decls m → ValInv decls (declF env d m))
      ∧ (AnnInv decls m → AnnInv decls (declF env d m)) ∧ (∀ k, k ∈ m.map → k ∈ (declF env d m).map)
      ∧ (∀ kq ∈ Decl.src d, kq.1 ∈ (declF env d m).map) := by
  unfold declF
  split
  · rename_i c hc
    have hrc' : Code.NoRC c := hrc.code hc
    obtain ⟨v, a, mo, ks⟩ :=
      goCodeF_inv hd hc c (addDecl (isExport env d.name) d m) hrc' (fun _ h => h)
    refine ⟨fun hv => v ?_, fun ha => a ?_, fun k hk => mo _ ?_, fun kq hkq => ?_⟩
    · exact ValInv.insert hv ((mem_Src decls).2 ⟨d, hd, c, hc, Or.inl ⟨rfl, rfl⟩⟩)
        (borrowEq_initParamsIfNotExported _ _)
    · intro x hx
      rcases annAddRef_contains d.params _ x hx with hx | ⟨p, hp, hb, rfl⟩
      · exact ha x hx
      · exact ⟨d, hd, c, hc, p, List.mem_append_left _ (Array.mem_toList_iff.2 hp), hb, rfl⟩
    · simp only [addDecl]; rw [Std.HashMap.mem_insert]; exact Or.inr hk
    · unfold Decl.src at hkq
      rw [hc] at hkq
      simp only [List.mem_cons, List.mem_map] at hkq
      rcases hkq with rfl | ⟨jp, hjp, rfl⟩
      · simp_all [addDecl, Std.HashMap.mem_insert, Or.inl]
      · exact ks jp hjp
  · grind [Decl.src]

theorem initMap_inv (hrc : ∀ d ∈ decls, Decl.NoRC d) (env : Environment)
    : PMInv decls (initMap env decls).map ∧ AnnInv decls (initMap env decls) := by
  have hgen
      : ∀ l : List (Decl .impure),
        (∀ d ∈ l, d ∈ decls)
          → ∀ m,
            (ValInv decls m → ValInv decls (l.foldl (fun m d => declF env d m) m))
              ∧ (AnnInv decls m → AnnInv decls (l.foldl (fun m d => declF env d m) m))
              ∧ (∀ k, k ∈ m.map → k ∈ (l.foldl (fun m d => declF env d m) m).map)
              ∧ (∀ d ∈ l, ∀ kq ∈ Decl.src d,
                kq.1 ∈ (l.foldl (fun m d => declF env d m) m).map) := by
    intro l hl
    induction l with
    | nil => intro m; simp
    | cons d l ih =>
      intro m
      have hd := hl d (by simp)
      obtain ⟨v1, a1, m1, k1⟩ := declF_inv hd (hrc d hd) env m
      obtain ⟨v2, a2, m2, k2⟩ := ih (fun b hb => hl b (by simp [hb])) (declF env d m)
      simp only [List.foldl_cons]
      refine ⟨fun h => v2 (v1 h), fun h => a2 (a1 h), fun k h => m2 _ (m1 _ h), ?_⟩
      intro b hb kq hkq
      rcases List.mem_cons.1 hb with rfl | hb
      · exact m2 _ (k1 kq hkq)
      · exact k2 b hb kq hkq
  obtain ⟨v, a, -, ks⟩ := hgen decls.toList (fun d h => Array.mem_toList_iff.1 h) {}
  unfold initMap
  rw [← Array.foldl_toList]
  refine ⟨⟨v fun k ps h => ?_, fun k qs hq => ?_⟩, a fun x h => ?_⟩
  · simp at h
  · obtain ⟨d, hd, hkq⟩ := List.mem_flatMap.1 hq
    exact ks d hd (k, qs) hkq
  · grind

end

/-! ## The analysis -/

theorem InferM.run_triple
    {α : Type} (x : InferM α)
    (ctx : Ctx) (st₀ : State)
    {P : IAssn} {Q : α → IAssn} {E : Exception → Prop} (h : ⦃P⦄ x ⦃Q; E⦄)
    : ⦃P ctx st₀⦄ (ReaderT.run x ctx st₀ : CompilerM (α × State)) ⦃fun p => Q p.1 ctx p.2; E⦄ := by
  rw [CompilerM.triple_iff]
  intro c s hP
  have := InferM.triple_iff.1 h ctx st₀ c s hP
  simp only [ReaderT.run]
  revert this
  rcases x ctx st₀ c s with e | ⟨⟨a, st'⟩, s'⟩ <;> exact id

end Lean.Compiler.LCNF.InferBorrowSpec
