module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Vals
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The invariant of the simulation, and the frame before and after a `let`: the context without the
new variable, and binding it.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- The state invariant of the simulation of a function that started in `σ₀` with arguments `R`. -/
structure SimInv
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ : Heap.State) (R : List Heap.Val) (E : List Addr) (σ : Heap.State) (Γ : RcCtx)
    (ρp : Impure.ValEnv) (ρh : Heap.ValEnv)
    : Prop where
  frame : FrameOk S σ (Footprint σ₀ R) Γ ρp ρh E
  foot : FootOk σ₀ σ R
  glob : GlobalsOk σ S consts G Init
  pres : Preserve σ₀ σ E

/-- The references that a variable with information `i` and value `v` holds. -/
def infoHandles (i : VarInfo) (v : Heap.Val) : List Addr :=
  match i.mode, v with
  | .obj n _ _, .ptr a => List.replicate n a
  | .token, .ptr a => [a]
  | _, _ => []

theorem varHandles_set_same (Γ : RcCtx) (ρh : Heap.ValEnv) (x : FVarId) (i : VarInfo) (v : Heap.Val)
    : varHandles (Γ.set x (some i)) (ρh.set x v) x = infoHandles i v := by
  rcases i with ⟨m, ty, c⟩
  simp only [varHandles, RcCtx.set_same, Heap.ValEnv.set_same, infoHandles]
  cases m <;> cases v <;> rfl

theorem varHandles_of_eq
    {Γ : RcCtx} {ρh : Heap.ValEnv} {x : FVarId} {i : VarInfo} {v : Heap.Val}
    (hx : Γ x = some i) (hv : ρh x = some v)
    : varHandles Γ ρh x = infoHandles i v := by
  rcases i with ⟨m, ty, c⟩
  simp only [varHandles, hx, hv, infoHandles]
  cases m <;> cases v <;> rfl

theorem RcCtx.bind_eq (Γ : RcCtx) (x : FVarId) (ty : Expr) (mode : Mode) (c : Option CtorInfo)
    : Γ.bind x ty mode c
      = Γ.set x (some { mode := if ty.isPossibleRef then mode else .nonref, ty, ctor? := c }) :=
  rfl

section

variable
  {σ : Heap.State} {Fp : Addr → Prop} {Γ Γ₁ Γ'' : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr} {x : FVarId} {ib : VarInfo}

/-- The frame before a `let`, in the context after it without the new variable. -/
theorem let_prep
    (hF : FrameOk S σ Fp Γ ρp ρh E) (hxΓ : Γ x = none) (hW : Weak Γ Γ₁)
    (hd : (Γ₁.set x (some ib)).DropsTo Γ'') (hwf : Γ''.WF)
    : Weak Γ (Γ''.set x none) ∧ FrameOk S σ Fp (Γ''.set x none) ρp ρh E
      ∧ ∀ xs, x ∉ xs → frameHandles (Γ''.set x none) ρh xs = frameHandles Γ₁ ρh xs := by
  have hW₂ : Weak Γ (Γ''.set x none) := by
    intro y j hy
    have hyx : y ≠ x := by rintro rfl; simp at hy
    rw [RcCtx.set_ne _ _ hyx] at hy
    have h := hd y
    rw [RcCtx.set_ne _ _ hyx, hy] at h
    cases h₁ : Γ₁ y with
    | none => rw [h₁] at h; exact h.elim
    | some i₁ =>
      have hle := hd.infoLe (x := y) (by rw [RcCtx.set_ne _ _ hyx, h₁]) hy
      obtain ⟨i, hi, hle'⟩ := hW y i₁ h₁
      exact ⟨i, hi, hle'.trans hle⟩
  have hwf₂ : (Γ''.set x none).PtrWF ρh := by
    intro y j n e ps a hy hm ha p hp
    have hyx : y ≠ x := by rintro rfl; simp at hy
    rw [RcCtx.set_ne _ _ hyx] at hy
    obtain ⟨k, hk, hkl, hki⟩ := hwf y j n e ps hy hm p hp
    obtain ⟨i, hi, -, -, hle⟩ := hW₂ y j (by rwa [RcCtx.set_ne _ _ hyx])
    have hpx : p ≠ x := by
      rcases i with ⟨mi, ty, c⟩
      rw [hm] at hle
      cases mi <;> simp only at hle <;> try exact hle.elim
      case nonref => exact absurd ha (hF.nonref_noptr hi rfl a)
      rename_i n₀ e₀ b₀
      obtain ⟨-, -, hb, -⟩ := hle
      rcases hb with hb | hb
      · subst hb
        obtain ⟨k', hk', -⟩ := hF.wf y _ n₀ e₀ ps a hi rfl ha p hp
        rintro rfl
        rw [hxΓ] at hk'
        cases hk'
      · cases hb
    exact ⟨k, by rwa [RcCtx.set_ne _ _ hpx], hkl, hki⟩
  refine ⟨hW₂, hF.weakP hW₂ hwf₂, fun xs hxs => ?_⟩
  rw [frameHandles_congr (Γ' := Γ'') (ρh' := ρh) fun y hy => by
      simp only [varHandles, RcCtx.set_ne _ _ (fun h : y = x => hxs (h ▸ hy))],
    ← hd.frameHandles_eq ρh xs fun y hy i hi hn hpr => by
      rw [RcCtx.set_ne _ _ (fun h : y = x => hxs (h ▸ hy))] at hi
      exact hF.nonref_noptr' hW hi hn]
  exact frameHandles_congr fun y hy => by
    simp only [varHandles, RcCtx.set_ne _ _ (fun h : y = x => hxs (h ▸ hy))]

theorem let_sub
    (hd : (Γ₁.set x (some ib)).DropsTo Γ'') {z : FVarId} (hz : ((Γ''.set x none) z).isSome)
    : z ≠ x ∧ (Γ₁ z).isSome := by
  have hzx : z ≠ x := by rintro rfl; simp at hz
  rw [RcCtx.set_ne _ _ hzx] at hz
  refine ⟨hzx, ?_⟩
  have h := hd z
  rw [RcCtx.set_ne _ _ hzx] at h
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hz
  rw [hj] at h
  cases h₁ : Γ₁ z with
  | none => rw [h₁] at h; exact h.elim
  | some _ => rfl

/-- Bind the new variable of a `let` in the context after it. -/
theorem let_finish
    {pv : Impure.Val} {hv : Heap.Val} {xs : List FVarId}
    (hF₂ : FrameOk S σ Fp (Γ''.set x none) ρp ρh E) (hc : Covers (Γ''.set x none) xs) (hxs : x ∉ xs)
    (hd : (Γ₁.set x (some ib)).DropsTo Γ'') (hwf : Γ''.WF)
    (hok : HeapOk S σ (E ++ frameHandles (Γ''.set x none) ρh xs ++ infoHandles ib hv))
    (hvar : VarOk σ Fp (ρp.set x pv) (ρh.set x hv) E x ib)
    (hback : ∀ n e ps, ib.mode = .obj n e (some ps) → ∀ p ∈ ps, p ≠ x)
    (hna₁ : ib.IsExcl ∨ ib.mode = .token
      → ∀ a,
        hv = .ptr a
          → ∀ y j, (Γ''.set x none) y = some j → ¬ IsIgnoredTy j.ty → ρh y ≠ some (.ptr a))
    (hna₂ : ¬ IsIgnoredTy ib.ty
      → ∀ a,
        hv = .ptr a
          → ∀ y j,
            (Γ''.set x none) y = some j → (j.IsExcl ∨ j.mode = .token) → ρh y ≠ some (.ptr a))
    : FrameOk S σ Fp Γ'' (ρp.set x pv) (ρh.set x hv) E := by
  cases hx'' : Γ'' x with
  | none =>
    have : Γ''.set x none = Γ'' :=
      funext fun y => by
        by_cases hyx : y = x
        · subst hyx; simp [hx'']
        · exact RcCtx.set_ne _ _ hyx
    rw [← this]
    exact hF₂.unbound (by simp)
  | some i'' =>
    have heq : (Γ''.set x none).set x (some i'') = Γ'' :=
      funext fun y => by
        by_cases hyx : y = x
        · subst hyx; simp [hx'']
        · simp [RcCtx.set_ne _ _ hyx]
    have hle : InfoLe ib i'' := hd.infoLe (x := x) (by simp) hx''
    have hh : infoHandles ib hv = infoHandles i'' hv := by
      have :=
        hd.varHandles_eq (ρh.set x hv) x fun i hi hn hpr => by
          simp only [RcCtx.set_same, Option.some.injEq] at hi
          subst hi
          exact hvar.nonref_noptr hn
      rwa [varHandles_set_same, varHandles_of_eq hx'' (Heap.ValEnv.set_same _ _ _)] at this
    obtain ⟨hty, hc', hm⟩ := hle
    suffices FrameOk S σ Fp ((Γ''.set x none).set x (some i'')) (ρp.set x pv) (ρh.set x hv) E by
      rwa [heq] at this
    refine hF₂.bind hc hxs ?_ (hvar.infoLe ⟨hty, hc', hm⟩) (by rw [heq]; exact hwf.ptrWF _) ?_ ?_ ?_
    · rw [varHandles_set_same, ← hh]; exact hok
    · intro n e ps a hmi ha p hp
      have hnp := hvar.nonref_noptr (a := a)
      rcases ib with ⟨mb, tyb, cb⟩
      rw [hmi] at hm
      cases mb <;> simp only at hm <;> try exact hm.elim
      case nonref => exact absurd (by rw [ha]; simp) (hnp rfl)
      rename_i n₀ e₀ b₀
      obtain ⟨-, -, hb, -⟩ := hm
      rcases hb with hb | hb
      · subst hb
        have hpx := hback n₀ e₀ ps rfl p hp
        obtain ⟨k, hk, -⟩ := hwf x i'' n e ps hx'' hmi p hp
        simp [RcCtx.set_ne _ _ hpx, hk]
      · cases hb
    · grind [VarInfo.IsExcl]
    · intro hig; exact hna₂ (hty ▸ hig)

end

theorem FrameOk.allocated
    {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E : List Addr} (hF : FrameOk S σ Fp Γ ρp ρh E)
    {y : FVarId} {j : VarInfo} {b : Addr} (hy : Γ y = some j) (hb : ρh y = some (.ptr b))
    : (σ.heap b).isSome := by
  by_cases ht : j.mode = .token
  · obtain ⟨c, hv, -, hh, -, hu⟩ := (VarOk_token ht).1 (hF.vars y j hy)
    rw [hb] at hh
    cases hh
    obtain ⟨⟨d, hd⟩, -⟩ := hu b rfl
    simp [hd]
  by_cases hn : j.mode = .nonref
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hF.vars y j hy)
    have := hf.mode
    rw [hn] at this
    rw [hf.hh] at hb
    cases hb
    exact absurd rfl (this b)
  obtain ⟨xs, hc, -⟩ := hF.covers
  exact (hF.prot hc hy hn hb).isSome

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ₁ Γ'' : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv} {x : FVarId} {ib : VarInfo} {pv : Impure.Val} {hv : Heap.Val}

/-- The conditions on aliasing of a new variable, relative to the context before the `let`. -/
structure NewAlias (Γ : RcCtx) (ρh : Heap.ValEnv) (ib : VarInfo) (hv : Heap.Val) : Prop where
  excl
    : ib.IsExcl ∨ ib.mode = .token
      → ∀ a, hv = .ptr a → ∀ y j, Γ y = some j → ¬ IsIgnoredTy j.ty → ρh y ≠ some (.ptr a)
  other
    : ¬ IsIgnoredTy ib.ty
      → ∀ a, hv = .ptr a → ∀ y j, Γ y = some j → (j.IsExcl ∨ j.mode = .token) → ρh y ≠ some (.ptr a)

theorem NewAlias.weak {Γ Γ' : RcCtx} (h : NewAlias Γ ρh ib hv) (hW : Weak Γ Γ')
    : NewAlias Γ' ρh ib hv := by
  refine ⟨fun hex a ha y j hy hig => ?_, fun hig a ha y j hy hex => ?_⟩
  · obtain ⟨i, hi, hty, -⟩ := hW y j hy
    exact h.excl hex a ha y i hi (hty ▸ hig)
  · obtain ⟨i, hi, -, -, hle⟩ := hW y j hy
    refine h.other hig a ha y i hi ?_
    rcases i with ⟨m, ty, c⟩
    rcases j with ⟨m', ty', c'⟩
    simp only [VarInfo.IsExcl] at hex hle ⊢
    rcases hex with ⟨n, b, rfl⟩ | rfl <;> cases m <;> simp_all

theorem NewAlias.fresh
    (hF : FrameOk S σ (Footprint σ₀ R) Γ ρp ρh E) {a : Addr} (ha : σ.heap a = none)
    : NewAlias Γ ρh ib (.ptr a) := by
  refine ⟨fun _ a' ha' y j hy _ hy' => ?_, fun _ a' ha' y j hy _ hy' => ?_⟩
  · cases ha'; have := hF.allocated hy hy'; simp [ha] at this
  · cases ha'; have := hF.allocated hy hy'; simp [ha] at this

/-- A `let` that does not change the heap. -/
theorem let_pure
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hW : Weak Γ Γ₁)
    (hfh : ∀ xs, frameHandles Γ₁ ρh xs = frameHandles Γ ρh xs)
    (hd : (Γ₁.set x (some ib)).DropsTo Γ'') (hwf : Γ''.WF)
    (hvar : VarOk σ (Footprint σ₀ R) (ρp.set x pv) (ρh.set x hv) E x ib)
    (hH : ∀ a ∈ infoHandles ib hv, σ.Persistent a)
    (hback : ∀ n e ps, ib.mode = .obj n e (some ps) → ∀ p ∈ ps, p ≠ x) (hna : NewAlias Γ ρh ib hv)
    : SimInv S consts G Init σ₀ R E σ Γ'' (ρp.set x pv) (ρh.set x hv) := by
  obtain ⟨xs, hc, hdom⟩ := hinv.frame.covers
  have hxs : x ∉ xs := fun h => by have := (hdom x).2 h; simp [hxΓ] at this
  obtain ⟨hW₂, hF₂, hfh₂⟩ := let_prep hinv.frame hxΓ hW hd hwf
  have hok : HeapOk S σ (E ++ frameHandles (Γ''.set x none) ρh xs ++ infoHandles ib hv) := by
    rw [hfh₂ xs hxs, hfh]
    exact (hinv.frame.heap_of_covers hc).add_persistents hH
  have hna₂ := hna.weak hW₂
  exact ⟨
    let_finish hF₂ (hW₂.covers hc) hxs hd hwf hok hvar hback hna₂.excl hna₂.other,
    hinv.foot,
    hinv.glob,
    hinv.pres
  ⟩

/--
A `let` that allocates an object `d` at the fresh address `a`, whose children's references
come from the consumed references.
-/
theorem let_alloc
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hW : Weak Γ Γ₁)
    {d : Heap.ObjData} {a : Addr} (ha : σ.heap a = none)
    (hok : ∀ xs,
      Covers Γ xs → x ∉ xs
        → HeapOk S σ (E ++ frameHandles Γ₁ ρh xs ++ d.children.flatMap Heap.Val.addrs))
    (hobj : ∀ v ∈ d.children, v.isObj) (hcl : d.CloOk S)
    (hch : ∀ b, Heap.Val.ptr b ∈ d.children → Footprint σ₀ R b ∨ σ.Persistent b)
    (hd : (Γ₁.set x (some ib)).DropsTo Γ'') (hwf : Γ''.WF)
    (hvar : VarOk (σ.set a ⟨1, d⟩) (Footprint σ₀ R) (ρp.set x pv) (ρh.set x (.ptr a)) E x ib)
    (hH : infoHandles ib (.ptr a) = [] ∨ infoHandles ib (.ptr a) = [a])
    (hback : ∀ n e ps, ib.mode = .obj n e (some ps) → ∀ p ∈ ps, p ≠ x)
    : SimInv S consts G Init σ₀ R E (σ.set a ⟨1, d⟩) Γ'' (ρp.set x pv) (ρh.set x (.ptr a)) := by
  obtain ⟨xs, hc, hdom⟩ := hinv.frame.covers
  have hxs : x ∉ xs := fun h => by have := (hdom x).2 h; simp [hxΓ] at this
  obtain ⟨hW₂, hF₂, hfh₂⟩ := let_prep hinv.frame hxΓ hW hd hwf
  have hc₂ := hW₂.covers hc
  have hok₁ : HeapOk S (σ.set a ⟨1, d⟩) (E ++ frameHandles (Γ''.set x none) ρh xs ++ [a]) := by
    rw [hfh₂ xs hxs]; exact HeapOk.alloc (hok xs hc hxs) hobj ha hcl
  have hpres : Preserve σ (σ.set a ⟨1, d⟩) (E ++ frameHandles (Γ''.set x none) ρh xs) :=
    Preserve.alloc ha
  have hF₂' :=
    hF₂.step hc₂ hok₁.of_append hpres fun y i b d' _ _ _ hb => by
      have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb
      simp [hba, hb]
  have hok₀ : HeapOk S σ E := (hinv.frame.heap_of_covers hc).of_append
  have hpres₀ : Preserve σ (σ.set a ⟨1, d⟩) E := Preserve.alloc ha
  refine ⟨
    let_finish hF₂' hc₂ hxs hd hwf ?_ hvar hback ?_ ?_,
    ?_,
    hinv.glob.preserve hok₀ hpres₀,
    hinv.pres.trans hpres₀
  ⟩
  · rcases hH with hH | hH <;> rw [hH]
    · simpa using hok₁.of_append
    · exact hok₁
  · exact ((NewAlias.fresh hinv.frame ha).weak hW₂).excl
  · exact ((NewAlias.fresh hinv.frame ha).weak hW₂).other
  · exact hinv.foot.of_set (hinv.foot.fresh ha) hch

end

/-- `VarOk` of a variable bound by `RcCtx.bind`. -/
theorem VarOk.ofBind
    {σ : Heap.State} {Fp : Addr → Prop} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {E : List Addr}
    {x : FVarId} {ty : Expr} {mode : Mode} {c : Option CtorInfo} {pv : Impure.Val} {hv : Heap.Val}
    (hp : ρp x = some pv) (hh : ρh x = some hv) (hrep : ValRep σ pv hv) (hty : pv.HasTy ty)
    (hhty : hv.HasTy ty) (hshape : ∀ c', c = some c' → pv.HasShape c')
    (hfp : ∀ a, hv = .ptr a → Fp a ∨ σ.Persistent a)
    (hmode : ty.isPossibleRef = true → ModeOk σ ρh E hv mode)
    : VarOk σ Fp ρp ρh E x {
      mode := if ty.isPossibleRef then mode else .nonref
      ty
      ctor? := c
    } := by
  refine VarOk.of_facts ⟨hp, hh, hrep, hty, hhty, fun hig => ?_, hshape, hfp, ?_⟩
  · simp [hig.not_possibleRef]
  · by_cases hpr : ty.isPossibleRef = true
    · simp only [hpr, ↓ reduceIte]; exact hmode hpr
    · simp only [hpr, Bool.false_eq_true, ↓ reduceIte]
      exact hhty.not_ptr_of_not_possibleRef (by simpa using hpr)

theorem ModeOk.of_not_ptr
    {σ : Heap.State} {ρh : Heap.ValEnv} {E : List Addr} {hv : Heap.Val} {m : Mode}
    (hv' : ∀ a, hv ≠ .ptr a) (hm : m ≠ .token)
    (hobj : ∀ n e b, m = .obj n e b → (b = none → 0 < n) ∧ (e = true → n = 1 ∧ b = none))
    : ModeOk σ ρh E hv m := by
  cases m with
  | nonref => exact hv'
  | persistent => exact fun a ha => absurd ha (hv' a)
  | token => exact absurd rfl hm
  | obj n e b =>
    obtain ⟨h1, h2⟩ := hobj n e b rfl
    exact ⟨
      h1,
      fun he => ⟨(h2 he).1, (h2 he).2, fun a ha => absurd ha (hv' a)⟩,
      fun _ a _ ha => absurd ha (hv' a)
    ⟩

theorem NewAlias.of_not_ptr
    {Γ : RcCtx} {ρh : Heap.ValEnv} {ib : VarInfo} {hv : Heap.Val} (h : ∀ a, hv ≠ .ptr a)
    : NewAlias Γ ρh ib hv :=
  ⟨fun _ a ha => absurd ha (h a), fun _ a ha => absurd ha (h a)⟩

theorem infoHandles_of_not_ptr {i : VarInfo} {hv : Heap.Val} (h : ∀ a, hv ≠ .ptr a)
    : infoHandles i hv = [] := by
  rcases i with ⟨m, ty, c⟩
  cases hv with
  | ptr a => exact absurd rfl (h a)
  | _ => cases m <;> rfl

end Lean.Compiler.LCNF.Sem
