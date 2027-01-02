module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.HeapExtra
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
How the frame invariant `FrameOk` changes: the references held by a frame, weakening of the context,
protection of the variables by the held references, steps of the heap that keep what the frame
holds, and binding a new variable.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

variable
  {x : FVarId} {Γ Γ' : RcCtx} {ρh : Heap.ValEnv} {ty : Expr} {i i' : VarInfo} {pv : Impure.Val}
  {σ : Heap.State} {hv : Heap.Val} {Fp : Addr → Prop} {ρp : Impure.ValEnv} {E : List Addr}

/-! ## The references held by a frame -/

/-- `xs` lists every variable of `Γ`, each once, and possibly more. -/
def Covers (Γ : RcCtx) (xs : List FVarId) : Prop := xs.Nodup ∧ ∀ x, (Γ x).isSome → x ∈ xs

theorem varHandles_of_none (h : Γ x = none) : varHandles Γ ρh x = [] := by simp [varHandles, h]

theorem frameHandles_cons (Γ : RcCtx) (ρh : Heap.ValEnv) (x : FVarId) (xs : List FVarId)
    : frameHandles Γ ρh (x :: xs) = varHandles Γ ρh x ++ frameHandles Γ ρh xs :=
  rfl

@[simp]
theorem frameHandles_nil (Γ : RcCtx) (ρh : Heap.ValEnv) : frameHandles Γ ρh [] = [] := rfl

theorem frameHandles_congr {ρh' : Heap.ValEnv}
    : ∀ {xs : List FVarId},
      (∀ y ∈ xs, varHandles Γ ρh y = varHandles Γ' ρh' y)
        → frameHandles Γ ρh xs = frameHandles Γ' ρh' xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [frameHandles_cons, frameHandles_cons, h x (by simp),
      frameHandles_congr fun y hy => h y (by simp [hy])]

theorem frameHandles_filter (Γ : RcCtx) (ρh : Heap.ValEnv)
    : ∀ xs : List FVarId, frameHandles Γ ρh xs = frameHandles Γ ρh (xs.filter fun x => (Γ x).isSome)
  | [] => rfl
  | x :: xs => by
    rw [frameHandles_cons, List.filter_cons, frameHandles_filter Γ ρh xs]
    cases hx : Γ x with
    | none => simp [varHandles_of_none hx]
    | some _ => simp [frameHandles_cons]

theorem frameHandles_perm_of_covers {xs ys : List FVarId} (hx : Covers Γ xs) (hy : Covers Γ ys)
    : (frameHandles Γ ρh xs).Perm (frameHandles Γ ρh ys) := by
  rw [frameHandles_filter Γ ρh xs, frameHandles_filter Γ ρh ys]
  apply List.Perm.flatMap_right
  rw [List.perm_ext_iff_of_nodup (hx.1.sublist List.filter_sublist)
    (hy.1.sublist List.filter_sublist)]
  intro z
  simp only [List.mem_filter]
  constructor
  · intro ⟨_, h⟩; exact ⟨hy.2 z h, h⟩
  · intro ⟨_, h⟩; exact ⟨hx.2 z h, h⟩

/-- Changing the context and the environment at `x` only changes the references `x` holds. -/
theorem frameHandles_update
    {ρh' : Heap.ValEnv} (hag : ∀ y, y ≠ x → varHandles Γ ρh y = varHandles Γ' ρh' y)
    : ∀ {xs : List FVarId},
      xs.Nodup → x ∈ xs
        → (frameHandles Γ ρh xs ++ varHandles Γ' ρh' x).Perm
          (frameHandles Γ' ρh' xs ++ varHandles Γ ρh x)
  | [], _, h => by simp at h
  | y :: xs, hnd, hx => by
    rw [List.nodup_cons] at hnd
    rw [frameHandles_cons, frameHandles_cons]
    by_cases hyx : y = x
    · subst hyx
      have : frameHandles Γ ρh xs = frameHandles Γ' ρh' xs :=
        frameHandles_congr fun z hz => hag z fun h => hnd.1 (h ▸ hz)
      rw [this]
      exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
    · rw [hag y hyx, List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _
        (frameHandles_update hag hnd.2 ((List.mem_cons.1 hx).resolve_left (Ne.symm hyx)))

theorem frameHandles_weak
    : ∀ {xs : List FVarId},
      (∀ y ∈ xs, ∃ d, (varHandles Γ ρh y).Perm (varHandles Γ' ρh y ++ d))
        → ∃ D, (frameHandles Γ ρh xs).Perm (frameHandles Γ' ρh xs ++ D)
  | [], _ => ⟨[], by simp⟩
  | x :: xs, h => by
    obtain ⟨d, hd⟩ := h x (by simp)
    obtain ⟨D, hD⟩ := frameHandles_weak (xs := xs) fun y hy => h y (by simp [hy])
    refine ⟨d ++ D, ?_⟩
    rw [frameHandles_cons, frameHandles_cons]
    refine (hd.append hD).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

/-! ## Weakening of variable information -/

theorem IsIgnoredTy.not_possibleRef (h : IsIgnoredTy ty) : ty.isPossibleRef = false := by
  rcases h with rfl | rfl <;> rfl

theorem Weak.covers (h : Weak Γ Γ') {xs : List FVarId} (hc : Covers Γ xs) : Covers Γ' xs :=
  ⟨hc.1, fun _ hx => hc.2 _ (h.isSome hx)⟩

theorem varHandles_infoLe
    (hx : Γ x = some i) (hx' : Γ' x = some i') (hi : InfoLe i i')
    (hnp : i.mode = .nonref → i.ty.isPossibleRef = true → ∀ a, ρh x ≠ some (.ptr a))
    : ∃ d, (varHandles Γ ρh x).Perm (varHandles Γ' ρh x ++ d) := by
  obtain ⟨-, -, hm⟩ := hi
  rcases i with ⟨m, ty, c⟩
  rcases i' with ⟨m', ty', c'⟩
  simp only [varHandles, hx, hx']
  cases m <;> cases m' <;> simp only at hm <;> try exact hm.elim
  all_goals rcases hv : ρh x with _ | (_ | _ | a) <;> try (refine ⟨[], ?_⟩; simp; done)
  · exact absurd hv (hnp rfl hm.1 a)
  rename_i n e b n' e' b'
  refine ⟨List.replicate (n - n') a, ?_⟩
  simp only [List.replicate_append_replicate, show n' + (n - n') = n by omega]
  exact List.Perm.refl _

theorem Weak.handles
    (h : Weak Γ Γ')
    (ρh : Heap.ValEnv)
    (xs : List FVarId)
    (hnp : ∀ y i,
      Γ y = some i → i.mode = .nonref → i.ty.isPossibleRef = true → ∀ a, ρh y ≠ some (.ptr a))
    : ∃ D, (frameHandles Γ ρh xs).Perm (frameHandles Γ' ρh xs ++ D) := by
  refine frameHandles_weak fun y _ => ?_
  cases hy' : Γ' y with
  | none => exact ⟨varHandles Γ ρh y, by simp [varHandles_of_none hy']⟩
  | some i' =>
    obtain ⟨i, hy, hi⟩ := h y i' hy'
    exact varHandles_infoLe hy hy' hi (hnp y i hy)

/-! ## Facts about variables -/

/-- The mode-specific part of `VarOk` for the modes other than `token`. -/
def ModeOk (σ : Heap.State) (ρh : Heap.ValEnv) (E : List Addr) (hv : Heap.Val) : Mode → Prop
  | .nonref => ∀ a, hv ≠ .ptr a
  | .persistent => ∀ a, hv = .ptr a → σ.Persistent a
  | .obj n e b =>
    (b = none → 0 < n)
      ∧ (e = true → n = 1 ∧ b = none ∧ ∀ a, hv = .ptr a → ∃ d, σ.heap a = some ⟨1, d⟩)
      ∧ ∀ ps a,
        b = some ps → hv = .ptr a
          → σ.Prot E a ∨ ∃ p ∈ ps, ∃ pb, ρh p = some (.ptr pb) ∧ σ.Reaches (.ptr pb) a
  | .token => False

theorem Impure.Val.HasTy.erased_of_ignored (hig : IsIgnoredTy ty) (h : pv.HasTy ty)
    : pv = .erased := by
  rcases hig with rfl | rfl <;> exact h

/-- A value of an ignored type is `lean_box(0)` in every heap. -/
theorem ValRep.ignored
    {σ' : Heap.State} (h : ValRep σ pv hv) (hig : IsIgnoredTy ty) (hty : pv.HasTy ty)
    : ValRep σ' pv hv := by
  obtain rfl := hty.erased_of_ignored hig
  rcases h with ⟨sv, h, -⟩ | h
  · cases h
  · exact .inr h

theorem ValRep.eq_erased_of_ignored (h : ValRep σ pv hv) (hig : IsIgnoredTy ty) (hty : pv.HasTy ty)
    : hv = .erased := by
  obtain rfl := hty.erased_of_ignored hig
  rcases h with ⟨sv, h, -⟩ | h
  · cases h
  · exact h

/-- `VarOk` for a variable whose mode is not `token`, with values `pv` and `hv`. -/
structure VarFacts
    (σ : Heap.State) (Fp : Addr → Prop) (ρp : Impure.ValEnv) (ρh : Heap.ValEnv) (E : List Addr)
    (x : FVarId) (i : VarInfo) (pv : Impure.Val) (hv : Heap.Val)
    : Prop where
  hp : ρp x = some pv
  hh : ρh x = some hv
  rep : ValRep σ pv hv
  ty : pv.HasTy i.ty
  hty : hv.HasTy i.ty
  ign : IsIgnoredTy i.ty → i.mode = .nonref
  shape : ∀ c, i.ctor? = some c → pv.HasShape c
  fp : ∀ a, hv = .ptr a → Fp a ∨ σ.Persistent a
  mode : ModeOk σ ρh E hv i.mode

theorem VarFacts.not_ignored_of_ptr
    {σ : Heap.State} {Fp : Addr → Prop} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {E : List Addr}
    {x : FVarId} {i : VarInfo} {pv : Impure.Val} {hv : Heap.Val} {a : Addr}
    (hf : VarFacts σ Fp ρp ρh E x i pv hv) (ha : hv = .ptr a)
    : ¬ IsIgnoredTy i.ty := fun hi => by
  have := hf.mode; rw [hf.ign hi] at this; exact this a ha

/-- A `cases` on a variable never enters an alternative that its typing excludes. -/
theorem VarFacts.not_excludes
    {σ : Heap.State} {Fp : Addr → Prop} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {E : List Addr}
    {x : FVarId} {i : VarInfo} {pv : Impure.Val} {hv : Heap.Val} {info : CtorInfo}
    (hf : VarFacts σ Fp ρp ρh E x i pv hv) (hsh : pv.HasShape info)
    : ¬ i.Excludes info := by
  rintro (⟨hm, hr⟩ | ⟨c, hc, hne⟩)
  · have hnp := hf.mode
    rw [hm] at hnp
    have hrep := hf.rep
    simp only [CtorInfo.isRef, Bool.or_eq_true, decide_eq_true_eq] at hr
    cases pv with
    | scalar => simp only [Impure.Val.HasShape] at hsh; omega
    | ctor c =>
      obtain ⟨tag, objs, usizes, scalars⟩ := c
      obtain ⟨h1, h2, h3, -⟩ := hsh
      rcases hrep with ⟨sv, hsv, -⟩ | hrep
      · cases hsv
      simp only [ObjRep] at hrep
      rw [ite_eq_right (by grind)] at hrep
      obtain ⟨-, ⟨a, -, rfl, -⟩, -⟩ := hrep
      exact hnp a rfl
    | _ => simp [Impure.Val.HasShape] at hsh
  · have h1 := hf.shape c hc
    apply hne
    cases pv <;> simp only [Impure.Val.HasShape] at h1 hsh <;> grind

/-- `VarOk` for a token. -/
def TokOk (σ : Heap.State) (Fp : Addr → Prop) (ρp : Impure.ValEnv) (ρh : Heap.ValEnv) (x : FVarId)
    : Prop :=
  ∃ c hv,
    ρp x = some (.token c) ∧ ρh x = some hv ∧ ObjRep σ (.token c) hv
      ∧ ∀ a, hv = .ptr a → (∃ d, σ.heap a = some ⟨1, d⟩) ∧ Fp a

theorem VarOk_token (hm : i.mode = .token) : VarOk σ Fp ρp ρh E x i ↔ TokOk σ Fp ρp ρh x := by
  rcases i with ⟨m, ty, c⟩; cases hm; exact Iff.rfl

theorem VarOk_ne (hm : i.mode ≠ .token)
    : VarOk σ Fp ρp ρh E x i ↔ ∃ pv hv, VarFacts σ Fp ρp ρh E x i pv hv := by
  rcases i with ⟨m, ty, c⟩
  cases m <;> first
    | exact absurd rfl hm
    | exact ⟨
        fun ⟨pv, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
          ⟨pv, hv, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩,
        fun ⟨pv, hv, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩ =>
          ⟨pv, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      ⟩

theorem VarOk.of_facts (h : VarFacts σ Fp ρp ρh E x i pv hv) : VarOk σ Fp ρp ρh E x i := by
  have hm : i.mode ≠ .token := fun hm => by have := h.mode; rw [hm] at this; exact this
  exact (VarOk_ne hm).2 ⟨pv, hv, h⟩

theorem VarFacts.not_token (h : VarFacts σ Fp ρp ρh E x i pv hv) : i.mode ≠ .token := fun hm => by
  have := h.mode; rw [hm] at this; exact this

theorem InfoLe.exclOrToken (h : InfoLe i i') (hex : i'.IsExcl ∨ i'.mode = .token)
    : i.IsExcl ∨ i.mode = .token :=
  hex.imp h.isExcl h.token

theorem VarFacts.infoLe (h : VarFacts σ Fp ρp ρh E x i pv hv) (hi : InfoLe i i')
    : VarFacts σ Fp ρp ρh E x i' pv hv := by
  obtain ⟨hty, hc, hm⟩ := hi
  have hmode : ModeOk σ ρh E hv i'.mode := by
    have := h.mode
    rcases i with ⟨m, ty, c⟩
    rcases i' with ⟨m', ty', c'⟩
    simp only at hty hm this ⊢
    subst hty
    cases m <;> cases m' <;> simp only at hm <;> try exact hm.elim
    all_goals try exact this
    case nonref.obj =>
      obtain ⟨hpr, rfl, h0⟩ := hm
      exact ⟨h0, (fun h => by cases h), fun ps a _ ha => absurd ha (this a)⟩
    case nonref.persistent => exact fun a ha => absurd ha (this a)
    rename_i n e b n' e' b'
    obtain ⟨h1, h2, h3, h4⟩ := hm
    obtain ⟨g1, g2, g3⟩ := this
    refine ⟨fun hb => ?_, fun he => ?_, fun ps a hb ha => ?_⟩ <;> grind
  refine ⟨h.hp, h.hh, h.rep, hty ▸ h.ty, hty ▸ h.hty, fun hig => ?_, fun c' hc' => ?_, h.fp, hmode⟩
  · have := h.ign (hty ▸ hig)
    rcases i with ⟨m, ty, c⟩
    rcases i' with ⟨m', ty', c'⟩
    simp only at this hm hty hig ⊢
    subst this hty
    cases m' <;> simp_all [IsIgnoredTy.not_possibleRef hig]
  · rcases hc with hc | hc
    · rw [hc] at hc'; cases hc'
    · exact h.shape c' (hc ▸ hc')

theorem VarOk.infoLe (h : VarOk σ Fp ρp ρh E x i) (hi : InfoLe i i') : VarOk σ Fp ρp ρh E x i' := by
  by_cases hm : i.mode = .token
  · grind [VarOk, InfoLe]
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne hm).1 h
    exact VarOk.of_facts (hf.infoLe hi)

/-- `VarOk` only depends on the variable and its parents. -/
theorem VarOk.congr
    {ρp' : Impure.ValEnv} {ρh' : Heap.ValEnv}
    (h : VarOk σ Fp ρp ρh E x i) (hp : ρp' x = ρp x) (hh : ρh' x = ρh x)
    (hpar : ∀ n e ps a, i.mode = .obj n e (some ps) → ρh x = some (.ptr a) → ∀ p ∈ ps, ρh' p = ρh p)
    : VarOk σ Fp ρp' ρh' E x i := by
  by_cases hm : i.mode = .token
  · obtain ⟨c, hv, h1, h2, h3, h4⟩ := (VarOk_token hm).1 h
    exact (VarOk_token hm).2 ⟨c, hv, hp ▸ h1, hh ▸ h2, h3, h4⟩
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne hm).1 h
    refine VarOk.of_facts
      ⟨hp ▸ hf.hp, hh ▸ hf.hh, hf.rep, hf.ty, hf.hty, hf.ign, hf.shape, hf.fp, ?_⟩
    have := hf.mode
    rcases i with ⟨m, ty, c⟩
    cases m <;> try exact this
    rename_i n e b
    obtain ⟨g1, g2, g3⟩ := this
    refine ⟨g1, g2, fun ps a hb ha => ?_⟩
    rcases g3 ps a hb ha with h | ⟨p, hp, pb, hpb, hr⟩
    · exact .inl h
    · exact .inr ⟨p, hp, pb, (hpar n e ps a (by simp [hb]) (by rw [hf.hh, ha]) p hp).trans hpb, hr⟩

/-- `VarOk` after a step of the heap that keeps what the variable relies on. -/
theorem VarOk.heap
    {σ' : Heap.State}
    (h : VarOk σ Fp ρp ρh E x i)
    (hkeep : ¬ IsIgnoredTy i.ty → i.mode ≠ .token → ∀ hv, ρh x = some hv → σ.Keeps σ' hv)
    (hpers : ∀ a, σ.Persistent a → σ'.Persistent a)
    (hrc : i.IsExcl ∨ i.mode = .token
      → ∀ a d, ρh x = some (.ptr a) → σ.heap a = some ⟨1, d⟩ → σ'.heap a = some ⟨1, d⟩)
    (hprot : ∀ a, σ.Prot E a → σ'.Prot E a)
    (hreach : ∀ n e ps,
      i.mode = .obj n e (some ps)
        → ∀ p ∈ ps, ∀ pb a,
          ρh x = some (.ptr a) → ρh p = some (.ptr pb) → σ.Reaches (.ptr pb) a
            → σ'.Reaches (.ptr pb) a)
    : VarOk σ' Fp ρp ρh E x i := by
  by_cases hm : i.mode = .token
  · obtain ⟨c, hv, h1, h2, h3, h4⟩ := (VarOk_token hm).1 h
    refine (VarOk_token hm).2 ⟨c, hv, h1, h2, ?_, fun a ha => ?_⟩
    · rcases h3 with h3 | ⟨c', ⟨a, rc, rfl, ha⟩, hr⟩
      · exact .inl h3
      · obtain ⟨⟨d, hd⟩, -⟩ := h4 a rfl
        rw [ha] at hd
        cases hd
        exact .inr ⟨c', ⟨a, 1, rfl, hrc (.inr hm) a _ h2 ha⟩, hr⟩
    · obtain ⟨⟨d, hd⟩, hf⟩ := h4 a ha
      exact ⟨⟨d, hrc (.inr hm) a d (ha ▸ h2) hd⟩, hf⟩
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne hm).1 h
    refine VarOk.of_facts ⟨hf.hp, hf.hh, ?_, hf.ty, hf.hty, hf.ign, hf.shape, ?_, ?_⟩
    · by_cases hig : IsIgnoredTy i.ty
      · exact hf.rep.ignored hig hf.ty
      · exact hf.rep.frame fun a o hr ho => hkeep hig hm hv hf.hh a o hr ho
    · exact fun a ha => (hf.fp a ha).imp id (hpers a)
    · have := hf.mode
      rcases i with ⟨m, ty, c⟩
      cases m
      · exact this
      · rename_i n e b
        obtain ⟨g1, g2, g3⟩ := this
        refine ⟨g1, fun he => ?_, fun ps a hb ha => ?_⟩
        · obtain ⟨hn, hbn, g⟩ := g2 he
          refine ⟨hn, hbn, fun a ha => ?_⟩
          obtain ⟨d, hd⟩ := g a ha
          subst he
          exact ⟨d, hrc (.inl ⟨n, b, rfl⟩) a d (ha ▸ hf.hh) hd⟩
        · grind [hf.hh]
      · exact fun a ha => hpers a (this a ha)
      · exact absurd rfl hm

/-! ## The frame invariant -/

section FrameOk

variable
  {σ σ' : Heap.State} {Fp : Addr → Prop} {Γ Γ' : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr}

variable {xs : List FVarId} {x : FVarId} {i : VarInfo}

theorem FrameOk.of_covers
    (hc : Covers Γ xs) (hok : HeapOk S σ (E ++ frameHandles Γ ρh xs))
    (hv : ∀ x i, Γ x = some i → VarOk σ Fp ρp ρh E x i) (hwf : Γ.PtrWF ρh) (hr : BackRanked Γ ρh)
    (hna : NoAlias Γ ρh)
    : FrameOk S σ Fp Γ ρp ρh E := by
  refine ⟨
    ⟨xs.filter fun x => (Γ x).isSome, hc.1.sublist List.filter_sublist, fun x => ?_, ?_⟩,
    hv,
    hwf,
    hr,
    hna
  ⟩
  · simp only [List.mem_filter]
    exact ⟨fun h => ⟨hc.2 x h, h⟩, fun h => h.2⟩
  · rwa [← frameHandles_filter]

theorem FrameOk.covers (hF : FrameOk S σ Fp Γ ρp ρh E)
    : ∃ xs, Covers Γ xs ∧ (∀ x, (Γ x).isSome ↔ x ∈ xs) := by
  obtain ⟨xs, hnd, hdom, -⟩ := hF.heap
  exact ⟨xs, ⟨hnd, fun x h => (hdom x).1 h⟩, hdom⟩

theorem FrameOk.heap_of_covers (hF : FrameOk S σ Fp Γ ρp ρh E) (hc : Covers Γ xs)
    : HeapOk S σ (E ++ frameHandles Γ ρh xs) := by
  obtain ⟨ys, hnd, hdom, hok⟩ := hF.heap
  exact hok.perm (List.Perm.append_left _
    (frameHandles_perm_of_covers ⟨hnd, fun x h => (hdom x).1 h⟩ hc))

theorem mem_frameHandles
    {Γ : RcCtx} {ρh : Heap.ValEnv} {a : Addr} (hx : x ∈ xs) (ha : a ∈ varHandles Γ ρh x)
    : a ∈ frameHandles Γ ρh xs :=
  List.mem_flatMap.2 ⟨x, hx, ha⟩

/-- Every pointer of a variable that is not `nonref` is protected by the references held. -/
theorem FrameOk.prot (hF : FrameOk S σ Fp Γ ρp ρh E) (hc : Covers Γ xs)
    : ∀ {x i a},
      Γ x = some i → i.mode ≠ .nonref → ρh x = some (.ptr a)
        → σ.Prot (E ++ frameHandles Γ ρh xs) a := by
  have hok := hF.heap_of_covers hc
  obtain ⟨rk, hrk⟩ := hF.ranked
  intro x
  induction h : rk x using Nat.strongRecOn generalizing x with
  | _ k ih =>
    intro i a hx hm ha
    have hxs : x ∈ xs := hc.2 x (by simp [hx])
    have hvar := hF.vars x i hx
    have hmem
        : ∀ {n},
          0 < n → varHandles Γ ρh x = List.replicate n a
            → σ.Prot (E ++ frameHandles Γ ρh xs) a := fun hn he => by
      have hin : a ∈ E ++ frameHandles Γ ρh xs :=
        List.mem_append_right _
          (mem_frameHandles hxs (by rw [he]; exact List.mem_replicate.2 ⟨by omega, rfl⟩))
      exact .of_mem hin (hok.handles a hin)
    by_cases ht : i.mode = .token
    · rcases i with ⟨m, ty, c⟩
      simp only at ht
      subst ht
      exact hmem (n := 1) (by omega) (by simp [varHandles, hx, ha])
    obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 hvar
    have hhv : hv = .ptr a := by rw [hf.hh] at ha; cases ha; rfl
    have hmode := hf.mode
    rcases i with ⟨m, ty, c⟩
    cases m with
    | nonref => exact absurd rfl hm
    | token => exact absurd rfl ht
    | persistent => exact .inl (hmode a hhv)
    | obj n e b =>
      obtain ⟨g1, -, g3⟩ := hmode
      by_cases hn : 0 < n
      · exact hmem hn (by simp [varHandles, hx, ha])
      · cases b with
        | none => exact absurd (g1 rfl) hn
        | some ps =>
          rcases g3 ps a rfl hhv with h' | ⟨p, hp, pb, hpb, hr⟩
          · exact h'.mono fun _ h => List.mem_append_left _ h
          · obtain ⟨j, hj, hjl, hji⟩ := hF.wf x _ n e ps a hx rfl ha p hp
            have hpm : j.mode ≠ .nonref := fun hjm => by
              obtain ⟨pv', hv', hf'⟩ := (VarOk_ne (by rw [hjm]; simp)).1 (hF.vars p j hj)
              have := hf'.mode
              rw [hjm] at this
              rw [hf'.hh] at hpb
              cases hpb
              exact this pb rfl
            have := ih (rk p) (h ▸ hrk x _ n e ps a hx rfl ha p hp) rfl hj hpm hpb
            exact this.reaches hok hr

/--
A step of the heap that keeps what the references held protect, and the counts of exclusive
objects and tokens, keeps the frame.
-/
theorem FrameOk.step
    (hF : FrameOk S σ Fp Γ ρp ρh E) (hc : Covers Γ xs)
    (hok' : HeapOk S σ' (E ++ frameHandles Γ ρh xs))
    (hpres : Preserve σ σ' (E ++ frameHandles Γ ρh xs))
    (hrc : ∀ x i a d,
      Γ x = some i → (i.IsExcl ∨ i.mode = .token) → ρh x = some (.ptr a) → σ.heap a = some ⟨1, d⟩
        → σ'.heap a = some ⟨1, d⟩)
    : FrameOk S σ' Fp Γ ρp ρh E := by
  have hok := hF.heap_of_covers hc
  have hok₀ : HeapOk S σ E := hok.of_append
  have hpres₀ : Preserve σ σ' E := hpres.mono fun _ h => List.mem_append_left _ h
  have hkeep
      : ∀ x i a, Γ x = some i → i.mode ≠ .nonref → ρh x = some (.ptr a) → σ.Keeps σ' (.ptr a) :=
    fun x i a hx hm ha => Preserve.keeps hok hpres (hF.prot hc hx hm ha)
  refine FrameOk.of_covers hc hok' (fun x i hx => ?_) hF.wf hF.ranked hF.noAlias
  refine (hF.vars x i hx).heap
    (fun hig ht hv hhv => ?_)
    (fun a ha => ?_)
    (fun hex a d => hrc x i a d hx hex)
    (fun a ha => ha.preserve hpres₀)
    (fun n e ps hm p hp pb a hxa hpb hr => ?_)
  · cases hv with
    | ptr a =>
      by_cases hm : i.mode = .nonref
      · obtain ⟨pv, hv', hf⟩ := (VarOk_ne ht).1 (hF.vars x i hx)
        have := hf.mode
        rw [hm] at this
        rw [hf.hh] at hhv
        cases hhv
        exact absurd rfl (this a)
      · exact hkeep x i a hx hm hhv
    | _ => exact Heap.State.Keeps.of_not_ptr (by simp)
  · obtain ⟨d, hd⟩ := ha; exact ⟨d, hpres.2.1 a d hd⟩
  · obtain ⟨j, hj, hjl, hji⟩ := hF.wf x i n e ps a hx hm hxa p hp
    have hpm : j.mode ≠ .nonref := fun hjm => by
      obtain ⟨pv', hv', hf'⟩ := (VarOk_ne (by rw [hjm]; simp)).1 (hF.vars p j hj)
      have := hf'.mode
      rw [hjm] at this
      rw [hf'.hh] at hpb
      cases hpb
      exact this pb rfl
    exact hr.frame (hkeep p j pb hj hpm hpb)

theorem BackRanked.weak
    (h : BackRanked Γ ρh) (hW : Weak Γ Γ')
    (hnp : ∀ y i,
      Γ y = some i → i.mode = .nonref → i.ty.isPossibleRef = true → ∀ a, ρh y ≠ some (.ptr a))
    : BackRanked Γ' ρh := by
  obtain ⟨rk, hrk⟩ := h
  refine ⟨rk, fun x i' n' e' ps a hx hm ha p hp => ?_⟩
  obtain ⟨i, hi, -, -, hle⟩ := hW x i' hx
  rcases i with ⟨m, ty, c⟩
  rw [hm] at hle
  cases m <;> simp only at hle <;> try exact hle.elim
  case nonref => exact absurd ha (hnp x _ hi rfl hle.1 a)
  rename_i n e b
  obtain ⟨-, -, hb, -⟩ := hle
  rcases hb with hb | hb
  · subst hb; exact hrk x _ n e ps a hi rfl ha p hp
  · cases hb

theorem NoAlias.weak (h : NoAlias Γ ρh) (hW : Weak Γ Γ') : NoAlias Γ' ρh := by
  intro x i' a hx hex ha y j' hyx hy hji
  obtain ⟨i, hi, -, -, hle⟩ := hW x i' hx
  obtain ⟨j, hj, hjt, -⟩ := hW y j' hy
  refine h x i a hi ?_ ha y j hyx hj (hjt ▸ hji)
  rcases i with ⟨m, ty, c⟩
  rcases i' with ⟨m', ty', c'⟩
  simp only [VarInfo.IsExcl] at hex hle ⊢
  rcases hex with ⟨n, b, hm⟩ | hm <;> subst hm <;> cases m <;> simp_all

theorem VarOk.nonref_noptr (h : VarOk σ Fp ρp ρh E x i) (hn : i.mode = .nonref) (a : Addr)
    : ρh x ≠ some (.ptr a) := by
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by rw [hn]; simp)).1 h
  have := hf.mode
  rw [hn] at this
  rw [hf.hh]
  intro h
  cases h
  exact this a rfl

theorem FrameOk.nonref_noptr
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {y : FVarId} (hy : Γ y = some i)
    (hn : i.mode = .nonref) (a : Addr)
    : ρh y ≠ some (.ptr a) :=
  (hF.vars y i hy).nonref_noptr hn a

theorem InfoLe.nonref {i i' : VarInfo} (h : InfoLe i i') (hn : i'.mode = .nonref)
    : i.mode = .nonref ∧ i.ty = i'.ty := by
  obtain ⟨hty, -, hm⟩ := h
  refine ⟨?_, hty.symm⟩
  rcases i with ⟨m, _, _⟩
  rcases i' with ⟨m', _, _⟩
  simp only at hn hm ⊢
  subst hn
  cases m <;> simp_all

/-- `FrameOk.nonref_noptr` in a weaker context. -/
theorem FrameOk.nonref_noptr'
    (hF : FrameOk S σ Fp Γ ρp ρh E) (hW : Weak Γ Γ')
    {y : FVarId} (hy : Γ' y = some i)
    (hn : i.mode = .nonref) (a : Addr)
    : ρh y ≠ some (.ptr a) := by
  obtain ⟨i₀, hi₀, hle⟩ := hW y i hy
  exact hF.nonref_noptr hi₀ (hle.nonref hn).1 a

/-- Weakening the context at the same heap. -/
theorem FrameOk.weakP (hF : FrameOk S σ Fp Γ ρp ρh E) (hW : Weak Γ Γ') (hwf : Γ'.PtrWF ρh)
    : FrameOk S σ Fp Γ' ρp ρh E := by
  obtain ⟨xs, hc, -⟩ := hF.covers
  have hnp
      : ∀ y i,
        Γ y = some i → i.mode = .nonref → i.ty.isPossibleRef = true → ∀ a, ρh y ≠ some (.ptr a) :=
    fun y i hy hn _ => hF.nonref_noptr hy hn
  obtain ⟨D, hD⟩ := hW.handles ρh xs hnp
  refine FrameOk.of_covers (hW.covers hc) ((hF.heap_of_covers hc).weaken (M := D) ?_)
    (fun x i' hx => ?_)
    hwf (hF.ranked.weak hW hnp) (hF.noAlias.weak hW)
  · rw [List.append_assoc]; exact List.Perm.append_left _ hD
  · obtain ⟨i, hi, hle⟩ := hW x i' hx
    exact (hF.vars x i hi).infoLe hle

theorem FrameOk.weak (hF : FrameOk S σ Fp Γ ρp ρh E) (hW : Weak Γ Γ') (hwf : Γ'.WF)
    : FrameOk S σ Fp Γ' ρp ρh E :=
  hF.weakP hW (hwf.ptrWF ρh)

theorem nat_le_sum_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp; omega

theorem FrameOk.bind
    (hF : FrameOk S σ Fp Γ ρp ρh E) (hc : Covers Γ xs) (hxs : x ∉ xs)
    {pv : Impure.Val} {hv : Heap.Val}
    (hok : HeapOk S σ (E ++ frameHandles Γ ρh xs ++ varHandles (Γ.set x (some i)) (ρh.set x hv) x))
    (hvar : VarOk σ Fp (ρp.set x pv) (ρh.set x hv) E x i)
    (hwf : (Γ.set x (some i)).PtrWF (ρh.set x hv))
    (hback : ∀ n e ps a, i.mode = .obj n e (some ps) → hv = .ptr a → ∀ p ∈ ps, (Γ p).isSome)
    (hna₁ : i.IsExcl ∨ i.mode = .token
      → ∀ a, hv = .ptr a → ∀ y j, Γ y = some j → ¬ IsIgnoredTy j.ty → ρh y ≠ some (.ptr a))
    (hna₂ : ¬ IsIgnoredTy i.ty
      → ∀ a,
        hv = .ptr a → ∀ y j, Γ y = some j → (j.IsExcl ∨ j.mode = .token) → ρh y ≠ some (.ptr a))
    : FrameOk S σ Fp (Γ.set x (some i)) (ρp.set x pv) (ρh.set x hv) E := by
  have hxΓ : Γ x = none := by
    cases h : Γ x with
    | none => rfl
    | some _ => exact absurd (hc.2 x (by simp [h])) hxs
  have hne : ∀ y, (Γ y).isSome → y ≠ x := fun y hy h => by subst h; simp [hxΓ] at hy
  have hset : ∀ y, y ≠ x → (Γ.set x (some i)) y = Γ y := fun y hy => by simp [RcCtx.set, hy]
  have hc' : Covers (Γ.set x (some i)) (x :: xs) := by
    refine ⟨List.nodup_cons.2 ⟨hxs, hc.1⟩, fun y hy => ?_⟩
    by_cases hyx : y = x
    · simp [hyx]
    · rw [hset y hyx] at hy; exact List.mem_cons_of_mem _ (hc.2 y hy)
  have hfh : frameHandles (Γ.set x (some i)) (ρh.set x hv) xs = frameHandles Γ ρh xs :=
    frameHandles_congr fun y hy => by
      have hyx : y ≠ x := fun h => hxs (h ▸ hy)
      simp only [varHandles, hset y hyx, Heap.ValEnv.set_ne _ _ hyx]
  refine FrameOk.of_covers hc' ?_ (fun y j hy => ?_) hwf ?_ ?_
  · rw [frameHandles_cons, hfh]
    exact hok.perm (by
      simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
  · by_cases hyx : y = x
    · subst hyx; simp only [RcCtx.set_same, Option.some.injEq] at hy; subst hy; exact hvar
    · rw [hset y hyx] at hy
      refine (hF.vars y j hy).congr (Impure.ValEnv.set_ne _ _ hyx) (Heap.ValEnv.set_ne _ _ hyx)
        fun n e ps a hm ha p hp => Heap.ValEnv.set_ne _ _ ?_
      obtain ⟨j', hj', -⟩ := hF.wf y j n e ps a hy hm ha p hp
      exact hne p (by simp [hj'])
  · obtain ⟨rk, hrk⟩ := hF.ranked
    let r : Nat :=
      match i.mode with
      | .obj _ _ (some ps) => (ps.map rk).sum + 1
      | _ => 0
    refine ⟨fun y => if y = x then r else rk y, fun y j n e ps a hy hm ha p hp => ?_⟩
    by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      have hpx : p ≠ y := hne p (hback n e ps a hm (by simpa using ha) p hp)
      simp only [hpx, ↓ reduceIte, r, hm]
      have := nat_le_sum_of_mem (List.mem_map_of_mem (f := rk) hp)
      omega
    · rw [hset y hyx] at hy
      rw [Heap.ValEnv.set_ne _ _ hyx] at ha
      obtain ⟨j', hj', -⟩ := hF.wf y j n e ps a hy hm ha p hp
      simp only [hyx, hne p (by simp [hj']), ↓ reduceIte]
      exact hrk y j n e ps a hy hm ha p hp
  · intro y j a hy hex ha z k hzy hz hki
    by_cases hyx : y = x
    · grind [RcCtx.set_same, Option.some.injEq, Heap.ValEnv.set_same, Heap.ValEnv.set_ne]
    · rw [hset y hyx] at hy
      rw [Heap.ValEnv.set_ne _ _ hyx] at ha
      by_cases hzx : z = x
      · subst hzx
        simp only [RcCtx.set_same, Option.some.injEq] at hz
        subst hz
        simp only [Heap.ValEnv.set_same, ne_eq, Option.some.injEq]
        intro h
        exact hna₂ hki a h y j hy hex ha
      · rw [hset z hzx] at hz
        rw [Heap.ValEnv.set_ne _ _ hzx]
        exact hF.noAlias y j a hy hex ha z k hzy hz hki

/-- A new variable that is not added to the context. -/
theorem FrameOk.unbound
    (hF : FrameOk S σ Fp Γ ρp ρh E) (hx : Γ x = none) {pv : Impure.Val} {hv : Heap.Val}
    : FrameOk S σ Fp Γ (ρp.set x pv) (ρh.set x hv) E := by
  have hne : ∀ y, (Γ y).isSome → y ≠ x := fun y hy h => by subst h; simp [hx] at hy
  obtain ⟨xs, hc, -⟩ := hF.covers
  refine FrameOk.of_covers hc ?_ (fun y j hy => ?_) ?_ ?_ ?_
  · rw [frameHandles_congr (Γ' := Γ) (ρh' := ρh) fun y hy' => ?_]
    · exact hF.heap_of_covers hc
    · cases h : Γ y with
      | none => simp [varHandles, h]
      | some _ => simp only [varHandles, Heap.ValEnv.set_ne _ _ (hne y (by simp [h]))]
  · have hyx := hne y (by simp [hy])
    refine (hF.vars y j hy).congr (Impure.ValEnv.set_ne _ _ hyx) (Heap.ValEnv.set_ne _ _ hyx)
      fun n e ps a hm ha p hp => Heap.ValEnv.set_ne _ _ ?_
    obtain ⟨j', hj', -⟩ := hF.wf y j n e ps a hy hm ha p hp
    exact hne p (by simp [hj'])
  · intro y j n e ps a hy hm ha
    rw [Heap.ValEnv.set_ne _ _ (hne y (by simp [hy]))] at ha
    exact hF.wf y j n e ps a hy hm ha
  · obtain ⟨rk, hrk⟩ := hF.ranked
    exact ⟨
      rk,
      fun y j n e ps a hy hm ha =>
        hrk y j n e ps a hy hm (by rwa [Heap.ValEnv.set_ne _ _ (hne y (by simp [hy]))] at ha)
    ⟩
  · intro y j a hy hex ha z k hzy hz hki
    rw [Heap.ValEnv.set_ne _ _ (hne y (by simp [hy]))] at ha
    rw [Heap.ValEnv.set_ne _ _ (hne z (by simp [hz]))]
    exact hF.noAlias y j a hy hex ha z k hzy hz hki

/--
Binds a fresh variable `x` with an unbacked mode (`nonref` or `obj 1 e none`) to `(pv, v)`,
taking ownership of `v.addrs` when `x` holds a reference.
-/
theorem FrameOk.bind_unbacked
    (hF : FrameOk S σ Fp Γ ρp ρh E) (hc : Covers Γ xs) (hxx : x ∉ xs)
    {m : Mode} {pv : Impure.Val} {v : Heap.Val}
    (hm : m = .nonref ∨ ∃ e, m = .obj 1 e none)
    (hok : HeapOk S σ (E ++ frameHandles Γ ρh xs ++ v.addrs))
    (hrep : ValRep σ pv v) (hty : pv.HasTy ty) (hhty : v.HasTy ty)
    (hnp : m = .nonref → ∀ a, v ≠ .ptr a)
    (hfp : ∀ a, v = .ptr a → Fp a ∨ σ.Persistent a)
    (hex : m = .obj 1 true none → ∀ a, v = .ptr a → ∃ d, σ.heap a = some ⟨1, d⟩)
    (hna₁ : m = .obj 1 true none
      → ∀ a, v = .ptr a → ∀ y j, Γ y = some j → ¬ IsIgnoredTy j.ty → ρh y ≠ some (.ptr a))
    (hna₂ : ¬ IsIgnoredTy ty
      → ∀ a, v = .ptr a → ∀ y j, Γ y = some j → (j.IsExcl ∨ j.mode = .token) → ρh y ≠ some (.ptr a))
    : FrameOk S σ Fp (Γ.bind x ty m) (ρp.set x pv) (ρh.set x v) E := by
  have hxΓ : Γ x = none := by
    cases h : Γ x with
    | none => rfl
    | some _ => exact absurd (hc.2 x (by simp [h])) hxx
  let i : VarInfo := ⟨if ty.isPossibleRef then m else .nonref, ty, none⟩
  have hvh : varHandles (Γ.set x (some i)) (ρh.set x v) x = v.addrs := by
    rcases hm with rfl | ⟨e, rfl⟩
    · cases v with
      | ptr a => exact absurd rfl (hnp rfl a)
      | _ => simp [varHandles, i, Heap.Val.addrs]
    · by_cases hpr : ty.isPossibleRef = true
      · cases v <;> simp [varHandles, i, hpr, Heap.Val.addrs]
      · cases v with
        | ptr a => exact absurd rfl (hhty.not_ptr_of_not_possibleRef (by simpa using hpr) a)
        | _ => simp [varHandles, i, hpr, Heap.Val.addrs]
  have hmt : i.mode ≠ .token := by
    rcases hm with rfl | ⟨e, rfl⟩ <;> simp only [i] <;> split <;> simp
  have hmode : ModeOk σ (ρh.set x v) E v i.mode := by
    rcases hm with rfl | ⟨e, rfl⟩
    · have : i.mode = .nonref := by simp only [i]; split <;> rfl
      rw [this]; exact hnp rfl
    · simp only [i]
      split
      · exact ⟨fun _ => Nat.one_pos, fun he => ⟨rfl, rfl, hex (by rw [he])⟩, fun _ _ h => (by cases h)⟩
      · rename_i hpr; exact hhty.not_ptr_of_not_possibleRef (by simpa using hpr)
  have hvf : VarFacts σ Fp (ρp.set x pv) (ρh.set x v) E x i pv v := {
    hp := by simp
    hh := by simp
    rep := hrep
    ty := hty
    hty := hhty
    ign := fun h => by simp [i, IsIgnoredTy.not_possibleRef h]
    shape := fun _ hc => (by cases hc)
    fp := hfp
    mode := hmode
  }
  have hnb : ∀ n e ps, i.mode ≠ .obj n e (some ps) := by
    rcases hm with rfl | ⟨e, rfl⟩ <;> simp only [i] <;> split <;> simp
  refine hF.bind hc hxx (by rw [hvh]; exact hok) ((VarOk_ne hmt).2 ⟨pv, v, hvf⟩)
    (fun y j n e' ps a hy hm' hya p hp => ?_)
    (fun n e' ps _ hm' => absurd hm' (hnb n e' ps))
    (fun h a hv y j hy hjig => ?_)
    hna₂
  · by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      exact absurd hm' (hnb n e' ps)
    · rw [RcCtx.set_ne _ _ hyx] at hy
      rw [Heap.ValEnv.set_ne _ _ hyx] at hya
      obtain ⟨j', hj', h1, h2⟩ := hF.wf y j n e' ps a hy hm' hya p hp
      have hpx : p ≠ x := by rintro rfl; rw [hxΓ] at hj'; cases hj'
      exact ⟨j', by rw [RcCtx.set_ne _ _ hpx]; exact hj', h1, h2⟩
  · have htr : m = .obj 1 true none := by
      rcases hm with rfl | ⟨e, rfl⟩
      · rcases h with ⟨_, _, h⟩ | h <;> simp only at h <;> split at h <;> simp_all
      · rcases h with ⟨_, _, h⟩ | h <;> simp only at h <;> split at h <;> simp_all
    exact hna₁ htr a hv y j hy hjig

end FrameOk

end Lean.Compiler.LCNF.Sem
