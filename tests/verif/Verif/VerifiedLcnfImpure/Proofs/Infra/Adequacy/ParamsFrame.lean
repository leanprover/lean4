module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.JumpFrame
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The frame at the entry of a function. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem relevantArgs_subset_of_cons
    {p : Param .impure} {ps : List (Param .impure)} {v : Heap.Val} {vs : List Heap.Val}
    : ∀ w ∈ relevantArgs ps vs, w ∈ relevantArgs (p :: ps) (v :: vs) := by
  grind [relevantArgs, IsIgnoredTy]

theorem FrameOk.empty
    {σ : Heap.State} {Fp : Addr → Prop} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {E : List Addr}
    (hok : HeapOk S σ E)
    : FrameOk S σ Fp (fun _ => none) ρp ρh E :=
  FrameOk.of_covers (xs := []) ⟨List.nodup_nil, fun _ h => by simp at h⟩ (by simpa using hok)
    (fun _ _ h => by cases h)
    (fun _ _ _ _ _ _ h => by cases h)
    ⟨fun _ => 0, fun _ _ _ _ _ _ h => by cases h⟩
    (fun _ _ _ h => by cases h)

/-- Binding the parameters of a function to its arguments. -/
theorem FrameOk.bindArgs
    {σ : Heap.State} {Fp : Addr → Prop} {E : List Addr} {Rv : List Heap.Val}
    (hfp : ∀ v ∈ Rv, ∀ b, σ.Reaches v b → Fp b)
    : ∀ {ps : List (Param .impure)} {pvs : List Impure.Val} {vs : List Heap.Val} {Δ : RcCtx}
        {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {xs : List FVarId},
      ArgsOk σ E ps pvs vs → Impure.Val.HasTys ps pvs → (ps.map (·.fvarId)).Nodup
        → (∀ v ∈ relevantArgs ps vs, v ∈ Rv) → FrameOk S σ Fp Δ ρp ρh E → Covers Δ xs
        → (∀ p ∈ ps, p.fvarId ∉ xs) → HeapOk S σ (E ++ frameHandles Δ ρh xs ++ ownedArgs ps vs)
        → (∀ z j, Δ z = some j → ¬j.IsExcl ∧ j.mode ≠ .token)
        → (∀ z j n e qs, Δ z = some j → j.mode = .obj n e (some qs) → qs = [])
        → FrameOk S σ Fp (Δ.bindParams (fun _ => []) ps) (ρp.bindAll ps pvs) (ρh.bindAll ps vs) E
  | [], _, _, _, _, _, _, _, _, _, _, hF, _, _, _, _, _ => hF
  | p :: ps, [], _, _, _, _, _, hargs, _, _, _, _, _, _, _, _, _ => by
    cases ‹List Heap.Val› <;> simp [ArgsOk] at hargs
  | p :: ps, _ :: _, [], _, _, _, _, hargs, _, _, _, _, _, _, _, _, _ => by
    simp [ArgsOk] at hargs
  | p :: ps, pv :: pvs, v :: vs, Δ, ρp, ρh, xs, hargs, ⟨hty, htys⟩, hnd, hrel, hF, hc, hfresh, hok,
      hnoex, hnoback => by
    obtain ⟨hrep, hhty, hborrow, hargs'⟩ := hargs
    simp only [ownedArgs] at hok
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpx : p.fvarId ∉ xs := hfresh p (by simp)
    have hpΔ : Δ p.fvarId = none := by
      cases h : Δ p.fvarId with
      | none => rfl
      | some _ => exact absurd (hc.2 _ (by simp [h])) hpx
    have hneΔ : ∀ y, (Δ y).isSome → y ≠ p.fvarId := fun y hy h => by subst h; simp [hpΔ] at hy
    have hbind
        : Δ.bind p.fvarId p.type (RcCtx.paramMode (fun _ => []) p)
          = Δ.set p.fvarId (some (RcCtx.paramInfo (fun _ => []) p)) :=
      rfl
    have hset
        : ∀ y,
          y ≠ p.fvarId
            → (Δ.bind p.fvarId p.type (RcCtx.paramMode (fun _ => []) p)) y = Δ y := fun y hy => by
      rw [hbind, RcCtx.set_ne _ _ hy]
    have hhead : HeapOk S σ
        (E ++ frameHandles Δ ρh xs
          ++ (if p.borrow || !p.type.isPossibleRef then [] else v.addrs)) := by
      rw [← List.append_assoc] at hok; exact hok.of_append
    -- a pointer argument at a possible-reference parameter is allocated and in the footprint
    have hptr : ∀ a, v = .ptr a → p.type.isPossibleRef = true → (σ.heap a).isSome := by
      intro a ha hpr
      by_cases hb : p.borrow = true
      · exact (hborrow hb hpr a ha).isSome
      · subst ha
        exact hhead.handles a (List.mem_append_right _ (by simp [hb, hpr, Heap.Val.addrs]))
    have hF' : FrameOk S σ Fp (Δ.bind p.fvarId p.type (RcCtx.paramMode (fun _ => []) p))
        (ρp.set p.fvarId pv) (ρh.set p.fvarId v) E := by
      rw [hbind]
      refine hF.bind hc hpx ?_ ?_ ?_ ?_ ?_ ?_
      · rw [varHandles_set_same, infoHandles_param]; exact hhead
      · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty
          (fun _ h => by cases h)
          (fun a ha => ?_)
          (fun hpr => ?_)
        · subst ha
          by_cases hpr : p.type.isPossibleRef = true
          · refine .inl (hfp (.ptr a) (hrel (.ptr a) ?_) a ?_)
            · rw [relevantArgs_cons_of_not_ignored (not_ignored_of_possibleRef hpr)]
              exact List.mem_cons_self
            · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hptr a rfl hpr)
              exact .refl ho
          · exact absurd rfl (hhty.not_ptr_of_not_possibleRef (by simpa using hpr) a)
        · unfold RcCtx.paramMode
          by_cases hb : p.borrow = true
          · simp only [hb, ↓ reduceIte]
            refine ⟨(fun h => by cases h), (fun h => by cases h), fun ps' a hps' ha => ?_⟩
            cases hps'
            exact .inl (hborrow hb hpr a ha)
          · simp only [hb, Bool.false_eq_true, ↓ reduceIte]
            exact ⟨(fun _ => by omega), (fun h => by cases h), fun _ _ h => by cases h⟩
      · intro y j n e ps' a hy hm ha q hq
        by_cases hyp : y = p.fvarId
        · subst hyp
          simp only [RcCtx.set_same, Option.some.injEq] at hy
          subst hy
          simp only [RcCtx.paramInfo] at hm
          unfold RcCtx.paramMode at hm
          split at hm
          · grind
          · cases hm
        · rw [RcCtx.set_ne _ _ hyp] at hy
          rw [Heap.ValEnv.set_ne _ _ hyp] at ha
          obtain ⟨k, hk, hkl, hki⟩ := hF.wf y j n e ps' a hy hm ha q hq
          exact ⟨k, by rw [RcCtx.set_ne _ _ (hneΔ q (by simp [hk]))]; exact hk, hkl, hki⟩
      · intro n e ps' _ hm _ q hq
        simp only [RcCtx.paramInfo] at hm
        unfold RcCtx.paramMode at hm
        split at hm
        · grind
        · cases hm
      · intro hex
        exfalso
        rcases hex with ⟨n, b, hm⟩ | hm <;> simp only [RcCtx.paramInfo] at hm
          <;> unfold RcCtx.paramMode at hm <;> (split at hm <;> (try split at hm) <;> cases hm)
      · grind
    rw [bindParams_cons, Impure.ValEnv.bindAll_cons, Heap.ValEnv.bindAll_cons]
    refine FrameOk.bindArgs hfp hargs' htys hnd.2
      (fun w hw => hrel w (relevantArgs_subset_of_cons w hw))
      hF' (xs := p.fvarId :: xs)
      ⟨
        List.nodup_cons.2 ⟨hpx, hc.1⟩,
        fun y hy => by
          by_cases hyp : y = p.fvarId
          · subst hyp; simp
          · rw [hset y hyp] at hy; exact List.mem_cons_of_mem _ (hc.2 y hy)
      ⟩
      (fun q hq h => by
        rcases List.mem_cons.1 h with h | h
        · exact hnd.1 (h ▸ List.mem_map_of_mem hq)
        · exact hfresh q (by simp [hq]) h)
      ?_ ?_ ?_
    · rw [frameHandles_cons,
        frameHandles_congr (Γ' := Δ) (ρh' := ρh) fun y hy => by
          have hyp : y ≠ p.fvarId := fun h => hpx (h ▸ hy)
          simp only [varHandles, hset y hyp, Heap.ValEnv.set_ne _ _ hyp]]
      rw [hbind, varHandles_set_same, infoHandles_param]
      exact hok.perm (List.perm_iff_count.2 fun c => by simp only [List.count_append]; omega)
    · intro z jz hz
      by_cases hzp : z = p.fvarId
      · subst hzp
        rw [hbind, RcCtx.set_same, Option.some.injEq] at hz
        subst hz
        refine ⟨fun ⟨n, b, hm⟩ => ?_, fun hm => ?_⟩ <;> simp only [RcCtx.paramInfo] at hm
          <;> unfold RcCtx.paramMode at hm <;> (split at hm <;> (try split at hm) <;> cases hm)
      · rw [hset z hzp] at hz; exact hnoex z jz hz
    · intro z jz n e qs hz hm
      by_cases hzp : z = p.fvarId
      · subst hzp
        rw [hbind, RcCtx.set_same, Option.some.injEq] at hz
        subst hz
        simp only [RcCtx.paramInfo] at hm
        unfold RcCtx.paramMode at hm
        split at hm
        · grind
        · cases hm
      · rw [hset z hzp] at hz; exact hnoback z jz n e qs hz hm

/-- The frame at the entry of a function. -/
theorem FrameOk.params
    {σ : Heap.State} {E : List Addr} {ps : Array (Param .impure)} {pargs : List Impure.Val}
    {args : List Heap.Val}
    (hnd : (ps.toList.map (·.fvarId)).Nodup) (hargs : ArgsOk σ E ps.toList pargs args)
    (hheap : HeapOk S σ (E ++ ownedArgs ps.toList args)) (hty : Impure.Val.HasTys ps.toList pargs)
    : FrameOk S σ (Footprint σ (relevantArgs ps.toList args)) (paramsCtx ps)
      (Impure.ValEnv.empty.bindAll ps.toList pargs) (Heap.ValEnv.empty.bindAll ps.toList args) E :=
  FrameOk.bindArgs (Rv := relevantArgs ps.toList args)
    (fun v hv _ hr => .inl ⟨v, hv, hr⟩)
    hargs hty hnd
    (fun _ h => h)
    (FrameOk.empty hheap.of_append) (xs := []) ⟨List.nodup_nil, fun _ h => by simp at h⟩
    (fun _ _ h => by simp at h)
    (by simpa using hheap)
    (fun _ _ h => by cases h)
    (fun _ _ _ _ _ h => by cases h)

theorem ArgsOk.length {σ : Heap.State} {E : List Addr}
    : ∀ {ps : List (Param .impure)} {pvs : List Impure.Val} {vs : List Heap.Val},
      ArgsOk σ E ps pvs vs → pvs.length = ps.length ∧ vs.length = ps.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, _, _, h⟩ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff]; exact h.length
  | [], _ :: _, _, h
  | [], [], _ :: _, h
  | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h => by
    simp [ArgsOk] at h

end Lean.Compiler.LCNF.Sem
