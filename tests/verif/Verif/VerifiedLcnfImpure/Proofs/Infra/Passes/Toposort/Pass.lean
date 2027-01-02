module

public import Verif.VerifiedLcnfImpure.Passes.Toposort
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ForM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.HashMap
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Nodup
public import Std.Data.HashSet.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM

/-!
`toposortPass` succeeds on declarations with distinct names, keeps the `CompilerM` state, and
returns a permutation of its input (`ToposortSpec.toposortPass_run`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ToposortSpec

variable {pu : Purity}

/--
The invariant of the local state during the traversal, where `stack` lists the names of the
declarations whose `process` call is in progress: `order` consists of distinct declarations of
`decls`, and `seen` is the set of names of `order` and `stack`, which are disjoint.
-/
structure Inv (decls : Array (Decl pu)) (stack : List Name) (s : TopoState pu) : Prop where
  order_mem : ∀ d ∈ s.order, d ∈ decls
  order_nodup : (s.order.toList.map (·.name)).Nodup
  seen_iff : ∀ n, n ∈ s.seen ↔ n ∈ s.order.toList.map (·.name) ∨ n ∈ stack
  stack_disj : ∀ n ∈ stack, n ∉ s.order.toList.map (·.name)
  stack_nodup : stack.Nodup
  stack_mem : ∀ n ∈ stack, n ∈ decls.toList.map (·.name)

variable
  {decls : Array (Decl pu)} {st₀ : CompilerM.State} {stack L : List Name} {d : Decl pu} {f : Nat}

/--
The assertion of the traversal: the declarations map only contains declarations of `decls`, the
local state satisfies `Inv` for `stack`, the names `L` have been seen, and the `CompilerM` state is
`st₀`.
-/
def Asn (decls : Array (Decl pu)) (st₀ : CompilerM.State) (stack L : List Name)
    : TopoCtx pu → TopoState pu → CompilerM.Context → CompilerM.State → Prop := fun c s _ st =>
  (∀ (n : Name) d, c.declsMap[n]? = some d → d ∈ decls) ∧ Inv decls stack s ∧ (∀ n ∈ L, n ∈ s.seen)
    ∧ st = st₀

@[spec]
theorem getEnv_toposortM_spec
    {post : Environment → TopoCtx pu → TopoState pu → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun c s ctx st => post st.env c s ctx st⦄
      (getEnv : ToposortM pu Environment)
      ⦃post; epost⦄ := by
  vcgen [getEnv] with finish

@[spec]
theorem throwError_spec
    {α}
    (msg : MessageData)
    {post : α → TopoCtx pu → TopoState pu → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun _ _ _ _ => False⦄ (throwError msg : ToposortM pu α) ⦃post; epost⦄ :=
  ⟨fun _ _ _ _ h => h.elim⟩

theorem Asn.tail {x : Name} {c s ctx st} (h : Asn decls st₀ stack (x :: L) c s ctx st)
    : Asn decls st₀ stack L c s ctx st :=
  ⟨h.1, h.2.1, fun n hn => h.2.2.1 n (List.mem_cons_of_mem _ hn), h.2.2.2⟩

theorem Asn.cons_of_seen
    {x : Name} {c s ctx st} (h : Asn decls st₀ stack L c s ctx st) (hx : s.seen.contains x = true)
    : Asn decls st₀ stack (x :: L) c s ctx st := by
  refine ⟨h.1, h.2.1, fun n hn => ?_, h.2.2.2⟩
  rcases List.mem_cons.1 hn with rfl | hn
  · exact Std.HashSet.mem_iff_contains.2 hx
  · exact h.2.2.1 n hn

/-- An unseen declaration is not on the stack, so the stack is shorter than `decls`. -/
theorem Inv.length_lt
    {s : TopoState pu} (h : Inv decls stack s)
    (hd : d ∈ decls) (hs : ¬ s.seen.contains d.name = true)
    : stack.length < decls.size := by
  have hns : d.name ∉ stack := fun hn =>
    hs (Std.HashSet.mem_iff_contains.1 ((h.seen_iff _).2 (.inr hn)))
  have :=
    (List.nodup_cons.2
        ⟨hns, h.stack_nodup⟩).length_le_of_subset (l₂ := decls.toList.map (·.name)) fun n hn => by
      rcases List.mem_cons.1 hn with rfl | hn
      · exact List.mem_map_of_mem (Array.mem_def.1 hd)
      · exact h.stack_mem n hn
  simp at this
  omega

theorem Asn.enter
    {c s ctx st} (h : Asn decls st₀ stack L c s ctx st)
    (hd : d ∈ decls) (hs : ¬ s.seen.contains d.name = true)
    : Asn decls st₀ (d.name :: stack) L c { s with seen := s.seen.insert d.name } ctx st := by
  obtain ⟨hc, hi, hL, hst⟩ := h
  have hs' : d.name ∉ s.seen := fun h => hs (Std.HashSet.mem_iff_contains.1 h)
  refine ⟨
    hc,
    ⟨hi.order_mem, hi.order_nodup, fun n => ?_, fun n hn => ?_, ?_, fun n hn => ?_⟩,
    fun n hn => Std.HashSet.mem_insert.2 (.inr (hL n hn)),
    hst
  ⟩
  · rw [Std.HashSet.mem_insert, hi.seen_iff]
    simp only [beq_iff_eq, List.mem_cons]
    constructor
    · rintro (rfl | h | h) <;> simp_all
    · rintro (h | rfl | h) <;> simp_all
  · rcases List.mem_cons.1 hn with rfl | hn
    · exact fun h => hs' ((hi.seen_iff _).2 (.inl h))
    · exact hi.stack_disj n hn
  · exact List.nodup_cons.2 ⟨fun h => hs' ((hi.seen_iff _).2 (.inr h)), hi.stack_nodup⟩
  · rcases List.mem_cons.1 hn with rfl | hn
    · exact List.mem_map_of_mem (Array.mem_def.1 hd)
    · exact hi.stack_mem n hn

theorem Asn.leave {c s ctx st} (h : Asn decls st₀ (d.name :: stack) L c s ctx st) (hd : d ∈ decls)
    : Asn decls st₀ stack (d.name :: L) c { s with order := s.order.push d } ctx st := by
  obtain ⟨hc, hi, hL, hst⟩ := h
  have hdo := hi.stack_disj d.name (by simp)
  have hnd := List.nodup_cons.1 hi.stack_nodup
  refine ⟨
    hc,
    ⟨
      fun d' hd' => ?_,
      ?_,
      fun n => ?_,
      fun n hn => ?_,
      hnd.2,
      fun n hn => hi.stack_mem n (by simp [hn])
    ⟩,
    fun n hn => ?_,
    hst
  ⟩
  · rcases Array.mem_push.1 hd' with hd' | rfl
    · exact hi.order_mem d' hd'
    · exact hd
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.2 ⟨hi.order_nodup, by simp, by simp_all⟩
  · rw [hi.seen_iff]
    simp only [Array.toList_push, List.map_append, List.mem_append, List.mem_cons, List.map_cons,
      List.map_nil, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h) <;> simp_all
    · rintro ((h | h) | h) <;> simp_all
  · simp only [Array.toList_push, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hi.stack_disj n (by simp [hn]), fun h => hnd.1 (h ▸ hn)⟩
  · rcases List.mem_cons.1 hn with rfl | hn
    · exact (hi.seen_iff _).2 (.inr (by simp))
    · exact hL n hn

theorem visitConst_spec
    (hp : ∀ d,
      d ∈ decls
        → ⦃Asn decls st₀ stack L⦄ toposort.process d f ⦃fun _ => Asn decls st₀ stack (d.name :: L)⦄)
    (n : Name)
    : ⦃Asn decls st₀ stack L⦄ toposort.visitConst n f ⦃fun _ => Asn decls st₀ stack L⦄ := by
  unfold toposort.visitConst
  vcgen
  case vc1 => exact Asn.tail ‹_›
  case vc2 => rename_i h _ hd; exact h.1 _ _ hd

theorem visitConsts_spec
    (hv : ∀ n, ⦃Asn decls st₀ stack L⦄ toposort.visitConst n f ⦃fun _ => Asn decls st₀ stack L⦄)
    (c : Code pu)
    : ⦃Asn decls st₀ stack L⦄ toposort.visitConsts c f ⦃fun _ => Asn decls st₀ stack L⦄ := by
  unfold toposort.visitConsts
  vcgen

theorem process_spec (f : Nat)
    : ∀ d stack L,
      d ∈ decls → decls.size ≤ f + stack.length
        → ⦃Asn decls st₀ stack L⦄
          toposort.process d f
          ⦃fun _ => Asn decls st₀ stack (d.name :: L)⦄ := by
  induction f with
  | zero =>
    intro d stack L hd hf
    unfold toposort.process
    vcgen
    case vc1 => exact Asn.cons_of_seen ‹_› ‹_›
    case vc2 => rename_i h hs; have := h.2.1.length_lt hd hs; omega
  | succ f ih =>
    intro d stack L hd hf
    have hvc :=
      visitConst_spec (decls := decls) (st₀ := st₀) (f := f) (stack := d.name :: stack) (L := L)
        (fun d' hd' => ih d' (d.name :: stack) L hd' (by simp; omega))
    have hfor
        : ∀ c : Code pu,
          ⦃Asn decls st₀ (d.name :: stack) L⦄
          c.forM (toposort.visitConsts · f)
          ⦃fun _ => Asn decls st₀ (d.name :: stack) L⦄ :=
      Code.forM_inv _ _ _ fun c => visitConsts_spec hvc c
    have hval := DeclValue.forCodeM_inv _ _ _ hfor d.value
    unfold toposort.process
    vcgen
    case vc1 => exact Asn.cons_of_seen ‹_› ‹_›
    case vc2 => exact Asn.enter ‹_› hd ‹_›
    all_goals exact Asn.leave ‹_› hd

theorem forM_process_spec
    {decls : Array (Decl pu)} {st₀ : CompilerM.State} {f : Nat} (hf : decls.size ≤ f)
    : ∀ (l : List (Decl pu)) (L : List Name),
      (∀ d ∈ l, d ∈ decls)
        → ⦃Asn decls st₀ [] L⦄
          l.forM (toposort.process · f)
          ⦃fun _ => Asn decls st₀ [] (l.reverse.map (·.name) ++ L)⦄
  | [], L, _ => by
    simp only [List.reverse_nil, List.map_nil, List.nil_append]
    exact Triple.pure _ PartialOrder.rel_refl
  | d :: l, L, h => by
    simp only [List.forM]
    have h1 := process_spec (st₀ := st₀) f d [] L (h d (by simp)) (by simpa)
    have h2 := forM_process_spec (st₀ := st₀) hf l (d.name :: L) (fun d hd => h d (by simp [hd]))
    have : (d :: l).reverse.map (·.name) ++ L = l.reverse.map (·.name) ++ d.name :: L := by simp
    rw [this]
    exact Triple.bind _ _ _ h1 fun _ => h2

theorem go_spec
    : ⦃Asn decls st₀ [] []⦄
      toposort.go decls decls.size
      ⦃fun _ => Asn decls st₀ [] (decls.toList.reverse.map (·.name))⦄ := by
  have :=
    forM_process_spec (st₀ := st₀) (Nat.le_refl _) decls.toList [] fun d hd => by simpa using hd
  rw [List.append_nil] at this
  unfold toposort.go
  rcases decls with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  exact this

theorem wp_apply
    {α} (x : ToposortM pu α) (post : α → TopoCtx pu → TopoState pu → CompilerM.Assn)
    (epost : Exception → Prop) (r : TopoCtx pu) (s : TopoState pu) (ctx : CompilerM.Context)
    (st : CompilerM.State)
    : wp x post epost r s ctx st
      ↔ match x r s ctx st with
        | .ok ((a, s'), st') => post a r s' ctx st'
        | .error e => epost e := by
  rw [ReaderT.wp_apply_eq, StateTCompilerM.wp_apply]
  simp only [ReaderT.run]
  split <;> simp_all

theorem triple_iff
    {α} {x : ToposortM pu α} {P : TopoCtx pu → TopoState pu → CompilerM.Assn}
    {Q : α → TopoCtx pu → TopoState pu → CompilerM.Assn} {E : Exception → Prop}
    : ⦃P⦄ x ⦃Q; E⦄
      ↔ ∀ r s ctx st,
        P r s ctx st
          → match x r s ctx st with
            | .ok ((a, s'), st') => Q a r s' ctx st'
            | .error e => E e := by
  rw [Triple.iff]
  exact forall_congr' fun r =>
    forall_congr' fun s =>
      forall_congr' fun ctx => forall_congr' fun st => imp_congr_right fun _ => wp_apply ..

theorem Asn.init (hnd : (decls.toList.map (·.name)).Nodup) {ctx : CompilerM.Context}
    : Asn decls st₀ [] [] ⟨.ofArray <| decls.map fun d => (d.name, d)⟩
      ⟨.emptyWithCapacity decls.size, .emptyWithCapacity decls.size⟩ ctx st₀ := by
  refine ⟨fun n d h => ?_, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩, by simp, rfl⟩
  rw [Std.HashMap.getElem?_ofArray_eq_some_iff (by simpa [Function.comp_def] using hnd)] at h
  obtain ⟨d', hd', heq⟩ := Array.mem_map.1 h
  cases heq
  exact hd'

theorem Asn.final
    (hnd : (decls.toList.map (·.name)).Nodup)
    {c s ctx st} (h : Asn decls st₀ [] (decls.toList.reverse.map (·.name)) c s ctx st)
    : st = st₀ ∧ s.order.toList.Perm decls.toList := by
  obtain ⟨-, hi, hL, hst⟩ := h
  refine ⟨
    hst,
    List.perm_of_nodup_map hi.order_nodup hnd
      (fun d hd => Array.mem_toList_iff.2 (hi.order_mem d (Array.mem_toList_iff.1 hd)))
      fun d hd => ?_
  ⟩
  have := (hi.seen_iff d.name).1 (hL d.name (by simpa using List.mem_map_of_mem hd))
  simpa using this

theorem toposort_spec (hnd : (decls.toList.map (·.name)).Nodup)
    : ⦃fun _ st => st = st₀⦄
      toposort decls
      ⦃fun r _ st => st = st₀ ∧ r.toList.Perm decls.toList⦄ := by
  rw [CompilerM.triple_iff]
  rintro ctx st rfl
  have h :=
    triple_iff.1 (go_spec (decls := decls) (st₀ := st)) ⟨.ofArray <| decls.map fun d => (d.name, d)⟩
      ⟨.emptyWithCapacity decls.size, .emptyWithCapacity decls.size⟩ ctx st (Asn.init hnd)
  unfold toposort
  simp only [ReaderT.run, StateT.run]
  split at h
  · rename_i heq
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, heq, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    exact Asn.final hnd h
  · grind

theorem toposortDecls_spec (hnd : (decls.toList.map (·.name)).Nodup)
    : ⦃fun _ st => st = st₀⦄
      toposortDecls decls
      ⦃fun r _ st => st = st₀ ∧ r.toList.Perm decls.toList⦄ :=
  toposort_spec hnd

/-- `toposortPass` succeeds, keeps the state, and permutes the declarations. -/
theorem toposortPass_run
    {decls : Array (Decl .impure)} (hnd : (decls.toList.map (·.name)).Nodup)
    (ctx : CompilerM.Context) (s : CompilerM.State)
    : ∃ decls',
      toposortPass.run decls ctx s = .ok (decls', s) ∧ decls'.toList.Perm decls.toList := by
  obtain ⟨decls', _, h, rfl, hp⟩ :=
    CompilerM.run_of_triple (toposortDecls_spec (st₀ := s) hnd) (ctx := ctx) (s := s) rfl
  exact ⟨decls', h, hp⟩

theorem toposortPass_run_eq
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : toposortPass.run decls ctx s = .ok (decls', s'))
    (hnd : (decls.toList.map (·.name)).Nodup)
    : s' = s ∧ decls'.toList.Perm decls.toList := by
  obtain ⟨decls'', h, hp⟩ := toposortPass_run hnd ctx s
  rw [hrun] at h
  cases h
  exact ⟨rfl, hp⟩

end Lean.Compiler.LCNF.ToposortSpec
