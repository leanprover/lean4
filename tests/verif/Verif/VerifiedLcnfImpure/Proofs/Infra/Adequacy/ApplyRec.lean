module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.ApplySteps
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Simulation of `lean_apply_n` on held values (`Held`). -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Heap (DecRef DecAll)

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ : Heap.State} {R : List Heap.Val} {E E' U : List Addr}

/-- A call through a closure with the held arguments `vs`, keeping `rest` for later. -/
theorem call_held
    {Δp : Impure.Env}
    (hcs : ∀ c, consts c → S.params c = some #[])
    {σ₁ : Heap.State} {f : Name} {ps : Array (Param .impure)} {vs rest : List Heap.Val}
    {pvs : List Impure.Val} {t : Impure.Trace} {P' : Impure.Post} {K : Heap.Post}
    (hh : Held S consts G Init σ₀ R E E' U σ₁ (vs ++ rest)) (hps : S.params f = some ps)
    (hcl : S.ObjConv f ∧ borrowedDerived f = none) (hvs : vs ≠ [])
    (htys : Impure.Val.HasTys ps.toList pvs) (hΔ : Δp f pvs t P') (hreps : ObjsRep σ₁ pvs vs)
    (hK : ∀ t' r σ₂,
      Held S consts G Init σ₀ R E E' U σ₂ (r :: rest)
        → (∃ pr, P' t' pr ∧ (∀ rt, S.ret f = some rt → pr.HasTy rt)
          ∧ (∀ rl, S.resultLayout f = some rl → pr.HasResultLayout rl) ∧ ValRep σ₂ pr r)
        → Preserve σ₁ σ₂ E'
        → (∀ t ∈ U, σ₂.heap t = σ₁.heap t ∧ ∀ v ∈ r :: rest, ¬ σ₂.Reaches v t)
        → (∀ v ∈ rest, σ₁.Keeps σ₂ v)
        → (∀ s ∈ E', ∀ b, σ₂.Reaches (.ptr s) b → σ₁.Reaches (.ptr s) b)
        → K (t ++ t') (.single r) σ₂)
    : Heap.Call S (Heap.ofImpure S consts G Init Δp) f vs t σ₁ K := by
  have hokL : HeapOk S σ₁ (E' ++ rest.flatMap Heap.Val.addrs ++ vs.flatMap Heap.Val.addrs) :=
    hh.heap.perm (List.perm_iff_count.2 fun c => by
      simp only [List.flatMap_append, List.count_append]; omega)
  have hokR : HeapOk S σ₁ (E' ++ rest.flatMap Heap.Val.addrs) := hokL.of_append
  refine call_closure hcs (E' := E' ++ rest.flatMap Heap.Val.addrs) (U := U) hps hcl hvs htys
    hΔ hreps
    (fun v hv => hh.obj v (List.mem_append_left _ hv))
    hokL
    (fun x hx => List.mem_append_left _ (hh.sub x hx))
    hh.foot hh.glob hh.pres
    (fun v hv => hh.reach v (List.mem_append_left _ hv))
    ?_
    fun t' r σ₂ hr => ?_
  · intro t ht
    obtain ⟨-, ⟨d, hd⟩, hn⟩ := hh.utok t ht
    exact ⟨
      by simp [hd],
      (fun ⟨d', hd'⟩ => by rw [hd] at hd'; cases hd'),
      fun v hv => hn v (List.mem_append_left _ hv)
    ⟩
  have hback
      : ∀ s ∈ E' ++ rest.flatMap Heap.Val.addrs, ∀ b,
        σ₂.Reaches (.ptr s) b → σ₁.Reaches (.ptr s) b := fun s hs b hrb =>
    Heap.State.Reaches.back hokR hr.pres (.of_mem hs (hokR.handles s hs)) hrb
  have hbackv : ∀ v ∈ rest, ∀ b, σ₂.Reaches v b → σ₁.Reaches v b := fun v hv b hrb => by
    obtain ⟨x, rfl⟩ := hrb.isPtr
    exact hback x (List.mem_append_right _ (mem_addrs_of_mem hv rfl)) b hrb
  have hrn : ∀ t ∈ U, ∀ v ∈ r :: rest, ¬ σ₂.Reaches v t := by
    intro t ht v hv hrt
    rcases List.mem_cons.1 hv with rfl | hv
    · obtain ⟨x, rfl⟩ := hrt.isPtr
      exact (hr.untouched t ht).2 x rfl hrt
    · exact (hh.utok t ht).2.2 v (List.mem_append_right _ hv) (hbackv v hv t hrt)
  refine hK t' r σ₂
    ⟨
      hr.heap.perm (List.perm_iff_count.2 fun c => by
        simp only [List.flatMap_cons, List.count_append]; omega),
      hh.sub,
      hr.foot,
      hr.glob,
      hr.pres₀,
      fun v hv b hrb => ?_,
      fun t ht => ?_,
      fun v hv => ?_
    ⟩
    hr.val (hr.pres.mono fun x hx => List.mem_append_left _ hx)
    (fun t ht => ⟨(hr.untouched t ht).1, hrn t ht⟩)
    (keeps_of_handles hr.pres)
    (fun s hs => hback s (List.mem_append_left _ hs))
  · rcases List.mem_cons.1 hv with rfl | hv
    · obtain ⟨x, rfl⟩ := hrb.isPtr
      exact hr.foot.reaches hr.heap (hr.fp x rfl) hrb
    · rcases hh.reach v (List.mem_append_right _ hv) b (hbackv v hv b hrb) with h | ⟨d, hd⟩
      · exact .inl h
      · exact .inr ⟨d, hr.pres.2.1 b d hd⟩
  · obtain ⟨h1, ⟨d, hd⟩, -⟩ := hh.utok t ht
    exact ⟨h1, ⟨d, ((hr.untouched t ht).1).trans hd⟩, hrn t ht⟩
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact hr.obj
    · exact hh.obj v (List.mem_append_right _ hv)

/-- Under-application: the new closure holds the fixed arguments and the arguments. -/
theorem under_held
    {σ : Heap.State} {a : Addr} {rc arity : Nat} {f : Name} {ys args : List Heap.Val}
    {pfixed pargs : List Impure.Val} {t : Impure.Trace} {Kp : Impure.Post} {K : Heap.Post}
    (hh : Held S consts G Init σ₀ R E E' U σ (.ptr a :: args))
    (ha : σ.heap a = some ⟨rc, .clo f arity ys⟩) (hys : ObjsRep σ pfixed ys)
    (hargs : ObjsRep σ pargs args) (hKp : Kp t (.clo f arity (pfixed ++ pargs)))
    (hK : ∀ r σ', ApplyPost S consts G Init σ₀ R E E' U σ Kp t r σ' → K t (.single r) σ')
    : Heap.FixArgs a args t σ K := by
  simp only [Heap.FixArgs, ha, Option.Holds_bind, Option.Holds_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨hh.heap.exists_free, fun b hb => ?_⟩
  have hne : ∀ c, (σ.heap c).isSome → c ≠ b := by rintro c hc rfl; simp [hb] at hc
  have hset
      : ∀ {o : Heap.Obj} c, (σ.heap c).isSome → (σ.set b o).heap c = σ.heap c := fun c hc => by
    simp [hne c hc]
  have hsub := hh.clo_sub ha
  have hcl : S.ObjConv f ∧ borrowedDerived f = none := hh.heap.cloOk ha
  have hback
      : ∀ s ∈ E' ++ (Heap.Val.ptr a :: args).flatMap Heap.Val.addrs, ∀ x,
        (σ.set b ⟨1, .clo f arity (ys ++ args)⟩).Reaches (.ptr s) x → σ.Reaches (.ptr s) x :=
    fun s hs x hr => hr.of_set_fresh hh.heap hb (hh.heap.live_of_mem hs)
  have hbackv
      : ∀ v ∈ Heap.Val.ptr a :: args, ∀ x,
        (σ.set b ⟨1, .clo f arity (ys ++ args)⟩).Reaches v x → σ.Reaches v x := fun v hv x hr => by
    obtain ⟨y, rfl⟩ := hr.isPtr
    exact hback y (List.mem_append_right _ (mem_addrs_of_mem hv rfl)) x hr
  have hpa : ∀ L, Preserve σ (σ.set b ⟨1, .clo f arity (ys ++ args)⟩) L := fun _ =>
    Preserve.alloc hb
  have hh' : Held S consts G Init σ₀ R E E' U (σ.set b ⟨1, .clo f arity (ys ++ args)⟩)
      (.ptr a :: args) := by
    refine ⟨
      (hh.heap.alloc_zombie (d := .clo f arity (ys ++ args)) hb hcl).1,
      hh.sub,
      hh.foot.of_set (hh.foot.fresh hb) fun c hc => ?_,
      GlobalsOk.preserve hh.heap hh.glob (hpa _),
      hh.pres.trans (hpa _),
      fun v hv x hr => ?_,
      fun t ht => ?_,
      hh.obj
    ⟩
    · obtain ⟨-, h2, w, hw, hwr⟩ := hsub _ hc
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h2 c rfl)
      exact hh.reach w hw c (hwr c (.refl ho))
    · rcases hh.reach v hv x (hbackv v hv x hr) with h | ⟨d, hd⟩
      · exact .inl h
      · exact .inr ⟨d, (hpa []).2.1 x d hd⟩
    · obtain ⟨h1, ⟨d, hd⟩, hn⟩ := hh.utok t ht
      exact ⟨h1, ⟨d, by rw [hset t (by simp [hd]), hd]⟩, fun v hv hr => hn v hv (hbackv v hv t hr)⟩
  have ha' : (σ.set b ⟨1, .clo f arity (ys ++ args)⟩).heap a = some ⟨rc, .clo f arity ys⟩ := by
    rw [hset a (by simp [ha]), ha]
  have hcons' : if rc = 1 then K t (.single (.ptr b)) ((σ.set b ⟨1, .clo f arity (ys ++ args)⟩).free a)
      else ∃ σ₁ σ₂,
        (σ.set b ⟨1, .clo f arity (ys ++ args)⟩).incAll? ys = some σ₁ ∧ DecRef σ₁ a σ₂
          ∧ K t (.single (.ptr b)) σ₂ := by
    refine consume_held hh' ha' fun σ₁ hh₁ hp₁ hut₁ hk₁ hch₁ => ?_
    have hnb : ∀ v ∈ ys ++ args, ¬ σ.Reaches v b := fun v _ hr => by
      have := hr.target; rw [hb] at this; cases this
    have hb₁ : σ₁.heap b = some ⟨1, .clo f arity (ys ++ args)⟩ := by
      rw [hch₁.outside b fun hr => by
        have := (hbackv _ List.mem_cons_self b hr).target; rw [hb] at this; cases this]
      simp
    have hnl : ¬ σ₁.LiveFrom (E' ++ (ys ++ args).flatMap Heap.Val.addrs) b := by
      rintro ⟨s, hs, hr⟩
      have hr' := hch₁.reaches hr
      have hsl : σ.LiveFrom (E' ++ (Heap.Val.ptr a :: args).flatMap Heap.Val.addrs) s := by
        rcases List.mem_append.1 hs with hs | hs
        · exact hh.heap.live_of_mem (List.mem_append_left _ hs)
        · obtain ⟨-, h2, w, hw, hwr⟩ := hsub _ (Heap.Val.mem_flatMap_addrs.1 hs)
          obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h2 s rfl)
          have hws := hwr s (.refl ho)
          obtain ⟨y, rfl⟩ := hws.isPtr
          exact ⟨y, List.mem_append_right _ (mem_addrs_of_mem hw rfl), hws⟩
      have := (hr'.of_set_fresh hh.heap hb hsl).target
      rw [hb] at this
      cases this
    have hok₁ :=
      hh₁.heap.adopt hb₁ hnl hh₁.obj fun hm => by
        obtain ⟨-, h2, -⟩ := hsub _ hm
        have := h2 b rfl
        rw [hb] at this
        cases this
    have hreachb : ∀ x, σ₁.Reaches (.ptr b) x → x = b ∨ ∃ v ∈ ys ++ args, σ₁.Reaches v x := by
      intro x hr
      cases hr with
      | refl _ => exact .inl rfl
      | child ho hc hr' =>
        rw [hb₁] at ho
        cases ho
        exact .inr ⟨_, hc, hr'⟩
    refine hK (.ptr b) σ₁ ⟨
      ⟨
        by simpa [Heap.Val.addrs] using hok₁,
        hh₁.sub,
        hh₁.foot,
        hh₁.glob,
        hh₁.pres,
        fun v hv x hr => ?_,
        fun t ht => ?_,
        by simp [Heap.Val.isObj]
      ⟩,
      ⟨
        _,
        hKp,
        .inr ⟨
          ys ++ args,
          ⟨b, 1, rfl, hb₁⟩,
          ObjsRep.frame _ _
            (ObjsRep.append (ObjsRep.frame _ _ hys fun _ _ => Heap.State.Keeps.of_fresh hb _)
              (ObjsRep.frame _ _ hargs fun _ _ => Heap.State.Keeps.of_fresh hb _))
            hk₁
        ⟩
      ⟩,
      (hpa E').trans hp₁,
      fun t ht => by
        obtain ⟨-, ⟨d, hd⟩, -⟩ := hh.utok t ht
        rw [hut₁ t ht, hset t (by simp [hd])]
    ⟩
    · rw [List.mem_singleton.1 hv] at hr
      rcases hreachb x hr with rfl | ⟨w, hw, hwr⟩
      · exact .inl (hh.foot.fresh hb)
      · exact hh₁.reach w hw x hwr
    · obtain ⟨h1, h2, hn⟩ := hh₁.utok t ht
      refine ⟨h1, h2, fun v hv hr => ?_⟩
      rw [List.mem_singleton.1 hv] at hr
      rcases hreachb t hr with rfl | ⟨w, hw, hwr⟩
      · obtain ⟨-, ⟨d, hd⟩, -⟩ := hh.utok t ht
        rw [hb] at hd
        cases hd
      · exact hn w hw hwr
  by_cases hrc : rc = 1
  · simp only [hrc, ne_eq, not_true_eq_false, ↓reduceIte, Option.Holds_some] at hcons' ⊢
    exact hcons'
  · simp only [hrc, ne_eq, not_false_eq_true, ↓reduceIte, Option.Holds_bind, Option.Holds_some]
      at hcons' ⊢
    obtain ⟨σ₁, σ₂, hinc, hdec, hk⟩ := hcons'
    exact ⟨σ₁, hinc, σ₂, hdec, hk⟩

theorem applyExact_of_consume
    {Δ : Heap.Env} {a : Addr} {rc arity : Nat} {f : Name} {ys args : List Heap.Val}
    {t : Impure.Trace} {σ : Heap.State} {K : Heap.Post}
    (ha : σ.heap a = some ⟨rc, .clo f arity ys⟩)
    (h : if rc = 1 then Heap.Call S Δ f (ys ++ args) t (σ.free a) (fun t' rv σ => rv.IsSingle ∧ K t' rv σ)
      else ∃ σ₁ σ₂,
        σ.incAll? ys = some σ₁ ∧ DecRef σ₁ a σ₂
          ∧ Heap.Call S Δ f (ys ++ args) t σ₂ (fun t' rv σ => rv.IsSingle ∧ K t' rv σ))
    : Heap.ApplyExact S Δ a args t σ K := by
  simp only [Heap.ApplyExact, ha, Option.Holds_bind, Option.some.injEq, exists_eq_left']
  by_cases hrc : rc = 1 <;> simp only [hrc, ↓reduceIte, Option.Holds_pure] at h ⊢ <;> exact h

theorem take_ne_nil {ys args : List Heap.Val} {k : Nat} (hk : k ≠ 0) (hargs : args ≠ [])
    : ys ++ args.take k ≠ [] := by
  intro h
  have h1 := congrArg List.length h
  have h2 : args.length ≠ 0 := fun h0 => hargs (List.eq_nil_of_length_eq_zero h0)
  simp only [List.length_append, List.length_take, List.length_nil] at h1
  omega

theorem mem_of_mem_take_append
    {ys args : List Heap.Val} {k : Nat} {v : Heap.Val} (hv : v ∈ ys ++ args.take k)
    : v ∈ ys ++ args := by
  grind

/-- `lean_apply_n` on held values simulates `Impure.Apply`. -/
theorem apply_sim {Δp : Impure.Env} (hcs : ∀ c, consts c → S.params c = some #[])
    : ∀ (n : Nat) {σ : Heap.State} {fn : Heap.Val} {args : List Heap.Val} {pfn : Impure.Val}
        {pargs : List Impure.Val} {t : Impure.Trace} {Kp : Impure.Post} {K : Heap.Post},
      args.length < n → Held S consts G Init σ₀ R E E' U σ (fn :: args) → ValRep σ pfn fn
        → ObjsRep σ pargs args → Impure.Apply S Δp pfn pargs t Kp
        → (∀ t' r σ', ApplyPost S consts G Init σ₀ R E E' U σ Kp t' r σ' → K t' (.single r) σ')
        → Heap.Apply S (Heap.ofImpure S consts G Init Δp) fn args t σ K
  | 0, _, _, _, _, _, _, _, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, σ, fn, args, pfn, pargs, t, Kp, K, hn, hh, hfn, hargs, hwp, hK => by
    have hcases : pfn = .erased ∨ ∃ f arity pfixed, pfn = .clo f arity pfixed := by
      cases pfn with
      | erased => exact .inl rfl
      | clo f arity pfixed => exact .inr ⟨f, arity, pfixed, rfl⟩
      | _ => rw [Impure.Apply.eq_def] at hwp; split at hwp <;> exact hwp.elim
    rcases hcases with rfl | ⟨f, arity, pfixed, rfl⟩
    · rw [Impure.Apply.eq_def] at hwp
      have hpne : pargs.isEmpty = false := by
        cases h : pargs.isEmpty
        · rfl
        · simp [h] at hwp
      simp only [hpne, Bool.false_eq_true, ↓ reduceIte] at hwp
      have hargsne : args ≠ [] := fun h => by
        have hl := hargs.length
        subst h
        cases pargs <;> simp at hpne hl
      have hall : args.all (·.isObj) = true :=
        List.all_eq_true.2 fun v hv => hh.obj v (List.mem_cons_of_mem _ hv)
      rcases hfn with ⟨_, h, _⟩ | hfn
      · cases h
      simp only [ObjRep] at hfn
      subst hfn
      have hok : HeapOk S σ (E' ++ args.flatMap Heap.Val.addrs) := by
        simpa [Heap.Val.addrs, Heap.Val.erased] using hh.heap
      obtain ⟨σ', hdec⟩ := DecAll.exists hok fun v hv => hh.obj v (List.mem_cons_of_mem _ hv)
      obtain ⟨hok', hpres', -⟩ := DecAll.spec hok hdec
      have hchg := DecAll.changes hdec
      have hfoot' : FootOk σ₀ σ' R :=
        hh.foot.changes (fun b ⟨v, hv, hrb⟩ => hh.reach v (List.mem_cons_of_mem _ hv) b hrb) hchg
      have hunt : ∀ u ∈ U, σ'.heap u = σ.heap u := fun u hu => by
        obtain ⟨-, -, hnr⟩ := hh.utok u hu
        exact hchg.2 u fun ⟨v, hv, hru⟩ => hnr v (List.mem_cons_of_mem _ hv) hru
      rw [Heap.Apply.eq_def]
      simp only [List.isEmpty_iff, hargsne, hall, Bool.not_true, Bool.false_eq_true, or_self,
        ↓ reduceIte]
      refine ⟨σ', hdec, hK t .erased σ' ⟨?_, ⟨.erased, hwp, .inr rfl⟩, hpres', hunt⟩⟩
      exact {
        heap := by simpa [Heap.Val.addrs, Heap.Val.erased] using hok'
        sub := hh.sub
        foot := hfoot'
        glob := hh.glob.preserve hok.of_append hpres'
        pres := hh.pres.trans (hpres'.mono hh.sub)
        reach := fun v hv b hrb => by
          simp only [List.mem_singleton] at hv
          subst hv
          obtain ⟨_, h⟩ := hrb.isPtr; cases h
        utok := fun u hu => by
          obtain ⟨huE, ⟨d, hd⟩, -⟩ := hh.utok u hu
          refine ⟨huE, ⟨d, (hunt u hu).trans hd⟩, fun v hv hru => ?_⟩
          simp only [List.mem_singleton] at hv
          subst hv
          obtain ⟨_, h⟩ := hru.isPtr; cases h
        obj := fun v hv => by simp only [List.mem_singleton] at hv; subst hv; rfl
      }
    rw [Impure.Apply.eq_def] at hwp
    have hpne : pargs.isEmpty = false := by
      cases h : pargs.isEmpty
      · rfl
      · simp [h] at hwp
    simp only [hpne, Bool.false_eq_true, ↓ reduceIte] at hwp
    obtain ⟨⟨ps, hclo, hsize⟩, hrest⟩ := hwp
    rcases hfn with ⟨sv, hsv, -⟩ | hfn
    · cases hsv
    simp only [ObjRep] at hfn
    obtain ⟨ys, ⟨a, rc, rfl, ha⟩, hys⟩ := hfn
    have hcl : S.ObjConv f ∧ borrowedDerived f = none := hh.heap.cloOk ha
    have hl1 := hys.length
    have hl2 := hargs.length
    rw [hl1, hl2] at hrest
    have hrem0 : arity - ys.length ≠ 0 := fun h0 => by simp only [h0, ↓ reduceIte] at hrest
    simp only [hrem0, ↓ reduceIte] at hrest
    have hargsne : args ≠ [] := fun h => by
      subst h
      cases pargs
      · simp at hpne
      · simp at hl2
    have hall : args.all (·.isObj) = true :=
      List.all_eq_true.2 fun v hv => hh.obj v (List.mem_cons_of_mem _ hv)
    have hlt : ys.length < arity := by omega
    have hcons : Held S consts G Init σ₀ R E E' U σ (.ptr a :: args) := hh
    rw [Heap.Apply.eq_def]
    simp only [List.isEmpty_iff, hargsne, hall, Bool.not_true, Bool.false_eq_true, or_self,
      ↓ reduceIte, ha]
    refine ⟨hcl.1, ?_⟩
    rw [ite_eq_left hlt]
    by_cases hEq : arity = ys.length + args.length
    · rw [ite_eq_left hEq]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hrest
      obtain ⟨htys, P', hΔ, hP'⟩ := hrest
      refine applyExact_of_consume ha (consume_held hcons ha fun σ₁ hh₁ hp₁ hut₁ hk₁ _ => ?_)
      refine call_held hcs (rest := []) (by rw [List.append_nil]; exact hh₁) hclo hcl
        (fun h => hargsne (List.append_eq_nil_iff.1 h).2)
        (htys ps hclo) hΔ (ObjsRep.frame _ _ (ObjsRep.append hys hargs) hk₁)
        fun t' r σ₂ hh₂ hval hp₂ hut₂ _ _ =>
          ⟨trivial, hK _ r σ₂ ⟨
            hh₂,
            ?_,
            hp₁.trans hp₂,
            fun t ht => ((hut₂ t ht).1).trans (hut₁ t ht)
          ⟩⟩
      obtain ⟨pr, hpr, hty, hrl, hrep⟩ := hval
      exact ⟨pr, hP' t' pr hpr hty hrl, hrep⟩
    rw [ite_eq_right hEq]
    by_cases hOver : arity < ys.length + args.length
    · rw [ite_eq_left hOver]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hrest
      obtain ⟨htys, P', hΔ, hP'⟩ := hrest
      specialize htys ps hclo
      have hsplit
          : ys ++ args = (ys ++ args.take (arity - ys.length)) ++ args.drop (arity - ys.length) := by
        rw [List.append_assoc, List.take_append_drop]
      have hdlen : (args.drop (arity - ys.length)).length < n := by
        simp only [List.length_drop]; omega
      have hpdrop : ObjsRep σ (pargs.drop (arity - ys.length)) (args.drop (arity - ys.length)) :=
        hargs.drop _
      have hreps : ObjsRep σ (pfixed ++ pargs.take (arity - ys.length))
          (ys ++ args.take (arity - ys.length)) :=
        ObjsRep.append hys (hargs.take _)
      have hne' := take_ne_nil (ys := ys) hrem0 hargsne
      have hover : Heap.ApplyExact S (Heap.ofImpure S consts G Init Δp) a
          (args.take (arity - ys.length)) t σ (fun t' (newF : Heap.RetVal) σ' => Option.Holds do
            let .single newF := newF | none
            Heap.Apply S (Heap.ofImpure S consts G Init Δp) newF
              (args.drop (arity - ys.length)) t' σ' K) := by
        refine applyExact_of_consume ha (consume_held hcons ha fun σ₁ hh₁ hp₁ hut₁ hk₁ _ => ?_)
        refine call_held hcs (by rw [← hsplit]; exact hh₁) hclo hcl hne' htys hΔ
          (ObjsRep.frame _ _ hreps fun v hv => hk₁ v (mem_of_mem_take_append hv))
          fun t' r σ₂ hh₂ hval hp₂ hut₂ hk₂ _ => ?_
        obtain ⟨pr, hpr, hty, hrl, hrep⟩ := hval
        exact ⟨trivial, apply_sim hcs n hdlen hh₂ hrep
          (ObjsRep.frame _ _
            (ObjsRep.frame _ _ hpdrop fun v hv =>
              hk₁ v (List.mem_append_right _ (List.mem_of_mem_drop hv)))
            hk₂)
          (hP' t' pr hpr hty hrl)
          fun t'' r' σ' hpost =>
            hK t'' r' σ'
              (hpost.trans (hp₁.trans hp₂) fun t ht =>
                ((hut₂ t ht).1).trans (hut₁ t ht))⟩
      split
      · exact hover
      · rw [Heap.Apply_take_exact ha hcl.1 hall hlt hOver]
        exact hover
    · rw [ite_eq_right hOver]
      rw [ite_eq_left (by omega)] at hrest
      exact under_held hcons ha hys hargs hrest (hK t)

end

end Lean.Compiler.LCNF.Sem
