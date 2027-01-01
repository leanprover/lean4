module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimJmpReset
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Heap facts for `let c := isShared x; cases c`: an object with count one whose reference `x` holds
has no other reference, so that `x` holds the only one and no other variable points to it.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- The value of a ghost of `L` is that of its field, and other variables keep theirs. -/
def ghostVals {α : Type} (L : List (FVarId × Nat)) (f : Nat → Option α) (ρ : FVarId → Option α)
    : FVarId → Option α := fun y =>
  match L.find? (·.1 = y) with
  | some e => f e.2
  | none => ρ y

theorem ghostVals_of_mem
    {α : Type} {L : List (FVarId × Nat)} {f : Nat → Option α} {ρ : FVarId → Option α}
    (hnd : (L.map (·.1)).Nodup)
    {y : FVarId} {k : Nat} (h : (y, k) ∈ L)
    : ghostVals L f ρ y = f k := by
  unfold ghostVals
  cases hf : L.find? (·.1 = y) with
  | none =>
    have := List.find?_eq_none.1 hf (y, k) h
    simp at this
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hey : e.1 = y := by simpa using List.find?_some hf
    have := List.eq_of_nodup_map (f := (·.1)) hnd he h hey
    subst this
    rfl

theorem ghostVals_of_not_mem
    {α : Type} {L : List (FVarId × Nat)} {f : Nat → Option α} {ρ : FVarId → Option α} {y : FVarId}
    (h : y ∉ L.map (·.1))
    : ghostVals L f ρ y = ρ y := by
  grind [ghostVals]

theorem ObjsRep.getElem {σ : Heap.State}
    : ∀ {ps : List Impure.Val} {vs : List Heap.Val},
      ObjsRep σ ps vs → ∀ k (h1 : k < ps.length) (h2 : k < vs.length), ObjRep σ ps[k] vs[k]
  | p :: ps, v :: vs, ⟨h, hs⟩, 0, _, _ => h
  | p :: ps, v :: vs, ⟨_, hs⟩, k + 1, h1, h2 =>
    ObjsRep.getElem hs k (by simpa using h1) (by simpa using h2)
  | [], [], _, _, h1, _ => by simp at h1

theorem List.perm_flatMap_append {α β : Type} (l : List α) (f g : α → List β)
    : (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem List.flatMap_ite_nil
    {α β : Type} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → List β)
    : l.flatMap (fun y => if p y then g y else [])
      = (l.filter fun y => decide (p y)).flatMap g := by
  induction l with
  | nil => rfl
  | cons y l ih => by_cases h : p y <;> simp [h, ih]

theorem FVarId.exists_fresh_list (l : List FVarId)
    : ∀ n, ∃ ns : List FVarId, ns.length = n ∧ ns.Nodup ∧ ∀ g ∈ ns, g ∉ l
  | 0 => ⟨[], rfl, List.nodup_nil, by simp⟩
  | n + 1 => by
    obtain ⟨ns, h1, h2, h3⟩ := FVarId.exists_fresh_list l n
    obtain ⟨g, hg⟩ := FVarId.exists_fresh (l ++ ns)
    refine ⟨
      g :: ns,
      by simp [h1],
      List.nodup_cons.2 ⟨fun h => hg (List.mem_append_right _ h), h2⟩,
      fun g' hg' => ?_
    ⟩
    rcases List.mem_cons.1 hg' with rfl | h
    · exact fun h => hg (List.mem_append_left _ h)
    · exact h3 g' h

theorem RcCtx.transfer_withGhosts
    {Γ : RcCtx} {gs : List FVarId} {x : FVarId} {ts : List (FVarId × Nat)}
    (hx : x ∉ gs) (hts : ∀ z ∈ ts.map (·.1), z ∉ gs)
    : (Γ.withGhosts gs).transfer x ts = (Γ.transfer x ts).withGhosts gs := by
  funext y
  by_cases hy : y ∈ gs
  · have hyx : y ≠ x := fun h => hx (h ▸ hy)
    have hyt : y ∉ ts.map (·.1) := fun h => hts y h hy
    simp only [RcCtx.transfer, RcCtx.withGhosts_of_mem hy, hyx, ↓ reduceIte, ghostInfo, hyt]
  · simp only [RcCtx.transfer, RcCtx.withGhosts_of_not_mem hy]

theorem RcCtx.withGhosts_append (Γ : RcCtx) (A B : List FVarId)
    : (Γ.withGhosts A).withGhosts B = Γ.withGhosts (A ++ B) := by
  grind [RcCtx.withGhosts_of_mem, RcCtx.withGhosts_of_not_mem]

section

variable
  {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr}

/--
A variable that holds more than the only reference of an object with count one, or that is
backed, is impossible.
-/
theorem FrameOk.rc_one
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {x : FVarId} {i : VarInfo} {n : Nat} {e : Bool} {b : Option (List FVarId)}
    (hx : Γ x = some i) (hm : i.mode = .obj n e b) (hn : 0 < n)
    {a : Addr} (ha : ρh x = some (.ptr a))
    {d : Heap.ObjData} (hrc : σ.heap a = some ⟨1, d⟩)
    : n = 1 ∧ b = none := by
  refine Classical.byContradiction fun hnb => ?_
  obtain ⟨xs, hc, hxs⟩ := hF.covers
  have hobj : Mode.obj? (n - 1) b = some (.obj (n - 1) false b) := by
    simp only [Mode.obj?]
    split
    · rename_i h; exact absurd ⟨by omega, h.2⟩ hnb
    · rfl
  let i₁ : VarInfo := ⟨.obj (n - 1) false b, i.ty, i.ctor?⟩
  have hcons : Γ.consumeN x 1 = some (Γ.set x (some i₁)) := by
    simp only [i₁]
    unfold RcCtx.consumeN
    rw [hx]
    rcases i with ⟨m, ty, c⟩
    simp only at hm ⊢
    subst hm
    simp only [show 1 ≤ n by omega, ↓ reduceIte, hobj, Option.map_some]
  have hheap :=
    consume_heap (L := E) (M := []) hcons hF.valsOk ha hc (by simpa using hF.heap_of_covers hc)
  simp only [List.append_nil, Heap.Val.addrs] at hheap
  obtain ⟨rk, hrk⟩ := hF.ranked
  have hwf₁ : (Γ.set x (some i₁)).PtrWF ρh := by
    intro y j m e' ps a' hy hm' hya p hp
    by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      simp only [i₁, Mode.obj.injEq] at hm'
      obtain ⟨-, -, rfl⟩ := hm'
      obtain ⟨jp, hjp, h1, h2⟩ := hF.wf y i n e ps a' hx (by rw [hm]) hya p hp
      have hpy : p ≠ y := fun h => by
        have := hrk y i n e ps a' hx (by rw [hm]) hya p hp; rw [h] at this; omega
      exact ⟨jp, by rw [RcCtx.set_ne _ _ hpy]; exact hjp, h1, h2⟩
    · rw [RcCtx.set_ne _ _ hyx] at hy
      obtain ⟨jp, hjp, h1, h2⟩ := hF.wf y j m e' ps a' hy hm' hya p hp
      by_cases hpx : p = x
      · subst hpx
        rw [hx] at hjp
        cases hjp
        exact ⟨i₁, by simp, by simp [VarInfo.IsLive, i₁], h2⟩
      · exact ⟨jp, by rw [RcCtx.set_ne _ _ hpx]; exact hjp, h1, h2⟩
  have hF₁ := hF.weakP (consumeN_weak hcons) hwf₁
  exact hF₁.not_ptr_unheld ⟨hc.1, fun z hz => hc.2 z ((consumeN_weak hcons).isSome hz)⟩ hheap hrc x
    i₁ (by simp) ha

/-- The handles of a frame after `x`, which holds the only reference of an object, gives it up. -/
theorem FrameOk.consume_one
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {x : FVarId} {i : VarInfo} {e : Bool} (hx : Γ x = some i) (hm : i.mode = .obj 1 e none)
    {a : Addr} (ha : ρh x = some (.ptr a))
    {xs : List FVarId} (hc : Covers Γ xs)
    : Γ.consumeN x 1 = some (Γ.set x none)
      ∧ HeapOk S σ (E ++ frameHandles (Γ.set x none) ρh xs ++ [a]) := by
  have hcons : Γ.consumeN x 1 = some (Γ.set x none) := by
    unfold RcCtx.consumeN
    rw [hx]
    rcases i with ⟨m, ty, c⟩
    simp only at hm ⊢
    subst hm
    simp [Mode.obj?]
  have hheap :=
    consume_heap (L := E) (M := []) hcons hF.valsOk ha hc (by simpa using hF.heap_of_covers hc)
  simp only [List.append_nil, Heap.Val.addrs] at hheap
  exact ⟨hcons, hheap⟩

/--
No variable other than `x` points to the object whose only reference `x` holds, given that the
variables backed by `x` point to fields of it.
-/
theorem FrameOk.only_ptr
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {x : FVarId} {i : VarInfo} {e : Bool} (hx : Γ x = some i) (hm : i.mode = .obj 1 e none)
    {a : Addr} (ha : ρh x = some (.ptr a))
    {c : Heap.Ctor} (hrc : σ.heap a = some ⟨1, .ctor c⟩)
    (hback : ∀ y j m e' ps b,
      Γ y = some j → j.mode = .obj m e' (some ps) → x ∈ ps → ρh y = some (.ptr b)
        → Heap.Val.ptr b ∈ c.objs)
    : ∀ y j, y ≠ x → Γ y = some j → ρh y ≠ some (.ptr a) := by
  obtain ⟨xs, hc, hxs⟩ := hF.covers
  obtain ⟨-, hok⟩ := hF.consume_one hx hm ha hc
  have hok₀ := hok.of_append
  have hla : σ.LiveFrom (E ++ frameHandles (Γ.set x none) ρh xs ++ [a]) a :=
    Heap.State.LiveFrom.of_mem (by simp) hrc
  have hu := hok.unique (by simp) hrc
  have hchild : ∀ v ∈ c.objs, ∀ b, v = .ptr b → (σ.heap b).isSome := fun v hv b hb =>
    (hok.children a _ v hrc (.inl hla) hv).2 b hb
  obtain ⟨rk, hrk⟩ := hF.ranked
  have hP
      : ∀ y j b,
        y ≠ x → Γ y = some j → j.mode ≠ .nonref → ρh y = some (.ptr b)
          → σ.Prot (E ++ frameHandles (Γ.set x none) ρh xs) b ∨ ∃ v ∈ c.objs, σ.Reaches v b := by
    intro y
    induction h : rk y using Nat.strongRecOn generalizing y with
    | _ k ih =>
      intro j b hyx hy hjm hyb
      have hys : y ∈ xs := hc.2 y (by simp [hy])
      have hmem
          : ∀ {n},
            0 < n → varHandles Γ ρh y = List.replicate n b
              → σ.Prot (E ++ frameHandles (Γ.set x none) ρh xs) b := fun hn he => by
        have hin : b ∈ E ++ frameHandles (Γ.set x none) ρh xs := by
          refine List.mem_append_right _ (mem_frameHandles hys ?_)
          have : varHandles (Γ.set x none) ρh y = varHandles Γ ρh y := by
            simp only [varHandles, RcCtx.set_ne _ _ hyx]
          rw [this, he]
          exact List.mem_replicate.2 ⟨by omega, rfl⟩
        exact .of_mem hin (hok₀.handles b hin)
      by_cases ht : j.mode = .token
      · rcases j with ⟨m, ty, c'⟩
        simp only at ht
        subst ht
        exact .inl (hmem (n := 1) (by omega) (by simp [varHandles, hy, hyb]))
      obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hF.vars y j hy)
      have hhv : hv = .ptr b := by rw [hf.hh] at hyb; cases hyb; rfl
      have hmode := hf.mode
      rcases j with ⟨m, ty, c'⟩
      cases m with
      | nonref => exact absurd rfl hjm
      | token => exact absurd rfl ht
      | persistent => exact .inl (.inl (hmode b hhv))
      | obj n e' bk =>
        obtain ⟨g1, -, g3⟩ := hmode
        by_cases hn : 0 < n
        · exact .inl (hmem hn (by simp [varHandles, hy, hyb]))
        · cases bk with
          | none => exact absurd (g1 rfl) hn
          | some ps =>
            by_cases hxps : x ∈ ps
            · have hb := hback y _ n e' ps b hy rfl hxps hyb
              obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hchild _ hb b rfl)
              exact .inr ⟨_, hb, .refl ho⟩
            rcases g3 ps b rfl hhv with h' | ⟨p, hp, pb, hpb, hr⟩
            · exact .inl (h'.mono fun _ h => List.mem_append_left _ h)
            · obtain ⟨jp, hjp, -, -⟩ := hF.wf y _ n e' ps b hy rfl hyb p hp
              have hpx : p ≠ x := fun h => hxps (h ▸ hp)
              have hpm : jp.mode ≠ .nonref := fun hjm' => by
                obtain ⟨pv', hv', hf'⟩ := (VarOk_ne (by rw [hjm']; simp)).1 (hF.vars p jp hjp)
                have := hf'.mode
                rw [hjm'] at this
                rw [hf'.hh] at hpb
                cases hpb
                exact this pb rfl
              rcases ih (rk p) (h ▸ hrk y _ n e' ps b hy rfl hyb p hp) p rfl jp pb hpx hjp hpm hpb
                with h' | ⟨v, hv, hvr⟩
              · exact .inl (h'.reaches hok₀ hr)
              · exact .inr ⟨v, hv, hvr.trans hr⟩
  intro y j hyx hy hya
  by_cases hjm : j.mode = .nonref
  · exact hF.nonref_noptr hy hjm a hya
  rcases hP y j a hyx hy hjm hya with h' | ⟨v, hv, hva⟩
  · exact hok.not_prot hrc h'
  · rcases hva.last' with rfl | ⟨b', o, hvb, hb', hab⟩
    · exact hu.2 a _ _ hrc Nat.one_pos hla hv rfl
    · have hlb : σ.LiveFrom (E ++ frameHandles (Γ.set x none) ρh xs ++ [a]) b' :=
        ⟨a, by simp, .child hrc hv hvb⟩
      by_cases hrc0 : o.rc = 0
      · obtain ⟨d', hd'⟩ := hok.persistent b' o a hb' hrc0 hab
        rw [hrc] at hd'
        cases hd'
      · exact hu.2 b' o _ hb' (Nat.pos_of_ne_zero hrc0) hlb hab rfl

/--
The hot path after `isShared` on `x`, which holds the only reference of its object: the
variables of `ts` take over the references of their fields, and the ghosts `L` those of the others.
-/
theorem FrameOk.isSharedFast
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {x : FVarId} {i : VarInfo} {e : Bool} (hx : Γ x = some i) (hm : i.mode = .obj 1 e none)
    {a : Addr} (ha : ρh x = some (.ptr a))
    {c : Heap.Ctor} (hrc : σ.heap a = some ⟨1, .ctor c⟩)
    {objs : List Impure.Val} (hobjs : ObjsRep σ objs c.objs)
    (hfpa : ∀ b, Heap.Val.ptr b ∈ c.objs → Fp b ∨ σ.Persistent b)
    {ts : List (FVarId × Nat)} (hts1 : (ts.map (·.1)).Nodup)
    (htsz : ∀ z k,
      (z, k) ∈ ts
        → z ≠ x ∧ ρh z = c.objs[k]? ∧ ∃ m e' b' ty cc, Γ z = some ⟨.obj m e' b', ty, cc⟩)
    (hall
      : ∀ z iz m e' ps, Γ z = some iz → iz.mode = .obj m e' (some ps) → x ∈ ps → z ∈ ts.map (·.1))
    {L : List (FVarId × Nat)} (hL : ((ts.map (·.2)) ++ L.map (·.2)).Perm (List.range c.objs.length))
    (hLnd : (L.map (·.1)).Nodup) (hLΓ : ∀ g ∈ L.map (·.1), Γ g = none)
    : FrameOk S σ Fp ((Γ.transfer x ts).withGhosts (L.map (·.1))) (ghostVals L (objs[·]?) ρp)
      (ghostVals L (c.objs[·]?) ρh) E := by
  obtain ⟨xs, hc, hxs⟩ := hF.covers
  obtain ⟨-, hokm⟩ := hF.consume_one hx hm ha hc
  have hla : σ.LiveFrom (E ++ frameHandles (Γ.set x none) ρh xs ++ [a]) a :=
    Heap.State.LiveFrom.of_mem (by simp) hrc
  have hchild : ∀ v ∈ c.objs, v.isObj = true ∧ ∀ b, v = .ptr b → (σ.heap b).isSome := fun v hv =>
    hokm.children a _ v hrc (.inl hla) hv
  obtain ⟨hokz, -⟩ := hokm.zombie hrc
  simp only [Heap.ObjData.children] at hokz
  have hlen := hobjs.length
  have hLx : ∀ g ∈ L.map (·.1), g ∉ xs := fun g hg h => by
    have := (hxs g).2 h; rw [hLΓ g hg] at this; cases this
  have hΓL : ∀ y j, Γ y = some j → y ∉ L.map (·.1) := fun y j hy h => by
    rw [hLΓ y h] at hy; cases hy
  have hρpf : ∀ y, y ∉ L.map (·.1) → ghostVals L (objs[·]?) ρp y = ρp y := fun y hy =>
    ghostVals_of_not_mem hy
  have hρhf : ∀ y, y ∉ L.map (·.1) → ghostVals L (c.objs[·]?) ρh y = ρh y := fun y hy =>
    ghostVals_of_not_mem hy
  have hLk : ∀ g k, (g, k) ∈ L → k < c.objs.length := fun g k h =>
    List.mem_range.1 (hL.subset (List.mem_append_right _ (List.mem_map_of_mem (f := (·.2)) h)))
  have htsk : ∀ z k, (z, k) ∈ ts → k < c.objs.length := fun z k h =>
    List.mem_range.1 (hL.subset (List.mem_append_left _ (List.mem_map_of_mem (f := (·.2)) h)))
  -- the transfer
  have hΓt
      : ∀ y,
        Γ.transfer x ts y
          = if y = x then
              none
            else
              match Γ y with
              | some ⟨.obj m _ b, ty, c⟩ =>
                if y ∈ ts.map (·.1) then
                  some ⟨.obj (m + 1) false (b.bind fun ps => if x ∈ ps then none else some ps), ty, c⟩
                else Γ y
              | o => o := fun y =>
    rfl
  have hΓtz
      : ∀ z k,
        (z, k) ∈ ts
          → ∃ m e' b' ty cc,
            Γ z = some ⟨.obj m e' b', ty, cc⟩
              ∧ Γ.transfer x ts z
                = some ⟨.obj (m + 1) false (b'.bind fun ps => if x ∈ ps then none else some ps),
                  ty, cc⟩ := fun z k h => by
    obtain ⟨hzx, -, m, e', b', ty, cc, hz⟩ := htsz z k h
    refine ⟨m, e', b', ty, cc, hz, ?_⟩
    rw [hΓt, ite_eq_right hzx, hz]
    simp [List.mem_map_of_mem (f := (·.1)) h]
  have hΓto : ∀ y, y ≠ x → y ∉ ts.map (·.1) → Γ.transfer x ts y = Γ y := fun y hyx hyt => by
    rw [hΓt, ite_eq_right hyx]
    split <;> simp_all
  have hΓtx : Γ.transfer x ts x = none := by rw [hΓt]; simp
  have hΓtsome
      : ∀ y j,
        Γ.transfer x ts y = some j
          → ∃ j₀, Γ y = some j₀ ∧ y ≠ x ∧ (y ∈ ts.map (·.1) ∨ j = j₀) := fun y j hy => by
    by_cases hyx : y = x
    · rw [hyx, hΓtx] at hy; cases hy
    · by_cases hyt : y ∈ ts.map (·.1)
      · obtain ⟨⟨z, k⟩, hzk, rfl⟩ := List.mem_map.1 hyt
        obtain ⟨m, e', b', ty, cc, hz, -⟩ := hΓtz z k hzk
        exact ⟨_, hz, hyx, .inl hyt⟩
      · rw [hΓto y hyx hyt] at hy; exact ⟨j, hy, hyx, .inr rfl⟩
  -- the handles
  have hgh
      : ∀ y,
        varHandles (Γ.transfer x ts) ρh y
          = varHandles (Γ.set x none) ρh y
            ++ (if y ∈ ts.map (·.1) then (ρh y).elim [] Heap.Val.addrs else []) := by
    intro y
    by_cases hyt : y ∈ ts.map (·.1)
    · obtain ⟨⟨z, k⟩, hzk, rfl⟩ := List.mem_map.1 hyt
      obtain ⟨m, e', b', ty, cc, hz, hzt⟩ := hΓtz z k hzk
      have hzx := (htsz z k hzk).1
      simp only [varHandles, hzt, RcCtx.set_ne _ _ hzx, hz, hyt, ↓ reduceIte]
      cases ρh z with
      | none => rfl
      | some v => cases v <;> simp [Heap.Val.addrs, List.replicate_succ']
    · simp only [hyt, ↓ reduceIte, List.append_nil]
      by_cases hyx : y = x
      · subst hyx; simp [varHandles, hΓtx]
      · simp only [varHandles, hΓto y hyx hyt, RcCtx.set_ne _ _ hyx]
  have hpermT : (frameHandles (Γ.transfer x ts) ρh xs).Perm
      (frameHandles (Γ.set x none) ρh xs
        ++ ts.flatMap fun e => (ρh e.1).elim [] Heap.Val.addrs) := by
    unfold frameHandles
    rw [List.flatMap_congr' (fun y _ => hgh y)]
    refine (List.perm_flatMap_append _ _ _).trans (List.Perm.append_left _ ?_)
    rw [List.flatMap_ite_nil]
    have hp : (xs.filter fun y => decide (y ∈ ts.map (·.1))).Perm (ts.map (·.1)) := by
      refine (List.perm_ext_iff_of_nodup (hc.1.filter _) hts1).2 fun y => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨fun h => h.2, fun h => ⟨hc.2 y ?_, h⟩⟩
      obtain ⟨⟨z, k⟩, hzk, rfl⟩ := List.mem_map.1 h
      obtain ⟨-, -, m, e', b', ty, cc, hz⟩ := htsz z k hzk
      simp [hz]
    refine (hp.flatMap_right _).trans ?_
    rw [List.flatMap_map]
  have hpermC : (c.objs.flatMap Heap.Val.addrs).Perm
      ((ts.flatMap fun e => (ρh e.1).elim [] Heap.Val.addrs)
        ++ L.flatMap fun e => (c.objs[e.2]?).elim [] Heap.Val.addrs) := by
    rw [← List.flatMap_range_getElem? c.objs]
    refine (hL.symm.flatMap_right _).trans ?_
    rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
    refine List.Perm.append_right _ (List.Perm.of_eq (List.flatMap_congr' fun e he => ?_))
    rw [(htsz e.1 e.2 he).2.1]
  have hfL
      : frameHandles ((Γ.transfer x ts).withGhosts (L.map (·.1))) (ghostVals L (c.objs[·]?) ρh)
          (L.map (·.1))
        = L.flatMap fun e => (c.objs[e.2]?).elim [] Heap.Val.addrs := by
    unfold frameHandles
    rw [List.flatMap_map]
    refine List.flatMap_congr' fun e he => ?_
    have hg : e.1 ∈ L.map (·.1) := List.mem_map_of_mem he
    simp only [varHandles, RcCtx.withGhosts_of_mem hg, ghostInfo,
      ghostVals_of_mem hLnd (show (e.1, e.2) ∈ L from he)]
    cases c.objs[e.2]? with
    | none => rfl
    | some v => cases v <;> simp [Heap.Val.addrs]
  have hfX
      : frameHandles ((Γ.transfer x ts).withGhosts (L.map (·.1))) (ghostVals L (c.objs[·]?) ρh) xs
        = frameHandles (Γ.transfer x ts) ρh xs :=
    frameHandles_congr fun y hy => by
      have hyL : y ∉ L.map (·.1) := fun h => hLx y h hy
      simp only [varHandles, RcCtx.withGhosts_of_not_mem hyL, hρhf y hyL]
  have hokf : HeapOk S σ
      (E ++ frameHandles ((Γ.transfer x ts).withGhosts (L.map (·.1))) (ghostVals L (c.objs[·]?) ρh)
        (L.map (·.1) ++ xs)) := by
    have hsplit
        : ∀ (Δ : RcCtx) (ρ : Heap.ValEnv) (l₁ l₂ : List FVarId),
          frameHandles Δ ρ (l₁ ++ l₂) = frameHandles Δ ρ l₁ ++ frameHandles Δ ρ l₂ := by
      intro Δ ρ l₁ l₂; simp [frameHandles, List.flatMap_append]
    rw [hsplit, hfL, hfX]
    refine hokz.perm ?_
    have h1 := hpermT
    have h2 := hpermC
    rw [List.perm_iff_count] at h1 h2 ⊢
    intro z
    have c1 := h1 z
    have c2 := h2 z
    simp only [List.count_append] at c1 c2 ⊢
    omega
  have hcf : Covers ((Γ.transfer x ts).withGhosts (L.map (·.1))) (L.map (·.1) ++ xs) := by
    refine
      ⟨List.nodup_append.2 ⟨hLnd, hc.1, fun a ha b hb hab => hLx a ha (hab ▸ hb)⟩, fun y hy => ?_⟩
    by_cases hyL : y ∈ L.map (·.1)
    · exact List.mem_append_left _ hyL
    · rw [RcCtx.withGhosts_of_not_mem hyL] at hy
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hy
      obtain ⟨j₀, hj₀, -⟩ := hΓtsome y j hj
      exact List.mem_append_right _ (hc.2 y (by simp [hj₀]))
  have hnotTr
      : ∀ y j,
        Γ.transfer x ts y = some j → y ∈ ts.map (·.1)
          → ∃ m b' ty cc,
            j = ⟨.obj (m + 1) false (b'.bind fun ps => if x ∈ ps then none else some ps), ty, cc⟩
              ∧ ∃ e', Γ y = some ⟨.obj m e' b', ty, cc⟩ := fun y j hy hyt => by
    obtain ⟨⟨z, k⟩, hzk, rfl⟩ := List.mem_map.1 hyt
    obtain ⟨m, e', b', ty, cc, hz, hzt⟩ := hΓtz z k hzk
    rw [hzt] at hy
    cases hy
    exact ⟨m, b', ty, cc, rfl, e', hz⟩
  have hbindSome : ∀ {b' : Option (List FVarId)} {ps : List FVarId},
      (b'.bind fun ps => if x ∈ ps then none else some ps) = some ps → b' = some ps ∧ x ∉ ps := by
    intro b' ps h
    cases b' with
    | none => cases h
    | some ps' =>
      simp only [Option.bind_some] at h
      split at h
      · cases h
      · cases h; exact ⟨rfl, ‹_›⟩
  refine FrameOk.of_covers hcf hokf
    (fun y j hy => ?_)
    (fun y j n e' ps b hy hm' hyb p hp => ?_)
    ?_
    (fun y j b hy hex hyb w jw hwy hw hjw => ?_)
  · by_cases hyL : y ∈ L.map (·.1)
    · rw [RcCtx.withGhosts_of_mem hyL] at hy
      cases hy
      obtain ⟨⟨g, k⟩, hgk, rfl⟩ := List.mem_map.1 hyL
      have hk := hLk g k hgk
      have hko : k < objs.length := hlen ▸ hk
      have hpv : ghostVals L (objs[·]?) ρp g = some objs[k] := by
        rw [ghostVals_of_mem hLnd hgk]; simp [hko]
      have hhv : ghostVals L (c.objs[·]?) ρh g = some c.objs[k] := by
        rw [ghostVals_of_mem hLnd hgk]; simp [hk]
      have hobk := hobjs.getElem k hko hk
      have hch := hchild c.objs[k] (List.getElem_mem hk)
      have hvf : VarFacts σ Fp (ghostVals L (objs[·]?) ρp) (ghostVals L (c.objs[·]?) ρh) E g
          ghostInfo objs[k] c.objs[k] := {
        hp := hpv
        hh := hhv
        rep := Or.inr hobk
        ty := Impure.Val.hasTy_tobject _
        hty := hch.1
        ign := fun h => absurd h ghostInfo_ignored
        shape := fun c h => (by cases h)
        fp := fun b hb => hfpa b (hb ▸ List.getElem_mem hk)
        mode := ⟨fun _ => (by decide), fun h => (by cases h), fun ps a h => (by cases h)⟩
      }
      exact (VarOk_ne (by simp [ghostInfo])).2 ⟨_, _, hvf⟩
    · rw [RcCtx.withGhosts_of_not_mem hyL] at hy
      have hpe := hρpf y hyL
      have hhe := hρhf y hyL
      obtain ⟨j₀, hj₀, hyx, hor⟩ := hΓtsome y j hy
      by_cases hyt : y ∈ ts.map (·.1)
      · obtain ⟨m, b', ty, cc, rfl, e', hz⟩ := hnotTr y j hy hyt
        obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by simp)).1 (hF.vars y _ hz)
        refine (VarOk_ne (by simp)).2 ⟨pv, hv, ?_⟩
        exact {
          hp := (by rw [hpe]; exact hf.hp)
          hh := (by rw [hhe]; exact hf.hh)
          rep := hf.rep
          ty := hf.ty
          hty := hf.hty
          ign := fun h => absurd (hf.ign h) (by simp)
          shape := hf.shape
          fp := hf.fp
          mode := ⟨fun _ => Nat.succ_pos m, fun h => (by cases h), fun ps b hps hvb => by
            obtain ⟨rfl, -⟩ := hbindSome hps
            rcases hf.mode.2.2 ps b rfl hvb with h' | ⟨p, hp, pb, hpb, hr⟩
            · exact .inl h'
            · obtain ⟨jp, hjp, -, -⟩ := hF.wf y _ m e' ps b hz rfl (hvb ▸ hf.hh) p hp
              exact .inr ⟨p, hp, pb, by rw [hρhf p (hΓL p jp hjp)]; exact hpb, hr⟩⟩
        }
      · rw [hΓto y hyx hyt] at hy
        exact (hF.vars y j hy).congr hpe hhe fun n e ps a hm hya p hp => by
          obtain ⟨jp, hjp, -⟩ := hF.wf y j n e ps a hy hm hya p hp
          exact hρhf p (hΓL p jp hjp)
  · by_cases hyL : y ∈ L.map (·.1)
    · rw [RcCtx.withGhosts_of_mem hyL] at hy; cases hy; cases hm'
    · rw [RcCtx.withGhosts_of_not_mem hyL] at hy
      obtain ⟨j₀, hj₀, hyx, -⟩ := hΓtsome y j hy
      rw [hρhf y hyL] at hyb
      have ⟨jp, hjp, h1, h2, hpx⟩ : ∃ jp, Γ p = some jp ∧ jp.IsLive ∧ ¬ IsIgnoredTy jp.ty ∧ p ≠ x := by
        by_cases hyt : y ∈ ts.map (·.1)
        · obtain ⟨m, b', ty, cc, rfl, e'', hz⟩ := hnotTr y j hy hyt
          simp only [Mode.obj.injEq] at hm'
          obtain ⟨-, -, hps⟩ := hm'
          obtain ⟨rfl, hnx⟩ := hbindSome hps
          obtain ⟨jp, hjp, h1, h2⟩ := hF.wf y _ m e'' ps b hz rfl hyb p hp
          exact ⟨jp, hjp, h1, h2, fun h => hnx (h ▸ hp)⟩
        · rw [hΓto y hyx hyt] at hy
          obtain ⟨jp, hjp, h1, h2⟩ := hF.wf y j n e' ps b hy hm' hyb p hp
          exact ⟨jp, hjp, h1, h2, fun h => hyt (hall y j n e' ps hy hm' (h ▸ hp))⟩
      have hpL := hΓL p jp hjp
      rw [RcCtx.withGhosts_of_not_mem hpL]
      by_cases hpt : p ∈ ts.map (·.1)
      · obtain ⟨⟨z, k⟩, hzk, rfl⟩ := List.mem_map.1 hpt
        obtain ⟨m, e'', b', ty, cc, hz, hzt⟩ := hΓtz z k hzk
        rw [hz] at hjp
        cases hjp
        exact ⟨_, hzt, by simp [VarInfo.IsLive], h2⟩
      · exact ⟨jp, by rw [hΓto p hpx hpt]; exact hjp, h1, h2⟩
  · obtain ⟨rk, hrk⟩ := hF.ranked
    refine ⟨rk, fun y j n e' ps b hy hm' hyb p hp => ?_⟩
    by_cases hyL : y ∈ L.map (·.1)
    · rw [RcCtx.withGhosts_of_mem hyL] at hy; cases hy; cases hm'
    · rw [RcCtx.withGhosts_of_not_mem hyL] at hy
      obtain ⟨j₀, hj₀, hyx, -⟩ := hΓtsome y j hy
      rw [hρhf y hyL] at hyb
      by_cases hyt : y ∈ ts.map (·.1)
      · obtain ⟨m, b', ty, cc, rfl, e'', hz⟩ := hnotTr y j hy hyt
        simp only [Mode.obj.injEq] at hm'
        obtain ⟨-, -, hps⟩ := hm'
        obtain ⟨rfl, -⟩ := hbindSome hps
        exact hrk y _ m e'' ps b hz rfl hyb p hp
      · rw [hΓto y hyx hyt] at hy
        exact hrk y j n e' ps b hy hm' hyb p hp
  · have hyL : y ∉ L.map (·.1) := fun h => by
      rw [RcCtx.withGhosts_of_mem h] at hy
      cases hy
      rcases hex with ⟨n, b, h⟩ | h <;> simp [ghostInfo] at h
    rw [RcCtx.withGhosts_of_not_mem hyL] at hy
    rw [hρhf y hyL] at hyb
    obtain ⟨j₀, hj₀, hyx, -⟩ := hΓtsome y j hy
    have hyt : y ∉ ts.map (·.1) := fun hyt => by
      obtain ⟨m, b', ty, cc, rfl, -⟩ := hnotTr y j hy hyt
      rcases hex with ⟨n, b, h⟩ | h <;> simp at h
    rw [hΓto y hyx hyt] at hy
    intro hwb
    by_cases hwL : w ∈ L.map (·.1)
    · obtain ⟨⟨g, k⟩, hgk, rfl⟩ := List.mem_map.1 hwL
      rw [ghostVals_of_mem hLnd hgk] at hwb
      obtain ⟨⟨d, hd⟩, hbm⟩ := hF.excl_obj hy hex hyb
      have hbmem : b ∈ c.objs.flatMap Heap.Val.addrs :=
        Heap.Val.mem_flatMap_addrs.2 (List.mem_of_getElem? hwb)
      have hbfh : b ∈ frameHandles (Γ.set x none) ρh xs :=
        mem_frameHandles (hc.2 y (by simp [hy]))
          (by simp only [varHandles, RcCtx.set_ne _ _ hyx] at hbm ⊢; exact hbm)
      have hu := (hokz.unique (List.mem_append_right _ hbmem) hd).1
      simp only [List.count_append] at hu
      have := List.count_pos_iff.2 hbmem
      have := List.count_pos_iff.2 hbfh
      omega
    · rw [RcCtx.withGhosts_of_not_mem hwL] at hw
      rw [hρhf w hwL] at hwb
      obtain ⟨jw₀, hjw₀, hwx, -⟩ := hΓtsome w jw hw
      have hty : jw.ty = jw₀.ty := by
        by_cases hwt : w ∈ ts.map (·.1)
        · obtain ⟨m, b', ty, cc, rfl, e', hz⟩ := hnotTr w jw hw hwt
          rw [hz] at hjw₀
          cases hjw₀
          rfl
        · rw [hΓto w hwx hwt, hjw₀] at hw; cases hw; rfl
      exact hF.noAlias y j b hy hex hyb w jw₀ hwy hjw₀ (hty ▸ hjw) hwb

end

end Lean.Compiler.LCNF.Sem
