module

public import LAsm.MemLemmas
public import LAsm.MemCfg.Impl.Semantics
public import LAsm.MemCfg.Impl.SemanticsLemmas
public import LAsm.MemCfg.Impl.Interp
public import LAsm.MemCfg.Impl.SyntaxRelations

@[expose] public section

namespace LAsm.MemCfg.Impl.Interp

open LAsm.Impl

private theorem ByteArray.toList_loop_eq (bs : ByteArray) :
    ∀ d i (r : List UInt8), bs.size - i = d →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  cases bs with | mk data =>
  intro d
  induction d with
  | zero =>
    intro i r hd
    rw [ByteArray.toList.loop.eq_1]
    grind [ByteArray.size, List.drop_eq_nil_iff]
  | succ d ih =>
    intro i r hd
    rw [ByteArray.toList.loop.eq_1, ite_eq_left (by omega), ih (i + 1) _ (by omega)]
    have hlt : i < data.size := by grind [ByteArray.size]
    simp only [ByteArray.get!, getElem!_pos data i hlt, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    rw [← Array.getElem_toList (h := hlt), List.getElem_cons_drop]

theorem ByteArray.toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList
  simpa using ByteArray.toList_loop_eq b b.size 0 [] (Nat.sub_zero b.size)

theorem ByteArray.mk_toList (b : ByteArray) : ByteArray.mk (Array.mk b.toList) = b := by
  rw [ByteArray.toList_eq_data_toList]

theorem ByteArray.length_toList (b : ByteArray) : b.toList.length = b.size := by
  rw [ByteArray.toList_eq_data_toList]; cases b; rfl

private theorem align_bytes_pos (a : Align) : 0 < a.bytes := by
  cases a with
  | mem m => cases m with
    | narrow w => cases w <;> decide
    | data d => cases d with | alu w => cases w <;> decide

theorem Op.Wp_interp {t argts} (op : Op argts t) args Q (h : op.Wp argts args Q) :
    Q (Op.interp argts op args) := by
  cases op with
  | const c => rcases args with ⟨⟩; exact h
  | add => rcases args with ⟨a, b, ⟨⟩⟩; exact h
  | mul => rcases args with ⟨a, b, ⟨⟩⟩; exact h
  | sdiv => rcases args with ⟨a, b, ⟨⟩⟩; exact h.2.2 _
  | udiv => rcases args with ⟨a, b, ⟨⟩⟩; exact h.2 _
  | srem => rcases args with ⟨a, b, ⟨⟩⟩; exact h.2.2 _
  | urem => rcases args with ⟨a, b, ⟨⟩⟩; exact h.2 _
  | shl => rcases args with ⟨a, b, ⟨⟩⟩; exact h _ (fun hb => by simp [Nat.mod_eq_of_lt hb])
  | eq => rcases args with ⟨a, b, ⟨⟩⟩; simpa [Op.Wp, Op.interp, BitVec.ofBool] using h
  | ne => rcases args with ⟨a, b, ⟨⟩⟩; simpa [Op.Wp, Op.interp, BitVec.ofBool] using h
  | _ => exact h _

private theorem memWidth_bytes_pos (mW : MemWidth) : 0 < mW.bytes := by
  cases mW with
  | narrow w => cases w <;> decide
  | data d => cases d with | alu w => cases w <;> decide -- | vec w => cases w <;> decide

theorem MemOp.Wp_interp {ts argts} env state (op : MemOp argts ts) args Q
    (hdisj : env.romem.inter state.mem = ∅)
    (h : MemOp.Wp env state argts op args Q) :
    ∃ state' x, MemOp.interp env state argts op args = (state', some x) ∧ Q state' x ∧
      (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  cases op with
  | load aW mW dst ext =>
    rcases args with ⟨a, ⟨⟩⟩
    obtain ⟨bs, hm | hro, hq⟩ := h
    · exact ⟨state, _, by simp only [MemOp.interp, hm]; rfl, hq, fun _ hk => hk⟩
    · have hnone := Mem.loadBytes_disjoint_none (Mem.inter_symm_empty hdisj) (memWidth_bytes_pos mW) hro
      exact ⟨state, _, by simp only [MemOp.interp, hnone, hro]; rfl, hq, fun _ hk => hk⟩
  | store aW mW src =>
    rcases args with ⟨a, v, ⟨⟩⟩
    obtain ⟨hok, hq⟩ := h
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hok
    refine ⟨_, (), by simp [MemOp.interp, hbs], hq, fun k hk => ?_⟩
    exact Mem.storeBytes_mem_of_loadBytes_isSome
      (by simpa [Nat.toBytes_length] using hok) hk
  | prefetch hint aW =>
    rcases args with ⟨a, ⟨⟩⟩
    exact ⟨state, (), rfl, h, fun _ hk => hk⟩

def Res.Sat {α} (Q : α → Prop) : Res α → Prop
  | .ok v => Q v
  | .stuck => False
  | .outOfFuel => True
  | .oom => True

theorem Res.Sat.bind {α β} {x : Res α} {f : α → Res β} {P Q}
    (hx : x.Sat P) (hf : ∀ v, P v → (f v).Sat Q) : (x.bind f).Sat Q := by
  cases x <;> grind [Res.Sat, Res.bind]

theorem Res.Sat_getOk {α Q} {r : Res α} (hok : r.isOk = true) (hsat : r.Sat Q) :
    Q (r.getOk hok) := by
  cases r <;> grind [Res.Sat, Res.isOk, Res.getOk]

abbrev EqRV : ∀ t, Ty.Interp t → Ty.Interp t → Prop := fun _ a b => a = b

def MemBounded (ro m : Mem 64) (sp : BitVec 64) : Prop :=
  (∀ k : BitVec 64, k ∈ ro → k.toNat < dataLimit) ∧
  (∀ k : BitVec 64, k ∈ m → k.toNat < dataLimit ∨ sp.toNat ≤ k.toNat) ∧
  ro.inter m = ∅

private theorem MemBounded.of_subset {ro m m' : Mem 64} {sp : BitVec 64}
    (hb : MemBounded ro m sp) (hsub : ∀ k, k ∈ m' → k ∈ m) : MemBounded ro m' sp :=
  ⟨hb.1, fun k hk => hb.2.1 k (hsub k hk),
   Mem.inter_empty_of_disjoint fun k hkr hkm' =>
     Mem.not_mem_of_inter_empty hb.2.2 hkr (hsub k hkm')⟩

def LabelSound {t : Ty} (env : Body.Env) (sp : BitVec 64) (Q : Body.State → t.Interp → Prop) :
    ∀ ts, Pre ts → LabelVal ts → Prop :=
  fun _ P l => ∀ state a, MemBounded env.romem state.mem sp → P env state a →
    (l env sp state a).Sat fun r =>
      ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v ∧ (∀ k, k ∈ state'.mem → k ∈ state.mem)

def FnSound : ∀ as t, FnWp as t → FnValRes as t → Prop :=
  fun _ _ F f => ∀ fuel env sp state args Q,
    MemBounded env.romem state.mem sp → F env state args Q →
    (f fuel env sp state args).Sat fun r => Q r.1 r.2 ∧ (∀ k, k ∈ r.1.mem → k ∈ state.mem)

private theorem bv1_cases (c : BitVec 1) : c = 1#1 ∨ c = 0#1 := by
  have hlt := c.isLt
  have : c.toNat = 1 ∨ c.toNat = 0 := by omega
  rcases this with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

theorem Body.sound : ∀ (fuel : Nat) {t env sp state Q b₁ b₂},
    Body.Forall₂ EqRV (LabelSound env sp Q) FnSound b₁ b₂ →
    MemBounded env.romem state.mem sp →
    Body.Wp env state b₁ Q →
    (Body.interp fuel env sp state b₂).Sat fun r =>
      ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v ∧ (∀ k, k ∈ state'.mem → k ∈ state.mem)
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | fuel + 1, _, env, sp, state, Q, _, _, h, hb, hw => by
    cases h with
    | ret hv =>
      cases hv; cases hw with | ret hq => exact ⟨state, _, rfl, hq, fun _ hk => hk⟩
    | @call _ _ _ _ _ _ _ k₂ hf hx hk_rel =>
      rw [Vars.Forall₂_eq_iff] at hx; subst hx
      cases hw with | call hfx hk =>
      refine (hf fuel _ _ _ _ _ hb hfx).bind fun (state', v) ⟨hv, hsub⟩ => ?_
      have hsat := Body.sound fuel (hk_rel v v rfl) (hb.of_subset hsub) (hk state' v hv)
      dsimp only
      cases hres : Body.interp fuel env sp state' (k₂ v) <;> simp only [hres, Res.Sat] at hsat ⊢
      rcases hsat with ⟨s'', w, hr, hq, hsub'⟩
      exact ⟨s'', w, hr, hq, fun k hk => hsub k (hsub' k hk)⟩
    | letin hx hk_rel =>
      rw [Vars.Forall₂_eq_iff] at hx; subst hx
      cases hw with | letin hop hk =>
      exact Body.sound fuel (hk_rel _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hb (hk _ (Op.Wp_interp _ _ _ hop))
    | memop hx hk_rel =>
      rw [Vars.Forall₂_eq_iff] at hx; subst hx
      cases hw with | memop hop hk =>
      obtain ⟨state', x, hstep, hq', hsub⟩ := MemOp.Wp_interp _ _ _ _ _ hb.2.2 hop
      simp only [Body.interp, hstep]
      have hsat := Body.sound fuel (hk_rel x x (Vars.Forall₂_eq_iff.mpr rfl)) (hb.of_subset hsub) (hk state' x hq')
      cases hres : Body.interp fuel env sp state' _ <;> simp only [hres, Res.Sat] at hsat ⊢
      rcases hsat with ⟨s'', v, hr, hq, hsub'⟩
      exact ⟨s'', v, hr, hq, fun k hk => hsub k (hsub' k hk)⟩
    | @ite c₁ _ _ _ _ _ hc htr hfr =>
      cases hc; cases hw with | ite ht hf =>
      rcases bv1_cases c₁ with rfl | rfl
      · simpa [Body.interp] using Body.sound fuel htr hb (ht rfl)
      · simpa [Body.interp] using Body.sound fuel hfr hb (hf rfl)
    | goto hx hl =>
      rw [Vars.Forall₂_eq_iff] at hx; subst hx
      cases hw with | goto harg => exact hl state _ hb harg
    | loop hinit hbody hafter =>
      rw [Vars.Forall₂_eq_iff] at hinit; subst hinit
      cases hw with | loop _ _ hbw hcont haw =>
      exact Body.sound fuel (hbody _ _ _ _
        (fun state' a' hb' ha' => Body.sound fuel (.loop (Vars.Forall₂_eq_iff.mpr rfl) hbody hafter) hb' (hcont state' a' ha'))
        (fun state' b hb' hpb => Body.sound fuel (hafter b b (Vars.Forall₂_eq_iff.mpr rfl)) hb' (haw state' b hpb))
        _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hb hbw
    | unreach => cases hw

private theorem Mem.unmapRegion_apply (m : Mem 64) (p : BitVec 64) (sz : Nat) (k : BitVec 64) :
    Mem.unmapRegion m p sz k =
      if ∃ i < sz, k = p + BitVec.ofNat 64 i then none else m k := by
  unfold Mem.unmapRegion
  induction sz with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Mem.get?_erase, ih]
    by_cases hlast : k = p + BitVec.ofNat 64 n
    · subst hlast
      have hex : ∃ i < n + 1, p + BitVec.ofNat 64 n = p + BitVec.ofNat 64 i := ⟨n, by omega, rfl⟩
      simp only [↓reduceIte, hex]
    · simp only [hlast, ↓reduceIte]
      have hiff : (∃ i < n + 1, k = p + BitVec.ofNat 64 i) ↔ (∃ i < n, k = p + BitVec.ofNat 64 i) := by
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases h : i = n
          · subst h; exact absurd rfl hlast
          · exact ⟨i, by omega, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
      by_cases hex : ∃ i < n, k = p + BitVec.ofNat 64 i
      · simp [hiff, hex]
      · simp [hiff, hex]

private theorem Mem.unmapRegion_union_At {memM m_end : Mem 64} {p : BitVec 64}
    {b' : ByteArray} {sz : Nat}
    (hlen : b'.toList.length = sz)
    (hdisj : memM.inter (b'.toList.At p) = ∅)
    (hunion : (b'.toList.At p).union memM = m_end) :
    Mem.unmapRegion m_end p sz = memM := by
  funext k
  rw [Mem.unmapRegion_apply]
  by_cases hex : ∃ i < sz, k = p + BitVec.ofNat 64 i
  · rw [ite_eq_left hex]
    have hkb : k ∈ b'.toList.At p := by rw [mem_At_iff, hlen]; exact hex
    cases hm : memM k with
    | none => rfl
    | some _ => exact absurd hkb (Mem.not_mem_of_inter_empty hdisj (by simp [hm]))
  · rw [ite_eq_right hex, ← hunion]
    have hnb : k ∉ b'.toList.At p := by rw [mem_At_iff, hlen]; exact hex
    have hnone : (b'.toList.At p) k = none := by
      cases h : (b'.toList.At p) k with
      | none => rfl
      | some _ => exact absurd (by simp [h]) hnb
    simp [Mem.union, hnone]

private theorem alignUp_ge (addr alignment : Nat) : addr ≤ alignUp addr alignment := by
  unfold alignUp
  split
  · exact Nat.le_refl _
  · next h =>
    have hpos : 0 < alignment := by simp at h; omega
    have hmod := Nat.div_add_mod (addr + alignment - 1) alignment
    have hlt := Nat.mod_lt (addr + alignment - 1) hpos
    rw [Nat.mul_comm]
    omega

private theorem alignUp_mod (addr alignment : Nat) (hpos : 0 < alignment) :
    alignUp addr alignment % alignment = 0 := by
  unfold alignUp
  rw [ite_eq_right (by simp; omega)]
  exact Nat.mul_mod_left _ _

private theorem alignUp_one (addr : Nat) : alignUp addr 1 = addr := by
  simp [alignUp]

private theorem stackFrame_props {ro m : Mem 64} {sp : BitVec 64}
    (hb : MemBounded ro m sp) (size : BitVec 64) (alignment : Nat) (hpos : 0 < alignment)
    (hroom : sp.toNat ≥ dataLimit + size.toNat + alignment) :
    let raw := sp.toNat - size.toNat
    let pNat := (raw / alignment) * alignment
    let p := BitVec.ofNat 64 pNat
    let b : ByteArray := ⟨Array.replicate size.toNat 0⟩
    let mb := b.toList.At p
    b.toList = List.replicate size.toNat 0 ∧
    b.size = size.toNat ∧
    p ≠ 0#64 ∧
    p.toNat = pNat ∧
    p.toNat % alignment = 0 ∧
    p.toNat + size.toNat < 2 ^ 64 ∧
    m.inter mb = ∅ ∧
    ro.inter mb = ∅ ∧
    MemBounded ro (m.storeBytes p (List.replicate size.toNat 0)) p := by
  intro raw pNat p b mb
  have hspLt : sp.toNat < 2 ^ 64 := sp.isLt
  have hdivMod := Nat.div_add_mod raw alignment
  have hmodLt := Nat.mod_lt raw hpos
  have hpLe : pNat ≤ raw := by rw [Nat.mul_comm] at hdivMod; omega
  have hpGe : dataLimit ≤ pNat := by
    have : pNat = raw - raw % alignment := by rw [Nat.mul_comm] at hdivMod; omega
    omega
  have hpLt : pNat < 2 ^ 64 := by omega
  have hpToNat : p.toNat = pNat := by
    simp [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpLt]
  have hlist : b.toList = List.replicate size.toNat 0 := by
    rw [ByteArray.toList_eq_data_toList]; simp [b]
  have hblen : b.toList.length = size.toNat := by simp [hlist]
  have hlen : b.size = size.toNat := by rw [← ByteArray.length_toList]; exact hblen
  have hpNe : p ≠ 0#64 := by
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [hpToNat, BitVec.toNat_ofNat, Nat.zero_mod] at this
    dsimp only [dataLimit] at hpGe
    omega
  have hpMod : p.toNat % alignment = 0 := by
    rw [hpToNat]; exact Nat.mul_mod_left _ _
  have hbound : pNat + b.toList.length ≤ 2 ^ 64 := by rw [ByteArray.length_toList]; omega
  have hdisjM : m.inter mb = ∅ :=
    Mem.inter_empty_of_disjoint fun k hkm hkmb => by
      have h1 := hb.2.1 k hkm
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      omega
  have hdisjR : ro.inter mb = ∅ :=
    Mem.inter_empty_of_disjoint fun k hkr hkmb => by
      have h1 := hb.1 k hkr
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      omega
  refine ⟨hlist, hlen, hpNe, hpToNat, hpMod, by omega, hdisjM, hdisjR, hb.1, ?_, ?_⟩
  · intro k hk
    rw [Mem.storeBytes, Mem.mem_union_iff] at hk
    rcases hk with hkm | hkmb
    · rcases hb.2.1 k hkm with hlt | hge
      · exact .inl hlt
      · exact .inr (by omega)
    · rw [← hlist] at hkmb
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      exact .inr (by omega)
  · apply Mem.inter_empty_of_disjoint
    intro k hkr hk
    rw [Mem.storeBytes, Mem.mem_union_iff] at hk
    rcases hk with hkm | hkmb
    · exact Mem.not_mem_of_inter_empty hb.2.2 hkr hkm
    · rw [← hlist] at hkmb
      have h1 := hb.1 k hkr
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      omega

theorem FuncDef.sound {argts t_r} {f₁ : FuncDef WpVar argts t_r}
    {f₂ : FuncDef InterpVar argts t_r}
    (h : FuncDef.Forall₂ EqRV FnSound f₁ f₂) :
    ∀ fuel env sp state args Q,
      MemBounded env.romem state.mem sp →
      FuncDef.Wp ⟨state.mem, env.romem⟩ f₁ args Q →
      (FuncDef.interp f₂ fuel env sp state args).Sat fun r =>
        Q r.1 r.2 ∧ (∀ k, k ∈ r.1.mem → k ∈ state.mem) := by
  induction h with
  | @stackalloc size₁ size₂ alignment k₁ k₂ hsize _ ih =>
    cases hsize
    intro fuel env sp state args Q hb hw
    have hpos : 0 < alignment.bytes := align_bytes_pos alignment
    simp only [FuncDef.interp]
    split
    · next hroom =>
      obtain ⟨hlist, hlen, hpNe, _, hpMod, hpLt, hdisjM, hdisjR, hb'⟩ :=
        stackFrame_props hb size₁ alignment.bytes hpos hroom
      let raw := sp.toNat - size₁.toNat
      let pNat := (raw / alignment.bytes) * alignment.bytes
      let p := BitVec.ofNat 64 pNat
      let b : ByteArray := ⟨Array.replicate size₁.toNat 0⟩
      have hwp' := hw p b hpNe hlen hpMod hpLt ⟨hdisjM, hdisjR⟩
      rw [hlist] at hwp'
      have hsat := ih p p rfl fuel env p ⟨state.mem.storeBytes p (List.replicate size₁.toNat 0)⟩
        args _ hb' hwp'
      refine hsat.bind fun (state', r) ⟨⟨memM, b', hlen', hdisj', hunion', hq⟩, hsub⟩ => ?_
      have hunmap : Mem.unmapRegion state'.mem p size₁.toNat = memM :=
        Mem.unmapRegion_union_At (by rw [ByteArray.length_toList]; exact hlen') hdisj' hunion'
      dsimp only [p, pNat, raw] at hunmap
      simp only [Res.Sat, hunmap]
      exact ⟨hq, Mem.reclaim_mem_subset (by rw [List.length_replicate, ByteArray.length_toList, hlen']) hdisj' hunion' hsub⟩
    · trivial
  | body hf =>
    intro fuel env sp state args Q hb hw
    refine (Body.sound fuel (hf (LabelSound env sp Q) args args (Vars.Forall₂_eq_iff.mpr rfl)) hb hw).bind ?_
    rintro _ ⟨_, _, rfl, hv, hsub⟩
    simpa [AnyVal.get_mk, Res.Sat] using ⟨hv, hsub⟩

def MemPrefix (state : Module.State) (addr : Nat) : Prop :=
  dataStart ≤ addr ∧ addr ≤ dataLimit ∧
  (∀ k : BitVec 64, (k ∈ state.mem ∨ k ∈ state.romem) → k.toNat < addr) ∧
  state.romem.inter state.mem = ∅

theorem MemPrefix.empty : MemPrefix ⟨∅, ∅⟩ dataStart :=
  ⟨Nat.le_refl _, by decide, fun k hk => by cases hk <;> simp_all,
   Mem.inter_empty_of_disjoint fun _ h => by simp at h⟩

private theorem MemPrefix.toMemBounded {state addr} (h : MemPrefix state addr) :
    MemBounded state.romem state.mem stackTop :=
  ⟨fun k hk => Nat.lt_of_lt_of_le (h.2.2.1 k (.inr hk)) h.2.1,
   fun k hk => .inl (Nat.lt_of_lt_of_le (h.2.2.1 k (.inl hk)) h.2.1),
   h.2.2.2⟩

private theorem MemPrefix.alloc (isRo : Bool) {state addr} (h : MemPrefix state addr)
    (alignment : Nat) (hpos : 0 < alignment) (bs : List UInt8)
    (hbound : alignUp addr alignment + bs.length ≤ dataLimit) :
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    let mb := bs.At a
    let state' : Module.State :=
      if isRo then ⟨state.mem, state.romem.storeBytes a bs⟩
      else ⟨state.mem.storeBytes a bs, state.romem⟩
    a ≠ 0#64 ∧
    a.toNat % alignment = 0 ∧
    a.toNat + bs.length < 2 ^ 64 ∧
    state.mem.inter mb = ∅ ∧
    state.romem.inter mb = ∅ ∧
    MemPrefix state' (aligned + bs.length) := by
  intro aligned a mb state'
  have hge : addr ≤ aligned := alignUp_ge addr alignment
  have hlt64 : aligned < 2 ^ 64 := by dsimp only [dataLimit] at hbound; omega
  have haToNat : a.toNat = aligned := by simp [a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have haNe : a ≠ 0#64 := by
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [haToNat, BitVec.toNat_ofNat, Nat.zero_mod] at this
    have := h.1; dsimp only [dataStart] at this; omega
  have hbound64 : aligned + bs.length ≤ 2 ^ 64 := by dsimp only [dataLimit] at hbound; omega
  have hdisjM : state.mem.inter mb = ∅ :=
    Mem.inter_empty_of_disjoint fun k hkm hkmb => by
      have h1 := h.2.2.1 k (.inl hkm)
      have h2 := (Mem.mem_At_toNat_range hbound64 hkmb).1
      omega
  have hdisjR : state.romem.inter mb = ∅ :=
    Mem.inter_empty_of_disjoint fun k hkr hkmb => by
      have h1 := h.2.2.1 k (.inr hkr)
      have h2 := (Mem.mem_At_toNat_range hbound64 hkmb).1
      omega
  refine ⟨haNe, by rw [haToNat]; exact alignUp_mod addr alignment hpos,
    by rw [haToNat]; dsimp only [dataLimit] at hbound; omega, hdisjM, hdisjR, ?_⟩
  have hstep : ∀ {m₁ m₂ : Mem 64}, MemPrefix ⟨m₁, m₂⟩ addr →
      MemPrefix ⟨m₁.storeBytes a bs, m₂⟩ (aligned + bs.length) := by
    intro m₁ m₂ hm
    refine ⟨by have := hm.1; omega, hbound, fun k hk => ?_, Mem.inter_empty_of_disjoint fun k h₂ hk => ?_⟩
    · rcases hk with hkm | hkr
      · rcases (Mem.mem_union_iff ..).mp hkm with hkm | hkmb
        · have := hm.2.2.1 k (.inl hkm); omega
        · exact (Mem.mem_At_toNat_range hbound64 hkmb).2
      · have := hm.2.2.1 k (.inr hkr); omega
    · rcases (Mem.mem_union_iff ..).mp hk with hkm | hkmb
      · exact Mem.not_mem_of_inter_empty hm.2.2.2 h₂ hkm
      · have := hm.2.2.1 k (.inr h₂); have := (Mem.mem_At_toNat_range hbound64 hkmb).1; omega
  cases isRo <;> dsimp only [state']
  · exact hstep h
  · have hs := hstep ⟨h.1, h.2.1, fun k hk => h.2.2.1 k hk.symm, Mem.inter_symm_empty h.2.2.2⟩
    exact ⟨hs.1, hs.2.1, fun k hk => hs.2.2.1 k hk.symm, Mem.inter_symm_empty hs.2.2.2⟩

private theorem MemPrefix.allocByteArray {state addr} (h : MemPrefix state addr)
    (bs : ByteArray) (hbound : addr + bs.size ≤ dataLimit) :
    let a := BitVec.ofNat 64 addr
    a ≠ 0#64 ∧
    a.toNat + bs.size < 2 ^ 64 ∧
    state.mem.inter (bs.toList.At a) = ∅ ∧
    state.romem.inter (bs.toList.At a) = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes a bs.toList, state.romem⟩ (addr + bs.size) := by
  have h' := h.alloc false 1 (by omega) bs.toList (by simpa [alignUp_one, ByteArray.length_toList] using hbound)
  simp only [alignUp_one, ByteArray.length_toList] at h'
  exact ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2⟩

private theorem MemPrefix.allocUninit {state addr} (h : MemPrefix state addr)
    (size : BitVec 64) (alignment : Nat) (hpos : 0 < alignment)
    (hbound : alignUp addr alignment + size.toNat ≤ dataLimit) :
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    let b : ByteArray := ⟨Array.replicate size.toNat 0⟩
    b.toList = List.replicate size.toNat 0 ∧
    b.size = size.toNat ∧
    a ≠ 0#64 ∧
    a.toNat % alignment = 0 ∧
    a.toNat + size.toNat < 2 ^ 64 ∧
    state.mem.inter (b.toList.At a) = ∅ ∧
    state.romem.inter (b.toList.At a) = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes a (List.replicate size.toNat 0), state.romem⟩
      (aligned + size.toNat) := by
  intro aligned a b
  have hlist : b.toList = List.replicate size.toNat 0 := by
    rw [ByteArray.toList_eq_data_toList]; simp [b]
  obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre⟩ :=
    h.alloc false alignment hpos (List.replicate size.toNat 0) (by simpa using hbound)
  rw [List.length_replicate] at hlt
  exact ⟨hlist, by rw [← ByteArray.length_toList]; simp [hlist], haNe, hmod, hlt,
    by simpa [hlist] using hdisjM, by simpa [hlist] using hdisjR, by simpa using hpre⟩

private theorem callWp_alloc3 {state₀ addr₀} {bs₁ bs₂ bs₃ : ByteArray}
    {P : BitVec 64 → BitVec 64 → BitVec 64 → Module.State → Prop}
    (hpre₀ : MemPrefix state₀ addr₀)
    (hfit : addr₀ + bs₁.size + bs₂.size + bs₃.size ≤ dataLimit)
    (h : state₀.AllocInit bs₁ fun a₁ s₁ =>
      s₁.AllocInit bs₂ fun a₂ s₂ =>
      s₂.AllocInit bs₃ fun a₃ s₃ => P a₁ a₂ a₃ s₃) :
    let a₁ := BitVec.ofNat 64 addr₀
    let m₁ := state₀.mem.storeBytes a₁ bs₁.toList
    let a₂ := BitVec.ofNat 64 (addr₀ + bs₁.size)
    let m₂ := m₁.storeBytes a₂ bs₂.toList
    let a₃ := BitVec.ofNat 64 (addr₀ + bs₁.size + bs₂.size)
    let m₃ := m₂.storeBytes a₃ bs₃.toList
    P a₁ a₂ a₃ ⟨m₃, state₀.romem⟩ ∧
      MemPrefix ⟨m₃, state₀.romem⟩ (addr₀ + bs₁.size + bs₂.size + bs₃.size) ∧
      bs₁.size ≤ 2 ^ 64 ∧ bs₂.size ≤ 2 ^ 64 ∧ bs₃.size ≤ 2 ^ 64 := by
  obtain ⟨hne₁, hlt₁, hdM₁, hdR₁, hp₁⟩ := hpre₀.allocByteArray bs₁ (by omega)
  have h₁ := h _ hne₁ hlt₁ ⟨hdM₁, hdR₁⟩
  obtain ⟨hne₂, hlt₂, hdM₂, hdR₂, hp₂⟩ := hp₁.allocByteArray bs₂ (by omega)
  have h₂ := h₁ _ hne₂ hlt₂ ⟨hdM₂, hdR₂⟩
  obtain ⟨hne₃, hlt₃, hdM₃, hdR₃, hp₃⟩ := hp₂.allocByteArray bs₃ (by omega)
  dsimp only [dataLimit] at hfit
  exact ⟨h₂ _ hne₃ hlt₃ ⟨hdM₃, hdR₃⟩, hp₃, by omega, by omega, by omega⟩

private theorem loadBytes_call3 {m : Mem 64} {a₁ a₂ a₃} {bs₁ bs₂ bs₃ : ByteArray}
    {val : BitVec 64} {Q : ByteArrayRetTy → Prop}
    (hb₁ : bs₁.size ≤ 2 ^ 64) (hb₂ : bs₂.size ≤ 2 ^ 64) (hb₃ : bs₃.size ≤ 2 ^ 64)
    (hpost : ∃ bs₁' bs₂' bs₃',
      bs₁'.size = bs₁.size ∧ bs₂'.size = bs₂.size ∧ bs₃'.size = bs₃.size ∧
      (∃ R, m =⋆ (Eq (bs₁'.toList.At a₁) ⋆ Eq (bs₂'.toList.At a₂) ⋆
        Eq (bs₃'.toList.At a₃) ⋆ R)) ∧
      Q (bs₁', bs₂', bs₃', val)) :
    ∃ bs₁' bs₂' bs₃',
      m.loadBytes a₁ bs₁.size = some bs₁'.toList ∧
      m.loadBytes a₂ bs₂.size = some bs₂'.toList ∧
      m.loadBytes a₃ bs₃.size = some bs₃'.toList ∧
      Q (bs₁', bs₂', bs₃', val) := by
  rcases hpost with ⟨bs₁', bs₂', bs₃', hlen₁, hlen₂, hlen₃, ⟨_, hsep⟩, hq⟩
  obtain ⟨hl₁, hl₂, hl₃⟩ := Mem.loadBytes_sep3
    (by rw [ByteArray.length_toList]; omega)
    (by rw [ByteArray.length_toList]; omega)
    (by rw [ByteArray.length_toList]; omega) hsep
  rw [ByteArray.length_toList, hlen₁] at hl₁
  rw [ByteArray.length_toList, hlen₂] at hl₂
  rw [ByteArray.length_toList, hlen₃] at hl₃
  exact ⟨bs₁', bs₂', bs₃', hl₁, hl₂, hl₃, hq⟩

theorem Module.sound {sig state addr Q m₁ m₂}
    (h : Module.Forall₂ EqRV FnSound m₁ m₂) (hpre : MemPrefix state addr)
    (hw : Module.Wp state m₁ Q) :
    (Module.interp state addr m₂).Sat fun r =>
      ∃ funcs₁, MemPrefix r.1 r.2.1 ∧ Fns.Forall₂ FnSound sig funcs₁ r.2.2 ∧ Q r.1 funcs₁ := by
  induction h generalizing state addr with
  | letconst hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    obtain ⟨_, hop, hk⟩ := hw
    exact ih _ _ (Vars.Forall₂_eq_iff.mpr rfl) hpre (hk _ (Op.Wp_interp _ _ _ hop))
  | @letmemUninit size₁ size₂ alignment _ _ hsize _ ih =>
    cases hsize
    have hpos : 0 < alignment.bytes := align_bytes_pos alignment
    simp only [Module.interp, allocDataStep, List.length_replicate]
    split
    · next hbound =>
      obtain ⟨hlist, hlen, haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.allocUninit size₁ alignment.bytes hpos hbound
      exact ih _ _ rfl hpre'
        (by simpa [Mem.storeBytes, hlist] using hw _ _ haNe hlen hmod hlt ⟨hdisjM, hdisjR⟩)
    · trivial
  | @letmemLiteral alignment bs _ _ _ ih =>
    have hpos : 0 < alignment.bytes := align_bytes_pos alignment
    simp only [Module.interp, allocDataStep, ByteArray.length_toList]
    split
    · next hbound =>
      obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.alloc false alignment.bytes hpos bs.toList (by simpa [ByteArray.length_toList] using hbound)
      exact ih _ _ rfl (by simpa [ByteArray.length_toList] using hpre')
        (hw _ haNe hmod (by simpa [ByteArray.length_toList] using hlt) ⟨hdisjM, hdisjR⟩)
    · trivial
  | @letromem alignment bs _ _ _ ih =>
    have hpos : 0 < alignment.bytes := align_bytes_pos alignment
    simp only [Module.interp, allocDataStep, ByteArray.length_toList]
    split
    · next hbound =>
      obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.alloc true alignment.bytes hpos bs.toList (by simpa [ByteArray.length_toList] using hbound)
      exact ih _ _ rfl (by simpa [ByteArray.length_toList] using hpre')
        (hw _ haNe hmod (by simpa [ByteArray.length_toList] using hlt) ⟨hdisjM, hdisjR⟩)
    · trivial
  | letfn hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    refine ih F _ (fun fuel' env' sp' state' args Q' hb hq =>
      FuncDef.sound hf fuel' env' sp' state' args Q' hb (hF env'.romem state'.mem Q' args hq)) hpre hk
  | ret hfs => exact ⟨_, hpre, hfs, hw⟩

theorem callInterpFuel_sound (fuel : Nat) mod (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ {Q} (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    (callInterpFuel fuel mod bs₁ bs₂ bs₃).Sat Q := by
  unfold callInterpFuel
  have hmod := Module.sound
    (hwf Ty.Interp Ty.Interp Pre LabelVal FnWp FnValRes EqRV FnSound)
    MemPrefix.empty hQ
  refine hmod.bind fun r ⟨funcs₁, hpre₀, hfs, hQ₀⟩ => ?_
  rcases r with ⟨state₀, addr₀, funcs₂⟩
  dsimp only at hpre₀ hfs hQ₀ ⊢
  split
  · next hfit =>
    obtain ⟨hQ₃, hpre₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ hfit hQ₀
    cases hfs with
    | cons hf₁ _ =>
      refine (hf₁ fuel _ _ _ _ _ hpre₃.toMemBounded hQ₃).bind fun (_, _) ⟨hpost, _⟩ => ?_
      obtain ⟨_, _, _, hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
      simpa only [hl₁, hl₂, hl₃, ByteArray.mk_toList, Res.Sat] using hq
  · trivial

private abbrev FuelLabel (ts : List Ty) : Type := Nat → LabelVal ts
private abbrev FuelFnPair (as : List Ty) (r : Ty) : Type := FnValRes as r × Option Nat
private abbrev FuelVar : Var := ⟨Ty.Interp, FuelLabel, FuelFnPair⟩

private def LabelMono {ts} (l₁ l₂ : LabelVal ts) : Prop :=
  ∀ env sp state a r, l₁ env sp state a = .ok r → l₂ env sp state a = .ok r

private def FnMono {as t} (n₁ n₂ : Nat) (f₁ f₂ : FnValRes as t) : Prop :=
  ∀ env sp state args r, f₁ n₁ env sp state args = .ok r → f₂ n₂ env sp state args = .ok r

private def RL_mono (n₁ n₂ : Nat) : ∀ ts, FuelLabel ts → FuelLabel ts → Prop :=
  fun _ l₁ l₂ => LabelMono (l₁ n₁) (l₂ n₂)

private def RF_mono : ∀ as t, FuelFnPair as t → FuelFnPair as t → Prop :=
  fun _ _ f₁ f₂ => ∀ a b, a ≤ b → FnMono a b f₁.1 f₂.1

private abbrev RF_eq : ∀ as t, FuelFnPair as t → FnValRes as t → Prop :=
  fun _ _ fp f => fp.1 = f

private noncomputable def Body.instFuel (fuel : Nat) {t : Ty} :
    Body FuelVar t → Body InterpVar t
  | .ret v => .ret v
  | .call f x k => .call f.1 x (fun r => instFuel fuel (k r))
  | .letin args op k => .letin args op (fun x => instFuel fuel (k x))
  | .memop args op k => .memop args op (fun x => instFuel fuel (k x))
  | .ite c e_t e_f => .ite c (instFuel fuel e_t) (instFuel fuel e_f)
  | .goto args l => .goto args (l fuel)
  | .loop init body after =>
    .loop init
      (fun c b a => instFuel fuel (body (fun _ => c) (fun _ => b) a))
      (fun b => instFuel fuel (after b))
  | .unreach => .unreach

private theorem Body.instFuel_interp_mono : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ {m₁ m₂ t}
    {b₁ : Body FuelVar t} {b₂},
    Body.Forall₂ EqRV (RL_mono m₁ m₂) RF_mono b₁ b₂ →
    ∀ {env sp state r},
    Body.interp k₁ env sp state (Body.instFuel m₁ b₁) = .ok r →
    Body.interp k₂ env sp state (Body.instFuel m₂ b₂) = .ok r
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hok => by cases hok
  | _ + 1, 0, hk, _, _, _, _, _, _, _, _, _, _, _ => absurd hk (Nat.not_succ_le_zero _)
  | k₁ + 1, k₂ + 1, hk, _, _, _, _, _, h, env, sp, state, _, hok => by
    have hk' := Nat.le_of_succ_le_succ hk
    cases h with
    | ret hv => cases hv; exact hok
    | call hf hx hk_rel =>
      rw [Vars.Forall₂_eq_iff] at hx; subst hx
      simp only [Body.instFuel, Body.interp] at hok ⊢
      obtain ⟨⟨_, _⟩, hfv, hkr⟩ := Res.bind_eq_ok hok
      rw [hf k₁ k₂ hk' _ _ _ _ _ hfv]
      exact Body.instFuel_interp_mono k₁ k₂ hk' (hk_rel _ _ rfl) hkr
    | letin hx hk_rel =>
      rw [Vars.Forall₂_eq_iff] at hx; subst hx
      exact Body.instFuel_interp_mono k₁ k₂ hk' (hk_rel _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hok
    | memop hx hk_rel =>
      rw [Vars.Forall₂_eq_iff] at hx; subst hx
      simp only [Body.instFuel, Body.interp] at hok ⊢
      cases hstep : MemOp.interp env state _ _ _ with
      | mk _ ox =>
        rw [hstep] at hok
        cases ox with
        | none => cases hok
        | some x => exact Body.instFuel_interp_mono k₁ k₂ hk' (hk_rel x x (Vars.Forall₂_eq_iff.mpr rfl)) hok
    | ite hc htr hfr =>
      cases hc; simp only [Body.instFuel, Body.interp] at hok ⊢
      split at hok
      · next h => rw [ite_eq_left h]; exact Body.instFuel_interp_mono k₁ k₂ hk' htr hok
      · next h => rw [ite_eq_right h]; exact Body.instFuel_interp_mono k₁ k₂ hk' hfr hok
    | goto hx hl =>
      rw [Vars.Forall₂_eq_iff] at hx; subst hx; exact hl _ _ _ _ _ hok
    | loop hinit hbody hafter =>
      rw [Vars.Forall₂_eq_iff] at hinit; subst hinit
      exact Body.instFuel_interp_mono k₁ k₂ hk' (hbody (fun _ => _) (fun _ => _) (fun _ => _) (fun _ => _)
        (fun _ _ _ _ _ hr => Body.instFuel_interp_mono k₁ k₂ hk' (.loop (Vars.Forall₂_eq_iff.mpr rfl) hbody hafter) hr)
        (fun _ _ _ b _ hr => Body.instFuel_interp_mono k₁ k₂ hk' (hafter b b (Vars.Forall₂_eq_iff.mpr rfl)) hr)
        _ _ (Vars.Forall₂_eq_iff.mpr rfl)) hok
    | unreach => cases hok

private theorem Body.instFuel_eq {t} n {b₁ : Body FuelVar t} {b₂}
    (h : Body.Forall₂ EqRV (fun _ l₁ l₂ => l₁ n = l₂) RF_eq b₁ b₂) :
    Body.instFuel n b₁ = b₂ := by
  induction h with
  | ret hv => cases hv; rfl
  | unreach => rfl
  | call hf hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    simp only [Body.instFuel, hf]
    congr 1; funext r; exact ih r r rfl
  | letin hx _ ih | memop hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    simp only [Body.instFuel]
    congr 1; funext r; exact ih r r (Vars.Forall₂_eq_iff.mpr rfl)
  | ite hc _ _ ih₁ ih₂ => cases hc; simp only [Body.instFuel, ih₁, ih₂]
  | goto hx hl => rw [Vars.Forall₂_eq_iff] at hx; subst hx; simp only [Body.instFuel, hl]
  | loop hx _ _ ihb iha =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    simp only [Body.instFuel]
    congr 1
    · funext c b a; exact ihb _ _ _ _ rfl rfl a a (Vars.Forall₂_eq_iff.mpr rfl)
    · funext b; exact iha b b (Vars.Forall₂_eq_iff.mpr rfl)

private theorem FuncDef.interp_mono {argts t_r n₁ n₂} (hn : n₁ ≤ n₂)
    {f : FuncDef FuelVar argts t_r} {f_i : FuncDef InterpVar argts t_r}
    (h_i : FuncDef.Forall₂ EqRV RF_eq f f_i)
    (h : FuncDef.Forall₂ EqRV RF_mono f f) :
    FnMono n₁ n₂ (FuncDef.interp f_i) (FuncDef.interp f_i) := by
  induction h_i with
  | stackalloc hsize _ ih =>
    cases hsize
    cases h with | stackalloc _ hm =>
    intro env sp state args r hok
    simp only [FuncDef.interp] at hok ⊢
    split at hok
    · next hroom =>
      rw [ite_eq_left hroom]
      obtain ⟨⟨s', v⟩, hrec, hret⟩ := Res.bind_eq_ok hok
      rw [ih _ _ rfl (hm _ _ rfl) _ _ _ _ _ hrec]; exact hret
    · cases hok
  | body hf_i =>
    cases h with | body hm =>
    intro env sp state args r hok
    simp only [FuncDef.interp] at hok ⊢
    obtain ⟨v, hb, hget⟩ := Res.bind_eq_ok hok
    rw [← Body.instFuel_eq n₁ (hf_i (fun _ l₁ l₂ => l₁ n₁ = l₂) args args (Vars.Forall₂_eq_iff.mpr rfl))] at hb
    have hb₂ := Body.instFuel_interp_mono n₁ n₂ hn (hm (RL_mono n₁ n₂) args args (Vars.Forall₂_eq_iff.mpr rfl)) hb
    rw [Body.instFuel_eq n₂ (hf_i (fun _ l₁ l₂ => l₁ n₂ = l₂) args args (Vars.Forall₂_eq_iff.mpr rfl))] at hb₂
    rw [hb₂]; exact hget

private def FitRV : ∀ t, Option (Ty.Interp t) → Ty.Interp t → Prop :=
  fun _ ov v => ∀ x, ov = some x → x = v

private theorem varsNone_FitRV : ∀ (l : List Ty) (xs : vars Ty.Interp l),
    Vars.Forall₂ FitRV l (varsNone l) xs
  | [], () => trivial
  | _ :: ts, (_, xs) => ⟨(fun _ h => nomatch h), varsNone_FitRV ts xs⟩

private theorem varsSome_FitRV : ∀ {l : List Ty} (xs : vars Ty.Interp l),
    Vars.Forall₂ FitRV l (varsSome xs) xs
  | [], () => trivial
  | _ :: _, (_, xs) => ⟨fun _ h => (Option.some.inj h).symm, varsSome_FitRV xs⟩

private theorem varsSeq_FitRV : ∀ {l : List Ty} {oxs : vars (fun t => Option t.Interp) l}
    {xs : vars Ty.Interp l} {ys : vars Ty.Interp l},
    Vars.Forall₂ FitRV l oxs xs → varsSeq oxs = some ys → ys = xs
  | [], (), (), (), _, _ => rfl
  | _ :: _, (oa, ola), (_, _), (_, _), ⟨ha, hla⟩, hseq => by
    simp only [varsSeq] at hseq
    cases hoa : oa with
    | none => simp [hoa] at hseq
    | some a =>
      rw [hoa] at hseq
      cases hls : varsSeq ola with
      | none => simp [hls] at hseq
      | some la =>
        rw [hls] at hseq
        rcases Prod.mk.inj (Option.some.inj hseq) with ⟨rfl, rfl⟩
        exact Prod.ext (ha a hoa) (varsSeq_FitRV hla hls)

private def FuelLabelOk {t : Ty} (env : Body.Env) (sp : BitVec 64) (Q : Body.State → t.Interp → Prop) :
    ∀ ts, Pre ts → FuelLabel ts → Prop :=
  fun _ P l =>
    (∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (l n₁) (l n₂)) ∧
    (∀ state a, MemBounded env.romem state.mem sp → P env state a →
      ∃ n state' v, l n env sp state a = .ok ⟨state', t, v⟩ ∧ Q state' v ∧
        (∀ k, k ∈ state'.mem → k ∈ state.mem))

private def FuelFnOk : ∀ as t, FnWp as t → FuelFnPair as t → Prop :=
  fun _ _ F fp =>
    (∀ n₁ n₂, n₁ ≤ n₂ → FnMono n₁ n₂ fp.1 fp.1) ∧
    (∀ maxStk, fp.2 = some maxStk →
      ∀ env sp state args Q,
        MemBounded env.romem state.mem sp →
        dataLimit + maxStk ≤ sp.toNat →
        F env state args Q →
        ∃ n state' v, fp.1 n env sp state args = .ok (state', v) ∧ Q state' v ∧
          (∀ k, k ∈ state'.mem → k ∈ state.mem))

private def RF_fit : ∀ as t, Option Nat → FuelFnPair as t → Prop :=
  fun _ _ o fp => o = fp.2

private theorem Body.exists_fuel {t env sp state Q b₁} {b₂ : Body FuelVar t} {b_fit : Body FitVar t}
    {s_need : Nat}
    (hw : Body.Wp env state b₁ Q)
    (hb : MemBounded env.romem state.mem sp)
    (hfit_rel : Body.Forall₂ FitRV (fun _ _ _ => True) RF_fit b_fit b₂)
    (h_sem : Body.Forall₂ EqRV (FuelLabelOk env sp Q) FuelFnOk b₁ b₂)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → Body.Forall₂ EqRV (RL_mono n₁ n₂) RF_mono b₂ b₂)
    (hstk : Body.maxStack b_fit = some s_need)
    (hsp : dataLimit + s_need ≤ sp.toNat) :
    ∃ n state' v,
      Body.interp n env sp state (Body.instFuel n b₂) = .ok ⟨state', t, v⟩ ∧ Q state' v ∧
        (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  revert b₂ b_fit s_need
  induction hw with
  | ret hq =>
    intro _ _ _ _ h_sem _ _ _
    cases h_sem with | ret hv =>
    cases hv
    exact ⟨1, _, _, rfl, hq, fun _ hk => hk⟩
  | call hf hk ih =>
    intro _ _ s_need hfit_rel h_sem h_mono hstk hsp
    cases h_sem with
    | @call _ _ _ _ _ _ _ k₂ hrel_f hxe hrel_k =>
      rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
      cases hfit_rel with
      | @call _ _ f_fit _ _ _ k_fit _ hf_fit _ hk_fit =>
        simp only [Body.maxStack] at hstk
        cases hff : f_fit with
        | none => simp [hff] at hstk
        | some sf =>
          rw [hff] at hstk
          cases hkf : Body.maxStack (k_fit none) with
          | none => simp [hkf] at hstk
          | some sk =>
            rw [hkf] at hstk
            rcases Option.some.inj hstk with rfl
            have hp2 : _ = some sf := hf_fit.symm.trans hff
            obtain ⟨n₁, state₁, r, hfr, hq', hsub₁⟩ :=
              hrel_f.2 sf hp2 env sp _ _ _ hb (by omega) hf
            have h_mono_k : ∀ a b, a ≤ b →
                Body.Forall₂ EqRV (RL_mono a b) RF_mono (k₂ r) (k₂ r) :=
              fun a b hab => by cases h_mono a b hab with | call _ _ hm => exact hm r r rfl
            obtain ⟨n₂, state₂, v, hkv, hq, hsub₂⟩ :=
              ih state₁ r hq' (hb.of_subset hsub₁)
                (hk_fit none r (fun _ h => nomatch h)) (hrel_k r r rfl) h_mono_k hkf (by omega)
            refine ⟨max n₁ n₂ + 1, state₂, v, ?_, hq, fun k hk => hsub₁ k (hsub₂ k hk)⟩
            simp only [Body.instFuel, Body.interp]
            rw [hrel_f.1 n₁ (max n₁ n₂) (Nat.le_max_left _ _) _ _ _ _ _ hfr]
            exact Body.instFuel_interp_mono n₂ (max n₁ n₂) (Nat.le_max_right _ _)
              (h_mono_k n₂ (max n₁ n₂ + 1) (by omega)) hkv
  | @letin state _ _ _ Q' argts args op hop _ ih =>
    intro _ _ s_need hfit_rel h_sem h_mono hstk hsp
    cases h_sem with
    | @letin _ _ _ _ _ _ k₂ hxe hrel_k =>
      rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
      cases hfit_rel with
      | @letin _ _ _ _ _ k_fit _ _ hk_fit =>
        let x := Op.interp argts op args
        have h_mono_k : ∀ a b, a ≤ b → Body.Forall₂ EqRV (RL_mono a b) RF_mono (k₂ x) (k₂ x) :=
          fun a b hab => by cases h_mono a b hab with | letin _ hm => exact hm x x (Vars.Forall₂_eq_iff.mpr rfl)
        obtain ⟨n, state', v, hok, hq, hsub⟩ :=
          ih (Op.interp argts op args) (Op.Wp_interp op args (Q' state) hop) hb
            (hk_fit (varsNone _) _ (varsNone_FitRV _ _))
            (hrel_k _ _ (Vars.Forall₂_eq_iff.mpr rfl)) h_mono_k hstk hsp
        exact ⟨n + 1, state', v,
          Body.instFuel_interp_mono n n (Nat.le_refl n) (h_mono_k n (n + 1) (Nat.le_succ n)) hok, hq, hsub⟩
  | @memop state _ _ _ Q' argts args op hop _ ih =>
    intro _ _ s_need hfit_rel h_sem h_mono hstk hsp
    cases h_sem with
    | @memop _ _ _ _ _ _ k₂ hxe hrel_k =>
      rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
      cases hfit_rel with
      | @memop _ _ _ _ _ k_fit _ _ hk_fit =>
        obtain ⟨state', x, hstep, hq', hsub₁⟩ := MemOp.Wp_interp env state op args Q' hb.2.2 hop
        have h_mono_k : ∀ a b, a ≤ b → Body.Forall₂ EqRV (RL_mono a b) RF_mono (k₂ x) (k₂ x) :=
          fun a b hab => by cases h_mono a b hab with | memop _ hm => exact hm x x (Vars.Forall₂_eq_iff.mpr rfl)
        obtain ⟨n, state'', v, hok, hq, hsub₂⟩ :=
          ih state' x hq' (hb.of_subset hsub₁)
            (hk_fit (varsNone _) x (varsNone_FitRV _ _))
            (hrel_k x x (Vars.Forall₂_eq_iff.mpr rfl)) h_mono_k hstk hsp
        refine ⟨n + 1, state'', v, ?_, hq, fun k hk => hsub₁ k (hsub₂ k hk)⟩
        simp only [Body.instFuel, Body.interp, hstep]
        exact Body.instFuel_interp_mono n n (Nat.le_refl n) (h_mono_k n (n + 1) (Nat.le_succ n)) hok
  | @ite _ c _ _ _ _ _ iht ihf =>
    intro _ _ s_need hfit_rel h_sem h_mono hstk hsp
    cases h_sem with
    | @ite _ _ _ _ a₂ b₂' hce hrel_t hrel_f =>
      cases hce
      cases hfit_rel with
      | @ite _ _ a_fit b_fit _ _ _ hfit_t hfit_f =>
        simp only [Body.maxStack] at hstk
        cases hst : Body.maxStack a_fit with
        | none => simp [hst] at hstk
        | some st =>
          rw [hst] at hstk
          cases hsf : Body.maxStack b_fit with
          | none => simp [hsf] at hstk
          | some sf =>
            rw [hsf] at hstk
            rcases Option.some.inj hstk with rfl
            rcases bv1_cases c with rfl | rfl
            · have hm_t : ∀ a b, a ≤ b → Body.Forall₂ EqRV (RL_mono a b) RF_mono a₂ a₂ :=
                fun a b hab => by cases h_mono a b hab with | ite _ hm _ => exact hm
              obtain ⟨n, state', v, hok, hq, hsub⟩ := iht rfl hb hfit_t hrel_t hm_t hst (by omega)
              exact ⟨n + 1, state', v,
                Body.instFuel_interp_mono n n (Nat.le_refl n) (hm_t n (n + 1) (Nat.le_succ n)) hok, hq, hsub⟩
            · have hm_f : ∀ a b, a ≤ b → Body.Forall₂ EqRV (RL_mono a b) RF_mono b₂' b₂' :=
                fun a b hab => by cases h_mono a b hab with | ite _ _ hm => exact hm
              obtain ⟨n, state', v, hok, hq, hsub⟩ := ihf rfl hb hfit_f hrel_f hm_f hsf (by omega)
              exact ⟨n + 1, state', v,
                Body.instFuel_interp_mono n n (Nat.le_refl n) (hm_f n (n + 1) (Nat.le_succ n)) hok, hq, hsub⟩
  | goto hl =>
    intro _ _ _ _ h_sem _ _ _
    cases h_sem with | goto hxe hrel_l =>
      rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
      obtain ⟨n, state', v, hok, hq, hsub⟩ := hrel_l.2 _ _ hb hl
      exact ⟨n + 1, state', v, hrel_l.1 n (n + 1) (Nat.le_succ n) _ _ _ _ _ hok, hq, hsub⟩
  | @loop _ Q t_b t_c arg _ _ P_c P_b _ _ _ ihbody ihcont ihafter =>
    intro _ _ s_need hfit_rel h_sem h_mono hstk hsp
    cases h_sem with
    | @loop _ _ _ _ _ body₂ _ after₂ hxe hrel_body hrel_after =>
      rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
      cases hfit_rel with
      | @loop _ _ _ _ body_fit _ after_fit _ _ hfit_body hfit_after =>
        simp only [Body.maxStack] at hstk
        cases hsb : Body.maxStack (body_fit () () (varsNone _)) with
        | none => simp [hsb] at hstk
        | some sb =>
          rw [hsb] at hstk
          cases hsa : Body.maxStack (after_fit (varsNone _)) with
          | none => simp [hsa] at hstk
          | some sa =>
            rw [hsa] at hstk
            rcases Option.some.inj hstk with rfl
            let c_fuel : FuelLabel t_c := fun n e sp' s a =>
              Body.interp n e sp' s (Body.instFuel n (.loop a body₂ after₂))
            let b_fuel : FuelLabel t_b := fun n e sp' s b =>
              Body.interp n e sp' s (Body.instFuel n (after₂ b))
            have h_mono_loop : ∀ a n₁ n₂, n₁ ≤ n₂ →
                Body.Forall₂ EqRV (RL_mono n₁ n₂) RF_mono
                  (.loop a body₂ after₂) (.loop a body₂ after₂) :=
              fun _ n₁ n₂ hn => by
                cases h_mono n₁ n₂ hn with
                | loop _ hmb hma => exact .loop (Vars.Forall₂_eq_iff.mpr rfl) hmb hma
            have h_mono_after : ∀ b n₁ n₂, n₁ ≤ n₂ →
                Body.Forall₂ EqRV (RL_mono n₁ n₂) RF_mono (after₂ b) (after₂ b) :=
              fun b n₁ n₂ hn => by
                cases h_mono n₁ n₂ hn with
                | loop _ _ hma => exact hma b b (Vars.Forall₂_eq_iff.mpr rfl)
            have hc_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (c_fuel n₁) (c_fuel n₂) :=
              fun n₁ n₂ hn _ _ _ a _ hok => Body.instFuel_interp_mono n₁ n₂ hn (h_mono_loop a n₁ n₂ hn) hok
            have hb_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (b_fuel n₁) (b_fuel n₂) :=
              fun n₁ n₂ hn _ _ _ b _ hok => Body.instFuel_interp_mono n₁ n₂ hn (h_mono_after b n₁ n₂ hn) hok
            have hc_ok : FuelLabelOk env sp Q t_c P_c c_fuel :=
              ⟨hc_mono, fun s a hbs hpc =>
                ihcont s a hpc hbs
                  (.loop (varsNone_FitRV _ _) hfit_body hfit_after)
                  (.loop (Vars.Forall₂_eq_iff.mpr rfl) hrel_body hrel_after)
                  (h_mono_loop a) (by simp [Body.maxStack, hsb, hsa]) hsp⟩
            have hb_ok : FuelLabelOk env sp Q t_b P_b b_fuel :=
              ⟨hb_mono, fun s b hbs hpb =>
                ihafter s b hpb hbs (hfit_after (varsNone _) b (varsNone_FitRV _ _))
                  (hrel_after b b (Vars.Forall₂_eq_iff.mpr rfl)) (h_mono_after b) hsa (by omega)⟩
            obtain ⟨n, state', v, hok, hq, hsub⟩ :=
              ihbody hb
                (hfit_body () c_fuel () b_fuel trivial trivial (varsNone _) arg (varsNone_FitRV _ _))
                (hrel_body P_c c_fuel P_b b_fuel hc_ok hb_ok arg arg (Vars.Forall₂_eq_iff.mpr rfl))
                (fun n₁ n₂ hn => by
                  cases h_mono n₁ n₂ hn with
                  | loop _ hmb _ =>
                    exact hmb _ _ _ _ (hc_mono n₁ n₂ hn) (hb_mono n₁ n₂ hn) arg arg
                      (Vars.Forall₂_eq_iff.mpr rfl))
                hsb (by omega)
            refine ⟨n + 1, state', v, ?_, hq, hsub⟩
            cases h_mono n (n + 1) (Nat.le_succ n) with
            | loop _ hmb hma =>
              exact Body.instFuel_interp_mono n n (Nat.le_refl n)
                (hmb c_fuel (fun _ => _) b_fuel (fun _ => _)
                  (fun _ _ _ a _ hr => Body.instFuel_interp_mono n n (Nat.le_refl n) (h_mono_loop a n (n + 1) (Nat.le_succ n)) hr)
                  (fun _ _ _ b _ hr => Body.instFuel_interp_mono n n (Nat.le_refl n) (hma b b (Vars.Forall₂_eq_iff.mpr rfl)) hr)
                  arg arg (Vars.Forall₂_eq_iff.mpr rfl)) hok

private theorem FuncDef.exists_fuel {argts t_r} {f₁ : FuncDef WpVar argts t_r}
    {f₂ : FuncDef FuelVar argts t_r} {f_i : FuncDef InterpVar argts t_r}
    {f_fit : FuncDef FitVar argts t_r} {maxStk : Nat}
    (hfit_rel : FuncDef.Forall₂ FitRV RF_fit f_fit f₂)
    (h_sem : FuncDef.Forall₂ EqRV FuelFnOk f₁ f₂)
    (h_i : FuncDef.Forall₂ EqRV RF_eq f₂ f_i)
    (h_mono : FuncDef.Forall₂ EqRV RF_mono f₂ f₂)
    (hstk : FuncDef.maxStack f_fit = some maxStk) :
    ∀ env sp state args Q,
      MemBounded env.romem state.mem sp →
      dataLimit + maxStk ≤ sp.toNat →
      FuncDef.Wp ⟨state.mem, env.romem⟩ f₁ args Q →
      ∃ n state' v,
        FuncDef.interp f_i n env sp state args = .ok (state', v) ∧ Q state' v ∧
          (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  induction h_sem generalizing f_i f_fit maxStk with
  | @stackalloc size₁ size₂ alignment k₁ k₂ hsize _ ih =>
    cases hsize
    cases h_i with | @stackalloc _ _ _ _ k_i hs_i hk_i =>
    cases hs_i
    cases hfit_rel with
    | @stackalloc osize _ _ k_fit _ hosize hk_fit =>
      intro env sp state args Q hb hsp hw
      have hpos : 0 < alignment.bytes := align_bytes_pos alignment
      simp only [FuncDef.maxStack] at hstk
      cases hos : osize with
      | none => simp [hos] at hstk
      | some s =>
        rw [hos] at hstk
        have hsEq : s = size₁ := hosize s hos
        subst hsEq
        cases hrest : FuncDef.maxStack (k_fit none) with
        | none => simp [hrest] at hstk
        | some rest =>
          rw [hrest] at hstk
          rcases Option.some.inj hstk with rfl
          have hroom : sp.toNat ≥ dataLimit + s.toNat + alignment.bytes := by omega
          obtain ⟨hlist, hlen, hpNe, hpToNat, hpMod, hpLt, hdisjM, hdisjR, hb'⟩ :=
            stackFrame_props hb s alignment.bytes hpos hroom
          let raw := sp.toNat - s.toNat
          let pNat := (raw / alignment.bytes) * alignment.bytes
          let p := BitVec.ofNat 64 pNat
          let b : ByteArray := ⟨Array.replicate s.toNat 0⟩
          have hdivMod := Nat.div_add_mod raw alignment.bytes
          have hmodLt := Nat.mod_lt raw hpos
          have hpGeRest : dataLimit + rest ≤ p.toNat := by
            rw [hpToNat]
            have hEq : pNat = raw - raw % alignment.bytes := by rw [Nat.mul_comm] at hdivMod; omega
            dsimp only [pNat, raw] at hEq hmodLt
            omega
          have hwp' := hw p b hpNe hlen hpMod hpLt ⟨hdisjM, hdisjR⟩
          rw [hlist] at hwp'
          have h_mono_k : FuncDef.Forall₂ EqRV RF_mono (k₂ p) (k₂ p) :=
            by cases h_mono with | stackalloc _ hm => exact hm p p rfl
          obtain ⟨fuel, state', v, hok, ⟨memM, b', hlen', hdisj', hunion', hq⟩, hsub⟩ :=
            ih p p rfl (hk_fit none p (fun _ h => nomatch h)) (hk_i p p rfl) h_mono_k hrest
              env p ⟨state.mem.storeBytes p (List.replicate s.toNat 0)⟩ args _
              hb' hpGeRest hwp'
          have hunmap : Mem.unmapRegion state'.mem p s.toNat = memM :=
            Mem.unmapRegion_union_At (by rw [ByteArray.length_toList]; exact hlen') hdisj' hunion'
          refine ⟨fuel, ⟨memM⟩, v, ?_, hq,
            Mem.reclaim_mem_subset (by rw [List.length_replicate, ByteArray.length_toList, hlen']) hdisj' hunion' hsub⟩
          dsimp only [p, pNat, raw] at hok hunmap
          simp only [FuncDef.interp, hroom, ↓reduceIte, hok, Res.bind, hunmap]
  | body hf =>
    cases h_i with | body hf_i =>
    cases hfit_rel with
    | body hfit_b =>
      cases h_mono with | body hm =>
      intro env sp state args Q hb hsp hw
      obtain ⟨fuel, state', v, hok, hq, hsub⟩ :=
        Body.exists_fuel hw hb
          (hfit_b (fun _ _ _ => True) (varsNone _) args (varsNone_FitRV _ _))
          (hf (FuelLabelOk env sp Q) args args (Vars.Forall₂_eq_iff.mpr rfl))
          (fun n₁ n₂ _ => hm (RL_mono n₁ n₂) args args (Vars.Forall₂_eq_iff.mpr rfl))
          hstk hsp
      rw [Body.instFuel_eq fuel (hf_i (fun _ l₁ l₂ => l₁ fuel = l₂) args args (Vars.Forall₂_eq_iff.mpr rfl))] at hok
      exact ⟨fuel, state', v, by simp only [FuncDef.interp, hok, Res.bind, AnyVal.get_mk],
        hq, hsub⟩

private theorem Module.staticBounds_addr_le (addr : Nat) {sig} {m : Module FitVar sig} {res}
    (h : Module.staticBounds addr m = some res) : addr ≤ res.1 := by
  induction m generalizing addr with
  | letconst _ _ _ _ ih => exact ih _ addr h
  | letmemUninit size alignment _ ih =>
    rw [Module.staticBounds.eq_def] at h
    simp only at h
    cases size with
    | none => cases h
    | some s =>
      have h1 := alignUp_ge addr alignment.bytes
      have h2 := ih _ _ h
      omega
  | letmemLiteral alignment bs _ ih =>
    rw [Module.staticBounds.eq_def] at h
    simp only at h
    have h1 := alignUp_ge addr alignment.bytes
    have h2 := ih _ _ h
    omega
  | letromem alignment bs _ ih =>
    rw [Module.staticBounds.eq_def] at h
    simp only at h
    have h1 := alignUp_ge addr alignment.bytes
    have h2 := ih _ _ h
    omega
  | letfn _ _ _ ih => exact ih _ addr h
  | ret _ =>
    simp only [Module.staticBounds, Option.some.injEq] at h
    subst h
    exact Nat.le_refl _

private theorem Module.exists_fuel_aux {sig state addr Q m_wp}
    {m_fuel : Module FuelVar sig} {m_i : Module InterpVar sig}
    {m_fit : Module FitVar sig} {endAddr fs_fit}
    (hfit_rel : Module.Forall₂ FitRV RF_fit m_fit m_fuel)
    (h_sem : Module.Forall₂ EqRV FuelFnOk m_wp m_fuel)
    (h_i : Module.Forall₂ EqRV RF_eq m_fuel m_i)
    (h_mono : Module.Forall₂ EqRV RF_mono m_fuel m_fuel)
    (hpre : MemPrefix state addr)
    (hb_fit : Module.staticBounds addr m_fit = some (endAddr, fs_fit))
    (hlim : endAddr ≤ dataLimit)
    (hw : Module.Wp state m_wp Q) :
    ∃ state₀ funcs_wp funcs_fuel funcs_i,
      MemPrefix state₀ endAddr ∧
      Q state₀ funcs_wp ∧
      Fns.Forall₂ FuelFnOk sig funcs_wp funcs_fuel ∧
      Fns.Forall₂ RF_fit sig fs_fit funcs_fuel ∧
      Fns.Forall₂ RF_eq sig funcs_fuel funcs_i ∧
      Module.interp state addr m_i = .ok (state₀, endAddr, funcs_i) := by
  induction h_sem generalizing state addr m_i m_fit with
  | @letconst _ argts args₁ args₂ op _ _ hxe _ ih =>
    rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
    cases h_i with | @letconst _ _ _ _ _ _ k_i hx_i hk_i =>
    rw [Vars.Forall₂_eq_iff] at hx_i; subst hx_i
    cases hfit_rel with
    | @letconst _ _ args_fit _ _ k_fit _ hargs_fit hk_fit =>
      obtain ⟨_, hop, hk⟩ := hw
      have hres_fit : Vars.Forall₂ FitRV _
          (match varsSeq args_fit with
           | some xs => varsSome (Op.interp argts op xs)
           | none => varsNone _)
          (Op.interp argts op args₁) := by
        cases hseq : varsSeq args_fit with
        | none => exact varsNone_FitRV _ _
        | some xs =>
          have hEq := varsSeq_FitRV hargs_fit hseq
          subst hEq
          exact varsSome_FitRV _
      simp only [Module.interp]
      exact ih _ _ (Vars.Forall₂_eq_iff.mpr rfl)
        (hk_fit _ _ hres_fit)
        (hk_i _ _ (Vars.Forall₂_eq_iff.mpr rfl))
        (by cases h_mono with | letconst _ hm => exact hm _ _ (Vars.Forall₂_eq_iff.mpr rfl))
        hpre hb_fit (hk _ (Op.Wp_interp _ _ _ hop))
  | @letmemUninit size₁ size₂ alignment _ _ hsize _ ih =>
    cases hsize
    cases h_i with | @letmemUninit _ _ _ _ k_i hs_i hk_i =>
    cases hs_i
    cases hfit_rel with
    | @letmemUninit osize _ _ k_fit _ hosize hk_fit =>
      have hpos : 0 < alignment.bytes := align_bytes_pos alignment
      rw [Module.staticBounds.eq_def] at hb_fit
      simp only at hb_fit
      cases hos : osize with
      | none => simp [hos] at hb_fit
      | some s =>
        rw [hos] at hb_fit
        have hsEq : s = size₁ := hosize s hos
        subst hsEq
        have hstep : alignUp addr alignment.bytes + s.toNat ≤ dataLimit :=
          Nat.le_trans (Module.staticBounds_addr_le _ hb_fit) hlim
        obtain ⟨hlist, hlen, haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
          hpre.allocUninit s alignment.bytes hpos hstep
        simp only [Module.interp, allocDataStep, List.length_replicate, hstep, ↓reduceIte, Res.bind]
        exact ih _ _ rfl
          (hk_fit (some _) _ (fun _ h => (Option.some.inj h).symm))
          (hk_i _ _ rfl)
          (by cases h_mono with | letmemUninit _ hm => exact hm _ _ rfl)
          hpre' hb_fit
          (by simpa [Mem.storeBytes, hlist] using hw _ _ haNe hlen hmod hlt ⟨hdisjM, hdisjR⟩)
  | @letmemLiteral alignment bs _ _ _ ih =>
    cases h_i with | letmemLiteral hk_i =>
    cases hfit_rel with
    | @letmemLiteral _ _ k_fit _ hk_fit =>
      have hpos : 0 < alignment.bytes := align_bytes_pos alignment
      rw [Module.staticBounds.eq_def] at hb_fit
      simp only at hb_fit
      have hstep : alignUp addr alignment.bytes + bs.size ≤ dataLimit :=
        Nat.le_trans (Module.staticBounds_addr_le _ hb_fit) hlim
      obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.alloc false alignment.bytes hpos bs.toList (by simpa [ByteArray.length_toList] using hstep)
      simp only [Module.interp, allocDataStep, ByteArray.length_toList, hstep, ↓reduceIte, Res.bind]
      exact ih _ _ rfl
        (hk_fit (some _) _ (fun _ h => (Option.some.inj h).symm))
        (hk_i _ _ rfl)
        (by cases h_mono with | letmemLiteral hm => exact hm _ _ rfl)
        (by simpa [Mem.storeBytes, ByteArray.length_toList] using hpre') hb_fit
        (hw _ haNe hmod (by simpa [ByteArray.length_toList] using hlt) ⟨hdisjM, hdisjR⟩)
  | @letromem alignment bs _ _ _ ih =>
    cases h_i with | letromem hk_i =>
    cases hfit_rel with
    | @letromem _ _ k_fit _ hk_fit =>
      have hpos : 0 < alignment.bytes := align_bytes_pos alignment
      rw [Module.staticBounds.eq_def] at hb_fit
      simp only at hb_fit
      have hstep : alignUp addr alignment.bytes + bs.size ≤ dataLimit :=
        Nat.le_trans (Module.staticBounds_addr_le _ hb_fit) hlim
      obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.alloc true alignment.bytes hpos bs.toList (by simpa [ByteArray.length_toList] using hstep)
      simp only [Module.interp, allocDataStep, ByteArray.length_toList, hstep, ↓reduceIte, Res.bind]
      exact ih _ _ rfl
        (hk_fit (some _) _ (fun _ h => (Option.some.inj h).symm))
        (hk_i _ _ rfl)
        (by cases h_mono with | letromem hm => exact hm _ _ rfl)
        (by simpa [Mem.storeBytes, ByteArray.length_toList] using hpre') hb_fit
        (hw _ haNe hmod (by simpa [ByteArray.length_toList] using hlt) ⟨hdisjM, hdisjR⟩)
  | @letfn t_r argts _ f_fuel _ k_fuel hf _ ih =>
    cases h_i with | @letfn _ _ _ f_i _ k_i hf_i hk_i =>
    cases hfit_rel with
    | @letfn _ _ f_fit _ k_fit _ hf_fit hk_fit =>
      obtain ⟨F, hF, hk⟩ := hw
      let g_fuel : FuelFnPair argts t_r := (FuncDef.interp f_i, FuncDef.maxStack f_fit)
      cases h_mono with | letfn hf_mono hmk =>
      have hg_mono : ∀ n₁ n₂, n₁ ≤ n₂ → FnMono n₁ n₂ g_fuel.1 g_fuel.1 :=
        fun _ _ hn => FuncDef.interp_mono hn hf_i hf_mono
      have hg_ok : FuelFnOk argts t_r F g_fuel :=
        ⟨hg_mono, fun maxStk hstk env' sp' state' args Q' hb hsp hq' =>
          FuncDef.exists_fuel hf_fit hf hf_i hf_mono hstk env' sp' state' args Q' hb hsp
            (hF env'.romem state'.mem Q' args hq')⟩
      simp only [Module.interp]
      exact ih F g_fuel hg_ok
        (hk_fit (FuncDef.maxStack f_fit) g_fuel rfl)
        (hk_i g_fuel (FuncDef.interp f_i) rfl)
        (hmk _ _ hg_mono)
        hpre hb_fit hk
  | ret hfs =>
    cases h_i with | ret hfs_i =>
    cases hfit_rel with
    | ret hfs_fit =>
      simp only [Module.staticBounds, Option.some.injEq, Prod.mk.injEq] at hb_fit
      rcases hb_fit with ⟨rfl, rfl⟩
      exact ⟨state, _, _, _, hpre, hw, hfs, hfs_fit, hfs_i, rfl⟩

theorem callInterpFuel_exists_fuel mod (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ (hfit : Module.allocFits mod bs₁ bs₂ bs₃ = true) {Q}
    (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    ∃ fuel r, callInterpFuel fuel mod bs₁ bs₂ bs₃ = .ok r ∧ Q r := by
  unfold Module.allocFits at hfit
  cases hb : Module.staticBounds dataStart (mod FitVar) with
  | none => simp [hb] at hfit
  | some p =>
    rcases p with ⟨endAddr, ⟨omaxStk, ⟨⟩⟩⟩
    cases omaxStk with
    | none => simp [hb] at hfit
    | some maxStk =>
      simp only [hb, decide_eq_true_eq] at hfit
      rcases hfit with ⟨hdataFit, hstkFit⟩
      obtain ⟨state₀, funcs_wp, funcs_fuel, funcs_i, hpre₀, hQ₀, hfs, hfs_fit, hfs_i, hmod_eq⟩ :=
        Module.exists_fuel_aux
          (hwf (fun t => Option t.Interp) Ty.Interp (fun _ => Unit) FuelLabel
            (fun _ _ => Option Nat) FuelFnPair FitRV RF_fit)
          (hwf Ty.Interp Ty.Interp Pre FuelLabel FnWp FuelFnPair EqRV FuelFnOk)
          (hwf Ty.Interp Ty.Interp FuelLabel LabelVal FuelFnPair FnValRes EqRV RF_eq)
          (hwf Ty.Interp Ty.Interp FuelLabel FuelLabel FuelFnPair FuelFnPair EqRV RF_mono)
          MemPrefix.empty hb (by omega) hQ
      obtain ⟨hQ₃, hpre₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ hdataFit hQ₀
      have hf₁ : FuelFnOk _ _ funcs_wp.1 funcs_fuel.1 := by
        cases hfs with | cons hf₁ _ => exact hf₁
      have hf₁_eq : funcs_fuel.1.1 = funcs_i.1 := by
        cases hfs_i with | cons h _ => exact h
      have hf₁_fit : some maxStk = funcs_fuel.1.2 := by
        have hhd : ∀ {fs₁ : fns (fun _ _ => Option Nat) [byteArrayFnSig]}
            {fs₂ : fns FuelFnPair [byteArrayFnSig]},
            Fns.Forall₂ RF_fit [byteArrayFnSig] fs₁ fs₂ →
            fs₁.1 = fs₂.1.2 := by
          intro fs₁ fs₂ h; cases h with | cons h _ => exact h
        exact hhd hfs_fit
      obtain ⟨fuel, state', val, hok, hpost, _⟩ :=
        hf₁.2 maxStk hf₁_fit.symm _ stackTop _ _ _ hpre₃.toMemBounded hstkFit hQ₃
      obtain ⟨bs₁', bs₂', bs₃', hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
      refine ⟨fuel, (bs₁', bs₂', bs₃', val), ?_, hq⟩
      unfold callInterpFuel
      rw [hmod_eq]
      simp only [Res.bind, hdataFit, ↓reduceIte, ← hf₁_eq]
      dsimp only [Mem.storeBytes] at hok ⊢
      rw [hok]
      simp only [hl₁, hl₂, hl₃, ByteArray.mk_toList]

def callInterpOfWp mod (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ (hfit : Module.allocFits mod bs₁ bs₂ bs₃ = true)
    (h : ∃ Q, CallWp mod bs₁ bs₂ bs₃ Q) : ByteArrayRetTy :=
  let f := findFuel (fun fuel => (callInterpFuel fuel mod bs₁ bs₂ bs₃).isOk) (by
    rcases h with ⟨Q, hQ⟩
    obtain ⟨fuel, r, hok, _⟩ := callInterpFuel_exists_fuel mod hwf bs₁ bs₂ bs₃ hfit hQ
    exact ⟨fuel, by simp [hok, Res.isOk]⟩)
  (callInterpFuel f.1 mod bs₁ bs₂ bs₃).getOk f.2

def callInterp : CallInterpTy :=
  fun mod hwf bs₁ bs₂ bs₃ hfit h =>
    callInterpOfWp mod hwf bs₁ bs₂ bs₃ hfit (let ⟨y, hy⟩ := h; ⟨Eq y, hy⟩)

theorem callInterp_sound : CallInterpSound callInterp :=
  fun _ mod hwf bs₁ bs₂ bs₃ _ _ hQ =>
    Res.Sat_getOk _ (callInterpFuel_sound _ mod hwf bs₁ bs₂ bs₃ hQ)

theorem callInterpDeterministic (interp₁ interp₂ : CallInterpTy)
    (h₁ : CallInterpSound interp₁) (h₂ : CallInterpSound interp₂)
    (mod : PModuleTy byteArraySig) (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ (hfit : Module.allocFits mod bs₁ bs₂ bs₃ = true)
    (y : ByteArrayRetTy) (hy : CallWp mod bs₁ bs₂ bs₃ (Eq y)) :
    interp₁ mod hwf bs₁ bs₂ bs₃ hfit ⟨y, hy⟩ =
    interp₂ mod hwf bs₁ bs₂ bs₃ hfit ⟨y, hy⟩ :=
  (h₁ (Eq y) mod hwf bs₁ bs₂ bs₃ hfit ⟨y, hy⟩ hy).symm.trans
    (h₂ (Eq y) mod hwf bs₁ bs₂ bs₃ hfit ⟨y, hy⟩ hy)

end LAsm.MemCfg.Impl.Interp

