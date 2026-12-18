module

public import Simple.MemLemmas
public import Simple.Semantics
public import Simple.MemLemmas
public import Simple.SemanticsLemmas
public import Simple.Interp
public import Simple.SyntaxRelations

@[expose] public section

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
    Q (op.interp argts args) := by
  cases op with
  | const c => rcases args with ⟨⟩; exact h
  | add => rcases args with ⟨a, b, ⟨⟩⟩; exact h
  | mul => rcases args with ⟨a, b, ⟨⟩⟩; exact h
  | div => rcases args with ⟨a, b, ⟨⟩⟩; exact h.2.2 _
  | udiv => rcases args with ⟨a, b, ⟨⟩⟩; exact h.2 _
  | srem => rcases args with ⟨a, b, ⟨⟩⟩; exact h.2.2 _
  | urem => rcases args with ⟨a, b, ⟨⟩⟩; exact h.2 _
  | shl => rcases args with ⟨a, b, ⟨⟩⟩; exact h _ (fun hb => by simp [Nat.mod_eq_of_lt hb])
  | eq => rcases args with ⟨a, b, ⟨⟩⟩; simpa [Op.Wp, Op.interp, boolToBv] using h
  | ne => rcases args with ⟨a, b, ⟨⟩⟩; simpa [Op.Wp, Op.interp, boolToBv] using h
  | _ => exact h _

private theorem memWidth_bytes_pos (mW : MemWidth) : 0 < mW.bytes := by
  cases mW with
  | narrow w => cases w <;> decide
  | data d => cases d with | alu w => cases w <;> decide -- | vec w => cases w <;> decide

theorem MemOp.Wp_interp {ts argts} env state (op : MemOp argts ts) args Q
    (hdisj : env.romem.inter state.mem = ∅)
    (h : op.Wp env state argts args Q) :
    ∃ state' x, op.interp env state argts args = (state', some x) ∧ Q state' x ∧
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

abbrev EqRV : ∀ t, type.Interp t → type.Interp t → Prop := fun _ a b => a = b

def MemBounded (ro m : Mem 64) (sp : BitVec 64) : Prop :=
  (∀ k : BitVec 64, k ∈ ro → k.toNat < dataLimit) ∧
  (∀ k : BitVec 64, k ∈ m → k.toNat < dataLimit ∨ sp.toNat ≤ k.toNat) ∧
  ro.inter m = ∅

private theorem MemBounded.of_subset {ro m m' : Mem 64} {sp : BitVec 64}
    (hb : MemBounded ro m sp) (hsub : ∀ k, k ∈ m' → k ∈ m) : MemBounded ro m' sp :=
  ⟨hb.1, fun k hk => hb.2.1 k (hsub k hk),
   Mem.inter_empty_of_disjoint fun k hkr hkm' =>
     Mem.not_mem_of_inter_empty hb.2.2 hkr (hsub k hkm')⟩

def LabelSound {t : type} (env : Body.Env) (sp : BitVec 64) (Q : Body.State → t.Interp → Prop) :
    ∀ ts, Pre ts → LabelVal ts → Prop :=
  fun _ P l => ∀ state a, MemBounded env.romem state.mem sp → P env state a →
    (l env sp state a).Sat fun r =>
      ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v ∧ (∀ k, k ∈ state'.mem → k ∈ state.mem)

def FnSound : ∀ as t, FnWp as t → FnValRes as t → Prop :=
  fun _ _ F f => ∀ env sp state args Q,
    MemBounded env.romem state.mem sp → F env state args Q →
    (f env sp state args).Sat fun r => Q r.1 r.2 ∧ (∀ k, k ∈ r.1.mem → k ∈ state.mem)

private theorem bv1_cases (c : BitVec 1) : c = 1#1 ∨ c = 0#1 := by
  have hlt := c.isLt
  have : c.toNat = 1 ∨ c.toNat = 0 := by omega
  rcases this with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

theorem Body.sound (fuel : Nat) {t env sp state Q b₁ b₂}
    (h : Body.Forall₂ EqRV (LabelSound env sp Q) FnSound b₁ b₂)
    (hb : MemBounded env.romem state.mem sp)
    (hw : Body.Wp env state b₁ Q) :
    (Body.interp fuel env sp state b₂).Sat fun r =>
      ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v ∧ (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  induction h generalizing state with
  | ret hv =>
    cases hv
    cases hw with | ret hq =>
    exact ⟨state, _, rfl, hq, fun _ hk => hk⟩
  | call hf hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    cases hw with | call hfx hk =>
    refine (hf _ _ _ _ _ hb hfx).bind fun (state', v) ⟨hv, hsub⟩ => ?_
    have hsat := ih v v rfl (hb.of_subset hsub) (hk state' v hv)
    cases hres : Body.interp fuel env sp state' _ <;> simp only [hres, Res.Sat] at hsat ⊢
    rcases hsat with ⟨s'', w, hr, hq, hsub'⟩
    exact ⟨s'', w, hr, hq, fun k hk => hsub k (hsub' k hk)⟩
  | letin hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    cases hw with | letin hop hk =>
    exact ih _ _ (Vars.Forall₂_eq_iff.mpr rfl) hb (hk _ (Op.Wp_interp _ _ _ hop))
  | memop hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    cases hw with | memop hop hk =>
    obtain ⟨state', x, hstep, hq', hsub⟩ := MemOp.Wp_interp _ _ _ _ _ hb.2.2 hop
    simp only [Body.interp, hstep]
    have hsat := ih x x (Vars.Forall₂_eq_iff.mpr rfl) (hb.of_subset hsub) (hk state' x hq')
    cases hres : Body.interp fuel env sp state' _ <;> simp only [hres, Res.Sat] at hsat ⊢
    rcases hsat with ⟨s'', v, hr, hq, hsub'⟩
    exact ⟨s'', v, hr, hq, fun k hk => hsub k (hsub' k hk)⟩
  | @ite c₁ c₂ _ _ _ _ hc _ _ iht ihf =>
    cases hc
    cases hw with | ite ht hf =>
    rcases bv1_cases c₁ with rfl | rfl
    · simpa [Body.interp] using iht hb (ht rfl)
    · simpa [Body.interp] using ihf hb (hf rfl)
  | goto hx hl =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    cases hw with | goto harg =>
    exact hl state _ hb harg
  | @loop _ _ init₁ init₂ body₁ body₂ after₁ after₂ hinit _ _ ihbody ihafter =>
    rw [Vars.Forall₂_eq_iff] at hinit; subst hinit
    suffices ∀ n state a, MemBounded env.romem state.mem sp → Body.Wp env state (.loop a body₁ after₁) Q →
        (Body.interp.runLoop (fun c e s' st a' => Body.interp fuel e s' st
          (body₂ c (fun e' sp' st' b => Body.interp fuel e' sp' st' (after₂ b)) a')) n env sp state a).Sat
          fun r => ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v ∧ (∀ k, k ∈ state'.mem → k ∈ state.mem)
        from this fuel state init₁ hb hw
    intro n
    induction n with
    | zero => exact fun _ _ _ _ => trivial
    | succ n ihn =>
      intro state a hb hw
      cases hw with | loop _ _ hbody hcontinue hafter =>
      exact ihbody _ _ _ _
        (fun state' a' hb' ha' => ihn state' a' hb' (hcontinue state' a' ha'))
        (fun state' b hb' hpb => ihafter b b (Vars.Forall₂_eq_iff.mpr rfl) hb' (hafter state' b hpb))
        a a (Vars.Forall₂_eq_iff.mpr rfl) hb hbody
  | unreach => cases hw

private theorem Mem.getElem?_unmapRegion (m : Mem 64) (p : BitVec 64) (sz : Nat) (k : BitVec 64) :
    (Mem.unmapRegion m p sz)[k]? =
      if ∃ i < sz, k = p + BitVec.ofNat 64 i then none else m[k]? := by
  unfold Mem.unmapRegion
  induction sz with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.ExtHashMap.getElem?_erase, ih]
    by_cases hlast : p + BitVec.ofNat 64 n = k
    · subst hlast
      have hex : ∃ i < n + 1, p + BitVec.ofNat 64 n = p + BitVec.ofNat 64 i := ⟨n, by omega, rfl⟩
      simp only [beq_self_eq_true, ↓reduceIte, hex]
    · have hbeq : (p + BitVec.ofNat 64 n == k) = false := by simp [hlast]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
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
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [Mem.getElem?_unmapRegion]
  by_cases hex : ∃ i < sz, k = p + BitVec.ofNat 64 i
  · rw [ite_eq_left hex]
    have hkb : k ∈ b'.toList.At p := by rw [mem_At_iff, hlen]; exact hex
    symm
    rw [Std.ExtHashMap.getElem?_eq_none]
    intro hkm
    exact Mem.not_mem_of_inter_empty hdisj hkm hkb
  · rw [ite_eq_right hex, ← hunion]
    have hnb : k ∉ b'.toList.At p := by rw [mem_At_iff, hlen]; exact hex
    have hnone : (b'.toList.At p)[k]? = none := by rw [Std.ExtHashMap.getElem?_eq_none]; exact hnb
    change (b'.toList.At p ∪ memM)[k]? = memM[k]?
    rw [Std.ExtHashMap.getElem?_union, hnone]
    cases memM[k]? <;> rfl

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
    dsimp only [Mem.storeBytes] at hk
    change k ∈ m ∪ (List.replicate size.toNat 0).At p at hk
    rw [Std.ExtHashMap.mem_union_iff] at hk
    rcases hk with hkm | hkmb
    · rcases hb.2.1 k hkm with hlt | hge
      · exact .inl hlt
      · exact .inr (by omega)
    · rw [← hlist] at hkmb
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      exact .inr (by omega)
  · apply Mem.inter_empty_of_disjoint
    intro k hkr hk
    dsimp only [Mem.storeBytes] at hk
    change k ∈ m ∪ (List.replicate size.toNat 0).At p at hk
    rw [Std.ExtHashMap.mem_union_iff] at hk
    rcases hk with hkm | hkmb
    · exact Mem.not_mem_of_inter_empty hb.2.2 hkr hkm
    · rw [← hlist] at hkmb
      have h1 := hb.1 k hkr
      have h2 := Mem.mem_At_toNat_range hbound hkmb
      omega

theorem FuncDef.sound (fuel : Nat) {argts t_r} {f₁ : FuncDef WpVar argts t_r}
    {f₂ : FuncDef InterpVar argts t_r}
    (h : FuncDef.Forall₂ EqRV FnSound f₁ f₂) :
    ∀ env sp state args Q,
      MemBounded env.romem state.mem sp →
      FuncDef.Wp ⟨state.mem, env.romem⟩ f₁ args Q →
      (FuncDef.interp fuel f₂ env sp state args).Sat fun r =>
        Q r.1 r.2 ∧ (∀ k, k ∈ r.1.mem → k ∈ state.mem) := by
  induction h with
  | @stackalloc size₁ size₂ alignment k₁ k₂ hsize _ ih =>
    cases hsize
    intro env sp state args Q hb hw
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
      have hsat := ih p p rfl env p ⟨state.mem.storeBytes p (List.replicate size₁.toNat 0)⟩
        args _ hb' hwp'
      refine hsat.bind fun (state', r) ⟨⟨memM, b', hlen', hdisj', hunion', hq⟩, hsub⟩ => ?_
      have hunmap : Mem.unmapRegion state'.mem p size₁.toNat = memM :=
        Mem.unmapRegion_union_At (by rw [ByteArray.length_toList]; exact hlen') hdisj' hunion'
      dsimp only [p, pNat, raw] at hunmap
      simp only [Res.Sat, hunmap]
      exact ⟨hq, Mem.reclaim_mem_subset (by rw [List.length_replicate, ByteArray.length_toList, hlen']) hdisj' hunion' hsub⟩
    · trivial
  | body hf =>
    intro env sp state args Q hb hw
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

private theorem MemPrefix.allocMem {state addr} (h : MemPrefix state addr)
    (alignment : Nat) (hpos : 0 < alignment) (bs : List UInt8)
    (hbound : alignUp addr alignment + bs.length ≤ dataLimit) :
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    let mb := bs.At a
    a ≠ 0#64 ∧
    a.toNat % alignment = 0 ∧
    a.toNat + bs.length < 2 ^ 64 ∧
    state.mem.inter mb = ∅ ∧
    state.romem.inter mb = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes a bs, state.romem⟩ (aligned + bs.length) := by
  intro aligned a mb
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
    by rw [haToNat]; dsimp only [dataLimit] at hbound; omega, hdisjM, hdisjR, by have := h.1; omega, hbound, ?_, ?_⟩
  · intro k hk
    rcases hk with hkm | hkr
    · dsimp only [Mem.storeBytes] at hkm
      change k ∈ state.mem ∪ bs.At a at hkm
      rw [Std.ExtHashMap.mem_union_iff] at hkm
      rcases hkm with hkm | hkmb
      · have := h.2.2.1 k (.inl hkm); omega
      · exact (Mem.mem_At_toNat_range hbound64 hkmb).2
    · have := h.2.2.1 k (.inr hkr); omega
  · apply Mem.inter_empty_of_disjoint
    intro k hkr hk
    dsimp only [Mem.storeBytes] at hk
    change k ∈ state.mem ∪ bs.At a at hk
    rw [Std.ExtHashMap.mem_union_iff] at hk
    rcases hk with hkm | hkmb
    · exact Mem.not_mem_of_inter_empty h.2.2.2 hkr hkm
    · have h1 := h.2.2.1 k (.inr hkr)
      have h2 := (Mem.mem_At_toNat_range hbound64 hkmb).1
      omega

private theorem MemPrefix.allocRomem {state addr} (h : MemPrefix state addr)
    (alignment : Nat) (hpos : 0 < alignment) (bs : List UInt8)
    (hbound : alignUp addr alignment + bs.length ≤ dataLimit) :
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    let mb := bs.At a
    a ≠ 0#64 ∧
    a.toNat % alignment = 0 ∧
    a.toNat + bs.length < 2 ^ 64 ∧
    state.mem.inter mb = ∅ ∧
    state.romem.inter mb = ∅ ∧
    MemPrefix ⟨state.mem, state.romem.storeBytes a bs⟩ (aligned + bs.length) := by
  intro aligned a mb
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
    by rw [haToNat]; dsimp only [dataLimit] at hbound; omega, hdisjM, hdisjR, by have := h.1; omega, hbound, ?_, ?_⟩
  · intro k hk
    rcases hk with hkm | hkr
    · have := h.2.2.1 k (.inl hkm); omega
    · dsimp only [Mem.storeBytes] at hkr
      change k ∈ state.romem ∪ bs.At a at hkr
      rw [Std.ExtHashMap.mem_union_iff] at hkr
      rcases hkr with hkr | hkmb
      · have := h.2.2.1 k (.inr hkr); omega
      · exact (Mem.mem_At_toNat_range hbound64 hkmb).2
  · apply Mem.inter_empty_of_disjoint
    intro k hkr hk
    dsimp only [Mem.storeBytes] at hkr
    change k ∈ state.romem ∪ bs.At a at hkr
    rw [Std.ExtHashMap.mem_union_iff] at hkr
    rcases hkr with hkr | hkmb
    · exact Mem.not_mem_of_inter_empty h.2.2.2 hkr hk
    · have h1 := h.2.2.1 k (.inl hk)
      have h2 := (Mem.mem_At_toNat_range hbound64 hkmb).1
      omega

private theorem MemPrefix.allocByteArray {state addr} (h : MemPrefix state addr)
    (bs : ByteArray) (hbound : addr + bs.size ≤ dataLimit) :
    let a := BitVec.ofNat 64 addr
    a ≠ 0#64 ∧
    a.toNat + bs.size < 2 ^ 64 ∧
    state.mem.inter (bs.toList.At a) = ∅ ∧
    state.romem.inter (bs.toList.At a) = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes a bs.toList, state.romem⟩ (addr + bs.size) := by
  have h' := h.allocMem 1 (by omega) bs.toList (by simpa [alignUp_one, ByteArray.length_toList] using hbound)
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
    h.allocMem alignment hpos (List.replicate size.toNat 0) (by simpa using hbound)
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

theorem Module.sound (fuel : Nat) {sig state addr Q m₁ m₂}
    (h : Module.Forall₂ EqRV FnSound m₁ m₂) (hpre : MemPrefix state addr)
    (hw : Module.Wp state m₁ Q) :
    (Module.interp fuel state addr m₂).Sat fun r =>
      ∃ funcs₁, MemPrefix r.1 r.2.1 ∧ Fns.Forall₂ FnSound sig funcs₁ r.2.2 ∧ Q r.1 funcs₁ := by
  induction h generalizing state addr with
  | letconst hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    obtain ⟨_, hop, hk⟩ := hw
    exact ih _ _ (Vars.Forall₂_eq_iff.mpr rfl) hpre (hk _ (Op.Wp_interp _ _ _ hop))
  | @letmemUninit size₁ size₂ alignment _ _ hsize _ ih =>
    cases hsize
    have hpos : 0 < alignment.bytes := align_bytes_pos alignment
    simp only [Module.interp]
    split
    · next hbound =>
      obtain ⟨hlist, hlen, haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.allocUninit size₁ alignment.bytes hpos hbound
      exact ih _ _ rfl hpre'
        (by simpa [Mem.storeBytes, hlist] using hw _ _ haNe hlen hmod hlt ⟨hdisjM, hdisjR⟩)
    · trivial
  | @letmemLiteral alignment bs _ _ _ ih =>
    have hpos : 0 < alignment.bytes := align_bytes_pos alignment
    simp only [Module.interp]
    split
    · next hbound =>
      obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.allocMem alignment.bytes hpos bs.toList (by simpa [ByteArray.length_toList] using hbound)
      exact ih _ _ rfl (by simpa [ByteArray.length_toList] using hpre')
        (hw _ haNe hmod (by simpa [ByteArray.length_toList] using hlt) ⟨hdisjM, hdisjR⟩)
    · trivial
  | @letromem alignment bs _ _ _ ih =>
    have hpos : 0 < alignment.bytes := align_bytes_pos alignment
    simp only [Module.interp]
    split
    · next hbound =>
      obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.allocRomem alignment.bytes hpos bs.toList (by simpa [ByteArray.length_toList] using hbound)
      exact ih _ _ rfl (by simpa [ByteArray.length_toList] using hpre')
        (hw _ haNe hmod (by simpa [ByteArray.length_toList] using hlt) ⟨hdisjM, hdisjR⟩)
    · trivial
  | letfn hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    refine ih F _ (fun env' sp' state' args Q' hb hq =>
      FuncDef.sound fuel hf env' sp' state' args Q' hb (hF env'.romem state'.mem Q' args hq)) hpre hk
  | export_ hfs => exact ⟨_, hpre, hfs, hw⟩

theorem callInterpFuel_sound (fuel : Nat) mod (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ {Q} (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    (callInterpFuel fuel mod bs₁ bs₂ bs₃).Sat Q := by
  unfold callInterpFuel
  have hmod := Module.sound fuel
    (hwf type.Interp type.Interp Pre LabelVal FnWp FnValRes EqRV FnSound)
    MemPrefix.empty hQ
  refine hmod.bind fun r ⟨funcs₁, hpre₀, hfs, hQ₀⟩ => ?_
  rcases r with ⟨state₀, addr₀, funcs₂⟩
  dsimp only at hpre₀ hfs hQ₀ ⊢
  split
  · next hfit =>
    obtain ⟨hQ₃, hpre₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ hfit hQ₀
    cases hfs with
    | cons hf₁ _ =>
      refine (hf₁ _ _ _ _ _ hpre₃.toMemBounded hQ₃).bind fun (_, _) ⟨hpost, _⟩ => ?_
      obtain ⟨_, _, _, hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
      simpa only [hl₁, hl₂, hl₃, ByteArray.mk_toList, Res.Sat] using hq
  · trivial

abbrev FuelLabel (ts : List type) : Type := Nat → LabelVal ts
abbrev FuelFn (as : List type) (r : type) : Type := Nat → FnValRes as r
abbrev FuelFnPair (as : List type) (r : type) : Type := FuelFn as r × Option Nat
abbrev FuelVar : VarTy := ⟨type.Interp, FuelLabel, FuelFnPair⟩

def LabelMono {ts} (l₁ l₂ : LabelVal ts) : Prop :=
  ∀ env sp state a r, l₁ env sp state a = .ok r → l₂ env sp state a = .ok r

def FnMono {as t} (f₁ f₂ : FnValRes as t) : Prop :=
  ∀ env sp state args r, f₁ env sp state args = .ok r → f₂ env sp state args = .ok r

def RL_mono (n₁ n₂ : Nat) : ∀ ts, FuelLabel ts → FuelLabel ts → Prop :=
  fun _ l₁ l₂ => LabelMono (l₁ n₁) (l₂ n₂)

def RF_mono (n₁ n₂ : Nat) : ∀ as t, FuelFnPair as t → FuelFnPair as t → Prop :=
  fun _ _ f₁ f₂ => FnMono (f₁.1 n₁) (f₂.1 n₂)

def Body.instFuel (fuel : Nat) {t : type} :
    Body FuelVar t → Body InterpVar t
  | .ret v => .ret v
  | .call f x k => .call (f.1 fuel) x (fun r => instFuel fuel (k r))
  | .letin l args op k => .letin l args op (fun x => instFuel fuel (k x))
  | .memop l args op k => .memop l args op (fun x => instFuel fuel (k x))
  | .ite c e_t e_f => .ite c (instFuel fuel e_t) (instFuel fuel e_f)
  | .goto args l => .goto args (l fuel)
  | .loop init body after =>
    .loop init
      (fun c b a => instFuel fuel (body (fun _ => c) (fun _ => b) a))
      (fun b => instFuel fuel (after b))
  | .unreach => .unreach

def FuncDef.instFuel (fuel : Nat) {argts t_r} :
    FuncDef FuelVar argts t_r → FuncDef InterpVar argts t_r
  | .stackalloc size alignment k => .stackalloc size alignment (fun a => instFuel fuel (k a))
  | .body f => .body (fun args => Body.instFuel fuel (f args))

def fnsMap {F₁ F₂ : List type → type → Type} (fF : ∀ {as t}, F₁ as t → F₂ as t) :
    ∀ {sig}, fns F₁ sig → fns F₂ sig
  | [], () => ()
  | (_, _) :: _, (f, fs) => (fF f, fnsMap fF fs)

theorem fnsMap_eq_of_forall₂ {F₁ F₂ : List type → type → Type}
    (fF : ∀ {as t}, F₁ as t → F₂ as t) {sig}
    {fs₁ : fns F₁ sig} {fs₂ : fns F₂ sig}
    (h : Fns.Forall₂ (fun _ _ a b => fF a = b) sig fs₁ fs₂) :
    fnsMap fF fs₁ = fs₂ := by
  induction h with
  | nil => rfl
  | cons hf _ ih => exact Prod.ext hf ih

theorem fnsMap_congr_of_forall₂ {F₁ F₂ : List type → type → Type}
    (fF : ∀ {as t}, F₁ as t → F₂ as t) {sig}
    {fs₁ fs₂ : fns F₁ sig}
    (h : Fns.Forall₂ (fun _ _ a b => fF a = fF b) sig fs₁ fs₂) :
    fnsMap fF fs₁ = fnsMap fF fs₂ := by
  induction h with
  | nil => rfl
  | cons hf _ ih => exact Prod.ext hf ih

def Module.instFuel (fuel : Nat) {sig} :
    Module FuelVar sig → Module InterpVar sig
  | .letconst argts args op k => .letconst argts args op (fun r => instFuel fuel (k r))
  | .letmemUninit size alignment k => .letmemUninit size alignment (fun a => instFuel fuel (k a))
  | .letmemLiteral alignment bs k => .letmemLiteral alignment bs (fun a => instFuel fuel (k a))
  | .letromem alignment bs k => .letromem alignment bs (fun a => instFuel fuel (k a))
  | .letfn argts f k =>
    .letfn argts (FuncDef.instFuel fuel f)
      (fun g => instFuel fuel (k (fun _ => g, none)))
  | .export_ fs => .export_ (fnsMap (fun f => f.1 fuel) fs)

private theorem runLoop_mono {α}
    {step₁ step₂ : (Body.Env → BitVec 64 → Body.State → α → Res AnyVal) →
      Body.Env → BitVec 64 → Body.State → α → Res AnyVal}
    (hstep : ∀ c₁ c₂, (∀ e sp s a r, c₁ e sp s a = .ok r → c₂ e sp s a = .ok r) →
      ∀ e sp s a r, step₁ c₁ e sp s a = .ok r → step₂ c₂ e sp s a = .ok r)
    {k₁ k₂} (hk : k₁ ≤ k₂) {e sp s a r}
    (hok : Body.interp.runLoop step₁ k₁ e sp s a = .ok r) :
    Body.interp.runLoop step₂ k₂ e sp s a = .ok r := by
  induction k₁ generalizing k₂ e sp s a r with
  | zero => cases hok
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      exact hstep _ _ (fun _ _ _ _ _ h => ih (k₂ := k₂) (by omega) h) e sp s a r hok

theorem Body.instFuel_interp_mono {t n₁ n₂} (hn : n₁ ≤ n₂)
    {b₁ : Body FuelVar t} {b₂}
    (h : Body.Forall₂ EqRV (RL_mono n₁ n₂) (RF_mono n₁ n₂) b₁ b₂) {env sp state r}
    (hok : Body.interp n₁ env sp state (b₁.instFuel n₁) = .ok r) :
    Body.interp n₂ env sp state (b₂.instFuel n₂) = .ok r := by
  induction h generalizing env sp state r with
  | ret hv => cases hv; exact hok
  | call hf hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    simp only [Body.instFuel, Body.interp] at hok ⊢
    obtain ⟨⟨_, _⟩, hfv, hk⟩ := Res.bind_eq_ok hok
    rw [hf _ _ _ _ _ hfv]
    exact ih _ _ rfl hk
  | letin hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    exact ih _ _ (Vars.Forall₂_eq_iff.mpr rfl) hok
  | memop hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    simp only [Body.instFuel, Body.interp] at hok ⊢
    cases hstep : MemOp.interp env state _ _ _ with
    | mk state' ox =>
      rw [hstep] at hok
      cases ox with
      | none => cases hok
      | some x => exact ih x x (Vars.Forall₂_eq_iff.mpr rfl) hok
  | ite hc _ _ iht ihf =>
    cases hc
    simp only [Body.instFuel, Body.interp] at hok ⊢
    split at hok
    · next h => rw [ite_eq_left h]; exact iht hok
    · next h => rw [ite_eq_right h]; exact ihf hok
  | goto hx hl =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    exact hl _ _ _ _ _ hok
  | @loop _ _ init₁ init₂ body₁ body₂ after₁ after₂ hinit _ _ ihbody ihafter =>
    rw [Vars.Forall₂_eq_iff] at hinit; subst hinit
    exact runLoop_mono
      (fun c₁ c₂ hc e sp' s a _ hr =>
        ihbody (fun _ => c₁) (fun _ => c₂)
          (fun _ e' sp'' s' b => Body.interp n₁ e' sp'' s' (Body.instFuel n₁ (after₁ b)))
          (fun _ e' sp'' s' b => Body.interp n₂ e' sp'' s' (Body.instFuel n₂ (after₂ b)))
          hc (fun _ _ _ b _ h => ihafter b b (Vars.Forall₂_eq_iff.mpr rfl) h)
          a a (Vars.Forall₂_eq_iff.mpr rfl) (env := e) (sp := sp') (state := s) hr)
      hn hok
  | unreach => cases hok

theorem FuncDef.instFuel_interp_mono {argts t_r n₁ n₂} (hn : n₁ ≤ n₂)
    {f₁ f₂ : FuncDef FuelVar argts t_r}
    (h : FuncDef.Forall₂ EqRV (RF_mono n₁ n₂) f₁ f₂) {env sp state args r}
    (hok : FuncDef.interp n₁ (f₁.instFuel n₁) env sp state args = .ok r) :
    FuncDef.interp n₂ (f₂.instFuel n₂) env sp state args = .ok r := by
  induction h generalizing env sp state args r with
  | stackalloc hsize _ ih =>
    cases hsize
    simp only [FuncDef.instFuel, FuncDef.interp] at hok ⊢
    split at hok
    · next hroom =>
      rw [ite_eq_left hroom]
      obtain ⟨⟨s', v⟩, hrec, hret⟩ := Res.bind_eq_ok hok
      rw [ih _ _ rfl hrec]
      exact hret
    · cases hok
  | body hf =>
    simp only [FuncDef.instFuel, FuncDef.interp] at hok ⊢
    obtain ⟨v, hb, hget⟩ := Res.bind_eq_ok hok
    rw [Body.instFuel_interp_mono hn (hf (RL_mono n₁ n₂) args args (Vars.Forall₂_eq_iff.mpr rfl)) hb]
    exact hget

theorem Body.instFuel_eq {t} n {b₁ : Body FuelVar t} {b₂}
    (h : Body.Forall₂ EqRV (fun _ l₁ l₂ => l₁ n = l₂) (fun _ _ f₁ f₂ => f₁.1 n = f₂) b₁ b₂) :
    b₁.instFuel n = b₂ := by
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

theorem Body.instFuel_congr {t} n {b₁ b₂ : Body FuelVar t}
    (h : Body.Forall₂ EqRV (fun _ l₁ l₂ => l₁ n = l₂ n) (fun _ _ f₁ f₂ => f₁.1 n = f₂.1 n) b₁ b₂) :
    b₁.instFuel n = b₂.instFuel n := by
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

theorem FuncDef.instFuel_eq {argts t_r} n {f₁ : FuncDef FuelVar argts t_r} {f₂}
    (h : FuncDef.Forall₂ EqRV (fun _ _ g₁ g₂ => g₁.1 n = g₂) f₁ f₂) :
    f₁.instFuel n = f₂ := by
  induction h with
  | stackalloc hsize _ ih =>
    cases hsize
    simp only [FuncDef.instFuel]
    congr 1; funext a; exact ih a a rfl
  | body hf =>
    simp only [FuncDef.instFuel]
    congr 1; funext args
    exact Body.instFuel_eq n (hf (fun _ l₁ l₂ => l₁ n = l₂) args args (Vars.Forall₂_eq_iff.mpr rfl))

theorem FuncDef.instFuel_congr {argts t_r} n {f₁ f₂ : FuncDef FuelVar argts t_r}
    (h : FuncDef.Forall₂ EqRV (fun _ _ g₁ g₂ => g₁.1 n = g₂.1 n) f₁ f₂) :
    f₁.instFuel n = f₂.instFuel n := by
  induction h with
  | stackalloc hsize _ ih =>
    cases hsize
    simp only [FuncDef.instFuel]
    congr 1; funext a; exact ih a a rfl
  | body hf =>
    simp only [FuncDef.instFuel]
    congr 1; funext args
    exact Body.instFuel_congr n (hf (fun _ l₁ l₂ => l₁ n = l₂ n) args args (Vars.Forall₂_eq_iff.mpr rfl))

theorem Module.instFuel_eq {sig} n {m₁ : Module FuelVar sig} {m₂}
    (h : Module.Forall₂ EqRV (fun _ _ f₁ f₂ => f₁.1 n = f₂) m₁ m₂) :
    m₁.instFuel n = m₂ := by
  induction h with
  | letconst hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    simp only [Module.instFuel]
    congr 1; funext r; exact ih r r (Vars.Forall₂_eq_iff.mpr rfl)
  | letmemUninit hsize _ ih =>
    cases hsize
    simp only [Module.instFuel]
    congr 1; funext a; exact ih a a rfl
  | letmemLiteral _ ih | letromem _ ih =>
    simp only [Module.instFuel]
    congr 1; funext a; exact ih a a rfl
  | letfn hf _ ih =>
    simp only [Module.instFuel, FuncDef.instFuel_eq n hf]
    congr 1; funext g; exact ih _ _ rfl
  | export_ hfs =>
    simp only [Module.instFuel, fnsMap_eq_of_forall₂ (fun {_ _} (f : FuelFnPair _ _) => f.1 n) hfs]

theorem Module.instFuel_congr {sig} n {m₁ m₂ : Module FuelVar sig}
    (h : Module.Forall₂ EqRV (fun _ _ f₁ f₂ => f₁.1 n = f₂.1 n) m₁ m₂) :
    m₁.instFuel n = m₂.instFuel n := by
  induction h with
  | letconst hx _ ih =>
    rw [Vars.Forall₂_eq_iff] at hx; subst hx
    simp only [Module.instFuel]
    congr 1; funext r; exact ih r r (Vars.Forall₂_eq_iff.mpr rfl)
  | letmemUninit hsize _ ih =>
    cases hsize
    simp only [Module.instFuel]
    congr 1; funext a; exact ih a a rfl
  | letmemLiteral _ ih | letromem _ ih =>
    simp only [Module.instFuel]
    congr 1; funext a; exact ih a a rfl
  | letfn hf _ ih =>
    simp only [Module.instFuel, FuncDef.instFuel_congr n hf]
    congr 1; funext g; exact ih _ _ rfl
  | export_ hfs =>
    simp only [Module.instFuel, fnsMap_congr_of_forall₂ (fun {_ _} (f : FuelFnPair _ _) => f.1 n) hfs]

def FitRV : ∀ t, Option (type.Interp t) → type.Interp t → Prop :=
  fun _ ov v => ∀ x, ov = some x → x = v

private theorem varsNone_FitRV : ∀ (l : List type) (xs : vars type.Interp l),
    Vars.Forall₂ FitRV l (varsNone l) xs
  | [], () => trivial
  | _ :: ts, (_, xs) => ⟨(fun _ h => nomatch h), varsNone_FitRV ts xs⟩

private theorem varsSome_FitRV : ∀ {l : List type} (xs : vars type.Interp l),
    Vars.Forall₂ FitRV l (varsSome xs) xs
  | [], () => trivial
  | _ :: _, (_, xs) => ⟨fun _ h => (Option.some.inj h).symm, varsSome_FitRV xs⟩

private theorem varsSeq_FitRV : ∀ {l : List type} {oxs : vars (fun t => Option t.Interp) l}
    {xs : vars type.Interp l} {ys : vars type.Interp l},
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

def FuelLabelOk {t : type} (env : Body.Env) (sp : BitVec 64) (Q : Body.State → t.Interp → Prop) :
    ∀ ts, Pre ts → FuelLabel ts → Prop :=
  fun _ P l =>
    (∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (l n₁) (l n₂)) ∧
    (∀ state a, MemBounded env.romem state.mem sp → P env state a →
      ∃ n state' v, l n env sp state a = .ok ⟨state', t, v⟩ ∧ Q state' v ∧
        (∀ k, k ∈ state'.mem → k ∈ state.mem))

def FuelFnOk : ∀ as t, FnWp as t → FuelFnPair as t → Prop :=
  fun _ _ F fp =>
    (∀ n₁ n₂, n₁ ≤ n₂ → FnMono (fp.1 n₁) (fp.1 n₂)) ∧
    (∀ maxStk, fp.2 = some maxStk →
      ∀ env sp state args Q,
        MemBounded env.romem state.mem sp →
        dataLimit + maxStk ≤ sp.toNat →
        F env state args Q →
        ∃ n state' v, fp.1 n env sp state args = .ok (state', v) ∧ Q state' v ∧
          (∀ k, k ∈ state'.mem → k ∈ state.mem))

def RF_fit : ∀ as t, Option Nat → FuelFnPair as t → Prop :=
  fun _ _ o fp => o = fp.2

theorem Body.exists_fuel {t env sp state Q b₁} {b₂ : Body FuelVar t} {b_fit : Body FitVar t}
    {s_need : Nat}
    (hw : Body.Wp env state b₁ Q)
    (hb : MemBounded env.romem state.mem sp)
    (hfit_rel : Body.Forall₂ FitRV (fun _ _ _ => True) RF_fit b_fit b₂)
    (h_sem : Body.Forall₂ EqRV (FuelLabelOk env sp Q) FuelFnOk b₁ b₂)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → Body.Forall₂ EqRV (RL_mono n₁ n₂) (RF_mono n₁ n₂) b₂ b₂)
    (hstk : Body.maxStack b_fit = some s_need)
    (hsp : dataLimit + s_need ≤ sp.toNat) :
    ∃ n state' v,
      Body.interp n env sp state (b₂.instFuel n) = .ok ⟨state', t, v⟩ ∧ Q state' v ∧
        (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  revert b₂ b_fit s_need
  induction hw with
  | ret hq =>
    intro _ _ _ _ h_sem _ _ _
    cases h_sem with | ret hv =>
    cases hv
    exact ⟨0, _, _, rfl, hq, fun _ hk => hk⟩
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
                Body.Forall₂ EqRV (RL_mono a b) (RF_mono a b) (k₂ r) (k₂ r) :=
              fun a b hab => by cases h_mono a b hab with | call _ _ hm => exact hm r r rfl
            obtain ⟨n₂, state₂, v, hkv, hq, hsub₂⟩ :=
              ih state₁ r hq' (hb.of_subset hsub₁)
                (hk_fit none r (fun _ h => nomatch h)) (hrel_k r r rfl) h_mono_k hkf (by omega)
            refine ⟨max n₁ n₂, state₂, v, ?_, hq, fun k hk => hsub₁ k (hsub₂ k hk)⟩
            simp only [Body.instFuel, Body.interp]
            rw [hrel_f.1 n₁ (max n₁ n₂) (Nat.le_max_left _ _) _ _ _ _ _ hfr]
            exact Body.instFuel_interp_mono (Nat.le_max_right _ _)
              (h_mono_k n₂ (max n₁ n₂) (Nat.le_max_right _ _)) hkv
  | @letin state _ _ _ Q' argts args op hop _ ih =>
    intro _ _ s_need hfit_rel h_sem h_mono hstk hsp
    cases h_sem with
    | @letin _ _ _ _ _ _ k₂ hxe hrel_k =>
      rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
      cases hfit_rel with
      | @letin _ _ _ _ _ k_fit _ _ hk_fit =>
        dsimp only [Body.instFuel, Body.interp]
        exact ih (op.interp argts args) (Op.Wp_interp op args (Q' state) hop) hb
          (hk_fit (varsNone _) _ (varsNone_FitRV _ _))
          (hrel_k _ _ (Vars.Forall₂_eq_iff.mpr rfl))
          (fun a b hab => by
            cases h_mono a b hab with | letin _ hm => exact hm _ _ (Vars.Forall₂_eq_iff.mpr rfl))
          hstk hsp
  | @memop state _ _ _ Q' argts args op hop _ ih =>
    intro _ _ s_need hfit_rel h_sem h_mono hstk hsp
    cases h_sem with
    | @memop _ _ _ _ _ _ k₂ hxe hrel_k =>
      rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
      cases hfit_rel with
      | @memop _ _ _ _ _ k_fit _ _ hk_fit =>
        obtain ⟨state', x, hstep, hq', hsub₁⟩ := MemOp.Wp_interp env state op args Q' hb.2.2 hop
        obtain ⟨n, state'', v, hok, hq, hsub₂⟩ :=
          ih state' x hq' (hb.of_subset hsub₁)
            (hk_fit (varsNone _) x (varsNone_FitRV _ _))
            (hrel_k x x (Vars.Forall₂_eq_iff.mpr rfl))
            (fun a b hab => by
              cases h_mono a b hab with | memop _ hm => exact hm x x (Vars.Forall₂_eq_iff.mpr rfl))
            hstk hsp
        exact ⟨n, state'', v, by simp only [Body.instFuel, Body.interp, hstep]; exact hok, hq,
          fun k hk => hsub₁ k (hsub₂ k hk)⟩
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
            · simpa [Body.instFuel, Body.interp] using
                iht rfl hb hfit_t hrel_t
                  (fun a b hab => by cases h_mono a b hab with | ite _ hm _ => exact hm)
                  hst (by omega)
            · simpa [Body.instFuel, Body.interp] using
                ihf rfl hb hfit_f hrel_f
                  (fun a b hab => by cases h_mono a b hab with | ite _ _ hm => exact hm)
                  hsf (by omega)
  | goto hl =>
    intro _ _ _ _ h_sem _ _ _
    cases h_sem with | goto hxe hrel_l =>
      rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
      exact hrel_l.2 _ _ hb hl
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
                Body.Forall₂ EqRV (RL_mono n₁ n₂) (RF_mono n₁ n₂)
                  (.loop a body₂ after₂) (.loop a body₂ after₂) :=
              fun _ n₁ n₂ hn => by
                cases h_mono n₁ n₂ hn with
                | loop _ hmb hma => exact .loop (Vars.Forall₂_eq_iff.mpr rfl) hmb hma
            have h_mono_after : ∀ b n₁ n₂, n₁ ≤ n₂ →
                Body.Forall₂ EqRV (RL_mono n₁ n₂) (RF_mono n₁ n₂) (after₂ b) (after₂ b) :=
              fun b n₁ n₂ hn => by
                cases h_mono n₁ n₂ hn with
                | loop _ _ hma => exact hma b b (Vars.Forall₂_eq_iff.mpr rfl)
            have hc_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (c_fuel n₁) (c_fuel n₂) :=
              fun n₁ n₂ hn _ _ _ a _ hok => Body.instFuel_interp_mono hn (h_mono_loop a n₁ n₂ hn) hok
            have hb_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (b_fuel n₁) (b_fuel n₂) :=
              fun n₁ n₂ hn _ _ _ b _ hok => Body.instFuel_interp_mono hn (h_mono_after b n₁ n₂ hn) hok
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
              let nextCont : LabelVal t_c := Body.interp.runLoop (fun c e sp' s x =>
                Body.interp (n + 1) e sp' s
                  (Body.instFuel (n + 1) (body₂ (fun _ => c)
                    (fun _ => fun e' sp'' s' b => Body.interp (n + 1) e' sp'' s' (Body.instFuel (n + 1) (after₂ b))) x))) n
              let nextBrk : LabelVal t_b :=
                fun e' sp'' s' b => Body.interp (n + 1) e' sp'' s' (Body.instFuel (n + 1) (after₂ b))
              have hstep_mono : LabelMono (c_fuel n) nextCont :=
                fun _ _ _ _ _ hr =>
                  runLoop_mono
                    (fun c₁ c₂ hc e sp' s x _ h =>
                      Body.instFuel_interp_mono (Nat.le_succ n)
                        (hmb (fun _ => c₁) (fun _ => c₂)
                          (fun _ e' sp'' s' b => Body.interp n e' sp'' s' (Body.instFuel n (after₂ b)))
                          (fun _ e' sp'' s' b => Body.interp (n + 1) e' sp'' s' (Body.instFuel (n + 1) (after₂ b)))
                          hc (fun _ _ _ b _ hb => Body.instFuel_interp_mono (Nat.le_succ n)
                            (hma b b (Vars.Forall₂_eq_iff.mpr rfl)) hb)
                          x x (Vars.Forall₂_eq_iff.mpr rfl))
                        (env := e) (sp := sp') (state := s) h)
                    (Nat.le_refl n) hr
              exact Body.instFuel_interp_mono (Nat.le_succ n)
                (hmb c_fuel (fun _ => nextCont) b_fuel (fun _ => nextBrk)
                  hstep_mono (hb_mono n (n + 1) (Nat.le_succ n)) arg arg (Vars.Forall₂_eq_iff.mpr rfl)) hok

theorem FuncDef.exists_fuel {argts t_r} {f₁ : FuncDef WpVar argts t_r}
    {f₂ : FuncDef FuelVar argts t_r} {f_fit : FuncDef FitVar argts t_r} {maxStk : Nat}
    (hfit_rel : FuncDef.Forall₂ FitRV RF_fit f_fit f₂)
    (h_sem : FuncDef.Forall₂ EqRV FuelFnOk f₁ f₂)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → FuncDef.Forall₂ EqRV (RF_mono n₁ n₂) f₂ f₂)
    (hstk : FuncDef.maxStack f_fit = some maxStk) :
    ∀ env sp state args Q,
      MemBounded env.romem state.mem sp →
      dataLimit + maxStk ≤ sp.toNat →
      FuncDef.Wp ⟨state.mem, env.romem⟩ f₁ args Q →
      ∃ n state' v,
        FuncDef.interp n (f₂.instFuel n) env sp state args = .ok (state', v) ∧ Q state' v ∧
          (∀ k, k ∈ state'.mem → k ∈ state.mem) := by
  induction h_sem generalizing f_fit maxStk with
  | @stackalloc size₁ size₂ alignment k₁ k₂ hsize _ ih =>
    cases hsize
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
          have h_mono_k : ∀ a b, a ≤ b → FuncDef.Forall₂ EqRV (RF_mono a b) (k₂ p) (k₂ p) :=
            fun a b hab => by cases h_mono a b hab with | stackalloc _ hm => exact hm p p rfl
          obtain ⟨fuel, state', v, hok, ⟨memM, b', hlen', hdisj', hunion', hq⟩, hsub⟩ :=
            ih p p rfl (hk_fit none p (fun _ h => nomatch h)) h_mono_k hrest
              env p ⟨state.mem.storeBytes p (List.replicate s.toNat 0)⟩ args _
              hb' hpGeRest hwp'
          have hunmap : Mem.unmapRegion state'.mem p s.toNat = memM :=
            Mem.unmapRegion_union_At (by rw [ByteArray.length_toList]; exact hlen') hdisj' hunion'
          refine ⟨fuel, ⟨memM⟩, v, ?_, hq,
            Mem.reclaim_mem_subset (by rw [List.length_replicate, ByteArray.length_toList, hlen']) hdisj' hunion' hsub⟩
          dsimp only [p, pNat, raw] at hok hunmap
          simp only [FuncDef.instFuel, FuncDef.interp, hroom, ↓reduceIte, hok, Res.bind, hunmap]
  | body hf =>
    cases hfit_rel with
    | body hfit_b =>
      intro env sp state args Q hb hsp hw
      obtain ⟨fuel, state', v, hok, hq, hsub⟩ :=
        Body.exists_fuel hw hb
          (hfit_b (fun _ _ _ => True) (varsNone _) args (varsNone_FitRV _ _))
          (hf (FuelLabelOk env sp Q) args args (Vars.Forall₂_eq_iff.mpr rfl))
          (fun n₁ n₂ hn => by
            cases h_mono n₁ n₂ hn with
            | body hm => exact hm (RL_mono n₁ n₂) args args (Vars.Forall₂_eq_iff.mpr rfl))
          hstk hsp
      exact ⟨fuel, state', v, by simp only [FuncDef.instFuel, FuncDef.interp, hok, Res.bind, AnyVal.get_mk],
        hq, hsub⟩

theorem Module.staticBounds_addr_le (addr : Nat) {sig} {m : Module FitVar sig} {res}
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
  | export_ _ =>
    simp only [Module.staticBounds, Option.some.injEq] at h
    subst h
    exact Nat.le_refl _

theorem Module.exists_fuel_aux {sig state addr Q m_wp}
    {m_fuel : Module FuelVar sig} {m_fit : Module FitVar sig} {endAddr fs_fit}
    (hfit_rel : Module.Forall₂ FitRV RF_fit m_fit m_fuel)
    (h_sem : Module.Forall₂ EqRV FuelFnOk m_wp m_fuel)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → Module.Forall₂ EqRV (RF_mono n₁ n₂) m_fuel m_fuel)
    (h_eq : ∀ n, Module.Forall₂ EqRV (fun _ _ f₁ f₂ => f₁.1 n = f₂.1 n) m_fuel m_fuel)
    (hpre : MemPrefix state addr)
    (hb_fit : Module.staticBounds addr m_fit = some (endAddr, fs_fit))
    (hlim : endAddr ≤ dataLimit)
    (hw : Module.Wp state m_wp Q) :
    ∃ state₀ funcs_wp funcs_fuel,
      MemPrefix state₀ endAddr ∧
      Q state₀ funcs_wp ∧
      Fns.Forall₂ FuelFnOk sig funcs_wp funcs_fuel ∧
      Fns.Forall₂ RF_fit sig fs_fit funcs_fuel ∧
      ∀ n, Module.interp n state addr (m_fuel.instFuel n) =
        .ok (state₀, endAddr, fnsMap (fun f => f.1 n) funcs_fuel) := by
  induction h_sem generalizing state addr m_fit with
  | @letconst _ argts args₁ args₂ op _ _ hxe _ ih =>
    rw [Vars.Forall₂_eq_iff] at hxe; subst hxe
    cases hfit_rel with
    | @letconst _ _ args_fit _ _ k_fit _ hargs_fit hk_fit =>
      obtain ⟨_, hop, hk⟩ := hw
      have hres_fit : Vars.Forall₂ FitRV _
          (match varsSeq args_fit with
           | some xs => varsSome (op.interp argts xs)
           | none => varsNone _)
          (op.interp argts args₁) := by
        cases hseq : varsSeq args_fit with
        | none => exact varsNone_FitRV _ _
        | some xs =>
          have hEq := varsSeq_FitRV hargs_fit hseq
          subst hEq
          exact varsSome_FitRV _
      exact ih _ _ (Vars.Forall₂_eq_iff.mpr rfl)
        (hk_fit _ _ hres_fit)
        (fun a b hab => by
          cases h_mono a b hab with | letconst _ hm => exact hm _ _ (Vars.Forall₂_eq_iff.mpr rfl))
        (fun n => by
          cases h_eq n with | letconst _ he => exact he _ _ (Vars.Forall₂_eq_iff.mpr rfl))
        hpre hb_fit (hk _ (Op.Wp_interp _ _ _ hop))
  | @letmemUninit size₁ size₂ alignment _ _ hsize _ ih =>
    cases hsize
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
        obtain ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hfs_fit, hrun⟩ :=
          ih _ _ rfl
            (hk_fit (some _) _ (fun _ h => (Option.some.inj h).symm))
            (fun a b hab => by cases h_mono a b hab with | letmemUninit _ hm => exact hm _ _ rfl)
            (fun n => by cases h_eq n with | letmemUninit _ he => exact he _ _ rfl)
            hpre' hb_fit
            (by simpa [Mem.storeBytes, hlist] using hw _ _ haNe hlen hmod hlt ⟨hdisjM, hdisjR⟩)
        refine ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hfs_fit, fun fuel => ?_⟩
        simp only [Module.instFuel, Module.interp, hstep, ↓reduceIte]
        exact hrun fuel
  | @letmemLiteral alignment bs _ _ _ ih =>
    cases hfit_rel with
    | @letmemLiteral _ _ k_fit _ hk_fit =>
      have hpos : 0 < alignment.bytes := align_bytes_pos alignment
      rw [Module.staticBounds.eq_def] at hb_fit
      simp only at hb_fit
      have hstep : alignUp addr alignment.bytes + bs.size ≤ dataLimit :=
        Nat.le_trans (Module.staticBounds_addr_le _ hb_fit) hlim
      obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.allocMem alignment.bytes hpos bs.toList (by simpa [ByteArray.length_toList] using hstep)
      obtain ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hfs_fit, hrun⟩ :=
        ih _ _ rfl
          (hk_fit (some _) _ (fun _ h => (Option.some.inj h).symm))
          (fun a b hab => by cases h_mono a b hab with | letmemLiteral hm => exact hm _ _ rfl)
          (fun n => by cases h_eq n with | letmemLiteral he => exact he _ _ rfl)
          (by simpa [Mem.storeBytes, ByteArray.length_toList] using hpre') hb_fit
          (hw _ haNe hmod (by simpa [ByteArray.length_toList] using hlt) ⟨hdisjM, hdisjR⟩)
      refine ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hfs_fit, fun fuel => ?_⟩
      simp only [Module.instFuel, Module.interp, hstep, ↓reduceIte]
      exact hrun fuel
  | @letromem alignment bs _ _ _ ih =>
    cases hfit_rel with
    | @letromem _ _ k_fit _ hk_fit =>
      have hpos : 0 < alignment.bytes := align_bytes_pos alignment
      rw [Module.staticBounds.eq_def] at hb_fit
      simp only at hb_fit
      have hstep : alignUp addr alignment.bytes + bs.size ≤ dataLimit :=
        Nat.le_trans (Module.staticBounds_addr_le _ hb_fit) hlim
      obtain ⟨haNe, hmod, hlt, hdisjM, hdisjR, hpre'⟩ :=
        hpre.allocRomem alignment.bytes hpos bs.toList (by simpa [ByteArray.length_toList] using hstep)
      obtain ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hfs_fit, hrun⟩ :=
        ih _ _ rfl
          (hk_fit (some _) _ (fun _ h => (Option.some.inj h).symm))
          (fun a b hab => by cases h_mono a b hab with | letromem hm => exact hm _ _ rfl)
          (fun n => by cases h_eq n with | letromem he => exact he _ _ rfl)
          (by simpa [Mem.storeBytes, ByteArray.length_toList] using hpre') hb_fit
          (hw _ haNe hmod (by simpa [ByteArray.length_toList] using hlt) ⟨hdisjM, hdisjR⟩)
      refine ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hfs_fit, fun fuel => ?_⟩
      simp only [Module.instFuel, Module.interp, hstep, ↓reduceIte]
      exact hrun fuel
  | @letfn t_r argts _ f_fuel _ k_fuel hf _ ih =>
    cases hfit_rel with
    | @letfn _ _ f_fit _ k_fit _ hf_fit hk_fit =>
      obtain ⟨F, hF, hk⟩ := hw
      let g_fuel : FuelFnPair argts t_r :=
        (fun n => FuncDef.interp n (f_fuel.instFuel n), FuncDef.maxStack f_fit)
      have hf_mono : ∀ n₁ n₂, n₁ ≤ n₂ → FuncDef.Forall₂ EqRV (RF_mono n₁ n₂) f_fuel f_fuel :=
        fun n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | letfn hmf _ => exact hmf
      have hg_mono : ∀ n₁ n₂, n₁ ≤ n₂ → FnMono (g_fuel.1 n₁) (g_fuel.1 n₂) :=
        fun n₁ n₂ hn _ _ _ _ _ hok => FuncDef.instFuel_interp_mono hn (hf_mono n₁ n₂ hn) hok
      have hg_ok : FuelFnOk argts t_r F g_fuel :=
        ⟨hg_mono, fun maxStk hstk env' sp' state' args Q' hb hsp hq' =>
          FuncDef.exists_fuel hf_fit hf hf_mono hstk env' sp' state' args Q' hb hsp
            (hF env'.romem state'.mem Q' args hq')⟩
      obtain ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hfs_fit, hrun⟩ :=
        ih F g_fuel hg_ok (hk_fit (FuncDef.maxStack f_fit) g_fuel rfl)
          (fun n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | letfn _ hmk => exact hmk _ _ (hg_mono n₁ n₂ hn))
          (fun n => by cases h_eq n with | letfn _ hke => exact hke _ _ rfl)
          hpre hb_fit hk
      refine ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hfs_fit, fun n => ?_⟩
      simp only [Module.instFuel, Module.interp]
      have hcongr :
          Module.instFuel n (k_fuel (fun _ => g_fuel.1 n, none)) = Module.instFuel n (k_fuel g_fuel) := by
        cases h_eq n with
        | letfn _ hke => exact Module.instFuel_congr n (hke (fun _ => g_fuel.1 n, none) g_fuel rfl)
      rw [hcongr, hrun n]
  | export_ hfs =>
    cases hfit_rel with
    | export_ hfs_fit =>
      simp only [Module.staticBounds, Option.some.injEq, Prod.mk.injEq] at hb_fit
      rcases hb_fit with ⟨rfl, rfl⟩
      exact ⟨state, _, _, hpre, hw, hfs, hfs_fit, fun _ => rfl⟩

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
      obtain ⟨state₀, funcs_wp, funcs_fuel, hpre₀, hQ₀, hfs, hfs_fit, hrun⟩ :=
        Module.exists_fuel_aux
          (hwf (fun t => Option t.Interp) type.Interp (fun _ => Unit) FuelLabel
            (fun _ _ => Option Nat) FuelFnPair FitRV RF_fit)
          (hwf type.Interp type.Interp Pre FuelLabel FnWp FuelFnPair EqRV FuelFnOk)
          (fun n₁ n₂ _ => hwf type.Interp type.Interp FuelLabel FuelLabel FuelFnPair FuelFnPair EqRV (RF_mono n₁ n₂))
          (fun n => hwf type.Interp type.Interp FuelLabel FuelLabel FuelFnPair FuelFnPair EqRV (fun _ _ f₁ f₂ => f₁.1 n = f₂.1 n))
          MemPrefix.empty hb (by omega) hQ
      obtain ⟨hQ₃, hpre₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ hdataFit hQ₀
      have hf₁ : FuelFnOk _ _ funcs_wp.1 funcs_fuel.1 := by
        cases hfs with | cons hf₁ _ => exact hf₁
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
      have hmod_eq :
          Module.interp fuel ⟨∅, ∅⟩ dataStart (mod InterpVar) =
          .ok (state₀, endAddr, fnsMap (fun f => f.1 fuel) funcs_fuel) := by
        rw [← Module.instFuel_eq fuel
          (hwf type.Interp type.Interp FuelLabel LabelVal FuelFnPair FnValRes EqRV (fun _ _ f₁ f₂ => f₁.1 fuel = f₂))]
        exact hrun fuel
      refine ⟨fuel, (bs₁', bs₂', bs₃', val), ?_, hq⟩
      unfold callInterpFuel
      rw [hmod_eq]
      simp only [Res.bind, hdataFit, ↓reduceIte]
      rcases funcs_fuel with ⟨_, _⟩
      dsimp only [fnsMap, Mem.storeBytes] at hok ⊢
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

