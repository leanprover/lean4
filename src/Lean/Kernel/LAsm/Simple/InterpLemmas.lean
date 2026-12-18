module

public import Simple.Semantics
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
    rw [ByteArray.toList.loop.eq_1, if_pos (by omega), ih (i + 1) _ (by omega)]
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

theorem MemOp.Wp_interp {ts argts} env state (op : MemOp argts ts) args Q
    (h : op.Wp env state argts args Q) :
    ∃ state' x, op.interp env state argts args = (state', some x) ∧ Q state' x := by
  cases op with
  | store addrWidth dataWidth => sorry
  | load addrWidth dataWidth => sorry
  | prefetch addrWidth => sorry

def Res.Sat {α} (Q : α → Prop) : Res α → Prop
  | .ok v => Q v
  | .stuck => False
  | .outOfFuel => True

theorem Res.Sat.bind {α β} {x : Res α} {f : α → Res β} {P Q}
    (hx : x.Sat P) (hf : ∀ v, P v → (f v).Sat Q) : (x.bind f).Sat Q := by
  cases x <;> grind [Res.Sat, Res.bind]

theorem Res.Sat_getOk {α Q} {r : Res α} (hok : r.isOk = true) (hsat : r.Sat Q) :
    Q (r.getOk hok) := by
  cases r <;> grind [Res.Sat, Res.isOk, Res.getOk]

def LabelSound {t : type} (env : Body.Env) (Q : Body.State → t.Interp → Prop) :
    ∀ ts, Pre ts → LabelVal ts → Prop :=
  fun _ P l => ∀ state a, P env state a →
    (l env state a).Sat fun r => ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v

def FnSound : ∀ as t, FnWp as t → FnValRes as t → Prop :=
  fun _ _ F f => ∀ env state args Q, F env state args Q → (f env state args).Sat fun r => Q r.1 r.2

private theorem bv1_cases (c : BitVec 1) : c = 1#1 ∨ c = 0#1 := by
  have hlt := c.isLt
  have : c.toNat = 1 ∨ c.toNat = 0 := by omega
  rcases this with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

theorem Body.sound (fuel : Nat) {t env state Q b₁ b₂}
    (h : Body.Forall₂ (LabelSound env Q) FnSound b₁ b₂) (hw : Body.Wp env state b₁ Q) :
    (Body.interp fuel env state b₂).Sat fun r => ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v := by
  induction h generalizing state with
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact (hf _ _ _ _ hfx).bind fun (state', v) hv => ih v (hk state' v hv)
  | memop _ ih =>
    cases hw with | memop hop hk =>
    obtain ⟨state', x, hstep, hq'⟩ := MemOp.Wp_interp _ _ _ _ _ hop
    simp only [Body.interp, hstep]
    exact ih x (hk state' x hq')
  | @ite c _ _ _ _ _ _ iht ihf =>
    cases hw with | ite ht hf =>
    rcases bv1_cases c with rfl | rfl
    · simpa [Body.interp] using iht (ht rfl)
    · simpa [Body.interp] using ihf (hf rfl)
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    suffices ∀ n state a, Body.Wp env state (.loop a body₁ after₁) Q →
        (Body.interp.runLoop (fun c e s a' => Body.interp fuel e s
          (body₂ c (fun e' s' b => Body.interp fuel e' s' (after₂ b)) a')) n env state a).Sat
          fun r => ∃ state' v, r = ⟨state', t, v⟩ ∧ Q state' v from this fuel state init hw
    intro n
    induction n with
    | zero => exact fun _ _ _ => trivial
    | succ n ihn =>
      intro state a hw
      cases hw with | loop _ _ hbody hcontinue hafter =>
      exact ihbody _ _ _ _ (fun state' a' ha' => ihn state' a' (hcontinue state' a' ha'))
        (fun state' b hb => ihafter b (hafter state' b hb)) a hbody
  | _ => cases hw <;> grind [Body.interp, Res.Sat, Op.Wp_interp, LabelSound]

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

private theorem ofNat_alignUp_mod (addr alignment : Nat) (hpos : 0 < alignment)
    (hle : alignUp addr alignment ≤ 2 ^ 64) :
    (BitVec.ofNat 64 (alignUp addr alignment)).toNat % alignment = 0 := by
  by_cases hlt : alignUp addr alignment < 2 ^ 64
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact alignUp_mod addr alignment hpos
  · have heq : alignUp addr alignment = 2 ^ 64 := by omega
    rw [heq, BitVec.toNat_ofNat, Nat.mod_self]
    exact Nat.zero_mod _

def MemPrefix (state : Module.State) (addr : Nat) : Prop :=
  addr ≤ 2 ^ 64 ∧ ∀ k : BitVec 64, (k ∈ state.mem ∨ k ∈ state.romem) → k.toNat < addr

theorem MemPrefix.empty : MemPrefix ⟨∅, ∅⟩ 0 :=
  ⟨by decide, fun k hk => by cases hk <;> simp_all⟩

private theorem extHashMap_inter_empty_of_disjoint {m₁ m₂ : Mem 64}
    (h : ∀ k, k ∈ m₁ → k ∉ m₂) : m₁.inter m₂ = ∅ := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [Std.ExtHashMap.getElem?_empty, Std.ExtHashMap.getElem?_eq_none]
  intro hmem
  change k ∈ m₁ ∩ m₂ at hmem
  rw [Std.ExtHashMap.mem_inter_iff] at hmem
  exact h k hmem.1 hmem.2

private theorem mem_At_toNat_range {bs : List UInt8} {base : Nat}
    (hbound : base + bs.length ≤ 2 ^ 64) {k : BitVec 64}
    (hk : k ∈ bs.At (BitVec.ofNat 64 base)) :
    base ≤ k.toNat ∧ k.toNat < base + bs.length := by
  rw [mem_At_iff] at hk
  rcases hk with ⟨i, hi, rfl⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem MemPrefix.allocMem {state addr} (h : MemPrefix state addr)
    (alignment : Nat) (hpos : 0 < alignment) (bs : List UInt8)
    (hbound : alignUp addr alignment + bs.length ≤ 2 ^ 64) :
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    let mb := bs.At a
    a.toNat % alignment = 0 ∧
    state.mem.inter mb = ∅ ∧
    state.romem.inter mb = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes a bs, state.romem⟩ (aligned + bs.length) := by
  intro aligned a mb
  have hge : addr ≤ aligned := alignUp_ge addr alignment
  refine ⟨ofNat_alignUp_mod addr alignment hpos (by omega), ?_, ?_, hbound, ?_⟩
  · exact extHashMap_inter_empty_of_disjoint fun k hkm hkmb => by
      have h1 := h.2 k (.inl hkm)
      have h2 := (mem_At_toNat_range hbound hkmb).1
      omega
  · exact extHashMap_inter_empty_of_disjoint fun k hkr hkmb => by
      have h1 := h.2 k (.inr hkr)
      have h2 := (mem_At_toNat_range hbound hkmb).1
      omega
  · intro k hk
    rcases hk with hkm | hkr
    · dsimp only [Mem.storeBytes] at hkm
      change k ∈ state.mem ∪ bs.At a at hkm
      rw [Std.ExtHashMap.mem_union_iff] at hkm
      rcases hkm with hkm | hkmb
      · have := h.2 k (.inl hkm); omega
      · exact (mem_At_toNat_range hbound hkmb).2
    · have := h.2 k (.inr hkr); omega

private theorem MemPrefix.allocRomem {state addr} (h : MemPrefix state addr)
    (alignment : Nat) (hpos : 0 < alignment) (bs : List UInt8)
    (hbound : alignUp addr alignment + bs.length ≤ 2 ^ 64) :
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    let mb := bs.At a
    a.toNat % alignment = 0 ∧
    state.mem.inter mb = ∅ ∧
    state.romem.inter mb = ∅ ∧
    MemPrefix ⟨state.mem, state.romem.storeBytes a bs⟩ (aligned + bs.length) := by
  intro aligned a mb
  have hge : addr ≤ aligned := alignUp_ge addr alignment
  refine ⟨ofNat_alignUp_mod addr alignment hpos (by omega), ?_, ?_, hbound, ?_⟩
  · exact extHashMap_inter_empty_of_disjoint fun k hkm hkmb => by
      have h1 := h.2 k (.inl hkm)
      have h2 := (mem_At_toNat_range hbound hkmb).1
      omega
  · exact extHashMap_inter_empty_of_disjoint fun k hkr hkmb => by
      have h1 := h.2 k (.inr hkr)
      have h2 := (mem_At_toNat_range hbound hkmb).1
      omega
  · intro k hk
    rcases hk with hkm | hkr
    · have := h.2 k (.inl hkm); omega
    · dsimp only [Mem.storeBytes] at hkr
      change k ∈ state.romem ∪ bs.At a at hkr
      rw [Std.ExtHashMap.mem_union_iff] at hkr
      rcases hkr with hkr | hkmb
      · have := h.2 k (.inr hkr); omega
      · exact (mem_At_toNat_range hbound hkmb).2

private theorem MemPrefix.allocByteArray {state addr} (h : MemPrefix state addr)
    (bs : ByteArray) (hbound : addr + bs.size ≤ 2 ^ 64) :
    state.mem.inter (bs.toList.At (BitVec.ofNat 64 addr)) = ∅ ∧
    state.romem.inter (bs.toList.At (BitVec.ofNat 64 addr)) = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes (BitVec.ofNat 64 addr) bs.toList, state.romem⟩
      (addr + bs.size) := by
  have h' := h.allocMem 1 (by omega) bs.toList (by simpa [alignUp_one, ByteArray.length_toList] using hbound)
  simp only [alignUp_one, ByteArray.length_toList] at h'
  exact ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩

private theorem MemPrefix.allocUninit {state addr} (h : MemPrefix state addr)
    (size : BitVec 64) (alignment : Nat) (hpos : 0 < alignment)
    (hbound : alignUp addr alignment + size.toNat ≤ 2 ^ 64) :
    let aligned := alignUp addr alignment
    let a := BitVec.ofNat 64 aligned
    let b : ByteArray := ⟨Array.replicate size.toNat 0⟩
    b.toList = List.replicate size.toNat 0 ∧
    b.toList.length = size.toNat ∧
    a.toNat % alignment = 0 ∧
    state.mem.inter (b.toList.At a) = ∅ ∧
    state.romem.inter (b.toList.At a) = ∅ ∧
    MemPrefix ⟨state.mem.storeBytes a (List.replicate size.toNat 0), state.romem⟩
      (aligned + size.toNat) := by
  intro aligned a b
  have hlist : b.toList = List.replicate size.toNat 0 := by
    rw [ByteArray.toList_eq_data_toList]; simp [b]
  obtain ⟨hmod, hdisjM, hdisjR, hpre⟩ :=
    h.allocMem alignment hpos (List.replicate size.toNat 0) (by simpa using hbound)
  exact ⟨hlist, by simp [hlist], hmod, by simpa [hlist] using hdisjM,
    by simpa [hlist] using hdisjR, by simpa using hpre⟩

theorem Module.interp_addr_le (fuel : Nat) {sig} (state : Module.State) (addr : Nat)
    (m : Module InterpVar sig) :
    addr ≤ (Module.interp fuel state addr m).2.1 := by
  induction m generalizing state addr with
  | letconst _ _ _ _ ih => exact ih _ _ _
  | letmemUninit size alignment _ ih =>
    have h1 := alignUp_ge addr alignment
    have h2 := ih (BitVec.ofNat 64 (alignUp addr alignment))
      ⟨state.mem.storeBytes (BitVec.ofNat 64 (alignUp addr alignment)) (List.replicate size.toNat 0),
        state.romem⟩
      (alignUp addr alignment + size.toNat)
    simp only [Module.interp]
    omega
  | letmemLiteral alignment bs _ ih =>
    have h1 := alignUp_ge addr alignment
    have h2 := ih (BitVec.ofNat 64 (alignUp addr alignment))
      ⟨state.mem.storeBytes (BitVec.ofNat 64 (alignUp addr alignment)) bs.toList, state.romem⟩
      (alignUp addr alignment + bs.size)
    simp only [Module.interp]
    omega
  | letromem alignment bs _ ih =>
    have h1 := alignUp_ge addr alignment
    have h2 := ih (BitVec.ofNat 64 (alignUp addr alignment))
      ⟨state.mem, state.romem.storeBytes (BitVec.ofNat 64 (alignUp addr alignment)) bs.toList⟩
      (alignUp addr alignment + bs.size)
    simp only [Module.interp]
    omega
  | letfn _ f _ ih =>
    cases f with | body b =>
    exact ih _ _ _
  | export_ _ => exact Nat.le_refl _

theorem Module.interp_addr_eq_endAddr {sig} (fuel : Nat) (state : Module.State) (addr : Nat)
    {m₁ : Module InterpVar sig} {m₂ : Module AddrVar sig}
    (h : Module.Forall₂ (fun _ _ _ _ => True) m₁ m₂) :
    (Module.interp fuel state addr m₁).2.1 = Module.endAddr addr m₂ := by
  induction h generalizing state addr with
  | letconst _ ih => exact ih _ _ _
  | letmemUninit _ ih => exact ih _ _ _
  | letmemLiteral _ ih => exact ih _ _ _
  | letromem _ ih => exact ih _ _ _
  | letfn hf _ ih =>
    cases hf with | body _ =>
    exact ih _ _ trivial _ _
  | export_ _ => rfl

private theorem callWp_alloc3 {state₀ addr₀} {bs₁ bs₂ bs₃ : ByteArray}
    {P : BitVec 64 → BitVec 64 → BitVec 64 → Module.State → Prop}
    (hpre₀ : MemPrefix state₀ addr₀)
    (hfit : addr₀ + bs₁.size + bs₂.size + bs₃.size ≤ 2 ^ 64)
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
      bs₁.size ≤ 2 ^ 64 ∧ bs₂.size ≤ 2 ^ 64 ∧ bs₃.size ≤ 2 ^ 64 := by
  obtain ⟨hdM₁, hdR₁, hp₁⟩ := hpre₀.allocByteArray bs₁ (by omega)
  have h₁ := h _ ⟨hdM₁, hdR₁⟩
  obtain ⟨hdM₂, hdR₂, hp₂⟩ := hp₁.allocByteArray bs₂ (by omega)
  have h₂ := h₁ _ ⟨hdM₂, hdR₂⟩
  obtain ⟨hdM₃, hdR₃, _⟩ := hp₂.allocByteArray bs₃ (by omega)
  exact ⟨h₂ _ ⟨hdM₃, hdR₃⟩, by omega, by omega, by omega⟩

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
    (h : Module.Forall₂ FnSound m₁ m₂) (hpre : MemPrefix state addr)
    (hbound : (Module.interp fuel state addr m₂).2.1 ≤ 2 ^ 64)
    (hw : Module.Wp state m₁ Q) :
    let r := Module.interp fuel state addr m₂
    ∃ funcs₁, MemPrefix r.1 r.2.1 ∧ Fns.Forall₂ FnSound sig funcs₁ r.2.2 ∧ Q r.1 funcs₁ := by
  induction h generalizing state addr with
  | letconst _ ih =>
    obtain ⟨_, hop, hk⟩ := hw
    exact ih _ hpre hbound (hk _ (Op.Wp_interp _ _ _ hop))
  | @letmemUninit size alignment _ _ _ ih =>
    obtain ⟨⟨n, rfl⟩, hk⟩ := hw
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hstep : alignUp addr (2 ^ n) + size.toNat ≤ 2 ^ 64 :=
      Nat.le_trans (Module.interp_addr_le fuel _ _ _) hbound
    obtain ⟨hlist, hlen, hmod, hdisjM, hdisjR, hpre'⟩ := hpre.allocUninit size (2 ^ n) hpos hstep
    exact ih _ hpre' hbound
      (by simpa [Mem.storeBytes, hlist] using hk _ _ hlen hmod ⟨hdisjM, hdisjR⟩)
  | @letmemLiteral alignment bs _ _ _ ih =>
    obtain ⟨⟨n, rfl⟩, hk⟩ := hw
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hstep : alignUp addr (2 ^ n) + bs.toList.length ≤ 2 ^ 64 := by
      rw [ByteArray.length_toList]
      exact Nat.le_trans (Module.interp_addr_le fuel _ _ _) hbound
    obtain ⟨hmod, hdisjM, hdisjR, hpre'⟩ := hpre.allocMem (2 ^ n) hpos bs.toList hstep
    exact ih _ (by simpa [ByteArray.length_toList] using hpre') hbound
      (hk _ hmod ⟨hdisjM, hdisjR⟩)
  | @letromem alignment bs _ _ _ ih =>
    obtain ⟨⟨n, rfl⟩, hk⟩ := hw
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hstep : alignUp addr (2 ^ n) + bs.toList.length ≤ 2 ^ 64 := by
      rw [ByteArray.length_toList]
      exact Nat.le_trans (Module.interp_addr_le fuel _ _ _) hbound
    obtain ⟨hmod, hdisjM, hdisjR, hpre'⟩ := hpre.allocRomem (2 ^ n) hpos bs.toList hstep
    exact ih _ (by simpa [ByteArray.length_toList] using hpre') hbound
      (hk _ hmod ⟨hdisjM, hdisjR⟩)
  | letfn hf _ ih =>
    cases hf with | body hf =>
    obtain ⟨F, hF, hk⟩ := hw
    refine ih F _ (fun env' state' args Q' hq => ?_) hpre hbound hk
    refine (Body.sound fuel (hf (LabelSound env' Q') args)
      (hF env'.romem state'.mem Q' args hq)).bind ?_
    rintro _ ⟨_, _, rfl, hv⟩
    simpa [AnyVal.get_mk, Res.Sat] using hv
  | export_ hfs => exact ⟨_, hpre, hfs, hw⟩

theorem callInterpFuel_sound (fuel : Nat) mod (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ (hfit : Module.allocFits mod bs₁ bs₂ bs₃ = true) {Q}
    (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    (callInterpFuel fuel mod bs₁ bs₂ bs₃).Sat Q := by
  unfold callInterpFuel
  have hfitNat :
      Module.endAddr 0 (mod AddrVar) + bs₁.size + bs₂.size + bs₃.size ≤ 2 ^ 64 :=
    of_decide_eq_true hfit
  have haddrEq :
      (Module.interp fuel ⟨∅, ∅⟩ 0 (mod InterpVar)).2.1 =
      Module.endAddr 0 (mod AddrVar) :=
    Module.interp_addr_eq_endAddr fuel ⟨∅, ∅⟩ 0
      (hwf LabelVal (fun _ => Unit) FnValRes (fun _ _ => Unit) (fun _ _ _ _ => True))
  have hmod := Module.sound fuel (hwf Pre LabelVal FnWp FnValRes FnSound)
    MemPrefix.empty (by dsimp only [InterpVar, AddrVar] at hfitNat haddrEq; omega) hQ
  rcases hmod with ⟨funcs₁, hpre₀, hfs, hQ₀⟩
  generalize hres : Module.interp fuel ⟨∅, ∅⟩ 0 (mod InterpVar) = r at hpre₀ hfs hQ₀ haddrEq ⊢
  rcases r with ⟨state₀, addr₀, funcs₂⟩
  obtain ⟨hQ₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ (by omega) hQ₀
  cases hfs with
  | cons hf₁ _ =>
    refine (hf₁ _ _ _ _ hQ₃).bind fun (_, _) hpost => ?_
    obtain ⟨_, _, _, hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
    simpa only [hl₁, hl₂, hl₃, ByteArray.mk_toList, Res.Sat] using hq

abbrev FuelLabel (ts : List type) : Type := Nat → LabelVal ts
abbrev FuelFn (as : List type) (r : type) : Type := Nat → FnValRes as r
abbrev FuelVar : VarTy := ⟨type.Interp, FuelLabel, FuelFn⟩

def LabelMono {ts} (l₁ l₂ : LabelVal ts) : Prop :=
  ∀ env state a r, l₁ env state a = .ok r → l₂ env state a = .ok r

def FnMono {as t} (f₁ f₂ : FnValRes as t) : Prop :=
  ∀ env state args r, f₁ env state args = .ok r → f₂ env state args = .ok r

def RL_mono (n₁ n₂ : Nat) : ∀ ts, FuelLabel ts → FuelLabel ts → Prop :=
  fun _ l₁ l₂ => LabelMono (l₁ n₁) (l₂ n₂)

def RF_mono (n₁ n₂ : Nat) : ∀ as t, FuelFn as t → FuelFn as t → Prop :=
  fun _ _ f₁ f₂ => FnMono (f₁ n₁) (f₂ n₂)

def Body.instFuel (fuel : Nat) {t : type} :
    Body FuelVar t → Body InterpVar t
  | .ret v => .ret v
  | .call f x k => .call (f fuel) x (fun r => instFuel fuel (k r))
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
      (fun g => instFuel fuel (k (fun _ => g)))
  | .export_ fs => .export_ (fnsMap (fun f => f fuel) fs)

private theorem runLoop_mono {α}
    {step₁ step₂ : (Body.Env → Body.State → α → Res AnyVal) → Body.Env → Body.State → α → Res AnyVal}
    (hstep : ∀ c₁ c₂, (∀ e s a r, c₁ e s a = .ok r → c₂ e s a = .ok r) →
      ∀ e s a r, step₁ c₁ e s a = .ok r → step₂ c₂ e s a = .ok r)
    {k₁ k₂} (hk : k₁ ≤ k₂) {e s a r}
    (hok : Body.interp.runLoop step₁ k₁ e s a = .ok r) :
    Body.interp.runLoop step₂ k₂ e s a = .ok r := by
  induction k₁ generalizing k₂ e s a r with
  | zero => cases hok
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      exact hstep _ _ (fun _ _ _ _ h => ih (k₂ := k₂) (by omega) h) e s a r hok

theorem Body.instFuel_interp_mono {t n₁ n₂} (hn : n₁ ≤ n₂)
    {b₁ : Body FuelVar t} {b₂}
    (h : Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂) b₁ b₂) {env state r}
    (hok : Body.interp n₁ env state (b₁.instFuel n₁) = .ok r) :
    Body.interp n₂ env state (b₂.instFuel n₂) = .ok r := by
  induction h generalizing env state r with
  | call hf _ ih =>
    simp only [Body.instFuel, Body.interp] at hok ⊢
    obtain ⟨⟨_, _⟩, hfv, hk⟩ := Res.bind_eq_ok hok
    rw [hf _ _ _ _ hfv]
    exact ih _ hk
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    exact runLoop_mono
      (fun c₁ c₂ hc e s a _ hr =>
        ihbody (fun _ => c₁) (fun _ => c₂)
          (fun _ e' s' b => Body.interp n₁ e' s' (Body.instFuel n₁ (after₁ b)))
          (fun _ e' s' b => Body.interp n₂ e' s' (Body.instFuel n₂ (after₂ b)))
          hc (fun _ _ b _ h => ihafter b h) a (env := e) (state := s) hr)
      hn hok
  | _ => grind [Body.instFuel, Body.interp, RL_mono, LabelMono]

theorem Body.instFuel_eq {t} n {b₁ : Body FuelVar t} {b₂}
    (h : Body.Forall₂ (fun _ l₁ l₂ => l₁ n = l₂) (fun _ _ f₁ f₂ => f₁ n = f₂) b₁ b₂) :
    b₁.instFuel n = b₂ := by
  induction h with
  | ret | unreach => rfl
  | call hf _ ih => simp only [Body.instFuel, hf, funext ih]
  | letin _ ih | memop _ ih => simp only [Body.instFuel, funext ih]
  | ite _ _ ih₁ ih₂ => simp only [Body.instFuel, ih₁, ih₂]
  | goto hl => simp only [Body.instFuel, hl]
  | loop _ _ ihb iha =>
    simp only [Body.instFuel]
    congr 1
    · funext c b a; exact ihb _ _ _ _ rfl rfl a
    · funext b; exact iha b

theorem Body.instFuel_congr {t} n {b₁ b₂ : Body FuelVar t}
    (h : Body.Forall₂ (fun _ l₁ l₂ => l₁ n = l₂ n) (fun _ _ f₁ f₂ => f₁ n = f₂ n) b₁ b₂) :
    b₁.instFuel n = b₂.instFuel n := by
  induction h with
  | ret | unreach => rfl
  | call hf _ ih => simp only [Body.instFuel, hf, funext ih]
  | letin _ ih | memop _ ih => simp only [Body.instFuel, funext ih]
  | ite _ _ ih₁ ih₂ => simp only [Body.instFuel, ih₁, ih₂]
  | goto hl => simp only [Body.instFuel, hl]
  | loop _ _ ihb iha =>
    simp only [Body.instFuel]
    congr 1
    · funext c b a; exact ihb _ _ _ _ rfl rfl a
    · funext b; exact iha b

def FuelLabelOk {t : type} (env : Body.Env) (Q : Body.State → t.Interp → Prop) :
    ∀ ts, Pre ts → FuelLabel ts → Prop :=
  fun _ P l =>
    (∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (l n₁) (l n₂)) ∧
    (∀ state a, P env state a → ∃ n state' v, l n env state a = .ok ⟨state', t, v⟩ ∧ Q state' v)

def FuelFnOk : ∀ as t, FnWp as t → FuelFn as t → Prop :=
  fun _ _ F f =>
    (∀ n₁ n₂, n₁ ≤ n₂ → FnMono (f n₁) (f n₂)) ∧
    (∀ env state args Q, F env state args Q →
      ∃ n state' v, f n env state args = .ok (state', v) ∧ Q state' v)

theorem Body.exists_fuel {t env state Q b₁} {b₂ : Body FuelVar t}
    (hw : Body.Wp env state b₁ Q)
    (h_sem : Body.Forall₂ (FuelLabelOk env Q) FuelFnOk b₁ b₂)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂) b₂ b₂) :
    ∃ n state' v,
      Body.interp n env state (b₂.instFuel n) = .ok ⟨state', t, v⟩ ∧ Q state' v := by
  revert b₂
  induction hw with
  | ret hq => intro _ h_sem _; cases h_sem; exact ⟨0, _, _, rfl, hq⟩
  | call hf hk ih =>
    intro _ h_sem h_mono
    cases h_sem with
    | @call _ _ _ _ _ _ k₂ hrel_f hrel_k =>
      obtain ⟨n₁, state₁, r, hfr, hq'⟩ := hrel_f.2 _ _ _ _ hf
      have h_mono_k : ∀ a b, a ≤ b →
          Body.Forall₂ (RL_mono a b) (RF_mono a b) (k₂ r) (k₂ r) :=
        fun a b hab => by cases h_mono a b hab with | call _ hm => exact hm r
      obtain ⟨n₂, state₂, v, hkv, hq⟩ := ih state₁ r hq' (hrel_k r) h_mono_k
      refine ⟨max n₁ n₂, state₂, v, ?_, hq⟩
      simp only [Body.instFuel, Body.interp]
      rw [hrel_f.1 n₁ (max n₁ n₂) (Nat.le_max_left _ _) _ _ _ _ hfr]
      exact Body.instFuel_interp_mono (Nat.le_max_right _ _)
        (h_mono_k n₂ (max n₁ n₂) (Nat.le_max_right _ _)) hkv
  | @letin state _ _ _ Q' argts args op hop _ ih =>
    intro _ h_sem h_mono
    cases h_sem with
    | @letin _ _ _ _ _ k₂ hrel_k =>
      exact ih (op.interp argts args) (Op.Wp_interp op args (Q' state) hop)
        (b₂ := k₂ (op.interp argts args)) (hrel_k _)
        fun a b hab => by cases h_mono a b hab with | letin hm => exact hm _
  | @memop state _ _ _ Q' argts args op hop _ ih =>
    intro _ h_sem h_mono
    cases h_sem with
    | @memop _ _ _ _ _ k₂ hrel_k =>
      obtain ⟨state', x, hstep, hq'⟩ := MemOp.Wp_interp env state op args Q' hop
      obtain ⟨n, state'', v, hok, hq⟩ := ih state' x hq' (hrel_k x)
        fun a b hab => by cases h_mono a b hab with | memop hm => exact hm x
      exact ⟨n, state'', v, by simp only [Body.instFuel, Body.interp, hstep]; exact hok, hq⟩
  | @ite _ c _ _ _ _ _ iht ihf =>
    intro _ h_sem h_mono
    cases h_sem with
    | @ite _ _ _ a₂ b₂' hrel_t hrel_f =>
      rcases bv1_cases c with rfl | rfl
      · simpa [Body.instFuel, Body.interp] using
          iht rfl (b₂ := a₂) hrel_t
            fun a b hab => by cases h_mono a b hab with | ite hm _ => exact hm
      · simpa [Body.instFuel, Body.interp] using
          ihf rfl (b₂ := b₂') hrel_f
            fun a b hab => by cases h_mono a b hab with | ite _ hm => exact hm
  | goto hl =>
    intro _ h_sem _
    cases h_sem with | goto hrel_l => exact hrel_l.2 _ _ hl
  | @loop _ Q t_b t_c arg _ _ P_c P_b _ _ _ ihbody ihcont ihafter =>
    intro _ h_sem h_mono
    cases h_sem with
    | @loop _ _ _ _ body₂ _ after₂ hrel_body hrel_after =>
      let c_fuel : FuelLabel t_c := fun n e s a =>
        Body.interp n e s (Body.instFuel n (.loop a body₂ after₂))
      let b_fuel : FuelLabel t_b := fun n e s b =>
        Body.interp n e s (Body.instFuel n (after₂ b))
      have h_mono_loop : ∀ a n₁ n₂, n₁ ≤ n₂ →
          Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂)
            (.loop a body₂ after₂) (.loop a body₂ after₂) :=
        fun _ n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | loop hmb hma => exact .loop hmb hma
      have h_mono_after : ∀ b n₁ n₂, n₁ ≤ n₂ →
          Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂) (after₂ b) (after₂ b) :=
        fun b n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | loop _ hma => exact hma b
      have hc_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (c_fuel n₁) (c_fuel n₂) :=
        fun n₁ n₂ hn _ _ a _ hok => Body.instFuel_interp_mono hn (h_mono_loop a n₁ n₂ hn) hok
      have hb_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (b_fuel n₁) (b_fuel n₂) :=
        fun n₁ n₂ hn _ _ b _ hok => Body.instFuel_interp_mono hn (h_mono_after b n₁ n₂ hn) hok
      have hc_ok : FuelLabelOk env Q t_c P_c c_fuel :=
        ⟨hc_mono, fun s a hpc => ihcont s a hpc (.loop hrel_body hrel_after) (h_mono_loop a)⟩
      have hb_ok : FuelLabelOk env Q t_b P_b b_fuel :=
        ⟨hb_mono, fun s b hpb => ihafter s b hpb (hrel_after b) (h_mono_after b)⟩
      obtain ⟨n, state', v, hok, hq⟩ := ihbody (hrel_body P_c c_fuel P_b b_fuel hc_ok hb_ok arg)
        fun n₁ n₂ hn => by
          cases h_mono n₁ n₂ hn with
          | loop hmb _ => exact hmb _ _ _ _ (hc_mono n₁ n₂ hn) (hb_mono n₁ n₂ hn) arg
      refine ⟨n + 1, state', v, ?_, hq⟩
      cases h_mono n (n + 1) (Nat.le_succ n) with
      | loop hmb hma =>
        let nextCont : LabelVal t_c := Body.interp.runLoop (fun c e s x => Body.interp (n + 1) e s
          (Body.instFuel (n + 1) (body₂ (fun _ => c)
            (fun _ => fun e' s' b => Body.interp (n + 1) e' s' (Body.instFuel (n + 1) (after₂ b))) x))) n
        let nextBrk : LabelVal t_b :=
          fun e' s' b => Body.interp (n + 1) e' s' (Body.instFuel (n + 1) (after₂ b))
        have hstep_mono : LabelMono (c_fuel n) nextCont :=
          fun _ _ _ _ hr =>
            runLoop_mono
              (fun c₁ c₂ hc e s x _ h =>
                Body.instFuel_interp_mono (Nat.le_succ n)
                  (hmb (fun _ => c₁) (fun _ => c₂)
                    (fun _ e' s' b => Body.interp n e' s' (Body.instFuel n (after₂ b)))
                    (fun _ e' s' b => Body.interp (n + 1) e' s' (Body.instFuel (n + 1) (after₂ b)))
                    hc (fun _ _ b _ hb => Body.instFuel_interp_mono (Nat.le_succ n) (hma b) hb) x)
                  (env := e) (state := s) h)
              (Nat.le_refl n) hr
        exact Body.instFuel_interp_mono (Nat.le_succ n)
          (hmb c_fuel (fun _ => nextCont) b_fuel (fun _ => nextBrk)
            hstep_mono (hb_mono n (n + 1) (Nat.le_succ n)) arg) hok

theorem wp_impl_exists_fuel env state {t Q b}
    (hwf : Body.Wf b) (hw : Body.Wp env state (b WpVar) Q) :
    ∃ fuel state' y,
      (b InterpVar).interp fuel env state = .ok ⟨state', t, y⟩ ∧ Q state' y := by
  obtain ⟨fuel, state', y, hok, hq⟩ := Body.exists_fuel hw
    (hwf Pre FuelLabel FnWp FuelFn (FuelLabelOk env Q) FuelFnOk)
    fun n₁ n₂ _ => hwf FuelLabel FuelLabel FuelFn FuelFn (RL_mono n₁ n₂) (RF_mono n₁ n₂)
  have heq := Body.instFuel_eq fuel
    (hwf FuelLabel LabelVal FuelFn FnValRes
      (fun _ l₁ l₂ => l₁ fuel = l₂) (fun _ _ f₁ f₂ => f₁ fuel = f₂))
  exact ⟨fuel, state', y, heq ▸ hok, hq⟩

theorem Module.instFuel_eq {sig} n {m₁ : Module FuelVar sig} {m₂}
    (h : Module.Forall₂ (fun _ _ f₁ f₂ => f₁ n = f₂) m₁ m₂) :
    m₁.instFuel n = m₂ := by
  induction h with
  | letconst _ ih | letmemUninit _ ih | letmemLiteral _ ih | letromem _ ih =>
    simp only [Module.instFuel, funext ih]
  | letfn hf _ ih =>
    cases hf with | body hf =>
    simp only [Module.instFuel, FuncDef.instFuel]
    congr 1
    · congr 1; funext args; exact Body.instFuel_eq n (hf (fun _ l₁ l₂ => l₁ n = l₂) args)
    · funext g; exact ih _ _ rfl
  | export_ hfs =>
    simp only [Module.instFuel, fnsMap_eq_of_forall₂ (fun {_ _} (f : FuelFn _ _) => f n) hfs]

theorem Module.instFuel_congr {sig} n {m₁ m₂ : Module FuelVar sig}
    (h : Module.Forall₂ (fun _ _ f₁ f₂ => f₁ n = f₂ n) m₁ m₂) :
    m₁.instFuel n = m₂.instFuel n := by
  induction h with
  | letconst _ ih | letmemUninit _ ih | letmemLiteral _ ih | letromem _ ih =>
    simp only [Module.instFuel, funext ih]
  | letfn hf _ ih =>
    cases hf with | body hf =>
    simp only [Module.instFuel, FuncDef.instFuel]
    congr 1
    · congr 1; funext args; exact Body.instFuel_congr n (hf (fun _ l₁ l₂ => l₁ n = l₂ n) args)
    · funext g; exact ih _ _ rfl
  | export_ hfs =>
    simp only [Module.instFuel, fnsMap_congr_of_forall₂ (fun {_ _} (f : FuelFn _ _) => f n) hfs]

theorem Module.exists_fuel_aux {sig state addr Q m_wp}
    {m_fuel : Module FuelVar sig}
    (h_sem : Module.Forall₂ FuelFnOk m_wp m_fuel)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → Module.Forall₂ (RF_mono n₁ n₂) m_fuel m_fuel)
    (h_eq : ∀ n, Module.Forall₂ (fun _ _ f₁ f₂ => f₁ n = f₂ n) m_fuel m_fuel)
    (hpre : MemPrefix state addr)
    (hbound : (Module.interp 0 state addr (m_fuel.instFuel 0)).2.1 ≤ 2 ^ 64)
    (hw : Module.Wp state m_wp Q) :
    ∃ state₀ addr₀ funcs_wp funcs_fuel,
      MemPrefix state₀ addr₀ ∧
      Q state₀ funcs_wp ∧
      Fns.Forall₂ FuelFnOk sig funcs_wp funcs_fuel ∧
      ∀ n, Module.interp n state addr (m_fuel.instFuel n) =
        (state₀, addr₀, fnsMap (fun f => f n) funcs_fuel) := by
  induction h_sem generalizing state addr with
  | @letconst _ argts args op _ _ _ ih =>
    obtain ⟨_, hop, hk⟩ := hw
    exact ih _
      (fun a b hab => by cases h_mono a b hab with | letconst hm => exact hm _)
      (fun n => by cases h_eq n with | letconst he => exact he _)
      hpre hbound (hk _ (Op.Wp_interp _ _ _ hop))
  | @letmemUninit size alignment _ _ _ ih =>
    obtain ⟨⟨n, rfl⟩, hk⟩ := hw
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hstep : alignUp addr (2 ^ n) + size.toNat ≤ 2 ^ 64 :=
      Nat.le_trans (Module.interp_addr_le 0 _ _ _) hbound
    obtain ⟨hlist, hlen, hmod, hdisjM, hdisjR, hpre'⟩ := hpre.allocUninit size (2 ^ n) hpos hstep
    exact ih _
      (fun a b hab => by cases h_mono a b hab with | letmemUninit hm => exact hm _)
      (fun n => by cases h_eq n with | letmemUninit he => exact he _)
      hpre' hbound (by simpa [Mem.storeBytes, hlist] using hk _ _ hlen hmod ⟨hdisjM, hdisjR⟩)
  | @letmemLiteral alignment bs _ _ _ ih =>
    obtain ⟨⟨n, rfl⟩, hk⟩ := hw
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hstep : alignUp addr (2 ^ n) + bs.toList.length ≤ 2 ^ 64 := by
      rw [ByteArray.length_toList]
      exact Nat.le_trans (Module.interp_addr_le 0 _ _ _) hbound
    obtain ⟨hmod, hdisjM, hdisjR, hpre'⟩ := hpre.allocMem (2 ^ n) hpos bs.toList hstep
    exact ih _
      (fun a b hab => by cases h_mono a b hab with | letmemLiteral hm => exact hm _)
      (fun n => by cases h_eq n with | letmemLiteral he => exact he _)
      (by simpa [ByteArray.length_toList] using hpre') hbound (hk _ hmod ⟨hdisjM, hdisjR⟩)
  | @letromem alignment bs _ _ _ ih =>
    obtain ⟨⟨n, rfl⟩, hk⟩ := hw
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hstep : alignUp addr (2 ^ n) + bs.toList.length ≤ 2 ^ 64 := by
      rw [ByteArray.length_toList]
      exact Nat.le_trans (Module.interp_addr_le 0 _ _ _) hbound
    obtain ⟨hmod, hdisjM, hdisjR, hpre'⟩ := hpre.allocRomem (2 ^ n) hpos bs.toList hstep
    exact ih _
      (fun a b hab => by cases h_mono a b hab with | letromem hm => exact hm _)
      (fun n => by cases h_eq n with | letromem he => exact he _)
      (by simpa [ByteArray.length_toList] using hpre') hbound (hk _ hmod ⟨hdisjM, hdisjR⟩)
  | @letfn t_r argts _ f_fuel _ k_fuel hf _ ih =>
    cases hf with | body hf =>
    rename_i f_wp f_fuel_body
    obtain ⟨F, hF, hk⟩ := hw
    let g_fuel : FuelFn argts t_r := fun n env' state' args =>
      (Body.interp n env' state' (Body.instFuel n (f_fuel_body args))).bind (AnyVal.get t_r)
    have hf_mono : ∀ args n₁ n₂, n₁ ≤ n₂ →
        Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂) (f_fuel_body args) (f_fuel_body args) :=
      fun args n₁ n₂ hn => by
        cases h_mono n₁ n₂ hn with
        | letfn hmf _ => cases hmf with | body hmb => exact hmb _ args
    have hg_mono : ∀ n₁ n₂, n₁ ≤ n₂ → FnMono (g_fuel n₁) (g_fuel n₂) := by
      intro n₁ n₂ hn env' state' args r hok
      obtain ⟨_, hv, hget⟩ := Res.bind_eq_ok hok
      simp only [g_fuel, Body.instFuel_interp_mono hn (hf_mono args n₁ n₂ hn) hv, Res.bind, hget]
    have hg_ok : FuelFnOk argts t_r F g_fuel := by
      refine ⟨hg_mono, fun env' state' args Q' hq' => ?_⟩
      obtain ⟨n, state'', v, hok, hv⟩ :=
        Body.exists_fuel (hF env'.romem state'.mem Q' args hq')
          (hf (FuelLabelOk env' Q') args) (hf_mono args)
      exact ⟨n, state'', v, by simp only [g_fuel, hok, Res.bind, AnyVal.get_mk], hv⟩
    have hcongr0 :
        Module.instFuel 0 (k_fuel (fun _ => g_fuel 0)) = Module.instFuel 0 (k_fuel g_fuel) := by
      cases h_eq 0 with
      | letfn _ hke => exact Module.instFuel_congr 0 (hke (fun _ => g_fuel 0) g_fuel rfl)
    have hbound' : (Module.interp 0 state addr (Module.instFuel 0 (k_fuel g_fuel))).2.1 ≤ 2 ^ 64 := by
      simp only [Module.instFuel, FuncDef.instFuel, Module.interp] at hbound
      simpa [g_fuel, hcongr0] using hbound
    obtain ⟨state₀, addr₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hrun⟩ :=
      ih F g_fuel hg_ok
        (fun n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | letfn _ hmk => exact hmk _ _ (hg_mono n₁ n₂ hn))
        (fun n => by cases h_eq n with | letfn _ hke => exact hke _ _ rfl)
        hpre hbound' hk
    refine ⟨state₀, addr₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, fun n => ?_⟩
    simp only [Module.instFuel, FuncDef.instFuel, Module.interp]
    have hcongr :
        Module.instFuel n (k_fuel (fun _ => g_fuel n)) = Module.instFuel n (k_fuel g_fuel) := by
      cases h_eq n with
      | letfn _ hke => exact Module.instFuel_congr n (hke (fun _ => g_fuel n) g_fuel rfl)
    rw [hcongr, hrun n]
  | export_ hfs => exact ⟨state, addr, _, _, hpre, hw, hfs, fun _ => rfl⟩

theorem callInterpFuel_exists_fuel mod (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ (hfit : Module.allocFits mod bs₁ bs₂ bs₃ = true) {Q}
    (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    ∃ fuel r, callInterpFuel fuel mod bs₁ bs₂ bs₃ = .ok r ∧ Q r := by
  have hfitNat :
      Module.endAddr 0 (mod AddrVar) + bs₁.size + bs₂.size + bs₃.size ≤ 2 ^ 64 :=
    of_decide_eq_true hfit
  have haddrEq :
      (Module.interp 0 ⟨∅, ∅⟩ 0 (mod InterpVar)).2.1 =
      Module.endAddr 0 (mod AddrVar) :=
    Module.interp_addr_eq_endAddr 0 ⟨∅, ∅⟩ 0
      (hwf LabelVal (fun _ => Unit) FnValRes (fun _ _ => Unit) (fun _ _ _ _ => True))
  have hinst0 : (mod FuelVar).instFuel 0 = mod InterpVar :=
    Module.instFuel_eq 0
      (hwf FuelLabel LabelVal FuelFn FnValRes (fun _ _ f₁ f₂ => f₁ 0 = f₂))
  obtain ⟨state₀, addr₀, funcs_wp, funcs_fuel, hpre₀, hQ₀, hfs, hrun⟩ :=
    Module.exists_fuel_aux
      (hwf Pre FuelLabel FnWp FuelFn FuelFnOk)
      (fun n₁ n₂ _ => hwf FuelLabel FuelLabel FuelFn FuelFn (RF_mono n₁ n₂))
      (fun n => hwf FuelLabel FuelLabel FuelFn FuelFn (fun _ _ f₁ f₂ => f₁ n = f₂ n))
      MemPrefix.empty (by rw [hinst0]; dsimp only [InterpVar, AddrVar] at hfitNat haddrEq ⊢; omega) hQ
  have haddr0 : addr₀ = Module.endAddr 0 (mod AddrVar) := by
    have h0 := hrun 0
    rw [hinst0] at h0
    have heq := (congrArg (fun x => x.2.1) h0).symm
    dsimp only [InterpVar, AddrVar] at haddrEq heq ⊢
    omega
  obtain ⟨hQ₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ (by omega) hQ₀
  have hf₁ : FuelFnOk _ _ funcs_wp.1 funcs_fuel.1 := by
    cases hfs with | cons hf₁ _ => exact hf₁
  obtain ⟨fuel, state', val, hok, hpost⟩ := hf₁.2 _ _ _ _ hQ₃
  obtain ⟨bs₁', bs₂', bs₃', hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
  have hmod_eq :
      Module.interp fuel ⟨∅, ∅⟩ 0 (mod InterpVar) =
      (state₀, addr₀, fnsMap (fun f => f fuel) funcs_fuel) := by
    rw [← Module.instFuel_eq fuel
      (hwf FuelLabel LabelVal FuelFn FnValRes (fun _ _ f₁ f₂ => f₁ fuel = f₂))]
    exact hrun fuel
  refine ⟨fuel, (bs₁', bs₂', bs₃', val), ?_, hq⟩
  unfold callInterpFuel
  rw [hmod_eq]
  rcases funcs_fuel with ⟨_, _⟩
  dsimp only [fnsMap, Mem.storeBytes] at hok ⊢
  rw [hok]
  simp only [Res.bind, hl₁, hl₂, hl₃, ByteArray.mk_toList]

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
  fun _ mod hwf bs₁ bs₂ bs₃ hfit _ hQ =>
    Res.Sat_getOk _ (callInterpFuel_sound _ mod hwf bs₁ bs₂ bs₃ hfit hQ)

def BodyInterpTy :=
  (t : type) → (env : Body.Env) → (state : Body.State) → (b : PBodyTy t) → Body.Wf b →
  (Q : Body.State → t.Interp → Prop) →
  Body.Wp env state (b WpVar) Q →
  Body.State × type.Interp t

def bodyInterpSound (interp : BodyInterpTy) : Prop :=
  ∀ {env state t b} (hwf : Body.Wf b) {Q}
    (wp : Body.Wp env state (b WpVar) Q),
    let (state', y) := interp t env state b hwf Q wp
    Q state' y

def bodyInterp : BodyInterpTy := fun t env state b hwf Q wp =>
  let run fuel := ((b InterpVar).interp fuel env state).bind (AnyVal.get t)
  let f := findFuel (fun fuel => (run fuel).isOk) (by
    obtain ⟨fuel, state', y, hok, _⟩ := wp_impl_exists_fuel env state hwf wp
    exact ⟨fuel, by simp [run, hok, Res.bind, AnyVal.get_mk, Res.isOk]⟩)
  (run f.1).getOk f.2

theorem bodyInterp_sound : bodyInterpSound bodyInterp := by
  intro env state t b hwf Q wp
  unfold bodyInterp
  dsimp only
  refine Res.Sat_getOk (Q := fun (r : Body.State × t.Interp) => Q r.1 r.2) _ ?_
  refine (Body.sound _ (hwf Pre LabelVal FnWp FnValRes (LabelSound env Q) FnSound) wp).bind ?_
  rintro _ ⟨_, _, rfl, hv⟩
  simpa [AnyVal.get_mk, Res.Sat] using hv

theorem interpDeterministic {t env state} (b : PBodyTy t) (hwf : Body.Wf b)
    state' y (interp₁ interp₂ : BodyInterpTy)
    (h₁ : bodyInterpSound interp₁) (h₂ : bodyInterpSound interp₂)
    (h : Body.Wp env state (b WpVar) (fun s r => s = state' ∧ r = y)) :
    interp₁ t env state b hwf _ h = interp₂ t env state b hwf _ h := by
  have ⟨hm₁, hy₁⟩ := h₁ hwf h
  have ⟨hm₂, hy₂⟩ := h₂ hwf h
  exact Prod.ext (hm₁.trans hm₂.symm) (hy₁.trans hy₂.symm)
