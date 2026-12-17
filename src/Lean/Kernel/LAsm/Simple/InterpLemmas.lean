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
  cases op <;> grind [Op.Wp, Op.interp]

theorem MemOp.Wp_interp {ts argts} mem (op : MemOp argts ts) args Q
    (h : op.Wp mem argts args Q) :
    ∃ mem' x, op.interp mem argts args = (mem', some x) ∧ Q mem' x := by
  cases op <;> rcases args with _ <;> grind [MemOp.Wp, MemOp.interp, Option.isSome_iff_exists]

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

def LabelSound {t : type} (Q : Mem 64 → t.Interp → Prop) : ∀ ts, Pre ts → LabelVal ts → Prop :=
  fun _ P l => ∀ mem a, P mem a → (l mem a).Sat fun r => ∃ mem' v, r = ⟨mem', t, v⟩ ∧ Q mem' v

def FnSound : ∀ as t, FnWp as t → FnValRes as t → Prop :=
  fun _ _ F f => ∀ mem args Q, F mem args Q → (f mem args).Sat fun r => Q r.1 r.2

theorem Body.sound (fuel : Nat) {t mem Q b₁ b₂}
    (h : Body.Forall₂ (LabelSound Q) FnSound b₁ b₂) (hw : Body.Wp mem b₁ Q) :
    (Body.interp fuel mem b₂).Sat fun r => ∃ mem' v, r = ⟨mem', t, v⟩ ∧ Q mem' v := by
  induction h generalizing mem with
  | call hf _ ih =>
    cases hw with | call hfx hk =>
    exact (hf _ _ _ hfx).bind fun (mem', v) hv => ih v (hk mem' v hv)
  | memop _ ih =>
    cases hw with | memop hop hk =>
    obtain ⟨mem', x, hstep, hq'⟩ := MemOp.Wp_interp _ _ _ _ hop
    simp only [Body.interp, hstep]
    exact ih x (hk mem' x hq')
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    suffices ∀ n mem a, Body.Wp mem (.loop a body₁ after₁) Q →
        (Body.interp.runLoop (fun c m a' => Body.interp fuel m
          (body₂ c (fun m' b => Body.interp fuel m' (after₂ b)) a')) n mem a).Sat
          fun r => ∃ mem' v, r = ⟨mem', t, v⟩ ∧ Q mem' v from this fuel mem init hw
    intro n
    induction n with
    | zero => exact fun _ _ _ => trivial
    | succ n ihn =>
      intro mem a hw
      cases hw with | loop _ _ hbody hcontinue hafter =>
      exact ihbody _ _ _ _ (fun mem' a' ha' => ihn mem' a' (hcontinue mem' a' ha'))
        (fun mem' b hb => ihafter b (hafter mem' b hb)) a hbody
  | _ => cases hw <;> grind [Body.interp, Res.Sat, Op.Wp_interp, LabelSound]

def MemPrefix (mem : Mem 64) (addr : Nat) : Prop :=
  ∃ acc : List UInt8, acc.length = addr ∧ addr ≤ 2 ^ 64 ∧ mem = acc.At 0

theorem MemPrefix.empty : MemPrefix ∅ 0 :=
  ⟨[], rfl, by decide, (List.At_nil 0).symm⟩

theorem MemPrefix.size_eq {mem addr} (h : MemPrefix mem addr) :
    mem.size = addr := by
  rcases h with ⟨acc, hlen, hle, rfl⟩
  rw [List.At_size acc 0 (by omega), hlen]

theorem MemPrefix.alloc {mem addr} (h : MemPrefix mem addr)
    (bs : List UInt8) (hbound : mem.size + bs.length ≤ 2 ^ 64) :
    mem.inter (bs.At (BitVec.ofNat 64 addr)) = ∅ ∧
    MemPrefix (mem.storeBytes (BitVec.ofNat 64 addr) bs) (addr + bs.length) := by
  have hsize := h.size_eq
  rcases h with ⟨acc, hlen, hle, rfl⟩
  have hsum : acc.length + bs.length ≤ 2 ^ 64 := by omega
  have haddr : (0 : BitVec 64) + BitVec.ofNat 64 acc.length = BitVec.ofNat 64 addr := by
    simp [hlen]
  refine ⟨?_, acc ++ bs, by simp [hlen], by omega, ?_⟩
  · rw [← haddr]
    exact List.disjoint_At_append acc bs 0 hsum
  · unfold Mem.storeBytes
    rw [← haddr]
    exact (List.At_append acc bs 0 hsum).symm

private theorem MemPrefix.allocByteArray {mem addr} (h : MemPrefix mem addr)
    (bs : ByteArray) (hbound : mem.size + bs.size ≤ 2 ^ 64) :
    mem.inter (bs.toList.At (BitVec.ofNat 64 addr)) = ∅ ∧
    MemPrefix (mem.storeBytes (BitVec.ofNat 64 addr) bs.toList) (addr + bs.size) := by
  simpa [ByteArray.length_toList] using
    h.alloc bs.toList (by simpa [ByteArray.length_toList] using hbound)

private theorem MemPrefix.allocUninit {mem addr} (h : MemPrefix mem addr)
    (size : BitVec 64) (hbound : mem.size + size.toNat ≤ 2 ^ 64) :
    let b : ByteArray := ⟨Array.replicate size.toNat 0⟩
    b.toList = List.replicate size.toNat 0 ∧
    b.toList.length = size.toNat ∧
    mem.inter (b.toList.At (BitVec.ofNat 64 addr)) = ∅ ∧
    MemPrefix (mem.storeBytes (BitVec.ofNat 64 addr) (List.replicate size.toNat 0))
      (addr + size.toNat) := by
  intro b
  have hlist : b.toList = List.replicate size.toNat 0 := by
    rw [ByteArray.toList_eq_data_toList]; simp [b]
  obtain ⟨hdisj, hpre⟩ := h.alloc (List.replicate size.toNat 0) (by simpa using hbound)
  exact ⟨hlist, by simp [hlist], by simpa [hlist] using hdisj, by simpa using hpre⟩

private theorem callWp_alloc3 {mem₀ addr₀} {bs₁ bs₂ bs₃ : ByteArray}
    {P : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hpre₀ : MemPrefix mem₀ addr₀)
    (h : mem₀.AllocInit bs₁ fun a₁ m₁ =>
      m₁.AllocInit bs₂ fun a₂ m₂ =>
      m₂.AllocInit bs₃ fun a₃ m₃ => P a₁ a₂ a₃ m₃) :
    let a₁ := BitVec.ofNat 64 addr₀
    let m₁ := mem₀.storeBytes a₁ bs₁.toList
    let a₂ := BitVec.ofNat 64 (addr₀ + bs₁.size)
    let m₂ := m₁.storeBytes a₂ bs₂.toList
    let a₃ := BitVec.ofNat 64 (addr₀ + bs₁.size + bs₂.size)
    let m₃ := m₂.storeBytes a₃ bs₃.toList
    P a₁ a₂ a₃ m₃ ∧
      bs₁.size ≤ 2 ^ 64 ∧ bs₂.size ≤ 2 ^ 64 ∧ bs₃.size ≤ 2 ^ 64 := by
  obtain ⟨hb₁, h₁⟩ := h
  obtain ⟨hd₁, hp₁⟩ := hpre₀.allocByteArray bs₁ hb₁
  obtain ⟨hb₂, h₂⟩ := h₁ _ hd₁
  obtain ⟨hd₂, hp₂⟩ := hp₁.allocByteArray bs₂ (by simpa [Mem.storeBytes] using hb₂)
  obtain ⟨hb₃, h₃⟩ := h₂ _ hd₂
  obtain ⟨hd₃, _⟩ := hp₂.allocByteArray bs₃ (by simpa [Mem.storeBytes] using hb₃)
  exact ⟨h₃ _ hd₃, by omega, by omega, by omega⟩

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

theorem Module.sound (fuel : Nat) {sig mem addr Q m₁ m₂}
    (h : Module.Forall₂ FnSound m₁ m₂) (hpre : MemPrefix mem addr) (hw : Module.Wp mem m₁ Q) :
    let r := Module.interp fuel mem addr m₂
    ∃ funcs₁, MemPrefix r.1 r.2.1 ∧ Fns.Forall₂ FnSound sig funcs₁ r.2.2 ∧ Q r.1 funcs₁ := by
  induction h generalizing mem addr with
  | letconst _ ih =>
    obtain ⟨_, hop, hk⟩ := hw
    exact ih _ hpre (hk _ (Op.Wp_interp _ _ _ hop))
  | @letmemUninit size _ _ _ ih =>
    obtain ⟨hbound, hk⟩ := hw
    obtain ⟨hlist, hlen, hdisj, hpre'⟩ := hpre.allocUninit size hbound
    exact ih _ hpre' (by simpa [Mem.storeBytes, hlist] using hk _ _ hlen hdisj)
  | @letmemLiteral bs _ _ _ ih =>
    obtain ⟨hbound, hk⟩ := hw
    obtain ⟨hdisj, hpre'⟩ := hpre.allocByteArray bs hbound
    exact ih _ hpre' (hk _ hdisj)
  | letfn hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    refine ih F _ (fun mem' args Q' hq => ?_) hpre hk
    refine (Body.sound fuel (hf (LabelSound Q') args) (hF mem' Q' args hq)).bind ?_
    rintro _ ⟨_, _, rfl, hv⟩
    simpa [AnyVal.get_mk, Res.Sat] using hv
  | export_ hfs => exact ⟨_, hpre, hfs, hw⟩

theorem callInterpFuel_sound (fuel : Nat) mod (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ {Q} (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    (callInterpFuel fuel mod bs₁ bs₂ bs₃).Sat Q := by
  unfold callInterpFuel
  have hmod := Module.sound fuel (hwf Pre LabelVal FnWp FnValRes FnSound) MemPrefix.empty hQ
  rcases hmod with ⟨funcs₁, hpre₀, hfs, hQ₀⟩
  generalize Module.interp fuel ∅ 0 (mod type.Interp LabelVal FnValRes) = r at hpre₀ hfs hQ₀ ⊢
  rcases r with ⟨mem₀, addr₀, funcs₂⟩
  obtain ⟨hQ₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ hQ₀
  cases hfs with
  | cons hf₁ _ =>
    refine (hf₁ _ _ _ hQ₃).bind fun (_, _) hpost => ?_
    obtain ⟨_, _, _, hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
    simpa only [hl₁, hl₂, hl₃, ByteArray.mk_toList, Res.Sat] using hq

abbrev FuelLabel (ts : List type) : Type := Nat → LabelVal ts
abbrev FuelFn (as : List type) (r : type) : Type := Nat → FnValRes as r

def LabelMono {ts} (l₁ l₂ : LabelVal ts) : Prop :=
  ∀ mem a r, l₁ mem a = .ok r → l₂ mem a = .ok r

def FnMono {as t} (f₁ f₂ : FnValRes as t) : Prop :=
  ∀ mem args r, f₁ mem args = .ok r → f₂ mem args = .ok r

def RL_mono (n₁ n₂ : Nat) : ∀ ts, FuelLabel ts → FuelLabel ts → Prop :=
  fun _ l₁ l₂ => LabelMono (l₁ n₁) (l₂ n₂)

def RF_mono (n₁ n₂ : Nat) : ∀ as t, FuelFn as t → FuelFn as t → Prop :=
  fun _ _ f₁ f₂ => FnMono (f₁ n₁) (f₂ n₂)

def Body.instFuel (fuel : Nat) {t : type} :
    Body type.Interp FuelLabel FuelFn t → Body type.Interp LabelVal FnValRes t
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
    Module type.Interp FuelLabel FuelFn sig → Module type.Interp LabelVal FnValRes sig
  | .letconst argts args op k => .letconst argts args op (fun r => instFuel fuel (k r))
  | .letmemUninit size k => .letmemUninit size (fun a => instFuel fuel (k a))
  | .letmemLiteral bs k => .letmemLiteral bs (fun a => instFuel fuel (k a))
  | .letfn argts f k =>
    .letfn argts (fun args => Body.instFuel fuel (f args))
      (fun g => instFuel fuel (k (fun _ => g)))
  | .export_ fs => .export_ (fnsMap (fun f => f fuel) fs)

private theorem runLoop_mono {α}
    {step₁ step₂ : (Mem 64 → α → Res AnyVal) → Mem 64 → α → Res AnyVal}
    (hstep : ∀ c₁ c₂, (∀ m a r, c₁ m a = .ok r → c₂ m a = .ok r) →
      ∀ m a r, step₁ c₁ m a = .ok r → step₂ c₂ m a = .ok r)
    {k₁ k₂} (hk : k₁ ≤ k₂) {m a r}
    (hok : Body.interp.runLoop step₁ k₁ m a = .ok r) :
    Body.interp.runLoop step₂ k₂ m a = .ok r := by
  induction k₁ generalizing k₂ m a r with
  | zero => cases hok
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      exact hstep _ _ (fun _ _ _ h => ih (k₂ := k₂) (by omega) h) m a r hok

theorem Body.instFuel_interp_mono {t n₁ n₂} (hn : n₁ ≤ n₂)
    {b₁ : Body type.Interp FuelLabel FuelFn t} {b₂}
    (h : Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂) b₁ b₂) {mem r}
    (hok : Body.interp n₁ mem (b₁.instFuel n₁) = .ok r) :
    Body.interp n₂ mem (b₂.instFuel n₂) = .ok r := by
  induction h generalizing mem r with
  | call hf _ ih =>
    simp only [Body.instFuel, Body.interp] at hok ⊢
    obtain ⟨⟨_, _⟩, hfv, hk⟩ := Res.bind_eq_ok hok
    rw [hf _ _ _ hfv]
    exact ih _ hk
  | @loop _ _ init body₁ body₂ after₁ after₂ _ _ ihbody ihafter =>
    exact runLoop_mono
      (fun c₁ c₂ hc m a _ hr =>
        ihbody (fun _ => c₁) (fun _ => c₂)
          (fun _ m' b => Body.interp n₁ m' (Body.instFuel n₁ (after₁ b)))
          (fun _ m' b => Body.interp n₂ m' (Body.instFuel n₂ (after₂ b)))
          hc (fun _ b _ h => ihafter b h) a (mem := m) hr)
      hn hok
  | _ => grind [Body.instFuel, Body.interp, RL_mono, LabelMono]

theorem Body.instFuel_eq {t} n {b₁ : Body type.Interp FuelLabel FuelFn t} {b₂}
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

theorem Body.instFuel_congr {t} n {b₁ b₂ : Body type.Interp FuelLabel FuelFn t}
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

def FuelLabelOk {t : type} (Q : Mem 64 → t.Interp → Prop) : ∀ ts, Pre ts → FuelLabel ts → Prop :=
  fun _ P l =>
    (∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (l n₁) (l n₂)) ∧
    (∀ mem a, P mem a → ∃ n mem' v, l n mem a = .ok ⟨mem', t, v⟩ ∧ Q mem' v)

def FuelFnOk : ∀ as t, FnWp as t → FuelFn as t → Prop :=
  fun _ _ F f =>
    (∀ n₁ n₂, n₁ ≤ n₂ → FnMono (f n₁) (f n₂)) ∧
    (∀ mem args Q, F mem args Q → ∃ n mem' v, f n mem args = .ok (mem', v) ∧ Q mem' v)

theorem Body.exists_fuel {t mem Q b₁} {b₂ : Body type.Interp FuelLabel FuelFn t}
    (hw : Body.Wp mem b₁ Q)
    (h_sem : Body.Forall₂ (FuelLabelOk Q) FuelFnOk b₁ b₂)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂) b₂ b₂) :
    ∃ n mem' v,
      Body.interp n mem (b₂.instFuel n) = .ok ⟨mem', t, v⟩ ∧ Q mem' v := by
  revert b₂
  induction hw with
  | ret hq => intro _ h_sem _; cases h_sem; exact ⟨0, _, _, rfl, hq⟩
  | call hf hk ih =>
    intro _ h_sem h_mono
    cases h_sem with
    | @call _ _ _ _ _ _ k₂ hrel_f hrel_k =>
      obtain ⟨n₁, mem₁, r, hfr, hq'⟩ := hrel_f.2 _ _ _ hf
      have h_mono_k : ∀ a b, a ≤ b →
          Body.Forall₂ (RL_mono a b) (RF_mono a b) (k₂ r) (k₂ r) :=
        fun a b hab => by cases h_mono a b hab with | call _ hm => exact hm r
      obtain ⟨n₂, mem₂, v, hkv, hq⟩ := ih mem₁ r hq' (hrel_k r) h_mono_k
      refine ⟨max n₁ n₂, mem₂, v, ?_, hq⟩
      simp only [Body.instFuel, Body.interp]
      rw [hrel_f.1 n₁ (max n₁ n₂) (Nat.le_max_left _ _) _ _ _ hfr]
      exact Body.instFuel_interp_mono (Nat.le_max_right _ _)
        (h_mono_k n₂ (max n₁ n₂) (Nat.le_max_right _ _)) hkv
  | @letin mem _ _ _ Q' argts args op hop _ ih =>
    intro _ h_sem h_mono
    cases h_sem with
    | @letin _ _ _ _ _ k₂ hrel_k =>
      exact ih (op.interp argts args) (Op.Wp_interp op args (Q' mem) hop)
        (b₂ := k₂ (op.interp argts args)) (hrel_k _)
        fun a b hab => by cases h_mono a b hab with | letin hm => exact hm _
  | @memop mem _ _ _ Q' argts args op hop _ ih =>
    intro _ h_sem h_mono
    cases h_sem with
    | @memop _ _ _ _ _ k₂ hrel_k =>
      obtain ⟨mem', x, hstep, hq'⟩ := MemOp.Wp_interp mem op args Q' hop
      obtain ⟨n, mem'', v, hok, hq⟩ := ih mem' x hq' (hrel_k x)
        fun a b hab => by cases h_mono a b hab with | memop hm => exact hm x
      exact ⟨n, mem'', v, by simp only [Body.instFuel, Body.interp, hstep]; exact hok, hq⟩
  | @ite _ c _ _ _ _ _ iht ihf =>
    intro _ h_sem h_mono
    cases h_sem with
    | @ite _ _ _ a₂ b₂' hrel_t hrel_f =>
      cases c with
      | true =>
        exact iht rfl (b₂ := a₂) hrel_t
          fun a b hab => by cases h_mono a b hab with | ite hm _ => exact hm
      | false =>
        exact ihf rfl (b₂ := b₂') hrel_f
          fun a b hab => by cases h_mono a b hab with | ite _ hm => exact hm
  | goto hl =>
    intro _ h_sem _
    cases h_sem with | goto hrel_l => exact hrel_l.2 _ _ hl
  | @loop _ Q t_b t_c arg _ _ P_c P_b _ _ _ ihbody ihcont ihafter =>
    intro _ h_sem h_mono
    cases h_sem with
    | @loop _ _ _ _ body₂ _ after₂ hrel_body hrel_after =>
      let c_fuel : FuelLabel t_c := fun n m a =>
        Body.interp n m (Body.instFuel n (.loop a body₂ after₂))
      let b_fuel : FuelLabel t_b := fun n m b =>
        Body.interp n m (Body.instFuel n (after₂ b))
      have h_mono_loop : ∀ a n₁ n₂, n₁ ≤ n₂ →
          Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂)
            (.loop a body₂ after₂) (.loop a body₂ after₂) :=
        fun _ n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | loop hmb hma => exact .loop hmb hma
      have h_mono_after : ∀ b n₁ n₂, n₁ ≤ n₂ →
          Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂) (after₂ b) (after₂ b) :=
        fun b n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | loop _ hma => exact hma b
      have hc_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (c_fuel n₁) (c_fuel n₂) :=
        fun n₁ n₂ hn _ a _ hok => Body.instFuel_interp_mono hn (h_mono_loop a n₁ n₂ hn) hok
      have hb_mono : ∀ n₁ n₂, n₁ ≤ n₂ → LabelMono (b_fuel n₁) (b_fuel n₂) :=
        fun n₁ n₂ hn _ b _ hok => Body.instFuel_interp_mono hn (h_mono_after b n₁ n₂ hn) hok
      have hc_ok : FuelLabelOk Q t_c P_c c_fuel :=
        ⟨hc_mono, fun m a hpc => ihcont m a hpc (.loop hrel_body hrel_after) (h_mono_loop a)⟩
      have hb_ok : FuelLabelOk Q t_b P_b b_fuel :=
        ⟨hb_mono, fun m b hpb => ihafter m b hpb (hrel_after b) (h_mono_after b)⟩
      obtain ⟨n, mem', v, hok, hq⟩ := ihbody (hrel_body P_c c_fuel P_b b_fuel hc_ok hb_ok arg)
        fun n₁ n₂ hn => by
          cases h_mono n₁ n₂ hn with
          | loop hmb _ => exact hmb _ _ _ _ (hc_mono n₁ n₂ hn) (hb_mono n₁ n₂ hn) arg
      refine ⟨n + 1, mem', v, ?_, hq⟩
      cases h_mono n (n + 1) (Nat.le_succ n) with
      | loop hmb hma =>
        let nextCont : LabelVal t_c := Body.interp.runLoop (fun c m x => Body.interp (n + 1) m
          (Body.instFuel (n + 1) (body₂ (fun _ => c)
            (fun _ => fun m' b => Body.interp (n + 1) m' (Body.instFuel (n + 1) (after₂ b))) x))) n
        let nextBrk : LabelVal t_b :=
          fun m' b => Body.interp (n + 1) m' (Body.instFuel (n + 1) (after₂ b))
        have hstep_mono : LabelMono (c_fuel n) nextCont :=
          fun _ _ _ hr =>
            runLoop_mono
              (fun c₁ c₂ hc m x _ h =>
                Body.instFuel_interp_mono (Nat.le_succ n)
                  (hmb (fun _ => c₁) (fun _ => c₂)
                    (fun _ m' b => Body.interp n m' (Body.instFuel n (after₂ b)))
                    (fun _ m' b => Body.interp (n + 1) m' (Body.instFuel (n + 1) (after₂ b)))
                    hc (fun _ b _ hb => Body.instFuel_interp_mono (Nat.le_succ n) (hma b) hb) x)
                  (mem := m) h)
              (Nat.le_refl n) hr
        exact Body.instFuel_interp_mono (Nat.le_succ n)
          (hmb c_fuel (fun _ => nextCont) b_fuel (fun _ => nextBrk)
            hstep_mono (hb_mono n (n + 1) (Nat.le_succ n)) arg) hok

theorem wp_impl_exists_fuel mem {t Q b}
    (hwf : Body.Wf b) (hw : Body.Wp mem (b type.Interp Pre FnWp) Q) :
    ∃ fuel mem' y,
      (b type.Interp LabelVal FnValRes).interp fuel mem = .ok ⟨mem', t, y⟩ ∧ Q mem' y := by
  obtain ⟨fuel, mem', y, hok, hq⟩ := Body.exists_fuel hw
    (hwf Pre FuelLabel FnWp FuelFn (FuelLabelOk Q) FuelFnOk)
    fun n₁ n₂ _ => hwf FuelLabel FuelLabel FuelFn FuelFn (RL_mono n₁ n₂) (RF_mono n₁ n₂)
  have heq := Body.instFuel_eq fuel
    (hwf FuelLabel LabelVal FuelFn FnValRes
      (fun _ l₁ l₂ => l₁ fuel = l₂) (fun _ _ f₁ f₂ => f₁ fuel = f₂))
  exact ⟨fuel, mem', y, heq ▸ hok, hq⟩

theorem Module.instFuel_eq {sig} n {m₁ : Module type.Interp FuelLabel FuelFn sig} {m₂}
    (h : Module.Forall₂ (fun _ _ f₁ f₂ => f₁ n = f₂) m₁ m₂) :
    m₁.instFuel n = m₂ := by
  induction h with
  | letconst _ ih | letmemUninit _ ih | letmemLiteral _ ih =>
    simp only [Module.instFuel, funext ih]
  | letfn hf _ ih =>
    simp only [Module.instFuel]
    congr 1
    · funext args; exact Body.instFuel_eq n (hf (fun _ l₁ l₂ => l₁ n = l₂) args)
    · funext g; exact ih _ _ rfl
  | export_ hfs =>
    simp only [Module.instFuel, fnsMap_eq_of_forall₂ (fun {_ _} (f : FuelFn _ _) => f n) hfs]

theorem Module.instFuel_congr {sig} n {m₁ m₂ : Module type.Interp FuelLabel FuelFn sig}
    (h : Module.Forall₂ (fun _ _ f₁ f₂ => f₁ n = f₂ n) m₁ m₂) :
    m₁.instFuel n = m₂.instFuel n := by
  induction h with
  | letconst _ ih | letmemUninit _ ih | letmemLiteral _ ih =>
    simp only [Module.instFuel, funext ih]
  | letfn hf _ ih =>
    simp only [Module.instFuel]
    congr 1
    · funext args; exact Body.instFuel_congr n (hf (fun _ l₁ l₂ => l₁ n = l₂ n) args)
    · funext g; exact ih _ _ rfl
  | export_ hfs =>
    simp only [Module.instFuel, fnsMap_congr_of_forall₂ (fun {_ _} (f : FuelFn _ _) => f n) hfs]

theorem Module.exists_fuel_aux {sig mem addr Q m_wp}
    {m_fuel : Module type.Interp FuelLabel FuelFn sig}
    (h_sem : Module.Forall₂ FuelFnOk m_wp m_fuel)
    (h_mono : ∀ n₁ n₂, n₁ ≤ n₂ → Module.Forall₂ (RF_mono n₁ n₂) m_fuel m_fuel)
    (h_eq : ∀ n, Module.Forall₂ (fun _ _ f₁ f₂ => f₁ n = f₂ n) m_fuel m_fuel)
    (hpre : MemPrefix mem addr)
    (hw : Module.Wp mem m_wp Q) :
    ∃ mem₀ addr₀ funcs_wp funcs_fuel,
      MemPrefix mem₀ addr₀ ∧
      Q mem₀ funcs_wp ∧
      Fns.Forall₂ FuelFnOk sig funcs_wp funcs_fuel ∧
      ∀ n, Module.interp n mem addr (m_fuel.instFuel n) =
        (mem₀, addr₀, fnsMap (fun f => f n) funcs_fuel) := by
  induction h_sem generalizing mem addr with
  | @letconst _ argts args op _ _ _ ih =>
    obtain ⟨_, hop, hk⟩ := hw
    exact ih _
      (fun a b hab => by cases h_mono a b hab with | letconst hm => exact hm _)
      (fun n => by cases h_eq n with | letconst he => exact he _)
      hpre (hk _ (Op.Wp_interp _ _ _ hop))
  | @letmemUninit size _ _ _ ih =>
    obtain ⟨hbound, hk⟩ := hw
    obtain ⟨hlist, hlen, hdisj, hpre'⟩ := hpre.allocUninit size hbound
    exact ih _
      (fun a b hab => by cases h_mono a b hab with | letmemUninit hm => exact hm _)
      (fun n => by cases h_eq n with | letmemUninit he => exact he _)
      hpre' (by simpa [Mem.storeBytes, hlist] using hk _ _ hlen hdisj)
  | @letmemLiteral bs _ _ _ ih =>
    obtain ⟨hbound, hk⟩ := hw
    obtain ⟨hdisj, hpre'⟩ := hpre.allocByteArray bs hbound
    exact ih _
      (fun a b hab => by cases h_mono a b hab with | letmemLiteral hm => exact hm _)
      (fun n => by cases h_eq n with | letmemLiteral he => exact he _)
      hpre' (hk _ hdisj)
  | @letfn t_r argts _ f_fuel _ k_fuel hf _ ih =>
    obtain ⟨F, hF, hk⟩ := hw
    let g_fuel : FuelFn argts t_r := fun n mem' args =>
      (Body.interp n mem' (Body.instFuel n (f_fuel args))).bind (AnyVal.get t_r)
    have hf_mono : ∀ args n₁ n₂, n₁ ≤ n₂ →
        Body.Forall₂ (RL_mono n₁ n₂) (RF_mono n₁ n₂) (f_fuel args) (f_fuel args) :=
      fun args n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | letfn hmf _ => exact hmf _ args
    have hg_mono : ∀ n₁ n₂, n₁ ≤ n₂ → FnMono (g_fuel n₁) (g_fuel n₂) := by
      intro n₁ n₂ hn mem' args r hok
      obtain ⟨_, hv, hget⟩ := Res.bind_eq_ok hok
      simp only [g_fuel, Body.instFuel_interp_mono hn (hf_mono args n₁ n₂ hn) hv, Res.bind, hget]
    have hg_ok : FuelFnOk argts t_r F g_fuel := by
      refine ⟨hg_mono, fun mem' args Q' hq' => ?_⟩
      obtain ⟨n, mem'', v, hok, hv⟩ :=
        Body.exists_fuel (hF mem' Q' args hq') (hf (FuelLabelOk Q') args) (hf_mono args)
      exact ⟨n, mem'', v, by simp only [g_fuel, hok, Res.bind, AnyVal.get_mk], hv⟩
    obtain ⟨mem₀, addr₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, hrun⟩ :=
      ih F g_fuel hg_ok
        (fun n₁ n₂ hn => by cases h_mono n₁ n₂ hn with | letfn _ hmk => exact hmk _ _ (hg_mono n₁ n₂ hn))
        (fun n => by cases h_eq n with | letfn _ hke => exact hke _ _ rfl)
        hpre hk
    refine ⟨mem₀, addr₀, funcs_wp, funcs_fuel, hpre₀, hq₀, hfs, fun n => ?_⟩
    simp only [Module.instFuel, Module.interp]
    have hcongr :
        Module.instFuel n (k_fuel (fun _ => g_fuel n)) = Module.instFuel n (k_fuel g_fuel) := by
      cases h_eq n with
      | letfn _ hke => exact Module.instFuel_congr n (hke (fun _ => g_fuel n) g_fuel rfl)
    rw [hcongr, hrun n]
  | export_ hfs => exact ⟨mem, addr, _, _, hpre, hw, hfs, fun _ => rfl⟩

theorem callInterpFuel_exists_fuel mod (hwf : Module.Wf mod)
    bs₁ bs₂ bs₃ {Q} (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    ∃ fuel r, callInterpFuel fuel mod bs₁ bs₂ bs₃ = .ok r ∧ Q r := by
  obtain ⟨mem₀, addr₀, funcs_wp, funcs_fuel, hpre₀, hQ₀, hfs, hrun⟩ :=
    Module.exists_fuel_aux
      (hwf Pre FuelLabel FnWp FuelFn FuelFnOk)
      (fun n₁ n₂ _ => hwf FuelLabel FuelLabel FuelFn FuelFn (RF_mono n₁ n₂))
      (fun n => hwf FuelLabel FuelLabel FuelFn FuelFn (fun _ _ f₁ f₂ => f₁ n = f₂ n))
      MemPrefix.empty hQ
  obtain ⟨hQ₃, hb₁, hb₂, hb₃⟩ := callWp_alloc3 hpre₀ hQ₀
  have hf₁ : FuelFnOk _ _ funcs_wp.1 funcs_fuel.1 := by
    cases hfs with | cons hf₁ _ => exact hf₁
  obtain ⟨fuel, mem', val, hok, hpost⟩ := hf₁.2 _ _ _ hQ₃
  obtain ⟨bs₁', bs₂', bs₃', hl₁, hl₂, hl₃, hq⟩ := loadBytes_call3 hb₁ hb₂ hb₃ hpost
  have hmod_eq :
      Module.interp fuel ∅ 0 (mod type.Interp LabelVal FnValRes) =
      (mem₀, addr₀, fnsMap (fun f => f fuel) funcs_fuel) := by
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
    bs₁ bs₂ bs₃ (h : ∃ Q, CallWp mod bs₁ bs₂ bs₃ Q) : ByteArrayRetTy :=
  let f := findFuel (fun fuel => (callInterpFuel fuel mod bs₁ bs₂ bs₃).isOk) (by
    rcases h with ⟨Q, hQ⟩
    obtain ⟨fuel, r, hok, _⟩ := callInterpFuel_exists_fuel mod hwf bs₁ bs₂ bs₃ hQ
    exact ⟨fuel, by simp [hok, Res.isOk]⟩)
  (callInterpFuel f.1 mod bs₁ bs₂ bs₃).getOk f.2

def callInterp : CallInterpTy :=
  fun mod hwf bs₁ bs₂ bs₃ h => callInterpOfWp mod hwf bs₁ bs₂ bs₃ (let ⟨y, hy⟩ := h; ⟨Eq y, hy⟩)

theorem callInterp_sound : CallInterpSound callInterp :=
  fun _ mod hwf bs₁ bs₂ bs₃ _ hQ =>
    Res.Sat_getOk _ (callInterpFuel_sound _ mod hwf bs₁ bs₂ bs₃ hQ)

def BodyInterpTy :=
  (t : type) → (mem : Mem 64) → (b : PBodyTy t) → Body.Wf b →
  (Q : Mem 64 → t.Interp → Prop) →
  Body.Wp mem (b type.Interp Pre FnWp) Q →
  Mem 64 × type.Interp t

def bodyInterpSound (interp : BodyInterpTy) : Prop :=
  ∀ {mem t b} (hwf : Body.Wf b) {Q}
    (wp : Body.Wp mem (b type.Interp Pre FnWp) Q),
    let (mem', y) := interp t mem b hwf Q wp
    Q mem' y

def bodyInterp : BodyInterpTy := fun t mem b hwf Q wp =>
  let run fuel := ((b type.Interp LabelVal FnValRes).interp fuel mem).bind (AnyVal.get t)
  let f := findFuel (fun fuel => (run fuel).isOk) (by
    obtain ⟨fuel, mem', y, hok, _⟩ := wp_impl_exists_fuel mem hwf wp
    exact ⟨fuel, by simp [run, hok, Res.bind, AnyVal.get_mk, Res.isOk]⟩)
  (run f.1).getOk f.2

theorem bodyInterp_sound : bodyInterpSound bodyInterp := by
  intro mem t b hwf Q wp
  unfold bodyInterp
  dsimp only
  refine Res.Sat_getOk (Q := fun (r : Mem 64 × t.Interp) => Q r.1 r.2) _ ?_
  refine (Body.sound _ (hwf Pre LabelVal FnWp FnValRes (LabelSound Q) FnSound) wp).bind ?_
  rintro _ ⟨_, _, rfl, hv⟩
  simpa [AnyVal.get_mk, Res.Sat] using hv

theorem interpDeterministic {t mem} (b : PBodyTy t) (hwf : Body.Wf b)
    mem' y (interp₁ interp₂ : BodyInterpTy)
    (h₁ : bodyInterpSound interp₁) (h₂ : bodyInterpSound interp₂)
    (h : Body.Wp mem (b type.Interp Pre FnWp) (fun m r => m = mem' ∧ r = y)) :
    interp₁ t mem b hwf _ h = interp₂ t mem b hwf _ h := by
  have ⟨hm₁, hy₁⟩ := h₁ hwf h
  have ⟨hm₂, hy₂⟩ := h₂ hwf h
  exact Prod.ext (hm₁.trans hm₂.symm) (hy₁.trans hy₂.symm)
