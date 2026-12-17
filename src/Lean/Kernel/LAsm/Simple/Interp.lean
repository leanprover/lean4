module

public import Simple.Semantics

@[expose] public section

inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

def Res.bind {α β} (x : Res α) (f : α → Res β) : Res β :=
  match x with
  | .ok v => f v
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel

def Res.isOk {α} : Res α → Bool
  | .ok _ => true
  | .stuck => false
  | .outOfFuel => false

def Res.getOk {α} : (r : Res α) → r.isOk = true → α
  | .ok v, _ => v

theorem Res.bind_eq_ok {α β} {x : Res α} {f : α → Res β} {r}
    (h : x.bind f = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | ok v => exact ⟨v, rfl, h⟩
  | stuck => cases h
  | outOfFuel => cases h

abbrev AnyVal := Mem 64 × (t : type) × t.Interp

def AnyVal.get (t : type) (x : AnyVal) : Res (Mem 64 × t.Interp) :=
  if h : x.2.1 = t then .ok (x.1, h ▸ x.2.2) else .stuck

theorem AnyVal.get_mk mem t v :
    AnyVal.get t ⟨mem, t, v⟩ = .ok (mem, v) := by
  simp [AnyVal.get]

def Op.interp {ts : List type} : (argts : List type) → Op argts ts → vars type.Interp argts → vars type.Interp ts
  | _, .const c, () => (c, ())
  | _, .add, (a, b, ()) => (a + b, ())
  | _, .sub, (a, b, ()) => (a - b, ())
  | _, .mul, (a, b, ()) => (a * b, ())
  | _, .div, (a, b, ()) => (a / b, ())
  | _, .ceqw, (a, b, ()) => (if a = b then true else false, ())
  | _, .ceql, (a, b, ()) => (if a = b then true else false, ())
  | _, .cnew, (a, b, ()) => (if a = b then false else true, ())
  | _, .cnel, (a, b, ()) => (if a = b then false else true, ())
  | _, .shl, (a, b, ()) => (a <<< b, ())

def MemOp.interp {ts : List type}: (mem: Mem 64) → (argts: List type) → MemOp argts ts → vars type.Interp argts → (Mem 64 × Option (vars type.Interp ts))
| mem, _, .load, (a, ()) =>
  match mem.loadInt a 8 with
  | none => (mem, .none)
  | some x =>
    (mem, .some (x, ()))
| mem, _, .store, (a, v, ()) =>
  match mem.loadInt a 8 with
  | none => (mem, .none)
  | some _ =>
    (mem.storeInt a 8 v.toInt, .some ())

abbrev FnValRes (argts : List type) (t_r : type) : Type :=
  Mem 64 → vars type.Interp argts → Res (Mem 64 × t_r.Interp)
abbrev LabelVal (ts : List type) : Type := Mem 64 → vars type.Interp ts → Res AnyVal

def Body.interp (fuel : Nat) {t : type} (mem : Mem 64) : Body type.Interp LabelVal FnValRes t → Res AnyVal
  | .ret v => .ok ⟨mem, t, v⟩
  | .call f x k =>
    (f mem x).bind fun (mem', r) => interp fuel mem' (k r)
  | .letin argts args op k => interp fuel mem (k (op.interp argts args))
  | .memop argts args op k =>
    match op.interp mem argts args with
      | (_, .none) => .stuck
      | (mem', .some x) => interp fuel mem' (k x)
  | .ite c e_t e_f => if c then interp fuel mem e_t else interp fuel mem e_f
  | .goto arg l => l mem arg
  | .loop init body after =>
    let break_ := fun mem' b => interp fuel mem' (after b)
    runLoop (fun continue_ mem' a => interp fuel mem' (body continue_ break_ a)) fuel mem init
  | .unreach => .stuck
where runLoop {α : Type} (step : (Mem 64 → α → Res AnyVal) → Mem 64 → α → Res AnyVal) : (fuel : Nat) → Mem 64 →  α → Res AnyVal
  | 0, _, _ => .outOfFuel
  | fuel + 1, mem, a => step (runLoop step fuel) mem a

def Module.interp (fuel : Nat) {sig} (mem : Mem 64) (addr : Nat) :
    Module type.Interp LabelVal FnValRes sig → Mem 64 × Nat × fns FnValRes sig
  | .letconst argts args op k => interp fuel mem addr (k (op.interp argts args))
  | .letmemUninit size k =>
    let a := BitVec.ofNat 64 addr
    let bs := List.replicate size.toNat 0
    interp fuel (mem.storeBytes a bs) (addr + size.toNat) (k a)
  | .letmemLiteral bs k =>
    let a := BitVec.ofNat 64 addr
    interp fuel (mem.storeBytes a bs.toList) (addr + bs.size) (k a)
  | .letfn (t_r := t_r) _ f k =>
    interp fuel mem addr
      (k fun mem' args => (Body.interp fuel mem' (f args)).bind (AnyVal.get t_r))
  | .export_ funcs => (mem, addr, funcs)

def callInterpFuel (fuel : Nat) (mod : PModuleTy byteArraySig)
    (bs₁ bs₂ bs₃ : ByteArray) : Res ByteArrayRetTy :=
  let (mem₀, addr₀, funcs) := Module.interp fuel ∅ 0 (mod type.Interp LabelVal FnValRes)
  let addr₁ := BitVec.ofNat 64 addr₀
  let mem₁ := mem₀.storeBytes addr₁ bs₁.toList
  let addr₂ := BitVec.ofNat 64 (addr₀ + bs₁.size)
  let mem₂ := mem₁.storeBytes addr₂ bs₂.toList
  let addr₃ := BitVec.ofNat 64 (addr₀ + bs₁.size + bs₂.size)
  let mem₃ := mem₂.storeBytes addr₃ bs₃.toList
  let args := (addr₁, BitVec.ofNat 64 bs₁.toList.length,
               addr₂, BitVec.ofNat 64 bs₂.toList.length,
               addr₃, BitVec.ofNat 64 bs₃.toList.length, ())
  (funcs.1 mem₃ args).bind fun (mem', val) =>
    match mem'.loadBytes addr₁ bs₁.size, mem'.loadBytes addr₂ bs₂.size,
      mem'.loadBytes addr₃ bs₃.size with
    | some l₁, some l₂, some l₃ => .ok (⟨⟨l₁⟩⟩, ⟨⟨l₂⟩⟩, ⟨⟨l₃⟩⟩, val)
    | _, _, _ => .stuck

def findFuelRel (P : Nat → Bool) (a b : Nat) : Prop :=
  P b = false ∧ a = b + 1

theorem findFuel_acc (P : Nat → Bool) {k} (hk : P k = true) :
    ∀ d, d ≤ k → Acc (findFuelRel P) (k - d) := by
  intro d
  induction d with
  | zero =>
    intro _
    exact .intro _ fun _ ⟨hfalse, _⟩ => by rw [Nat.sub_zero, hk] at hfalse; cases hfalse
  | succ d ih =>
    intro hd
    exact .intro _ fun m ⟨_, hstep⟩ => by
      have : m = k - d := by omega
      subst this
      exact ih (by omega)

def findFuelAux (P : Nat → Bool) (n : Nat) (h : Acc (findFuelRel P) n) :
    {k // P k = true} :=
  h.rec fun n _ ih =>
    match hp : P n with
    | true => ⟨n, hp⟩
    | false => ih (n + 1) ⟨hp, rfl⟩

def findFuel (P : Nat → Bool) (h : ∃ k, P k = true) : {k // P k = true} :=
  findFuelAux P 0 (let ⟨k, hk⟩ := h; Nat.sub_self k ▸ findFuel_acc P hk k (Nat.le_refl k))
