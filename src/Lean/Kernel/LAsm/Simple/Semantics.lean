module

public import Simple.Mem

@[expose] public section

inductive type : Type
| u64 : type
| u32 : type
| bool : type
deriving DecidableEq, Repr

@[reducible]
def type.Interp (t : type) : Type :=
  match t with
  | .u64 => BitVec 64
  | .u32 => BitVec 32
  | .bool => Bool

section var
variable (var : type → Type)
variable (label : List type → Type)
variable (fn : List type → type → Type)

@[reducible]
def vars (l : List type) : Type :=
  match l with
  | .cons t ts => var t × vars ts
  | .nil => Unit

abbrev FnTy := List type × type

def fns (l : List FnTy) : Type :=
  match l with
  | .cons (argts, t_r) ts => fn argts t_r × fns ts
  | .nil => Unit

def FnWp (argts : List type) (t_r : type) : Type :=
  Mem 64 → vars type.Interp argts → (Mem 64 → type.Interp t_r → Prop) → Prop

inductive Op: List type → List type → Type
  | const : BitVec 64 → Op [] [.u64]
  | add : Op [.u64, .u64] [.u64]
  | sub : Op [.u64, .u64] [.u64]
  | div : Op [.u64, .u64] [.u64]
  | mul : Op [.u64, .u64] [.u64]
  | ceqw : Op [.u32, .u32] [.bool]
  | ceql : Op [.u64, .u64] [.bool]
  | cnew : Op [.u32, .u32] [.bool]
  | cnel : Op [.u64, .u64] [.bool]
  | shl : Op [.u64, .u64] [.u64]

inductive MemOp: List type → List type → Type
  | load : MemOp [.u64] [.u64]
  | store : MemOp [.u64, .u64] []

section body
variable (t : type)
inductive Body : Type
  | ret : var t → Body
  | call : ∀ {l_d t'}, fn l_d t' → vars var l_d → (var t' → Body) → Body
  | letin : ∀ {t' : List type} (l : List type), vars var l → Op l t' → (vars var t' → Body) → Body
  | memop : ∀ {t' : List type} (l : List type), vars var l → MemOp l t' → (vars var t' → Body) → Body
  | ite : var .bool → Body → Body → Body
  | goto : ∀ {t'}, vars var t' → label t' → Body -- break/continue
  | loop : ∀ {t_c t_b : List type},
    vars var t_c
    → (label t_c → label t_b → vars var t_c → Body) -- support mutual goto blocks?
    → (vars var t_b → Body)
    → Body
  | unreach : Body -- undefined behavior if executed
end body

section mod
variable (sig : List FnTy)
inductive Module : Type
  | letconst : ∀ {t'} (argts : List type), vars var argts → Op argts t' → (vars var t' → Module) → Module
  | letmemUninit (size : var .u64) : (var .u64 → Module) → Module
  | letmemLiteral : ByteArray → (var .u64 → Module) → Module
  | letfn : ∀ {t_r} (argts : List type), (vars var argts → Body var label fn t_r) → (fn argts t_r → Module) → Module
  | export_ : fns fn sig → Module
end mod

def Op.Wp {ts : List type} : (argts : List type) → (op : Op argts ts) → (args : vars type.Interp argts) → (Q : vars type.Interp ts → Prop) → Prop
  | _, .const c, (), Q => Q (c, ())
  | _, .add, (a, b, ()), Q => Q ((a+b), ())
  | _, .sub, (a, b, ()), Q => ∀ r, (a.toNat >= b.toNat → r = a - b) → Q ((a - b), ())
  | _, .mul, (a, b, ()), Q => Q ((a * b), ())
  | _, .div, (a, b, ()), Q => ∀ r, (b ≠ 0 → r = a / b) → Q (r, ())
  | _, .ceqw, (a, b, ()), Q => Q ((if a = b then true else false), ())
  | _, .ceql, (a, b, ()), Q => Q ((if a = b then true else false), ())
  | _, .cnew, (a, b, ()), Q => Q ((if a = b then false else true), ())
  | _, .cnel, (a, b, ()), Q => Q ((if a = b then false else true), ())
  | _, .shl, (a, b, ()), Q => ∀ r, (b.toNat < 64 → r = a <<< b) → Q (r, ())


def MemOp.Wp {ts : List type} : (Mem 64) → (argts : List type) → (op : MemOp argts ts) → (args : vars type.Interp argts) → (Q : Mem 64 → vars type.Interp ts → Prop) → Prop
| m, _, .store, (a, v, ()), Q => (m.loadInt a 8).isSome ∧ Q (m.storeInt a 8 v.toInt) ()
| m, _, .load, (a, ()), Q => ∃ x, m.loadInt a 8 = .some x ∧ Q m (x, ())

abbrev Pre : List type → Type := fun t => vars type.Interp t → Prop

inductive Body.Wp {t : type} : Mem 64 → (b : Body type.Interp Pre FnWp t) → (Q : Mem 64 → type.Interp t → Prop) → Prop
  | ret {mem} {Q v} : (Q mem v) → Wp mem (.ret v) Q
  | call {mem} {f x k Q Q'} :
    f mem x Q' →
    (∀ mem' r, Q' mem' r → Wp mem' (k r) Q) →
    Wp mem (.call f x k) Q
  | letin {mem} {t' k Q} {Q' : Mem 64 → vars type.Interp t' → Prop} {argts args op}:
    (op.Wp argts args (Q' mem)) →
    (∀ x, Q' mem x → Wp mem (k x) Q) →
    Wp mem (.letin argts args op k) Q
  | memop {t' k Q} {Q' : Mem 64 → vars type.Interp t' → Prop} {argts args op}:
    (op.Wp mem argts args Q') →
    (∀ mem' x, Q' mem' x → Wp mem' (k x) Q) →
    Wp mem (.memop argts args op k) Q
  | ifnz {c Q} {e_t e_f} :
    (c = true → Wp mem e_t Q) →
    (c = false →  Wp mem e_f Q) →
    Wp mem (.ite c e_t e_f) Q
  | goto {l Q} {arg} :
    l arg →
    Wp mem (.goto arg l) Q
  | loop {Q} {t_b t_c : List type} {arg body after} (P_c : Pre t_c) (P_b : Pre t_b) :
    Wp mem ( body P_c P_b arg) Q →
    (∀ arg_c, P_c arg_c → Wp mem (@Body.loop type.Interp Pre FnWp t t_c t_b arg_c body after) Q) →
    (∀ arg_b, P_b arg_b → Wp mem (after arg_b) Q) →
    Wp mem (@Body.loop type.Interp Pre FnWp t t_c t_b arg body after) Q

def Module.Wp (mem: Mem 64) {sig : List FnTy} (mod : Module type.Interp Pre FnWp sig) (Q: Mem 64 → fns FnWp sig → Prop): Prop :=
  match mod with
  | @letconst type.Interp Pre FnWp sig t' argts args op k  =>
    ∃ (Q' : Mem 64 → vars type.Interp t' → Prop),
    op.Wp argts args (Q' mem) ∧
    (∀ x, (Q' mem x) → Wp mem (k x) Q)
  | @letmemUninit type.Interp Pre FnWp sig size k =>
    ∀ (a : BitVec 64) (b : ByteArray),
      b.toList.length = size →
      let mb := b.toList.At a
      mem.inter mb = ∅ → Wp (mem.union mb) (k a) Q
  | @letmemLiteral _ _ _ sig b k =>
    ∀ (a : BitVec 64),
      let mb := b.toList.At a
      mem.inter mb = ∅ → Wp (mem.union mb) (k a) Q
  | @letfn type.Interp Pre FnWp sig t_r argts f k =>
    ∃ (F : FnWp argts t_r),
    (∀ (mem' : Mem 64) (Q' : Mem 64 → t_r.Interp → Prop) args,
        F mem' args Q' → Body.Wp mem' (f args) Q') ∧
    Wp mem (k F) Q
  | export_ funcs => Q mem funcs

abbrev PBodyTy (t : type) := ∀ var label fn, Body var label fn t
abbrev PModuleTy (sig : List FnTy) := ∀ var label fn, Module var label fn sig

abbrev byteArraySig : List FnTy := [⟨[.u64, .u64, .u64, .u64, .u64, .u64], .u64⟩]
abbrev ByteArrayRetTy : Type := ByteArray × ByteArray × ByteArray × BitVec 64

abbrev Mem.AdjoinAt (mem : Mem 64) (a : BitVec 64) (b : ByteArray) (Q: Mem 64 → Prop) :=
  let mb := b.toList.At a
  mem.inter mb = ∅ → Q (mem.union mb)

abbrev Mem.AllocInit (mem : Mem 64) (b: ByteArray) (Q: BitVec 64 → Mem 64 → Prop) :=
  ∀ a, mem.AdjoinAt a b (Q a)

def CallWp (mod : PModuleTy byteArraySig)
  (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArray × ByteArray × ByteArray × BitVec 64 → Prop)
: Prop
  :=
    (mod _ _ _).Wp ∅ (fun mem f =>
      mem.AllocInit bs₁ (fun addr₁ mem => mem.AllocInit bs₂ (fun addr₂ mem => mem.AllocInit bs₃ (fun addr₃ mem =>
    (f.1) mem (addr₁, BitVec.ofNat 64 (bs₁.toList.length), addr₂, BitVec.ofNat 64 (bs₂.toList.length), addr₃, BitVec.ofNat 64 (bs₃.toList.length), ())
      (fun mem' val =>
    ∃ (bs₁' bs₂' bs₃' : ByteArray),
      (∃ R, mem' =⋆ ( Eq (bs₁'.toList.At addr₁) ⋆ Eq (bs₂'.toList.At addr₂) ⋆ Eq (bs₃'.toList.At addr₃) ⋆ R))
      ∧ Q (bs₁', bs₂', bs₃', val)
  )))))


abbrev FnVal (argts : List type) (t_r : type) : Type := Mem 64 → vars type.Interp argts → Mem 64 × t_r.Interp

-- def ModuleInterpTy bs₁ bs₂ bs₃ (Q : ByteArrayRetTy → Prop) := (mem : Mem 64) → (mod : PModuleTy byteArraySig) → (specs : fns FnWp byteArraySig) → (wp : Module.Wp mem (mod type.Interp Pre FnWp) specs)
--   → CallWp mem mod specs wp bs₁ bs₂ bs₃ Q → fns FnVal byteArraySig

def CallInterpTy := (mem : Mem 64) → (mod : PModuleTy byteArraySig) → (specs : fns FnWp byteArraySig) → (wp : Module.Wp mem (mod type.Interp Pre FnWp) (fun _ _ => True)) → (bs₁ bs₂ bs₃ : ByteArray)
  → (∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)) → ByteArrayRetTy

def CallInterpSound (interp : CallInterpTy): Prop :=
  ∀ (Q: ByteArrayRetTy → Prop) (mem : Mem 64) (mod : PModuleTy byteArraySig) (specs : fns FnWp byteArraySig)
  (wp : Module.Wp mem (mod type.Interp Pre FnWp) (fun _ _ => True))
  (bs₁ bs₂ bs₃ : ByteArray)
  (h : ∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)),
  Q (interp mem mod specs wp bs₁ bs₂ bs₃ h)

theorem module_call_deterministic (mem : Mem 64)
  (mod : PModuleTy byteArraySig) (specs : fns FnWp byteArraySig)
  (bs₁ bs₂ bs₃ : ByteArray) (wp : (mod type.Interp Pre FnWp).Wp mem (fun _ _ => True))
  (callWp : (∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)))
  (interp₁ interp₂: CallInterpTy)
  (h₁: CallInterpSound interp₁) (h₂: CallInterpSound interp₂)
  : interp₁ mem mod specs wp bs₁ bs₂ bs₃ callWp = interp₂ mem mod specs wp bs₁ bs₂ bs₃ callWp
  := by
    rcases callWp with ⟨ y, callWp ⟩
    rw [← h₁ (Eq y) mem mod specs wp bs₁ bs₂ bs₃ (Exists.intro y callWp)]
    rw [← h₂ (Eq y) mem mod specs wp bs₁ bs₂ bs₃ (Exists.intro y callWp)]
end var
