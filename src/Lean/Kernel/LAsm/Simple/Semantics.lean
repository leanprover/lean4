module

public import Simple.Mem

@[expose] public section

inductive type : Type
| word : type
deriving DecidableEq, Repr

@[reducible]
def type.Interp (t : type) : Type :=
  match t with
  | .word => BitVec 64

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

inductive Op: List type → type → Type
  | const : BitVec 64 → Op [] .word
  | add : Op [.word, .word] .word
  | ceq : Op [.word, .word] .word
  | shl : Op [.word, .word] .word

inductive MemOp: List type → List type → Type
  | load : MemOp [.word] [.word]
  | store : MemOp [.word, .word] []

section body
variable (t : type)
inductive Body : Type
  | ret : var t → Body
  | call : ∀ {l_d t'}, fn l_d t' → vars var l_d → (var t' → Body) → Body
  | letin : ∀ {t'} (l : List type), vars var l → Op l t' → (var t' → Body) → Body
  | memop : ∀ {t'} (l : List type), vars var l → MemOp l t' → (vars var t' → Body) → Body
  | ifnz : var .word → Body → Body → Body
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
  | letconst : ∀ {t'} (argts : List type), vars var argts → Op argts t' → (var t' → Module) → Module
  | letmemUninit (size : var .word) : (var .word → Module) → Module
  | letmemLiteral : ByteArray → (var .word → Module) → Module
  | letfn : ∀ {t_r} (argts : List type), (vars var argts → Body var label fn t_r) → (fn argts t_r → Module) → Module
  | export_ : fns fn sig → Module
end mod

def Op.Wp {t : type} : (argts : List type) → (op : Op argts t) → (args : vars type.Interp argts) → (Q : type.Interp t → Prop) → Prop
  | _, .const c, (), Q => Q c
  | _, .add, (a, b, ()), Q => Q (a+b)
  | _, .ceq, (a, b, ()), Q => Q (if a = b then 1 else 0)
  | _, .shl, (a, b, ()), Q => ∀ r, (b.toNat < 64 → r = a <<< b) → Q r


def MemOp.Wp {ts : List type} : (Mem 64) → (argts : List type) → (op : MemOp argts ts) → (args : vars type.Interp argts) → (Q : Mem 64 → vars type.Interp ts → Prop) → Prop
| m, _, .store, (a, v, ()), Q => (m.loadInt a 8).isSome ∧ Q (m.storeInt a 8 v.toInt) ()
| m, _, .load, (a, ()), Q => ∃ x, m.loadInt a 8 = .some x ∧ Q m (x, ())

abbrev Pre : List type → Type := fun t => vars type.Interp t → Prop

inductive Body.Wp {t : type} : Mem 64 → (b : Body type.Interp Pre FnWp t) → (Q : Mem 64 → type.Interp t → Prop) → Prop
  | ret {mem} {Q v} : (Q mem v) → Wp mem (.ret v) Q
  | call {mem} {f x k Q Q'} :
    f mem x Q' →
    (∀ r, Q' mem r → Wp mem (k r) Q) →
    Wp mem (.call f x k) Q
  | letin {mem} {t' k Q} {Q' : Mem 64 → type.Interp t' → Prop} {argts args op}:
    (op.Wp argts args (Q' mem)) →
    (∀ x, Q' mem x → Wp mem (k x) Q) →
    Wp mem (.letin argts args op k) Q
  | memop {t' k Q} {Q' : Mem 64 → vars type.Interp t' → Prop} {argts args op}:
    (op.Wp mem argts args Q') →
    (∀ x, Q' mem x → Wp mem (k x) Q) →
    Wp mem (.memop argts args op k) Q
  | ifnz {c Q} {e_t e_f} :
    (c ≠ 0 → Wp mem e_t Q) →
    (c = 0 →  Wp mem e_f Q) →
    Wp mem (.ifnz c e_t e_f) Q
  | goto {l Q} {arg} :
    l arg →
    Wp mem (.goto arg l) Q
  | loop {Q} {t_b t_c : List type} {arg body after} (P_c : Pre t_c) (P_b : Pre t_b) :
    Wp mem ( body P_c P_b arg) Q →
    (∀ arg_c, P_c arg_c → Wp mem (@Body.loop type.Interp Pre FnWp t t_c t_b arg_c body after) Q) →
    (∀ arg_b, P_b arg_b → Wp mem (after arg_b) Q) →
    Wp mem (@Body.loop type.Interp Pre FnWp t t_c t_b arg body after) Q

inductive Forall₂ (R : ∀ (F : FnTy), FnWp F.1 F.2 → FnWp F.1 F.2 → Prop) : ∀ sig, fns FnWp sig → fns FnWp sig → Prop
  | nil : Forall₂ R [] .unit .unit
  | cons {t : FnTy} {ts : List FnTy} {a b : FnWp t.1 t.2} {l_a l_b : fns FnWp ts} :
    R t a b → Forall₂ R ts l_a l_b → Forall₂ R (t::ts) (a, l_a) (b, l_b)

def Module.Wp (mem: Mem 64) {sig : List FnTy} (mod : Module type.Interp Pre FnWp sig) (specs : fns FnWp sig) (Q: Mem 64 → Prop): Prop :=
  match mod with
  | @letconst type.Interp Pre FnWp sig t' argts args op k  =>
    ∃ (Q' : Mem 64 → t'.Interp → Prop),
    op.Wp argts args (Q' mem) ∧
    (∀ x, (Q' mem x) → Wp mem (k x) specs Q)
  | @letmemUninit type.Interp Pre FnWp sig size k =>
    ∀ (a : BitVec 64) (b : ByteArray),
      b.toList.length = size →
      let mb := b.toList.At a
      mem.inter mb = ∅ → Wp (mem.union mb) (k a) specs Q
  | @letmemLiteral _ _ _ sig b k =>
    ∀ (a : BitVec 64),
      let mb := b.toList.At a
      mem.inter mb = ∅ → Wp (mem.union mb) (k a) specs Q
  | @letfn type.Interp Pre FnWp sig t_r argts f k =>
    ∃ (F : FnWp argts t_r),
    (∀ (mem' : Mem 64) (Q' : Mem 64 → t_r.Interp → Prop) args,
        F mem' args Q' → Body.Wp mem' (f args) Q') ∧
    Wp mem (k F) specs Q
  | export_ funcs => Q mem ∧
    Forall₂ (fun _ spec f => ∀ (mem' : Mem 64) args Q', -- mem'.inter mem = mem →
       spec mem' args Q' → f mem' args Q') sig specs funcs

abbrev PBodyTy (t : type) := ∀ var label fn, Body var label fn t
abbrev PModuleTy (sig : List FnTy) := ∀ var label fn, Module var label fn sig

abbrev byteArraySig : List FnTy := [⟨[.word, .word, .word, .word, .word, .word], .word⟩]
abbrev ByteArrayRetTy : Type := ByteArray × ByteArray × ByteArray × BitVec 64

abbrev Mem.AdjoinAt (mem : Mem 64) (a : BitVec 64) (b : ByteArray) (Q: Mem 64 → Prop) :=
  let mb := b.toList.At a
  mem.inter mb = ∅ → Q (mem.union mb)

abbrev Mem.AdjoinMemByteArray (mem : Mem 64) (b: ByteArray) (Q: BitVec 64 → Mem 64 → Prop) :=
  ∀ a, mem.AdjoinAt a b (Q a)

def CallWp (mod : PModuleTy byteArraySig) (specs : fns FnWp byteArraySig)
  (bs₁ bs₂ bs₃ : ByteArray) (Q : ByteArray × ByteArray × ByteArray × BitVec 64 → Prop)
: Prop
  :=
    (mod _ _ _).Wp ∅ specs (fun mem =>
      mem.AdjoinMemByteArray bs₁ (fun addr₁ mem => mem.AdjoinMemByteArray bs₂ (fun addr₂ mem => mem.AdjoinMemByteArray bs₃ (fun addr₃ mem =>
    (specs.1) mem (addr₁, BitVec.ofNat 64 (bs₁.toList.length), addr₂, BitVec.ofNat 64 (bs₂.toList.length), addr₃, BitVec.ofNat 64 (bs₃.toList.length), ()) (fun mem' val =>
    ∃ (bs₁' bs₂' bs₃' : ByteArray) (addr₁' addr₂' addr₃' : BitVec 64),
      (∃ R, mem' =⋆ ( Eq (bs₁'.toList.At addr₁') ⋆ Eq (bs₂'.toList.At addr₂') ⋆ Eq (bs₃'.toList.At addr₃') ⋆ R))
      ∧ Q (bs₁', bs₂', bs₃', val)
  )))))

abbrev FnVal (argts : List type) (t_r : type) : Type := vars type.Interp argts → t_r.Interp

-- def ModuleInterpTy bs₁ bs₂ bs₃ Q := (mem : Mem 64) → (mod : PModuleTy byteArraySig) → (specs : fns FnWp byteArraySig) → (wp : Module.Wp mem (mod type.Interp Pre FnWp) specs)
--   → CallWp mem mod specs wp bs₁ bs₂ bs₃ Q → fns FnVal byteArraySig

-- def CallInterpTy := (mem : Mem 64) → (mod : PModuleTy byteArraySig) → (specs : fns FnWp byteArraySig) → (wp : Module.Wp mem (mod type.Interp Pre FnWp) specs) → (bs₁ bs₂ bs₃ : ByteArray)
--   → (∃ y, CallWp mem mod specs wp bs₁ bs₂ bs₃ (Eq y)) → ByteArrayRetTy

-- theorem module_call_deterministic (mem : Mem 64)
--   (mod : PModuleTy byteArraySig) (specs : fns FnWp byteArraySig)
--   (bs₁ bs₂ bs₃ : ByteArray) (wp : (mod type.Interp Pre FnWp).Wp mem specs)
--   (callWp : (∃ y, CallWp mem mod specs wp bs₁ bs₂ bs₃ (Eq y)))
--   (interp₁ interp₂: CallInterpTy)
--   (Q : ByteArray → ByteArray → ByteArray → BitVec 64 → Prop)
--   : interp₁ mem mod specs wp bs₁ bs₂ bs₃ callWp = interp₂ mem mod specs wp bs₁ bs₂ bs₃ callWp
--   := by
--     induction h: (mod type.Interp Pre FnWp) with
--     | export_ funcs =>
--       unfold Module.Wp at wp; simp [h] at wp; rcases wp
--       rename_i spec fn fn_spec _ _ _
--       simp at *

--       sorry
--     | _ => sorry

-- end var
