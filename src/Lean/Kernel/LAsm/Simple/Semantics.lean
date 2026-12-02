module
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
  vars type.Interp argts → (type.Interp t_r → Prop) → Prop

inductive Op: List type → type → Type
  | const: BitVec 64 → Op [] .word
  | add: Op [.word, .word] .word
  | ceq: Op [.word, .word] .word
  | shl: Op [.word, .word] .word

section body
variable (t : type)
inductive Body : Type
  | ret : var t → Body
  | call : ∀ {l_d t'}, fn l_d t' → vars var l_d → (var t' → Body) → Body
  | letin : ∀ {t'} (l : List type), vars var l → Op l t' → (var t' → Body) → Body
  | ifnz : var .word → Body → Body → Body
  | goto : ∀ {t'}, vars var t' → label t' → Body -- break/continue
  | loop : ∀ {t_c t_b : List type},
    vars var t_c
    → (label t_c → label t_b → vars var t_c → Body) -- support mutual goto blocks?
    → (vars var t_b → Body)
    → Body
  | unreach -- undefined behavior if executed
  -- load/store?
end body

section mod
variable (sig : List FnTy)
inductive Module : Type
  | letconst : ∀ {t'} (argts : List type), vars var argts → Op argts t' → (var t' → Module) → Module
  | letfn : ∀ {t_r} (argts : List type), (vars var argts → Body var label fn t_r) → (fn argts t_r → Module) → Module
  | export_ : fns fn sig → Module
end mod

def Op.Wp {t : type} : (argts : List type) → (op : Op argts t) → (args : vars type.Interp argts) → (Q : type.Interp t → Prop) → Prop
  | _, .const c, (), Q => Q c
  | _, .add, (a, b, ()), Q => Q (a+b)
  | _, .ceq, (a, b, ()), Q => Q (if a = b then 1 else 0)
  | _, .shl, (a, b, ()), Q => ∀ r, (b.toNat < 64 → r = a <<< b) → Q r

abbrev Pre : List type → Type := fun t => vars type.Interp t → Prop

inductive Body.Wp {t : type} : (b : Body type.Interp Pre FnWp t) →  (Q : type.Interp t → Prop) → Prop
  | ret {Q v} : Q v → Wp (.ret v) Q
  | call {f x k Q Q'} :
    f x Q' →
    (∀ r, Q' r → Wp (k r) Q) →
    Wp (.call f x k) Q
  | letin {t' k Q} {Q' : type.Interp t' → Prop} {argts args op}:
    ((op.Wp argts args Q')) →
    (∀ x, Q' x → Wp (k x) Q) →
    Wp (.letin argts args op k) Q
  | ifnz {c Q} {e_t e_f} :
    (c ≠ 0 → Wp e_t Q) →
    (c = 0 →  Wp e_f Q) →
    Wp (.ifnz c e_t e_f) Q
  | goto {l Q} {arg} :
    l arg →
    Wp (.goto arg l) Q
  | loop {Q} {t_b t_c : List type} {arg body after} (P_c : Pre t_c) (P_b : Pre t_b) :
    Wp ( body P_c P_b arg) Q →
    (∀ arg_c, P_c arg_c → Wp (@Body.loop type.Interp Pre FnWp t t_c t_b arg_c body after) Q) →
    (∀ arg_b, P_b arg_b → Wp (after arg_b) Q) →
    Wp (@Body.loop type.Interp Pre FnWp t t_c t_b arg body after) Q

inductive Forall₂ (R : ∀ (F : FnTy), FnWp F.1 F.2 → FnWp F.1 F.2 → Prop) : ∀ sig, fns FnWp sig → fns FnWp sig → Prop
  | nil : Forall₂ R [] .unit .unit
  | cons {t : FnTy} {ts : List FnTy} {a b : FnWp t.1 t.2} {l_a l_b : fns FnWp ts} :
    R t a b → Forall₂ R ts l_a l_b → Forall₂ R (t::ts) (a, l_a) (b, l_b)

def Module.Wp {sig : List FnTy} (m : Module type.Interp Pre FnWp sig) (specs : fns FnWp sig) : Prop :=
  match m with
  | @letconst type.Interp Pre FnWp sig t' argts args op k =>
    ∃ (Q' : t'.Interp → Prop),
    op.Wp argts args Q' ∧
    (∀ x, (Q' x) → Wp (k x) specs)
  | @letfn type.Interp Pre FnWp sig t_r argts f k =>
    ∃ (F : FnWp argts t_r),
    (∀ args (Q : t_r.Interp → Prop), F args Q → Body.Wp (f args) Q)  ∧
    Wp (k F) specs
  | export_ funcs =>
    Forall₂ (fun _ spec f => ∀ args Q, spec args Q → f args Q) sig specs funcs

end var
