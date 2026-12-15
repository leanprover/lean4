module

public import Simple.Semantics
public import Simple.SyntaxRelations

@[expose] public section

inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

def Res.bind {α β : Type} (x : Res α) (mem: Mem 64) (f : Mem 64 → α → Res β) : Res β :=
  match x with
  | .ok v => f mem v
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel

theorem Res.bind_eq_ok {α β : Type} {x : Res α} {f : Mem 64 → α → Res β} {r : β}
    (h : x.bind mem f = .ok r) : ∃ v, x = .ok v ∧ f mem v = .ok r := by
  cases x with
  | ok v => exact ⟨v, rfl, h⟩
  | stuck => cases h
  | outOfFuel => cases h

abbrev AnyVal := Mem 64 × (t : type) × t.Interp

def AnyVal.get (t : type) (x : Res AnyVal) : Mem 64 × Res t.Interp :=
    match x with
  | .ok x =>  if h : x.2.1 = t then ⟨ x.1, .ok (h ▸ x.2.2)⟩ else ⟨ x.1, .stuck ⟩
  | .stuck => ⟨∅, .stuck⟩
  | .outOfFuel => ⟨∅, .outOfFuel⟩

theorem AnyVal.get_mk (mem: Mem 64) (t : type) (v : t.Interp) : AnyVal.get t (.ok ⟨mem, t, v⟩) = ⟨ mem, .ok v ⟩ := by simp [AnyVal.get]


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

abbrev FnValRes (argts : List type) (t_r : type) : Type := Mem 64 → vars type.Interp argts → Mem 64 × Res t_r.Interp
abbrev LabelVal (ts : List type) : Type := Mem 64 → vars type.Interp ts → Res AnyVal

def Body.interp (fuel : Nat) {t : type} (mem : Mem 64) : Body type.Interp LabelVal FnValRes t → Res AnyVal
  | .ret v => .ok ⟨mem, t, v⟩
  | .call f x k =>
    let r := (f mem x)
    r.2.bind (r.1) fun mem' x => (interp fuel mem' (k x))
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

def Module.interp (fuel : Nat) {sig : List FnTy} (mem : Mem 64) (addr : Nat) : Module type.Interp LabelVal FnValRes sig → fns FnValRes sig
  | .letconst argts args op k => interp fuel mem addr (k (op.interp argts args))
  | .letmemUninit size k =>
    let addr' := addr + size
    let bs : List UInt8 := List.range size.toNat |>.map (fun _ => 0)
    interp fuel (mem.storeBytes addr bs) addr'.toNat (k (addr + size))
  | .letmemLiteral bs k =>
    let size : Nat := addr + bs.toList.length
    interp fuel (mem.storeBytes addr bs.toList) (addr + size) (k (addr + size))
  | .letfn (t_r := t_r) _ f k =>
    interp fuel mem addr (k fun mem' args => AnyVal.get t_r (Body.interp fuel mem' (f args)))
  | .export_ funcs => funcs

theorem wp_impl_exists_fuel (mem: Mem 64) {t : type} {Q : Mem 64 → t.Interp → Prop}
    {b : PBodyTy t} (hw : ∃ (mem' : Mem 64) (y : t.Interp), Body.Wp mem (b type.Interp Pre FnWp) (fun mem' x => mem = mem' ∧ x = y)) :
    ∃ fuel mem' y, (b type.Interp LabelVal FnValRes).interp fuel mem = .ok ⟨mem', y⟩ := by
    sorry

-- def findFuel (P : Nat → Bool) (h : ∃ n, P n = true) : {n : Nat // P n = true} :=
--   by exact Classical.indefiniteDescription (fun x => P x = true) h
