module

public import Simple.Semantics

@[expose] public section

inductive Res (α : Type) : Type
  | ok (v : α)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

def Res.bind {α β : Type} (x : Res α) (f : α → Res β) : Res β :=
  match x with
  | .ok v => f v
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel

theorem Res.bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {r : β}
    (h : x.bind f = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | ok v => exact ⟨v, rfl, h⟩
  | stuck => cases h
  | outOfFuel => cases h


abbrev AnyVal := (t : type) × t.Interp

def AnyVal.get (t : type) (x : AnyVal) : Res t.Interp :=
  if h : x.1 = t then .ok (h ▸ x.2) else .stuck

theorem AnyVal.get_mk (t : type) (v : t.Interp) : AnyVal.get t ⟨t, v⟩ = .ok v :=
  dite_eq_left rfl


def Op.interp {t : type} : (argts : List type) → Op argts t → vars type.Interp argts → type.Interp t
  | _, .const c, () => c
  | _, .add, (a, b, ()) => a + b
  | _, .ceq, (a, b, ()) => if a = b then 1 else 0
  | _, .shl, (a, b, ()) => a <<< b

abbrev LabelVal (ts : List type) : Type := vars type.Interp ts → Res AnyVal
abbrev FnVal (argts : List type) (t_r : type) : Type := vars type.Interp argts → Res t_r.Interp

def Body.interp (fuel : Nat) {t : type} : Body type.Interp LabelVal FnVal t → Res AnyVal
  | .ret v => .ok ⟨t, v⟩
  | .call f x k => (f x).bind fun r => interp fuel (k r)
  | .letin argts args op k => interp fuel (k (op.interp argts args))
  | .ifnz c e_t e_f => if c = 0 then interp fuel e_f else interp fuel e_t
  | .goto arg l => l arg
  | .loop init body after =>
    let break_ := fun b => interp fuel (after b)
    runLoop (fun continue_ a => interp fuel (body continue_ break_ a)) fuel init
  | .unreach => .stuck
where runLoop {α : Type} (step : (α → Res AnyVal) → α → Res AnyVal) : (fuel : Nat) → α → Res AnyVal
  | 0, _ => .outOfFuel
  | fuel + 1, a => step (runLoop step fuel) a

def Module.interp (fuel : Nat) {sig : List FnTy} : Module type.Interp LabelVal FnVal sig → fns FnVal sig
  | .letconst argts args op k => interp fuel (k (op.interp argts args))
  | .letfn (t_r := t_r) _ f k =>
    interp fuel (k fun args => (Body.interp fuel (f args)).bind (AnyVal.get t_r))
  | .export_ funcs => funcs
