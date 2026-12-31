/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Deferred
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Unavailable
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs

/-! Enter an exception continuation with the payload directly in its argument slot. -/

namespace Lean.Kernel.VM.Core.ExceptBind
open Lean Derive Refinement
open Soundness (slots_closed run_ok)

variable {env : Decls} {p : Program} {Γ : List Slot} {us : List Level}
  {ε α β a dom b : Expr} {n : Name} {bi : BinderInfo} {ty item : ScalarType}
  {err : Option ScalarType} {x y z : Code}

def entry : Pattern :=
  .app (.app (.app (.app (.app (.const ``Except.bind 3) (.hole 0)) (.hole 1)) (.hole 2))
    (.hole 3)) (.hole 4)

-- The error payload is the last local. It can stand in for both erased
-- type arguments, as checked by the third reduction below.
def failure : Expr :=
  .app (.app (.app (.const ``Except.error [.zero,.zero]) (.bvar 0)) (.bvar 0)) (.bvar 0)

abbrev check (env : Decls) :=
  let run := Derive.run (context env).env (context env).limit
  run [⟨.call 3 [],``Except.ok,[.hole 5]⟩] entry = some (.call 4 [.hole 5]) ∧
  run [⟨.call 3 [],``Except.error,[.hole 5]⟩] entry = some (.ctor ``Except.error [.hole 5]) ∧
  run [] (.app (.app (.app (.const ``Except.error 2) (.hole 5)) (.hole 5)) (.hole 5)) =
    some (.ctor ``Except.error [.hole 5])

abbrev Test (env : Decls) := Thunk (Decidable (check env))

def errorTy : Option ScalarType → ScalarType
  | none => .bottom
  | some t => .record ``Except.error 0 (.cons t .nil)

def input (item : ScalarType) (err : Option ScalarType) :=
  ScalarType.choice (errorTy err) (.record ``Except.ok 1 (.cons item .nil))

def layout : (src : ScalarType) →
    Option {u : ScalarType × Option ScalarType // Widen src (input u.1 u.2)}
  | .record ``Except.ok 1 (.cons a .nil) =>
    some ⟨(a,none),fun _ _ _ h => .inr h⟩
  | .choice (.record ``Except.error 0 (.cons e .nil)) (.record ``Except.ok 1 (.cons a .nil)) =>
    some ⟨(a,some e),Widen.refl⟩
  | .choice (.record ``Except.ok 1 (.cons a .nil)) (.record ``Except.error 0 (.cons e .nil)) =>
    some ⟨(a,some e),fun _ _ _ h => Or.symm h⟩
  | _ => none

abbrev bind (us : List Level) (ε α β a : Expr) (n : Name) (dom b : Expr) (bi : BinderInfo) :=
  Expr.app (.app (.app (.app (.app (.const ``Except.bind us) ε) α) β) a) (.lam n dom b bi)

theorem propagate {ρ : Locals} {t : Spec.Term}
    (ok : check env) (size : us.length = 3) (ct : Soundness.Closed t)
    (ret : Returns (context env) (ρ.read a) [] (.ctor ``Except.error [t])) :
    Returns (context env) (ρ.read (bind us ε α β a n dom b bi)) [] (.ctor ``Except.error [t]) := by
  have closed := slots_closed (ρ.read_closed ε) (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed a)
    (ρ.read_closed (.lam n dom b bi)) ct (show Soundness.Closed .stuck from fun _ _ => rfl)
  simp only [Locals.read,Spec.read,size]
  obtain ⟨k,done⟩ := run_ok (ctx := (context env).model) closed (by
    intro key found; cases found with | head => exact ⟨_,ret.eventually,fun _ => rfl⟩ | tail _ h => cases h)
    ok.2.1 (v := .ctor ``Except.error [t]) ⟨0,fun _ _ => rfl⟩
  exact ⟨k,done k (Nat.le_refl k)⟩

theorem stop (ok : check env) (size : us.length = 3)
    (read : NatCode (contextAt env p) p Γ x a (.record ``Except.error 0 (.cons ty .nil))) :
    NatCode (contextAt env p) p Γ x
      (bind us ε α β a n dom b bi)
      (.record ``Except.error 0 (.cons ty .nil)) := by
  constructor
  intro vs ρ limit inputs d s valid live
  obtain ⟨h,hs⟩ := read.sound limit inputs d s valid live
  refine ⟨?_,hs⟩
  rcases h with ⟨⟨vs'⟩,eq,_,ret,fields⟩ | why
  · cases fields with | @cons _ _ _ t _ _ ct hv tail =>
    cases tail
    refine .inl ⟨_,eq,_,?_,.cons ct hv .nil⟩
    exact propagate ok size ct ret
  · exact .inr why

theorem sound (view : HasFields p) (ok : check env) (size : us.length = 3)
    (read : NatCode (contextAt env p) p Γ x a (input item err))
    (pass : NatCode (contextAt env p) p (.value item :: Γ) y b ty)
    (fail : ∀ t, err = some t → NatCode (contextAt env p) p (.value t :: Γ) z failure ty) :
    NatCode (contextAt env p) p Γ (.cases ``Except x #[``Except.error,``Except.ok] #[z,y])
      (bind us ε α β a n dom b bi) ty := by
  constructor
  intro vs ρ limit inputs d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine dispatchWith (out := .data ty) view read limit inputs ?_ s valid
    intro v u h live
    have closed := fun {t} (ct : Soundness.Closed t) =>
      slots_closed (ρ.read_closed ε) (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed a)
        (ρ.read_closed (.lam n dom b bi)) ct (show Soundness.Closed .stuck from fun _ _ => rfl)
    rcases h with bad | good
    · cases err with
      | none => exact .inr bad
      | some e =>
        rcases bad with ⟨⟨vs'⟩,eq,_,ret,fields⟩ | why
        · cases fields with | @cons _ _ _ t _ _ ct hv tail =>
          cases tail
          refine .inl ⟨⟨``Except.error,0,.nil⟩,_,.direct eq,rfl,?_⟩
          rw [Array.append_singleton]
          refine History.observe (c := contextAt env p) ?_
            ((fail e rfl).sound limit (inputs.pushTerm ct (hv u)) d u live)
          intro w hw
          obtain ⟨i,hi⟩ := hw.eventually
          obtain ⟨j,hj⟩ := run_ok (ctx := (contextAt env p).model) (closed ct)
            (by intro a h; cases h) ok.2.2 (v := .ctor ``Except.error [t]) ⟨0,fun _ _ => rfl⟩
          have same := hi (max i j) (Nat.le_max_left _ _)
          have value := hj (max i j) (Nat.le_max_right _ _)
          have eq : Spec.Value.ctor ``Except.error [t] = w := Option.some.inj (value.symm.trans same)
          subst w
          exact propagate ok size ct ret
        · exact .inr why
    · rcases good with ⟨⟨vs'⟩,eq,_,ret,fields⟩ | why
      · cases fields with | cons ct hv tail =>
        cases tail
        refine .inl ⟨⟨``Except.ok,1,.nil⟩,_,.direct eq,rfl,?_⟩
        rw [Array.append_singleton]
        refine History.observe (c := contextAt env p) ?_
          (pass.sound limit (inputs.pushTerm ct (hv u)) d u live)
        intro w hw
        have call := ((Reduces.beta (ρ := ρ) (name := n) (d := dom) (bi := bi) ct) hw).unapp
        simp only [Locals.read,Spec.read,size]
        obtain ⟨k,done⟩ := run_ok (ctx := (contextAt env p).model) (closed ct) (by
          intro key found; cases found with | head => exact ⟨_,ret.eventually,fun _ => rfl⟩ | tail _ h => cases h)
          ok.1 call.eventually
        exact ⟨k,done k (Nat.le_refl k)⟩
      · exact .inr why

-- An earlier failure skips the remaining binds. The continuation may return
-- a different error constructor, so infer its layout from the full result type.
-- During loop inference the recursive calls must remain visible.
def continuation (next : Lower env) (Γ : List Slot) (item : ScalarType)
    (err : Option ScalarType) (u v : Level) (ε β b : Expr) (ds : DeclBuffer env) :
    Option (Output env (.value item :: Γ) b ds) := do
  if err.isSome && (ds.inputs matches .idle) then
    if b.isAppOf ``Bind.bind || b.isAppOf ``Except.bind then
      let expected := mkApp2 (mkConst ``Except [u,v]) ε β
      let (layouts,result) := cachedSignature env Γ expected ds.layouts (complete := true)
      if let some (.data ty) := result then
        if let some y := Deferred.suspend (.value item :: Γ) b ty
            {ds with layouts} then
          return ⟨y.decls,y.code,y.result,y.grows,y.sound⟩
  if err.isSome then return lowerArm next (.value item :: Γ) b ds
  next (.value item :: Γ) b ds

def select (test : Test env) (next : Lower env) : (e : Expr) → Option (Emitter env e)
  | .app (.app (.app (.app (.app (.const ``Except.bind [u,_,v]) ε) _) β) a)
      (.lam _ _ b _) => some fun Γ ds => do
    let x ← next Γ a ds
    let ⟨ty,hx⟩ ← evidence x.data?
    let .isTrue ok := test.get | none
    match h : ty with
    | .record ``Except.error 0 (.cons t .nil) =>
      return .scalar x.decls x.code ty x.grows fun p view keep => by
        have hread := x.data hx p view keep
        rw [h] at hread ⊢
        exact stop ok rfl hread
    | _ => pure ()
    let ⟨⟨item,err⟩,input⟩ ← layout ty
    let y ← continuation next Γ item err u v ε β b x.decls
    let ⟨out,hy⟩ ← evidence y.data?
    match h : err with
    | none =>
      return .scalar y.decls (.cases ``Except x.code #[``Except.error,``Except.ok] #[.erased,y.code])
        out (x.grows.trans y.grows) fun p view keep =>
          sound (err := err) view ok rfl
            (input.code (x.data hx p view (y.grows.trans keep))) (y.data hy p view keep)
            (fun _ bad => by simp [h] at bad)
    | some e =>
      let z ← next (.value e :: Γ) failure y.decls
      let ⟨errTy,hz⟩ ← evidence z.data?
      let ⟨result,left,right⟩ ← Widen.common errTy out
      return .scalar z.decls (.cases ``Except x.code #[``Except.error,``Except.ok] #[z.code,y.code])
        result (x.grows.trans (y.grows.trans z.grows)) fun p view keep =>
          sound (err := err) view ok rfl
            (input.code (x.data hx p view (y.grows.trans (z.grows.trans keep))))
            (right.code (y.data hy p view (z.grows.trans keep))) fun t eq => by
              cases Option.some.inj (h.symm.trans eq)
              exact left.code (z.data hz p view keep)
  | _ => none
end Lean.Kernel.VM.Core.ExceptBind
