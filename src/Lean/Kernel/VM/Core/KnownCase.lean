/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Std.Data.TreeMap.Basic
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Transport
import all Lean.Kernel.VM.Spec

/-!
A dependent case split can have different result representations at zero and
at successors. Specialize a definition when this one bit is known.
-/

namespace Lean.Kernel.VM.Core.KnownCase
open Lean Refinement

variable {env : Decls} {e : Expr} {Γ : List Slot} {ds : DeclBuffer env}

theorem literal {c p n} (arg : NatCode c p Γ (.lit (.natVal n)) e .nat) :
    NatCode c p Γ (.lit (.natVal n)) e (.natCase (n != 0)) := by
  apply NatCode.ofSucc
  intro vs ρ limit slots d s valid live
  obtain ⟨h,prev⟩ := arg.sound limit slots (d+1) s valid live
  have eq : Realizes (Transport.Exact c n) s (eval p (d+1) vs (.lit (.natVal n))) (ρ.read e) := by
    rw [eval.eq_def]
    apply Realizes.tick
    exact fun _ => rfl
  refine ⟨?_,prev⟩
  rcases h with ⟨a,ha,bound,ret⟩ | why
  · obtain rfl := Value.nat.inj (ha.symm.trans (eq live))
    exact .inl ⟨a,ha,bound,ret,rfl⟩
  · exact .inr why

theorem successor {c p x a} (arg : NatCode c p Γ x (.app (.const ``Nat.succ []) a) .nat) :
    NatCode c p Γ x (.app (.const ``Nat.succ []) a) (.natCase true) := by
  constructor
  intro vs ρ limit slots d s valid live
  obtain ⟨h,prev⟩ := arg.sound limit slots d s valid live
  refine ⟨?_,prev⟩
  rcases h with ⟨_|n,hv,bound,ret⟩ | why
  · obtain ⟨_|_|k,eq⟩ := ret
    · contradiction
    · contradiction
    · change Spec.eval _ _ (k+2) (.app (.const ``Nat.succ 0) (ρ.read a)) [] = some (.nat 0) at eq
      simp only [Spec.eval,Spec.step,Spec.constant,Spec.primitive?,Spec.numeral] at eq
      obtain ⟨v,_,eq⟩ := Option.bind_eq_some_iff.mp eq
      cases v <;> simp at eq
  · exact .inl ⟨_,hv,bound,ret,rfl⟩
  · exact .inr why

def add : Value → Value → Value
  | .nat x, .nat y => Scalar.num (x+y)
  | _, _ => .stuck `expectedNat

def power : Value → Value → Value
  | .nat x, .nat y => if Scalar.powOK x y then .nat (x ^ y) else Scalar.overflow
  | _, _ => .stuck `expectedNat

theorem powerPositive (n : Nat) (v : Value) :
    binaryResult power (.nat (n+1)) v ≠ .nat 0 := by
  cases v <;> simp [binaryResult,power]
  split
  · exact fun eq => Nat.ne_of_gt (Nat.pow_pos (Nat.succ_pos _)) (Value.nat.inj eq)
  · exact fun eq => nomatch eq

theorem nonzero (v : Value) (n : Nat) :
    binaryResult add v (.nat (n+1)) ≠ .nat 0 := by
  cases v <;> simp [binaryResult,add]
  unfold Scalar.num
  split
  · exact fun eq => Nat.succ_ne_zero _ (Value.nat.inj eq)
  · exact fun eq => nomatch eq

def ReadsLiteral (x : Code) (v : Value) : Prop :=
  ∀ n : Nat, x = .lit (.natVal n) → v = .nat n

theorem reads {p k vs s} (x : Code) :
    ReadsLiteral x (demand p (k+1) vs x s).1 := by
  intro n eq
  subst x
  rw [demand_step]
  rfl

theorem positive {p i x y d} {vs : Array Value} {s : Store} {f : Value → Value → Value}
    (bound : i < p.decls.size) (impl : Implements p.decls[i]!.op (.binary f))
    (nz : ∀ v w, ReadsLiteral x v → ReadsLiteral y w → binaryResult f v w ≠ .nat 0)
    (ok : s.left ≠ 0) : (eval p (d+1) vs (.call i #[x,y]) s).1 ≠ .nat 0 := by
  obtain ⟨_,_,entry⟩ := impl
  rw [eval.eq_def]
  simp only [entry_eq p _ i bound,entry,show (#[x,y] : Array Code).isEmpty = false from rfl,
    show (#[x,y] : Array Code).size = 2 from rfl,
    Bool.false_and,Bool.false_eq_true,ite_false,BEq.rfl,ite_true,exposePair_demand,bind_eq,tick_pos s ok]
  have run (u : Store) : ((do
      let v ← demand p d vs x
      let w ← demand p d vs y
      if let .stuck .. := v then return v
      if let .stuck .. := w then return w
      return f v w : EvalM Value) u).1 ≠ .nat 0 := by
    cases d with
    | zero => simp [bind_eq,demand_step,exhausted]; exact fun eq => nomatch eq
    | succ k =>
      let v := demand p (k+1) vs x u
      let w := demand p (k+1) vs y v.2
      have out := congrArg Prod.fst (binaryReturn f v.1 w.1 w.2)
      exact fun eq => nz v.1 w.1 (reads x) (reads y) (out.symm.trans eq)
  split
  · exact run {debit s with calls := s.calls.modify i (· + 1)}
  · exact run (debit s)

def refineBinary (x : Output env Γ e ds) {i : Nat} {a b : Code} {key : Name}
    (f : Value → Value → Value)
    (value : x.data? = some .nat) (code : x.code = .call i #[a,b])
    (hit : x.decls.fixed[key.hash]? = some (.builtin key,i))
    (imp : Implements (Static.decl (.builtin key)).op (.binary f))
    (nz : ∀ v w, ReadsLiteral a v → ReadsLiteral b w → binaryResult f v w ≠ .nat 0) :
    Output env Γ e ds :=
  .scalar x.decls x.code (.natCase true) x.grows fun p view keep => by
    have idx : p.decls[i]? = some (Static.decl (.builtin key)) := x.decls.staticAt hit keep
    have lt := (Array.getElem?_eq_some_iff.mp idx).choose
    have impl : Implements p.decls[i]!.op (.binary f) := by
      rwa [show p.decls[i]! = Static.decl (.builtin key) by simp [getElem!_def,idx]]
    apply NatCode.ofSucc
    intro vs ρ limit slots d s valid live
    obtain ⟨h,prev⟩ := (x.data value p view keep).sound limit slots _ s valid live
    refine ⟨?_,prev⟩
    rcases h with ⟨_|r,hv,bound,ret⟩ | why
    · have enough := (NoRefuel.eval _ _ _ _).start live
      rw [code] at hv
      exact False.elim (positive lt impl nz enough hv)
    · exact .inl ⟨_,hv,bound,ret,rfl⟩
    · exact .inr why

def tagNat (x : Output env Γ e ds) : Output env Γ e ds :=
  match e with
  | .bvar i =>
    match slot : Γ[i]? with
    | some (.value (.natCase b)) => .var i (.data (.natCase b)) slot
    | _ => x
  | .app (.const ``Nat.succ []) _ =>
    if h : x.data? = some .nat then
      .scalar x.decls x.code (.natCase true) x.grows fun p view keep => successor (x.data h p view keep)
    else x
  | _ =>
    match value : x.data?, code : x.code with
    | some .nat, .lit (.natVal n) =>
      .scalar x.decls x.code (.natCase (n != 0)) x.grows fun p view keep => by
        have src := x.data value p view keep
        rw [code] at src ⊢
        exact literal src
    -- Check the compiled operation, since the notation can use any instance.
    | some .nat, .call i #[a,b] => Id.run do
      match lit : b with
      | .lit (.natVal (_+1)) =>
        if hit : x.decls.fixed[(``Nat.add).hash]? = some (.builtin ``Nat.add,i) then
          return refineBinary x add value code hit ⟨_,_,rfl⟩ fun v w _ h => by
            rw [h _ lit]; exact nonzero _ _
      | _ => pure ()
      match lit : a with
      | .lit (.natVal (_+1)) =>
        if hit : x.decls.fixed[(``Nat.pow).hash]? = some (.builtin ``Nat.pow,i) then
          return refineBinary x power value code hit ⟨_,_,rfl⟩ fun v w h _ => by
            rw [h _ lit]; exact powerPositive _ _
      | _ => pure ()
      return x
    | _,_ => x

def read {i b} (slot : Γ[i]? = some (.value (.natCase b))) : Output env Γ (.bvar i) ds :=
  .scalar ds (.var (Γ.length-1-i)) .nat .refl fun _ _ _ => by
    apply NatCode.ofSucc
    intro vs ρ _ slots d s valid
    apply Realizes.var
    simp only [Locals.read, Spec.read, Nat.not_lt_zero, ite_false, Nat.sub_zero]
    refine ⟨?_,valid⟩
    exact Or.imp_left (fun ⟨n,eq,bound,ret,_⟩ => ⟨n,eq,bound,ret⟩) (slots.valid _ _ slot _)

def row (positive : Bool) : Row :=
  if positive then ⟨``Nat.succ,1,.cons .nat .nil⟩ else ⟨``Nat.zero,0,.nil⟩

-- Ordinary consumers treat a known nil as a list of the declared type.
-- Case dispatch can use its exact constructor without inspecting the tail.
def tag (x : Output env Γ e ds) : Output env Γ e ds :=
  match h : x.result with
  | .data (.emptyList elem) =>
    .scalar x.decls x.code (.record ``List.nil 0 .nil) x.grows fun p view keep =>
      .retype (α := .emptyList elem) (a := e) (fun _ _ h => h) (x.raw h p view keep)
  | _ => tagNat x

theorem covers {r : Eliminator env e} (positive : Bool)
    (ind : r.recursor.getMajorInduct = ``Nat)
    (names : r.names = #[``Nat.zero,``Nat.succ]) :
    Covers r (.natCase positive) [row positive] := by
  intro p view v s t h
  rcases h with ⟨_|n,hv,bound,ret,rfl⟩ | why
  · exact .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],[],_,List.mem_cons_self,
      .nat hv (by rw [view,ind,show v = .nat 0 from hv]; rfl) (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
      by rw [names]; rfl,ret,rfl,.nil⟩
  · exact .inl ⟨⟨``Nat.succ,1,.cons .nat .nil⟩,#[.nat n],[.lit (.natVal n)],_,List.mem_cons_self,
      .nat hv (by rw [view,ind,show v = .nat (n+1) from hv]; rfl) (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
      by rw [names]; rfl,ret,rfl,
      .cons (fun _ _ => rfl) (fun _ => .inl ⟨n,rfl,bounded_of_le bound (Nat.le_succ n),1,rfl⟩) .nil⟩
  · exact .inr why

def reachable (r : Eliminator env e) (ty : ScalarType) :
    Option {rows // Covers r ty rows} :=
  match ty with
  | .natCase b =>
    if h : r.recursor.getMajorInduct = ``Nat ∧ r.names = #[``Nat.zero,``Nat.succ] then
      some ⟨_,covers b h.1 h.2⟩
    else none
  | other => layouts r other

end Lean.Kernel.VM.Core.KnownCase
