/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
import Lean.Kernel.LAsm.MemLemmas
import Lean.Kernel.LAsm.TypesLemmas
import all Lean.Kernel.LAsm.State
import all Lean.Kernel.LAsm.MemCfg.Impl.Semantics

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.MemCfg.Impl

open Mem

theorem ByteArrayExpr.Wp.literal {var : Var} {bs : ByteArray} {Q : ByteArray → Prop}
    (h : Q bs) : ByteArrayExpr.Wp (var := var) (.literal bs) Q := h

theorem ByteArrayExpr.Wp.uninit {var : Var} {n : Nat} {Q : ByteArray → Prop}
    (h : ∀ b : ByteArray, b.size = n → Q b) : ByteArrayExpr.Wp (var := var) (.uninit n) Q := h

theorem ByteArrayExpr.Wp.mono {var : Var} {e : ByteArrayExpr var} {Q₁ Q₂ : ByteArray → Prop}
    (h : ByteArrayExpr.Wp e Q₁) (hQ : ∀ b, Q₁ b → Q₂ b) : ByteArrayExpr.Wp e Q₂ := by
  cases e with
  | literal bs => exact hQ bs h
  | uninit n => exact fun b hb => hQ b (h b hb)

theorem Body.Env.Sub.union_left {w : AddrWidth} {ro mb : Mem w.bits} (hd : ro.inter mb = ∅) :
    Body.Env.Sub ⟨ro⟩ ⟨ro.union mb⟩ := fun k _ hk => by
  change ro k = some _ at hk
  simpa only [get?, hk] using
    get?_union_left_of_disjoint hd (k := k) (by simp only [mem_iff_isSome, hk, Option.isSome_some])

section
variable {w : AddrWidth} {Fn : List Ty → List Ty → Type}
variable {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
  (Body.State w → vars Ty.Interp rs → Prop) → Prop}

namespace Body

theorem Wp.mono {t : List Ty} {env : Body.Env w} {state : Body.State w}
    {b : Body (WpVarFn w Fn) t} {Q₁ Q₂ : Body.State w → vars Ty.Interp t → Prop}
    (hQ : ∀ s r, Q₁ s r → Q₂ s r) (h : Body.Wp runFn env state b Q₁) :
    Body.Wp runFn env state b Q₂ := by
  induction h with
  | ret hr => exact .ret (hQ _ _ hr)
  | call hf _ ih => exact .call hf fun s' r hr => ih s' r hr hQ
  | letin hop _ ih => exact .letin hop fun x hx => ih x hx hQ
  | memop hop _ ih => exact .memop hop fun s' x hx => ih s' x hx hQ
  | ite _ _ iht ihf => exact .ite (fun h => iht h hQ) (fun h => ihf h hQ)
  | goto hl => exact .goto hl
  | loop P_c P_b _ _ _ ihb ihc iha =>
    exact .loop P_c P_b (ihb hQ) (fun s' a ha => ihc s' a ha hQ) (fun s' b hb => iha s' b hb hQ)

theorem Wp.letin_cps {t t' argts} {args : args (WpVarFn w Fn) argts}
    {op : Op argts t'} {k Q env state}
    (h : op.Wp (evalArgs args) fun x => Wp (t := t) runFn env state (k x) Q) :
    Wp runFn env state (.letin args op k) Q :=
  @Wp.letin w Fn runFn t env state t' k Q
    (fun state x => Wp runFn env state (k x) Q) argts args op h fun _ => id

theorem Wp.memop_cps {t t' argts} {args : args (WpVarFn w Fn) argts}
    {op : MemOp argts t'} {k Q env state}
    (h : MemOp.Wp env.ro state.mem op (evalArgs args) fun m' x =>
      Wp (t := t) runFn env (state.withMem m') (k x) Q) :
    Wp runFn env state (.memop args op k) Q :=
  @Wp.memop w Fn runFn t env state t' k Q
    (fun state' x => Wp runFn env state' (k x) Q) argts args op h fun _ _ => id

theorem Wp.call_cps {t as bs env state} {f : Fn as bs}
    {xs : args (WpVarFn w Fn) as} {k : vars Ty.Interp bs → Body (WpVarFn w Fn) t}
    {Q : Body.State w → vars Ty.Interp t → Prop}
    (hf : runFn f env state (evalArgs xs) (fun s' r => Wp runFn env s' (k r) Q)) :
    Wp runFn env state (.call f xs k) Q :=
  .call hf fun _ _ hr => hr
end Body

theorem FuncDef.Wp.mono {argts t_r : List Ty} {env : Body.Env w} {state : Body.State w}
    {f : FuncDef w (WpVarFn w Fn) argts t_r} {xs : vars Ty.Interp argts}
    {Q₁ Q₂ : Body.State w → vars Ty.Interp t_r → Prop}
    (hQ : ∀ s r, Q₁ s r → Q₂ s r) (h : FuncDef.Wp runFn env state f xs Q₁) :
    FuncDef.Wp runFn env state f xs Q₂ := by
  induction f generalizing state Q₁ Q₂ with
  | stackalloc size alignment k ih =>
    intro a b hne hsz halign hwrap mb hdisj
    exact ih a (fun _ _ ⟨memM, b', h1, h2, h3, hq⟩ => ⟨memM, b', h1, h2, h3, hQ _ _ hq⟩)
      (h a b hne hsz halign hwrap hdisj)
  | body b => exact Body.Wp.mono hQ h

theorem allocDataWp_mono {var : Var} {s al init k₁ k₂}
    (h : allocDataWp (w := w) (var := var) s al init k₁)
    (hk : ∀ a mb, k₁ a mb → k₂ a mb) :
    allocDataWp (w := w) (var := var) s al init k₂ :=
  ByteArrayExpr.Wp.mono h fun _ h' a h1 h2 h3 hd => hk a _ (h' a h1 h2 h3 hd)

namespace Module

theorem Wp.mono {sig s mod Q₁ Q₂}
    (h : Wp (w := w) (Fn := Fn) runFn (sig := sig) s mod Q₁)
    (hQ : ∀ st fs, Q₁ st fs → Q₂ st fs) :
    Wp runFn s mod Q₂ := by
  induction mod generalizing s with
  | letro _ _ _ ih | letmem _ _ _ ih => exact allocDataWp_mono h fun a _ => ih a
  | letfn _ _ _ ih =>
    rcases h with ⟨F, hF, hk⟩
    exact ⟨F, hF, ih F hk⟩
  | ret => exact hQ _ _ h

end Module

end

end Lean.Kernel.LAsm.MemCfg.Impl
