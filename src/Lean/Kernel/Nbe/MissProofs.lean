/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Expr  -- unfold mkConst for the expansion of byte array literals
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs

import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.ScalarProofs

/-!
Reuse a failed head comparison in list membership tests. For decoded strings,
the head may be reused only when decoding finishes after the first byte.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

variable {ctx : Context} {w : World} {a b t : Spec.Term}

namespace EqualProof
theorem related_head {ty self l r : Closure} {x y : Spec.Term}
    (ht : Related w ty a) (hi : Related w self b) (hl : Related w l x) (hr : Related w r y) :
    Related w (.mk equalHead #[ty,self,l,r])
      (.app (.app (.app (.app (.const ``BEq.beq 1) a) b) x) y) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have ls := (((empty.push ht).push hi).push hl).push hr
  exact Related.expr (e := equalHead) ls.closed ls.bound

end EqualProof

namespace MissProof
open Machine.Miss
variable {u : Spec.Term} {x : Closure} {j : Job} {k : Reject → Action}

def HasHead (ctx : Context) (t a : Spec.Term) :=
  ∃ b, Closed b ∧ Gives (call ctx t []) (.ctor ``List.cons [a,b])

theorem unique (h : HasHead ctx t a) (g : HasHead ctx t b) : a = b := by
  obtain ⟨_,_,i,hi⟩ := h
  obtain ⟨_,_,l,hl⟩ := g
  have he := (hi (max i l) (Nat.le_max_left ..)).symm.trans (hl _ (Nat.le_max_right ..))
  injection he with he
  injection he with _ he
  exact (List.cons.inj he).1

theorem first_ok {e : Expr}
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hx : Related w x t) (h : first? x = some e) : small 6 e ∧ HasHead ctx t (Spec.term e) := by
  unfold first? at h
  split at h <;> try contradiction
  all_goals
    rename_i _ ty hd tl ls
    split at h <;> try contradiction
    rename_i hs
    cases h
    cases hx
  case' shared body key nested => clear key nested; cases body
  all_goals
    rename_i hc hb
    have hl := Locals.mk hc hb
    have hh := hl.close e
    have ht := hl.close tl
    have hc' := slots_closed (hl.close ty).closed hh.closed ht.closed (z := .stuck) (xs := .stuck)
      (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨hs, _, ht.closed, ?_⟩
    unfold Spec.term
    rw [← read_small hs _ (fun _ => .stuck)]
    exact run_ok hc' (by simp [holds]) literal ⟨0,fun _ _ => rfl⟩

theorem unstring_ok {d : UInt8} (hx : Related w x t) (h : unstring x = some d) :
    ∃ s, t = .lit (.strVal s) ∧ s.toUTF8[0]? = some d := by
  unfold unstring at h
  split at h <;> try contradiction
  · cases hx; exact ⟨_,rfl,h⟩
  · cases hx with | shared _ _ body => cases body; exact ⟨_,rfl,h⟩

theorem byte_ok {d : UInt8} (hx : Related w x t) (h : byte? x = some d) :
    ∃ s, t = .app (.const ``String.toList 0) (.lit (.strVal s)) ∧ s.toUTF8[0]? = some d := by
  unfold byte? at h
  split at h <;> try contradiction
  all_goals
    rename_i f e ls
    split at h <;> try contradiction
    rename_i hf
    cases hx
  case' shared body key nested => clear key nested; cases body
  all_goals
    rename_i hc hb
    have hl := Locals.mk hc hb
    obtain ⟨s,he,hd⟩ := unstring_ok (hl.close e) h
    simp only [Spec.read, baseInstance_eq (hl.close _) hf, he]
    exact ⟨_,rfl,hd⟩

def byteTerm (d : UInt8) : Spec.Term :=
  .app (.const ``UInt8.ofNat 0) (.lit (.natVal d.toNat))

def parse (d : UInt8) : Spec.Term :=
  .app (.const ``ByteArray.Internal.parseFirstByte 0) (byteTerm d)

theorem parse_ok (w : World) (d : UInt8) :
    Related w (.mk (.app (.const ``ByteArray.Internal.parseFirstByte []) (.bvar 0)) #[byteHead d])
      (parse d) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have hd : Related w (byteHead d) (byteTerm d) := by
    simp only [byteHead, byteTable, Array.getElem_ofFn]
    exact .shared rfl (fun n => by cases n <;> rfl)
      (.term w (mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit d.toNat)))
  have ls := empty.push hd
  exact Related.expr (e := .app (.const ``ByteArray.Internal.parseFirstByte []) (.bvar 0)) ls.closed ls.bound

theorem first_byte {info : ConstructorVal} {s : String} {d : UInt8}
    (hi : ctx.env.find? ``Array.mk = some (.ctorInfo info)) (ht : info.induct = ``Array)
    (hd : s.toUTF8[0]? = some d) :
    Gives (call ctx (.proj ``Array 0 (.proj ``ByteArray 0 (.proj ``String 0 (.lit (.strVal s))))) [])
      (.ctor ``List.cons [byteTerm d, .byteList s.toUTF8 1]) := by
  rw [getElem?_def] at hd
  split at hd <;> try contradiction
  rename_i h
  cases hd
  refine ⟨4,fun i hle => ?_⟩
  obtain _ | _ | _ | _ | i := i <;> try omega
  have hz : 0 < s.utf8ByteSize := h
  simp [call, Spec.eval, Spec.step, Spec.project, hi, ht, hz, guard, byteTerm, bind, Option.bind]

theorem onlyByte_ok {p : Pattern} (h : onlyByte p) : p = p.replace keepByte := by
  induction p <;> simp only [onlyByte, Pattern.replace, Bool.and_eq_true, beq_iff_eq] at *
  case hole => simp [h,keepByte]
  case pi => contradiction
  case app ih₁ ih₂ => congr 1
                      · exact ih₁ h.1
                      · exact ih₂ h.2
  all_goals first | rfl | congr 1; solve_by_elim

theorem text_ok {d : UInt8} {p : Pattern} (ht : textHead? ctx = some p)
    (hp : Gives (call ctx (parse d) []) (.ctor ``ByteArray.Internal.FirstByte.done [])) :
    ∀ {w x t}, Related w x t → byte? x = some d →
      HasHead ctx t (fill (fun i => if i == 5 then byteTerm d else .stuck) p) := by
  unfold textHead? at ht
  split at ht <;> try contradiction
  rename_i info hi
  split at ht <;> try contradiction
  rename_i he
  simp only [bne_iff_ne, Decidable.not_not] at he
  split at ht <;> try contradiction
  rename_i h l hr
  split at ht <;> try contradiction
  cases ht
  rename_i ht
  rw [Bool.and_eq_true] at ht
  obtain ⟨ht,hl⟩ := ht
  have ht := onlyByte_ok ht
  intro w x t hx hd
  obtain ⟨s,rfl,hd⟩ := byte_ok hx hd
  let σ := slots .stuck .stuck .stuck (.lit (.strVal s)) .stuck (byteTerm d) (.byteList s.toUTF8 1)
  have hc : ∀ i, Closed (σ i) := slots_closed (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hh : fill σ p = fill (fun i => if i == 5 then byteTerm d else .stuck) p := by
    rw [ht, fill_replace, fill_replace]
    congr 1
    funext i
    unfold keepByte
    split <;> rfl
  have holds' : holds ctx σ first := by
    intro a ha
    simp [first] at ha
    rcases ha with rfl | rfl
    · exact ⟨_,first_byte hi he hd,fun _ => rfl⟩
    · exact ⟨_,hp.unapp,fun _ => rfl⟩
  rw [← hh]
  refine ⟨fill σ l, ?_, run_ok hc holds' hr ⟨0,fun _ _ => rfl⟩⟩
  exact fill_closed hc hl

def Identifies (ctx : Context) (b : Spec.Term) (r : Reject) :=
  ∀ {w x t}, Related w x t → r x → HasHead ctx t b

theorem prepare_ok (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hx : Related w x t) (hb : HasHead ctx t b)
    (next : ∀ u r, Ext w u → Identifies ctx b r → Sim ctx u (k r) j) :
    Sim ctx w (prepare ctx x k) j := by
  have hn : Identifies ctx b never := by intro _ _ _ _ h; contradiction
  unfold prepare
  split
  · rename_i e he
    obtain ⟨se,he'⟩ := first_ok literal hx he
    cases unique hb he'
    apply next _ _ (.refl _)
    intro w y t hy h
    dsimp only at h
    split at h <;> try contradiction
    rename_i f hf
    obtain ⟨sf,hf'⟩ := first_ok literal hy hf
    cases same_eq se sf h
    exact hf'
  split <;> try exact next _ _ (.refl _) hn
  rename_i d hd
  split <;> try exact next _ _ (.refl _) hn
  rename_i hc
  refine .force (parse_ok w d) ?_
  intro u v z g hv hz
  cases hv <;> try exact next _ _ g hn
  rename_i _ _ _ fields
  split <;> try exact next _ _ g hn
  rename_i h; cases h; cases fields
  cases unique hb (text_ok hc hz hx hd)
  apply next _ _ g
  exact fun hy h => text_ok hc hz hy (beq_iff_eq.mp h)

def compare (a b t u : Spec.Term) : Spec.Term :=
  .app (.app (.app (.app (.const ``BEq.beq 1) a) b) t) u

def listInst (a b : Spec.Term) : Spec.Term :=
  .app (.app (.const ``List.instBEq 1) a) b

def Rejects (ctx : Context) (a b t : Spec.Term) (r : Reject) :=
  ∀ {w x u}, Related w x u → r x → Gives (call ctx (compare a b t u) []) (.ctor ``Bool.false [])

theorem never_ok : Rejects ctx a b t never := by intro _ _ _ _ h; contradiction

theorem mismatch_ok {ty l r : Spec.Term} {reject : Reject}
    (hc : Miss.check ctx) (hty : Closed ty) (ha : Closed a) (hb : Closed b)
    (ht : Closed t) (hl : Closed l) (hr : Closed r)
    (left : HasHead ctx t l)
    (hcmp : Gives (call ctx (compare a b l r) []) (.ctor ``Bool.false []))
    (ok : Identifies ctx r reject) : Rejects ctx ty (listInst a b) t reject := by
  intro w x u hx h
  obtain ⟨lt,hlt,hleft⟩ := left
  obtain ⟨rt,hrt,hright⟩ := ok hx h
  let σ := fun i => if i == 8 then rt else slots ty b t u l r lt a i
  have hs : ∀ i, Closed (σ i) := by
    intro i
    unfold σ
    split
    · exact hrt
    · exact slots_closed hty hb ht hx.closed hl hr hlt a ha i
  rw [Miss.check, decide_eq_true_eq] at hc
  refine run_ok hs ?_ hc ⟨0,fun _ _ => rfl⟩
  intro d hd
  simp [mismatch] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨_,hleft,fun _ => rfl⟩
  · exact ⟨_,hright,fun _ => rfl⟩
  · exact ⟨_,hcmp.unapp.unapp.unapp.unapp,fun _ => rfl⟩

theorem quoteSmall_ok {p : Pattern} (ht : Related w x t) (h : quoteSmall? x = some p)
    (σ : Nat → Spec.Term) : fill σ p = t := by
  unfold quoteSmall? at h
  split at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    rename_i hs
    cases h
    cases ht
  case' shared body key nested => clear key nested; cases body
  all_goals rw [fill_raw]; exact read_small hs _ _

theorem direct_ok {ty l : Spec.Term} {inst hd item : Closure} {d : UInt8}
    (hc : Miss.check ctx) (hty : Closed ty) (ha : Closed a) (hb : Related w inst b)
    (ht : Closed t) (hl : Related w hd l) (left : HasHead ctx t l)
    (he : direct? ctx inst hd item = some d) :
    Rejects ctx ty (listInst a b) t (fun x => byte? x == some d) := by
  unfold direct? at he
  rw [obind] at he
  obtain ⟨d',_,he⟩ := he
  rw [obind] at he
  obtain ⟨x,hx,he⟩ := he
  split at he <;> try contradiction
  simp only [obind, pure, Option.some.injEq] at he
  obtain ⟨i,hi,p,hp,_,hbound,_,hparse,_,hcmp,rfl⟩ := he
  simp only [guard, decide_eq_true_eq] at hbound hparse hcmp
  split at hbound <;> try contradiction
  split at hparse <;> try contradiction
  split at hcmp <;> try contradiction
  rename_i hbnd hpar heq
  have parseDone : Gives (call ctx (parse d') []) (.ctor ``ByteArray.Internal.FirstByte.done []) :=
    run_ok (σ := fun _ => a) (fun _ => ha) (by simp [holds]) hpar ⟨0,fun _ _ => rfl⟩
  let τ := fun i => if i == 5 then byteTerm d' else Spec.Term.stuck
  have hτ : ∀ i, Closed (τ i) := by intro i; unfold τ; split <;> intro _ _ <;> rfl
  apply mismatch_ok hc hty ha hb.closed ht hl.closed (fill_closed hτ hbnd) left
  · have cmp := run_ok (σ := fun _ => a) (v := .ctor ``Bool.false [])
      (fun _ => ha) (by simp [holds]) heq ⟨0,fun _ _ => rfl⟩
    rw [← quoteSmall_ok hb hi (fun _ => a), ← quoteSmall_ok hl hx (fun _ => a)]
    unfold compare
    simp only [fill,fill_replace] at cmp ⊢
    have arg : (fun i => fill (fun _ => a) (if i == 5 then byteArg d' else .stuck)) = τ := by
      funext i; unfold τ; split <;> rfl
    rw [arg] at cmp
    exact cmp
  · intro w x t h e
    exact text_ok hp parseDone h (beq_iff_eq.mp e)

theorem inspect_ok {ty : Spec.Term} {el inst needle xs : Closure}
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hty : Closed ty) (ha : Related w el a) (hb : Related w inst b) (ht : Related w needle t)
    (hx : Related w xs u)
    (next : ∀ z r, Ext w z → Rejects ctx ty (listInst a b) t r → Sim ctx z (k r) j) :
    Sim ctx w (Miss.inspect ctx el inst needle xs k) j := by
  unfold Miss.inspect
  split <;> try exact next _ _ (.refl _) never_ok
  rename_i hc
  simp at hc
  refine sim_forceList literal hx ?_
  intro w₁ v₁ d₁ g₁ hv₁ hxs
  cases hv₁ <;> try exact next _ _ g₁ never_ok
  rename_i _ _ _ fs
  split <;> try exact next _ _ g₁ never_ok
  rename_i h; cases h
  cases fs with | cons hh _ =>
  refine sim_forceList literal (ht.ext g₁) ?_
  intro w₂ v₂ d₂ g₂ hv₂ left
  have g := g₁.trans g₂
  cases hv₂ <;> try exact next _ _ g never_ok
  rename_i _ _ _ fs
  split <;> try exact next _ _ g never_ok
  rename_i h; cases h
  cases fs with | cons hl fs =>
  cases fs with | cons hlt fs =>
  cases fs
  split
  · exact next _ _ g (direct_ok hc hty ha.closed (hb.ext g) ht.closed hl ⟨_,hlt.closed,left⟩ (by assumption))
  refine sim_forceList literal (hh.ext g₂) ?_
  intro w₃ v₃ d₃ g₃ hv₃ right
  have g := g.trans g₃
  cases hv₃ <;> try exact next _ _ g never_ok
  rename_i _ _ _ fs
  split <;> try exact next _ _ g never_ok
  rename_i h; cases h
  cases fs with | cons hr fs =>
  cases fs with | cons hrt fs =>
  cases fs
  refine .force (EqualProof.related_head (ha.ext g) (hb.ext g) (hl.ext g₃) hr) ?_
  intro w₄ v₄ d₄ g₄ hv₄ hcmp
  have g := g.trans g₄
  cases hv₄ <;> try exact next _ _ g never_ok
  rename_i _ _ _ fs
  split <;> try exact next _ _ g never_ok
  rename_i h; cases h; cases fs
  refine prepare_ok literal (hh.ext (g₂.trans (g₃.trans g₄))) ⟨_,hrt.closed,right⟩ ?_
  intro z r gz ok
  exact next _ _ (g.trans gz) (mismatch_ok hc hty ha.closed hb.closed ht.closed hl.closed hr.closed
    ⟨_,hlt.closed,left⟩ hcmp ok)

theorem start {self needle xs : Closure}
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (ha : Closed a) (hb : Related w self b) (ht : Related w needle t) (hx : Related w xs u)
    (next : ∀ z r, Ext w z → Rejects ctx a b t r → Sim ctx z (k r) j) :
    Sim ctx w (Miss.start ctx self needle xs k) j := by
  unfold Miss.start
  split <;> try exact next _ _ (.refl _) never_ok
  all_goals
    rename_i _ el inst ls
    cases hb
  case' shared body key nested => clear key nested; cases body
  all_goals
    rename_i hc hb
    have hl := Locals.mk hc hb
    exact inspect_ok literal ha (hl.close el) (hl.close inst) ht hx next

theorem test {ty self needle : Closure} {r : Reject} {k : Value → Action}
    (ok : Rejects ctx a b t r)
    (ha : Related w ty a) (hb : Related w self b) (ht : Related w needle t) (hx : Related w x u)
    (next : ∀ z v d, Ext w z → ValRel z v d → Gives (call ctx (compare a b t u) []) d → Sim ctx z (k v) j) :
    Sim ctx w (Miss.test r ty self needle x k) j := by
  unfold Miss.test
  split
  · rename_i h
    exact .delay .stuck fun _ hi => next _ _ _ (Ext.add hi _) (.ctor .nil) (ok hx h)
  · exact .force (EqualProof.related_head ha hb ht hx) next

end MissProof
end Lean.Kernel.Nbe.Soundness
