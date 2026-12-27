/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Plan
import Init.Data.List.Nat.Range
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Simulation
import Init.Data.List.Zip
import Init.Data.List.Range
import Init.Data.List.TakeDrop
import Init.Data.Array.Lemmas
import Init.ByCases
import all Lean.Declaration

/-!
A slot denotes a closed term. Each new case extends the frame with the fields of
the major premise. A mark records the term at the corresponding position in the
current recursor's fixed arguments. Older marks cannot authorize recursive calls.
-/

namespace Lean.Kernel.Nbe.Soundness.PlanProof

open Machine Machine.Plan
open Machine.Builtin (dead)

abbrev Terms := List Spec.Term
abbrev Projs := List (Name × Nat × Terms)
abbrev Result := Spec.Value → Prop

variable {ctx : Context} {w u z : World} {xs : Frame} {t a : Spec.Term}
  {ts us labels : Terms} {d : Nat} {s : Slot} {ys : Slots} {p q : Result}
  {v : Value} {b : Spec.Value} {cs : Args} {c : Closure} {j : Job}

inductive Pair {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pair R [] []
  | cons {x y xs ys} (hd : R x y) (tl : Pair R xs ys) : Pair R (x::xs) (y::ys)

namespace Pair
variable {α β : Type} {R S : α → β → Prop} {as as' : List α} {bs bs' : List β}

theorem length (h : Pair R as bs) : as.length = bs.length := by induction h <;> simp_all

theorem get (h : Pair R as bs) {i : Nat} {x : α} (e : as[i]? = some x) :
    ∃ y, bs[i]? = some y ∧ R x y := by
  induction h generalizing i with
  | nil => simp at e
  | cons f _ ih =>
    cases i
    · simp at e; cases e; exact ⟨_,rfl,f⟩
    · exact ih e

theorem map (h : Pair R as bs) (f : ∀ {x y}, R x y → S x y) : Pair S as bs := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (f r) ih

theorem append (h : Pair R as bs) (h' : Pair R as' bs') : Pair R (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | cons r _ ih => exact .cons r ih

theorem take (h : Pair R as bs) (n) : Pair R (as.take n) (bs.take n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil]; exact .nil
  | cons r _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons r (ih n)

theorem drop (h : Pair R as bs) (n) : Pair R (as.drop n) (bs.drop n) := by
  induction h generalizing n with
  | nil => simp only [List.drop_nil]; exact .nil
  | cons r h ih => cases n with
    | zero => exact .cons r h
    | succ n => exact ih n

theorem ofGet (len : as.length = bs.length)
    (each : ∀ (i : Nat) x, as[i]? = some x → ∃ y, bs[i]? = some y ∧ R x y) : Pair R as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> first | exact .nil | contradiction
  | cons x as ih =>
    cases bs with
    | nil => contradiction
    | cons y bs =>
      obtain ⟨_,he,h⟩ := each 0 x rfl
      cases he
      exact .cons h (ih (Nat.succ.inj len) fun i => each (i+1))

end Pair

inductive Denotes (w : World) (xs : Frame) (d : Nat) (labels : Terms) : Slot → Spec.Term → Prop where
  | field {i : Nat} {t : Spec.Term} (bound : i < xs.size) (r : Related w (fetch xs i) t) : Denotes w xs d labels (.field i) t
  | node {ls : Slots} {σ : Nat → Spec.Term} {e : Expr}
      (closed : ∀ i, Closed (σ i))
      (env : ∀ (i : Nat) x, ls[i]? = some x → Denotes w xs d labels x (σ i)) :
      Denotes w xs d labels (.node e ls) (Spec.read e 0 σ)
  | marked {n i : Nat} {s : Slot} {t : Spec.Term} (r : Denotes w xs d labels s t) (bound : n ≤ d)
      (eq : n = d → labels[i]? = some t) : Denotes w xs d labels (.marked n i s) t
  | erased {t : Spec.Term} (h : Closed t) : Denotes w xs d labels .erased t

theorem Denotes.closed (h : Denotes w xs d labels s t) : Closed t := by
  induction h with
  | field _ h => exact h.closed
  | node hc => exact read_closed _ _ hc
  | marked _ _ _ ih => exact ih
  | erased h => exact h

theorem Denotes.term (e : Expr) : Denotes w xs d labels (.node e []) (Spec.term e) :=
  .node (fun _ _ _ => rfl) (by simp)

theorem Denotes.capture {ls : Slots} {σ : Nat → Spec.Term} (hc : ∀ i, Closed (σ i))
    (h : ∀ (i : Nat) x, ls[i]? = some x → Denotes w xs d labels x (σ i)) (e : Expr) :
    Denotes w xs d labels (Plan.capture e ls) (Spec.read e 0 σ) := by
  unfold Plan.capture
  split
  · rename_i i
    simp only [Spec.read, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    cases he : ls[i]? with
    | some x => exact h i x he
    | none => exact .erased (hc i)
  · exact .node hc h

theorem Denotes.bind {ls : Slots} {σ : Nat → Spec.Term} (hc : ∀ i, Closed (σ i))
    (h : ∀ (i : Nat) x, ls[i]? = some x → Denotes w xs d labels x (σ i))
    (r : Denotes w xs d labels s t) (e : Expr) :
    Denotes w xs d labels (Plan.capture e (s::ls)) (Spec.subst (Spec.read e 1 σ) t) := by
  rw [read_push e σ hc t 0]
  apply Denotes.capture
  · intro i
    cases i with
    | zero => exact r.closed
    | succ i => exact hc i
  · intro i x he
    cases i with
    | zero => cases he; exact r
    | succ i => exact h i x he

theorem Denotes.weaken {xs' : Frame} {d' : Nat} {ls' : Terms} (h : Denotes w xs d labels s t)
    (g : Ext w u) (pref : ∃ cs, xs'.toList = xs.toList ++ cs)
    (depth : d' = d ∧ ls' = labels ∨ d < d') : Denotes u xs' d' ls' s t := by
  induction h with
  | @field i _ hi r =>
    obtain ⟨cs,hcs⟩ := pref
    have le : xs.size ≤ xs'.size := by simpa only [Array.length_toList] using
      (show xs.toList.length ≤ xs'.toList.length from by rw [hcs]; simp)
    refine .field (Nat.lt_of_lt_of_le hi le) ?_
    have he : fetch xs' i = fetch xs i := by
      unfold fetch
      simp only [hi, Nat.lt_of_lt_of_le hi le, ↓reduceDIte]
      have e : xs'.toList[i]? = xs.toList[i]? := by rw [hcs, List.getElem?_append_left (by simpa)]
      simpa [List.getElem?_eq_getElem, Array.getElem?_eq_getElem, hi, Nat.lt_of_lt_of_le hi le] using e
    rw [he]
    exact r.ext g
  | node hc _ ih => exact .node hc ih
  | marked _ hn he ih =>
    apply Denotes.marked ih (by omega)
    intro eq
    rcases depth with ⟨rfl,rfl⟩ | _
    · exact he eq
    · omega
  | erased h => exact .erased h


abbrev Run := (Value → Action) → Action

def Runs (ctx : Context) (w : World) (f : Run) (p : Result) : Prop :=
  ∀ (k : Value → Action) (j : Job),
    (∀ u v b, Ext w u → ValRel u v b → p b → Sim ctx u (k v) j) → Sim ctx w (f k) j

theorem Runs.map {f : Run} (h : Runs ctx w f p) (e : ∀ b, p b → q b) : Runs ctx w f q :=
  fun k j g => h k j fun u v b hu hv hb => g u v b hu hv (e b hb)

theorem demand_ok (r : Related w c t) : Runs w.ctx w (demand c) (Gives (call w.ctx t [])) := by
  intro k j f
  unfold demand
  split
  · cases r with
    | record _ h len each => exact f _ _ _ (.refl _) (.ctor (.ofPointwise len each)) h
  · cases r with
    | known _ h => exact f _ _ _ (.refl _) .nat h
  · exact .force r f

inductive Output (w : World) (p : Result) : Closure → Prop where
  | none : Output w p dead
  | nat {n : Number} (h : p (.nat n.val)) : Output w p (.known n)
  | ctor {c : Name} {cs : Args} {ts : Terms}
      (args : ArgsRel w cs ts) (h : p (.ctor c ts)) : Output w p (.record c cs)

theorem Output.map (h : Output w p c) (e : ∀ b, p b → q b) : Output w q c := by
  cases h with
  | none => exact .none
  | nat h => exact .nat (e _ h)
  | ctor a h => exact .ctor a (e _ h)

theorem Output.run (h : Output w p c) : Runs w.ctx w (deliver c) p := by
  intro k j f
  cases h with
  | none => exact .stuck
  | nat h => exact f _ _ _ (.refl _) .nat h
  | ctor a h => exact f _ _ _ (.refl _) (.ctor a) h

variable {go : RecCall} {code : Exec}

def Good (w : World) (go : RecCall) (xs : Frame) (p : Result) : Exec → Prop
  | .ready f => Output w p (f xs)
  | .slow f => Runs w.ctx w (f go xs) p

theorem Good.map (h : Good w go xs p code) (e : ∀ b, p b → q b) :
    Good w go xs q code := by
  cases code with
  | ready => exact Output.map h e
  | slow => exact Runs.map h e

theorem Good.run (h : Good w go xs p code) : Runs w.ctx w (code.run go xs) p := by
  cases code with
  | ready => exact Output.run h
  | slow => exact h

theorem stop : Good w go xs p fail := fun _ _ _ => .stuck

def Stored (w : World) (go : RecCall) (xs : Frame) (t : Spec.Term) : Exec → Prop
  | .ready f => Related w (f xs) t
  | .slow f => Closed t ∧ Runs w.ctx w (f go xs) (Gives (call w.ctx t []))

theorem stored (ht : Closed t) (h : Good w go xs (Gives (call w.ctx t [])) code) :
    Stored w go xs t code := by
  cases code with
  | slow => exact ⟨ht,h⟩
  | ready f =>
    simp only [Good, Stored] at *
    generalize f xs = c at *
    cases h with
    | none => exact related_dead ht
    | nat h => exact .known ht h
    | ctor a h => exact .record ht h a.length a.each

theorem Stored.use (h : Stored w go xs t code) {k : Closure → Action}
    (f : ∀ u c, Ext w u → Related u c t → Sim w.ctx u (k c) j) :
    Sim w.ctx w (code.stored go xs k) j := by
  cases code with
  | ready => exact f _ _ (.refl _) h
  | slow a =>
    obtain ⟨ht,h⟩ := h
    apply h
    intro u v b g hv hb
    cases hv with
    | nat => exact f _ _ g (.known ht (g.1 ▸ hb))
    | ctor a => exact f _ _ g (.record ht (g.1 ▸ hb) a.length a.each)
    | _ => exact .stuck

-- Projection frames are part of the compilation state.
inductive Want (ctx : Context) : Job → Projs → Spec.Value → Prop where
  | done {j : Job} {b : Spec.Value} (ok : Gives j b) : Want ctx j [] b
  | proj {j : Job} {c : Name} {fs : Terms} {info : ConstructorVal} {s : Name} {i : Nat} {ts : Terms} {ps : Projs} {t : Spec.Term} {b : Spec.Value}
      (ok : Gives j (.ctor c fs)) (found : ctx.env.find? c = some (.ctorInfo info))
      (ind : info.induct = s) (atField : fs[i]? = some t)
      (rest : Want ctx (call ctx t ts) ps b) : Want ctx j ((s,i,ts)::ps) b

variable {ps : Projs} {j' : Job}

theorem Want.nil (h : Want ctx j [] b) : Gives j b := by cases h; assumption

theorem Want.map (h : Want ctx j ps b) (f : ∀ a, Gives j a → Gives j' a) : Want ctx j' ps b := by
  cases h with
  | done g => exact .done (f _ g)
  | proj g e r i h => exact .proj (f _ g) e r i h

theorem Want.step (h : Want ctx (fun n =>
    Spec.step ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) t ts) ps b) :
    Want ctx (call ctx t ts) ps b := h.map fun _ g => .step g

theorem Want.project {s : Name} {i : Nat}
    (h : Want ctx (call ctx t []) ((s,i,ts)::ps) b) :
    Want ctx (call ctx (.proj s i t) ts) ps b := by
  cases h with
  | proj ok found ind atField rest =>
    apply rest.map
    rintro a ⟨m,hm⟩
    obtain ⟨k,hk⟩ := ok
    apply Gives.step
    refine ⟨max m k, fun n hn => ?_⟩
    simp only [call] at hk hm
    simp only [Spec.step, hk n (by omega), Spec.project, found, ind, atField,
      bind, Option.bind, guard, beq_self_eq_true, ↓reduceIte, pure, hm n (by omega)]


abbrev SlotsRel (w : World) (xs : Frame) (d : Nat) (labels : Terms) := Pair (Denotes w xs d labels)

inductive PathRel (w : World) (xs : Frame) (d : Nat) (labels : Terms) : Path → Projs → Prop where
  | nil : PathRel w xs d labels [] []
  | cons {s : Name} {i : Nat} {ys : Slots} {ts : Terms} {path : Path} {ps : Projs}
      (args : SlotsRel w xs d labels ys ts) (tail : PathRel w xs d labels path ps) :
      PathRel w xs d labels ((s,i,ys)::path) ((s,i,ts)::ps)

variable {path : Path}

theorem PathRel.weaken {xs' : Frame} (h : PathRel w xs d labels path ps)
    (g : Ext w u) (pref : ∃ cs, xs'.toList = xs.toList ++ cs) :
    PathRel u xs' d labels path ps := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.map fun r => r.weaken g pref (.inl ⟨rfl,rfl⟩)) ih

theorem fastCtor_ok {s c : Name} (e : Plan.project.FastCtor ctx s = some c) :
    ∃ info, ctx.env.find? c = some (.ctorInfo info) ∧ info.induct = s := by
  unfold Plan.project.FastCtor at e
  simp only [bind, Option.bind, pure, guard] at e
  repeat' first | split at e | contradiction
  cases e
  exact ⟨_, by assumption, by simp_all [failure]⟩

theorem Want.extend {name c : Name} {fs : Terms} {info : ConstructorVal} {i : Nat}
    (h : Want ctx j ps (.ctor c fs)) (found : ctx.env.find? c = some (.ctorInfo info))
    (ind : info.induct = name) (atField : fs[i]? = some t) (e : Gives (call ctx t []) b) :
    Want ctx j (ps ++ [(name,i,[])]) b := by
  induction ps generalizing j with
  | nil => exact .proj h.nil found ind atField (.done e)
  | cons _ ps ih =>
    cases h with
    | proj a f g r rest => exact .proj a f g r (ih rest)

theorem project_ok {s : Name} {i : Nat} {prev : Projs} (h : Good w go xs (Want w.ctx j prev) code) :
    Good w go xs (Want w.ctx j (prev ++ [(s,i,[])])) (Plan.project w.ctx s i code) := by
  unfold Plan.project
  split
  · exact stop
  rename_i e
  obtain ⟨info,found,ind⟩ := fastCtor_ok e
  intro k j' f
  apply h.run
  intro u v b g hv hb
  split <;> try exact .stuck
  rename_i c fs
  split <;> try exact .stuck
  rename_i eq
  simp at eq
  subst c
  split <;> try exact .stuck
  rename_i hi
  cases hv with
  | ctor args =>
    obtain ⟨_,hf,r⟩ := args.get hi
    have hg := demand_ok r
    rw [← g.1] at hg
    exact hg k j' fun z v' b' e hv' hvb => f z v' b' (g.trans e) hv' (hb.extend found ind hf hvb)

theorem finish_ok {prev : Projs} (h : Good w go xs (Want w.ctx j prev) code) (hp : PathRel w xs d labels path ps) :
    Good w go xs (Want w.ctx j (prev ++ ps)) (finish w.ctx path code) := by
  unfold finish
  split
  · cases hp; simpa using h
  · cases hp with | cons a tl => cases a; cases tl; exact project_ok h
  · exact stop

def Chosen (ctx : Context) (r : RecursorVal) (params rest : Terms)
    (ps : Projs) (v : Spec.Value) (b : Spec.Value) : Prop :=
  ∃ c fs rule, v = .ctor c fs ∧ r.rules.find? (·.ctor == c) = some rule ∧
    rule.nfields = fs.length ∧ Want ctx (call ctx (Spec.term rule.rhs) (params ++ fs ++ rest)) ps b

def Acc (w : World) (a : Closure) (ts : Terms) :=
  ∀ x y, ts = [x,y] → Related w a x

def RecValid (w : World) (sc : Scope) (labels : Terms) (go : RecCall) : Prop :=
  sc.depth ≠ 0 → ∀ r, w.ctx.env.find? sc.name = some (.recInfo r) →
    labels.length = r.getFirstIndexIdx ∧
    ∀ u v b a as, Ext w u → ValRel u v b → as.length = sc.extra →
      (∀ t ∈ as, Closed t) → Acc u a as →
      Runs w.ctx u (go v a) (Chosen w.ctx r labels [] [(``PProd,0,as)] b)

variable {sc : Scope} {more : Next}

theorem RecValid.ext (h : RecValid w sc labels go) (g : Ext w u) : RecValid u sc labels go := by
  intro d r e
  rw [← g.1] at e ⊢
  obtain ⟨hl,hh⟩ := h d r e
  exact ⟨hl,fun _ _ _ _ _ i => hh _ _ _ _ _ (g.trans i)⟩

def ValidNext (ctx : Context) (more : Next) : Prop :=
  ∀ {w xs sc labels go s ys path t ts ps}, w.ctx = ctx → RecValid w sc labels go →
    Denotes w xs sc.depth labels s t → SlotsRel w xs sc.depth labels ys ts →
    PathRel w xs sc.depth labels path ps →
    Good w go xs (Want ctx (call ctx t ts) ps) (more sc xs.size s ys path)

theorem slots_closed (h : SlotsRel w xs d labels ys ts) : ∀ t ∈ ts, Closed t := by
  induction h with
  | nil => simp
  | cons r _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact r.closed
    · exact ih _ h


def ReadOk (w : World) (go : RecCall) (xs : Frame) (code : Exec) (t : Spec.Term) : Prop :=
  ∀ u, Ext w u → Stored u go xs t code

theorem field_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    (r : Denotes w xs sc.depth labels s t) : ReadOk w go xs (field more sc xs.size s) t := by
  intro u e
  unfold field
  split
  · cases r with | field _ h => exact h.ext e
  · exact related_dead r.closed
  · apply stored r.closed
    have hc := ok e.1.symm (hg.ext e) (r.weaken (xs' := xs) e ⟨[], by simp⟩ (.inl ⟨rfl,rfl⟩)) .nil .nil
    rw [← e.1] at *
    exact hc.map fun _ h => h.nil

theorem ReadOk.use (h : ReadOk w go xs code t) (e : Ext w u) {k : Closure → Action}
    (f : ∀ z c, Ext u z → Related z c t → Sim w.ctx z (k c) j) :
    Sim w.ctx u (code.stored go xs k) j := by
  rw [e.1] at *
  exact (h u e).use f

theorem ReadOk.ready {f : Frame → Closure} (h : ReadOk w go xs (.ready f) t) :
    Related w (f xs) t := h w (.refl _)

theorem fields_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels ys ts) :
    Pair (ReadOk w go xs) (ys.map (field more sc xs.size)) ts := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (field_ok ok hg a) ih

theorem make_ok {fs : List Exec} (h : Pair (ReadOk w go xs) fs ts) (e : Ext w u)
    {k : Args → Action} (f : ∀ z cs, Ext u z → ArgsRel z cs ts → Sim w.ctx z (k cs) j) :
    Sim w.ctx u (make.loop go xs fs k) j := by
  induction h generalizing u k with
  | nil => exact f _ [] (.refl _) .nil
  | cons h _ ih =>
    rw [make.loop]
    apply h.use e
    intro z c ez r
    apply ih (e.trans ez)
    intro l cs el hs
    exact f l _ (ez.trans el) (.cons (r.ext el) hs)

theorem assemble_ok {fs : List Exec} {name : Name}
    (h : Pair (ReadOk w go xs) fs ts) (hp : p (.ctor name ts)) :
    Good w go xs p (assemble name fs) := by
  unfold assemble
  split
  · cases h; exact Output.ctor .nil hp
  · cases h with | cons a h =>
    cases h with | cons b h =>
    cases h with | cons c h =>
    cases h with | cons d h =>
    cases h with | cons e h =>
    cases h
    exact Output.ctor (.cons a.ready (.cons b.ready (.cons c.ready (.cons d.ready
      (.cons e.ready .nil))))) hp
  · intro k j f
    exact make_ok h (.refl _) fun u cs e r => f u _ _ e (.ctor r) hp

theorem discarded (w : World) (h : ∀ t ∈ ts, Closed t) :
    ArgsRel w (List.replicate ts.length dead) ts := by
  induction ts with
  | nil => exact .nil
  | cons a ts ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .cons (related_dead (h _ (by simp))) (ih fun t e => h _ (List.mem_cons_of_mem _ e))

theorem bundle_ok {name : Name} (h : ReadOk w go xs code t)
    (hc : ∀ t ∈ ts, Closed t) (hp : p (.ctor name (t::ts))) :
    Good w go xs p (bundle name code ts.length) := by
  intro k j f
  apply h.use (.refl _)
  exact fun u c e r => f u _ _ e (.ctor (.cons r (discarded u hc))) hp

theorem ctor_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    {name : Name} {info : ConstructorVal} (found : w.ctx.env.find? name = some (.ctorInfo info))
    (h : SlotsRel w xs sc.depth labels ys ts) (hp : PathRel w xs sc.depth labels path ps)
    (e : Gives j (.ctor name ts)) :
    Good w go xs (Want w.ctx j ps) (ctor more sc xs.size name info.induct ys path) := by
  cases hp with
  | nil =>
    simp only [ctor]
    split
    · cases h with
      | nil => exact stop
      | cons a h =>
        simp only [h.length]
        exact bundle_ok (field_ok ok hg a) (slots_closed h) (.done e)
    · exact assemble_ok (fields_ok ok hg h) (.done e)
  | cons a hp =>
    rw [ctor]
    split <;> try exact stop
    rename_i he
    split <;> try exact stop
    rename_i hi
    obtain ⟨_,atField,r⟩ := h.get hi
    exact (ok rfl hg r a hp).map fun _ hv => .proj e found (beq_iff_eq.mp he) atField hv


def Computes (ctx : Context) (op : Name) (x y : Spec.Term) (p : Result) : Prop :=
  ∀ n m, Gives (call ctx x []) (.nat n) → Gives (call ctx y []) (.nat m) →
    (op = ``Nat.ble → p (.ctor (if n ≤ m then ``Bool.true else ``Bool.false) [])) ∧
    (op = ``Nat.add → numBytes (n+m) ≤ ctx.maxBytes → p (.nat (n+m))) ∧
    (op = ``Nat.mul → numBytes (n*m) ≤ ctx.maxBytes → p (.nat (n*m)))

theorem checked_ok (n : Nat) (h : numBytes n ≤ w.ctx.maxBytes → p (.nat n)) :
    Output w p (checked w.ctx n) := by
  unfold checked
  split
  · exact .nat (h (by assumption))
  · exact .none

theorem raw_ok {x y : Spec.Term} {op : Name} {a b : Closure}
    (ho : Computes w.ctx op x y p) (ha : Related w a x) (hb : Related w b y) :
    Output w p (rawOp w.ctx op a b) := by
  unfold rawOp
  split
  · cases ha with | known _ hx =>
    cases hb with | known _ hy =>
    obtain ⟨le,add,mul⟩ := ho _ _ hx hy
    simp only [beq_iff_eq]
    split
    · exact .ctor .nil (le (by assumption))
    split
    · exact checked_ok _ (add (by assumption))
    split
    · exact checked_ok _ (mul (by assumption))
    · exact .none
  · exact .none

theorem op_ok {x y : Spec.Term} {op : Name} {a b : Exec}
    (ho : Computes w.ctx op x y p) (ha : ReadOk w go xs a x) (hb : ReadOk w go xs b y) :
    Good w go xs p (op2 w.ctx op a b) := by
  unfold op2
  split
  · exact raw_ok ho ha.ready hb.ready
  · intro k j f
    apply ha.use (.refl _)
    intro u c e r
    apply hb.use e
    intro z d g h
    have eq := (e.trans g).1
    have hh := raw_ok (w := z) (eq ▸ ho) (r.ext g) h
    rw [eq] at f ⊢
    exact hh.run k j fun l v b gl hv hp => f l v b ((e.trans g).trans gl) hv hp

theorem binary_ok (ctx : Context) (op : Name) (x y : Spec.Term) :
    Computes ctx op x y (Want ctx (call ctx (.const op 0) [x,y]) []) := by
  rintro n m ⟨i,hi⟩ ⟨j,hj⟩
  simp only [call] at hi hj
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    refine .done (.step ⟨max i j, fun k hk => ?_⟩)
    change Spec.binary (fun a b => Spec.bool (a ≤ b)) _ [x,y] = _
    simp [Spec.binary, hi k (by omega), hj k (by omega), Spec.bool]
  · rintro rfl h
    refine .done (.step ⟨max i j, fun k hk => ?_⟩)
    change Spec.binary (fun a b => Spec.numeral ctx.maxBytes (a+b)) _ [x,y] = _
    change Spec.numBytes (n+m) ≤ _ at h
    simp [Spec.binary, hi k (by omega), hj k (by omega), Spec.numeral,h]
  · rintro rfl h
    refine .done (.step ⟨max i j, fun k hk => ?_⟩)
    change Spec.binary (fun a b => Spec.numeral ctx.maxBytes (a*b)) _ [x,y] = _
    change Spec.numBytes (n*m) ≤ _ at h
    simp [Spec.binary, hi k (by omega), hj k (by omega), Spec.numeral,h]

theorem succ_ok (ctx : Context) (x : Spec.Term) :
    Computes ctx ``Nat.add x (.lit (.natVal 1)) (Want ctx (call ctx (.const ``Nat.succ 0) [x]) []) := by
  rintro n m ⟨i,hi⟩ ⟨j,hj⟩
  have hm : some (Spec.Value.nat 1) = some (.nat m) := hj (j+1) (by omega)
  cases hm
  refine ⟨by simp, fun _ h => .done (.step ⟨i, fun k hk => ?_⟩), by simp⟩
  change Spec.numBytes (n+1) ≤ _ at h
  simp only [call] at hi
  simp [Spec.step, Spec.constant, Spec.primitive?, hi k hk, Spec.numeral,h]

theorem equalNat_ok {x y : Spec.Term} {a b : Exec}
    (ha : ReadOk w go xs a x) (hb : ReadOk w go xs b y) :
    Good w go xs (Want w.ctx (call w.ctx (.const ``Nat.beq 0) [x,y]) []) (equalNat w.ctx a b) := by
  intro k j f
  apply ha.use (.refl _)
  intro u c e r
  apply hb.use e
  intro z d g h
  refine .operand (r.ext g) fun _ n h₁ hn => ?_
  refine .operand (h.ext h₁) fun _ m h₂ hm => ?_
  refine f _ _ _ (((e.trans g).trans h₁).trans h₂) (.ctor .nil) (.done (.step ?_))
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hm
  simp only [call] at hi hj
  refine ⟨max i j, fun l hl => ?_⟩
  change Spec.binary (fun a b => Spec.bool (a == b)) _ [x,y] = _
  simp [Spec.binary, hi l (by omega), hj l (by omega), Spec.bool]

theorem primitive_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels ys ts) (op : Name) :
    Good w go xs (Want w.ctx (call w.ctx (.const op 0) ts) []) (primitive w.ctx more sc xs.size op ys) := by
  unfold primitive
  dsimp only
  split
  · cases h; exact Output.nat (.done ⟨1, fun k hk => by cases k <;> first | rfl | omega⟩)
  · cases h with | cons a tl =>
    cases tl
    refine op_ok (succ_ok _ _) (field_ok ok hg a) ?_
    intro u _
    exact Related.known (fun _ _ => rfl) ⟨1,fun k hk => by cases k <;> first | rfl | omega⟩
  · cases h with | cons a tl =>
    cases tl with | cons b tl =>
    cases tl
    exact equalNat_ok (field_ok ok hg a) (field_ok ok hg b)
  · cases h with | cons a tl =>
    cases tl with | cons b tl =>
    cases tl
    exact op_ok (binary_ok _ _ _ _) (field_ok ok hg a) (field_ok ok hg b)
  · exact stop


theorem slots_of_args (xs : Frame) (h : ArgsRel w cs ts) :
    SlotsRel w (xs ++ cs.toArray) d labels (fields xs.size cs.length) ts := by
  refine Pair.ofGet (by simp [fields,h.length]) ?_
  intro i x hi
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [fields,List.getElem?_map] using hi : (List.range cs.length)[i]?.map (fun i => Slot.field (xs.size+i)) = some x)
  have hlt : i < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hj).choose
  have : j = i := by simpa [List.getElem?_eq_getElem,hlt] using hj.symm
  subst j
  obtain ⟨_,he,r⟩ := h.get (List.getElem?_eq_getElem hlt)
  refine ⟨_,he,.field (by simp [hlt]) ?_⟩
  simpa [fetch,hlt,Array.getElem_append_right] using r

variable {params rest : Slots} {r : RecursorVal}

theorem branch_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels params ts) (a : SlotsRel w xs sc.depth labels rest us)
    (hp : PathRel w xs sc.depth labels path ps) (hv : ValRel w v b) :
    Runs w.ctx w (fun k => Plan.branch (table more sc xs.size r params rest path) go xs k v)
      (Chosen w.ctx r ts us ps b) := by
  intro k j f
  cases hv <;> try exact .stuck
  case ctor name cs fs args =>
    simp only [Plan.branch,chooseAlt,table,index_eq,List.find?_map]
    change Sim w.ctx w (match (r.rules.find? (·.ctor == name)).map
        (alternative more sc xs.size params rest path) with
      | some alt => if cs.length == alt.arity then alt.run.get.2.run go (cs.foldl Array.push xs) k else .stuck
      | none => .stuck) _
    cases he : r.rules.find? (·.ctor == name) with
    | none => exact .stuck
    | some rule =>
      simp only [Option.map_some,alternative,Thunk.get]
      split <;> try exact .stuck
      rename_i hl
      rw [beq_iff_eq] at hl
      have pre : ∃ cs', (xs ++ cs.toArray).toList = xs.toList ++ cs' := ⟨cs, by simp⟩
      have hc := ok rfl hg (.term rule.rhs)
        (((h.map fun x => x.weaken (.refl _) pre (.inl ⟨rfl,rfl⟩)).append (slots_of_args xs args)).append
          (a.map fun x => x.weaken (.refl _) pre (.inl ⟨rfl,rfl⟩))) (hp.weaken (.refl _) pre)
      simp only [Array.size_append,List.size_toArray,hl] at hc
      rw [List.foldl_push_eq_append']
      exact hc.run k j fun u v b e hv h' =>
        f u v b e hv ⟨_,_,_,rfl,he,hl.symm.trans args.length,h'⟩

theorem switch_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels params ts) (a : SlotsRel w xs sc.depth labels rest us)
    (hp : PathRel w xs sc.depth labels path ps) (hm : Denotes w xs sc.depth labels s t)
    (major : Good w go xs (Gives (call w.ctx t [])) code)
    (step : ∀ b v, Gives (call w.ctx t []) b → Chosen w.ctx r ts us ps b v → p v) :
    Good w go xs p (switchOn s code (table more sc xs.size r params rest path)) := by
  have act : ∀ u v b, Ext w u → ValRel u v b → Gives (call w.ctx t []) b →
      Runs w.ctx u (fun k => Plan.branch (table more sc xs.size r params rest path) go xs k v) p := by
    intro u v b e hv hb
    have pre : ∃ cs, xs.toList = xs.toList ++ cs := ⟨[], by simp⟩
    have he := branch_ok (r := r) (show ValidNext u.ctx more by rw [← e.1]; exact @ok) (hg.ext e)
      (h.map fun x => x.weaken e pre (.inl ⟨rfl,rfl⟩))
      (a.map fun x => x.weaken e pre (.inl ⟨rfl,rfl⟩)) (hp.weaken e pre) hv
    rw [← e.1] at he
    exact he.map fun v => step _ v hb
  unfold switchOn
  split
  · intro k j f
    cases hm with | field hi r =>
    dsimp only
    split
    · rename_i he
      rw [he] at r
      cases r with
      | record _ hh len each =>
        exact act _ _ _ (.refl _) (.ctor (.ofPointwise len each)) hh k j f
    · exact .force r fun u v b e hv hb =>
        act u v b e hv hb k j fun z v' b' g => f z v' b' (e.trans g)
  · cases code with
    | slow =>
      intro k j f
      exact major.run _ j fun u v b e hv hb =>
        act u v b e hv hb k j fun z v' b' g => f z v' b' (e.trans g)
    | ready read =>
      intro k j f
      dsimp only
      simp only [Good] at major
      generalize read xs = c at major ⊢
      cases major with
      | ctor a h => exact act _ _ _ (.refl _) (.ctor a) h k j f
      | _ => exact .stuck

theorem mark_ok (h : SlotsRel w xs d labels params ts) (e : Ext w u) (a : Closure) :
    SlotsRel u (xs.push a) (d+1) ts (mark (d+1) params) ts := by
  apply Pair.ofGet (by simp [mark,h.length])
  intro i x hi
  simp only [mark,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add] at hi
  cases he : params[i]? with
  | none => rw [he] at hi; contradiction
  | some s =>
    rw [he] at hi
    cases hi
    obtain ⟨_,eq,r⟩ := h.get he
    exact ⟨_,eq,.marked (r.weaken e ⟨[a],by simp⟩ (.inr (Nat.lt_succ_self _))) (Nat.le_refl _) (fun _ => eq)⟩

theorem matches_ok (h : SlotsRel w xs d labels params ts) (len : labels.length = ts.length)
    (e : matchesScope d params) : labels = ts := by
  rw [matchesScope,List.all_eq_true] at e
  apply List.ext_getElem len
  intro i _ hi
  have hp := List.getElem?_eq_getElem (show i < params.length by rwa [h.length])
  obtain ⟨t,ht,r⟩ := h.get hp
  have hh := e _ (List.mk_mem_zipIdx_iff_getElem?.mpr hp)
  have hlt : i < params.length := by rwa [h.length]
  generalize params[i] = pp at hh r
  cases r <;> try contradiction
  case marked eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at hh
    rcases hh with ⟨rfl,rfl⟩
    rw [List.getElem?_eq_getElem hi] at ht
    simpa [List.getElem?_eq_getElem, len, hi, ← ht] using eq rfl

theorem bind_ok (h : ys.length = ts.length) (hc : ∀ t ∈ ts, Closed t) (ha : Acc w c ts) :
    SlotsRel w (xs.push c) d labels (Plan.bindings xs.size ys) ts := by
  unfold Plan.bindings
  split
  · rcases ts with _ | ⟨x, _ | ⟨y, _ | ⟨z,zs⟩⟩⟩ <;> try simp at h
    exact .cons (.field (by simp) (by simpa [fetch] using ha x y rfl))
      (.cons (.erased (hc y (by simp))) .nil)
  · apply Pair.ofGet (by simp [h])
    intro i x hi
    simp only [List.getElem?_map] at hi
    obtain ⟨_,he,rfl⟩ := Option.map_eq_some_iff.mp hi
    have hl := (List.getElem?_eq_some_iff.mp he).choose
    rw [h] at hl
    exact ⟨_,List.getElem?_eq_getElem hl,.erased (hc _ (List.getElem_mem hl))⟩

theorem acc_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels ys ts) (e : Ext w u) {k : Closure → Action}
    (f : ∀ z c, Ext u z → Acc z c ts → Sim w.ctx z (k c) j) :
    Sim w.ctx u ((accumulator more sc xs.size ys).stored go xs k) j := by
  unfold accumulator
  split
  · cases h with | cons a tl =>
    cases tl with | cons _ tl =>
    cases tl
    apply (field_ok ok hg a).use e
    intro z c g r
    exact f z c g (by intro x y he; cases he; exact r)
  · rename_i hn
    apply f u dead (.refl _)
    intro x y ht
    subst ts
    cases h with | cons _ tl =>
    cases tl with | cons _ tl =>
    cases tl
    exact False.elim (hn _ _ rfl)

theorem iterate_ok (ok : ValidNext w.ctx more) (h : SlotsRel w xs d labels params ts)
    {name : Name} (found : w.ctx.env.find? name = some (.recInfo r))
    (len : ts.length = r.getFirstIndexIdx) (args : Slots) (arity n : Nat) :
    let sc : Scope := ⟨d+1,name,arity,args.length⟩
    let alts := table more sc (xs.size+1) r (mark (d+1) params) []
      [(``PProd,0,Plan.bindings xs.size args)]
    RecValid w sc ts (iterate alts xs n) := by
  intro sc alts
  induction n with
  | zero =>
    intro _ r' e
    have : r = r' := by rw [found] at e; cases e; rfl
    subst r'
    exact ⟨len, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => .stuck⟩
  | succ n ih =>
    intro _ r' e
    have : r = r' := by rw [found] at e; cases e; rfl
    subst r'
    refine ⟨len, ?_⟩
    intro u v b a as g hv size hc ha
    have hm := mark_ok h g a
    have hb := branch_ok (r := r) (show ValidNext u.ctx more by rw [← g.1]; exact @ok)
      (ih.ext g) hm .nil (.cons (s := ``PProd) (i := 0) (bind_ok size.symm hc ha) .nil) hv
    rw [← g.1, Array.size_push] at hb
    exact hb


theorem recurse_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels ys us)
    (major : Good w go xs (Gives (call w.ctx t [])) code)
    {next : RecCall} {scope : Scope} {name : Name}
    (hn : RecValid w scope ts next) (hd : scope.depth ≠ 0)
    (en : scope.name = name) (found : w.ctx.env.find? name = some (.recInfo r))
    (len : scope.extra = ys.length)
    (step : ∀ b v, Gives (call w.ctx t []) b → Chosen w.ctx r ts [] [(``PProd,0,us)] b v → p v) :
    Runs w.ctx w (fun k => code.run go xs fun v =>
      (accumulator more sc xs.size ys).stored go xs fun c => next v c k) p := by
  intro k j f
  apply major.run
  intro u v b e hv hb
  apply acc_ok ok hg h e
  intro z c g hc
  have hh := (hn hd r (by rwa [en])).2 z v b c us (e.trans g) (hv.ext g)
    (len.trans h.length).symm (slots_closed h) hc
  exact hh k j fun z' v' b' g' hv' h' => f _ _ _ ((e.trans g).trans g') hv' (step _ _ hb h')

theorem again_eq (major acc : Exec) :
    again major acc = .slow fun go xs k => major.run go xs fun v => acc.stored go xs fun a => go v a k := by
  cases acc <;> rfl

theorem repeatOn_eq (major acc : Exec) (table : Builtin.Index Alt) :
    repeatOn major acc table = .slow fun go xs k =>
      major.run go xs fun v => acc.stored go xs fun a => iterate table xs 2048 v a k := by
  cases acc <;> rfl

variable {child : Next}

theorem loop_ok (ok : ValidNext w.ctx more) (small : ValidNext w.ctx child) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels params ts) (a : SlotsRel w xs sc.depth labels ys us)
    (hp : PathRel w xs sc.depth labels path ps)
    (major : Good w go xs (Gives (call w.ctx t [])) code)
    {name : Name} (arity : Nat) (found : w.ctx.env.find? name = some (.recInfo r))
    (len : ts.length = r.getFirstIndexIdx)
    (step : ∀ b v, Gives (call w.ctx t []) b → Chosen w.ctx r ts [] [(``PProd,0,us)] b v →
      Want w.ctx j [(``PProd,0,us)] v) :
    Good w go xs (Want w.ctx j ((``PProd,0,us)::ps))
      (Plan.loop w.ctx more child sc xs.size name arity r params code ys path) := by
  unfold Plan.loop
  dsimp only
  split
  · rename_i eq
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at eq
    obtain ⟨⟨⟨⟨en,_⟩,le⟩,hd⟩,hm⟩ := eq
    have e := matches_ok h ((hg hd r (by rwa [en])).1.trans len.symm) hm
    subst labels
    apply finish_ok (prev := [(``PProd,0,us)]) _ hp
    rw [again_eq]
    exact recurse_ok small hg a major hg hd en found le step
  · apply finish_ok (prev := [(``PProd,0,us)]) _ hp
    rw [repeatOn_eq]
    exact recurse_ok small hg a major (iterate_ok ok h found len ys arity 2048)
      (Nat.succ_ne_zero _) rfl found rfl step

theorem ctor_spec {name : Name} {arity : Nat} {info : ConstructorVal}
    (hn : Spec.primitive? ctx.env ctx.maxBytes name arity = none)
    (he : ctx.env.find? name = some (.ctorInfo info)) (hl : info.levelParams.length = arity)
    (hs : ts.length = info.numParams + info.numFields) :
    Gives (call ctx (.const name arity) ts) (.ctor name (ts.drop info.numParams)) := by
  apply Gives.step
  refine ⟨0,fun _ _ => ?_⟩
  change (ConstantInfo.ctorInfo info).levelParams.length = arity at hl
  simp [Spec.step,Spec.constant,hn,he,hl,hs,guard]

theorem unpack_ok (n : Nat) (hm : Denotes w xs d labels s t) (h : SlotsRel w xs d labels ys ts)
    {c : Name} {fs : Slots} (e : Plan.unpack w.ctx n s ys = some (c,fs)) :
    ∃ vs, Gives (call w.ctx t ts) (.ctor c vs) ∧ SlotsRel w xs d labels fs vs := by
  induction n generalizing t s ys ts with
  | zero => cases s <;> simp [Plan.unpack] at e
  | succ n ih =>
    cases hm <;> try (simp [Plan.unpack] at e; done)
    case node ls σ f hc env =>
      cases f <;> try (simp [Plan.unpack] at e; done)
      case app f a =>
        rw [Plan.unpack] at e
        obtain ⟨vs,hv,r⟩ := ih (Denotes.capture hc env f) (.cons (Denotes.capture hc env a) h) e
        exact ⟨vs,.step hv,r⟩
      case const name levels =>
        rw [Plan.unpack] at e
        cases he : w.ctx.env.find? name with
        | none => simp [he] at e
        | some info =>
          cases info <;> try (simp [he] at e; done)
          simp [he,guard] at e
          split at e <;> try contradiction
          rename_i cond
          obtain ⟨⟨hl,hn⟩,hs⟩ := cond
          cases e
          exact ⟨_,ctor_spec hn he hl (h.length.symm.trans hs),h.drop _⟩

theorem select_ok (ok : ValidNext w.ctx more) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels params ts) (a : SlotsRel w xs sc.depth labels rest us)
    (hp : PathRel w xs sc.depth labels path ps) (hm : Denotes w xs sc.depth labels s t)
    (major : Good w go xs (Gives (call w.ctx t [])) code)
    (step : ∀ b v, Gives (call w.ctx t []) b → Chosen w.ctx r ts us ps b v → p v) :
    Good w go xs p (Plan.select w.ctx more sc xs.size r params rest path s (fun _ => code)) := by
  unfold Plan.select
  split
  · exact switch_ok ok hg h a hp hm major step
  rename_i e
  obtain ⟨vs,g,fs⟩ := unpack_ok _ hm .nil e
  split <;> try exact stop
  rename_i hr
  split <;> try exact stop
  rename_i len
  exact (ok rfl hg (.term _) ((h.append fs).append a) hp).map fun _ hv =>
    step _ _ g ⟨_,_,_,rfl,hr,(beq_iff_eq.mp len).trans fs.length,hv⟩


theorem chosen_ok {name : Name} {arity : Nat} {b' : Spec.Value}
    (hn : Spec.primitive? ctx.env ctx.maxBytes name arity = none)
    (he : ctx.env.find? name = some (.recInfo r)) (hl : (ConstantInfo.recInfo r).levelParams.length = arity)
    (hi : (recInduct? ctx r).isSome) (ht : ts[r.getMajorIdx]? = some t)
    (hv : Gives (call ctx t []) b)
    (h : Chosen ctx r (ts.take r.getFirstIndexIdx) (ts.drop (r.getMajorIdx+1)) ps b b') :
    Want ctx (call ctx (.const name arity) ts) ps b' := by
  obtain ⟨c,fs,rule,rfl,hr,len,h⟩ := h
  unfold recInduct? at hi
  split at hi <;> try contradiction
  rename_i e
  split at hi <;> try contradiction
  rename_i hu
  split at hi <;> try contradiction
  rename_i hp
  apply h.map
  rintro a ⟨k,hk⟩
  obtain ⟨m,hm⟩ := hv
  simp only [call] at hk hm
  refine .step ⟨max k m, fun n h => ?_⟩
  simp [Spec.step,Spec.constant,hn,he,hl,Spec.recursor,ht,e,hu,hp,guard,hm n (by omega),
    Spec.unpack,Spec.branch,hr,len,-List.append_assoc,hk n (by omega)]

theorem inspectExpr_ok {e : Expr} {ls : Frame} {σ : Nat → Spec.Term}
    (hl : Locals w ls σ) (h : Related w c (Spec.read e 0 σ)) (r : RecursorVal) :
    Runs w.ctx w (inspectExpr (layouts w.ctx r) e ls c) (Gives (call w.ctx (Spec.read e 0 σ) [])) := by
  intro k j f
  simp only [inspectExpr,layouts,List.find?_map,Function.comp_def]
  split <;> try exact .force h f
  rename_i name us he
  cases eq : r.rules.find? (fun rule => rule.ctor == name) with
  | none => exact .force h f
  | some rule =>
    have hn := List.find?_some eq
    simp only [beq_iff_eq] at hn
    simp only [Option.map_some,hn]
    split <;> try exact .force h f
    rename_i hu
    simp only [Option.some.injEq,Prod.mk.injEq] at hu
    split <;> try exact .force h f
    rename_i ha
    simp only [Bool.and_eq_true,beq_iff_eq] at ha
    obtain ⟨_,rfl,hh⟩ := hu
    rw [ha.1,ha.2] at hh
    obtain ⟨_,hs,_,hg⟩ := Literal.constructor hl he hh
    exact f _ _ _ (.refl _) (.ctor hs) hg

theorem inspectMajor_ok (r : RecursorVal) (h : Denotes w xs d labels s t)
    (ok : Good w go xs (Gives (call w.ctx t [])) code) :
    Good w go xs (Gives (call w.ctx t [])) (inspectMajor w.ctx r s code) := by
  unfold inspectMajor
  split <;> try exact ok
  cases h with | field _ h =>
  intro k j f
  dsimp only
  split
  · rename_i e
    rw [e] at h ⊢
    cases h with | expr hs hb => exact inspectExpr_ok ⟨hs,hb⟩ (.expr hs hb) r k j f
  · rename_i e
    rw [e] at h ⊢
    cases h with | shared key nested body =>
      cases body with | expr hs hb => exact inspectExpr_ok ⟨hs,hb⟩ (.shared key nested (.expr hs hb)) r k j f
  · exact demand_ok h k j f

theorem dispatch_ok (ok : ValidNext w.ctx more) (small : ValidNext w.ctx child) (hg : RecValid w sc labels go)
    (h : SlotsRel w xs sc.depth labels ys ts) (hp : PathRel w xs sc.depth labels path ps)
    {name : Name} {arity : Nat}
    (hn : Spec.primitive? w.ctx.env w.ctx.maxBytes name arity = none)
    (he : w.ctx.env.find? name = some (.recInfo r))
    (hl : (ConstantInfo.recInfo r).levelParams.length = arity)
    (hi : (recInduct? w.ctx r).isSome) :
    Good w go xs (Want w.ctx (call w.ctx (.const name arity) ts) ps)
      (Plan.dispatch w.ctx more child sc xs.size name arity r ys path) := by
  unfold Plan.dispatch
  split <;> try exact stop
  rename_i em
  obtain ⟨_,ht,hm⟩ := h.get em
  have major := (ok rfl hg hm .nil .nil).map (q := Gives _) fun _ g => g.nil
  dsimp only
  split
  · split <;> try exact stop
    rename_i e
    simp only [Bool.and_eq_true,beq_iff_eq,h.length] at e
    cases hp with | cons a hp =>
    have childOk := (small rfl hg hm .nil .nil).map (q := Gives _) fun _ g => g.nil
    apply loop_ok ok small hg (h.take _) a hp (inspectMajor_ok r hm childOk) arity he
    · simp [e.2,e.1]
    · intro b v g hb
      apply chosen_ok hn he hl hi ht g
      rwa [List.drop_eq_nil_of_le (Nat.le_of_eq e.2)]
  · exact select_ok ok hg (h.take _) (h.drop _) hp hm major fun _ _ => chosen_ok hn he hl hi ht

theorem resume_ok (n : Nat) {act : Action} (h : Sim ctx w act j) :
    Runs ctx w (fun k => resume k n act) (Gives j) := by
  induction n generalizing w act with
  | zero => exact fun _ _ _ => .stuck
  | succ n ih =>
    intro k j' f
    cases h with
    | done r g => exact f _ _ _ (.refl _) r g
    | force r next =>
      exact .force r fun u v b e hv hb => ih (next u v b e hv hb) k j' fun z v' b' g =>
        f z v' b' (e.trans g)
    | delay t next =>
      exact .delay t fun i e => ih (next i e) k j' fun z v b g =>
        f z v b ((Ext.add e t).trans g)
    | _ => exact .stuck

def ValidCompare (ctx : Context) (cmp : Compare) :=
  ∀ {op w cs ts}, cmp.get = some op → ArgsRel w cs ts →
    Sim ctx w (op cs) (call ctx (.const ``Ord.compare 1) ts)

variable {cmp : Compare}

theorem order_ok (hc : ValidCompare w.ctx cmp) {i x y : Nat} {ty : Slot}
    (h : SlotsRel w xs d labels [ty, .field i, .field x, .field y] ts) :
    Good w go xs (Want w.ctx (call w.ctx (.const ``Ord.compare 1) ts) []) (order cmp i x y) := by
  cases h with | cons a h =>
  cases h with | cons b h =>
  cases h with | cons c h =>
  cases h with | cons d h =>
  cases h
  cases b with | field _ b =>
  cases c with | field _ c =>
  cases d with | field _ d =>
  intro k j f
  dsimp only
  split <;> try exact .stuck
  rename_i e
  exact resume_ok 8 (hc e (.cons (related_dead a.closed) (.cons b (.cons c (.cons d .nil)))))
    k j fun u v b g r h => f u v b g r (.done h)


variable {fork : Nat → Next}

theorem constant_ok (ok : ValidNext w.ctx more) (hf : ∀ i, ValidNext w.ctx (fork i)) (hg : RecValid w sc labels go)
    (hc : ValidCompare w.ctx cmp)
    (h : SlotsRel w xs sc.depth labels ys ts) (hp : PathRel w xs sc.depth labels path ps)
    (name : Name) (arity : Nat) :
    Good w go xs (Want w.ctx (call w.ctx (.const name arity) ts) ps)
      (Plan.constant w.ctx cmp more fork sc xs.size name arity ys path) := by
  unfold Plan.constant
  split
  · rename_i e
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨rfl,rfl⟩ := e
    split <;> try exact stop
    cases hp
    exact order_ok hc h
  split
  · split <;> try exact stop
    rename_i e
    simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at e
    obtain ⟨rfl,rfl⟩ := e
    cases hp
    exact primitive_ok (hf 2) hg h name
  rename_i hn
  split <;> try exact stop
  rename_i info he
  split <;> try exact stop
  rename_i hl
  simp at hl
  cases info <;> try exact stop
  case defnInfo defn =>
    dsimp only
    split <;> try exact stop
    rename_i hs
    exact (ok rfl hg (.term defn.value) h hp).map fun _ hv =>
      hv.map fun _ g => .step (by simpa only [Spec.step,Spec.constant,hn,he,hl,bind,Option.bind,
        guard,beq_self_eq_true,↓reduceIte,pure,hs] using g)
  case ctorInfo info =>
    dsimp only
    split <;> try exact stop
    rename_i len
    exact ctor_ok (by split <;> first | exact hf _ | exact @ok) hg he (h.drop info.numParams) hp
      (ctor_spec hn he hl (h.length.symm.trans (beq_iff_eq.mp len)))
  case recInfo r =>
    dsimp only
    split <;> try exact stop
    exact dispatch_ok ok (hf 2) hg h hp hn he hl (by assumption)

theorem step_ok (ok : ValidNext ctx more) (hf : ∀ i, ValidNext ctx (fork i)) (hc : ValidCompare ctx cmp) :
    ValidNext ctx (Plan.step ctx cmp more fork) := by
  intro w xs sc labels go s ys path t ts ps eq hg r h hp
  subst ctx
  cases r with
  | erased => exact stop
  | marked r => exact ok rfl hg r h hp
  | field hi r =>
    rw [Plan.step]
    split <;> try exact stop
    rename_i e
    have := List.isEmpty_iff.mp e
    subst ys
    cases h
    simpa using finish_ok (code := load _) (prev := []) (go := go)
      (j := call w.ctx _ []) (Good.map (code := load _) (p := Gives _) (demand_ok r) fun _ => .done) hp
  | node hc' env =>
    rename_i ls σ e
    cases e <;> try exact stop
    case app f a =>
      exact (ok rfl hg (Denotes.capture hc' env f)
        (.cons (Denotes.capture hc' env a) h) hp).map fun _ g => .step g
    case lam _ _ body _ =>
      cases h with
      | nil => exact stop
      | cons a h => exact (ok rfl hg (Denotes.bind hc' env a body) h hp).map fun _ g => .step g
    case letE _ _ x b _ =>
      exact (ok rfl hg (Denotes.bind hc' env (Denotes.capture hc' env x) b) h hp).map fun _ g => .step g
    case proj s i x =>
      exact (ok rfl hg (Denotes.capture hc' env x) .nil (.cons (s := s) (i := i) h hp)).map fun _ g =>
        g.project
    case const c us => exact constant_ok ok hf hg hc h hp c us.length
    case lit l =>
      cases l <;> try exact stop
      rw [Plan.step]
      split <;> try exact stop
      rename_i e
      simp only [Bool.and_eq_true,List.isEmpty_iff] at e
      obtain ⟨rfl,rfl⟩ := e
      cases h
      cases hp
      exact Output.nat (.done ⟨1,fun k hk => by cases k <;> first | rfl | omega⟩)

theorem compile_ok (hc : ValidCompare ctx cmp) (n budget : Nat) :
    ValidNext ctx (compile ctx cmp n budget) := by
  induction n generalizing budget with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact stop
  | succ n ih =>
    cases budget with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact stop
    | succ b => exact step_ok (ih _) (fun _ => ih _) hc

theorem plan_ok (hc : ValidCompare w.ctx cmp) (h : ArgsRel w cs ts)
    {name : Name} {arity : Nat} {op : Args → Action} (e : plan? w.ctx cmp name arity = some op) :
    Sim w.ctx w (op cs) (call w.ctx (.const name arity) ts) := by
  unfold plan? at e
  simp only [bind,Option.bind,pure,guard] at e
  repeat' first | split at e | contradiction
  cases e
  unfold applyPlan
  split <;> try exact .stuck
  rename_i len
  rw [← beq_iff_eq.mp len]
  have args : SlotsRel w cs.toArray 0 [] (fields 0 cs.length) ts := by
    simpa using slots_of_args (d := 0) (labels := []) #[] h
  have g : RecValid w ⟨0,.anonymous,0,0⟩ [] (fun _ _ _ => .stuck) := by
    intro hn; exact False.elim (hn rfl)
  have he := compile_ok hc 2048 16384 rfl g (.term (.const name (List.replicate arity .zero))) args .nil
  simp only [List.size_toArray,Spec.term,Spec.read,List.length_replicate] at he
  exact he.run _ _ fun _ _ _ _ r a => .done r a.nil

end Lean.Kernel.Nbe.Soundness.PlanProof
