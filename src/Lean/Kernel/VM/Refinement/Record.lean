/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
For an ordinary constructor the VM drops the parameters and retains
the fields. The representation records the correspondence of each field,
including erased proofs.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {Γ : List Slot} {ρ : Locals}
  {env xs : Array Value} {s : Store} {n ind : Name} {args : Array Code}
  {i tag start k : Nat} {types : FieldTypes} {es : List Expr} {e : Expr}

def FieldTypes.drop : FieldTypes → Nat → FieldTypes
  | ts, 0 => ts
  | .nil, _ => .nil
  | .cons _ ts, n+1 | .method _ _ ts, n+1 | .saturated _ _ ts, n+1 => ts.drop n

def FieldTypes.get? : FieldTypes → Nat → Option ScalarType
  | .nil, _ => none
  | .cons a _, 0 => some a
  | .method .., 0 | .saturated .., 0 => none
  | .cons _ ts, n+1 | .method _ _ ts, n+1 | .saturated _ _ ts, n+1 => ts.get? n

def FieldTypes.saturated? : FieldTypes → Nat → Option (FieldTypes × ScalarType)
  | .nil, _ | .cons .., 0 | .method .., 0 => none
  | .saturated args ret _, 0 => some (args, ret)
  | .cons _ ts, n+1 | .method _ _ ts, n+1 | .saturated _ _ ts, n+1 => ts.saturated? n

theorem FieldTypes.reps_saturated {as : FieldTypes} {ret : ScalarType}
    (h : types.saturated? i = some (as, ret)) :
    (types.reps c)[i]? = some (SaturatedRep c (as.reps c) (ret.rep c)) := by
  induction i generalizing types with
  | zero =>
    cases types with
    | nil | cons | method => contradiction
    | saturated => cases h; rfl
  | succ i ih =>
    cases types with
    | nil => contradiction
    | cons _ tl | method _ _ tl | saturated _ _ tl => exact ih (types := tl) h

def FieldTypes.method? : FieldTypes → Nat → Option (FieldTypes × MethodResult)
  | .nil, _ | .cons .., 0 | .saturated .., 0 => none
  | .method args ret _, 0 => some (args, ret)
  | .cons _ ts, n+1 | .method _ _ ts, n+1 | .saturated _ _ ts, n+1 => ts.method? n

theorem FieldTypes.reps_method {as : FieldTypes} {ret : MethodResult}
    (h : types.method? i = some (as, ret)) :
    (types.reps c)[i]? = some (FunctionRep c (as.reps c) (ret.rep c)) := by
  induction i generalizing types with
  | zero =>
    cases types with
    | nil | cons | saturated => contradiction
    | method => cases h; rfl
  | succ i ih =>
    cases types with
    | nil => contradiction
    | cons _ tl | method _ _ tl | saturated _ _ tl => exact ih (types := tl) h

theorem FieldTypes.reps_drop (c : Context) (types : FieldTypes) (start : Nat) :
    (types.drop start).reps c = (types.reps c).drop start := by
  induction start generalizing types with
  | zero => cases types <;> rfl
  | succ i ih => cases types with
    | nil => rfl
    | cons _ tl | method _ _ tl | saturated _ _ tl => exact ih tl

theorem FieldTypes.reps_get {ty : ScalarType} (h : types.get? i = some ty) :
    (types.reps c)[i]? = some (ty.rep c) := by
  induction i generalizing types with
  | zero =>
    cases types with
    | nil => contradiction
    | cons hd tl => cases h; rfl
    | method | saturated => contradiction
  | succ i ih =>
    cases types with
    | nil => contradiction
    | cons _ tl | method _ _ tl | saturated _ _ tl => exact ih (types := tl) h

variable {ps : List (ValueRep c)} {vs : List Value} {us : List Spec.Term}

theorem RecordFields.drop (h : RecordFields c ps vs us) (start : Nat) :
    RecordFields c (ps.drop start) (vs.drop start) (us.drop start) := by
  induction h generalizing start with
  | nil => simp; exact .nil
  | cons closed head rest ih =>
    cases start with
    | zero => exact .cons closed head rest
    | succ i => exact ih i

theorem RecordFields.get {P : ValueRep c} (h : RecordFields c ps vs us) (slot : ps[i]? = some P) :
    ∃ v t, vs[i]? = some v ∧ us[i]? = some t ∧ ∀ s, P.holds (v,s) t := by
  induction h generalizing i with
  | nil => simp at slot
  | cons _ head rest ih =>
    cases i with
    | zero => cases slot; exact ⟨_, _, rfl, rfl, head⟩
    | succ i => exact ih (i := i) slot

theorem Strict.extract (strict : Strict xs) (start : Nat) : Strict (xs.extract start xs.size) := by
  intro i j
  simp only [getElem!_def, Array.getElem?_extract]
  by_cases ok : i < min xs.size xs.size - start
  · rw [ite_eq_left ok]
    simpa only [getElem!_def] using strict (start + i) j
  · rw [ite_eq_right ok]
    intro h
    contradiction

inductive Components (c : Context) (p : Program) (Γ : List Slot) :
    FieldTypes → List Code → List Expr → Prop where
  | adapt {src dst xs es} (source : Components c p Γ src xs es) (same : Cases.count src = Cases.count dst)
      (convert : ∀ {vs us}, RecordFields c (src.reps c) vs us → RecordFields c (dst.reps c) vs us) :
      Components c p Γ dst xs es
  | nil : Components c p Γ .nil [] []
  | cons {ty types x e xs es} (head : NatCode c p Γ x e ty) (rest : Components c p Γ types xs es) :
      Components c p Γ (.cons ty types) (x::xs) (e::es)

  | entry {all types x e xs es} {slot : Slot} {field : ValueRep c}
      (size : Cases.count all = Cases.count types + 1)
      (layout : all.reps c = field :: types.reps c)
      (capture : ∀ {v : Value} {s : Store} {t}, (slot.rep c p).holds (v,s) t →
        (∀ i, v ≠ .thunk i) ∧ ∀ u, field.holds (v,u) t)
      (head : Parameter c p Γ x e slot) (rest : Components c p Γ types xs es) :
      Components c p Γ all (x::xs) (e::es)

theorem FunctionRep.ofMethod {args : FieldTypes} {out : MethodResult} {v : Value} {t : Spec.Term}
    (program : c.program = some p)
    (fn : ((Slot.method args out).rep c p).holds (v,s) t) :
    ∀ u, (FunctionRep c (args.reps c) (out.rep c)).holds (v,u) t := by
  intro u
  refine ⟨fn.1.1,?_⟩
  intro q h
  cases Option.some.inj (program.symm.trans h)
  rw [reps_length]
  exact fn

theorem Components.method {args : FieldTypes} {ret : MethodResult} {x : Code} {xs : List Code}
    (program : c.program = some p) (head : Parameter c p Γ x e (.method args ret))
    (rest : Components c p Γ types xs es) : Components c p Γ (.method args ret types) (x::xs) (e::es) :=
  .entry (slot := .method args ret) (field := FunctionRep c (args.reps c) (ret.rep c)) rfl rfl
    (fun h => ⟨h.1.1,FunctionRep.ofMethod (args := args) (out := ret) program h⟩) head rest

theorem Components.saturated {args : FieldTypes} {ret : ScalarType} {x : Code} {xs : List Code}
    (program : c.program = some p) (head : Parameter c p Γ x e (.saturated args ret))
    (rest : Components c p Γ types xs es) : Components c p Γ (.saturated args ret types) (x::xs) (e::es) := by
  refine .entry (field := SaturatedRep c (args.reps c) (ret.rep c)) rfl rfl ?_ head rest
  intro v s t h
  refine ⟨h.1, fun _ => ⟨h.1,?_⟩⟩
  intro q hq
  cases Option.some.inj (program.symm.trans hq)
  exact h

theorem Components.arguments {inputs : List Code} {post : Array Value → Store → Prop}
    (items : Components c p Γ types inputs es)
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ)
    (valid : Produced p s.constants s.memo) (strict : Strict xs)
    (next : ∀ (vs : List Value) (u : Store), Produced p u.constants u.memo →
      vs.length = es.length → Strict ⟨xs.toList ++ vs⟩ →
      RecordFields c (types.reps c) vs (es.map ρ.read) → post ⟨xs.toList ++ vs⟩ u) :
    Arguments p env post s xs inputs := by
  induction items generalizing xs s with
  | adapt _ _ convert ih =>
    apply ih valid strict
    exact fun vs u ok len strict args => next vs u ok len strict (convert args)
  | nil =>
    apply Arguments.nil
    simpa using next [] s valid rfl (by simpa) .nil
  | cons head _ ih =>
    apply Arguments.scalar (head.ready limit slots) valid strict
    intro v u prev hs hv
    apply ih prev hs
    intro vs w ok len fields cells
    simpa using next (v :: vs) w ok (by simpa) (by simpa using fields) (.cons (ρ.read_closed _) (ScalarType.restate hv) cells)

  | @entry all types x e xs es slot field _ layout capture head _ ih =>
    rw [layout] at next
    refine Arguments.cons (R := Remember p (slot.rep c p)) (term := ρ.read e) ?_ ?_
    · intro s' d eq
      apply head.sound limit slots
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rwa [eq]
    intro v u hv
    apply ih hv.2 (strict.push (capture hv.1).1)
    intro vs w ok len fields cells
    have item := (capture hv.1).2
    simpa using next (v :: vs) w ok (by simpa) (by simpa using fields) (.cons (ρ.read_closed _) item cells)

structure RecordLayout (c : Context) (p : Program) (i : Nat) (n : Name)
    (k tag start count : Nat) (erased : Nat := 0) : Prop where
  bound : i < p.decls.size
  op : p.decls[i]!.op = .ctor tag start
  name : p.decls[i]!.name = n
  len : p.decls[i]!.arity = count
  prim : Spec.primitive? c.env c.limit n k = none
  source : ∃ info, c.env.find? n = some (.ctorInfo info) ∧ info.levelParams.length = k ∧
    info.numParams = start + erased ∧ start + info.numFields = count

theorem RecordLayout.linkWith {erased : List Spec.Term}
    (h : RecordLayout c p i n k tag start us.length erased.length) :
    CtorLink c p i n k tag start (us.take start) (us.drop start) erased := by
  obtain ⟨info, lookup, arity, size, len⟩ := h.source
  have le : start ≤ us.length := by omega
  refine ⟨h.bound, h.op, h.name, ?_, ?_, h.prim, info, lookup, arity, size, ?_⟩ <;>
    simp [h.len, Nat.min_eq_left le] <;> omega

theorem RecordLayout.link (h : RecordLayout c p i n k tag start us.length) :
    CtorLink c p i n k tag start (us.take start) (us.drop start) :=
  h.linkWith

def recordFields (c : Context) (p : Program) (types : FieldTypes) : Fields :=
  fun vs s ts => Produced p s.constants s.memo ∧ Strict vs ∧ RecordFields c (types.reps c) vs.toList ts

theorem NatCode.recordWith (erased : List Expr)
    (site : ∀ ρ : Locals, ρ.read e = apps (.const n k) ((erased ++ es).map ρ.read))
    (link : RecordLayout c p i n k tag start es.length erased.length) (ne : es.length ≠ 0)
    (items : Components c p Γ types args.toList es) :
    NatCode c p Γ (.call i args) e (.record n tag (types.drop start)) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  rw [site ρ,List.map_append]
  have layout : RecordLayout c p i n k tag start (es.map ρ.read).length (erased.map ρ.read).length := by simpa
  have len : ((es.map ρ.read).take start).length + ((es.map ρ.read).drop start).length = es.length := by
    simp only [← List.length_append, List.take_append_drop, List.length_map]
  have values : Arguments p env (fun vs u => vs.size = es.length ∧
      recordFields c p (types.drop start) (vs.extract start vs.size) (countCall u i)
        ((es.map ρ.read).drop start)) (debit s) #[] args.toList := by
    apply items.arguments (s := debit s) limit slots valid Strict.empty
    intro vs u prev size strict result
    simp only [List.nil_append] at strict ⊢
    refine ⟨size, ?_, strict.extract start, ?_⟩
    · rwa [countCall_constants, countCall_memo]
    · rw [FieldTypes.reps_drop, Array.toList_extract, List.extract_eq_take_drop]
      change RecordFields _ _ (((vs.drop start).take (vs.length-start))) _
      rw [← List.length_drop, List.take_length]
      exact result.drop start
  rw [← len] at values
  have result := Realizes.ctor (d := d) (fields := recordFields c p (types.drop start))
    layout.linkWith (by rw [len]; exact ne) values (by
      intro vs u i j k fields thunk
      exact False.elim (fields.2.1 i j thunk))
  rw [List.take_append_drop] at result
  intro live
  obtain ⟨ts, ret, vs, eq, after, _, fields⟩ := result live
  exact ⟨.inl ⟨vs, eq, ts, ret, fields⟩, after⟩

theorem NatCode.record (site : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (link : RecordLayout c p i n k tag start es.length) (ne : es.length ≠ 0)
    (items : Components c p Γ types args.toList es) :
    NatCode c p Γ (.call i args) e (.record n tag (types.drop start)) :=
  NatCode.recordWith [] site link ne items

def Projects (c : Context) (ind : Name) (i : Nat) (src ty : ScalarType) : Prop :=
  ∀ (v : Value) (s : Store) (t : Spec.Term), (src.rep c).holds (v,s) t →
    (∃ n k vs, v = .ctor n k vs ∧
      (ty.rep c).holds (vs[i]?.getD (.stuck ind),s) (.proj ind i t)) ∨
    ∃ reason, v = .stuck reason

theorem Projects.record {ty : ScalarType} {info : ConstructorVal}
    (lookup : c.env.find? n = some (.ctorInfo info)) (htype : info.induct = ind)
    (slot : types.get? i = some ty) : Projects c ind i (.record n tag types) ty := by
  intro v s t h
  rcases h with ⟨vs, eq, ts, ret, cells⟩ | blocked
  · refine .inl ⟨n,tag,vs,eq,?_⟩
    obtain ⟨w, a, value, term, rep⟩ := cells.get (FieldTypes.reps_get slot)
    rw [Array.getElem?_toList] at value
    simp only [value, Option.getD_some]
    exact (ty.rep c).expand (Reduces.proj ret lookup htype term) (rep _)
  · exact .inr blocked

theorem NatCode.proj {src ty : ScalarType} {x : Code}
    (fields : ∀ reason, p.fields? ind (.stuck reason) = none)
    (field : Projects c ind i src ty) (obj : DemandCode c p Γ x e src) :
    NatCode c p Γ (.proj ind i x) (.proj ind i e) ty := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  simp only [exposeSlot_demand]
  apply Realizes.tick
  refine Realizes.bind (obj.sound limit slots d _ valid) ?_ ?_
  · intro v
    split
    · exact .pure _
    · split <;> exact .pure _
  intro v u hv _
  obtain ⟨h, prev⟩ := hv
  rcases field v u _ h with ⟨_,_,vs,rfl,good⟩ | ⟨_,rfl⟩
  · exact ⟨good,prev⟩
  · simp only [fields]
    exact ⟨ty.stuck _ _ _ _, prev⟩

end Lean.Kernel.VM.Refinement
