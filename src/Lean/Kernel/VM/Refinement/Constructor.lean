/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
Constructor parameters disappear from both representations. In a strict
field a suspended recursive call can be replaced by its result. The
invariant on the remaining fields must survive this update.
-/

namespace Lean.Kernel.VM.Refinement

variable {c : Context} {p : Program} {s : Store} {n : Name} {fields : Fields}
  {d i k tag start mask : Nat} {xs env : Array Value} {params fs erased : List Spec.Term}
  {args : Array Code}

def StableFields (p : Program) (start mask : Nat) (inv : Array Value → Store → Prop) :=
  ∀ (vs : Array Value) (s : Store) i j d, inv vs s →
    vs[i]! = .thunk j → mask.testBit (start+i) = false →
    let out := force p d (.thunk j) s
    out.2.left ≠ 0 → inv (vs.set! i out.1) out.2

theorem Realizes.strict {inv : Array Value → Store → Prop}
    (init : inv (xs.extract start xs.size) s) (step : StableFields p start mask inv) :
    let out := strictFields p d mask xs start s
    out.2.left ≠ 0 → inv out.1 out.2 := by
  rw [strictFields.eq_def]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ k =>
    have extract : (if start == 0 then xs else xs.extract start xs.size) =
        xs.extract start xs.size := by
      split
      · rename_i h
        simp [beq_iff_eq.mp h]
      · rfl
    simp only [extract, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    generalize xs.extract start xs.size = vs at init ⊢
    generalize List.range' _ _ _ = indices
    induction indices generalizing vs s with
    | nil => exact fun _ => init
    | cons i indices ih =>
      rw [List.forIn_cons]
      cases entry : vs[i]! <;> try exact ih vs init
      rename_i j
      cases bit : mask.testBit (start+i) with
      | true => exact ih vs init
      | false =>
        intro live
        simp only [ite_true, Bool.not_false, bind_eq] at live ⊢
        apply ih _ _ live
        apply step vs s i j k init entry bit
        refine NoRefuel.start (NoRefuel.forInList ?_) live
        intro j vs
        repeat' first | exact NoRefuel.pure _ | exact NoRefuel.bind (.force _ _ _) (fun _ => .pure _)
                      | split

-- Source-only parameters do not occupy argument slots in the VM.
structure CtorLink (c : Context) (p : Program) (i : Nat) (n : Name)
    (k tag start : Nat) (params fs : List Spec.Term) (erased : List Spec.Term := []) : Prop where
  bound : i < p.decls.size
  op : p.decls[i]!.op = .ctor tag start
  name : p.decls[i]!.name = n
  len : p.decls[i]!.arity = params.length + fs.length
  skip : params.length = start
  prim : Spec.primitive? c.env c.limit n k = none
  source : ∃ info, c.env.find? n = some (.ctorInfo info) ∧ info.levelParams.length = k ∧
    info.numParams = start + erased.length ∧ info.numFields = fs.length

variable {P : ValueRep c}

theorem CtorLink.returns (link : CtorLink c p i n k tag start params fs erased) :
    Returns c (apps (.const n k) (erased ++ (params ++ fs))) [] (.ctor n fs) := by
  obtain ⟨info, lookup, arity, hp, hf⟩ := link.source
  rw [← List.append_assoc]
  exact Returns.ctor link.prim lookup arity (by rw [List.length_append,link.skip,hp,Nat.add_comm]) hf.symm

theorem invoke_ctor (bound : i < p.decls.size) (entry : p.decls[i]!.op = .ctor tag start) :
    invoke p (d+1) i xs s =
      (do let vs ← strictFields p d p.decls[i]!.lazyMask xs start
          pure (.ctor p.decls[i]!.name tag vs) : EvalM Value) (countCall s i) := by
  rw [invoke.eq_def]
  simp only [entry_eq p _ i bound, entry, get_bind_eq, countCall]
  split <;> rfl

theorem ready_eq {vs : Array Value} (ready : readyFields? start xs = some vs) :
    strictFields p (d+1) mask xs start s = (vs,s) := by
  rw [strictFields.eq_def]
  have extract : (if start == 0 then xs else xs.extract start xs.size) =
      xs.extract start xs.size := by
    split
    · rename_i h
      simp [beq_iff_eq.mp h]
    · rfl
  simp only [extract, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rw [readyFields_eq] at ready
  dsimp only at ready
  split at ready
  · rename_i h
    cases ready
    generalize xs.extract start xs.size = vs at h ⊢
    have ok : ∀ i, i < vs.size → ¬(vs[i]! matches .thunk ..) := by
      intro i hi
      have u := Array.all_eq_true.mp h i hi
      rw [getElem!_pos vs i hi]
      cases eq : vs[i] <;> simp [eq, Value.ready] at u ⊢
    generalize indices : List.range' _ _ _ = is
    have lt : ∀ i ∈ is, i < vs.size := by
      subst is
      intro i hi
      simp [Std.Legacy.Range.size] at hi
      omega
    clear indices
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.forIn_cons]
      have notThunk := ok i (lt i (by simp))
      have tail := ih (fun j hj => lt j (by simp [hj]))
      cases entry : vs[i]! <;> try exact tail
      rw [entry] at notThunk
      exact False.elim (notThunk rfl)
  · cases ready

theorem packCtor_eq (bound : i < p.decls.size) (entry : p.decls[i]!.op = .ctor tag start)
    (ne : p.decls[i]!.arity ≠ 0) (quiet : s.calls.isEmpty) :
    packCtor p.decls[i]! tag start d xs (call p d i xs) s = call p d i xs s := by
  simp only [packCtor, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  split
  · rename_i h
    obtain ⟨le,len⟩ := h
    cases ready : readyFields? start xs with
    | none => rfl
    | some fields =>
      obtain ⟨k,rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3,by omega⟩
      rw [call.eq_def]
      simp only [entry_eq p _ i bound, ignore_get, len, bne_iff_ne, ite_eq_left ne, Nat.lt_irrefl, gt_iff_lt, ite_false]
      rw [invoke_ctor bound entry,bind_eq,ready_eq ready]
      simp [countCall,quiet]
  · rfl


theorem finish_ctor {test : Prop} [Decidable test] (bound : i < p.decls.size)
    (entry : p.decls[i]!.op = .ctor tag start) (ne : p.decls[i]!.arity ≠ 0) :
    (if test ∧ s.calls.isEmpty then packCtor p.decls[i]! tag start d xs (call p d i xs)
      else call p d i xs) s = call p d i xs s := by
  split
  · rename_i h; exact packCtor_eq bound entry ne h.2
  · rfl

theorem Realizes.invokeCtor (link : CtorLink c p i n k tag start params fs erased)
    (init : fields (xs.extract start xs.size) (countCall s i) fs)
    (step : StableFields p start p.decls[i]!.lazyMask (fun vs s' => fields vs s' fs)) :
    Realizes (Constructor c n tag fields) s (invoke p d i xs) (apps (.const n k) (erased ++ (params ++ fs))) := by
  cases d with
  | zero =>
    rw [invoke.eq_def]
    exact fun live => False.elim (live rfl)
  | succ d =>
    intro live
    rw [invoke_ctor link.bound link.op, bind_eq] at live ⊢
    rw [link.name]
    exact ⟨fs, link.returns, _, rfl, Realizes.strict (d := d) init step live⟩

theorem Realizes.callSaturated (bound : i < p.decls.size) (arity : p.decls[i]!.arity = xs.size) (ne : xs.size ≠ 0)
    {t : Spec.Term} (body : ∀ k, Realizes P s (invoke p k i xs) t) :
    Realizes P s (call p d i xs) t := by
  rw [call.eq_def]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ d =>
    simp [entry_eq p _ i bound, ignore_get, arity, ne]
    exact body d

theorem Realizes.callCtor (link : CtorLink c p i n k tag start params fs erased)
    (arity : xs.size = params.length + fs.length) (ne : xs.size ≠ 0)
    (init : fields (xs.extract start xs.size) (countCall s i) fs)
    (step : StableFields p start p.decls[i]!.lazyMask (fun vs s' => fields vs s' fs)) :
    Realizes (Constructor c n tag fields) s (call p d i xs) (apps (.const n k) (erased ++ (params ++ fs))) :=
  Realizes.callSaturated link.bound (link.len.trans arity.symm) ne (fun _ => Realizes.invokeCtor link init step)


theorem Realizes.ctor (link : CtorLink c p i n k tag start params fs erased)
    (ne : params.length + fs.length ≠ 0)
    (values : Arguments p env (fun vs s' => vs.size = params.length + fs.length ∧
      fields (vs.extract start vs.size) (countCall s' i) fs) (debit s) #[] args.toList)
    (step : StableFields p start p.decls[i]!.lazyMask (fun vs s' => fields vs s' fs)) :
    Realizes (Constructor c n tag fields) s (eval p (d+1) env (.call i args))
      (apps (.const n k) (erased ++ (params ++ fs))) := by
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i link.bound, link.op, link.len, beq_iff_eq, ne, Bool.and_eq_true, and_false, ite_false,
    bind_eq, show ∀ s, (get : EvalM Store) s = (s,s) from fun _ => rfl] at live ⊢
  rw [finish_ctor link.bound link.op (by rwa [link.len])] at live ⊢
  obtain ⟨len, init⟩ := Realizes.evalArgs (d := d) values ((NoRefuel.call _ _ _ _).start live)
  exact Realizes.callCtor link len (len ▸ ne) init step live

theorem strictFields_empty :
    strictFields p (d+1) mask #[] 0 = pure #[] := by
  rw [strictFields.eq_def]
  simp [Std.Legacy.Range.forIn_eq_forIn_range']

def NullaryCtor (c : Context) (n : Name) (tag : Nat) : ValueRep c :=
  Constructor c n tag (fun vs _ fs => vs = #[] ∧ fs = [])

theorem Realizes.nullaryCtor (link : CtorLink c p i n k tag 0 [] [] erased)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (NullaryCtor c n tag)) s (eval p d env (.call i #[])) (apps (.const n k) erased) := by
  refine Realizes.constant valid ⟨link.bound, link.len⟩ ?_ (fun _ _ _ h _ => h)
  intro k s' ok
  cases k with
  | zero =>
    rw [invoke.eq_def]
    exact fun live => False.elim (live rfl)
  | succ k =>
    intro live
    rw [invoke_ctor link.bound link.op, bind_eq] at live ⊢
    cases k with
    | zero =>
      rw [strictFields.eq_def] at live
      exact False.elim (live rfl)
    | succ k =>
      rw [strictFields_empty, link.name]
      exact ⟨⟨[], by simpa using link.returns, #[], rfl, rfl, rfl⟩,
        show Produced p (countCall s' i).constants (countCall s' i).memo by rwa [countCall_constants, countCall_memo]⟩

end Lean.Kernel.VM.Refinement
