module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LiveVars
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
import all Verif.VerifiedLcnfImpure.Base.LiveVars
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LiveVars
public import Verif.VerifiedLcnfImpure.Base.DependsOn
import all Verif.VerifiedLcnfImpure.Base.DependsOn
import all Lean.Compiler.LCNF.Basic
import all Lean.Expr
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdSet
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-!
`Code.isFVarLiveIn c x` returns whether `x` is read by `c` or by the bodies of the join points that
`c` jumps to (`LReads`), given the bodies `env` of the join points in scope as the local context
records them. With `Code.ReadIn.lreads`, a `false` result means that `c` does not read `x` in the
sense of `Code.ReadIn`.
-/

set_option experimental.vcgen true

open Std.WP Lean.Order

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseProof

open Sem

/-- The join points in scope with their bodies, the innermost first. -/
abbrev JEnv := List (FVarId × Code .impure)

/-- The body of `j` in `env`, with the join points in scope at its declaration. -/
def JEnv.find? : JEnv → FVarId → Option (Code .impure × JEnv)
  | [], _ => none
  | (i, b) :: E, j => if i = j then some (b, E) else JEnv.find? E j

/-- The join points of `env` and the binders of their bodies. -/
def JEnv.vars : JEnv → List FVarId
  | [] => []
  | (i, b) :: E => i :: (Code.binders b ++ JEnv.vars E)

/-- A join point is recorded in `lctx` as it is. -/
def Code.HeadJpIn (lctx : LCtx) : Code .impure → Prop
  | .jp decl _ => (lctx.funDecls .impure)[decl.fvarId]? = some decl
  | _ => True

/-- The join points of `c` are recorded in `lctx` as they are. -/
abbrev Code.JpsIn (lctx : LCtx) : Code .impure → Prop := Code.All (Code.HeadJpIn lctx)

abbrev Alts.JpsIn (lctx : LCtx) : List (Alt .impure) → Prop := Alts.All (Code.HeadJpIn lctx)

/-- `c` is checked by `isFVarLiveIn` in the join point environment `env`. -/
structure CodeOk (lctx : LCtx) (env : JEnv) (c : Code .impure) : Prop where
  noRC : Code.NoRC c
  jps : Code.JpsIn lctx c
  inScope : ∀ y, Code.jfv c y → y ∈ env.map (·.1)
  nodup : (Code.binders c ++ env.vars).Nodup

/-- The join points of `env` are recorded in `lctx` with their bodies. -/
def JEnv.Ok (lctx : LCtx) : JEnv → Prop
  | [] => True
  | (i, b) :: E =>
    (∃ d, (lctx.funDecls .impure)[i]? = some d ∧ d.value = b) ∧ CodeOk lctx E b
      ∧ i ∉ Code.binders b ++ JEnv.vars E ∧ JEnv.Ok lctx E

/-- `c` reads `x`, possibly through the bodies of the join points of `env` it jumps to. -/
inductive LReads (x : FVarId) : JEnv → Code .impure → Prop
  | let_dep {env decl k} : decl.dependsOn {x} = true → LReads x env (.let decl k)
  | let_k {env decl k} : LReads x env k → LReads x env (.let decl k)
  | letValues_arg {env ps f as k h} : as.any (·.dependsOn {x}) = true → LReads x env (.letValues ps f as k h)
  | letValues_k {env ps f as k h} : LReads x env k → LReads x env (.letValues ps f as k h)
  | jp_val {env decl k} : LReads x env decl.value → LReads x env (.jp decl k)
  | jp_k {env decl k} : LReads x ((decl.fvarId, decl.value) :: env) k → LReads x env (.jp decl k)
  | jmp_arg {env j as} : as.any (·.dependsOn {x}) = true → LReads x env (.jmp j as)
  | jmp_body {env j as b E} : env.find? j = some (b, E) → LReads x E b → LReads x env (.jmp j as)
  | cases_discr {env cs} : cs.discr = x → LReads x env (.cases cs)
  | cases_alt {env cs a} : a ∈ cs.alts → LReads x env a.getCode → LReads x env (.cases cs)
  | ret {env} : LReads x env (.return x)
  | returnValues_arg {env as h} : as.any (·.dependsOn {x}) = true → LReads x env (.returnValues as h)
  | sset_x {env i o z ty k h} : LReads x env (.sset x i o z ty k h)
  | sset_z {env y i o ty k h} : LReads x env (.sset y i o x ty k h)
  | sset_k {env y i o z ty k h} : LReads x env k → LReads x env (.sset y i o z ty k h)
  | uset_x {env i z k h} : LReads x env (.uset x i z k h)
  | uset_z {env y i k h} : LReads x env (.uset y i x k h)
  | uset_k {env y i z k h} : LReads x env k → LReads x env (.uset y i z k h)

/-! ## Join point environments -/

theorem JEnv.find?_cons (i j : FVarId) (b : Code .impure) (E : JEnv)
    : JEnv.find? ((i, b) :: E) j = if i = j then some (b, E) else JEnv.find? E j :=
  rfl

theorem JEnv.find?_mem
    {env : JEnv} {j : FVarId} {b : Code .impure} {E : JEnv} (h : env.find? j = some (b, E))
    : j ∈ env.map (·.1) := by
  induction env with
  | nil => simp [JEnv.find?] at h
  | cons e env ih =>
    rcases e with ⟨i, b'⟩
    rw [JEnv.find?_cons] at h
    split at h
    · subst_vars; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem JEnv.find?_of_mem {env : JEnv} {j : FVarId} (h : j ∈ env.map (·.1))
    : ∃ b E, env.find? j = some (b, E) := by
  induction env with
  | nil => simp at h
  | cons e env ih =>
    rcases e with ⟨i, b'⟩
    rw [JEnv.find?_cons]
    by_cases hij : i = j
    · simp [hij]
    · grind

theorem JEnv.keys_sub_vars {env : JEnv} {j : FVarId} (h : j ∈ env.map (·.1)) : j ∈ env.vars := by
  induction env with
  | nil => simp at h
  | cons e env ih =>
    rcases e with ⟨i, b'⟩
    simp only [List.map_cons, List.mem_cons] at h
    simp only [JEnv.vars, List.mem_cons, List.mem_append]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (.inr (ih h))

theorem JEnv.Ok.nodup {lctx : LCtx} : ∀ {env : JEnv}, JEnv.Ok lctx env → env.vars.Nodup
  | [], _ => List.nodup_nil
  | (_, _) :: _, ⟨_, hc, hi, _⟩ => List.nodup_cons.2 ⟨hi, hc.nodup⟩

/-- An entry of a well-formed environment and the variables after it. -/
theorem JEnv.Ok.find? {lctx : LCtx}
    : ∀ {env : JEnv} {i : FVarId} {b : Code .impure} {E : JEnv},
      JEnv.Ok lctx env → env.find? i = some (b, E)
        → (∃ d, (lctx.funDecls .impure)[i]? = some d ∧ d.value = b) ∧ CodeOk lctx E b
          ∧ JEnv.Ok lctx E ∧ (∀ y, y ∈ i :: (Code.binders b ++ E.vars) → y ∈ env.vars)
          ∧ ∀ j b' E',
            j ∈ i :: (Code.binders b ++ E.vars) → env.find? j = some (b', E')
              → (j = i ∧ b' = b ∧ E' = E) ∨ E.find? j = some (b', E')
  | [], _, _, _, _, h => by simp [JEnv.find?] at h
  | (i', b'') :: env, i, b, E, ⟨hd, hc, hi, he⟩, h => by
    rw [JEnv.find?_cons] at h
    split at h
    · cases h
      subst_vars
      refine ⟨hd, hc, he, fun y hy => by simpa [JEnv.vars] using hy, ?_⟩
      intro j b' E' hj hf
      rw [JEnv.find?_cons] at hf
      split at hf
      · cases hf; exact .inl ⟨(‹_› : _ = _).symm, rfl, rfl⟩
      · right; exact hf
    · have ih := JEnv.Ok.find? he h
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun y hy => ?_, ?_⟩
      · simp only [JEnv.vars, List.mem_cons, List.mem_append]
        exact .inr (.inr (ih.2.2.2.1 y hy))
      · intro j b' E' hj hf
        rw [JEnv.find?_cons] at hf
        split at hf
        · subst_vars
          exact absurd (List.mem_append_right _ (ih.2.2.2.1 _ hj)) hi
        · exact ih.2.2.2.2 j b' E' hj hf

theorem JEnv.Ok.find?_fresh {lctx : LCtx}
    : ∀ {env : JEnv} {i : FVarId} {b : Code .impure} {E : JEnv},
      JEnv.Ok lctx env → env.find? i = some (b, E) → i ∉ Code.binders b ++ E.vars
  | [], _, _, _, _, h => by simp [JEnv.find?] at h
  | (i', b'') :: env, i, b, E, ⟨_, _, hi, he⟩, h => by
    rw [JEnv.find?_cons] at h
    split at h
    · cases h; subst_vars; exact hi
    · exact JEnv.Ok.find?_fresh he h

theorem JEnv.Ok.find?_suffix {lctx : LCtx}
    : ∀ {env : JEnv} {i : FVarId} {b : Code .impure} {E : JEnv},
      JEnv.Ok lctx env → env.find? i = some (b, E) → ∀ j, j ∈ E.vars → env.find? j = E.find? j
  | [], _, _, _, _, h, _, _ => by simp [JEnv.find?] at h
  | (i', b'') :: env, i, b, E, ⟨_, hc, hi, he⟩, h, j, hj => by
    rw [JEnv.find?_cons] at h
    split at h
    · cases h
      have hne : i' ≠ j := by rintro rfl; exact hi (List.mem_append_right _ hj)
      simp only [JEnv.find?_cons, hne, ↓ reduceIte]
    · have hvars := (JEnv.Ok.find? he h).2.2.2.1
      have hne : i' ≠ j := by grind
      simp only [JEnv.find?_cons, hne, ↓ reduceIte]
      exact JEnv.Ok.find?_suffix he h j hj

/-! ## `CodeOk` of subterms -/

theorem Code.jpsIn_cases (lctx : LCtx) (cs : Cases .impure)
    : Code.JpsIn lctx (.cases cs) ↔ ∀ a ∈ cs.alts, Code.JpsIn lctx a.getCode :=
  (Code.all_cases ..).trans (and_iff_right trivial)

theorem Code.jpsIn_jp (lctx : LCtx) (decl : FunDecl .impure) (k : Code .impure)
    : Code.JpsIn lctx (.jp decl k)
      ↔ (lctx.funDecls .impure)[decl.fvarId]? = some decl ∧ Code.JpsIn lctx decl.value
        ∧ Code.JpsIn lctx k :=
  Code.all_jp ..

theorem CodeOk.cont
    {lctx : LCtx} {env : JEnv} {c k : Code .impure} (h : CodeOk lctx env c)
    (hall : ∀ P, Code.All P c → Code.All P k) (hf : ∀ y, Code.jfv k y → Code.jfv c y)
    (hb : Code.binders k = Code.binders c ∨ ∃ x, Code.binders c = x :: Code.binders k)
    : CodeOk lctx env k where
  noRC := hall _ h.noRC
  jps := hall _ h.jps
  inScope y hy := h.inScope y (hf y hy)
  nodup := by
    rcases hb with hb | ⟨x, hb⟩
    · rw [hb]; exact h.nodup
    · have := h.nodup; rw [hb] at this; exact (List.nodup_cons.1 this).2

theorem CodeOk.alt
    {lctx : LCtx} {env : JEnv} {cs : Cases .impure} (h : CodeOk lctx env (.cases cs))
    {a : Alt .impure} (ha : a ∈ cs.alts)
    : CodeOk lctx env a.getCode where
  noRC := (Code.noRC_cases cs).1 h.noRC a ha
  jps := (Code.jpsIn_cases lctx cs).1 h.jps a ha
  inScope y hy := h.inScope y ((Code.jfv_cases cs y).2 ⟨a, ha, hy⟩)
  nodup := List.Nodup.sublist ((Code.binders_sublist_of_mem ha).append_right _) h.nodup

theorem CodeOk.jp_value
    {lctx : LCtx} {env : JEnv} {decl : FunDecl .impure} {k : Code .impure}
    (h : CodeOk lctx env (.jp decl k))
    : CodeOk lctx env decl.value where
  noRC := ((Code.noRC_jp decl k).1 h.noRC).1
  jps := ((Code.jpsIn_jp lctx decl k).1 h.jps).2.1
  inScope y hy := h.inScope y ((Code.jfv_jp decl k y).2 (.inl hy))
  nodup := by
    have := h.nodup
    rw [Code.binders_jp] at this
    refine List.Nodup.sublist ?_ this
    simp only [List.cons_append, List.append_assoc]
    exact List.Sublist.cons _
      (((List.sublist_append_right _ _).append_left _).trans (List.sublist_append_right _ _))

theorem CodeOk.jp_push
    {lctx : LCtx} {env : JEnv} {decl : FunDecl .impure} {k : Code .impure}
    (h : CodeOk lctx env (.jp decl k)) (he : JEnv.Ok lctx env)
    : JEnv.Ok lctx ((decl.fvarId, decl.value) :: env)
      ∧ CodeOk lctx ((decl.fvarId, decl.value) :: env) k := by
  have hn := h.nodup
  rw [Code.binders_jp] at hn
  have hj := (Code.jpsIn_jp lctx decl k).1 h.jps
  refine ⟨⟨⟨decl, hj.1, rfl⟩, h.jp_value, ?_, he⟩, ?_⟩
  · intro hm
    simp only [List.cons_append, List.append_assoc, List.nodup_cons, List.mem_append] at hn
    simp only [List.mem_append] at hm
    rcases hm with hm | hm
    · exact hn.1 (.inr (.inl hm))
    · exact hn.1 (.inr (.inr (.inr hm)))
  · refine ⟨((Code.noRC_jp decl k).1 h.noRC).2, hj.2.2, fun y hy => ?_, ?_⟩
    · by_cases hyj : y = decl.fvarId
      · simp [hyj]
      · exact List.mem_cons_of_mem _ (h.inScope y ((Code.jfv_jp decl k y).2 (.inr ⟨hyj, hy⟩)))
    · simp only [JEnv.vars]
      have hp
          : (Code.binders k ++ decl.fvarId :: (Code.binders decl.value ++ env.vars)).Perm
            (decl.fvarId :: (Code.binders decl.value ++ Code.binders k ++ env.vars)) := by
        grind
      refine hp.nodup_iff.2 (List.Nodup.sublist ?_ hn)
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons_cons _ (List.sublist_append_right _ _)

/-! ## Reads -/

theorem contains_singleton (x y : FVarId)
    : Std.TreeSet.contains ({x} : FVarIdSet) y = (y == x) := by
  rw [show ({x} : FVarIdSet) = (∅ : FVarIdSet).insert x from rfl]
  rw [FVarIdSet.contains_insert, FVarIdSet.contains_empty, Bool.or_false]

theorem orM_app (a b : ReaderT FVarIdSet Id Bool) (s : FVarIdSet)
    : (a <||> b) s = (a s || b s) := by
  cases h : a s <;> simp [orM, bind, ReaderT.bind, h, pure] <;> rfl

theorem read_pure_app {α} (g : FVarIdSet → α) (s : FVarIdSet)
    : ((read : ReaderT FVarIdSet Id FVarIdSet) >>= fun t => pure (g t)) s = g s :=
  rfl

theorem map_read_app {α} (g : FVarIdSet → α) (s : FVarIdSet)
    : (g <$> (read : ReaderT FVarIdSet Id FVarIdSet)) s = g s :=
  rfl

theorem list_anyM_app
    (f : Arg .impure → ReaderT FVarIdSet Id Bool) (l : List (Arg .impure)) (s : FVarIdSet)
    : (l.anyM f) s = l.any (fun a => f a s) := by
  induction l with
  | nil => simp only [List.anyM_nil]; rfl
  | cons a l ih =>
    simp only [List.anyM_cons, List.any_cons]
    cases h : f a s
    · simp only [Bool.false_or, ← ih]
      show (f a >>= _) s = _
      simp only [bind, ReaderT.bind, h]
      rfl
    · simp only [Bool.true_or]; show (f a >>= _) s = _; simp only [bind, ReaderT.bind, h]; rfl

theorem anyM_app
    (f : Arg .impure → ReaderT FVarIdSet Id Bool) (as : Array (Arg .impure)) (s : FVarIdSet)
    : (as.anyM f : ReaderT FVarIdSet Id Bool) s = as.any (fun a => f a s) := by
  rw [← Array.anyM_toList, list_anyM_app, Array.any_toList]

private theorem fvar_mem_any {x : FVarId} {as : Array (Arg .impure)} (h : Arg.fvar x ∈ as)
    : (as.any fun a => argDepOn a {x}) = true := by
  rw [Array.any_eq_true]
  obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.1 h
  exact ⟨i, hi, by rw [he]; simp [argDepOn, fvarDepOn, map_read_app, contains_singleton]⟩

theorem LetValue.fv_dependsOn {v : LetValue .impure} {x : FVarId} (h : LetValue.fv v x)
    : v.dependsOn {x} = true := by
  cases v <;> simp only [LetValue.fv] at h
    <;> simp only [LetValue.dependsOn, letValueDepOn, fvarDepOn, orM_app, anyM_app, read_pure_app,
      Bool.or_eq_true, contains_singleton, beq_iff_eq]
    <;> first | exact h.symm | exact fvar_mem_any h | exact h.imp Eq.symm fvar_mem_any

theorem LetDecl.fv_dependsOn {decl : LetDecl .impure} {x : FVarId} (h : LetValue.fv decl.value x)
    : decl.dependsOn {x} = true := by
  rcases decl with ⟨y, n, t, v⟩
  simp only [LetDecl.dependsOn, LetDecl.depOn, orM_app, Bool.or_eq_true]
  exact .inr (LetValue.fv_dependsOn h)

/-- The join point reads `JL` are among the reads of the bodies of `env`. -/
def JLEnv (x : FVarId) (JL : FVarId → FVarId → Prop) (env : JEnv) : Prop :=
  ∀ j, JL j x → ∃ b E, env.find? j = some (b, E) ∧ LReads x E b

mutual

theorem Code.ReadIn.lreads {x : FVarId}
    : ∀ (c : Code .impure) {JL : FVarId → FVarId → Prop} {env : JEnv},
      JLEnv x JL env → Code.ReadIn JL c x → LReads x env c
  | .let decl k, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h
    rcases h with h | ⟨-, h⟩
    · exact .let_dep (LetDecl.fv_dependsOn h)
    · exact .let_k (Code.ReadIn.lreads k hJ h)
  | .letValues ps f as k _, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h
    rcases h with h | ⟨-, h⟩
    · refine .letValues_arg ?_
      rw [Array.any_eq_true]
      obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.1 h
      exact ⟨
        i,
        hi,
        by rw [he]; simp [Arg.dependsOn, argDepOn, fvarDepOn, map_read_app, contains_singleton]
      ⟩
    · exact .letValues_k (Code.ReadIn.lreads k hJ h)
  | .jp ⟨j, n, ps, t, b⟩ k, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h
    refine .jp_k (Code.ReadIn.lreads k (fun j' hj' => ?_) h)
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte] at hj'
      exact ⟨
        b,
        env,
        by simp [JEnv.find?_cons, FunDecl.fvarId, FunDecl.value, hj],
        Code.ReadIn.lreads b hJ hj'.1
      ⟩
    · simp only [hj, ↓ reduceIte] at hj'
      obtain ⟨b', E, hf, hr⟩ := hJ j' hj'
      exact ⟨b', E, by simp [JEnv.find?_cons, FunDecl.fvarId, Ne.symm hj, hf], hr⟩
  | .jmp j as, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h
    rcases h with h | h
    · obtain ⟨b, E, hf, hr⟩ := hJ j h
      exact .jmp_body hf hr
    · refine .jmp_arg ?_
      rw [Array.any_eq_true]
      obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.1 h
      exact ⟨
        i,
        hi,
        by rw [he]; simp [Arg.dependsOn, argDepOn, fvarDepOn, map_read_app, contains_singleton]
      ⟩
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h
    rcases h with rfl | h
    · exact .cases_discr rfl
    · obtain ⟨a, ha, hr⟩ := Alts.ReadIn.lreads alts hJ h
      exact .cases_alt (cs := ⟨tn, rt, d, ⟨alts⟩⟩) (by simpa [Cases.alts] using ha) hr
  | .return y, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h; subst h; exact .ret
  | .returnValues as _, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h
    refine .returnValues_arg ?_
    rw [Array.any_eq_true]
    obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.1 h
    exact ⟨
      i,
      hi,
      by rw [he]; simp [Arg.dependsOn, argDepOn, fvarDepOn, map_read_app, contains_singleton]
    ⟩
  | .sset y i o z ty k hh, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h
    rcases h with rfl | rfl | h
    · exact .sset_x
    · exact .sset_z
    · exact .sset_k (Code.ReadIn.lreads k hJ h)
  | .uset y i z k hh, JL, env, hJ, h => by
    simp only [Code.ReadIn] at h
    rcases h with rfl | rfl | h
    · exact .uset_x
    · exact .uset_z
    · exact .uset_k (Code.ReadIn.lreads k hJ h)
  | .unreach _, _, _, _, h
  | .oset .., _, _, _, h
  | .setTag .., _, _, _, h
  | .inc .., _, _, _, h
  | .dec .., _, _, _, h
  | .del .., _, _, _, h
  | .fun .., _, _, _, h => by
    simp only [Code.ReadIn] at h

theorem Alts.ReadIn.lreads {x : FVarId}
    : ∀ (alts : List (Alt .impure)) {JL : FVarId → FVarId → Prop} {env : JEnv},
      JLEnv x JL env → Alts.ReadIn JL alts x → ∃ a ∈ alts, LReads x env a.getCode
  | [], _, _, _, h => by simp only [Alts.ReadIn] at h
  | .ctorAlt _ k _ :: alts, JL, env, hJ, h
  | .default k :: alts, JL, env, hJ, h
  | .alt _ _ k _ :: alts, JL, env, hJ, h => by
    simp only [Alts.ReadIn] at h
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self, Code.ReadIn.lreads k hJ h⟩
    · obtain ⟨a, ha, hr⟩ := Alts.ReadIn.lreads alts hJ h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

end

end Lean.Compiler.LCNF.ResetReuseProof

end

namespace Lean.Compiler.LCNF.ResetReuseProof

open Sem

/-! ## The search -/

abbrev GAssn : Type := Context → State → CompilerM.Context → CompilerM.State → Prop

/-- The bodies of the visited join points of `env` do not read `x`. -/
def Done (x : FVarId) (env : JEnv) (V : FVarIdHashSet) : Prop :=
  ∀ j, V.contains j = true → ∀ b E, env.find? j = some (b, E) → ¬ LReads x E b

def GoPre (x : FVarId) (s₀ : CompilerM.State) (env : JEnv) (V : FVarIdHashSet) : GAssn :=
  fun r st _ s => s = s₀ ∧ r.targetSet = {x} ∧ st.visitedJps = V ∧ Done x env V

def GoPost (x : FVarId) (s₀ : CompilerM.State) (env : JEnv) (V : FVarIdHashSet) (c : Code .impure)
    : Bool → GAssn := fun b r st _ s =>
  s = s₀ ∧ r.targetSet = {x} ∧ (b = true → LReads x env c)
    ∧ (b = false
      → ¬ LReads x env c ∧ Done x env st.visitedJps
        ∧ ∀ j,
          st.visitedJps.contains j = true → V.contains j = true ∨ j ∈ env.vars ∨ j ∈ Code.binders c)

theorem List.disjoint_of_nodup_append'
    {l₁ l₂ : List FVarId} (h : (l₁ ++ l₂).Nodup) {a : FVarId} (h₁ : a ∈ l₁) (h₂ : a ∈ l₂)
    : False :=
  (List.nodup_append.1 h).2.2 a h₁ a h₂ rfl

theorem Done.push
    {x : FVarId} {env : JEnv} {W : FVarIdHashSet} {j : FVarId} {b : Code .impure}
    (hd : Done x env W) (hb : ¬ LReads x env b)
    : Done x ((j, b) :: env) (W.insert j) := by
  intro j' hj' b' E' hf
  rw [JEnv.find?_cons] at hf
  split at hf
  · cases hf; exact hb
  · rw [FVarIdHashSet.contains_insert] at hj'
    simp only [Bool.or_eq_true, beq_iff_eq] at hj'
    exact hd j' (hj'.resolve_left (Ne.symm ‹_›)) b' E' hf

theorem Done.pop
    {x : FVarId} {env : JEnv} {W : FVarIdHashSet} {j : FVarId} {b : Code .impure}
    (hd : Done x ((j, b) :: env) W) (hj : j ∉ env.map (·.1))
    : Done x env W := by
  intro j' hj' b' E' hf
  refine hd j' hj' b' E' ?_
  rw [JEnv.find?_cons, ite_eq_right_iff.2]
  exact hf
  rintro rfl
  exact absurd (JEnv.find?_mem hf) hj

theorem LReads.let_iff {x : FVarId} {env : JEnv} {decl : LetDecl .impure} {k : Code .impure}
    : LReads x env (.let decl k) ↔ decl.dependsOn {x} = true ∨ LReads x env k := ⟨
  fun h => by
    cases h with
    | let_dep h => exact .inl h
    | let_k h => exact .inr h,
  fun h => h.elim .let_dep .let_k
⟩

theorem LReads.jp_iff {x : FVarId} {env : JEnv} {decl : FunDecl .impure} {k : Code .impure}
    : LReads x env (.jp decl k)
      ↔ LReads x env decl.value ∨ LReads x ((decl.fvarId, decl.value) :: env) k := ⟨
  fun h => by
    cases h with
    | jp_val h => exact .inl h
    | jp_k h => exact .inr h,
  fun h => h.elim .jp_val .jp_k
⟩

theorem LReads.jmp_iff {x : FVarId} {env : JEnv} {j : FVarId} {as : Array (Arg .impure)}
    : LReads x env (.jmp j as)
      ↔ as.any (·.dependsOn {x}) = true ∨ ∃ b E, env.find? j = some (b, E) ∧ LReads x E b := ⟨
  fun h => by
    cases h with
    | jmp_arg h => exact .inl h
    | jmp_body hf hr => exact .inr ⟨_, _, hf, hr⟩,
  fun h => h.elim .jmp_arg fun ⟨_, _, hf, hr⟩ => .jmp_body hf hr
⟩

theorem LReads.cases_iff {x : FVarId} {env : JEnv} {cs : Cases .impure}
    : LReads x env (.cases cs) ↔ cs.discr = x ∨ ∃ a ∈ cs.alts, LReads x env a.getCode := ⟨
  fun h => by
    cases h with
    | cases_discr h => exact .inl h
    | cases_alt ha hr => exact .inr ⟨_, ha, hr⟩,
  fun h => h.elim .cases_discr fun ⟨_, ha, hr⟩ => .cases_alt ha hr
⟩

theorem LReads.sset_iff
    {x : FVarId} {env : JEnv} {y : FVarId} {i o : Nat} {z : FVarId} {ty : Expr} {k : Code .impure}
    {h : Purity.impure = .impure}
    : LReads x env (.sset y i o z ty k h) ↔ y = x ∨ z = x ∨ LReads x env k := by
  refine ⟨fun h => by cases h <;> simp_all, fun h => ?_⟩
  rcases h with rfl | rfl | h
  · exact .sset_x
  · exact .sset_z
  · exact .sset_k h

theorem LReads.uset_iff
    {x : FVarId} {env : JEnv} {y : FVarId} {i : Nat} {z : FVarId} {k : Code .impure}
    {h : Purity.impure = .impure}
    : LReads x env (.uset y i z k h) ↔ y = x ∨ z = x ∨ LReads x env k := by
  refine ⟨fun h => by cases h <;> simp_all, fun h => ?_⟩
  rcases h with rfl | rfl | h
  · exact .uset_x
  · exact .uset_z
  · exact .uset_k h

theorem LReads.letValues_iff {x : FVarId} {env : JEnv} {ps : Array (Param .impure)} {f : Name}
    {as : Array (Arg .impure)} {k : Code .impure} {h : Purity.impure = .impure}
    : LReads x env (.letValues ps f as k h) ↔ as.any (·.dependsOn {x}) = true ∨ LReads x env k := ⟨
  fun h => by
    cases h with
    | letValues_arg h => exact .inl h
    | letValues_k h => exact .inr h,
  fun h => h.elim .letValues_arg .letValues_k
⟩

theorem LReads.returnValues_iff {x : FVarId} {env : JEnv} {as : Array (Arg .impure)}
    {h : Purity.impure = .impure}
    : LReads x env (.returnValues as h) ↔ as.any (·.dependsOn {x}) = true :=
  ⟨fun h => by cases h; assumption, .returnValues_arg⟩

theorem LReads.return_iff {x : FVarId} {env : JEnv} {y : FVarId}
    : LReads x env (.return y) ↔ y = x :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .ret⟩

theorem LReads.not_unreach {x : FVarId} {env : JEnv} {t : Expr}
    : ¬ LReads x env (.unreach t) := fun h => by
  cases h

def CInv
    (x : FVarId) (s₀ : CompilerM.State) (env : JEnv) (V : FVarIdHashSet) (cs : Cases .impure)
    (pre : List (Alt .impure))
    : GAssn := fun r st _ s =>
  s = s₀ ∧ r.targetSet = {x} ∧ Done x env st.visitedJps ∧ (∀ a ∈ pre, ¬ LReads x env a.getCode)
    ∧ ∀ j,
      st.visitedJps.contains j = true
        → V.contains j = true ∨ j ∈ env.vars ∨ j ∈ Code.binders (.cases cs)

def CTrue (x : FVarId) (s₀ : CompilerM.State) (env : JEnv) (cs : Cases .impure) : GAssn :=
  fun r _ _ s => s = s₀ ∧ r.targetSet = {x} ∧ ∃ a ∈ cs.alts, LReads x env a.getCode

theorem cases_anyM
    (x : FVarId) (s₀ : CompilerM.State) (env : JEnv)
    (V : FVarIdHashSet)
    (cs : Cases .impure) (fuel : Nat)
    (hf : ∀ a ∈ cs.alts, ∀ W,
      ⦃GoPre x s₀ env W⦄
      Code.isFVarLiveIn.go x a.getCode fuel
      ⦃GoPost x s₀ env W a.getCode; fun _ => True⦄)
    : ∀ (l pre : List (Alt .impure)),
      (∀ a ∈ l, a ∈ cs.alts)
        → ⦃CInv x s₀ env V cs pre⦄
          l.anyM (fun a => Code.isFVarLiveIn.go x a.getCode fuel)
          ⦃
            fun b => if b then CTrue x s₀ env cs else CInv x s₀ env V cs (pre ++ l);
            fun _ => True
          ⦄ := by
  intro l
  induction l with
  | nil =>
    intro pre _
    rw [List.anyM_nil]
    vcgen
    simpa using ‹CInv x s₀ env V cs pre _ _ _ _›
  | cons a l ih =>
    intro pre hl
    have ha := hf a (hl a List.mem_cons_self)
    have ihl := ih (pre ++ [a]) (fun a' h => hl a' (List.mem_cons_of_mem _ h))
    clear ih
    rw [List.anyM_cons]
    vcgen
    case vc7 => exact (‹State›).visitedJps
    case vc6 => exact hl a List.mem_cons_self
    case vc4 => exact absurd ‹_ = true› ‹¬ _ = true›
    case vc1 =>
      obtain ⟨hs, ht, hd, -, -⟩ := ‹CInv x s₀ env V cs pre _ _ _ _›
      exact ⟨hs, ht, rfl, hd⟩
    case vc2 =>
      obtain ⟨hs, ht, h1, -⟩ := ‹GoPost x s₀ env _ a.getCode _ _ _ _ _›
      exact ⟨hs, ht, a, hl a List.mem_cons_self, h1 ‹_›⟩
    case vc3 =>
      obtain ⟨-, -, -, hpre, hsub⟩ := ‹CInv x s₀ env V cs pre _ _ _ _›
      obtain ⟨hs, ht, -, h2⟩ := ‹GoPost x s₀ env _ a.getCode _ _ _ _ _›
      obtain ⟨hn, hd, hsub'⟩ := h2 (by simpa using ‹¬ _ = true›)
      refine ⟨hs, ht, hd, fun a' ha' => ?_, fun j hj => ?_⟩
      · grind
      · rcases hsub' j hj with h | h | h
        · exact hsub j h
        · exact .inr (.inl h)
        · exact .inr (.inr ((Code.binders_sublist_of_mem (hl a List.mem_cons_self)).subset h))
    case vc5 => simpa using ‹CInv x s₀ env V cs (pre ++ [a] ++ l) _ _ _ _›

theorem go_sound (x : FVarId) (s₀ : CompilerM.State)
    : ∀ (c : Code .impure) (fuel : Nat) env V,
      JEnv.Ok s₀.lctx env → CodeOk s₀.lctx env c
        → ⦃GoPre x s₀ env V⦄
          Code.isFVarLiveIn.go x c fuel
          ⦃GoPost x s₀ env V c; fun _ => True⦄ := by
  intro c fuel
  induction c, fuel using Code.isFVarLiveIn.go.induct with
  | case1 fuel decl k ih =>
    intro env V he hc
    have hk : CodeOk s₀.lctx env k := hc.cont (fun _ h => h.2) (fun _ h => h) (.inr ⟨_, rfl⟩)
    have ihk := fun V' => ih env V' he hk
    clear ih
    rw [Code.isFVarLiveIn.go]
    vcgen [orM_eq]
    case vc4 => exact V
    case vc1 =>
      obtain ⟨hs, ht, -, -⟩ := ‹GoPre x s₀ env V _ _ _ _›
      exact ⟨hs, ht, fun _ => .let_dep (ht ▸ ‹_ = true›), fun h => absurd h (by simp)⟩
    case vc2 => exact ‹GoPre x s₀ env V _ _ _ _›
    case vc3 =>
      obtain ⟨-, ht0, -, -⟩ := ‹GoPre x s₀ env V _ _ _ _›
      obtain ⟨hs, ht, h1, h2⟩ := ‹GoPost x s₀ env V k _ _ _ _ _›
      refine ⟨hs, ht, fun hb => .let_k (h1 hb), fun hb => ?_⟩
      obtain ⟨hn, hd, hsub⟩ := h2 hb
      refine ⟨
        fun h => ?_,
        hd,
        fun j hj => (hsub j hj).imp_right (Or.imp_right (fun h => List.mem_cons_of_mem _ h))
      ⟩
      rcases LReads.let_iff.1 h with h | h
      · exact ‹¬ _ = true› (ht0 ▸ h)
      · exact hn h
  | case2 fuel decl k ihv ihk =>
    intro env V he hc
    have hv := fun V' => ihv env V' he hc.jp_value
    have hk := fun V' => ihk _ V' (hc.jp_push he).1 (hc.jp_push he).2
    clear ihv ihk
    rw [Code.isFVarLiveIn.go]
    vcgen [orM_eq]
    case vc6 => exact V
    case vc5 => exact (‹State›).visitedJps.insert decl.fvarId
    case vc1 => exact ‹GoPre x s₀ env V _ _ _ _›
    case vc2 =>
      obtain ⟨hs, ht, h1, -⟩ := ‹GoPost x s₀ env V decl.value _ _ _ _ _›
      exact ⟨hs, ht, fun _ => .jp_val (h1 ‹_›), fun h => absurd h (by simp)⟩
    case vc3 =>
      obtain ⟨hs, ht, -, h2⟩ := ‹GoPost x s₀ env V decl.value _ _ _ _ _›
      obtain ⟨hn, hd, -⟩ := h2 (by simpa using ‹¬ _ = true›)
      exact ⟨hs, ht, rfl, hd.push hn⟩
    case vc4 =>
      obtain ⟨-, -, -, h2⟩ := ‹GoPost x s₀ env V decl.value _ _ _ _ _›
      obtain ⟨hn, -, hsub⟩ := h2 (by simpa using ‹¬ _ = true›)
      obtain ⟨hs, ht, h1', h2'⟩ := ‹GoPost x s₀ ((decl.fvarId, decl.value) :: env) _ k _ _ _ _ _›
      refine ⟨hs, ht, fun hb' => .jp_k (h1' hb'), fun hb' => ?_⟩
      obtain ⟨hn', hd', hsub'⟩ := h2' hb'
      have hjk : decl.fvarId ∉ env.map (·.1) := fun h =>
        List.disjoint_of_nodup_append' hc.nodup (by rw [Code.binders_jp]; exact List.mem_cons_self)
          (JEnv.keys_sub_vars h)
      refine ⟨fun h => (LReads.jp_iff.1 h).elim hn hn', hd'.pop hjk, fun j hj => ?_⟩
      rw [Code.binders_jp]
      rcases hsub' j hj with h | h | h
      · grind [JEnv.Ok, CodeOk, GoPre, GoPost]
      · grind [JEnv.Ok, CodeOk, GoPre, GoPost, JEnv.vars]
      · exact .inr (.inr (by simp [h]))
  | case3 fuel y i z k hh ih | case4 fuel y i o z ty k hh ih =>
    intro env V he hc
    have hk : CodeOk s₀.lctx env k := hc.cont (fun _ h => h.2) (fun _ h => h) (.inl rfl)
    have ihk := fun V' => ih env V' he hk
    clear ih
    rw [Code.isFVarLiveIn.go]
    vcgen [orM_eq]
    case vc5 => exact V
    case vc3 => exact ‹GoPre x s₀ env V _ _ _ _›
    all_goals obtain ⟨hs, ht, -, -⟩ := ‹GoPre x s₀ env V _ _ _ _›
    case vc1 =>
      have h := ‹(y == x) = true›
      rw [beq_iff_eq] at h
      subst h
      first
      | exact ⟨hs, ht, fun _ => .uset_x, fun h => absurd h (by simp)⟩
      | exact ⟨hs, ht, fun _ => .sset_x, fun h => absurd h (by simp)⟩
    case vc2 =>
      have h := ‹(z == x) = true›
      rw [beq_iff_eq] at h
      subst h
      first
      | exact ⟨hs, ht, fun _ => .uset_z, fun h => absurd h (by simp)⟩
      | exact ⟨hs, ht, fun _ => .sset_z, fun h => absurd h (by simp)⟩
    case vc4 =>
      have hy : y ≠ x := fun h => ‹¬ (y == x) = true› (by simp [h])
      have hz : z ≠ x := fun h => ‹¬ (z == x) = true› (by simp [h])
      obtain ⟨hs, ht, h1, h2⟩ := ‹GoPost x s₀ env V k _ _ _ _ _›
      first
      | refine ⟨hs, ht, fun hb => .uset_k (h1 hb), fun hb => ?_⟩
        obtain ⟨hn, hd, hsub⟩ := h2 hb
        exact ⟨fun h => by rcases LReads.uset_iff.1 h with h | h | h <;> contradiction, hd, hsub⟩
      | refine ⟨hs, ht, fun hb => .sset_k (h1 hb), fun hb => ?_⟩
        obtain ⟨hn, hd, hsub⟩ := h2 hb
        exact ⟨fun h => by rcases LReads.sset_iff.1 h with h | h | h <;> contradiction, hd, hsub⟩
  | case6 fuel cs ih =>
    intro env V he hc
    have ha :=
      cases_anyM x s₀ env V cs fuel
        (fun a ha W => ih a ha env W he (hc.alt ha))
        cs.alts.toList []
        (fun a h => Array.mem_toList_iff.1 h)
    rw [Array.anyM_toList] at ha
    clear ih
    rw [Code.isFVarLiveIn.go]
    vcgen [orM_eq]
    all_goals obtain ⟨hs, ht, hV, hd⟩ := ‹GoPre x s₀ env V _ _ _ _›
    case vc1 =>
      have h := ‹(cs.discr == x) = true›
      rw [beq_iff_eq] at h
      exact ⟨hs, ht, fun _ => .cases_discr h, fun h => absurd h (by simp)⟩
    case vc2 => exact ⟨hs, ht, hV ▸ hd, by simp, fun j hj => .inl (hV ▸ hj)⟩
    case vc3 =>
      obtain ⟨hs, ht, a, ha, hr⟩ := ‹CTrue x s₀ env cs _ _ _ _›
      exact ⟨hs, ht, fun _ => .cases_alt ha hr, fun h => absurd h (by simp)⟩
    case vc4 =>
      have hdx : cs.discr ≠ x := fun h => ‹¬ (cs.discr == x) = true› (by simp [h])
      obtain ⟨hs, ht, hd, hpre, hsub⟩ := ‹CInv x s₀ env V cs ([] ++ cs.alts.toList) _ _ _ _›
      refine ⟨hs, ht, fun h => absurd h ‹_›, fun _ => ⟨fun h => ?_, hd, hsub⟩⟩
      rcases LReads.cases_iff.1 h with h | ⟨a, ha, hr⟩
      · exact hdx h
      · exact hpre a (by simpa using ha) hr
  | case7 fuel j args ih =>
    intro env V he hc
    have hjm : j ∈ env.map (·.1) := hc.inScope j rfl
    obtain ⟨b, E, hf⟩ := JEnv.find?_of_mem hjm
    obtain ⟨⟨d, hd, hdb⟩, hcb, hE, hvars, huniq⟩ := he.find? hf
    have hjE : j ∉ E.map (·.1) := fun h =>
      he.find?_fresh hf (List.mem_append_right _ (JEnv.keys_sub_vars h))
    cases fuel with
    | zero =>
      rw [Code.isFVarLiveIn.go]
      vcgen [orM_eq]
      all_goals obtain ⟨hs, ht, hV, hdn⟩ := ‹GoPre x s₀ env V _ _ _ _›
      case vc1 => exact ⟨hs, ht, fun _ => .jmp_arg (ht ▸ ‹_ = true›), fun h => absurd h (by simp)⟩
      case vc2 =>
        refine ⟨
          hs,
          ht,
          fun h => absurd h (by simp),
          fun _ => ⟨fun h => ?_, hV ▸ hdn, fun j hj => .inl (hV ▸ hj)⟩
        ⟩
        rcases LReads.jmp_iff.1 h with h | ⟨b', E', hf', hr⟩
        · exact ‹¬ _ = true› (ht ▸ h)
        · exact hdn j (hV ▸ ‹_ = true›) b' E' hf' hr
      case vc3 => rename_i opt hno hl; exact absurd (by rw [← hl, hs, hd]) (hno d)
    | succ f =>
      have hgo
          : ∀ (d' : FunDecl .impure) (W : FVarIdHashSet),
            ⦃fun r st c s => d' = d ∧ GoPre x s₀ E W r st c s⦄
            Code.isFVarLiveIn.go x d'.value f
            ⦃GoPost x s₀ E W d'.value; fun _ => True⦄ := fun d' W =>
        ⟨fun r st c s ⟨hdd, hP⟩ => (hdd ▸ ih d E W hE (hdb ▸ hcb)).le_wp r st c s hP⟩
      clear ih
      rw [Code.isFVarLiveIn.go]
      vcgen [orM_eq]
      case vc6 => exact (‹State›).visitedJps.insert j
      all_goals obtain ⟨hs, ht, hV, hdn⟩ := ‹GoPre x s₀ env V _ _ _ _›
      case vc1 => exact ⟨hs, ht, fun _ => .jmp_arg (ht ▸ ‹_ = true›), fun h => absurd h (by simp)⟩
      case vc2 =>
        refine ⟨
          hs,
          ht,
          fun h => absurd h (by simp),
          fun _ => ⟨fun h => ?_, hV ▸ hdn, fun j hj => .inl (hV ▸ hj)⟩
        ⟩
        rcases LReads.jmp_iff.1 h with h | ⟨b', E', hf', hr⟩
        · exact ‹¬ _ = true› (ht ▸ h)
        · exact hdn j (hV ▸ ‹_ = true›) b' E' hf' hr
      case vc3 =>
        rename_i dd hl
        rw [hs, hd] at hl
        exact (Option.some.inj hl).symm
      case vc4 =>
        refine ⟨hs, ht, rfl, fun j' hj' b' E' hf' => ?_⟩
        rw [FVarIdHashSet.contains_insert] at hj'
        simp only [Bool.or_eq_true, beq_iff_eq] at hj'
        rcases hj' with rfl | hj'
        · exact absurd (JEnv.find?_mem hf') hjE
        · rw [← he.find?_suffix hf j' (JEnv.keys_sub_vars (JEnv.find?_mem hf'))] at hf'
          exact hdn j' (hV ▸ hj') b' E' hf'
      case vc5 =>
        rename_i dd hl _ _ _ _ _ _
        have hdd : dd = d := by rw [hs, hd] at hl; exact (Option.some.inj hl).symm
        subst hdd
        obtain ⟨hs', ht', h1, h2⟩ := ‹GoPost x s₀ E _ _ _ _ _ _ _›
        rw [hdb] at h1 h2
        refine ⟨hs', ht', fun hb => .jmp_body hf (h1 hb), fun hb => ?_⟩
        obtain ⟨hn', hd', hsub'⟩ := h2 hb
        have hna : ¬ (args.any fun a => a.dependsOn {x}) = true := ht ▸ ‹¬ _ = true›
        refine ⟨fun h => ?_, fun j' hj' b' E' hf' => ?_, fun j' hj' => ?_⟩
        · rcases LReads.jmp_iff.1 h with h | ⟨b', E', hf', hr⟩
          · exact hna h
          · rw [hf] at hf'; cases hf'; exact hn' hr
        · rcases hsub' j' hj' with h | h | h
          · rw [FVarIdHashSet.contains_insert] at h
            simp only [Bool.or_eq_true, beq_iff_eq] at h
            rcases h with rfl | h
            · rw [hf] at hf'; cases hf'; exact hn'
            · exact hdn j' (hV ▸ h) b' E' hf'
          all_goals
            rcases huniq j' b' E' (by simp [h]) hf' with ⟨-, rfl, rfl⟩ | h'
            · exact hn'
            · exact hd' j' hj' b' E' h'
        · grind [JEnv.Ok, CodeOk, GoPre, GoPost]
      case vc7 => rename_i opt hno hl; exact absurd (by rw [← hl, hs, hd]) (hno d)
  | case8 fuel ps f args k ih =>
    intro env V he hc
    have hk : CodeOk s₀.lctx env k := {
      noRC := hc.noRC.2
      jps := hc.jps.2
      inScope := fun y hy => hc.inScope y hy
      nodup := by
        have hn := hc.nodup
        simp only [Code.binders] at hn
        exact List.Nodup.sublist
          ((List.sublist_append_right (ps.toList.map (·.fvarId)) (Code.binders k)).append_right _)
          hn
    }
    have ihk := fun V' => ih env V' he hk
    clear ih
    rw [Code.isFVarLiveIn.go]
    vcgen [orM_eq]
    case vc4 => exact V
    case vc1 =>
      obtain ⟨hs, ht, -, -⟩ := ‹GoPre x s₀ env V _ _ _ _›
      exact ⟨hs, ht, fun _ => .letValues_arg (ht ▸ ‹_ = true›), fun h => absurd h (by simp)⟩
    case vc2 => exact ‹GoPre x s₀ env V _ _ _ _›
    case vc3 =>
      obtain ⟨-, ht0, -, -⟩ := ‹GoPre x s₀ env V _ _ _ _›
      obtain ⟨hs, ht, h1, h2⟩ := ‹GoPost x s₀ env V k _ _ _ _ _›
      refine ⟨hs, ht, fun hb => .letValues_k (h1 hb), fun hb => ?_⟩
      obtain ⟨hn, hd, hsub⟩ := h2 hb
      refine ⟨
        fun h => ?_,
        hd,
        fun j hj => (hsub j hj).imp_right (Or.imp_right (fun h => by simp [Code.binders, h]))
      ⟩
      rcases LReads.letValues_iff.1 h with h | h
      · exact ‹¬ _ = true› (ht0 ▸ h)
      · exact hn h
  | case9 fuel args =>
    intro env V he hc
    rw [Code.isFVarLiveIn.go]
    vcgen [orM_eq]
    obtain ⟨hs, ht, hV, hd⟩ := ‹GoPre x s₀ env V _ _ _ _›
    refine ⟨hs, ht, fun h => .returnValues_arg (ht ▸ h), fun h => ⟨fun hr => ?_, hV ▸ hd, fun j hj => .inl (hV ▸ hj)⟩⟩
    rw [LReads.returnValues_iff] at hr
    rw [ht] at h
    rw [hr] at h
    cases h
  | case10 fuel y =>
    intro env V he hc
    rw [Code.isFVarLiveIn.go]
    vcgen [orM_eq]
    obtain ⟨hs, ht, hV, hd⟩ := ‹GoPre x s₀ env V _ _ _ _›
    refine ⟨hs, ht, fun h => ?_, fun h => ⟨fun hr => ?_, hV ▸ hd, fun j hj => .inl (hV ▸ hj)⟩⟩
    · rw [beq_iff_eq] at h; exact h ▸ .ret
    · rw [LReads.return_iff] at hr; simp [hr] at h
  | case11 fuel t =>
    intro env V he hc
    rw [Code.isFVarLiveIn.go]
    vcgen [orM_eq]
    obtain ⟨hs, ht, hV, hd⟩ := ‹GoPre x s₀ env V _ _ _ _›
    exact ⟨
      hs,
      ht,
      fun h => absurd h (by simp),
      fun _ => ⟨LReads.not_unreach, hV ▸ hd, fun j hj => .inl (hV ▸ hj)⟩
    ⟩
  | case5 | case12 | case13 | case14 | case15 =>
    intro env V he hc
    exact nomatch hc.noRC.root

/--
`Code.isFVarLiveIn c x` returns whether `c` reads `x`, given the join points `env` in scope with
their bodies as the local context records them.
-/
public theorem Code.isFVarLiveIn_sound
    (c : Code .impure) (x : FVarId) (env : JEnv) {post : Bool → CompilerM.Assn}
    : ⦃fun ctx s =>
      JEnv.Ok s.lctx env ∧ CodeOk s.lctx env c ∧ ∀ b, (b = true ↔ LReads x env c) → post b ctx s⦄
      c.isFVarLiveIn x
      ⦃post; fun _ => True⦄ := by
  rw [CompilerM.triple_iff]
  rintro ctx s₀ ⟨he, hc, hpost⟩
  have h := go_sound x s₀ c ((s₀.lctx.funDecls .impure).size) env {} he hc
  have h2 :=
    StateTCompilerM.run'_of_triple
      (InternalizeSpec.readerT_run_triple _ { targetSet := {x}, targetId := x } h) {}
      (P' := fun _ s => s = s₀)
      (Q' := fun b _ s => s = s₀ ∧ (b = true ↔ LReads x env c))
      (fun _ _ hs => ⟨hs, rfl, rfl, fun j hj => by rw [FVarIdHashSet.contains_empty] at hj; cases hj⟩)
      (fun b _ _ _ h => ⟨
        h.1,
        fun hb => h.2.2.1 hb,
        fun hr => by
          cases b
          · exact absurd hr (h.2.2.2 rfl).1
          · rfl
      ⟩)
  have := (CompilerM.triple_iff.1 h2) ctx s₀ rfl
  have heq
      : c.isFVarLiveIn x ctx s₀
        = StateT.run'
          (ReaderT.run (Code.isFVarLiveIn.go x c (s₀.lctx.funDecls .impure).size) {
            targetSet := {x}
            targetId := x
          })
          {} ctx s₀ :=
    rfl
  rw [heq]
  split at this
  · obtain ⟨rfl, hb⟩ := this; exact hpost _ hb
  · trivial

end Lean.Compiler.LCNF.ResetReuseProof
