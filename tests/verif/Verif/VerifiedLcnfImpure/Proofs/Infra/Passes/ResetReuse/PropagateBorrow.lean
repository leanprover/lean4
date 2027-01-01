module

public import Verif.VerifiedLcnfImpure.Base.PropagateBorrow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Verif.VerifiedLcnfImpure.Base.PropagateBorrow
import all Lean.Compiler.LCNF.Basic
import all Init.Data.Stream
import all Lean.Exception
import all Init.Prelude

/-!
A successful run of `Decl.analyzePropagatedBorrows` on a declaration in the phase before the memory
management passes does not change the state and maps the constants of the declaration to `.borrow`
(`Decl.analyzePropagatedBorrows_consts`, and `Decl.analyzePropagatedBorrows_ro` without the
constants).
-/

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseProof

open Sem

public theorem ownBeq_iff_eq (a b : Ownedness) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

theorem getD_insert_eq (V : Std.HashMap FVarId Ownedness) (z k : FVarId) (o : Ownedness)
    : (V.insert z o).getD k .bot = if z = k then o else V.getD k .bot := by
  grind

/-- The state after `join z v`. -/
def joinState (st : State) (z : FVarId) (v : Ownedness) : State :=
  let old := st.values.getD z .bot
  let new := old.join v
  if (old == new) = true then st else { values := st.values.insert z new, modified := true }

/-! ## The analysis -/

private abbrev IAssn := State → CompilerM.Context → CompilerM.State → Prop

@[spec]
private theorem panic_spec'
    {α : Type} [Inhabited α]
    (m d : String) (l c : Nat) (msg : String)
    {post : α → IAssn} {epost : Exception → Prop}
    : ⦃fun st c s => post default st c s⦄ (panicWithPosWithDecl m d l c msg : InferM α) ⦃post; epost⦄ := by
  refine ⟨fun st c s h => ?_⟩
  simp only [StateTCompilerM.wp_apply]
  exact h

@[spec]
private theorem throwError_spec' {α : Type} (msg : MessageData) {post : α → IAssn}
    : ⦃fun _ _ _ => True⦄ (throwError msg : InferM α) ⦃post; fun _ => True⦄ := by
  refine ⟨fun st c s _ => ?_⟩
  simp only [StateTCompilerM.wp_apply]
  split
  · rename_i h
    revert h
    simp [Lean.throwError, AddErrorMessageContext.add, addMessageContext]
    intro he
    contradiction
  · trivial

@[spec]
private theorem join_spec
    (z : FVarId) (v : Ownedness) {post : Unit → IAssn} {epost : Exception → Prop}
    : ⦃fun st c s => post () (joinState st z v) c s⦄
      Decl.analyzePropagatedBorrows.join z v
      ⦃post; epost⦄ := by
  vcgen [Decl.analyzePropagatedBorrows.join]
  exact ‹_›

@[spec]
private theorem getOwnedness_spec (x : FVarId) {post : Ownedness → IAssn} {epost : Exception → Prop}
    : ⦃fun st c s => post (st.values.getD x .bot) st c s⦄
      Decl.analyzePropagatedBorrows.getOwnedness x
      ⦃post; epost⦄ := by
  vcgen [Decl.analyzePropagatedBorrows.getOwnedness] with finish

theorem next?_subarray_mem {s s' : Subarray α} {p : α} (h : Std.Stream.next? s = some (p, s'))
    : p ∈ s.array.toList ∧ s'.array = s.array := by
  simp only [Std.Stream.next?] at h
  split at h
  · cases h; exact ⟨by simp, rfl⟩
  · cases h

/-! ## Constants -/

/-- `v` is a constant: a call without arguments of a function that is not an array accessor. -/
@[expose]
public def LetValue.IsConstCall (v : LetValue .impure) : Prop :=
  ∃ f h, v = .fap f #[] h ∧ ¬ DerivableName f

/--
A `let` that binds a variable of `C` binds a constant, and join point parameters are not in `C`.
-/
@[expose]
public def Head.ConstLets (C : FVarId → Prop) : Head → Prop
  | .let decl => C decl.fvarId → LetValue.IsConstCall decl.value
  | .letValues ps _ _ => ∀ p ∈ ps.toList, ¬ C p.fvarId
  | .jp _ _ ps _ => ∀ p ∈ ps.toList, ¬ C p.fvarId
  | _ => True

/--
The `let`s of `c` that bind a variable of `C` bind constants, and the join point parameters of `c`
are not in `C`.
-/
public abbrev Code.ConstLets (C : FVarId → Prop) : Code .impure → Prop :=
  Code.AllH (Head.ConstLets C)

/-- A `let` that binds a variable of `C` binds a variable of `V`. -/
@[expose]
public def Head.ConstsBorrowed (C V : FVarId → Prop) : Head → Prop
  | .let decl => C decl.fvarId → V decl.fvarId
  | _ => True

/-- The binders of the `let`s of `c` that are in `C` are in `V`. -/
public abbrev Code.ConstsBorrowed (C V : FVarId → Prop) : Code .impure → Prop :=
  Code.AllH (Head.ConstsBorrowed C V)

public theorem Code.ConstsBorrowed.mono
    {C V V' : FVarId → Prop} (h : ∀ y, C y → V y → V' y) {c : Code .impure}
    : Code.ConstsBorrowed C V c → Code.ConstsBorrowed C V' c :=
  Code.AllH.mono fun i hi => by cases i <;> first | exact fun hc => h _ hc (hi hc) | trivial

public theorem Code.ConstsBorrowed.top (C : FVarId → Prop) (c : Code .impure)
    : Code.ConstsBorrowed C (fun _ => True) c :=
  Code.all_of_forall
    (fun s => by unfold Head.lift; cases Code.head s <;> first | trivial | exact fun _ => trivial)
    c

public abbrev Borrowed (V : Std.HashMap FVarId Ownedness) : FVarId → Prop := fun y =>
  V.getD y .bot = .borrow

def CInv (C : FVarId → Prop) (st : State) : Prop :=
  ∀ z, C z → st.values.getD z .bot = .bot ∨ st.values.getD z .bot = .borrow

/-- From `st` to `st'`, each value of `C` stays or becomes `.borrow`. -/
def CLe (C : FVarId → Prop) (st st' : State) : Prop :=
  ∀ z, C z → st'.values.getD z .bot = st.values.getD z .bot ∨ st'.values.getD z .bot = .borrow

theorem CLe.refl (C : FVarId → Prop) (st : State) : CLe C st st := fun _ _ => .inl rfl

theorem CLe.trans
    {C : FVarId → Prop} {st₁ st₂ st₃ : State} (h₁ : CLe C st₁ st₂) (h₂ : CLe C st₂ st₃)
    : CLe C st₁ st₃ := fun z hz => by
  grind [CLe]

theorem CInv.of_le {C : FVarId → Prop} {st st' : State} (h : CInv C st) (hle : CLe C st st')
    : CInv C st' := fun z hz => by
  grind [CInv, CLe]

def Stable (C : FVarId → Prop) (P : State → Prop) : Prop := ∀ st st', CLe C st st' → P st → P st'

theorem Stable.and {C : FVarId → Prop} {P Q : State → Prop} (hP : Stable C P) (hQ : Stable C Q)
    : Stable C fun st => P st ∧ Q st := fun _ _ h hpq =>
  ⟨hP _ _ h hpq.1, hQ _ _ h hpq.2⟩

theorem Stable.true (C : FVarId → Prop) : Stable C fun _ => True := fun _ _ _ _ => trivial

theorem Stable.borrow {C : FVarId → Prop} (z : FVarId)
    : Stable C fun st => C z → st.values.getD z .bot = .borrow := fun _ _ h hb hz => by
  rcases h z hz with he | he
  · rw [he]; exact hb hz
  · exact he

theorem Stable.constsBorrowed (C : FVarId → Prop) (c : Code .impure)
    : Stable C fun st => Code.ConstsBorrowed C (Borrowed st.values) c := fun _ _ h hc =>
  Code.ConstsBorrowed.mono
    (fun y hy hb => by
      rcases h y hy with he | he
      · show _ = _; rw [he]; exact hb
      · exact he)
    hc

theorem joinState_getD (st : State) (z : FVarId) (v : Ownedness) (y : FVarId)
    : (joinState st z v).values.getD y .bot
      = if z = y then (st.values.getD z .bot).join v else st.values.getD y .bot := by
  grind [ownBeq_iff_eq, ResetReuseProof.joinState]

theorem CLe.join_not {C : FVarId → Prop} {st : State} {z : FVarId} (hz : ¬ C z) (v : Ownedness)
    : CLe C st (joinState st z v) := fun y hy =>
  .inl (by simp only [joinState_getD, show ¬ z = y from fun h => hz (h ▸ hy), ↓ reduceIte])

theorem CLe.join_borrow {C : FVarId → Prop} {st : State} {z : FVarId} (hi : CInv C st) (hz : C z)
    : CLe C st (joinState st z .borrow)
      ∧ (joinState st z .borrow).values.getD z .bot = .borrow := by
  have hb : (st.values.getD z .bot).join .borrow = .borrow := by
    rcases hi z hz with h | h <;> rw [h] <;> rfl
  refine ⟨fun y hy => ?_, by simp only [joinState_getD, ↓ reduceIte, hb]⟩
  rw [joinState_getD]
  split
  · subst_vars; exact .inr hb
  · exact .inl rfl

theorem CLe.insert_not
    {C : FVarId → Prop} {st : State} {p : FVarId} (hp : ¬ C p) (o : Ownedness) (m : Bool)
    : CLe C st { values := st.values.insert p o, modified := m } := fun y hy =>
  .inl (by simp only [getD_insert_eq, show ¬ p = y from fun h => hp (h ▸ hy), ↓ reduceIte])

/--
The precondition of a step of the analysis that keeps the `CompilerM` state `s₀`, keeps the values
of `C` in `.bot` and `.borrow` and the facts `P`, before continuing with `post`.
-/
private def ContC
    (C : FVarId → Prop) (P : State → Prop) (s₀ : CompilerM.State) (post : Unit → IAssn)
    : IAssn := fun st c s =>
  s = s₀ ∧ CInv C st ∧ P st ∧ ∀ st', CLe C st st' → post () st' c s₀

private theorem ContC.step
    {C : FVarId → Prop} {P : State → Prop} {s₀ : CompilerM.State} {post : Unit → IAssn}
    {st st' : State} {c : CompilerM.Context} {s : CompilerM.State}
    (hP : Stable C P) (h : ContC C P s₀ post st c s) (hc : CLe C st st')
    : ContC C P s₀ post st' c s :=
  ⟨h.1, h.2.1.of_le hc, hP _ _ hc h.2.2.1, fun st'' h₂ => h.2.2.2 st'' (hc.trans h₂)⟩

private theorem ContC.weaken
    {C : FVarId → Prop} {P Q : State → Prop} {s₀ : CompilerM.State} {post : Unit → IAssn}
    {st : State} {c : CompilerM.Context} {s : CompilerM.State}
    (h : ContC C P s₀ post st c s) (hq : P st → Q st)
    : ContC C Q s₀ post st c s :=
  ⟨h.1, h.2.1, hq h.2.2.1, h.2.2.2⟩

private theorem ContC.join_not
    {C : FVarId → Prop} {P : State → Prop} {s₀ : CompilerM.State} {post : Unit → IAssn} {st : State}
    {c : CompilerM.Context} {s : CompilerM.State} (hP : Stable C P) (h : ContC C P s₀ post st c s)
    {z : FVarId} (hz : ¬ C z)
    (v : Ownedness)
    : ContC C P s₀ post (joinState st z v) c s :=
  h.step hP (CLe.join_not hz v)

private theorem collectLetValue_prog
    (C : FVarId → Prop)
    (s₀ : CompilerM.State)
    (z : FVarId) (v : LetValue .impure)
    (hv : LetValue.NoMemory v) (hc : C z → ∃ f h, v = .fap f #[] h ∧ ¬ DerivableName f)
    (P Q : State → Prop)
    (hP : Stable C P) (hQ : ∀ st, P st → (C z → st.values.getD z .bot = .borrow) → Q st)
    (post : Unit → IAssn)
    : ⦃ContC C P s₀ post⦄
      Decl.analyzePropagatedBorrows.collectLetValue z v
      ⦃fun _ => ContC C Q s₀ post; fun _ => True⦄ := by
  by_cases hcz : C z
  · obtain ⟨f, h, rfl, hnd⟩ := hc hcz
    have he
        : Decl.analyzePropagatedBorrows.collectLetValue z (.fap f #[] h)
          = Decl.analyzePropagatedBorrows.join z .borrow := by
      unfold Decl.analyzePropagatedBorrows.collectLetValue
      split <;> simp_all [DerivableName, builtins]
    rw [he]
    vcgen
    rename_i hc'
    have hj := CLe.join_borrow hc'.2.1 hcz
    exact ⟨
      hc'.1,
      hc'.2.1.of_le hj.1,
      hQ _ (hP _ _ hj.1 hc'.2.2.1) (fun _ => hj.2),
      fun st'' h₂ => hc'.2.2.2 st'' (hj.1.trans h₂)
    ⟩
  · unfold Decl.analyzePropagatedBorrows.collectLetValue
    have hq : ∀ st, P st → Q st := fun st h => hQ st h (fun h' => absurd h' hcz)
    split
    all_goals vcgen
    all_goals
      first
      | exact ‹ContC C P s₀ post _ _ _›.weaken (hq _)
      | exact (‹ContC C P s₀ post _ _ _›.join_not hP hcz _).weaken (hq _)
      | exact ((‹ContC C P s₀ post _ _ _›.join_not hP hcz _).join_not hP hcz _).weaken (hq _)
      | (cases v <;> simp_all [LetValue.NoMemory] <;> contradiction)

private theorem list_forM_prog
    {β : Type} (l : List β) (f : β → InferM PUnit)
    (C : FVarId → Prop) (s₀ : CompilerM.State) (post : Unit → IAssn) (R : β → State → Prop)
    (hR : ∀ b, Stable C (R b))
    (hf : ∀ b ∈ l, ∀ P Q,
      Stable C P → (∀ st, P st → R b st → Q st)
        → ⦃ContC C P s₀ post⦄ f b ⦃fun _ => ContC C Q s₀ post; fun _ => True⦄)
    : ∀ P Q,
      Stable C P → (∀ st, P st → (∀ b ∈ l, R b st) → Q st)
        → ⦃ContC C P s₀ post⦄ l.forM f ⦃fun _ => ContC C Q s₀ post; fun _ => True⦄ := by
  induction l with
  | nil =>
    intro P Q _ hQ
    simp only [List.forM]
    vcgen
    rename_i h
    exact h.weaken (fun hp => hQ _ hp (by simp))
  | cons a l ih =>
    intro P Q hP hQ
    have ha := hf a (by simp) P (fun st => P st ∧ R a st) hP (fun _ hp hr => ⟨hp, hr⟩)
    have hl :=
      ih
        (fun b hb => hf b (by simp [hb]))
        (fun st => P st ∧ R a st)
        Q (hP.and (hR a))
        (fun st hp hrs =>
          hQ st hp.1 (fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb
            · exact hp.2
            · exact hrs b hb))
    clear ih hf
    simp only [List.forM]
    vcgen

private theorem array_forM_prog
    {β : Type} (xs : Array β) (f : β → InferM PUnit)
    (C : FVarId → Prop) (s₀ : CompilerM.State) (post : Unit → IAssn) (R : β → State → Prop)
    (hR : ∀ b, Stable C (R b))
    (hf : ∀ b ∈ xs, ∀ P Q,
      Stable C P → (∀ st, P st → R b st → Q st)
        → ⦃ContC C P s₀ post⦄ f b ⦃fun _ => ContC C Q s₀ post; fun _ => True⦄)
    (P Q : State → Prop) (hP : Stable C P) (hQ : ∀ st, P st → (∀ b ∈ xs, R b st) → Q st)
    : ⦃ContC C P s₀ post⦄ xs.forM f ⦃fun _ => ContC C Q s₀ post; fun _ => True⦄ := by
  rcases xs with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  exact list_forM_prog l f C s₀ post R hR
    (fun b hb => hf b (by simpa using hb))
    P Q hP
    (fun st hp h => hQ st hp (fun b hb => h b (by simpa using hb)))

private theorem collectCode_prog (s₀ : CompilerM.State) (C : FVarId → Prop)
    : ∀ code : Code .impure,
      Code.NoRC code → Code.LetValuesNoMemory code → Code.ConstLets C code
        → (∀ j,
          Code.JumpsTo code j
            → ∀ d, (s₀.lctx.funDecls .impure)[j]? = some d → ∀ q ∈ d.params.toList, ¬ C q.fvarId)
        → ∀ P Q,
          Stable C P → (∀ st, P st → Code.ConstsBorrowed C (Borrowed st.values) code → Q st)
            → ∀ post : Unit → IAssn,
              ⦃ContC C P s₀ post⦄
              Decl.analyzePropagatedBorrows.collectCode code
              ⦃fun _ => ContC C Q s₀ post; fun _ => True⦄ := by
  intro code
  induction code using Decl.analyzePropagatedBorrows.collectCode.induct with
  | case2 ps f args k ih =>
    intro hrc hpre hI hJ P Q hP hQ post
    have hps : ∀ p ∈ ps.toList, ¬ C p.fvarId := hI.1
    have hk := ih hrc.2 hpre.2 hI.2 hJ P Q hP (fun st hp hk => hQ st hp ⟨trivial, hk⟩) post
    clear ih
    rw [Decl.analyzePropagatedBorrows.collectCode]
    vcgen invariants
      · fun _ _ _ => ContC C P s₀ post
    rename_i hl _ _ _ _ hc
    exact hc.step hP (CLe.join_not (hps _ (by rw [hl]; simp)) _)
  | case3 decl k ih =>
    intro hrc hpre hI hJ P Q hP hQ post
    have h1 :=
      collectLetValue_prog C s₀ decl.fvarId decl.value hpre.1 hI.1 P
        (fun st => P st ∧ (C decl.fvarId → st.values.getD decl.fvarId .bot = .borrow))
        hP
        (fun _ hp hb => ⟨hp, hb⟩)
        post
    have h2 :=
      ih hrc.2 hpre.2 hI.2
        (fun j h => hJ j h)
        _ Q (hP.and (Stable.borrow _))
        (fun st hp hk => hQ st hp.1 ⟨hp.2, hk⟩)
        post
    clear ih
    rw [Decl.analyzePropagatedBorrows.collectCode]
    vcgen
  | case1 decl k ihk ihv =>
    intro hrc hpre hI hJ P Q hP hQ post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hps : ∀ p ∈ ps.toList, ¬ C p.fvarId := hI.1
    have hk :=
      ihk hrc.2.2 hpre.2.2 hI.2.2
        (fun j h => hJ j (by simp [Code.JumpsTo, h]))
        P
        (fun st => P st ∧ Code.ConstsBorrowed C (Borrowed st.values) k)
        hP
        (fun _ hp hk => ⟨hp, hk⟩)
        post
    have hv :=
      ihv hrc.2.1 hpre.2.1 hI.2.1
        (fun j h => hJ j (by simp [Code.JumpsTo, h]))
        _ Q (hP.and (Stable.constsBorrowed _ k))
        (fun st hp hb => hQ st hp.1 ⟨trivial, hb, hp.2⟩)
        post
    clear ihk ihv
    rw [Decl.analyzePropagatedBorrows.collectCode]
    simp only [FunDecl.value, FunDecl.params]
    vcgen invariants
      · fun _ _ _ => ContC C P s₀ post
    rename_i hl _ _ _ _ hc hnc
    exact hc.step hP (CLe.insert_not (hps _ (by rw [hl]; simp)) _ _)
  | case6 | case7 =>
    rename_i k _ ih
    intro hrc hpre hI hJ P Q hP hQ post
    have := ih hrc.2 hpre.2 hI.2 hJ P Q hP (fun st hp hk => hQ st hp ⟨trivial, hk⟩) post
    clear ih
    rw [Decl.analyzePropagatedBorrows.collectCode]
    vcgen
  | case8 | case9 | case10 =>
    intro _ _ _ _ P Q _ hQ post
    rw [Decl.analyzePropagatedBorrows.collectCode]
    vcgen
    rename_i h
    exact h.weaken (fun hp => hQ _ hp trivial)
  | case11 | case12 | case13 | case14 | case15 =>
    intro hrc
    exact nomatch hrc.root
  | case5 cs ih =>
    intro hrc hpre hI hJ P Q hP hQ post
    rw [Decl.analyzePropagatedBorrows.collectCode]
    refine array_forM_prog cs.alts _ _ s₀ post
      (fun a st => Code.ConstsBorrowed C (Borrowed st.values) a.getCode)
      (fun _ => Stable.constsBorrowed _ _)
      (fun a ha P' Q' hP' hQ' => ?_)
      P Q hP
      (fun st hp hall => hQ st hp ((Code.all_cases cs).2 ⟨trivial, hall⟩))
    rw [Alt.forCodeM_wf_preprocess]
    exact ih a ha ((Code.noRC_cases cs).1 hrc a ha) ((Code.letValuesNoMemory_cases cs).1 hpre a ha)
      (((Code.all_cases cs).1 hI).2 a ha)
      (fun j h => hJ j (Code.jumpsTo_of_mem_alts ha h))
      P' Q' hP' hQ' post
  | case4 jpId args =>
    intro hrc hpre hI hJ P Q hP hQ post
    rw [Decl.analyzePropagatedBorrows.collectCode]
    vcgen invariants
      · fun _ _ (sub : Subarray (Param .impure)) st c s =>
          ContC C P s₀ post st c s ∧ ∀ q ∈ sub.array.toList, ¬ C q.fvarId
    case vc1 =>
      rename_i hc _ hd q hq
      exact hJ jpId rfl _ (hc.1 ▸ hd) q (by simpa [Std.toStream] using hq)
    case vc2 => exact ‹ContC C P s₀ post _ _ _›.weaken (fun hp => hQ _ hp trivial)
    case vc4 => rename_i hb _ q hq; exact hb q hq
    case vc5 => rename_i hc hb p _ hn _ _; exact hc.join_not hP (hb p (next?_subarray_mem hn).1) _
    case vc6 => rename_i hb _ _ hn _ _ q hq; exact hb q ((next?_subarray_mem hn).2 ▸ hq)
    case vc8 => rename_i hb _ _ hn _ _ _ q hq; exact hb q ((next?_subarray_mem hn).2 ▸ hq)
    all_goals first
      | exact ‹ContC C P s₀ post _ _ _›
      | exact ‹ContC C P s₀ post _ _ _›.weaken (fun hp => hQ _ hp trivial)

/--
The variables `C` of `decl` are only bound by constants: not by parameters, not by join point
parameters (also of the join points of `lctx` that the body jumps to), and only by `let`s of
constants.
-/
@[expose]
public def Decl.ConstHyps (C : FVarId → Prop) (lctx : LCtx) (decl : Decl .impure) : Prop :=
  (∀ p ∈ decl.params.toList, ¬ C p.fvarId) ∧ match decl.value with
    | .code c =>
      Code.ConstLets C c
        ∧ ∀ j,
          Code.JumpsTo c j
            → ∀ d, (lctx.funDecls .impure)[j]? = some d → ∀ q ∈ d.params.toList, ¬ C q.fvarId
    | .extern .. => True

/-- The variables `C` of the body of `decl` are borrowed according to `V`. -/
@[expose]
public def Decl.ConstsBorrowed
    (C : FVarId → Prop) (V : Std.HashMap FVarId Ownedness) (decl : Decl .impure)
    : Prop :=
  ∀ c, decl.value = .code c → Code.ConstsBorrowed C (Borrowed V) c

private theorem ContC.post
    {C : FVarId → Prop} {P : State → Prop} {s₀ : CompilerM.State} {post : Unit → IAssn} {st : State}
    {c : CompilerM.Context} {s : CompilerM.State} (h : ContC C P s₀ post st c s)
    : post () st c s₀ ∧ s = s₀ :=
  ⟨h.2.2.2 st (CLe.refl C st), h.1⟩

private theorem loop_prog
    (decl : Decl .impure) (s₀ : CompilerM.State) (C : FVarId → Prop)
    (hpre : Decl.PreRC decl) (hH : Decl.ConstHyps C s₀.lctx decl) (fuel : Nat) (post : Unit → IAssn)
    : ⦃fun st c s =>
      s = s₀ ∧ CInv C st
        ∧ ∀ st', CInv C st' → Decl.ConstsBorrowed C st'.values decl → post () st' c s₀⦄
      Decl.analyzePropagatedBorrows.loop decl fuel
      ⦃post; fun _ => True⦄ := by
  rw [Decl.preRC_iff] at hpre
  unfold Decl.ConstHyps at hH
  induction fuel generalizing post <;> unfold Decl.analyzePropagatedBorrows.loop
    <;> rcases hv : decl.value with code | e
  all_goals
    try
      (
        rw [hv] at hpre hH
        have :=
          collectCode_prog s₀ C code hpre.1 hpre.2 hH.2.1 hH.2.2
            (fun _ => True)
            (fun st => Code.ConstsBorrowed C (Borrowed st.values) code)
            (Stable.true _)
            (fun _ _ h => h)
            fun _ _ c s =>
              s = s₀ ∧ ∀ st', CInv C st' → Decl.ConstsBorrowed C st'.values decl → post () st' c s₀
      )
  all_goals vcgen
  all_goals
    first
    | (rename_i _ hi hp; exact ⟨rfl, hi, trivial, fun _ _ => ⟨rfl, hp⟩⟩)
    | (rename_i hc _; exact hc.1)
    | (rename_i hc _; exact hc.2.1)
    | (rename_i hc _ _ hi hd; exact hc.post.1.2 _ hi hd)
    | (
        rename_i hc _
        obtain ⟨⟨-, h⟩, rfl⟩ := hc.post
        exact h _ hc.2.1 fun c' hc' => by rw [hv] at hc'; cases hc'; exact hc.2.2.1
      )
    | (rename_i _ hi hp; exact hp _ hi fun c hc => by rw [hv] at hc; cases hc)

private theorem initializeDecl_prog
    (decl : Decl .impure)
    (s₀ : CompilerM.State)
    (C : FVarId → Prop) (hps : ∀ p ∈ decl.params.toList, ¬ C p.fvarId)
    {post : Unit → IAssn} {epost : Exception → Prop}
    : ⦃fun st c s => s = s₀ ∧ CInv C st ∧ ∀ st', CInv C st' → post () st' c s₀⦄
      Decl.analyzePropagatedBorrows.initializeDecl decl
      ⦃post; epost⦄ := by
  unfold Decl.analyzePropagatedBorrows.initializeDecl
  split
  · vcgen invariants
      · fun _ _ _ st c s => s = s₀ ∧ CInv C st ∧ ∀ st', CInv C st' → post () st' c s₀
    all_goals
      first
      | assumption
      | (rename_i h _ hx; exact h _ hx)
      | (rename_i hc h; exact h _ hc)
      | (
          rename_i hl _ _ _ _ _ hc _
          exact hc.of_le (CLe.insert_not (hps _ (by rw [hl]; simp)) _ _)
        )
  · vcgen
    all_goals simp_all

/--
A successful run of `Decl.analyzePropagatedBorrows` on a declaration before the memory management
passes does not change the state, and maps the variables `C` of `decl` that are only bound by
constants to `.borrow`.
-/
public theorem Decl.analyzePropagatedBorrows_consts
    (decl : Decl .impure) (C : FVarId → Prop) {post : Std.HashMap FVarId Ownedness → CompilerM.Assn}
    : ⦃fun c s =>
      Decl.PreRC decl ∧ Decl.ConstHyps C s.lctx decl
        ∧ ∀ r, Decl.ConstsBorrowed C r decl → post r c s⦄
      decl.analyzePropagatedBorrows
      ⦃post; fun _ => True⦄ := by
  rw [CompilerM.triple_iff]
  rintro c s₀ ⟨hpre, hH, hp⟩
  have hgo : ⦃fun (st : State) c s =>
      s = s₀ ∧ CInv C st
        ∧ ∀ st' : State, CInv C st' → Decl.ConstsBorrowed C st'.values decl → post st'.values c s₀⦄
      Decl.analyzePropagatedBorrows.go decl
      ⦃fun _ (st : State) c s => s = s₀ ∧ post st.values c s; fun _ => True⦄ := by
    have hloop := loop_prog decl s₀ C hpre hH (2 * decl.numVarSlots)
    have hinit := fun post => @initializeDecl_prog decl s₀ C hH.1 post (fun _ => True)
    unfold Decl.analyzePropagatedBorrows.go
    vcgen
    all_goals
      first
      | assumption
      | (rename_i h _ hi hd; exact h _ hi hd)
      | (rename_i h _ _ _ hi hd; exact h _ hi hd)
  have :=
    CompilerM.triple_iff.1 (StateTCompilerM.run_triple _ { values := {}, modified := false } hgo) c
      s₀ ⟨rfl, fun z _ => .inl (by simp), fun st' _ hd => hp _ hd⟩
  have heq
      : decl.analyzePropagatedBorrows c s₀
        = Except.bind
          (StateT.run (Decl.analyzePropagatedBorrows.go decl)
            ({ values := {}, modified := false } : State) c s₀)
          (fun p => pure (p.1.2.values, p.2)) :=
    rfl
  rw [heq]
  split at this
  · rename_i hr; rw [hr]; obtain ⟨rfl, h⟩ := this; exact h
  · rename_i hr; rw [hr]; trivial

/-- A successful run of `Decl.analyzePropagatedBorrows` does not change the state. -/
@[spec]
public theorem Decl.analyzePropagatedBorrows_ro
    (decl : Decl .impure) {post : Std.HashMap FVarId Ownedness → CompilerM.Assn}
    : ⦃fun c s => Decl.PreRC decl ∧ ∀ r, post r c s⦄
      decl.analyzePropagatedBorrows
      ⦃post; fun _ => True⦄ := by
  refine ⟨fun c s h =>
    (Decl.analyzePropagatedBorrows_consts decl (fun _ => False)).le_wp c s
      ⟨h.1, ⟨fun _ _ h => h, ?_⟩, fun r _ => h.2 r⟩⟩
  split
  · refine ⟨Code.all_of_forall (fun s => ?_) _, fun _ _ _ _ _ _ h => h⟩
    unfold Head.lift
    cases Code.head s <;> first | trivial | exact fun h => h.elim | exact fun _ _ h => h
  all_goals trivial

end Lean.Compiler.LCNF.ResetReuseProof
