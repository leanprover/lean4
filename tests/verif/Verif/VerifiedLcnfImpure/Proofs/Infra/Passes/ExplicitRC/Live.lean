module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap
public import Std.Data.HashSet.Lemmas
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC

/-!
Facts about the live variables that `explicitRc` computes: how `addDescendants`, `useVar`, and
`addBorrows` change them. When the fuel of `addDescendants` suffices, the borrows that `addBorrows`
computes are closed under the derived value tree (`addBorrowsF_closed`).
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

/-- `x` is live or borrowed. -/
def _root_.Lean.Compiler.LCNF.LiveVars.Mem (L : LiveVars) (x : FVarId) : Prop :=
  L.vars.contains x = true ∨ L.borrows.contains x = true

/-- The parents of `c` as `addDescendants` reads them. -/
def parentsOf (D : DerivedValMap) (c : FVarId) : Array FVarId := (D.get! c).parents

/-- The children of `x` as `addDescendants` reads them. -/
def childrenOf (D : DerivedValMap) (x : FVarId) : List FVarId :=
  match D.get? x with
  | some info => info.children
  | none => []

/-- One visit of `addDescendants`. -/
def visitStep (D : DerivedValMap) (sa : FVarId → Bool) (L : LiveVars) (c : FVarId) : LiveVars :=
  if ((parentsOf D c).all fun p => L.vars.contains p || L.borrows.contains p) && sa c then
    L.insertBorrow c
  else
    L

/-- The variables that `addDescendants x` visits, with the fuel left for their descendants. -/
def visitList (D : DerivedValMap) (x : FVarId) : Nat → List (FVarId × Nat)
  | 0 => []
  | f + 1 => (childrenOf D x).flatMap fun c => (c, f) :: visitList D c f

theorem addDescendants_eq (D : DerivedValMap) (sa : FVarId → Bool)
    : ∀ (f : Nat) (x : FVarId) (L : LiveVars),
      addDescendants x D L sa f = (visitList D x f).foldl (fun L p => visitStep D sa L p.1) L
  | 0, _, _ => by simp [addDescendants, visitList]
  | f + 1, x, L => by
    simp only [addDescendants, visitList, childrenOf]
    cases h : D.get? x with
    | none => rfl
    | some info =>
      simp only
      generalize info.children = cs
      induction cs generalizing L with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, List.foldl_cons]
        rw [addDescendants_eq D sa f c, ih]
        rfl

/-! ## Basic facts -/

@[simp]
theorem _root_.Lean.Compiler.LCNF.LiveVars.insertBorrow_vars (L : LiveVars) (x : FVarId)
    : (L.insertBorrow x).vars = L.vars :=
  rfl

theorem _root_.Lean.Compiler.LCNF.LiveVars.insertBorrow_borrows (L : LiveVars) (x y : FVarId)
    : (L.insertBorrow x).borrows.contains y = (x == y || L.borrows.contains y) := by
  simp [LiveVars.insertBorrow]

theorem visitStep_vars (D : DerivedValMap) (sa : FVarId → Bool) (L : LiveVars) (c : FVarId)
    : (visitStep D sa L c).vars = L.vars := by
  unfold visitStep; split <;> rfl

theorem visitStep_mono
    (D : DerivedValMap) (sa : FVarId → Bool)
    (L : LiveVars) (c y : FVarId) (h : L.borrows.contains y = true)
    : (visitStep D sa L c).borrows.contains y = true := by
  unfold visitStep
  split
  · rw [LiveVars.insertBorrow_borrows, h, Bool.or_true]
  · exact h

/-- A visit of `c` adds `c` if all its parents are live or borrowed and `sa c` holds. -/
theorem visitStep_adds
    (D : DerivedValMap) (sa : FVarId → Bool) (L : LiveVars) (c : FVarId)
    (hp : ∀ p ∈ parentsOf D c, L.Mem p) (hs : sa c = true)
    : (visitStep D sa L c).borrows.contains c = true := by
  unfold visitStep
  have : ((parentsOf D c).all fun p => L.vars.contains p || L.borrows.contains p) = true := by
    rw [Array.all_eq_true']
    intro p hp'
    rcases hp p hp' with h | h <;> simp [h]
  rw [this, hs]
  simp [LiveVars.insertBorrow_borrows]

theorem visitStep_new
    (D : DerivedValMap) (sa : FVarId → Bool) (L : LiveVars) (c y : FVarId)
    (h : (visitStep D sa L c).borrows.contains y = true)
    : L.borrows.contains y = true ∨ (y = c ∧ sa c = true ∧ ∀ p ∈ parentsOf D c, L.Mem p) := by
  unfold visitStep at h
  split at h
  · rename_i hc
    rw [LiveVars.insertBorrow_borrows] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · simp only [beq_iff_eq] at h
      subst h
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hc
      refine .inr ⟨rfl, hc.2, fun p hp => ?_⟩
      have := hc.1 p hp
      simp only [Bool.or_eq_true] at this
      exact this
    · exact .inl h
  · exact .inl h

/-! ## Actions -/

inductive Act where
  | ins (r : FVarId)
  | visit (c : FVarId) (g : Nat)

def actStep (D : DerivedValMap) (sa : FVarId → Bool) (L : LiveVars) : Act → LiveVars
  | .ins r => L.insertBorrow r
  | .visit c _ => visitStep D sa L c

def visitActs (D : DerivedValMap) (x : FVarId) (f : Nat) : List Act :=
  (visitList D x f).map fun p => .visit p.1 p.2

theorem actStep_vars (D : DerivedValMap) (sa : FVarId → Bool) (L : LiveVars) (a : Act)
    : (actStep D sa L a).vars = L.vars := by
  cases a <;> simp [actStep, visitStep_vars]

theorem actStep_mono
    (D : DerivedValMap) (sa : FVarId → Bool)
    (L : LiveVars)
    (a : Act)
    (y : FVarId) (h : L.borrows.contains y = true)
    : (actStep D sa L a).borrows.contains y = true := by
  cases a
  · simp [actStep, LiveVars.insertBorrow_borrows, h]
  · exact visitStep_mono D sa L _ y h

theorem actStep_mem
    (D : DerivedValMap) (sa : FVarId → Bool) (L : LiveVars) (a : Act) (y : FVarId) (h : L.Mem y)
    : (actStep D sa L a).Mem y := by
  rcases h with h | h
  · exact .inl (by rw [actStep_vars]; exact h)
  · exact .inr (actStep_mono D sa L a y h)

theorem foldl_actStep_vars (D : DerivedValMap) (sa : FVarId → Bool)
    : ∀ (as : List Act) (L : LiveVars), (as.foldl (actStep D sa) L).vars = L.vars
  | [], _ => rfl
  | a :: as, L => by rw [List.foldl_cons, foldl_actStep_vars D sa as, actStep_vars]

theorem foldl_actStep_mono (D : DerivedValMap) (sa : FVarId → Bool)
    : ∀ (as : List Act) (L : LiveVars) (y : FVarId),
      L.borrows.contains y = true → (as.foldl (actStep D sa) L).borrows.contains y = true
  | [], _, _, h => h
  | a :: as, L, y, h => foldl_actStep_mono D sa as _ y (actStep_mono D sa L a y h)

theorem foldl_actStep_mem
    (D : DerivedValMap) (sa : FVarId → Bool) (as : List Act)
    (L : LiveVars) (y : FVarId) (h : L.Mem y)
    : (as.foldl (actStep D sa) L).Mem y := by
  rcases h with h | h
  · exact .inl (by rw [foldl_actStep_vars]; exact h)
  · exact .inr (foldl_actStep_mono D sa as L y h)

/-- What a fold of actions adds: inserted variables, and visited ones whose parents are present. -/
theorem foldl_actStep_new (D : DerivedValMap) (sa : FVarId → Bool)
    : ∀ (as : List Act) (L : LiveVars) (y : FVarId),
      (as.foldl (actStep D sa) L).borrows.contains y = true
        → L.borrows.contains y = true ∨ Act.ins y ∈ as
          ∨ ((∃ g, Act.visit y g ∈ as) ∧ sa y = true
            ∧ ∀ p ∈ parentsOf D y, (as.foldl (actStep D sa) L).Mem p)
  | [], _, _, h => .inl h
  | a :: as, L, y, h => by
    rcases foldl_actStep_new D sa as _ y h with h' | h' | ⟨⟨g, hg⟩, hs, hp⟩
    · cases a with
      | ins r =>
        simp only [actStep, LiveVars.insertBorrow_borrows, Bool.or_eq_true, beq_iff_eq] at h'
        rcases h' with rfl | h'
        · exact .inr (.inl (by simp))
        · exact .inl h'
      | visit c g =>
        rcases visitStep_new D sa L c y h' with h' | ⟨rfl, hs, hp⟩
        · exact .inl h'
        · refine .inr (.inr ⟨⟨g, by simp⟩, hs, fun p hpp => ?_⟩)
          rw [List.foldl_cons]
          exact foldl_actStep_mem D sa as _ p (actStep_mem D sa L _ p (hp p hpp))
    · exact .inr (.inl (List.mem_cons_of_mem _ h'))
    · exact .inr (.inr ⟨⟨g, List.mem_cons_of_mem _ hg⟩, hs, hp⟩)

/-! ## Closure -/

/--
Suppose that every action adding a parent `q` of `y` (with `y` a child of `q`) is followed by a
visit of `y`, and that if all parents of `y` are present initially, `y` is visited at all. Then, if
all parents of `y` are present at the end, `y` is visited at a point where all its parents are
present.
-/
theorem visit_after (D : DerivedValMap) (sa : FVarId → Bool) (y : FVarId)
    : ∀ (as : List Act) (L : LiveVars),
      (∀ as₁ a as₂ q,
          as = as₁ ++ a :: as₂ → q ∈ parentsOf D y → ¬ (as₁.foldl (actStep D sa) L).Mem q
            → (actStep D sa (as₁.foldl (actStep D sa) L) a).Mem q
            → ∃ g, Act.visit y g ∈ as₂)
        → ((∀ q ∈ parentsOf D y, L.Mem q) → ∃ g, Act.visit y g ∈ as)
        → (∀ q ∈ parentsOf D y, (as.foldl (actStep D sa) L).Mem q)
        → ∃ as₁ g as₂,
          as = as₁ ++ Act.visit y g :: as₂
            ∧ ∀ q ∈ parentsOf D y, (as₁.foldl (actStep D sa) L).Mem q := by
  intro as₀
  induction h : as₀.length generalizing as₀ with
  | zero =>
    intro L _ H2 hend
    rw [List.length_eq_zero_iff.1 h] at H2 hend
    obtain ⟨g, hg⟩ := H2 hend
    cases hg
  | succ n ih =>
    rcases List.eq_nil_or_concat as₀ with rfl | ⟨as, a, rfl⟩
    · simp at h
    simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff]
      at h ⊢
    intro L H1 H2 hend
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hend
    have hbefore : ∀ q ∈ parentsOf D y, (as.foldl (actStep D sa) L).Mem q := by
      intro q hq
      refine Classical.byContradiction fun hn => ?_
      obtain ⟨g, hg⟩ := H1 as a [] q rfl hq hn (hend q hq)
      cases hg
    by_cases ha : ∃ g, a = Act.visit y g
    · obtain ⟨g, rfl⟩ := ha
      exact ⟨as, g, [], rfl, hbefore⟩
    · have H1'
          : ∀ as₁ a' as₂ q,
            as = as₁ ++ a' :: as₂ → q ∈ parentsOf D y → ¬ (as₁.foldl (actStep D sa) L).Mem q
              → (actStep D sa (as₁.foldl (actStep D sa) L) a').Mem q
              → ∃ g, Act.visit y g ∈ as₂ := by
        intro as₁ a' as₂ q he hq hn hm
        obtain ⟨g, hg⟩ := H1 as₁ a' (as₂ ++ [a]) q (by rw [he]; simp) hq hn hm
        rcases List.mem_append.1 hg with hg | hg
        · exact ⟨g, hg⟩
        · simp only [List.mem_singleton] at hg
          exact absurd ⟨g, hg.symm⟩ ha
      have H2' : (∀ q ∈ parentsOf D y, L.Mem q) → ∃ g, Act.visit y g ∈ as := by
        intro h
        obtain ⟨g, hg⟩ := H2 h
        rcases List.mem_append.1 hg with hg | hg
        · exact ⟨g, hg⟩
        · simp only [List.mem_singleton] at hg
          exact absurd ⟨g, hg.symm⟩ ha
      obtain ⟨as₁, g, as₂, he, hp⟩ := ih as h L H1' H2' hbefore
      exact ⟨as₁, g, as₂ ++ [a], by rw [he]; simp, hp⟩

theorem added_of_visit_after
    (D : DerivedValMap)
    (sa : FVarId → Bool) (y : FVarId) (hs : sa y = true)
    {as₁ as₂ : List Act} {g : Nat} {L : LiveVars}
    (hp : ∀ q ∈ parentsOf D y, (as₁.foldl (actStep D sa) L).Mem q)
    : ((as₁ ++ Act.visit y g :: as₂).foldl (actStep D sa) L).borrows.contains y = true := by
  rw [List.foldl_append, List.foldl_cons]
  exact foldl_actStep_mono D sa as₂ _ y (visitStep_adds D sa _ y hp hs)

/-! ## The structure of the visits -/

/-- `path` is a path of children starting below `x`. -/
def IsPath (D : DerivedValMap) : FVarId → List FVarId → Prop
  | _, [] => True
  | x, c :: path => c ∈ childrenOf D x ∧ IsPath D c path

/-- All paths below `x` are shorter than `f`. -/
def PathsLt (D : DerivedValMap) (x : FVarId) (f : Nat) : Prop :=
  ∀ path, IsPath D x path → path ≠ [] → path.length < f

theorem PathsLt.child
    {D : DerivedValMap} {x c : FVarId} {f : Nat} (h : PathsLt D x (f + 1)) (hc : c ∈ childrenOf D x)
    : PathsLt D c f := by
  intro path hp hne
  have := h (c :: path) ⟨hc, hp⟩ (by simp)
  simp at this
  omega

theorem PathsLt.pos
    {D : DerivedValMap} {x c : FVarId} {f : Nat} (h : PathsLt D x f) (hc : c ∈ childrenOf D x)
    : 1 < f := by
  have := h [c] ⟨hc, trivial⟩ (by simp)
  simpa using this

/-- Every action that adds a parent of `y` is followed by a visit of `y`. -/
def Follows (D : DerivedValMap) (sa : FVarId → Bool) (y : FVarId) (L : LiveVars) (as : List Act)
    : Prop :=
  ∀ as₁ a as₂ q,
    as = as₁ ++ a :: as₂ → q ∈ parentsOf D y → ¬ (as₁.foldl (actStep D sa) L).Mem q
      → (actStep D sa (as₁.foldl (actStep D sa) L) a).Mem q
      → ∃ g, Act.visit y g ∈ as₂

theorem Follows.nil {D sa y L} : Follows D sa y L [] := by intro as₁ a as₂ q h; simp at h

theorem Follows.cons
    {D sa y L a as}
    (ha : ∀ q ∈ parentsOf D y, ¬ L.Mem q → (actStep D sa L a).Mem q → ∃ g, Act.visit y g ∈ as)
    (h : Follows D sa y (actStep D sa L a) as)
    : Follows D sa y L (a :: as) := by
  intro as₁ a' as₂ q he hq hn hm
  rcases as₁ with _ | ⟨b, as₁⟩
  · grind
  · simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h as₁ a' as₂ q rfl hq hn hm

theorem Follows.append
    {D sa y L as bs} (ha : Follows D sa y L as) (hb : Follows D sa y (as.foldl (actStep D sa) L) bs)
    : Follows D sa y L (as ++ bs) := by
  induction as generalizing L with
  | nil => exact hb
  | cons a as ih =>
    refine Follows.cons (fun q hq hn hm => ?_) (ih ?_ hb)
    · obtain ⟨g, hg⟩ := ha [] a as q rfl hq hn hm
      exact ⟨g, List.mem_append_left _ hg⟩
    · intro as₁ a' as₂ q he hq hn hm
      exact ha (a :: as₁) a' as₂ q (by rw [he]; rfl) hq hn hm

theorem Follows.flatMap {α : Type} {D sa y} (g : α → List Act)
    : ∀ (l : List α) {L : LiveVars},
      (∀ x ∈ l, ∀ L, Follows D sa y L (g x)) → Follows D sa y L (l.flatMap g)
  | [], _, _ => Follows.nil
  | x :: l, _, h => by
    rw [List.flatMap_cons]
    exact Follows.append (h x (by simp) _) (Follows.flatMap g l fun x hx => h x (by simp [hx]))

theorem mem_visitActs
    {D : DerivedValMap} {c y : FVarId} {f : Nat} (hy : y ∈ childrenOf D c) (hf : 1 ≤ f)
    : ∃ g, Act.visit y g ∈ visitActs D c f := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  refine ⟨f, ?_⟩
  simp only [visitActs, visitList, List.mem_map, List.mem_flatMap, List.mem_cons]
  exact ⟨(y, f), ⟨y, hy, .inl rfl⟩, rfl⟩

/--
The visits below `x` satisfy `Follows`, when the fuel suffices and every variable that is visited
and is a parent of `y` has `y` as a child.
-/
theorem follows_visitActs
    {D : DerivedValMap} {sa : FVarId → Bool} {y : FVarId}
    (hpar : ∀ p c, c ∈ childrenOf D p → c ∈ parentsOf D y → y ∈ childrenOf D c)
    : ∀ (f : Nat) (x : FVarId) (L : LiveVars), PathsLt D x f → Follows D sa y L (visitActs D x f)
  | 0, _, _, _ => by simp only [visitActs, visitList, List.map_nil]; exact Follows.nil
  | f + 1, x, L, hp => by
    simp only [visitActs, visitList, List.map_flatMap, List.map_cons]
    refine Follows.flatMap _ _ fun c hc L => Follows.cons (fun q hq hn hm => ?_) ?_
    · have hqc : q = c := by
        rcases hm with hm | hm
        · exact absurd (.inl (by rw [actStep, visitStep_vars] at hm; exact hm)) hn
        · rcases visitStep_new D sa L c q hm with hm | ⟨rfl, -⟩
          · exact absurd (.inr hm) hn
          · rfl
      subst hqc
      have hyc := hpar x q hc hq
      exact mem_visitActs hyc (Nat.le_of_lt (PathsLt.pos (hp.child hc) hyc))
    · exact follows_visitActs hpar f c _ (hp.child hc)

theorem mem_visitList_child {D : DerivedValMap}
    : ∀ (f : Nat) (x c : FVarId) (g : Nat), (c, g) ∈ visitList D x f → ∃ p, c ∈ childrenOf D p
  | 0, _, _, _, h => by simp [visitList] at h
  | f + 1, x, c, g, h => by
    simp only [visitList, List.mem_flatMap, List.mem_cons, Prod.mk.injEq] at h
    obtain ⟨d, hd, ⟨rfl, -⟩ | h⟩ := h
    · exact ⟨x, hd⟩
    · exact mem_visitList_child f d c g h

theorem foldl_visitActs
    (D : DerivedValMap) (sa : FVarId → Bool) (x : FVarId) (f : Nat) (L : LiveVars)
    : (visitActs D x f).foldl (actStep D sa) L = addDescendants x D L sa f := by
  rw [addDescendants_eq, visitActs, List.foldl_map]
  rfl

/-! ## `addBorrows` -/

def acts₁ (ctx : Context) : List Act :=
  ctx.unconditionalBorrows.flatMap fun r =>
    .ins r :: visitActs ctx.derivedValMap r ctx.derivedValMap.size

def actsOf (D : DerivedValMap) (xs : List FVarId) : List Act :=
  xs.flatMap fun x => visitActs D x D.size

def saOf (L₀ : LiveVars) (y : FVarId) : Bool := ! L₀.vars.contains y

def L₁Of (ctx : Context) (L₀ : LiveVars) : LiveVars :=
  (acts₁ ctx).foldl (actStep ctx.derivedValMap (saOf L₀)) L₀

def L₂Of (ctx : Context) (L₀ : LiveVars) : LiveVars :=
  (actsOf ctx.derivedValMap L₀.vars.toList).foldl (actStep ctx.derivedValMap (saOf L₀))
    (L₁Of ctx L₀)

theorem addBorrowsF_eq (ctx : Context) (L₀ : LiveVars)
    : addBorrowsF ctx L₀
      = (actsOf ctx.derivedValMap (L₂Of ctx L₀).borrows.toList).foldl
        (actStep ctx.derivedValMap (saOf L₀)) (L₂Of ctx L₀) := by
  have h1
      : ∀ (l : List FVarId) (L : LiveVars),
        l.foldl
            (fun L x =>
              addDescendants x ctx.derivedValMap (L.insertBorrow x) fun y => ! L₀.vars.contains y)
            L
          = (l.flatMap fun r =>
              .ins r :: visitActs ctx.derivedValMap r ctx.derivedValMap.size).foldl
            (actStep ctx.derivedValMap (saOf L₀)) L := by
    intro l
    induction l with
    | nil => intro L; rfl
    | cons r l ih =>
      intro L
      simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, List.cons_append]
      rw [ih, foldl_visitActs]
      rfl
  have h2
      : ∀ (l : List FVarId) (L : LiveVars),
        l.foldl (fun L x => addDescendants x ctx.derivedValMap L fun y => ! L₀.vars.contains y) L
          = (actsOf ctx.derivedValMap l).foldl (actStep ctx.derivedValMap (saOf L₀)) L := by
    intro l
    induction l with
    | nil => intro L; rfl
    | cons r l ih =>
      intro L
      simp only [List.foldl_cons, actsOf, List.flatMap_cons, List.foldl_append]
      rw [foldl_visitActs]
      exact ih _
  unfold addBorrowsF
  simp only [Std.HashSet.fold_eq_foldl_toList, h1, h2]
  rfl

def allActs (ctx : Context) (L₀ : LiveVars) : List Act :=
  acts₁ ctx ++ actsOf ctx.derivedValMap L₀.vars.toList
    ++ actsOf ctx.derivedValMap (L₂Of ctx L₀).borrows.toList

theorem addBorrowsF_eq' (ctx : Context) (L₀ : LiveVars)
    : addBorrowsF ctx L₀ = (allActs ctx L₀).foldl (actStep ctx.derivedValMap (saOf L₀)) L₀ := by
  rw [addBorrowsF_eq, allActs, List.foldl_append, List.foldl_append]
  rfl

theorem addBorrowsF_vars (ctx : Context) (L₀ : LiveVars) : (addBorrowsF ctx L₀).vars = L₀.vars := by
  rw [addBorrowsF_eq', foldl_actStep_vars]

theorem addBorrowsF_mono
    (ctx : Context) (L₀ : LiveVars) (y : FVarId) (h : L₀.borrows.contains y = true)
    : (addBorrowsF ctx L₀).borrows.contains y = true := by
  rw [addBorrowsF_eq']; exact foldl_actStep_mono _ _ _ _ y h

theorem addBorrowsF_mem (ctx : Context) (L₀ : LiveVars) (y : FVarId) (h : L₀.Mem y)
    : (addBorrowsF ctx L₀).Mem y := by
  rw [addBorrowsF_eq']; exact foldl_actStep_mem _ _ _ _ y h

theorem foldl_actStep_ins (D : DerivedValMap) (sa : FVarId → Bool)
    : ∀ (as : List Act) (L : LiveVars) (y : FVarId),
      Act.ins y ∈ as → (as.foldl (actStep D sa) L).borrows.contains y = true
  | [], _, _, h => by cases h
  | a :: as, L, y, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact foldl_actStep_mono D sa as _ y (by simp [actStep, LiveVars.insertBorrow_borrows])
    · exact foldl_actStep_ins D sa as _ y h

theorem addBorrowsF_uncond
    (ctx : Context) (L₀ : LiveVars) (y : FVarId) (h : y ∈ ctx.unconditionalBorrows)
    : (addBorrowsF ctx L₀).borrows.contains y = true := by
  rw [addBorrowsF_eq']
  refine foldl_actStep_ins _ _ _ _ y ?_
  simp only [allActs, acts₁, List.mem_append, List.mem_flatMap, List.mem_cons]
  exact .inl (.inl ⟨y, h, .inl rfl⟩)

theorem mem_actsOf_visit
    {D : DerivedValMap} {xs : List FVarId} {y : FVarId} {g : Nat} (h : Act.visit y g ∈ actsOf D xs)
    : ∃ p, y ∈ childrenOf D p := by
  simp only [actsOf, visitActs, List.mem_flatMap, List.mem_map, Act.visit.injEq] at h
  obtain ⟨x, -, ⟨c, g'⟩, hc, rfl, rfl⟩ := h
  exact mem_visitList_child _ _ _ _ hc

theorem mem_allActs_visit
    {ctx : Context} {L₀ : LiveVars} {y : FVarId} {g : Nat} (h : Act.visit y g ∈ allActs ctx L₀)
    : ∃ p, y ∈ childrenOf ctx.derivedValMap p := by
  simp only [allActs, List.mem_append] at h
  rcases h with (h | h) | h
  · simp only [acts₁, visitActs, List.mem_flatMap, List.mem_cons, List.mem_map, reduceCtorEq,
        false_or, Act.visit.injEq]
      at h
    obtain ⟨r, -, ⟨c, g'⟩, hc, rfl, rfl⟩ := h
    exact mem_visitList_child _ _ _ _ hc
  · exact mem_actsOf_visit h
  · exact mem_actsOf_visit h

/--
What `addBorrows` adds: unconditional borrows, and visited variables whose parents are present.
-/
theorem addBorrowsF_new
    (ctx : Context) (L₀ : LiveVars) (y : FVarId)
    (h : (addBorrowsF ctx L₀).borrows.contains y = true)
    : L₀.borrows.contains y = true ∨ y ∈ ctx.unconditionalBorrows
      ∨ ((∃ p, y ∈ childrenOf ctx.derivedValMap p) ∧ L₀.vars.contains y = false
        ∧ ∀ q ∈ parentsOf ctx.derivedValMap y, (addBorrowsF ctx L₀).Mem q) := by
  rw [addBorrowsF_eq'] at h ⊢
  rcases foldl_actStep_new _ _ _ _ y h with h | h | ⟨⟨g, hg⟩, hs, hp⟩
  · exact .inl h
  · simp_all [allActs, acts₁, actsOf, visitActs, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.mem_map, reduceCtorEq, and_false]
  · right
    right
    refine ⟨mem_allActs_visit hg, ?_, hp⟩
    simpa [saOf] using hs

/-- The borrows of `addBorrows` are closed under the derived value tree. -/
theorem addBorrowsF_closed
    (ctx : Context) (L₀ : LiveVars) (y : FVarId)
    (hpaths : ∀ x, PathsLt ctx.derivedValMap x ctx.derivedValMap.size)
    (hpar : ∀ p c,
      c ∈ childrenOf ctx.derivedValMap p → c ∈ parentsOf ctx.derivedValMap y
        → y ∈ childrenOf ctx.derivedValMap c)
    (hroot : ∀ r ∈ ctx.unconditionalBorrows,
      r ∈ parentsOf ctx.derivedValMap y → y ∈ childrenOf ctx.derivedValMap r)
    (hy : ∃ p ∈ parentsOf ctx.derivedValMap y, y ∈ childrenOf ctx.derivedValMap p)
    (hs : L₀.vars.contains y = false)
    (hend : ∀ q ∈ parentsOf ctx.derivedValMap y, (addBorrowsF ctx L₀).Mem q)
    : (addBorrowsF ctx L₀).borrows.contains y = true := by
  have hsa : saOf L₀ y = true := by simp [saOf, hs]
  rw [addBorrowsF_eq'] at hend ⊢
  have hfol : Follows ctx.derivedValMap (saOf L₀) y L₀ (allActs ctx L₀) := by
    have hv
        : ∀ x L,
          Follows ctx.derivedValMap (saOf L₀) y L
            (visitActs ctx.derivedValMap x ctx.derivedValMap.size) := fun x L =>
      follows_visitActs hpar _ x L (hpaths x)
    refine Follows.append (Follows.append ?_ (Follows.flatMap _ _ fun x _ L => hv x L))
      (Follows.flatMap _ _ fun x _ L => hv x L)
    refine Follows.flatMap _ _ fun r hr L => Follows.cons (fun q hq hn hm => ?_) (hv r _)
    have hqr : q = r := by
      rcases hm with hm | hm
      · exact absurd (.inl (by simpa [actStep] using hm)) hn
      · simp only [actStep, LiveVars.insertBorrow_borrows, Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with rfl | hm
        · rfl
        · exact absurd (.inr hm) hn
    subst hqr
    have hyc := hroot q hr hq
    exact mem_visitActs hyc (Nat.le_of_lt (PathsLt.pos (hpaths q) hyc))
  have H2
      : (∀ q ∈ parentsOf ctx.derivedValMap y, L₀.Mem q) → ∃ g, Act.visit y g ∈ allActs ctx L₀ := by
    intro hall
    obtain ⟨p, hp, hyp⟩ := hy
    have hpos := Nat.le_of_lt (PathsLt.pos (hpaths p) hyp)
    obtain ⟨g, hg⟩ := mem_visitActs (f := ctx.derivedValMap.size) hyp hpos
    refine ⟨g, ?_⟩
    rcases hall p hp with h | h
    · simp only [allActs, List.mem_append]
      left
      right
      simp only [actsOf, List.mem_flatMap]
      exact ⟨p, by simpa using h, hg⟩
    · simp only [allActs, List.mem_append]
      right
      simp only [actsOf, List.mem_flatMap]
      refine ⟨p, ?_, hg⟩
      have : (L₂Of ctx L₀).borrows.contains p = true := by
        unfold L₂Of L₁Of
        exact foldl_actStep_mono _ _ _ _ p (foldl_actStep_mono _ _ _ _ p h)
      simpa using this
  obtain ⟨as₁, g, as₂, he, hp⟩ := visit_after _ _ y _ L₀ hfol H2 hend
  rw [he]
  exact added_of_visit_after _ _ y hsa hp

/-! ## Fuel -/

/-- The derived value tree is acyclic, ranked by `rk`, and its children are keys. -/
structure Ranked (D : DerivedValMap) (rk : FVarId → Nat) : Prop where
  child_key : ∀ p c, c ∈ childrenOf D p → c ∈ D
  child_rank : ∀ p c, c ∈ childrenOf D p → rk p < rk c

theorem childrenOf_key {D : DerivedValMap} {x c : FVarId} (h : c ∈ childrenOf D x) : x ∈ D := by
  unfold childrenOf at h
  split at h
  · rename_i heq
    exact Std.TreeMap.mem_iff_isSome_getElem?.2 (by rw [← Std.TreeMap.get?_eq_getElem?, heq]; rfl)
  · cases h

theorem IsPath.chain {D : DerivedValMap} {rk : FVarId → Nat} (hr : Ranked D rk)
    : ∀ (x : FVarId) (path : List FVarId),
      IsPath D x path → (∀ c ∈ path, rk x < rk c ∧ c ∈ D) ∧ (path.Pairwise fun a b => rk a < rk b)
  | _, [], _ => ⟨by simp, .nil⟩
  | x, c :: path, ⟨hc, hp⟩ => by
    obtain ⟨h1, h2⟩ := IsPath.chain hr c path hp
    refine ⟨fun d hd => ?_, List.pairwise_cons.2 ⟨fun d hd => (h1 d hd).1, h2⟩⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨hr.child_rank _ _ hc, hr.child_key _ _ hc⟩
    · exact ⟨Nat.lt_trans (hr.child_rank _ _ hc) (h1 d hd).1, (h1 d hd).2⟩

theorem pathsLt_of_ranked {D : DerivedValMap} {rk : FVarId → Nat} (hr : Ranked D rk) (x : FVarId)
    : PathsLt D x D.size := by
  intro path hp hne
  obtain ⟨h1, h2⟩ := IsPath.chain hr x path hp
  obtain ⟨c, path', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : x ∈ D := childrenOf_key hp.1
  have hnd : (x :: c :: path').Nodup := by
    refine List.pairwise_cons.2 ⟨fun d hd e => Nat.ne_of_lt (h1 d hd).1 (congrArg rk e), ?_⟩
    exact h2.imp fun h e => Nat.ne_of_lt h (congrArg rk e)
  have hsub : ∀ d ∈ x :: c :: path', d ∈ D.keys := by grind
  have := List.Nodup.length_le_of_subset hnd hsub
  rw [Std.TreeMap.length_keys] at this
  simp at this ⊢
  omega

/-! ## `useVars`, `useVar`, and `useArgs` -/

theorem actsOf_no_ins {D : DerivedValMap} {xs : List FVarId} {y : FVarId}
    : Act.ins y ∉ actsOf D xs := by
  simp [actsOf, visitActs]

def collectStep (p : LiveVars × Array FVarId) (x : FVarId) : LiveVars × Array FVarId :=
  if !p.1.vars.contains x then
    ({ p.1 with vars := p.1.vars.insert x }, p.2.push x)
  else
    p

theorem collectLastUses_eq (xs : Array FVarId) (L : LiveVars)
    : collectLastUses xs L = xs.toList.foldl collectStep (L, #[]) := by
  unfold collectLastUses
  rw [← Array.foldl_toList]
  rfl

theorem collectFold_borrows
    : ∀ (l : List FVarId) (p : LiveVars × Array FVarId),
      (l.foldl collectStep p).1.borrows = p.1.borrows
  | [], _ => rfl
  | x :: l, p => by
    rw [List.foldl_cons, collectFold_borrows l]
    unfold collectStep
    split <;> rfl

theorem collectFold_vars
    : ∀ (l : List FVarId) (p : LiveVars × Array FVarId) (y : FVarId),
      (l.foldl collectStep p).1.vars.contains y = true
        ↔ y ∈ l ∨ p.1.vars.contains y = true
  | [], _, _ => by simp
  | x :: l, p, y => by
    rw [List.foldl_cons, collectFold_vars l]
    unfold collectStep
    split
    · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      grind
    · rename_i h
      simp only [Bool.not_eq_true', Bool.not_eq_false] at h
      simp only [List.mem_cons]
      grind

theorem collectLastUses_borrows (xs : Array FVarId) (L : LiveVars)
    : (collectLastUses xs L).1.borrows = L.borrows := by
  rw [collectLastUses_eq, collectFold_borrows]

theorem collectLastUses_vars (xs : Array FVarId) (L : LiveVars) (y : FVarId)
    : (collectLastUses xs L).1.vars.contains y = true ↔ y ∈ xs ∨ L.vars.contains y = true := by
  rw [collectLastUses_eq, collectFold_vars]
  simp

theorem descFold_eq_acts (D : DerivedValMap) (L₁ : LiveVars)
    : ∀ (lu : List FVarId) (L : LiveVars), L.vars = L₁.vars →
      lu.foldl (fun L x => addDescendants x D L fun y => !L.vars.contains y) L
        = (actsOf D lu).foldl (actStep D (saOf L₁)) L
  | [], _, _ => rfl
  | x :: lu, L, hv => by
    simp only [List.foldl_cons, actsOf, List.flatMap_cons, List.foldl_append]
    have h1 : addDescendants x D L (fun y => !L.vars.contains y) =
        (visitActs D x D.size).foldl (actStep D (saOf L₁)) L := by
      rw [foldl_visitActs, hv]; rfl
    rw [h1]
    exact descFold_eq_acts D L₁ lu _ (by rw [foldl_actStep_vars, hv])

theorem useVarsF_eq_acts (ctx : Context) (xs : Array FVarId) (L : LiveVars)
    : useVarsF ctx xs L
      = (actsOf ctx.derivedValMap (collectLastUses xs L).2.toList).foldl
        (actStep ctx.derivedValMap (saOf (collectLastUses xs L).1)) (collectLastUses xs L).1 := by
  unfold useVarsF
  dsimp only
  rw [← Array.foldl_toList]
  exact descFold_eq_acts ctx.derivedValMap _ _ _ rfl

theorem useVarsF_vars (ctx : Context) (xs : Array FVarId) (L : LiveVars) (y : FVarId)
    : (useVarsF ctx xs L).vars.contains y = true ↔ y ∈ xs ∨ L.vars.contains y = true := by
  rw [useVarsF_eq_acts, foldl_actStep_vars, collectLastUses_vars]

theorem useVarsF_mono
    (ctx : Context) (xs : Array FVarId) (L : LiveVars) (y : FVarId)
    (h : L.borrows.contains y = true)
    : (useVarsF ctx xs L).borrows.contains y = true := by
  rw [useVarsF_eq_acts]
  exact foldl_actStep_mono _ _ _ _ y (by rw [collectLastUses_borrows]; exact h)

theorem useVarsF_mem
    (ctx : Context) (xs : Array FVarId) (L : LiveVars) (y : FVarId) (h : L.Mem y)
    : (useVarsF ctx xs L).Mem y := by
  rcases h with h | h
  · exact .inl ((useVarsF_vars ctx xs L y).2 (.inr h))
  · exact .inr (useVarsF_mono ctx xs L y h)

theorem useVarsF_new
    (ctx : Context) (xs : Array FVarId) (L : LiveVars) (y : FVarId)
    (h : (useVarsF ctx xs L).borrows.contains y = true)
    : L.borrows.contains y = true
      ∨ (L.vars.contains y = false ∧ y ∉ xs ∧ (∃ p, y ∈ childrenOf ctx.derivedValMap p)
        ∧ ∀ q ∈ parentsOf ctx.derivedValMap y, (useVarsF ctx xs L).Mem q) := by
  rw [useVarsF_eq_acts] at h ⊢
  rcases foldl_actStep_new _ _ _ _ y h with h | h | ⟨⟨g, hg⟩, hs, hp⟩
  · rw [collectLastUses_borrows] at h; exact .inl h
  · exact absurd h actsOf_no_ins
  · right
    simp only [saOf, Bool.not_eq_true'] at hs
    have hns : ¬ (y ∈ xs ∨ L.vars.contains y = true) := by
      rw [← collectLastUses_vars]; simp [hs]
    refine ⟨Bool.eq_false_iff.2 fun hv => hns (.inr hv), fun hx => hns (.inl hx),
      mem_actsOf_visit hg, hp⟩

theorem Arg.impure_cases : ∀ a : Arg .impure, a = .erased ∨ ∃ x, a = .fvar x
  | .erased => .inl rfl
  | .fvar x => .inr ⟨x, rfl⟩

def argsUsedStep (acc : Array FVarId) (arg : Arg .impure) : Array FVarId :=
  match arg with
  | .fvar x => acc.push x
  | .erased => acc

theorem argsUsed_foldl_list
    : ∀ (l : List (Arg .impure)) (acc : Array FVarId),
      l.foldl argsUsedStep acc = acc ++ l.foldl argsUsedStep #[]
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons]
    rcases Arg.impure_cases a with rfl | ⟨x, rfl⟩
    · exact argsUsed_foldl_list l acc
    · simp only [argsUsedStep]
      rw [argsUsed_foldl_list l (acc.push x), argsUsed_foldl_list l (#[].push x)]
      simp only [Array.push_eq_append, Array.empty_append, Array.append_assoc]

theorem argsUsed_foldl (acc : Array FVarId) (args : Array (Arg .impure))
    : args.foldl argsUsedStep acc = acc ++ argsUsed args := by
  unfold argsUsed
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact argsUsed_foldl_list args.toList acc

theorem mem_argsUsed_list
    : ∀ (l : List (Arg .impure)) (acc : Array FVarId) (y : FVarId),
      y ∈ l.foldl argsUsedStep acc ↔ y ∈ acc ∨ Arg.fvar y ∈ l
  | [], acc, y => by simp
  | a :: l, acc, y => by
    rw [List.foldl_cons, mem_argsUsed_list l]
    rcases Arg.impure_cases a with rfl | ⟨x, rfl⟩
    · simp [argsUsedStep]
    · simp only [argsUsedStep, Array.mem_push, List.mem_cons, Arg.fvar.injEq]
      grind

theorem mem_argsUsed (args : Array (Arg .impure)) (y : FVarId)
    : y ∈ argsUsed args ↔ Arg.fvar y ∈ args := by
  change y ∈ args.foldl argsUsedStep #[] ↔ Arg.fvar y ∈ args
  rw [← Array.foldl_toList]
  simpa using mem_argsUsed_list args.toList #[] y

theorem useVarF_vars (ctx : Context) (x : FVarId) (L : LiveVars) (y : FVarId)
    : (useVarF ctx x L).vars.contains y = (x == y || L.vars.contains y) := by
  rw [Bool.eq_iff_iff]
  simp only [useVarF, useVarsF_vars, List.mem_toArray, List.mem_singleton, Bool.or_eq_true,
    beq_iff_eq]
  exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl

theorem useVarF_mono
    (ctx : Context) (x : FVarId) (L : LiveVars) (y : FVarId) (h : L.borrows.contains y = true)
    : (useVarF ctx x L).borrows.contains y = true :=
  useVarsF_mono ctx #[x] L y h

theorem useVarF_mem
    (ctx : Context) (x : FVarId) (L : LiveVars) (y : FVarId) (h : L.Mem y)
    : (useVarF ctx x L).Mem y :=
  useVarsF_mem ctx #[x] L y h

theorem useVarF_new
    (ctx : Context) (x : FVarId) (L : LiveVars) (y : FVarId)
    (h : (useVarF ctx x L).borrows.contains y = true)
    : L.borrows.contains y = true
      ∨ (L.vars.contains y = false ∧ y ≠ x ∧ (∃ p, y ∈ childrenOf ctx.derivedValMap p)
        ∧ ∀ q ∈ parentsOf ctx.derivedValMap y, (useVarF ctx x L).Mem q) := by
  simpa [useVarF] using useVarsF_new ctx #[x] L y h

theorem useArgsF_vars (ctx : Context) (args : Array (Arg .impure)) (L : LiveVars) (y : FVarId)
    : (useArgsF ctx args L).vars.contains y = true
      ↔ (Arg.fvar y ∈ args ∨ L.vars.contains y = true) := by
  rw [useArgsF, useVarsF_vars, mem_argsUsed]

theorem useArgsF_mono
    (ctx : Context) (args : Array (Arg .impure))
    (L : LiveVars) (y : FVarId) (h : L.borrows.contains y = true)
    : (useArgsF ctx args L).borrows.contains y = true :=
  useVarsF_mono ctx (argsUsed args) L y h

theorem useArgsF_mem
    (ctx : Context) (args : Array (Arg .impure)) (L : LiveVars) (y : FVarId) (h : L.Mem y)
    : (useArgsF ctx args L).Mem y :=
  useVarsF_mem ctx (argsUsed args) L y h

theorem useArgsF_new
    (ctx : Context) (args : Array (Arg .impure)) (L : LiveVars) (y : FVarId)
    (h : (useArgsF ctx args L).borrows.contains y = true)
    : L.borrows.contains y = true
      ∨ (L.vars.contains y = false ∧ Arg.fvar y ∉ args ∧ (∃ p, y ∈ childrenOf ctx.derivedValMap p)
        ∧ ∀ q ∈ parentsOf ctx.derivedValMap y, (useArgsF ctx args L).Mem q) := by
  simpa [useArgsF, mem_argsUsed] using useVarsF_new ctx (argsUsed args) L y h

end Lean.Compiler.LCNF.ExplicitRcModel
