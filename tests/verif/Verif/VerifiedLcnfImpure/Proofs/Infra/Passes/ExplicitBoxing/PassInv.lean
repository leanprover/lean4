module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.HashMap
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Cache
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Mono
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Attach
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx
import all Init.Meta.Defs
import all Lean.Compiler.LCNF.Types

/-!
Invariants and frame conditions for the proof that `explicitBoxing` satisfies its specification:
the variables that the name generator produced in a step (`GenRange`), the impure declaration store
and the auxiliary declaration cache (`Store`), what a step leaves unchanged (`LFrame`), the facts
about the local context that the traversal of code relies on (`PInv`, `LInv`, `lctxType`,
`Code.InLCtx.lframe`), what a step records in the local context (`LetsRec`), and the inserted casts
(`CastDecls`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof

open Sem InternalizeSpec ImpureType

/-! ## The impure declaration store and the auxiliary declaration cache -/

/-- The global state at the start of the pass, and the input declarations. -/
structure Glob where
  env : Environment
  sigs : Std.HashMap Name (Signature .impure)
  rls : Std.HashMap Name ResultLayout
  decls : Std.HashMap Name (Decl .impure)
  cache : List (AuxDeclCacheKey × Name)
  input : Array (Decl .impure)
  ngen : NameGenerator
  lctx : LCtx

/-- The input expects only types of impure LCNF of its variables. -/
def GKnown (G : Glob) : Prop := ∀ d ∈ G.input, Decl.ExpectsKnown G.sigs G.rls d

/-- `v` is the value of a `let` of an input declaration whose type `correctType` corrects to `t`. -/
def ConstTyped (G : Glob) (v : LetValue .impure) (t : Expr) : Prop :=
  ∃ src ∈ G.input.toList, ∃ c ld,
    src.value = .code c ∧ ld ∈ Code.letDecls c ∧ ld.value = v ∧ t = correctType G.sigs ld.type v

def saveSigs (sigs : Std.HashMap Name (Signature .impure)) (ds : List (Decl .impure))
    : Std.HashMap Name (Signature .impure) :=
  ds.foldl (fun m d => m.insert d.name d.toSignature) sigs

def saveDecls (decls : Std.HashMap Name (Decl .impure)) (ds : List (Decl .impure))
    : Std.HashMap Name (Decl .impure) :=
  ds.foldl (fun m d => m.insert d.name d) decls

/-- An auxiliary declaration boxing a constant. -/
def AuxOk (d : Decl .impure) : Prop := ∃ v t₁ t₂, IsConst v ∧ BoxConstDecl v t₁ t₂ d

/--
A new cache entry names an auxiliary declaration of `auxs` boxing the cached constant, with the same
types as the cached declaration.
-/
def EntryOk (auxs : List (Decl .impure)) (e : AuxDeclCacheKey × Name) : Prop :=
  ∃ (d : Decl .impure) (v : LetValue .impure) (t₁ t₂ : Expr),
    e.1 = ⟨.impure, d⟩ ∧ IsConst v ∧ BoxConstDeclEx v t₁ t₂ d
      ∧ ∃ a ∈ auxs, a.name = e.2 ∧ BoxConstDeclEx v t₁ t₂ a

/--
The state relative to the global state `G` at the start of the pass, after saving the declarations
`news`, of which `auxs` are the auxiliary declarations.
-/
structure Store (G : Glob) (auxs news : List (Decl .impure)) (s : CompilerM.State) : Prop where
  env : s.env = G.env
  sigs : s.impureSigs = saveSigs G.sigs news
  rls : s.resultLayouts = G.rls
  decls : s.impureDecls = saveDecls G.decls news
  auxOk : ∀ d ∈ auxs, AuxOk d
  cache : ∃ new, s.auxDeclCache = new ++ G.cache ∧ ∀ e ∈ new, EntryOk auxs e

theorem saveSigs_append (sigs : Std.HashMap Name (Signature .impure)) (ds ds' : List (Decl .impure))
    : saveSigs sigs (ds ++ ds') = saveSigs (saveSigs sigs ds) ds' := by
  simp [saveSigs, List.foldl_append]

theorem saveDecls_append (decls : Std.HashMap Name (Decl .impure)) (ds ds' : List (Decl .impure))
    : saveDecls decls (ds ++ ds') = saveDecls (saveDecls decls ds) ds' := by
  simp [saveDecls, List.foldl_append]

theorem saveSigs_getElem? (sigs : Std.HashMap Name (Signature .impure))
    : ∀ (ds : List (Decl .impure)) (f : Name) (sig : Signature .impure),
      (saveSigs sigs ds)[f]? = some sig → sigs[f]? = some sig ∨ ∃ d ∈ ds, sig = d.toSignature
  | [], f, sig, h => Or.inl h
  | d :: ds, f, sig, h => by
    rcases saveSigs_getElem? (sigs.insert d.name d.toSignature) ds f sig h with h | ⟨d', hd', rfl⟩
    · grind
    · exact Or.inr ⟨d', by simp [hd'], rfl⟩

theorem saveSigs_isSome (sigs : Std.HashMap Name (Signature .impure))
    : ∀ (ds : List (Decl .impure)) (f : Name), (sigs[f]?).isSome → ((saveSigs sigs ds)[f]?).isSome
  | [], _, h => h
  | d :: ds, f, h =>
    saveSigs_isSome _ ds f
      (by simp only [Std.HashMap.getElem?_insert, beq_iff_eq]; split <;> simp_all)

/-! ## Frames -/

/-- `l'` keeps the join points of `l` with their parameters. -/
def FunsKept (l l' : LCtx) : Prop :=
  ∀ (j : FVarId) (d : FunDecl .impure),
    (l.funDecls .impure)[j]? = some d
      → ∃ d' : FunDecl .impure, (l'.funDecls .impure)[j]? = some d' ∧ d'.params = d.params

/--
A step from `s` to `s'` only changes the `let` declarations of the local context for the variables
`S` and the variables it generates, keeps its parameters, and keeps its join points with their
parameters. It extends the auxiliary declarations of the current declaration and the cache.
-/
structure LFrame (S : FVarId → Prop) (s s' : CompilerM.State) : Prop where
  ngen : NGLe s.ngen s'.ngen
  lets
    : ∀ x,
      ¬ S x → ¬ GenRange s.ngen s'.ngen x
        → (s'.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]?
  params : s'.lctx.params .impure = s.lctx.params .impure
  funsEq : ∀ j, ¬ S j → (s'.lctx.funDecls .impure)[j]? = (s.lctx.funDecls .impure)[j]?
  funsKept : FunsKept s.lctx s'.lctx
  cache : ∃ more, s'.auxDeclCache = more ++ s.auxDeclCache

theorem LFrame.refl (S : FVarId → Prop) (s : CompilerM.State) : LFrame S s s :=
  ⟨NGLe.refl _, fun _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ d h => ⟨d, h, rfl⟩, [], rfl⟩

theorem LFrame.trans
    {S S' T : FVarId → Prop} {s₁ s₂ s₃ : CompilerM.State}
    (h₁ : LFrame S s₁ s₂) (h₂ : LFrame S' s₂ s₃) (hS : ∀ x, S x → T x) (hS' : ∀ x, S' x → T x)
    : LFrame T s₁ s₃ where
  ngen := h₁.ngen.trans h₂.ngen
  lets x hx hg := by
    rw [h₂.lets x (fun h => hx (hS' x h)) (fun h => hg (GenRange.trans h₁.ngen h₂.ngen (Or.inr h))),
      h₁.lets x (fun h => hx (hS x h)) (fun h => hg (GenRange.trans h₁.ngen h₂.ngen (Or.inl h)))]
  params := h₂.params.trans h₁.params
  funsEq j hj := (h₂.funsEq j fun h => hj (hS' j h)).trans (h₁.funsEq j fun h => hj (hS j h))
  funsKept j d h := by
    obtain ⟨d₁, h₁', e₁⟩ := h₁.funsKept j d h
    obtain ⟨d₂, h₂', e₂⟩ := h₂.funsKept j d₁ h₁'
    exact ⟨d₂, h₂', e₂.trans e₁⟩
  cache := by
    obtain ⟨m₁, h₁⟩ := h₁.cache
    obtain ⟨m₂, h₂⟩ := h₂.cache
    exact ⟨m₂ ++ m₁, by rw [h₂, h₁, List.append_assoc]⟩

theorem LFrame.funs
    {S : FVarId → Prop} {s s' : CompilerM.State} (h : LFrame S s s')
    (j : FVarId) (hj : j ∈ s.lctx.funDecls .impure)
    : j ∈ s'.lctx.funDecls .impure := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (Std.HashMap.mem_iff_isSome_getElem?.1 hj)
  obtain ⟨d', hd', -⟩ := h.funsKept j d hd
  exact Std.HashMap.mem_iff_isSome_getElem?.2 (by simp [hd'])

theorem LFrame.mono
    {S T : FVarId → Prop} {s s' : CompilerM.State} (h : LFrame S s s') (hS : ∀ x, S x → T x)
    : LFrame T s s' :=
  (LFrame.refl (fun _ => False) s).trans h (fun _ h => h.elim) hS

theorem cachedBoxConst_mono
    {cache cache' : List (AuxDeclCacheKey × Name)} (h : ∃ more, cache' = more ++ cache)
    {a : Name} {v : LetValue .impure} {t₁ t₂ : Expr} (hc : CachedBoxConst cache a v t₁ t₂)
    : CachedBoxConst cache' a v t₁ t₂ := by
  grind [CachedBoxConst]

/-! ## The local context -/

/-- The parameters `P` of the processed declaration are parameters, not `let` declarations. -/
def PInv (P : List FVarId) (l : LCtx) : Prop :=
  ∀ p ∈ P, (l.letDecls .impure)[p]? = none ∧ ((l.params .impure)[p]?).isSome

/--
The facts about the local context that processing the code `c` relies on: its free variables have a
type, the `let`-bound ones are bound to their values in `Γ`, and it only jumps to join points of the
local context.
-/
def LInv (Γ : Binds) (c : Code .impure) (l : LCtx) : Prop :=
  (∀ x, Code.fv c x → ((l.letDecls .impure)[x]?).isSome ∨ ((l.params .impure)[x]?).isSome)
    ∧ (∀ x, Code.fv c x → ∀ d, (l.letDecls .impure)[x]? = some d → Γ x = some d.value)
    ∧ (∀ j, Code.JumpsTo c j → j ∈ l.funDecls .impure)

theorem PInv.frame
    {P : List FVarId} {S : FVarId → Prop} {s s' : CompilerM.State}
    (h : PInv P s.lctx) (hf : LFrame S s s') (hP : ∀ p ∈ P, ¬ S p ∧ ¬ GenRange s.ngen s'.ngen p)
    : PInv P s'.lctx := by
  intro p hp
  rw [hf.lets p (hP p hp).1 (hP p hp).2, hf.params]
  exact h p hp

/-! ## Monotonicity of `Code.Box` -/

def AuxLe (Aux Aux' : AuxName) : Prop := ∀ a v t₁ t₂, Aux a v t₁ t₂ → Aux' a v t₁ t₂

theorem LFrame.auxLe {S : FVarId → Prop} {s s' : CompilerM.State} (h : LFrame S s s')
    : AuxLe (CachedBoxConst s.auxDeclCache) (CachedBoxConst s'.auxDeclCache) := fun _ _ _ _ =>
  cachedBoxConst_mono h.cache

theorem Cast.mono_aux
    {Aux Aux' : AuxName} {Γ : Binds} {Θ : TyCtx} {x : FVarId} {T : Expr} {w : LetValue .impure}
    (h : AuxLe Aux Aux')
    : Cast Aux Γ Θ x T w → Cast Aux' Γ Θ x T w :=
  Cast.mono h rfl

theorem none_le (σ : CastVars) : ∀ y x, (fun _ => none : CastVars) y = some x → σ y = some x := by
  intro y x h; cases h

/-! ## Cast declarations -/

/--
`cs` are declarations `let y : t := w` of casts `w` to `t` of variables `x` of types `L` with
`P x t`, and `ps` are the triples `(y, x, t)`.
-/
inductive CastDecls (Aux : AuxName) (Γ : Binds) (L : TyCtx) (P : FVarId → Expr → Prop)
  : List (CodeDecl .impure) → List (FVarId × FVarId × Expr) → Prop
  | nil : CastDecls Aux Γ L P [] []
  | cons {cs ps} (y : FVarId) (n : Name) (t : Expr) (x : FVarId) (w : LetValue .impure)
    : P x t → Cast Aux Γ L x t w → t.hasFVar = false → CastDecls Aux Γ L P cs ps
      → CastDecls Aux Γ L P (.let ⟨y, n, t, w⟩ :: cs) ((y, x, t) :: ps)

def CastVars.setAll (σ : CastVars) : List (FVarId × FVarId) → CastVars
  | [] => σ
  | (y, x) :: ps => CastVars.setAll (σ.set y x) ps

/-- The cast variables of the casts `ps`. -/
def CastVars.setCasts (σ : CastVars) : List (FVarId × FVarId × Expr) → CastVars
  | [] => σ
  | (y, x, _) :: ps => CastVars.setCasts (σ.set y x) ps

/-- The types of the cast variables of the casts `ps`. -/
def TyCtx.setCasts (Θ : TyCtx) : List (FVarId × FVarId × Expr) → TyCtx
  | [] => Θ
  | (y, _, t) :: ps => TyCtx.setCasts (Θ.set y t) ps

theorem CastVars.setCasts_of_not_mem (σ : CastVars)
    : ∀ (ps : List (FVarId × FVarId × Expr)) (z : FVarId),
      z ∉ ps.map (·.1) → CastVars.setCasts σ ps z = σ z
  | [], _, _ => rfl
  | (y, x, _) :: ps, z, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [CastVars.setCasts, CastVars.setCasts_of_not_mem _ ps z h.2]
    simp [CastVars.set, h.1]

theorem TyCtx.setCasts_of_not_mem (Θ : TyCtx)
    : ∀ (ps : List (FVarId × FVarId × Expr)) (z : FVarId),
      z ∉ ps.map (·.1) → TyCtx.setCasts Θ ps z = Θ z
  | [], _, _ => rfl
  | (y, _, t) :: ps, z, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [TyCtx.setCasts, TyCtx.setCasts_of_not_mem _ ps z h.2]
    simp [TyCtx.set, h.1]

theorem setCasts_of_mem (σ : CastVars) (Θ : TyCtx)
    : ∀ (ps : List (FVarId × FVarId × Expr)),
      (ps.map (·.1)).Nodup
        → ∀ {y x t},
          (y, x, t) ∈ ps → CastVars.setCasts σ ps y = some x ∧ TyCtx.setCasts Θ ps y = some t
  | [], _, _, _, _, h => by cases h
  | (y', x', t') :: ps, hnd, y, x, t, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with h | h
    · cases h
      rw [CastVars.setCasts, TyCtx.setCasts, CastVars.setCasts_of_not_mem _ _ _ hnd.1,
        TyCtx.setCasts_of_not_mem _ _ _ hnd.1]
      simp [CastVars.set, TyCtx.set]
    · exact setCasts_of_mem _ _ ps hnd.2 h

theorem CastDecls.snoc {Aux : AuxName} {Γ : Binds} {L : TyCtx} {P : FVarId → Expr → Prop}
    : ∀ {cs ps},
      CastDecls Aux Γ L P cs ps
        → ∀ (y : FVarId) (n : Name) (t : Expr) (x : FVarId) (w : LetValue .impure),
          P x t → Cast Aux Γ L x t w → t.hasFVar = false
            → CastDecls Aux Γ L P (cs ++ [.let ⟨y, n, t, w⟩]) (ps ++ [(y, x, t)])
  | _, _, .nil, y, n, t, x, w, hx, hw, ht => .cons y n t x w hx hw ht .nil
  | _, _, .cons y' n' t' x' w' hx' hw' ht' h, y, n, t, x, w, hx, hw, ht =>
    .cons y' n' t' x' w' hx' hw' ht' (h.snoc y n t x w hx hw ht)

theorem CastDecls.mono
    {Aux Aux' : AuxName} {Γ : Binds} {L : TyCtx} {P : FVarId → Expr → Prop} (hA : AuxLe Aux Aux')
    : ∀ {cs ps}, CastDecls Aux Γ L P cs ps → CastDecls Aux' Γ L P cs ps
  | _, _, .nil => .nil
  | _, _, .cons y n t x w hx hw ht h => .cons y n t x w hx (Cast.mono_aux hA hw) ht (h.mono hA)

/--
The casts in front of `c₁`, in a scope where the cast variables have the types `L` and are not cast
variables.
-/
theorem CastDecls.attach
    {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
    {rl? : Option ResultLayout}
    {Λ : JpParams} {Γ : Binds} {L : TyCtx} {c₁ : Code .impure} {P : FVarId → Expr → Prop}
    (hP : ∀ x t, P x t → Code.HeadExpects S retTy rl? Λ c₁ x t)
    : ∀ {cs ps},
      CastDecls Aux Γ L P cs ps
        → ∀ {σ : CastVars} {Θ : TyCtx} {k : Code .impure},
          (∀ x t, P x t → Θ x = L x ∧ x ∉ ps.map (·.1))
            → Code.Box B Aux S retTy rl? Γ (CastVars.setCasts σ ps) Λ (TyCtx.setCasts Θ ps) c₁ k
            → Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ (cs.foldr attachCodeDecl k)
  | _, _, .nil, _, _, _, _, h => h
  | _, _, .cons y n t x w hx hw _ h, _, _, _, hΘ, hk =>
    .cast y n t x w (hP x t hx) (Cast.mono (fun _ _ _ _ h => h) (hΘ x t hx).1 hw)
      (h.attach hP
        (fun x' t' hx' => by
          obtain ⟨h₁, h₂⟩ := hΘ x' t' hx'
          simp only [List.map_cons, List.mem_cons, not_or] at h₂
          exact ⟨by simp [TyCtx.set, h₂.1, h₁], h₂.2⟩)
        hk)

theorem CastDecls.binders {Aux : AuxName} {Γ : Binds} {L : TyCtx} {P : FVarId → Expr → Prop}
    : ∀ {cs ps},
      CastDecls Aux Γ L P cs ps
        → ∀ k : Code .impure,
          Code.binders (cs.foldr attachCodeDecl k) = ps.map (·.1) ++ Code.binders k
  | _, _, .nil, _ => rfl
  | _, _, .cons y n t x w hx hw _ h, k => by
    simp [List.foldr, attachCodeDecl, Code.binders, h.binders k]

theorem CastDecls.typesClosed {Aux : AuxName} {Γ : Binds} {L : TyCtx} {P : FVarId → Expr → Prop}
    : ∀ {cs ps},
      CastDecls Aux Γ L P cs ps
        → ∀ {k : Code .impure}, Code.TypesClosed k → Code.TypesClosed (cs.foldr attachCodeDecl k)
  | _, _, .nil, _, hk => hk
  | _, _, .cons _ _ _ _ _ _ _ ht h, _, hk => ⟨ht, h.typesClosed hk⟩

theorem CastVars.setAll_append (σ : CastVars)
    : ∀ (ps : List (FVarId × FVarId)) (y x : FVarId),
      CastVars.setAll σ (ps ++ [(y, x)]) = (CastVars.setAll σ ps).set y x
  | [], _, _ => rfl
  | (y', x') :: ps, y, x => CastVars.setAll_append (σ.set y' x') ps y x

theorem CastVars.set_le {σ : CastVars} {y x : FVarId} (h : σ y = none)
    : ∀ z w, σ z = some w → σ.set y x z = some w := by
  grind [CastVars.set]

theorem CastVars.setAll_of_not_mem (σ : CastVars)
    : ∀ (ps : List (FVarId × FVarId)) (z : FVarId),
      z ∉ ps.map Prod.fst → CastVars.setAll σ ps z = σ z
  | [], _, _ => rfl
  | (y, x) :: ps, z, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [CastVars.setAll, CastVars.setAll_of_not_mem _ ps z h.2]
    simp [CastVars.set, h.1]

/-! ## Names of new declarations -/

def bcStr (i : Nat) : String := "_boxed_const" ++ "_" ++ toString i

theorem bcStr_length (i : Nat) : 13 ≤ (bcStr i).length := by simp [bcStr]

theorem boxedConstName_eq (m : Name) (hm : m.hasMacroScopes = false) (i : Nat)
    : m ++ (`_boxed_const).appendIndexAfter i = .str m (bcStr i) := by
  have h : (bcStr i == "_hyg") = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg String.length h
    have := bcStr_length i
    simp_all
  have h' : (("_boxed_const".append "_").append i.repr == "_hyg") = false := h
  simp [HAppend.hAppend, Append.append, Name.append, hm, Name.appendIndexAfter, Name.modifyBase,
    Name.hasMacroScopes, Name.appendCore, h', bcStr]

theorem toString_inj {i j : Nat} (h : toString i = toString j) : i = j := by
  have := congrArg String.toList h
  simp at this
  rw [← Nat.ofDigitChars_ten_toDigits (n := i), ← Nat.ofDigitChars_ten_toDigits (n := j), this]

theorem bcStr_inj {i j : Nat} (h : bcStr i = bcStr j) : i = j :=
  toString_inj (by simpa [bcStr] using h)

theorem boxedConstName_inj
    {m m' : Name} (hm : m.hasMacroScopes = false) (hm' : m'.hasMacroScopes = false)
    {i j : Nat}
    (h : m ++ (`_boxed_const).appendIndexAfter i = m' ++ (`_boxed_const).appendIndexAfter j)
    : m = m' ∧ i = j := by
  rw [boxedConstName_eq m hm, boxedConstName_eq m' hm'] at h
  simp only [Name.str.injEq] at h
  exact ⟨h.1, bcStr_inj h.2⟩

theorem boxedConstName_ne_mkBoxedName
    {m : Name} (hm : m.hasMacroScopes = false) (i : Nat) (n : Name)
    : m ++ (`_boxed_const).appendIndexAfter i ≠ mkBoxedName n := by
  rw [boxedConstName_eq m hm]
  intro h
  simp only [mkBoxedName, Name.mkStr, Name.str.injEq] at h
  have := congrArg String.length h.2
  have := bcStr_length i
  simp_all

/-! ## Closed types -/

theorem _root_.Lean.Compiler.LCNF.Sem.SigsTypesClosed.insert
    {sigs : Std.HashMap Name (Signature .impure)} (h : SigsTypesClosed sigs)
    (n : Name)
    {sig : Signature .impure}
    (hs : sig.type.hasFVar = false) (hp : ∀ p ∈ sig.params.toList, p.type.hasFVar = false)
    : SigsTypesClosed (sigs.insert n sig) := by
  intro m sig' h'
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at h'
  split at h'
  · cases h'; exact ⟨hs, hp⟩
  · exact h m sig' h'

/-! ## Types in the local context -/

/-- The type of `x` that `getType` reads from the local context `l`. -/
def lctxType (l : LCtx) (x : FVarId) : Option Expr :=
  match (l.letDecls .impure)[x]? with
  | some d => some d.type
  | none => ((l.params .impure)[x]?).map (·.type)

theorem lctxType_addLetDecl (l : LCtx) (d : LetDecl .impure) (x : FVarId)
    : lctxType (l.addLetDecl d) x = if x = d.fvarId then some d.type else lctxType l x := by
  unfold lctxType
  simp only [LCtx.letDecls_addLetDecl, LCtx.params_addLetDecl, Std.HashMap.getElem?_insert,
    beq_iff_eq]
  by_cases h : d.fvarId = x
  · subst h; simp
  · simp [h, Ne.symm h]

theorem lctxType_addFunDecl (l : LCtx) (d : FunDecl .impure) (x : FVarId)
    : lctxType (l.addFunDecl d) x = lctxType l x :=
  rfl

theorem lctxType_param
    {l : LCtx} {p : Param .impure}
    (hl : (l.letDecls .impure)[p.fvarId]? = none) (hp : (l.params .impure)[p.fvarId]? = some p)
    : lctxType l p.fvarId = some p.type := by
  simp [lctxType, hl, hp]

theorem LFrame.lctxType
    {S : FVarId → Prop} {s s' : CompilerM.State} (hf : LFrame S s s')
    {x : FVarId} (hS : ¬ S x) (hg : ¬ GenRange s.ngen s'.ngen x)
    : PassProof.lctxType s'.lctx x = PassProof.lctxType s.lctx x := by
  unfold PassProof.lctxType; rw [hf.lets x hS hg, hf.params]

theorem TyCtx.bindParams_of_mem (T : FVarId → Option Expr)
    : ∀ (Θ : TyCtx) (ps : List (Param .impure)),
      (∀ p ∈ ps, T p.fvarId = some p.type) → ∀ z, z ∈ ps.map (·.fvarId) → Θ.bindParams ps z = T z
  | _, [], _, _, h => by cases h
  | Θ, p :: ps, hT, z, h => by
    rw [TyCtx.bindParams]
    by_cases hz : z ∈ ps.map (·.fvarId)
    · exact TyCtx.bindParams_of_mem T _ ps (fun q hq => hT q (List.mem_cons_of_mem _ hq)) z hz
    · grind [TyCtx.set, TyCtx.bindParams_of_not_mem]

/-! ## What a step records in the local context -/

/-- `Code.InLCtx` after a step that does not change the entries of the binders of the code. -/
theorem Code.InLCtx.lframe
    {S : FVarId → Prop} {s s' : CompilerM.State} {c : Code .impure} (h : Code.InLCtx s.lctx c)
    (hf : LFrame S s s') (hc : ∀ x ∈ Code.binders c, ¬ S x ∧ ¬ GenRange s.ngen s'.ngen x)
    : Code.InLCtx s'.lctx c :=
  Code.InLCtx.congr c
    (fun x hx => ⟨hf.lets x (hc x hx).1 (hc x hx).2, hf.funsEq x (hc x hx).1, by rw [hf.params]⟩)
    h

theorem Alts.InLCtx.lframe
    {S : FVarId → Prop} {s s' : CompilerM.State} {alts : List (Alt .impure)}
    (h : Alts.InLCtx s.lctx alts) (hf : LFrame S s s')
    (hc : ∀ x ∈ Alts.binders alts, ¬ S x ∧ ¬ GenRange s.ngen s'.ngen x)
    : Alts.InLCtx s'.lctx alts :=
  Alts.InLCtx.congr alts
    (fun x hx => ⟨hf.lets x (hc x hx).1 (hc x hx).2, hf.funsEq x (hc x hx).1, by rw [hf.params]⟩)
    h

/--
`Decl.InLCtx` after a step that does not change the entries of the variables of the declaration.
-/
theorem Decl.InLCtx.lframe
    {S : FVarId → Prop} {s s' : CompilerM.State} {d : Decl .impure} (h : Decl.InLCtx s.lctx d)
    (hf : LFrame S s s') (hd : ∀ x ∈ Decl.vars d, ¬ S x ∧ ¬ GenRange s.ngen s'.ngen x)
    : Decl.InLCtx s'.lctx d :=
  Decl.InLCtx.congr h fun x hx =>
    ⟨hf.lets x (hd x hx).1 (hd x hx).2, hf.funsEq x (hd x hx).1, by rw [hf.params]⟩

/--
The local context of `s` records the `let` declarations `cs`, whose variables the name generator
generated from `g` on.
-/
def LetsRec (g : NameGenerator) (s : CompilerM.State) (cs : List (CodeDecl .impure)) : Prop :=
  ∀ cd ∈ cs, ∃ d,
    cd = .let d ∧ (s.lctx.letDecls .impure)[d.fvarId]? = some d ∧ GenRange g s.ngen d.fvarId

theorem LetsRec.nil (g : NameGenerator) (s : CompilerM.State) : LetsRec g s [] := fun _ h =>
  nomatch h

theorem LetsRec.lframe
    {g : NameGenerator} {s s' : CompilerM.State} {cs : List (CodeDecl .impure)} {S : FVarId → Prop}
    (h : LetsRec g s cs) (hf : LFrame S s s') (hS : ∀ x, S x → ¬ GenRange g s.ngen x)
    : LetsRec g s' cs := by
  intro cd hcd
  obtain ⟨d, rfl, hd, hg⟩ := h cd hcd
  exact ⟨d, rfl, (hf.lets _ (fun hs => hS _ hs hg) hg.not_gen).trans hd, hg.le hf.ngen.2⟩

theorem LetsRec.snoc
    {g : NameGenerator} {s : CompilerM.State} {cs : List (CodeDecl .impure)} (h : LetsRec g s cs)
    {d : LetDecl .impure}
    (hd : (s.lctx.letDecls .impure)[d.fvarId]? = some d) (hg : GenRange g s.ngen d.fvarId)
    : LetsRec g s (cs ++ [.let d]) := by
  intro cd hcd
  rcases List.mem_append.1 hcd with hcd | hcd
  · exact h cd hcd
  · grind

theorem LetsRec.attach {g : NameGenerator} {s : CompilerM.State}
    : ∀ {cs : List (CodeDecl .impure)},
      LetsRec g s cs
        → ∀ {k : Code .impure},
          Code.InLCtx s.lctx k → Code.InLCtx s.lctx (cs.foldr attachCodeDecl k)
  | [], _, _, hk => hk
  | cd :: cs, h, k, hk => by
    obtain ⟨d, rfl, hd, -⟩ := h _ (List.mem_cons_self ..)
    simp only [List.foldr_cons, attachCodeDecl]
    exact ⟨hd, LetsRec.attach (fun cd hcd => h cd (List.mem_cons_of_mem _ hcd)) hk⟩

theorem saveSigs_frame (m : Std.HashMap Name (Signature .impure))
    : ∀ (ds : List (Decl .impure)) (n : Name), (∀ x ∈ ds, x.name ≠ n) → (saveSigs m ds)[n]? = m[n]?
  | [], _, _ => rfl
  | d :: ds, n, h => by
    rw [show saveSigs m (d :: ds) = saveSigs (m.insert d.name d.toSignature) ds from rfl,
      saveSigs_frame _ ds n fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp [Std.HashMap.getElem?_insert, h d (List.mem_cons_self ..)]

theorem correctType_congr
    {sigs sigs' : Std.HashMap Name (Signature .impure)} {t : Expr} {v : LetValue .impure}
    (h : ∀ f args, v = .fap f args → sigs[f]? = sigs'[f]?)
    : correctType sigs t v = correctType sigs' t v := by
  cases v <;> first | rfl | simp only [correctType, h _ _ rfl] | (rename_i l; cases l <;> rfl)

end Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof
