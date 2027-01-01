module

public import Lean.Compiler.LCNF.Semantics.Heap.Contracts
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
public import Lean.Compiler.LCNF.Semantics.Heap.Rep
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Heap.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The invariant relating the Impure-level semantics to the Heap level for code that is well-typed in the
ownership typing `RcTyped`: the invariant of a frame (`VarOk`, `FrameOk`) and of the return
(`RetOk`). A variable that holds no reference of its own is protected by its parents or, for
borrowed parameters, by the callers' references. The Heap-level contracts that the invariant
establishes are in `Semantics/Heap/Contracts.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- `v` agrees with `ty` on whether it is an object or a scalar. -/
def KindOk (ty : Expr) (v : Heap.Val) : Prop :=
  (v.isObj = true → IsObjTy ty) ∧ (IsObjTy ty → v.isObj = true)

theorem KindOk.trans {ty₁ ty₂ : Expr} {v : Heap.Val}
    (h : KindOk ty₁ v) (heq : IsObjTy ty₁ ↔ IsObjTy ty₂) : KindOk ty₂ v :=
  ⟨fun hv => heq.1 (h.1 hv), fun ht => h.2 (heq.2 ht)⟩

/-- A well-typed heap value satisfies `KindOk` for its type. -/
theorem Heap.Val.HasTy.kindOk {ty : Expr} {v : Heap.Val} (h : v.HasTy ty) : KindOk ty v := by
  unfold Heap.Val.HasTy at h
  split at h
  · obtain ⟨a, rfl⟩ := h; exact ⟨fun _ => by simp [IsObjTy, object], fun _ => rfl⟩
  · obtain ⟨n, rfl⟩ := h; exact ⟨fun _ => by simp [IsObjTy, tagged], fun _ => rfl⟩
  · exact ⟨fun _ => by simp [IsObjTy, tobject], fun _ => h⟩
  · subst h; exact ⟨fun _ => by simp [IsObjTy, ImpureType.erased], fun _ => rfl⟩
  · subst h; exact ⟨fun _ => by simp [IsObjTy, void], fun _ => rfl⟩
  · split at h
    · rename_i t ht
      obtain ⟨b, rfl⟩ := h
      exact ⟨(fun h => by cases h), fun ho => absurd ho (not_isObjTy_of_scalar ht)⟩
    · exact h.elim

/-- A heap value whose type is not a possible reference is never a pointer. -/
theorem Heap.Val.HasTy.not_ptr_of_not_possibleRef
    {ty : Expr} {v : Heap.Val} (h : v.HasTy ty) (hpr : ty.isPossibleRef = false)
    : ∀ a, v ≠ .ptr a := by
  unfold Heap.Val.HasTy at h
  split at h
  · exact absurd hpr (by decide)
  · obtain ⟨n, rfl⟩ := h; intro a ha; cases ha
  · exact absurd hpr (by decide)
  · subst h; intro a ha; cases ha
  · subst h; intro a ha; cases ha
  · split at h
    · obtain ⟨b, rfl⟩ := h; intro a ha; cases ha
    · exact h.elim

/-- A pointer heap value has a possible-reference type. -/
theorem Heap.Val.HasTy.possibleRef_of_ptr {ty : Expr} {a : Addr} (h : (Heap.Val.ptr a).HasTy ty)
    : ty.isPossibleRef = true := by
  cases hpr : ty.isPossibleRef
  · exact absurd rfl (h.not_ptr_of_not_possibleRef hpr a)
  · rfl

/--
The references that a returned value of type `ty` hands over. A result of a type that is not a
possible reference is not a pointer in a typed run (`resHandles_eq_addrs`).
-/
def resHandles (ty : Expr) (v : Heap.Val) : List Addr := if ty.isPossibleRef then v.addrs else []

/-- The references that variable `x` holds. -/
def varHandles (Γ : RcCtx) (ρh : Heap.ValEnv) (x : FVarId) : List Addr :=
  match Γ x, ρh x with
  | some ⟨.obj n _ _, _, _⟩, some (.ptr a) => List.replicate n a
  | some ⟨.token, _, _⟩, some (.ptr a) => [a]
  | _, _ => []

def frameHandles (Γ : RcCtx) (ρh : Heap.ValEnv) (xs : List FVarId) : List Addr :=
  xs.flatMap (varHandles Γ ρh)

/--
What a variable's mode says about its values and the heap, in a function with footprint `Fp` whose
callers hold the references `E`.
-/
def VarOk
    (σ : Heap.State) (Fp : Addr → Prop) (ρp : Impure.ValEnv) (ρh : Heap.ValEnv) (E : List Addr)
    (x : FVarId) (i : VarInfo)
    : Prop :=
  match i.mode with
  | .token =>
    ∃ c hv,
      ρp x = some (.token c) ∧ ρh x = some hv ∧ ObjRep σ (.token c) hv
        ∧ ∀ a, hv = .ptr a → (∃ d, σ.heap a = some ⟨1, d⟩) ∧ Fp a
  | m =>
    ∃ pv hv,
      ρp x = some pv ∧ ρh x = some hv ∧ ValRep σ pv hv ∧ pv.HasTy i.ty ∧ hv.HasTy i.ty
        ∧ (IsIgnoredTy i.ty → m = .nonref) ∧ (∀ c, i.ctor? = some c → pv.HasShape c)
        ∧ (∀ a, hv = .ptr a → Fp a ∨ σ.Persistent a)
        ∧ match m with
          | .nonref => ∀ a, hv ≠ .ptr a
          | .persistent => ∀ a, hv = .ptr a → σ.Persistent a
          | .obj n e b =>
            (b = none → 0 < n)
              ∧ (e = true → n = 1 ∧ b = none ∧ ∀ a, hv = .ptr a → ∃ d, σ.heap a = some ⟨1, d⟩)
              ∧ ∀ ps a,
                b = some ps → hv = .ptr a
                  → σ.Prot E a ∨ ∃ p ∈ ps, ∃ pb, ρh p = some (.ptr pb) ∧ σ.Reaches (.ptr pb) a
          | .token => False

/--
`RcCtx.WF` for the variables that hold pointers. The backing of a variable that holds no pointer is
vacuous, see `RcCtx.DropsTo`.
-/
def RcCtx.PtrWF (Γ : RcCtx) (ρh : Heap.ValEnv) : Prop :=
  ∀ x i n e ps a,
    Γ x = some i → i.mode = .obj n e (some ps) → ρh x = some (.ptr a)
      → ∀ p ∈ ps, ∃ j, Γ p = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty

theorem RcCtx.WF.ptrWF {Γ : RcCtx} (h : Γ.WF) (ρh : Heap.ValEnv) : Γ.PtrWF ρh :=
  fun x i n e ps _ hx hm _ => h x i n e ps hx hm

/-- The backing relation between the variables that hold pointers is well-founded. -/
def BackRanked (Γ : RcCtx) (ρh : Heap.ValEnv) : Prop :=
  ∃ rk : FVarId → Nat, ∀ x i n e ps a,
    Γ x = some i → i.mode = .obj n e (some ps) → ρh x = some (.ptr a) → ∀ p ∈ ps, rk p < rk x

/-- No other variable points to the object of an exclusive variable or of a token. -/
def NoAlias (Γ : RcCtx) (ρh : Heap.ValEnv) : Prop :=
  ∀ x i a,
    Γ x = some i → (i.IsExcl ∨ i.mode = .token) → ρh x = some (.ptr a)
      → ∀ y j, y ≠ x → Γ y = some j → ¬ IsIgnoredTy j.ty → ρh y ≠ some (.ptr a)

/--
The invariant of a frame with context `Γ` and footprint `Fp`, given the references `E` held by the
callers.
-/
structure FrameOk
    (S : Sigs) (σ : Heap.State) (Fp : Addr → Prop) (Γ : RcCtx) (ρp : Impure.ValEnv) (ρh : Heap.ValEnv)
    (E : List Addr)
    : Prop where
  heap
    : ∃ xs : List FVarId,
      xs.Nodup ∧ (∀ x, (Γ x).isSome ↔ x ∈ xs) ∧ HeapOk S σ (E ++ frameHandles Γ ρh xs)
  vars : ∀ x i, Γ x = some i → VarOk σ Fp ρp ρh E x i
  wf : Γ.PtrWF ρh
  ranked : BackRanked Γ ρh
  noAlias : NoAlias Γ ρh

/-- An argument-less call reads a constant in `P`. -/
def Head.NullaryIn (P : Name → Prop) : Head → Prop
  | .let decl => ∀ f as h, decl.value = .fap f as h → as.size = 0 → P f
  | _ => True

/-- Every argument-less call in `c` reads a constant in `P`. -/
abbrev Code.NullaryIn (P : Name → Prop) : Code .impure → Prop := Code.AllH (Head.NullaryIn P)

abbrev Alts.NullaryIn (P : Name → Prop) : List (Alt .impure) → Prop := Alts.AllH (Head.NullaryIn P)

/--
The signatures agree with the declarations, and module declarations do not return derived values.
-/
def Sigs.Agrees (S : Sigs) (decls : Array (Decl .impure)) : Prop :=
  ∀ decl ∈ decls,
    S.params decl.name = some decl.params ∧ borrowedDerived decl.name = none
      ∧ S.ret decl.name = some decl.type

theorem Sigs.Agrees.heapSigAgrees {S : Sigs} {decls : Array (Decl .impure)} (h : S.Agrees decls)
    : ∀ decl ∈ decls, ∃ sig, S decl.name = some sig ∧ Heap.Decl.SigAgrees sig.signature decl := by
  intro decl hd
  obtain ⟨hp, -, hr⟩ := h decl hd
  simp only [Sigs.params, Sigs.ret, Option.map_eq_some_iff] at hp hr
  obtain ⟨sig, hs, hps⟩ := hp
  obtain ⟨sig', hs', ht⟩ := hr
  rw [hs, Option.some.injEq] at hs'
  subst hs'
  exact ⟨sig, hs, ht, by rw [hps], by rw [hps]⟩

/-- Functions without parameters and functions with derived returns do not use unboxed multi-return layouts. -/
def Sigs.ResultLayoutsOk (S : Sigs) : Prop :=
  (∀ f, S.params f = some #[] → S.resultLayout f = none) ∧
  (∀ f, (borrowedDerived f).isSome → S.resultLayout f = none)

section Sim

variable (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)

/--
What a return of a function with return type `retTy` and optional result layout `rl?`, started in
`σ₀` with arguments `R`, must establish.
-/
def RetOk
    (retTy : Expr) (rl? : Option ResultLayout) (Qp : Impure.Post) (Qh : Heap.Post)
    (E : List Addr) (σ₀ : Heap.State) (R : List Heap.Val)
    : Prop :=
  (∀ t pr, Qp t pr → ∀ rl, rl? = some rl → pr.HasResultLayout rl) ∧
  ∀ t pr r σ,
    Qp t pr → RetValRep σ pr r
      → (match rl? with
        | none => ∃ v, r = .single v ∧ KindOk retTy v
        | some rl => ∃ objs tag, r.UnpackMulti = some (objs, tag) ∧ objs.length = rl.numObjs)
      → HeapOk S σ (E ++ match r with | .single v => resHandles retTy v | .multi _ => r.addrs)
      → (∀ a ∈ r.addrs, (r.IsSingle → retTy.isPossibleRef = true) → Footprint σ₀ R a ∨ σ.Persistent a)
      → Preserve σ₀ σ E → FootOk σ₀ σ R → GlobalsOk σ S consts G Init
      → Qh t r σ

/-- The argument-less calls that code may make: initialized constants and other functions. -/
def NullaryOk (f : Name) : Prop := Init f ∨ (¬ consts f ∧ S.params f = some #[])

end Sim

end Lean.Compiler.LCNF.Sem
