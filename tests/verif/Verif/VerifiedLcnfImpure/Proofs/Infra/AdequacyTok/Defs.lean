module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Ghost
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
public import Lean.Compiler.LCNF.Types
import all Lean.Compiler.LCNF.Basic

/-!
The invariant relating the Impure-level semantics to the Heap level for code that is well-typed in
`RcTypedTok`.

The invariant of `RcTyped` code (`SimInv`) holds for the context extended by ghost variables, one
for each field of a reused token that the token holds a reference for. The object of a token that
is a pointer has count one and is not reachable from anything held, so that its garbage fields may
point to freed objects. All variables of the function, and thus of its context and its tokens, are
among `V`, which the ghosts avoid.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- `(g, t, j)`: the ghost variable `g` holds the reference of field `j` of the token `t`. -/
abbrev Ghosts := List (FVarId × FVarId × Nat)

def Ghosts.ids (gs : Ghosts) : List FVarId := gs.map (·.1)

/-- The address `r` is a reference held by the callers or by a variable of `Γ`. -/
def HeldBy (Γ : RcCtx) (ρh : Heap.ValEnv) (E : List Addr) (r : Addr) : Prop :=
  r ∈ E ∨ ∃ y, r ∈ varHandles Γ ρh y

/-- The uint8 variable `f` has the value `b`. -/
def FlagVal (ρp : Impure.ValEnv) (ρh : Heap.ValEnv) (f : FVarId) (b : Bool) : Prop :=
  ρp f = some (.bool b) ∧ ρh f = some (.bool b)

/--
The object of the token `t`, which is a pointer to `a`: a constructor object with count one that
nothing held reaches and no variable points to, with the shape and the `usize` and scalar contents
of its Impure-level value, and each field that is not garbage held by a ghost of `Γg`.
-/
def PtrTokOk
    (σ₀ : Heap.State) (R : List Heap.Val) (E : List Addr) (σ : Heap.State) (Γg : RcCtx)
    (gs : Ghosts) (ρp ρpg : Impure.ValEnv) (ρhg : Heap.ValEnv) (t : FVarId) (ti : TokInfo) (a : Addr)
    : Prop :=
  ∃ c pc,
    ρp t = some (.ctor pc) ∧ ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0)
      ∧ Impure.Val.HasTy ti.ty (.ctor pc) ∧ ti.ty.isPossibleRef = true ∧ σ.heap a = some ⟨1, .ctor c⟩
      ∧ c.tag = pc.tag ∧ c.objs.length = pc.objs.length ∧ USizesRefine pc.usizes c.usizes
      ∧ ScalarsRefine pc.scalars c.scalars ∧ Footprint σ₀ R a
      ∧ (∀ r, HeldBy Γg ρhg E r → ¬ σ.Reaches (.ptr r) a)
      ∧ (∀ y j, Γg y = some j → ρhg y ≠ some (.ptr a))
      ∧ ∀ k,
        k < pc.objs.length → k ∉ ti.garbage
          → ∃ g, (g, t, k) ∈ gs ∧ ρpg g = pc.objs[k]? ∧ ρhg g = c.objs[k]?

/-- A token is a pointer whose flag, if any, is `false`, or erased with a flag that is `true`. -/
def TokInfoOk
    (σ₀ : Heap.State) (R : List Heap.Val) (E : List Addr) (σ : Heap.State) (Γg : RcCtx)
    (gs : Ghosts) (ρp ρpg : Impure.ValEnv) (ρh ρhg : Heap.ValEnv) (t : FVarId) (ti : TokInfo)
    : Prop :=
  (∃ a,
      ρh t = some (.ptr a) ∧ (∀ f, ti.flag = some f → FlagVal ρp ρh f false)
        ∧ PtrTokOk σ₀ R E σ Γg gs ρp ρpg ρhg t ti a)
    ∨ (∃ f, ti.flag = some f ∧ ρh t = some .erased ∧ ρp t = some .erased ∧ FlagVal ρp ρh f true)

/-- The value of `y` is field `k` of the object of `q`, while `q` is a reference or a token. -/
def FldOk
    (σ : Heap.State) (Γ : RcCtx) (X : TokCtx) (ρp : Impure.ValEnv) (ρh : Heap.ValEnv) (y q : FVarId)
    (k : Nat)
    : Prop :=
  (ρp y).isSome ∧ (ρp q).isSome
    ∧ ((∃ i, Γ q = some i) → ∃ b, ρh q = some (.ptr b))
    ∧ (((∃ i, Γ q = some i ∧ i.IsRef) ∨ (X.toks q).isSome)
      → ∀ b,
        ρh q = some (.ptr b)
          → ∃ rc c,
            σ.heap b = some ⟨rc, .ctor c⟩ ∧ c.objs[k]? = ρh y ∧ (ρp q).bind (·.getObj? k) = ρp y)

/--
The invariant of the simulation of `RcTypedTok` code, with the ghosts `gs` and their environments.
-/
structure SimInvTokG
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ : Heap.State) (R : List Heap.Val) (E : List Addr) (V : List FVarId) (gs : Ghosts)
    (ρpg : Impure.ValEnv) (ρhg : Heap.ValEnv) (σ : Heap.State) (Γ : RcCtx) (X : TokCtx)
    (ρp : Impure.ValEnv) (ρh : Heap.ValEnv)
    : Prop where
  gnd : gs.ids.Nodup
  gnd₂ : (gs.map (·.2)).Nodup
  gV : ∀ g ∈ gs.ids, g ∉ V
  ag : ∀ y, y ∉ gs.ids → ρpg y = ρp y ∧ ρhg y = ρh y
  inv : SimInv S consts G Init σ₀ R E σ (Γ.withGhosts gs.ids) ρpg ρhg
  domV : ∀ y, (Γ y).isSome → y ∈ V
  tokV : ∀ t, (X.toks t).isSome → t ∈ V ∧ Γ t = none
  toks : ∀ t ti, X.toks t = some ti → TokInfoOk σ₀ R E σ (Γ.withGhosts gs.ids) gs ρp ρpg ρh ρhg t ti
  gh : ∀ g t k, (g, t, k) ∈ gs → ∃ ti a, X.toks t = some ti ∧ k ∉ ti.garbage ∧ ρh t = some (.ptr a)
  dist
    : ∀ t t' a,
      t ≠ t' → (X.toks t).isSome → (X.toks t').isSome → ρh t = some (.ptr a) → ρh t' ≠ some (.ptr a)
  flds : ∀ y q k, X.flds y = some (q, k) → FldOk σ Γ X ρp ρh y q k
  bools : ∀ y b, X.bools y = some b → FlagVal ρp ρh y b
  ptrs : ∀ y, X.ptrs y = true → ∃ a, ρh y = some (.ptr a)
  backV : ∀ y i n e ps, Γ y = some i → i.mode = .obj n e (some ps) → ∀ p ∈ ps, p ∈ V

/-- The invariant of the simulation of `RcTypedTok` code. -/
def SimInvTok
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ : Heap.State) (R : List Heap.Val) (E : List Addr) (V : List FVarId) (σ : Heap.State)
    (Γ : RcCtx) (X : TokCtx) (ρp : Impure.ValEnv) (ρh : Heap.ValEnv)
    : Prop :=
  ∃ (gs : Ghosts) (ρpg : Impure.ValEnv) (ρhg : Heap.ValEnv),
    SimInvTokG S consts G Init σ₀ R E V gs ρpg ρhg σ Γ X ρp ρh

section Sim

variable (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)

/-- What the join points of `J` expect, seen from the current environments. -/
def JOkTok
    (J : RcJCtxTok) (Jp : Impure.JEnv) (Jh : Heap.JEnv) (E : List Addr) (σ₀ : Heap.State)
    (R : List Heap.Val) (V : List FVarId) (ρp : Impure.ValEnv) (ρh : Heap.ValEnv)
    : Prop :=
  ∀ j ji,
    J j = some ji
      → ji.WF ∧ (ji.params.toList.map (·.fvarId)).Nodup ∧ (∀ p ∈ ji.params.toList, p.fvarId ∈ V)
        ∧ ∃ (ρp' : Impure.ValEnv) (ρh' : Heap.ValEnv),
          (∀ x,
              ((ji.ctx x).isSome ∨ (ji.toks x).isSome)
                → (ρp x).isSome ∧ ρp x = ρp' x ∧ ρh x = ρh' x)
            ∧ ∀ tr pvs vs σ,
              pvs.length = ji.params.size → vs.length = ji.params.size → Jp j tr pvs
                → (Impure.Val.HasTys ji.params.toList pvs
                  → Heap.Val.HasTys ji.params.toList vs
                    ∧ SimInvTok S consts G Init σ₀ R E V σ ji.bodyCtx ji.bodyTokCtx
                      (ρp'.bindAll ji.params.toList pvs) (ρh'.bindAll ji.params.toList vs))
                → Jh j tr vs σ

/--
The simulation of `RcTypedTok` code `c` of a function with return type `retTy`, optional result
layout `rl?`, and variables `V`.
-/
def SimGoalTok
    (Δp : Impure.Env) (retTy : Expr) (rl? : Option ResultLayout) (V : List FVarId) (J : RcJCtxTok)
    (Γ : RcCtx) (X : TokCtx) (c : Code .impure)
    : Prop :=
  ∀ {Jp : Impure.JEnv} {Jh : Heap.JEnv} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {σ₀ σ : Heap.State}
      {R : List Heap.Val} {E : List Addr} {tr : Impure.Trace} {Qp : Impure.Post} {Qh : Heap.Post},
    SimInvTok S consts G Init σ₀ R E V σ Γ X ρp ρh → (∀ x ∈ Code.binders c, ρp x = none)
      → (Code.binders c).Nodup → Code.NullaryIn (NullaryOk S consts Init) c
      → (∀ x, Code.fv c x → x ∈ V) → (∀ x ∈ Code.binders c, x ∈ V)
      → JOkTok S consts G Init J Jp Jh E σ₀ R V ρp ρh
      → RetOk S consts G Init retTy rl? Qp Qh E σ₀ R
      → Impure.Code.Wp S Δp Jp ρp tr Qp c
      → Heap.Code.Wp S (Heap.ofImpure S consts G Init Δp) rl? Jh ρh tr Qh c σ

end Sim

end Lean.Compiler.LCNF.Sem
