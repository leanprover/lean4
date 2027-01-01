module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Lean.Compiler.LCNF.Basic

/-!
An extension of the ownership typing `RcTyped` to the code that `expandResetReuse` produces: objects
whose count is found to be one by `isShared` are reused in place through `oproj`, `oset`, `setTag`,
and `del`, and passed to join points as tokens together with a flag that tells whether the token is
a pointer at all.

Besides the context `Γ` of `RcTyped`, a context `X : TokCtx` records

* the tokens: variables whose object has count one and is not reachable from anything else. The
  token holds a reference for each field of its object except the `garbage` fields. A token with a
  `flag` is a pointer iff the flag is `false`, and erased otherwise.
* field facts `y ↦ (x, j)`: the value of `y` is field `j` of the object of `x`. A fact about a
  variable `x` in `Γ` holds while `x` holds references or is backed, and a fact about a token holds
  while it is a pointer. An in-place update of `y` drops the fact about `y`.
* known values of `uint8` variables, the results of `isShared` and the flags of tokens.

A reference of a variable known to be a garbage field of a token can cover that field (`cover`), and
a token without garbage fields becomes an ordinary exclusive object again (`convert`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- A token whose object is reused in place. -/
structure TokInfo where
  ty : Expr
  /-- `none` if the token is a pointer, `some f` if it is a pointer iff the flag `f` is `false`. -/
  flag : Option FVarId
  /-- The fields for which the token holds no reference. -/
  garbage : List Nat

structure TokCtx where
  toks : FVarId → Option TokInfo := fun _ => none
  flds : FVarId → Option (FVarId × Nat) := fun _ => none
  bools : FVarId → Option Bool := fun _ => none
  ptrs : FVarId → Bool := fun _ => false

namespace TokCtx

def setTok (X : TokCtx) (t : FVarId) (i : Option TokInfo) : TokCtx := {
  X with
  toks := fun y => if y = t then i else X.toks y
}

def setFld (X : TokCtx) (y : FVarId) (f : Option (FVarId × Nat)) : TokCtx := {
  X with
  flds := fun z => if z = y then f else X.flds z
}

def setBool (X : TokCtx) (y : FVarId) (b : Option Bool) : TokCtx := {
  X with
  bools := fun z => if z = y then b else X.bools z
}

def setPtr (X : TokCtx) (y : FVarId) (b : Bool) : TokCtx := {
  X with
  ptrs := fun z => if z = y then b else X.ptrs z
}

/-- Forget the facts that field `j` of `t` is the value of a variable. -/
def clearFld (X : TokCtx) (t : FVarId) (j : Nat) : TokCtx := {
  X with
  flds := fun y => if X.flds y = some (t, j) then none else X.flds y
}

/-- The facts after binding `x` to `v`: a projection is a field of its parent. -/
def bindLet (X : TokCtx) (x : FVarId) (v : LetValue .impure) : TokCtx :=
  ((X.setFld x
    (match v with
      | .oproj i y _ => some (y, i)
      | _ => none)).setBool x none).setPtr x false

/-- The facts after binding a list of parameters (e.g. from `letValues`). -/
def bindParams (X : TokCtx) : List (Param .impure) → TokCtx
  | [] => X
  | p :: ps =>
    (((X.setFld p.fvarId none).setBool p.fvarId none).setPtr p.fvarId false).bindParams ps

theorem bindParams_toks (X : TokCtx) (ps : List (Param .impure)) (t : FVarId)
    : (X.bindParams ps).toks t = X.toks t := by
  induction ps generalizing X with
  | nil => rfl
  | cons p ps ih => simp [bindParams, ih, setPtr, setBool, setFld]

/-- The token `ti'` forgets knowledge of `ti`: the same token with more garbage. -/
def TokLe (ti ti' : TokInfo) : Prop :=
  ti'.ty = ti.ty ∧ ti'.flag = ti.flag ∧ ∀ j ∈ ti.garbage, j ∈ ti'.garbage

/-- `X'` forgets knowledge of `X`: tokens may be dropped (leaking their objects) or gain garbage. -/
def DropsTo (X X' : TokCtx) : Prop :=
  (∀ t ti', X'.toks t = some ti' → ∃ ti, X.toks t = some ti ∧ TokLe ti ti')
    ∧ (∀ y f, X'.flds y = some f → X.flds y = some f)
    ∧ (∀ y b, X'.bools y = some b → X.bools y = some b)
    ∧ (∀ y, X'.ptrs y = true → X.ptrs y = true)

end TokCtx

/-- The parameters of a join point, besides the ordinary ones of `RcTyped`. -/
inductive JKind where
  | normal
  /--
  Parameters `(t, f)`: the token `t`, with garbage `garbage`, is a pointer iff the flag `f` is
  `false`.
  -/
  | reset (garbage : List Nat)
  /-- Parameter `r`, which is exclusive. -/
  | reuse

/-- What a join point expects. -/
structure JInfoTok where
  params : Array (Param .impure)
  ctx : RcCtx
  backs : FVarId → List FVarId
  toks : FVarId → Option TokInfo
  flds : FVarId → Option (FVarId × Nat)
  kind : JKind

abbrev RcJCtxTok := FVarId → Option JInfoTok

/-- The parameters have the shape that the kind of the join point expects. -/
def JInfoTok.KindOk (ji : JInfoTok) : Prop :=
  match ji.kind with
  | .normal => True
  | .reset _ =>
    ∃ t f,
      ji.params.toList = [t, f] ∧ t.fvarId ≠ f.fvarId ∧ t.borrow = false ∧ f.borrow = false
        ∧ t.type.isPossibleRef = true ∧ ScalarTy.ofExpr? f.type = some .uint8
  | .reuse => ∃ r, ji.params.toList = [r] ∧ r.borrow = false ∧ IsObjTy r.type

def JInfoTok.bodyCtx (ji : JInfoTok) : RcCtx :=
  match ji.kind, ji.params.toList with
  | .reset _, [_, f] => ji.ctx.bind f.fvarId f.type .nonref
  | .reuse, [r] => ji.ctx.bind r.fvarId r.type (.obj 1 true none)
  | _, _ => ji.ctx.bindParams ji.backs ji.params.toList

def JInfoTok.bodyTokCtx (ji : JInfoTok) : TokCtx :=
  match ji.kind, ji.params.toList with
  | .reset G, [t, f] => {
    toks := fun y => if y = t.fvarId then some ⟨t.type, some f.fvarId, G⟩ else ji.toks y
    flds := ji.flds
  }
  | _, _ => { toks := ji.toks, flds := ji.flds }

/--
What the typing rule of a join point establishes: well-formedness of the context, parameter
freshness and borrow backing, and that tokens and facts only mention variables of the context of the
join point or its parameters, where only the token parameter of a reset join point may be the parent
of a field.
-/
def JInfoTok.WF (ji : JInfoTok) : Prop :=
  ji.ctx.WF ∧ (∀ p ∈ ji.params.toList, ji.ctx p.fvarId = none ∧ ji.toks p.fvarId = none)
    ∧ (∀ p ∈ ji.params.toList,
      p.borrow → ∀ q ∈ ji.backs p.fvarId, ∃ j, ji.ctx q = some j ∧ j.IsRef ∧ ¬j.IsExcl)
    ∧ ji.KindOk
    ∧ (∀ t ti, ji.toks t = some ti → ji.ctx t = none ∧ ∀ f, ti.flag = some f → (ji.ctx f).isSome)
    ∧ (∀ y q j,
      ji.flds y = some (q, j)
        → (ji.ctx y).isSome
          ∧ ((ji.ctx q).isSome ∨ (ji.toks q).isSome ∨ q ∈ ji.params.toList.map (·.fvarId)))
    ∧ (∀ y q j,
      ji.flds y = some (q, j) → q ∈ ji.params.toList.map (·.fvarId)
        → ∃ G t f, ji.kind = .reset G ∧ ji.params.toList = [t, f] ∧ q = t.fvarId)

/-- The tokens of `X` drop to those that a join point expects, and its facts hold. -/
def TokCtx.JumpsTo (X : TokCtx) (ji : JInfoTok) : Prop :=
  (∀ t ti', ji.toks t = some ti' → ∃ ti, X.toks t = some ti ∧ TokCtx.TokLe ti ti')
    ∧ ∀ y q j,
      ji.flds y = some (q, j) → q ∉ ji.params.toList.map (·.fvarId) → X.flds y = some (q, j)

/--
The variable `x` leaves the context, and each variable `z` of `ts` takes over the reference of its
field of `x`.
-/
def RcCtx.transfer (Γ : RcCtx) (x : FVarId) (ts : List (FVarId × Nat)) : RcCtx := fun z =>
  if z = x then
    none
  else
    match Γ z with
    | some ⟨.obj m _ b, ty, c⟩ =>
      if z ∈ ts.map (·.1) then
        some ⟨.obj (m + 1) false (b.bind fun ps => if x ∈ ps then none else some ps), ty, c⟩
      else Γ z
    | o => o

/-- Code of a function with return type `retTy` and optional result layout `rl?` is RC-correct, with tokens. -/
inductive RcTypedTok (S : Sigs) (retTy : Expr) (rl? : Option ResultLayout)
    : RcJCtxTok → RcCtx → TokCtx → Code .impure → Prop
  | weaken {J Γ Γ' X X' c}
    : Γ.DropsTo Γ' → Γ'.WF → X.DropsTo X' → RcTypedTok S retTy rl? J Γ' X' c
      → RcTypedTok S retTy rl? J Γ X c
  | weakenJ {J J' Γ X c}
    : (∀ j ji, J' j = some ji → J j = some ji) → RcTypedTok S retTy rl? J' Γ X c
      → RcTypedTok S retTy rl? J Γ X c
  /-- A reference of a variable known to be the garbage field `j` of a token covers the field. -/
  | cover {J Γ X t ti j y Γ₁ c}
    : X.toks t = some ti → ti.flag = none → X.flds y = some (t, j) → Γ.ArgObj (.fvar y)
      → Γ.consumeArg (.fvar y) = some Γ₁ → Γ₁.WF
      → RcTypedTok S retTy rl? J Γ₁
        (((X.clearFld t j).setFld t none).setTok t
          (some { ti with garbage := ti.garbage.filter (· ≠ j) }))
        c
      → RcTypedTok S retTy rl? J Γ X c
  /-- A token without garbage fields becomes an exclusive object. -/
  | convert {J Γ X t ti c}
    : X.toks t = some ti → ti.flag = none → ti.garbage = [] → Γ t = none
      → ti.ty.isPossibleRef = true
      → RcTypedTok S retTy rl? J (Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none) c
      → RcTypedTok S retTy rl? J Γ X c
  /-- A reference may be given up, leaking its object. -/
  | leak {J Γ X y Γ₁ c}
    : Γ.consumeArg (.fvar y) = some Γ₁ → Γ₁.WF → RcTypedTok S retTy rl? J Γ₁ X c
      → RcTypedTok S retTy rl? J Γ X c
  /-- A variable known to be a field of an unbacked reference `p` may be backed by `p`. -/
  | reback {J Γ X z p j i n e b ip np ep c}
    : X.flds z = some (p, j) → z ≠ p → Γ z = some i → i.mode = .obj n e b
      → Γ p = some ip → ip.mode = .obj np ep none → ¬ IsIgnoredTy ip.ty
      → RcTypedTok S retTy rl? J (Γ.set z (some { i with mode := .obj n false (some [p]) })) X c
      → RcTypedTok S retTy rl? J Γ X c
  | let_ {J Γ X decl k Γ' Γ''}
    : Γ decl.fvarId = none → X.toks decl.fvarId = none
      → LetTyped S Γ decl.fvarId decl.type decl.value Γ' → Γ'.DropsTo Γ'' → Γ''.WF
      → RcTypedTok S retTy rl? J Γ'' (X.bindLet decl.fvarId decl.value) k
      → RcTypedTok S retTy rl? J Γ X (.let decl k)
  /-- The code after a `let` that fails at runtime is not typed. -/
  | deadEnd {J Γ X decl k}
    : LetValue.DeadEnd S Γ decl.value → RcTypedTok S retTy rl? J Γ X (.let decl k)
  | letValues {J Γ X ps f as k h rl fps Γ₁ Γ₂}
    : (∀ p ∈ ps.toList, Γ p.fvarId = none ∧ X.toks p.fvarId = none ∧ p.borrow = false)
      → (ps.toList.map (·.fvarId)).Nodup
      → S.resultLayout f = some rl → 0 < rl.numObjs → ps.toList.map (·.type) = rl.types.toList
      → as ≠ #[] → borrowedDerived f = none → S.params f = some fps → fps.size = as.size
      → ArgsFit Γ fps.toList as.toList → Γ.consumeArgsWith fps.toList as.toList = some Γ₁
      → Γ₁.WF → BorrowArgsLive Γ₁ fps.toList as.toList
      → (Γ₁.unexcl.bindParams (fun _ => []) ps.toList).DropsTo Γ₂ → Γ₂.WF
      → RcTypedTok S retTy rl? J Γ₂ (X.bindParams ps.toList) k
      → RcTypedTok S retTy rl? J Γ X (.letValues ps f as k h)
  | deadEndLetValues {J Γ X ps f as k h fps} {i : Nat} {p : Param .impure} {a}
    : S.params f = some fps → fps[i]? = some p → p.type = ImpureType.object → as[i]? = some a
      → Γ.ArgNonPtr a → RcTypedTok S retTy rl? J Γ X (.letValues ps f as k h)
  | isShared {J Γ X decl k x h i}
    : decl.value = .isShared x h → Γ decl.fvarId = none → X.toks decl.fvarId = none
      → ScalarTy.ofExpr? decl.type = some .uint8 → Γ x = some i → i.IsRef → ¬ IsIgnoredTy i.ty
      → RcTypedTok S retTy rl? J (Γ.bind decl.fvarId decl.type .nonref)
        (X.bindLet decl.fvarId decl.value) k
      → RcTypedTok S retTy rl? J Γ X (.let decl k)
  /--
  `let c := isShared x; cases c`. In the alternative for `false`, an `x` that held the only
  reference becomes a token, and each variable backed by `x` takes over the reference of its field.
  Otherwise the count is at least two, and the alternative is dead.
  -/
  | isSharedCases {J Γ X decl cs x h i n e b} (ts : List (FVarId × Nat))
    : decl.value = .isShared x h → cs.discr = decl.fvarId → Γ decl.fvarId = none
      → X.toks decl.fvarId = none → ScalarTy.ofExpr? decl.type = some .uint8 → Γ x = some i
      → i.mode = .obj n e b → 0 < n → ¬ IsIgnoredTy i.ty → i.ty.isPossibleRef = true
      → (n = 1 → b = none
        → (ts.map (·.1)).Nodup ∧ (ts.map (·.2)).Nodup
          ∧ (∀ z j,
            (z, j) ∈ ts
              → z ≠ x ∧ X.flds z = some (x, j)
                ∧ ∃ m e' b' ty c, Γ z = some ⟨.obj m e' b', ty, c⟩)
          ∧ (∀ z iz m e' ps,
            Γ z = some iz → iz.mode = .obj m e' (some ps) → x ∈ ps → z ∈ ts.map (·.1)))
      → (∀ info k h',
        Alt.ctorAlt info k h' ∈ cs.alts.toList → info.cidx = 0 → n = 1 → b = none
          → RcTypedTok S retTy rl? J ((RcCtx.transfer Γ x ts).bind decl.fvarId decl.type .nonref)
            (((X.bindLet decl.fvarId decl.value).setTok x (some ⟨i.ty, none, ts.map (·.2)⟩)).setBool
              decl.fvarId (some false))
            k)
      → (∀ info k h',
        Alt.ctorAlt info k h' ∈ cs.alts.toList → info.cidx ≠ 0
          → RcTypedTok S retTy rl? J (Γ.bind decl.fvarId decl.type .nonref)
            (((X.bindLet decl.fvarId decl.value).setBool decl.fvarId (some true)).setPtr x true) k)
      → (∀ k,
        Alt.default k ∈ cs.alts.toList
          → RcTypedTok S retTy rl? J (Γ.bind decl.fvarId decl.type .nonref)
            (X.bindLet decl.fvarId decl.value) k)
      → RcTypedTok S retTy rl? J Γ X (.let decl (.cases cs))
  /-- A projection of a field of a token takes over the reference of the field. -/
  | tokOproj {J Γ X decl k t ti j h}
    : decl.value = .oproj j t h → Γ decl.fvarId = none → X.toks decl.fvarId = none
      → X.toks t = some ti → ti.flag = none → j ∉ ti.garbage → decl.type = ImpureType.tobject
      → RcTypedTok S retTy rl? J (Γ.bind decl.fvarId decl.type (.obj 1 false none))
        (((X.bindLet decl.fvarId decl.value)).setTok t
          (some { ti with garbage := j :: ti.garbage }))
        k
      → RcTypedTok S retTy rl? J Γ X (.let decl k)
  | oset {J Γ X x j y k h ti Γ₁}
    : X.toks x = some ti → ti.flag = none → Γ.ArgObj y → Γ.consumeArg y = some Γ₁ → Γ₁.WF
      → (∀ j' ji, J j' = some ji → ji.ctx x = none ∧ ji.toks x = none)
      → RcTypedTok S retTy rl? J Γ₁
        (((X.clearFld x j).setFld x none).setTok x
          (some { ti with garbage := ti.garbage.filter (· ≠ j) }))
        k
      → RcTypedTok S retTy rl? J Γ X (.oset x j y k h)
  | setTag {J Γ X x cidx k h ti}
    : X.toks x = some ti → ti.flag = none → cidx ≤ maxCtorTag
      → (∀ j' ji, J j' = some ji → ji.ctx x = none ∧ ji.toks x = none)
      → RcTypedTok S retTy rl? J Γ (X.setFld x none) k
      → RcTypedTok S retTy rl? J Γ X (.setTag x cidx k h)
  | del {J Γ X x k h ti}
    : X.toks x = some ti → RcTypedTok S retTy rl? J Γ (X.setTok x none) k
      → RcTypedTok S retTy rl? J Γ X (.del x k h)
  /-- `cases` on the flag of a token. -/
  | flagCases {J Γ X c t ti f}
    : c.discr = f → X.toks t = some ti → ti.flag = some f
      → (∀ info k h,
        Alt.ctorAlt info k h ∈ c.alts.toList → info.cidx = 0
          → RcTypedTok S retTy rl? J Γ
            ((X.setTok t (some { ti with flag := none })).setBool f (some false)) k)
      → (∀ info k h,
        Alt.ctorAlt info k h ∈ c.alts.toList → info.cidx ≠ 0
          → RcTypedTok S retTy rl? J Γ ((X.setTok t none).setBool f (some true)) k)
      → (∀ k, Alt.default k ∈ c.alts.toList → RcTypedTok S retTy rl? J Γ X k)
      → RcTypedTok S retTy rl? J Γ X (.cases c)
  | jp {J Γ X decl k} (ji : JInfoTok)
    : J decl.fvarId = none → ji.params = decl.params → (∀ y, (ji.ctx y).isSome → (Γ y).isSome)
      → (∀ y i i', ji.ctx y = some i → Γ y = some i' → (i.mode = .token ↔ i'.mode = .token))
      → (∀ t, (ji.toks t).isSome → (X.toks t).isSome) → ji.WF
      → (∀ p ∈ decl.params.toList, Γ p.fvarId = none ∧ X.toks p.fvarId = none)
      → RcTypedTok S retTy rl? J ji.bodyCtx ji.bodyTokCtx decl.value
      → RcTypedTok S retTy rl? (fun i => if i = decl.fvarId then some ji else J i) Γ X k
      → RcTypedTok S retTy rl? J Γ X (.jp decl k)
  /-- A join point that is never jumped to: its body is not typed. -/
  | jpDead {J Γ X decl k}
    : J decl.fvarId = none → RcTypedTok S retTy rl? J Γ X k → RcTypedTok S retTy rl? J Γ X (.jp decl k)
  | jmp {J Γ X j as ji Γ₁}
    : J j = some ji → ji.kind = .normal → ji.params.size = as.size
      → ArgsFit Γ ji.params.toList as.toList
      → Γ.consumeArgsWith ji.params.toList as.toList = some Γ₁
      → BorrowArgsBacked Γ₁ ji.backs ji.params.toList as.toList → Γ₁.DropsTo ji.ctx → X.JumpsTo ji
      → RcTypedTok S retTy rl? J Γ X (.jmp j as)
  /-- A jump to a join point with a token parameter, passing a token or nothing. -/
  | jmpReset {J Γ X j ji G tp fp a c b ic}
    : J j = some ji → ji.kind = .reset G → ji.params.toList = [tp, fp] → Γ c = some ic
      → ScalarTy.ofExpr? ic.ty = some .uint8 → X.bools c = some b
      → (∀ x,
        a = .fvar x
          → ∃ ti,
            X.toks x = some ti ∧ ti.flag = none ∧ b = false ∧ (∀ k ∈ ti.garbage, k ∈ G)
              ∧ (X.setTok x none).JumpsTo ji
              ∧ ∀ y k, ji.flds y = some (tp.fvarId, k) → X.flds y = some (x, k))
      → (a = .erased → b = true ∧ X.JumpsTo ji) → Γ.DropsTo ji.ctx
      → RcTypedTok S retTy rl? J Γ X (.jmp j #[a, .fvar c])
  /-- A jump to a join point with an exclusive parameter. -/
  | jmpReuse {J Γ X j ji rp a ia}
    : J j = some ji → ji.kind = .reuse → ji.params.toList = [rp] → Γ a = some ia
      → ia.mode = .obj 1 true none → ArgFits Γ (.fvar a) rp.type → (Γ.set a none).DropsTo ji.ctx
      → X.JumpsTo ji
      → RcTypedTok S retTy rl? J Γ X (.jmp j #[.fvar a])
  | cases {J Γ X c i}
    : Γ c.discr = some i → i.IsLive → ¬ IsIgnoredTy i.ty
      → (∀ info k h,
        Alt.ctorAlt info k h ∈ c.alts.toList → ¬ i.Excludes info → (Γ.refine c.discr info).WF)
      → (∀ info k h,
        Alt.ctorAlt info k h ∈ c.alts.toList → ¬ i.Excludes info
          → RcTypedTok S retTy rl? J (Γ.refine c.discr info) X k)
      → (∀ k, Alt.default k ∈ c.alts.toList → RcTypedTok S retTy rl? J Γ X k)
      → RcTypedTok S retTy rl? J Γ X (.cases c)
  | ret {J Γ X x i Γ₁}
    : Γ x = some i → (IsObjTy i.ty ↔ IsObjTy retTy) → Γ.consume x = some Γ₁ → Γ₁.NoOwned
      → RcTypedTok S retTy rl? J Γ X (.return x)
  | returnValues {J Γ X as h rl objs t it Γ₁}
    : rl? = some rl → 0 < rl.numObjs → as.toList = objs ++ [.fvar t] → objs.length = rl.numObjs
      → (∀ a ∈ objs, Γ.ArgObj a) → Γ t = some it → it.IsLive
      → ScalarTy.ofExpr? it.ty = some .uint8
      → Γ.consumeArgs objs = some Γ₁ → Γ₁.NoOwned
      → RcTypedTok S retTy rl? J Γ X (.returnValues as h)
  | unreach {J Γ X ty} : RcTypedTok S retTy rl? J Γ X (.unreach ty)
  | inc {J Γ X x n check persistent k h i m}
    : Γ x = some i
      → (match i.mode with
        | .obj n' _ b => m = .obj (n' + n) false b
        | .persistent => m = .persistent
        | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
        | .token => False)
      → (persistent = true → i.mode = .persistent ∨ i.mode = .nonref) → (check = false → i.IsPtr)
      → i.IsObj → 0 < n → RcTypedTok S retTy rl? J (Γ.set x (some { i with mode := m })) X k
      → RcTypedTok S retTy rl? J Γ X (.inc x n check persistent k h)
  | dec {J Γ X x n check persistent objs? k h i Γ₁ Γ₂}
    : Γ x = some i
      → (match i.mode with
        | .token => n = 1 ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ.set x none
        | .nonref => i.IsObj ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ
        | _ => Γ.consumeN x n = some Γ₁)
      → Γ₁.DropsTo Γ₂ → Γ₂.WF → (persistent = true → i.mode = .persistent ∨ i.mode = .nonref)
      → (check = false → i.IsPtr ∨ X.ptrs x = true) → (i.mode ≠ .token → i.IsObj)
      → (∀ s, objs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)
      → RcTypedTok S retTy rl? J Γ₂ X k
      → RcTypedTok S retTy rl? J Γ X (.dec x n check persistent objs? k h)
  | uset {J Γ X x i y k h ix iy}
    : Γ x = some ix → ix.mode = .obj 1 true none → Γ y = some iy → iy.IsLive
      → ScalarTy.ofExpr? iy.ty = some .usize
      → (∀ j ji, J j = some ji → ji.ctx x = none ∧ ji.toks x = none)
      → RcTypedTok S retTy rl? J Γ (X.setFld x none) k
      → RcTypedTok S retTy rl? J Γ X (.uset x i y k h)
  | sset {J Γ X x n off y ty k h ix iy}
    : Γ x = some ix → ix.mode = .obj 1 true none → Γ y = some iy → iy.IsLive → iy.ty = ty
      → ¬ IsObjTy ty → (∀ j ji, J j = some ji → ji.ctx x = none ∧ ji.toks x = none)
      → RcTypedTok S retTy rl? J Γ (X.setFld x none) k
      → RcTypedTok S retTy rl? J Γ X (.sset x n off y ty k h)

def JInfo.toTok (ji : JInfo) : JInfoTok := {
  params := ji.params
  ctx := ji.ctx
  backs := ji.backs
  toks := fun _ => none
  flds := fun _ => none
  kind := .normal
}

def RcJCtx.toTok (J : RcJCtx) : RcJCtxTok := fun j => (J j).map JInfo.toTok

theorem TokCtx.DropsTo.refl (X : TokCtx) : X.DropsTo X :=
  ⟨fun _ ti h => ⟨ti, h, rfl, rfl, fun _ h => h⟩, fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩

/-- `RcTyped` code is `RcTypedTok` code without tokens. -/
theorem RcTyped.toTok
    {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {Γ : RcCtx}
    {c : Code .impure} (h : RcTyped S retTy rl? J Γ c)
    : ∀ X : TokCtx, (∀ t, X.toks t = none) → RcTypedTok S retTy rl? J.toTok Γ X c := by
  induction h with
  | weaken hd hwf _ ih => exact fun X hX => .weaken hd hwf (.refl X) (ih X hX)
  | let_ hx hlet hd hwf _ ih =>
    exact fun X hX =>
      .let_ hx (hX _) hlet hd hwf
        (ih _ fun t => by simp [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hX])
  | deadEnd hd =>
    exact fun _ _ => .deadEnd hd
  | letValues hps hnd hrl hpos hty hne hbd hfps hsz hfit hcons hwf hbl hd hwf2 _ ih =>
    exact fun X hX =>
      .letValues (fun p hp => ⟨(hps p hp).1, hX _, (hps p hp).2⟩) hnd hrl hpos hty hne hbd hfps
        hsz hfit hcons hwf hbl hd hwf2
        (ih _ fun t => by rw [TokCtx.bindParams_toks]; exact hX t)
  | deadEndLetValues hfps hi hty ha hnp =>
    exact fun _ _ => .deadEndLetValues hfps hi hty ha hnp
  | @jp J Γ decl k ji hJ hps hsub htok _ hwfc hfresh hbk _ _ ihb ihk =>
    intro X hX
    have hJ'
        : (fun i => if i = decl.fvarId then some ji.toTok else J.toTok i)
          = RcJCtx.toTok (fun i => if i = decl.fvarId then some ji else J i) := by
      funext i; by_cases hi : i = decl.fvarId <;> simp [RcJCtx.toTok, hi]
    refine .jp ji.toTok (by simp [RcJCtx.toTok, hJ]) hps hsub htok
      (fun t ht => by simp [JInfo.toTok] at ht)
      ⟨
        hwfc,
        fun p hp => ⟨(hfresh p (hps ▸ hp)).1, rfl⟩,
        fun p hp hb => hbk p (hps ▸ hp) hb,
        trivial,
        fun t ti h => by simp [JInfo.toTok] at h,
        fun y q j h => by simp [JInfo.toTok] at h,
        fun y q j h => by simp [JInfo.toTok] at h
      ⟩
      (fun p hp => ⟨(hfresh p hp).2, hX _⟩)
      ?_ ?_
    · have hb : ji.toTok.bodyCtx = ji.ctx.bindParams ji.backs decl.params.toList := by
        simp [JInfoTok.bodyCtx, JInfo.toTok, hps]
      rw [hb]
      exact ihb _ fun t => by simp [JInfoTok.bodyTokCtx, JInfo.toTok]
    · grind
  | @jmp J Γ j as ji Γ₁ hji hlen hfit hcons hbb hd =>
    exact fun X _ =>
      .jmp (ji := ji.toTok) (by simp [RcJCtx.toTok, hji]) rfl hlen hfit hcons hbb hd
        ⟨fun t ti h => by simp [JInfo.toTok] at h, fun y q j h => by simp [JInfo.toTok] at h⟩
  | cases hx hl hig hwf _ _ ihc ihd =>
    exact fun X hX =>
      .cases hx hl hig hwf
        (fun info k h hm he => ihc info k h hm he X hX)
        (fun k hm => ihd k hm X hX)
  | ret hx hk hcons hno =>
    exact fun _ _ => .ret hx hk hcons hno
  | returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno =>
    exact fun _ _ => .returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno
  | unreach =>
    exact fun _ _ => .unreach
  | inc hx hm hpers hchk hobj hn _ ih =>
    exact fun X hX => .inc hx hm hpers hchk hobj hn (ih X hX)
  | dec hx hm hd hwf hpers hchk hobj ho _ ih =>
    exact fun X hX => .dec hx hm hd hwf hpers (fun hc => .inl (hchk hc)) hobj ho (ih X hX)
  | uset hx hm hy hly hty hJ _ ih =>
    exact fun X hX =>
      .uset hx hm hy hly hty
        (fun j ji h => by
          simp only [RcJCtx.toTok, Option.map_eq_some_iff] at h
          obtain ⟨ji', h', rfl⟩ := h
          exact ⟨hJ j ji' h', rfl⟩)
        (ih _ hX)
  | sset hx hm hy hly hyt hty hJ _ ih =>
    exact fun X hX =>
      .sset hx hm hy hly hyt hty
        (fun j ji h => by
          simp only [RcJCtx.toTok, Option.map_eq_some_iff] at h
          obtain ⟨ji', h', rfl⟩ := h
          exact ⟨hJ j ji' h', rfl⟩)
        (ih _ hX)

def Decl.RcTypedTok (S : Sigs) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c =>
    Lean.Compiler.LCNF.Sem.RcTypedTok S decl.type (S.resultLayout decl.name)
      (fun _ => none) (paramsCtx decl.params) {} c
  | .extern .. => True

theorem Decl.RcTyped.toTok {S : Sigs} {decl : Decl .impure} (h : Decl.RcTyped S decl)
    : Decl.RcTypedTok S decl := by
  unfold Decl.RcTyped at h
  unfold Decl.RcTypedTok
  split at h
  · rename_i hv
    rw [hv]
    have := Lean.Compiler.LCNF.Sem.RcTyped.toTok h {} fun _ => rfl
    have hJ : RcJCtx.toTok (fun _ => none) = fun _ => none := by funext j; rfl
    rwa [hJ] at this
  · rename_i hv; rw [hv]; trivial

end Lean.Compiler.LCNF.Sem
