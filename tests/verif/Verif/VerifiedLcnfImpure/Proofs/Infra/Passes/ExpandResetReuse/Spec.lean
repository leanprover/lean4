module

public import Verif.VerifiedLcnfImpure.Passes.ExpandResetReuse
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Attach
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.GrindAttr
import all Lean.Compiler.LCNF.Basic

/-!
Relational specification of `expandResetReuse`.

Up to the choice of fresh variable and binder names, `expandResetReuse` is deterministic. Its
self-set checks read `let` bindings from the local context via `findLetValue?`, which the
specification abstracts as a map `L : LetVals`. Pure copies of the helper computations (`eraseF`,
`collectF`, `partitionF`, and the hot/cold path builders) mirror the implementation directly.

* `Code.PRT L T rt c c'` relates input code `c` to the result `c'` of running `processResetCont`
  for all pending reset tokens in `T`, rewriting `dec t` into `del t` and expanding `reuse t`
  along with its trailing sets into a conditional fast/slow path jumping to a join point.
* `Code.ERT L T rt c c'` relates input code `c` to the final output `c'` of `expandResetReuse`
  while simultaneously discharging the pending tokens in `T`. Each `reset` rule covers the suffix
  `suf` of projections and `inc`s modified by `eraseF` (`ESuf`) and adds the newly created token to
  `T` for the continuation.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType

/-! ## Pure copies of the helpers -/

def eraseGoF (L : LetVals) (nFields : Nat) (targetId : FVarId) (ds keep : Array (CodeDecl .impure))
    (mask : Mask)
    : Nat → Array (CodeDecl .impure) × Array (CodeDecl .impure) × Mask
  | 0 => (ds, keep, mask)
  | fuel + 1 =>
    if !ds.isEmpty then
      let d := ds.back!
      match d with
      | .let { value := .sproj .., .. } | .let { value := .uproj .., .. }
      | .let { value := .oproj .., .. } =>
        eraseGoF L nFields targetId ds.pop (keep.push d) mask fuel
      | .inc z n c p =>
        match L z with
        | some (.oproj i x _) =>
          if targetId != x then
            (ds, keep, mask)
          else if !(mask[i]? matches some none) then
            eraseGoF L nFields targetId ds.pop (keep.push d) mask fuel
          else
            let keep := if n == 1 then keep else keep.push (.inc z (n - 1) c p)
            eraseGoF L nFields targetId ds.pop keep (mask.set! i (some (z, c, p))) fuel
        | _ => (ds, keep, mask)
      | _ => (ds, keep, mask)
    else
      (ds, keep, mask)

/-- `eraseProjIncFor`. -/
def eraseF (L : LetVals) (nFields : Nat) (targetId : FVarId) (ds : Array (CodeDecl .impure))
    : Array (CodeDecl .impure) × Mask :=
  let (ds, keep, mask) := eraseGoF L nFields targetId ds #[] (Array.replicate nFields none) ds.size
  (ds ++ keep.reverse, mask)

def mkIfF (discr : FVarId) (discrType : Expr) (resultType : Expr) (t e : Code .impure)
    : Code .impure :=
  .cases <| .mk discrType.getAppFn.constName! resultType discr #[
    .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } e,
    .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } t
  ]

def remapSetsF (targetId : FVarId) (sets : Array (CodeDecl .impure)) : Array (CodeDecl .impure) :=
  sets.map fun
    | .oset _ i y => .oset targetId i y
    | .sset _ i offset y ty => .sset targetId i offset y ty
    | .uset _ i y => .uset targetId i y
    | _ => unreachable!

def isSelfOsetF (L : LetVals) (fvarId : FVarId) (i : Nat) (y : Arg .impure) : Bool :=
  match y with
  | .fvar y =>
    match L y with
    | some (.oproj i' fvarId') => i == i' && fvarId == fvarId'
    | _ => false
  | .erased => false

def isSelfUsetF (L : LetVals) (fvarId : FVarId) (i : Nat) (y : FVarId) : Bool :=
  match L y with
  | some (.uproj i' fvarId') => i == i' && fvarId == fvarId'
  | _ => false

def isSelfSsetF (L : LetVals) (fvarId : FVarId) (i : Nat) (offset : Nat) (y : FVarId) : Bool :=
  match L y with
  | some (.sproj i' offset' fvarId') => i == i' && offset == offset' && fvarId == fvarId'
  | _ => false

def isSelfSetF (L : LetVals) (selfId : FVarId) : CodeDecl .impure → Bool
  | .oset _ i y => isSelfOsetF L selfId i y
  | .uset _ i y => isSelfUsetF L selfId i y
  | .sset _ i offset y _ => isSelfSsetF L selfId i offset y
  | _ => unreachable!

/-- `partitionSelfSets`: the self sets and the necessary sets. -/
def partitionF (L : LetVals) (selfId : FVarId) (sets : Array (CodeDecl .impure))
    : Array (CodeDecl .impure) × Array (CodeDecl .impure) :=
  (sets.filter (isSelfSetF L selfId), sets.filter (! isSelfSetF L selfId ·))

def collectGoF (target : FVarId) (sets : Array (CodeDecl .impure)) (k : Code .impure)
    : Array (CodeDecl .impure) × Code .impure :=
  match k with
  | .oset (fvarId := fvarId) (k := k') ..
  | .sset (fvarId := fvarId) (k := k') ..
  | .uset (fvarId := fvarId) (k := k') .. =>
    if target != fvarId then
      (sets, k)
    else
      collectGoF target (sets.push k.toCodeDecl!) k'
  | _ => (sets, k)

/-- `collectSucceedingSets`. -/
def collectF (target : FVarId) (k : Code .impure) : Array (CodeDecl .impure) × Code .impure :=
  collectGoF target #[] k

/--
The cold path of a `reuse`: allocate `a`, perform the self sets on it, and enter the join point.
-/
def reuseSlowF
    (decl : LetDecl .impure) (info : CtorInfo) (args : Array (Arg .impure)) (contJpId : FVarId)
    (a : FVarId) (abn : Name) (selfSets : Array (CodeDecl .impure))
    : Code .impure :=
  .let ⟨a, abn, decl.type, .ctor info args⟩
    (attachCodeDecls (remapSetsF a selfSets) (.jmp contJpId #[.fvar a]))

/-- The hot path of a `reuse`: update the token in place except for the self fields. -/
def reuseFastF
    (L : LetVals) (resetTokenId : FVarId) (info : CtorInfo) (update : Bool)
    (args : Array (Arg .impure)) (contJpId : FVarId) (origAllocId : FVarId)
    : Code .impure :=
  let code :=
    (List.range args.size).foldl (init := .jmp contJpId #[.fvar resetTokenId]) fun code idx =>
      if ! isSelfOsetF L origAllocId idx args[idx]! then
        .oset resetTokenId idx args[idx]! code
      else
        code
  if update then .setTag resetTokenId info.cidx code else code

/-- The cold path of a `reset`: restore the erased `inc`s, release the object, pass `box(0)`. -/
def resetSlowF (origAllocId : FVarId) (mask : Mask) (resetJpId : FVarId) (isSharedId : FVarId)
    : Code .impure :=
  mask.foldl
    (init := .dec origAllocId 1 false false none (.jmp resetJpId #[.erased, .fvar isSharedId]))
    fun code field? =>
      match field? with
      | some (fvarId, check, persistent) => .inc fvarId 1 check persistent code
      | none => code

/-- The hot path of a `reset`: release the fields that were not projected, pass the object. -/
def resetFastF
    (origAllocId : FVarId) (mask : Mask) (resetJpId : FVarId) (isSharedId : FVarId)
    (us : Nat → FVarId × Name)
    : Code .impure :=
  (List.range mask.size).foldl (init := .jmp resetJpId #[.fvar origAllocId, .fvar isSharedId])
    fun code idx =>
      if mask[idx]!.isSome then
        code
      else
        .let ⟨(us idx).1, (us idx).2, tobject, .oproj idx origAllocId⟩
          (.dec (us idx).1 1 true false none code)

/-! ## Erased projection suffixes and pending tokens -/

/-- A `let` declaration that projects a scalar, `USize`, or object field. -/
def IsProj : CodeDecl .impure → Prop
  | .let ⟨_, _, _, .sproj ..⟩ => True
  | .let ⟨_, _, _, .uproj ..⟩ => True
  | .let ⟨_, _, _, .oproj ..⟩ => True
  | _ => False

/--
Relates a suffix `ds` of declarations before a `reset` of `p` to the suffix `ds'` produced by
`eraseF`: `ds` consists of projections and `inc`s of object projections of `p` (according to `L`),
and `ds'` decrements by one the `inc` count of each `(field, var, check, persistent)` tuple
recorded in `zs`. Each erased `inc z` is the last `inc z` in `ds`.
-/
inductive ESuf (L : LetVals) (p : FVarId)
  : List (CodeDecl .impure) → List (CodeDecl .impure) → List (Nat × FVarId × Bool × Bool) → Prop
  | nil : ESuf L p [] [] []
  | proj {d ds ds' zs} : IsProj d → ESuf L p ds ds' zs → ESuf L p (d :: ds) (d :: ds') zs
  | keep {z i h n c pe ds ds' zs}
    : L z = some (.oproj i p h) → ESuf L p ds ds' zs
      → ESuf L p (.inc z n c pe :: ds) (.inc z n c pe :: ds') zs
  | erase {z i h n c pe ds ds' zs}
    : L z = some (.oproj i p h)
      → (∀ d ∈ ds, ∀ n' c' pe' hh, d ≠ .inc z n' c' pe' hh)
      → ESuf L p ds ds' zs
      → ESuf L p (.inc z n c pe :: ds)
        ((if n == 1 then [] else [.inc z (n - 1) c pe]) ++ ds')
        ((i, z, c, pe) :: zs)

/--
The projection mask has length `nFields` and records exactly the `(field, var, check, persistent)`
entries in `zs` at pairwise distinct field indices.
-/
def MaskOk (nFields : Nat) (mask : Mask) (zs : List (Nat × FVarId × Bool × Bool)) : Prop :=
  mask.size = nFields
    ∧ (∀ i z c pe, mask[i]? = some (some (z, c, pe)) ↔ (i, z, c, pe) ∈ zs)
    ∧ (zs.map Prod.fst).Nodup

/--
Maps each active reset token `t` to `(p, f)`, where `p` is the reset source object and `f` is the
boolean flag parameter of the join point introduced for that `reset`.
-/
abbrev TMap := FVarId → Option (FVarId × FVarId)

def TMap.set (T : TMap) (t : FVarId) (v : Option (FVarId × FVarId)) : TMap := fun x =>
  if x = t then v else T x

theorem TMap.set_set_none {T : TMap} {t : FVarId} (h : T t = none) (v : Option (FVarId × FVarId))
    : (T.set t v).set t none = T := by
  funext x; by_cases hx : x = t <;> simp [TMap.set, hx, h]

theorem TMap.set_comm (T : TMap) {t t' : FVarId} (h : t ≠ t') (v w : Option (FVarId × FVarId))
    : (T.set t v).set t' w = (T.set t' w).set t v := by
  funext x; by_cases hx : x = t <;> by_cases hx' : x = t' <;> simp_all [TMap.set]

/-! ## The relations -/

mutual

/--
Relates input code `c` to the result `c'` of running `processResetCont` for every pending token
in `T` at once, up to fresh names.
-/
inductive Code.PRT (L : LetVals) : TMap → Expr → Code .impure → Code .impure → Prop
  | decT {T rt t p f n check persistent objs? k k' h h'}
    : T t = some (p, f) → n = 1 → Code.PRT L (T.set t none) rt k k'
      → Code.PRT L T rt (.dec t n check persistent objs? k h) (.del t k' h')
  | dec {T rt y n check persistent objs? k k' h}
    : T y = none → Code.PRT L T rt k k'
      → Code.PRT L T rt (.dec y n check persistent objs? k h) (.dec y n check persistent objs? k' h)
  | reuseT {T rt t p f decl info u xs h k sets k₀ b' rjp bn a abn}
    : decl.value = .reuse t info u xs h → T t = some (p, f) → collectF decl.fvarId k = (sets, k₀)
      → Code.PRT L (T.set t none) rt (attachCodeDecls (partitionF L p sets).2 k₀) b'
      → Code.PRT L T rt (.let decl k)
        (.jp ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt, b'⟩
          (mkIfF f uint8 rt (reuseSlowF decl info xs rjp a abn (partitionF L p sets).1)
            (reuseFastF L t info u xs rjp p)))
  | let_ {T rt decl k k'}
    : (∀ t info u xs h, decl.value = .reuse t info u xs h → T t = none) → Code.PRT L T rt k k'
      → Code.PRT L T rt (.let decl k) (.let decl k')
  | letValues {T rt ps f as k k' h}
    : Code.PRT L T rt k k'
      → Code.PRT L T rt (.letValues ps f as k h) (.letValues ps f as k' h)
  | jp {T rt j bn ps ty b b' k k'}
    : Code.PRT L T ty b b' → Code.PRT L T rt k k'
      → Code.PRT L T rt (.jp ⟨j, bn, ps, ty, b⟩ k) (.jp ⟨j, bn, ps, ty, b'⟩ k')
  | cases {T rt tn crt d alts alts'}
    : Alts.PRT L T crt alts alts'
      → Code.PRT L T rt (.cases ⟨tn, crt, d, ⟨alts⟩⟩) (.cases ⟨tn, crt, d, ⟨alts'⟩⟩)
  | oset {T rt x i y k k' h}
    : Code.PRT L T rt k k' → Code.PRT L T rt (.oset x i y k h) (.oset x i y k' h)
  | uset {T rt x i y k k' h}
    : Code.PRT L T rt k k' → Code.PRT L T rt (.uset x i y k h) (.uset x i y k' h)
  | sset {T rt x i off y ty k k' h}
    : Code.PRT L T rt k k' → Code.PRT L T rt (.sset x i off y ty k h) (.sset x i off y ty k' h)
  | setTag {T rt x cidx k k' h}
    : Code.PRT L T rt k k' → Code.PRT L T rt (.setTag x cidx k h) (.setTag x cidx k' h)
  | inc {T rt x n check persistent k k' h}
    : Code.PRT L T rt k k'
      → Code.PRT L T rt (.inc x n check persistent k h) (.inc x n check persistent k' h)
  | del {T rt x k k' h} : Code.PRT L T rt k k' → Code.PRT L T rt (.del x k h) (.del x k' h)
  | jmp {T rt j as} : Code.PRT L T rt (.jmp j as) (.jmp j as)
  | ret {T rt x} : Code.PRT L T rt (.return x) (.return x)
  | retValues {T rt as h} : Code.PRT L T rt (.returnValues as h) (.returnValues as h)
  | unreach {T rt ty} : Code.PRT L T rt (.unreach ty) (.unreach ty)

inductive Alts.PRT (L : LetVals) : TMap → Expr → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {T rt} : Alts.PRT L T rt [] []
  | ctorAlt {T rt info k k' h alts alts'}
    : Code.PRT L T rt k k' → Alts.PRT L T rt alts alts'
      → Alts.PRT L T rt (.ctorAlt info k h :: alts) (.ctorAlt info k' h :: alts')
  | default {T rt k k' alts alts'}
    : Code.PRT L T rt k k' → Alts.PRT L T rt alts alts'
      → Alts.PRT L T rt (.default k :: alts) (.default k' :: alts')

end

mutual

/--
Relates input code `c` to the output `c'` of `expandResetReuse` while discharging all pending
tokens in `T`. The `reset` rule consumes the suffix `suf` modified by `eraseF` (`ESuf`) and adds
the new token to `T` when expanding the continuation.
-/
inductive Code.ERT (L : LetVals) : TMap → Expr → Code .impure → Code .impure → Prop
  | decT {T rt t p f n check persistent objs? k k' h h'}
    : T t = some (p, f) → n = 1 → Code.ERT L (T.set t none) rt k k'
      → Code.ERT L T rt (.dec t n check persistent objs? k h) (.del t k' h')
  | dec {T rt y n check persistent objs? k k' h}
    : T y = none → Code.ERT L T rt k k'
      → Code.ERT L T rt (.dec y n check persistent objs? k h) (.dec y n check persistent objs? k' h)
  | reuseT {T rt t p f decl info u xs h k sets k₀ b' rjp bn a abn}
    : decl.value = .reuse t info u xs h → T t = some (p, f) → collectF decl.fvarId k = (sets, k₀)
      → Code.ERT L (T.set t none) rt (attachCodeDecls (partitionF L p sets).2 k₀) b'
      → Code.ERT L T rt (.let decl k)
        (.jp ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt, b'⟩
          (mkIfF f uint8 rt (reuseSlowF decl info xs rjp a abn (partitionF L p sets).1)
            (reuseFastF L t info u xs rjp p)))
  | let_ {T rt decl k k'}
    : (∀ n p h, decl.value ≠ .reset n p h)
      → (∀ t info u xs h, decl.value = .reuse t info u xs h → T t = none) → Code.ERT L T rt k k'
      → Code.ERT L T rt (.let decl k) (.let decl k')
  | letValues {T rt ps f as k k' h}
    : Code.ERT L T rt k k'
      → Code.ERT L T rt (.letValues ps f as k h) (.letValues ps f as k' h)
  | reset {T rt suf suf' zs mask decl n p h k k₂ rj rjbn f fbn c cbn us}
    : ESuf L p suf suf' zs → MaskOk n mask zs → decl.value = .reset n p h
      → Code.ERT L (T.set decl.fvarId (some (p, f))) rt k k₂
      → Code.ERT L T rt (suf.foldr attachCodeDecl (.let decl k))
        (suf'.foldr attachCodeDecl
          (.jp
            ⟨
              rj,
              rjbn,
              #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
              rt,
              k₂
            ⟩
            (.let ⟨c, cbn, uint8, .isShared p⟩
              (mkIfF c uint8 rt (resetSlowF p mask rj c) (resetFastF p mask rj c us)))))
  | jp {T rt j bn ps ty b b' k k'}
    : Code.ERT L T ty b b' → Code.ERT L T rt k k'
      → Code.ERT L T rt (.jp ⟨j, bn, ps, ty, b⟩ k) (.jp ⟨j, bn, ps, ty, b'⟩ k')
  | cases {T rt tn crt d alts alts'}
    : Alts.ERT L T crt alts alts'
      → Code.ERT L T rt (.cases ⟨tn, crt, d, ⟨alts⟩⟩) (.cases ⟨tn, crt, d, ⟨alts'⟩⟩)
  | oset {T rt x i y k k' h}
    : Code.ERT L T rt k k' → Code.ERT L T rt (.oset x i y k h) (.oset x i y k' h)
  | uset {T rt x i y k k' h}
    : Code.ERT L T rt k k' → Code.ERT L T rt (.uset x i y k h) (.uset x i y k' h)
  | sset {T rt x i off y ty k k' h}
    : Code.ERT L T rt k k' → Code.ERT L T rt (.sset x i off y ty k h) (.sset x i off y ty k' h)
  | setTag {T rt x cidx k k' h}
    : Code.ERT L T rt k k' → Code.ERT L T rt (.setTag x cidx k h) (.setTag x cidx k' h)
  | inc {T rt x n check persistent k k' h}
    : Code.ERT L T rt k k'
      → Code.ERT L T rt (.inc x n check persistent k h) (.inc x n check persistent k' h)
  | del {T rt x k k' h} : Code.ERT L T rt k k' → Code.ERT L T rt (.del x k h) (.del x k' h)
  | jmp {T rt j as} : Code.ERT L T rt (.jmp j as) (.jmp j as)
  | ret {T rt x} : Code.ERT L T rt (.return x) (.return x)
  | retValues {T rt as h} : Code.ERT L T rt (.returnValues as h) (.returnValues as h)
  | unreach {T rt ty} : Code.ERT L T rt (.unreach ty) (.unreach ty)

inductive Alts.ERT (L : LetVals) : TMap → Expr → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {T rt} : Alts.ERT L T rt [] []
  | ctorAlt {T rt info k k' h alts alts'}
    : Code.ERT L T rt k k' → Alts.ERT L T rt alts alts'
      → Alts.ERT L T rt (.ctorAlt info k h :: alts) (.ctorAlt info k' h :: alts')
  | default {T rt k k' alts alts'}
    : Code.ERT L T rt k k' → Alts.ERT L T rt alts alts'
      → Alts.ERT L T rt (.default k :: alts) (.default k' :: alts')

end

/--
Relates a prefix of pending declarations `ds` to their expanded form `ds'`, threading the pending
token map from `T` before the prefix to `T'` after it.
-/
inductive Decls.ERT (L : LetVals)
  : TMap → List (CodeDecl .impure) → List (CodeDecl .impure) → TMap → Prop
  | nil {T} : Decls.ERT L T [] [] T
  | jp {T T' j bn ps ty b b' ds ds'}
    : Code.ERT L T ty b b' → Decls.ERT L T ds ds' T'
      → Decls.ERT L T (.jp ⟨j, bn, ps, ty, b⟩ :: ds) (.jp ⟨j, bn, ps, ty, b'⟩ :: ds') T'
  | decT {T T' t p f n check persistent objs? ds ds'}
    : T t = some (p, f) → n = 1 → Decls.ERT L (T.set t none) ds ds' T'
      → Decls.ERT L T (.dec t n check persistent objs? :: ds) (.del t :: ds') T'
  | same {T T' d ds ds'}
    : (∀ fd, d ≠ .jp fd) → (∀ y n c pe o, d = .dec y n c pe o → T y = none)
      → (∀ decl t info u xs h, d = .let decl → decl.value = .reuse t info u xs h → T t = none)
      → (∀ decl n p h, d = .let decl → decl.value ≠ .reset n p h) → Decls.ERT L T ds ds' T'
      → Decls.ERT L T (d :: ds) (d :: ds') T'

theorem Code.ERT.attach
    {L : LetVals} {rt : Expr} {k k' : Code .impure} {T T' : TMap} {ds ds' : List (CodeDecl .impure)}
    (hds : Decls.ERT L T ds ds' T') (h : Code.ERT L T' rt k k')
    : Code.ERT L T rt (ds.foldr attachCodeDecl k) (ds'.foldr attachCodeDecl k') := by
  induction hds with
  | nil => exact h
  | jp hb _ ih => exact .jp hb (ih h)
  | decT ht hn _ ih => exact .decT ht hn (ih h)
  | @same _ _ d _ _ hj _ _ _ _ ih =>
    cases d <;> first
      | exact absurd rfl (hj _)
      | nomatch ‹Purity.impure = .pure›
      | (constructor <;> grind)

mutual

theorem Code.PRT.refl (L : LetVals)
    : ∀ (rt : Expr) (c : Code .impure), Code.PRT L (fun _ => none) rt c c
  | _, .let _ k => .let_ (fun _ _ _ _ _ _ => rfl) (Code.PRT.refl L _ k)
  | _, .letValues .. => .letValues (Code.PRT.refl L _ _)
  | _, .jp ⟨_, _, _, ty, b⟩ k => .jp (Code.PRT.refl L ty b) (Code.PRT.refl L _ k)
  | _, .cases ⟨_, crt, _, ⟨alts⟩⟩ => .cases (Alts.PRT.refl L crt alts)
  | _, .oset .. => .oset (Code.PRT.refl L _ _)
  | _, .uset .. => .uset (Code.PRT.refl L _ _)
  | _, .sset .. => .sset (Code.PRT.refl L _ _)
  | _, .setTag .. => .setTag (Code.PRT.refl L _ _)
  | _, .inc .. => .inc (Code.PRT.refl L _ _)
  | _, .dec .. => .dec rfl (Code.PRT.refl L _ _)
  | _, .del .. => .del (Code.PRT.refl L _ _)
  | _, .jmp .. => .jmp
  | _, .return .. => .ret
  | _, .returnValues .. => .retValues
  | _, .unreach .. => .unreach
  | _, .fun _ _ h => nomatch h

theorem Alts.PRT.refl (L : LetVals)
    : ∀ (rt : Expr) (alts : List (Alt .impure)), Alts.PRT L (fun _ => none) rt alts alts
  | _, [] => .nil
  | _, .ctorAlt _ k _ :: alts => .ctorAlt (Code.PRT.refl L _ k) (Alts.PRT.refl L _ alts)
  | _, .default k :: alts => .default (Code.PRT.refl L _ k) (Alts.PRT.refl L _ alts)
  | _, .alt _ _ _ h :: _ => nomatch h

end

end Lean.Compiler.LCNF.ERSpec
