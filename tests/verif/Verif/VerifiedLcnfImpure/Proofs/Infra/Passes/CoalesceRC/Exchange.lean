module

public import Verif.VerifiedLcnfImpure.Passes.CoalesceRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
public import Lean.Compiler.LCNF.Semantics.Builtins
public import Lean.Compiler.LCNF.Semantics.Heap.Contracts
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Heap.Lemmas
import all Lean.Compiler.LCNF.Semantics.Heap.Wp
import all Lean.Compiler.LCNF.Semantics.Builtins
import all Lean.Compiler.LCNF.Semantics.Generic.All
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
Stage 2 of `coalesceRC` (`ExchRel`, `DeclExchRel`, `DeclsExchRel`): bottom-up application of
`coalesceArrayExchange?` and `coalesceRefField?` on Stage 1 code.

We characterize its behavior relationally via `ExchRel`, prove compatibility with `borrowDiscr?`,
prove preservation of `Decls.WF`, `Decl.ImpureTypesKnown`, `Decl.IndicesInBounds`, `Decl.DecsDead`,
`StoreEq`, `NGenFresh`, and declaration signatures, and prove Heap-level refinement under
`Heap.Env.withBuiltins Δ₀` given `BuiltinSigsAgree`, builtin non-multi-return layouts, and
`HeapSpecMono (Δ₀ ``ST.Prim.Ref.get)`.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.CoalSpec

open Sem ImpureType

/-! ## Relational specification -/

/-- Helper for the borrowed get name in an array exchange. -/
def exchGetB (natIndex : Bool) : Name :=
  if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed

/-- Helper for the exclusive no-dec set name in an array exchange. -/
def exchPutNoDec (natIndex : Bool) : Name :=
  if natIndex then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec

/-- A single array-exchange rewrite introducing the fresh binder `arr`. -/
inductive ExchStep (arr : FVarId) : Code .impure → Code .impure → Prop
  | plain {read write : LetDecl .impure} {rest : Code .impure}
      {natIndex : Bool} {xs i v : FVarId} {bn : Name}
      (hget : read.value = .fap (if natIndex then ``Array.getInternal else ``Array.uget)
        #[.erased, .fvar xs, .fvar i, .erased])
      (hput : write.value = .fap (if natIndex then ``Array.set else ``Array.uset)
        #[.erased, .fvar xs, .fvar i, .fvar v, .erased])
      (hv : v ≠ read.fvarId) :
      ExchStep arr
        (.let read (.let write rest))
        (.let ⟨arr, bn, write.type, .fap ``Array.ensureExclusive #[.erased, .fvar xs]⟩
          (.let { read with value := (.fap (exchGetB natIndex) #[.erased, .fvar arr, .fvar i, .erased]) }
            (.let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) }
              rest)))
  | placeholder {read d write : LetDecl .impure} {rest : Code .impure}
      {info : CtorInfo} {natIndex : Bool} {xs i v : FVarId} {bn : Name}
      (hget : read.value = .fap (if natIndex then ``Array.getInternal else ``Array.uget)
        #[.erased, .fvar xs, .fvar i, .erased])
      (hd : d.value = .ctor info #[])
      (hscalar : info.isScalar = true)
      (hput : write.value = .fap (if natIndex then ``Array.set else ``Array.uset)
        #[.erased, .fvar xs, .fvar i, .fvar v, .erased])
      (hv : v ≠ read.fvarId) :
      ExchStep arr
        (.let read (.let d (.let write rest)))
        (.let ⟨arr, bn, write.type, .fap ``Array.ensureExclusive #[.erased, .fvar xs]⟩
          (.let { read with value := (.fap (exchGetB natIndex) #[.erased, .fvar arr, .fvar i, .erased]) }
            (.let d
              (.let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) }
                rest))))

/-- A single ref-field coalescing rewrite introducing the fresh binder `idx`. -/
inductive RefFieldStep (idx : FVarId) : Code .impure → Code .impure → Prop
  | mk {read field : LetDecl .impure} {rest : Code .impure}
      {r : FVarId} {i : Nat} {incChk decChk : Bool} {decObjs? : Option Nat} {bn : Name}
      {h1 h2 h3 h4}
      (hread : read.value = .fap ``ST.Prim.Ref.get #[.erased, .erased, .fvar r, .erased] h1)
      (hfield : field.value = .oproj i read.fvarId h2) :
      RefFieldStep idx
        (.let read (.let field (.inc field.fvarId 1 incChk false
          (.dec read.fvarId 1 decChk false decObjs? rest h4) h3)))
        (.let ⟨idx, bn, ImpureType.uint32, .lit (.uint32 i.toUInt32)⟩
          (.let { field with value := (.fap ``ST.Prim.Ref.getField
            #[.erased, .erased, .fvar r, .fvar idx, .erased]) } rest))

mutual

/-- Relational specification of Stage 2 (`coalesceArrayExchange?` and `coalesceRefField?`)
    tracking name-generator evolution `g ↦ g'`. -/
inductive ExchRel : NameGenerator → NameGenerator → Code .impure → Code .impure → Prop
  | refl {g c} : ExchRel g g c c
  | let_ {g g' decl k k'} : ExchRel g g' k k' → ExchRel g g' (.let decl k) (.let decl k')
  | letValues {g g' rs f as k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.letValues rs f as k h) (.letValues rs f as k' h)
  | letExch {g g₁ decl k k' out} :
      ExchRel g g₁ k k' →
      ExchStep ⟨g₁.curr⟩ (.let decl k') out →
      ExchRel g g₁.next (.let decl k) out
  | letRefField {g g₁ decl k k' out} :
      ExchRel g g₁ k k' →
      RefFieldStep ⟨g₁.curr⟩ (.let decl k') out →
      ExchRel g g₁.next (.let decl k) out
  | jp {g g₁ g₂ decl b' k k'} :
      ExchRel g g₁ decl.value b' →
      ExchRel g₁ g₂ k k' →
      ExchRel g g₂ (.jp decl k) (.jp ⟨decl.fvarId, decl.binderName, decl.params, decl.type, b'⟩ k')
  | cases {g g' c alts'} :
      AltsExchRel g g' c.alts.toList alts'.toList →
      ExchRel g g' (.cases c) (.cases (c.updateAlts alts'))
  | inc {g g' x n chk p k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.inc x n chk p k h) (.inc x n chk p k' h)
  | dec {g g' x n chk p o k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.dec x n chk p o k h) (.dec x n chk p o k' h)
  | del {g g' x k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.del x k h) (.del x k' h)
  | oset {g g' x i y k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.oset x i y k h) (.oset x i y k' h)
  | uset {g g' x i y k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.uset x i y k h) (.uset x i y k' h)
  | sset {g g' x i o y ty k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.sset x i o y ty k h) (.sset x i o y ty k' h)
  | setTag {g g' x i k k' h} :
      ExchRel g g' k k' → ExchRel g g' (.setTag x i k h) (.setTag x i k' h)

inductive AltsExchRel : NameGenerator → NameGenerator → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {g} : AltsExchRel g g [] []
  | ctor {g g₁ g₂ info k k' h as as'} :
      ExchRel g g₁ k k' →
      AltsExchRel g₁ g₂ as as' →
      AltsExchRel g g₂ (.ctorAlt info k h :: as) (.ctorAlt info k' h :: as')
  | default {g g₁ g₂ k k' as as'} :
      ExchRel g g₁ k k' →
      AltsExchRel g₁ g₂ as as' →
      AltsExchRel g g₂ (.default k :: as) (.default k' :: as')

end

/-! ## Monadic soundness of `Code.exch` -/

theorem coalesceArrayExchange?_spec
    {read : LetDecl .impure} {k : Code .impure} {action : CompilerM (Code .impure)}
    (h : coalesceArrayExchange? read k = some action) (σ : CompilerM.State) (g : NameGenerator) :
    ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
    action
    ⦃fun r _ s' => ExchStep ⟨g.curr⟩ (.let read k) r ∧ s'.ngen = g.next ∧ StoreEq σ s'⦄ := by
  rcases read with ⟨rfv, rbn, rty, rval⟩
  cases rval <;> try (cases h)
  rename_i get as hrp
  rcases as with ⟨_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩⟩ <;> try (cases h)
  cases a0 <;> try (cases h)
  cases a1 <;> try (cases h)
  cases a2 <;> try (cases h)
  cases a3 <;> try (cases h)
  rename_i xs i
  let read : LetDecl .impure := ⟨rfv, rbn, rty, .fap get #[.erased, .fvar xs, .fvar i, .erased]⟩
  change
    ((if (get == ``Array.getInternal || get == ``Array.uget) = true then some () else none).bind
      fun _ =>
        let (placeholder?, k') := match k with
          | .let d rest =>
            match d.value with
            | .ctor info #[] => if info.isScalar then (some d, rest) else (none, k)
            | _ => (none, k)
          | _ => (none, k)
        match k' with
        | .let write rest =>
          match write.value with
          | .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased] =>
            let natIndex := get == ``Array.getInternal
            (if (xs == ys && i == j && v != rfv) = true then some () else none).bind fun _ =>
            (if (put == (if natIndex then ``Array.set else ``Array.uset)) = true then some () else none).bind fun _ =>
            some do
              let arr ← mkLetDecl (← mkFreshBinderName `xs) write.type
                (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
              let getB := if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
              let putND := if natIndex then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
              let read' ← read.updateValue (.fap getB #[.erased, .fvar arr.fvarId, .fvar i, .erased])
              let write' ← write.updateValue (.fap putND #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
              let k := Code.let write' rest
              let k := if let some d := placeholder? then .let d k else k
              return .let arr (.let read' k)
          | _ => none
        | _ => none) = some action at h
  cases hget : (get == ``Array.getInternal || get == ``Array.uget)
  · rw [hget] at h; cases h
  rw [hget] at h
  rw [ite_eq_left rfl] at h
  dsimp only [Option.bind_some] at h
  have hget_eq : get = (if (get == ``Array.getInternal) then ``Array.getInternal else ``Array.uget) := by
    by_cases hg1 : get == ``Array.getInternal
    · simp [beq_iff_eq.1 hg1]
    · simp only [hg1, Bool.false_or, beq_iff_eq] at hget
      simp [hget]
  cases k <;> try (cases h)
  rename_i d rest
  rcases d with ⟨dfv, dbn, dty, dval⟩
  cases dval <;> try (cases h)
  · -- placeholder: `d.value = .ctor info cs`
    rename_i info cs hdp
    rcases cs with ⟨_ | _⟩ <;> try (cases h)
    let d : LetDecl .impure := ⟨dfv, dbn, dty, .ctor info #[]⟩
    change
      (match (if info.isScalar = true then (some d, rest) else (none, .let d rest)) with
       | (placeholder?, k') =>
         match k' with
         | .let write rest =>
           match write.value with
           | .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased] =>
             let natIndex := get == ``Array.getInternal
             (if (xs == ys && i == j && v != rfv) = true then some () else none).bind fun _ =>
             (if (put == (if natIndex then ``Array.set else ``Array.uset)) = true then some () else none).bind fun _ =>
             some do
               let arr ← mkLetDecl (← mkFreshBinderName `xs) write.type
                 (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
               let getB := if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
               let putND := if natIndex then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
               let read' ← read.updateValue (.fap getB #[.erased, .fvar arr.fvarId, .fvar i, .erased])
               let write' ← write.updateValue (.fap putND #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
               let k := Code.let write' rest
               let k := if let some d := placeholder? then .let d k else k
               return .let arr (.let read' k)
           | _ => none
         | _ => none) = some action at h
    cases hsc : info.isScalar
    · rw [hsc] at h; cases h
    rw [hsc] at h
    cases rest <;> try (cases h)
    rename_i write rest'
    rcases write with ⟨wfv, wbn, wty, wval⟩
    cases wval <;> try (cases h)
    rename_i put bs hwp
    rcases bs with ⟨_ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases h)
    cases b0 <;> try (cases h)
    cases b1 <;> try (cases h)
    cases b2 <;> try (cases h)
    cases b3 <;> try (cases h)
    cases b4 <;> try (cases h)
    rename_i ys j v
    let write : LetDecl .impure := ⟨wfv, wbn, wty, .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased]⟩
    change
      ((if (xs == ys && i == j && v != rfv) = true then some () else none).bind fun _ =>
       (if (put == (if get == ``Array.getInternal then ``Array.set else ``Array.uset)) = true then some () else none).bind fun _ =>
       some do
         let arr ← mkLetDecl (← mkFreshBinderName `xs) wty
           (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
         let getB := if get == ``Array.getInternal then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
         let putND := if get == ``Array.getInternal then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
         let read' ← read.updateValue (.fap getB #[.erased, .fvar arr.fvarId, .fvar i, .erased])
         let write' ← write.updateValue (.fap putND #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
         return .let arr (.let read' (.let d (.let write' rest')))) = some action at h
    cases hg2 : (xs == ys && i == j && v != rfv)
    · rw [hg2] at h; cases h
    rw [hg2] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
    cases hg3 : (put == (if get == ``Array.getInternal then ``Array.set else ``Array.uset))
    · rw [hg3] at h; cases h
    rw [hg3] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
    cases h
    have hxs : ys = xs := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hg2).1).1).symm
    have hi : j = i := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hg2).1).2).symm
    have hv : v ≠ rfv := by simpa [bne_iff_ne] using (Bool.and_eq_true_iff.1 hg2).2
    have hput : put = (if get == ``Array.getInternal then ``Array.set else ``Array.uset) := beq_iff_eq.1 hg3
    subst hxs; subst hi
    vcgen
    · rename_i hstore hngen
      subst hngen
      exact ExchStep.placeholder (natIndex := get == ``Array.getInternal)
        (by rw [← hget_eq]) rfl hsc (by rw [← hput]) hv
    · rename_i hngen; rw [hngen]
    · rename_i hstore _; exact hstore
  · -- plain: `d.value = .fap put bs`
    rename_i put bs hdp
    rcases bs with ⟨_ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩⟩ <;> try (cases h)
    cases b0 <;> try (cases h)
    cases b1 <;> try (cases h)
    cases b2 <;> try (cases h)
    cases b3 <;> try (cases h)
    cases b4 <;> try (cases h)
    rename_i ys j v
    let write : LetDecl .impure := ⟨dfv, dbn, dty, .fap put #[.erased, .fvar ys, .fvar j, .fvar v, .erased]⟩
    change
      ((if (xs == ys && i == j && v != rfv) = true then some () else none).bind fun _ =>
       (if (put == (if get == ``Array.getInternal then ``Array.set else ``Array.uset)) = true then some () else none).bind fun _ =>
       some do
         let arr ← mkLetDecl (← mkFreshBinderName `xs) dty
           (.fap ``Array.ensureExclusive #[.erased, .fvar xs])
         let getB := if get == ``Array.getInternal then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
         let putND := if get == ``Array.getInternal then ``Array.setExclusiveNoDec else ``Array.usetExclusiveNoDec
         let read' ← read.updateValue (.fap getB #[.erased, .fvar arr.fvarId, .fvar i, .erased])
         let write' ← write.updateValue (.fap putND #[.erased, .fvar arr.fvarId, .fvar i, .fvar v, .erased])
         return .let arr (.let read' (.let write' rest))) = some action at h
    cases hg2 : (xs == ys && i == j && v != rfv)
    · rw [hg2] at h; cases h
    rw [hg2] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
    cases hg3 : (put == (if get == ``Array.getInternal then ``Array.set else ``Array.uset))
    · rw [hg3] at h; cases h
    rw [hg3] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
    cases h
    have hxs : ys = xs := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hg2).1).1).symm
    have hi : j = i := (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hg2).1).2).symm
    have hv : v ≠ rfv := by simpa [bne_iff_ne] using (Bool.and_eq_true_iff.1 hg2).2
    have hput : put = (if get == ``Array.getInternal then ``Array.set else ``Array.uset) := beq_iff_eq.1 hg3
    subst hxs; subst hi
    vcgen
    · rename_i hstore hngen
      subst hngen
      exact ExchStep.plain (natIndex := get == ``Array.getInternal)
        (by rw [← hget_eq]) (by rw [← hput]) hv
    · rename_i hngen; rw [hngen]
    · rename_i hstore _; exact hstore

private theorem bool_rec_apply_false {P : Prop} {β : Type _}
    {f0 : false.Reflects P → β} {f1 : true.Reflects P → β}
    {b : Bool} (hb : b = false) (hr : b.Reflects P) :
    Bool.rec (motive := fun x => x.Reflects P → β) f0 f1 b hr = f0 (hb ▸ hr) := by
  subst hb; rfl

theorem coalesceRefField?_spec
    {read : LetDecl .impure} {k : Code .impure} {action : CompilerM (Code .impure)}
    (h : coalesceRefField? read k = some action) (σ : CompilerM.State) (g : NameGenerator) :
    ⦃fun _ s => StoreEq σ s ∧ s.ngen = g⦄
    action
    ⦃fun r _ s' => RefFieldStep ⟨g.curr⟩ (.let read k) r ∧ s'.ngen = g.next ∧ StoreEq σ s'⦄ := by
  rcases read with ⟨rfv, rbn, rty, rval⟩
  cases rval <;> try (cases h)
  rename_i f as h1
  cases f with
  | anonymous => cases h
  | num _ _ => cases h
  | str p1 s1 =>
    cases p1 with
    | anonymous => cases h
    | num _ _ => cases h
    | str p2 s2 =>
      cases p2 with
      | anonymous => cases h
      | num _ _ => cases h
      | str p3 s3 =>
        cases p3 with
        | anonymous => cases h
        | num _ _ => cases h
        | str p4 s4 =>
          cases p4 with
          | str _ _ => cases h
          | num _ _ => cases h
          | anonymous =>
            by_cases hs4 : s4 = "ST"
            · subst hs4
              by_cases hs3 : s3 = "Prim"
              · subst hs3
                by_cases hs2 : s2 = "Ref"
                · subst hs2
                  by_cases hs1 : s1 = "get"
                  · subst hs1
                    rcases as with ⟨_ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩⟩ <;> try (cases h)
                    cases a0 <;> try (cases h)
                    cases a1 <;> try (cases h)
                    cases a2 <;> try (cases h)
                    cases a3 <;> try (cases h)
                    rename_i r
                    cases k <;> try (cases h)
                    rename_i field k1
                    cases k1 <;> try (cases h)
                    rename_i y n incChk incPers k2 h3
                    cases n with
                    | zero => cases h
                    | succ n =>
                      cases n with
                      | succ _ => cases h
                      | zero =>
                        cases incPers
                        · cases k2 <;> try (cases h)
                          rename_i z m decChk decPers decObjs? rest h4
                          cases m with
                          | zero => cases h
                          | succ m =>
                            cases m with
                            | succ _ => cases h
                            | zero =>
                              cases decPers
                              · rcases field with ⟨ffv, fbn, fty, fval⟩
                                cases fval <;> try (cases h)
                                rename_i i x h2
                                change
                                  ((if (x == rfv && y == ffv && z == x) = true then some () else none).bind
                                    fun _ => some do
                                      eraseLetDecl ⟨rfv, rbn, rty, .fap ``ST.Prim.Ref.get #[.erased, .erased, .fvar r, .erased] h1⟩
                                      let idx ← mkLetDecl (pu := .impure) (← mkFreshBinderName `idx) ImpureType.uint32
                                        (.lit (.uint32 i.toUInt32))
                                      let field ← (LetDecl.mk ffv fbn fty (.oproj i x h2)).updateValue
                                        (.fap ``ST.Prim.Ref.getField #[.erased, .erased, .fvar r, .fvar idx.fvarId, .erased])
                                      return .let idx (.let field rest)) = some action at h
                                cases hg : (x == rfv && y == ffv && z == x)
                                · rw [hg] at h; cases h
                                rw [hg] at h; rw [ite_eq_left rfl] at h; dsimp only [Option.bind_some] at h
                                cases h
                                simp only [Bool.and_eq_true, beq_iff_eq] at hg
                                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hg
                                vcgen
                                · rename_i hstore hngen
                                  subst hngen
                                  exact RefFieldStep.mk rfl rfl
                                · rename_i hngen; rw [hngen]
                                · rename_i hstore _; exact hstore
                              · cases h
                        · cases h
                  · unfold coalesceRefField? coalesceRefField?.match_9 at h
                    conv at h => lhs; whnf
                    rw [bool_rec_apply_false (decide_eq_false hs1)] at h; cases h
                · unfold coalesceRefField? coalesceRefField?.match_9 at h
                  conv at h => lhs; whnf
                  rw [bool_rec_apply_false (decide_eq_false hs2)] at h; cases h
              · unfold coalesceRefField? coalesceRefField?.match_9 at h
                conv at h => lhs; whnf
                rw [bool_rec_apply_false (decide_eq_false hs3)] at h; cases h
            · unfold coalesceRefField? coalesceRefField?.match_9 at h
              conv at h => lhs; whnf
              rw [bool_rec_apply_false (decide_eq_false hs4)] at h; cases h

/-- Relational specification on a declaration. -/
structure DeclExchRel (g g' : NameGenerator) (d d' : Decl .impure) : Prop where
  name : d'.name = d.name
  params : d'.params = d.params
  type : d'.type = d.type
  value : match d.value, d'.value with
    | .code c, .code c' => ExchRel g g' c c'
    | .extern e, .extern e' => e' = e ∧ g' = g
    | _, _ => False

inductive DeclsExchRel : NameGenerator → NameGenerator → List (Decl .impure) → List (Decl .impure) → Prop
  | nil {g} : DeclsExchRel g g [] []
  | cons {g g₁ g₂ d d' ds ds'} :
      DeclExchRel g g₁ d d' → DeclsExchRel g₁ g₂ ds ds' →
      DeclsExchRel g g₂ (d :: ds) (d' :: ds')

/-! ## Syntactic invariants of `ExchStep` and `ExchRel` -/

mutual

theorem ExchRel.ngle : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' → NGLe g g'
  | _, _, _, _, .refl => NGLe.refl _
  | _, _, _, _, .letExch h _ => (ExchRel.ngle h).trans (NGLe.next _)
  | _, _, _, _, .letRefField h _ => (ExchRel.ngle h).trans (NGLe.next _)
  | _, _, _, _, .jp h1 h2 => (ExchRel.ngle h1).trans (ExchRel.ngle h2)
  | _, _, _, _, .cases h => AltsExchRel.ngle h
  | _, _, _, _, .let_ h | _, _, _, _, .letValues h | _, _, _, _, .inc h | _, _, _, _, .dec h
  | _, _, _, _, .del h | _, _, _, _, .oset h | _, _, _, _, .uset h | _, _, _, _, .sset h
  | _, _, _, _, .setTag h =>
    ExchRel.ngle h

theorem AltsExchRel.ngle : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → NGLe g g'
  | _, _, _, _, .nil => NGLe.refl _
  | _, _, _, _, .ctor h1 h2 | _, _, _, _, .default h1 h2 => (ExchRel.ngle h1).trans (AltsExchRel.ngle h2)

end

theorem DeclExchRel.ngle {g g' : NameGenerator} {d d' : Decl .impure} (h : DeclExchRel g g' d d') :
    NGLe g g' := by
  have hv := h.value
  cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv
  case code.code => exact hv.ngle
  case extern.extern => exact hv.2 ▸ NGLe.refl _

theorem DeclsExchRel.ngle {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') : NGLe g g' := by
  induction h with
  | nil => exact NGLe.refl _
  | cons h1 _ ih => exact h1.ngle.trans ih

theorem ExchStep.binders {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    Code.binders rhs = arr :: Code.binders lhs := by
  cases h <;> rfl

theorem ExchStep.fv {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    ∀ x, Code.fv rhs x → Code.fv lhs x := by
  cases h with
  | plain hget hput hv =>
    intro x hx
    simp only [Code.fv, LetValue.fv, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, Arg.fvar.injEq, false_or, hget, hput] at hx ⊢
    rcases hx with rfl | ⟨hne_arr, h2⟩
    · exact .inl (.inl rfl)
    · rcases h2 with (rfl | rfl) | ⟨hne_read, h3⟩
      · exact absurd rfl hne_arr
      · exact .inl (.inr rfl)
      · rcases h3 with (rfl | rfl | rfl) | ⟨hne_write, hrest⟩
        · exact absurd rfl hne_arr
        · exact .inl (.inr rfl)
        · exact .inr ⟨hne_read, .inl (.inr (.inr rfl))⟩
        · exact .inr ⟨hne_read, .inr ⟨hne_write, hrest⟩⟩
  | placeholder hget hd _ hput hv =>
    intro x hx
    simp only [Code.fv, LetValue.fv, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, Arg.fvar.injEq, false_or, hget, hd, hput] at hx ⊢
    rcases hx with rfl | ⟨hne_arr, h2⟩
    · exact .inl (.inl rfl)
    · rcases h2 with (rfl | rfl) | ⟨hne_read, h3⟩
      · exact absurd rfl hne_arr
      · exact .inl (.inr rfl)
      · rcases h3 with ⟨hne_d, h4⟩
        rcases h4 with (rfl | rfl | rfl) | ⟨hne_write, hrest⟩
        · exact absurd rfl hne_arr
        · exact .inl (.inr rfl)
        · exact .inr ⟨hne_read, ⟨hne_d, .inl (.inr (.inr rfl))⟩⟩
        · exact .inr ⟨hne_read, ⟨hne_d, .inr ⟨hne_write, hrest⟩⟩⟩

theorem ExchStep.jfv {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    ∀ x, Code.jfv rhs x → Code.jfv lhs x := by
  cases h <;> intro x hx <;> simpa [Code.jfv] using hx

theorem ExchStep.casesWF {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    Code.CasesWF lhs → Code.CasesWF rhs := by
  cases h <;> intro hwf <;> simpa [Code.CasesWF, Code.AllH, Head.CasesWF] using hwf

theorem ExchStep.impureTypesKnown {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    Code.ImpureTypesKnown lhs → Code.ImpureTypesKnown rhs := by
  cases h with
  | plain _ _ _ =>
    intro htk
    simp only [Code.ImpureTypesKnown, Code.AllH, Code.all_let, Head.lift_let,
      Head.ImpureTypesKnown, LetValue.ImpureTypesKnown] at htk ⊢
    exact ⟨⟨htk.2.1.1, trivial⟩, ⟨htk.1.1, trivial⟩, ⟨htk.2.1.1, trivial⟩, htk.2.2⟩
  | placeholder _ _ _ _ _ =>
    intro htk
    simp only [Code.ImpureTypesKnown, Code.AllH, Code.all_let, Head.lift_let,
      Head.ImpureTypesKnown, LetValue.ImpureTypesKnown] at htk ⊢
    exact ⟨⟨htk.2.2.1.1, trivial⟩, ⟨htk.1.1, trivial⟩, htk.2.1, ⟨htk.2.2.1.1, trivial⟩, htk.2.2.2⟩

theorem ExchStep.indicesInBounds {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    Code.IndicesInBounds lhs → Code.IndicesInBounds rhs := by
  cases h with
  | plain _ _ _ =>
    intro hib
    simp only [Code.IndicesInBounds, Code.AllH, Code.all_let, Head.lift_let,
      Head.IndicesInBounds] at hib ⊢
    exact ⟨trivial, trivial, trivial, hib.2.2⟩
  | placeholder _ _ _ _ _ =>
    intro hib
    simp only [Code.IndicesInBounds, Code.AllH, Code.all_let, Head.lift_let,
      Head.IndicesInBounds] at hib ⊢
    exact ⟨trivial, trivial, hib.2.1, trivial, hib.2.2.2⟩

theorem ExchStep.decsDead {arr : FVarId} {lhs rhs : Code .impure} (h : ExchStep arr lhs rhs) :
    Code.DecsDead lhs → Code.DecsDead rhs := by
  cases h <;> intro hdd <;> exact hdd

theorem RefFieldStep.binders {idx : FVarId} {lhs rhs : Code .impure} (h : RefFieldStep idx lhs rhs) :
    ∃ read tail, Code.binders lhs = read :: tail ∧ Code.binders rhs = idx :: tail := by
  cases h with
  | mk _ _ => exact ⟨_, _, rfl, rfl⟩

theorem RefFieldStep.fv {idx : FVarId} {lhs rhs : Code .impure} (h : RefFieldStep idx lhs rhs)
    (hdd : Code.DecsDead lhs) :
    ∀ x, Code.fv rhs x → Code.fv lhs x := by
  cases h with
  | mk hread hfield =>
    rename_i read field rest r i incChk decChk decObjs? bn h1 h2 h3 h4
    have hrest_dead : ¬ Code.fv rest read.fvarId := hdd.1
    intro x hx
    simp only [Code.fv, LetValue.fv, Array.mem_def, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, Arg.fvar.injEq, false_or, hread, hfield] at hx ⊢
    rcases hx with ⟨hne_idx, hx2⟩
    rcases hx2 with (rfl | rfl) | ⟨hne_field, hrest⟩
    · exact .inl rfl
    · exact absurd rfl hne_idx
    · have hne_read : x ≠ read.fvarId := fun he => hrest_dead (he ▸ hrest)
      exact .inr ⟨hne_read, .inr ⟨hne_field, .inr (.inr hrest)⟩⟩

theorem RefFieldStep.jfv {idx : FVarId} {lhs rhs : Code .impure} (h : RefFieldStep idx lhs rhs) :
    ∀ x, Code.jfv rhs x → Code.jfv lhs x := by
  cases h with
  | mk _ _ => intro x hx; simpa [Code.jfv] using hx

theorem RefFieldStep.casesWF {idx : FVarId} {lhs rhs : Code .impure} (h : RefFieldStep idx lhs rhs) :
    Code.CasesWF lhs → Code.CasesWF rhs := by
  cases h with
  | mk _ _ => intro hwf; simpa [Code.CasesWF, Code.AllH, Head.CasesWF] using hwf

theorem RefFieldStep.impureTypesKnown {idx : FVarId} {lhs rhs : Code .impure} (h : RefFieldStep idx lhs rhs) :
    Code.ImpureTypesKnown lhs → Code.ImpureTypesKnown rhs := by
  cases h with
  | mk _ _ =>
    intro htk
    simp only [Code.ImpureTypesKnown, Code.AllH, Code.all_let, Code.all_inc, Code.all_dec,
      Head.lift_let, Head.ImpureTypesKnown, LetValue.ImpureTypesKnown] at htk ⊢
    have huint32 : KnownImpureTy ImpureType.uint32 := by
      right; right; right; right; right; rfl
    exact ⟨⟨huint32, trivial⟩, ⟨htk.2.1.1, trivial⟩, htk.2.2.2.2⟩

theorem RefFieldStep.indicesInBounds {idx : FVarId} {lhs rhs : Code .impure} (h : RefFieldStep idx lhs rhs) :
    Code.IndicesInBounds lhs → Code.IndicesInBounds rhs := by
  cases h with
  | mk _ _ =>
    intro hib
    simp only [Code.IndicesInBounds, Code.AllH, Code.all_let, Code.all_inc, Code.all_dec,
      Head.lift_let, Head.IndicesInBounds] at hib ⊢
    exact ⟨trivial, trivial, hib.2.2.2.2⟩

theorem RefFieldStep.decsDead {idx : FVarId} {lhs rhs : Code .impure} (h : RefFieldStep idx lhs rhs) :
    Code.DecsDead lhs → Code.DecsDead rhs := by
  cases h with
  | mk _ _ => intro hdd; exact hdd.2

mutual

theorem ExchRel.fv_decsDead : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    Code.DecsDead c → (∀ x, Code.fv c' x → Code.fv c x) ∧ Code.DecsDead c'
  | _, _, _, _, .refl, hdd => ⟨fun _ hx => hx, hdd⟩
  | _, _, _, _, .let_ h, hdd =>
    have ih := ExchRel.fv_decsDead h hdd
    ⟨fun x hx => hx.imp id fun ⟨hne, hk⟩ => ⟨hne, ih.1 x hk⟩, ih.2⟩
  | _, _, _, _, .letValues h, hdd =>
    have ih := ExchRel.fv_decsDead h hdd
    ⟨fun x hx => hx.imp id fun ⟨hnm, hk⟩ => ⟨hnm, ih.1 x hk⟩, ih.2⟩
  | _, _, _, _, .letExch h hstep, hdd =>
    have ih := ExchRel.fv_decsDead h hdd
    ⟨fun x hx => (hstep.fv x hx).imp id fun ⟨hne, hk⟩ => ⟨hne, ih.1 x hk⟩, hstep.decsDead ih.2⟩
  | _, _, _, _, .letRefField h hstep, hdd =>
    have ih := ExchRel.fv_decsDead h hdd
    ⟨fun x hx => (hstep.fv ih.2 x hx).imp id fun ⟨hne, hk⟩ => ⟨hne, ih.1 x hk⟩, hstep.decsDead ih.2⟩
  | _, _, _, _, .jp (decl := ⟨j, bn, ps, ty, b⟩) h1 h2, hdd => by
    have ih1 := ExchRel.fv_decsDead h1 hdd.1
    have ih2 := ExchRel.fv_decsDead h2 hdd.2
    refine ⟨fun x hx => ?_, ih1.2, ih2.2⟩
    rw [Code.fv_jp] at hx ⊢
    exact hx.imp (fun ⟨hp, hb⟩ => ⟨hp, ih1.1 x hb⟩) (ih2.1 x)
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, hdd => by
    have ih := AltsExchRel.fv_decsDead h hdd
    refine ⟨fun x hx => ?_, ih.2⟩
    simp only [Cases.updateAlts, Code.fv] at hx ⊢
    exact hx.imp id (ih.1 x)
  | _, _, _, _, .inc h, hdd | _, _, _, _, .del h, hdd | _, _, _, _, .setTag h, hdd =>
    have ih := ExchRel.fv_decsDead h hdd
    ⟨fun x hx => hx.imp id (ih.1 x), ih.2⟩
  | _, _, _, _, .dec (x := y) h, hdd =>
    have ih := ExchRel.fv_decsDead h hdd.2
    ⟨fun x hx => hx.imp id (ih.1 x), fun hfv => hdd.1 (ih.1 y hfv), ih.2⟩
  | _, _, _, _, .oset h, hdd | _, _, _, _, .uset h, hdd | _, _, _, _, .sset h, hdd =>
    have ih := ExchRel.fv_decsDead h hdd
    ⟨fun x hx => hx.imp id fun h2 => h2.imp id (ih.1 x), ih.2⟩

theorem AltsExchRel.fv_decsDead : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → Alts.DecsDead as →
    (∀ x, Alts.fv as' x → Alts.fv as x) ∧ Alts.DecsDead as'
  | _, _, _, _, .nil, hdd => ⟨fun _ hx => hx, hdd⟩
  | _, _, _, _, .ctor h1 h2, hdd | _, _, _, _, .default h1 h2, hdd =>
    have ih1 := ExchRel.fv_decsDead h1 hdd.1
    have ih2 := AltsExchRel.fv_decsDead h2 hdd.2
    ⟨fun x hx => hx.imp (ih1.1 x) (ih2.1 x), ih1.2, ih2.2⟩

end

theorem ExchRel.fv {g g' : NameGenerator} {c c' : Code .impure}
    (h : ExchRel g g' c c') (hdd : Code.DecsDead c) :
    ∀ x, Code.fv c' x → Code.fv c x :=
  (h.fv_decsDead hdd).1

theorem ExchRel.decsDead {g g' : NameGenerator} {c c' : Code .impure}
    (h : ExchRel g g' c c') (hdd : Code.DecsDead c) :
    Code.DecsDead c' :=
  (h.fv_decsDead hdd).2

mutual

theorem ExchRel.jfv : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    ∀ x, Code.jfv c' x → Code.jfv c x
  | _, _, _, _, .refl, _, hx => hx
  | _, _, _, _, .letExch h hstep, x, hx => ExchRel.jfv h x (hstep.jfv x hx)
  | _, _, _, _, .letRefField h hstep, x, hx => ExchRel.jfv h x (hstep.jfv x hx)
  | _, _, _, _, .jp h1 h2, x, hx => by
    rw [Code.jfv_jp] at hx ⊢
    exact hx.imp (ExchRel.jfv h1 x) (fun ⟨hne, hk⟩ => ⟨hne, ExchRel.jfv h2 x hk⟩)
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, x, hx => by
    simp only [Cases.updateAlts, Code.jfv] at hx ⊢
    exact AltsExchRel.jfv h x hx
  | _, _, _, _, .let_ h, x, hx | _, _, _, _, .letValues h, x, hx | _, _, _, _, .inc h, x, hx
  | _, _, _, _, .dec h, x, hx | _, _, _, _, .del h, x, hx | _, _, _, _, .oset h, x, hx
  | _, _, _, _, .uset h, x, hx | _, _, _, _, .sset h, x, hx | _, _, _, _, .setTag h, x, hx =>
    ExchRel.jfv h x hx

theorem AltsExchRel.jfv : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → ∀ x, Alts.jfv as' x → Alts.jfv as x
  | _, _, _, _, .nil, _, hx => hx
  | _, _, _, _, .ctor h1 h2, x, hx | _, _, _, _, .default h1 h2, x, hx =>
    hx.imp (ExchRel.jfv h1 x) (AltsExchRel.jfv h2 x)

end

mutual

theorem ExchRel.binders_mem : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    ∀ x ∈ Code.binders c', x ∈ Code.binders c ∨ GenRange g g' x
  | _, _, _, _, .refl, _, hx => .inl hx
  | _, _, _, _, .let_ h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl List.mem_cons_self
    · exact (ExchRel.binders_mem h x hx).imp (List.mem_cons_of_mem _) id
  | _, _, _, _, .letValues h, x, hx => by
    rcases List.mem_append.1 hx with hp | hk
    · exact .inl (List.mem_append_left _ hp)
    · exact (ExchRel.binders_mem h x hk).imp (List.mem_append_right _) id
  | _, _, _, _, .letExch h hstep, x, hx => by
    rw [hstep.binders] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ((GenRange.curr _).of_le h.ngle (Nat.le_refl _))
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl List.mem_cons_self
      · exact (ExchRel.binders_mem h x hx).imp (List.mem_cons_of_mem _)
          fun hr => hr.le (NGLe.next _).2
  | _, _, _, _, .letRefField h hstep, x, hx => by
    obtain ⟨read, tail, hlhs, hrhs⟩ := hstep.binders
    rw [hrhs] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ((GenRange.curr _).of_le h.ngle (Nat.le_refl _))
    · simp only [Code.binders, List.cons.injEq] at hlhs
      rw [← hlhs.2] at hx
      exact (ExchRel.binders_mem h x hx).imp (List.mem_cons_of_mem _)
        fun hr => hr.le (NGLe.next _).2
  | _, _, _, _, .jp h1 h2, x, hx => by
    rw [Code.binders_jp] at hx ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl List.mem_cons_self
    · rcases List.mem_append.1 hx with hleft | hk
      · rcases List.mem_append.1 hleft with hp | hb
        · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp)))
        · exact (ExchRel.binders_mem h1 x hb).imp
            (fun hb' => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hb')))
            (fun hr => hr.le h2.ngle.2)
      · exact (ExchRel.binders_mem h2 x hk).imp
          (fun hk' => List.mem_cons_of_mem _ (List.mem_append_right _ hk'))
          (fun hr => hr.of_le h1.ngle (Nat.le_refl _))
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, x, hx => by
    simp only [Cases.updateAlts, Code.binders] at hx ⊢
    exact AltsExchRel.binders_mem h x hx
  | _, _, _, _, .inc h, x, hx | _, _, _, _, .dec h, x, hx | _, _, _, _, .del h, x, hx
  | _, _, _, _, .oset h, x, hx | _, _, _, _, .uset h, x, hx | _, _, _, _, .sset h, x, hx
  | _, _, _, _, .setTag h, x, hx =>
    ExchRel.binders_mem h x hx

theorem AltsExchRel.binders_mem : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → ∀ x ∈ Alts.binders as', x ∈ Alts.binders as ∨ GenRange g g' x
  | _, _, _, _, .nil, _, hx => .inl hx
  | _, _, _, _, .ctor h1 h2, x, hx | _, _, _, _, .default h1 h2, x, hx => by
    rcases List.mem_append.1 hx with h1x | h2x
    · exact (ExchRel.binders_mem h1 x h1x).imp
        (List.mem_append_left _) (fun hr => hr.le h2.ngle.2)
    · exact (AltsExchRel.binders_mem h2 x h2x).imp
        (List.mem_append_right _) (fun hr => hr.of_le h1.ngle (Nat.le_refl _))

end

mutual

theorem ExchRel.binders_nodup : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    (Code.binders c).Nodup → NGFresh g (Code.binders c) → (Code.binders c').Nodup
  | _, _, _, _, .refl, hnd, _ => hnd
  | _, _, _, _, .let_ h, hnd, hng => by
    simp only [Code.binders, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, ExchRel.binders_nodup h hnd.2 (hng.sub fun _ => List.mem_cons_of_mem _)⟩
    rcases ExchRel.binders_mem h _ hm with hk | hr
    · exact hnd.1 hk
    · exact hng.not_gen List.mem_cons_self hr
  | _, _, _, _, .letValues h, hnd, hng => by
    simp only [Code.binders, List.nodup_append] at hnd ⊢
    refine ⟨hnd.1, ExchRel.binders_nodup h hnd.2.1 (hng.sub fun _ => List.mem_append_right _),
      fun x hx y hy he => ?_⟩
    subst he
    rcases ExchRel.binders_mem h x hy with hk | hr
    · exact hnd.2.2 x hx x hk rfl
    · exact hng.not_gen (List.mem_append_left _ hx) hr
  | _, _, _, _, .letExch h hstep, hnd, hng => by
    rw [hstep.binders]
    simp only [Code.binders, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, fun hm => ?_,
      ExchRel.binders_nodup h hnd.2 (hng.sub fun _ => List.mem_cons_of_mem _)⟩
    · rcases List.mem_cons.1 hm with he | hk'
      · exact hng.not_genRange h.ngle List.mem_cons_self (he ▸ GenRange.curr _)
      · rcases ExchRel.binders_mem h _ hk' with hk | hr
        · exact hng.not_genRange h.ngle (List.mem_cons_of_mem _ hk) (GenRange.curr _)
        · exact hr.disj (Nat.le_refl _) (GenRange.curr _)
    · rcases ExchRel.binders_mem h _ hm with hk | hr
      · exact hnd.1 hk
      · exact hng.not_gen List.mem_cons_self hr
  | _, _, _, _, .letRefField h hstep, hnd, hng => by
    obtain ⟨read, tail, hlhs, hrhs⟩ := hstep.binders
    rw [hrhs]
    simp only [Code.binders, List.cons.injEq] at hlhs
    rw [← hlhs.2]
    simp only [Code.binders, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => ?_, ExchRel.binders_nodup h hnd.2 (hng.sub fun _ => List.mem_cons_of_mem _)⟩
    rcases ExchRel.binders_mem h _ hm with hk | hr
    · exact hng.not_genRange h.ngle (List.mem_cons_of_mem _ hk) (GenRange.curr _)
    · exact hr.disj (Nat.le_refl _) (GenRange.curr _)
  | _, _, _, _, .jp h1 h2, hnd, hng => by
    rw [Code.binders_jp] at hnd hng ⊢
    rw [List.nodup_cons, List.nodup_append, List.nodup_append] at hnd ⊢
    have hng_b : NGFresh _ (Code.binders _) :=
      hng.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx))
    have hng_k : NGFresh _ (Code.binders _) :=
      (hng.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)).mono h1.ngle
    refine ⟨fun hm => ?_, ⟨hnd.2.1.1, ExchRel.binders_nodup h1 hnd.2.1.2.1 hng_b, fun x hx y hy he => ?_⟩,
      ExchRel.binders_nodup h2 hnd.2.2.1 hng_k, fun x hx y hy he => ?_⟩
    · rcases List.mem_append.1 hm with hleft | hk'
      · rcases List.mem_append.1 hleft with hp | hb'
        · exact hnd.1 (List.mem_append_left _ (List.mem_append_left _ hp))
        · rcases ExchRel.binders_mem h1 _ hb' with hb | hr1
          · exact hnd.1 (List.mem_append_left _ (List.mem_append_right _ hb))
          · exact hng.not_gen List.mem_cons_self hr1
      · rcases ExchRel.binders_mem h2 _ hk' with hk | hr2
        · exact hnd.1 (List.mem_append_right _ hk)
        · exact hng.not_genRange h1.ngle List.mem_cons_self hr2
    · subst he
      rcases ExchRel.binders_mem h1 x hy with hb | hr
      · exact hnd.2.1.2.2 x hx x hb rfl
      · exact hng.not_gen (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) hr
    · subst he
      rcases ExchRel.binders_mem h2 x hy with hk | hr2
      · rcases List.mem_append.1 hx with hp | hb'
        · exact hnd.2.2.2 x (List.mem_append_left _ hp) x hk rfl
        · rcases ExchRel.binders_mem h1 x hb' with hb | hr1
          · exact hnd.2.2.2 x (List.mem_append_right _ hb) x hk rfl
          · exact hng.not_gen (List.mem_cons_of_mem _ (List.mem_append_right _ hk)) hr1
      · rcases List.mem_append.1 hx with hp | hb'
        · exact hng.not_genRange h1.ngle (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp))) hr2
        · rcases ExchRel.binders_mem h1 x hb' with hb | hr1
          · exact hng.not_genRange h1.ngle (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hb))) hr2
          · exact hr1.disj (Nat.le_refl _) hr2
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, hnd, hng => by
    simp only [Cases.updateAlts, Code.binders] at hnd hng ⊢
    exact AltsExchRel.binders_nodup h hnd hng
  | _, _, _, _, .inc h, hnd, hng | _, _, _, _, .dec h, hnd, hng | _, _, _, _, .del h, hnd, hng
  | _, _, _, _, .oset h, hnd, hng | _, _, _, _, .uset h, hnd, hng | _, _, _, _, .sset h, hnd, hng
  | _, _, _, _, .setTag h, hnd, hng => by
    simpa [Code.binders] using ExchRel.binders_nodup h hnd hng

theorem AltsExchRel.binders_nodup : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → (Alts.binders as).Nodup → NGFresh g (Alts.binders as) →
    (Alts.binders as').Nodup
  | _, _, _, _, .nil, hnd, _ => hnd
  | _, _, _, _, .ctor h1 h2, hnd, hng | _, _, _, _, .default h1 h2, hnd, hng => by
    simp only [Alts.binders, List.nodup_append] at hnd ⊢
    have hng1 : NGFresh _ (Code.binders _) := hng.sub fun _ => List.mem_append_left _
    have hng2 : NGFresh _ (Alts.binders _) := (hng.sub fun _ => List.mem_append_right _).mono h1.ngle
    refine ⟨ExchRel.binders_nodup h1 hnd.1 hng1, AltsExchRel.binders_nodup h2 hnd.2.1 hng2,
      fun x hx y hy he => ?_⟩
    subst he
    rcases ExchRel.binders_mem h1 x hx with hk | hr1
    · rcases AltsExchRel.binders_mem h2 x hy with has | hr2
      · exact hnd.2.2 x hk x has rfl
      · exact hng.not_genRange h1.ngle (List.mem_append_left _ hk) hr2
    · rcases AltsExchRel.binders_mem h2 x hy with has | hr2
      · exact hng.not_gen (List.mem_append_right _ has) hr1
      · exact hr1.disj (Nat.le_refl _) hr2

end

theorem AltsExchRel.map_info : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → as'.map Alt.info? = as.map Alt.info?
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .ctor _ h2 => by simp [Alt.info?, AltsExchRel.map_info h2]
  | _, _, _, _, .default _ h2 => by simp [Alt.info?, AltsExchRel.map_info h2]

mutual

theorem ExchRel.casesWF : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    Code.CasesWF c → Code.CasesWF c'
  | _, _, _, _, .refl, hwf => hwf
  | _, _, _, _, .letExch h hstep, hwf => hstep.casesWF ⟨trivial, ExchRel.casesWF h hwf.2⟩
  | _, _, _, _, .letRefField h hstep, hwf => hstep.casesWF ⟨trivial, ExchRel.casesWF h hwf.2⟩
  | _, _, _, _, .jp h1 h2, hwf =>
    have hwf := (Code.all_jp _ _).1 hwf
    (Code.all_jp _ _).2 ⟨hwf.1, ExchRel.casesWF h1 hwf.2.1, ExchRel.casesWF h2 hwf.2.2⟩
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, hwf => by
    simp only [Code.CasesWF, Code.AllH, Code.all_cases_mk, Head.lift_cases, Head.CasesWF,
      Cases.updateAlts] at hwf ⊢
    exact ⟨by simpa [AltsExchRel.map_info h, Cases.alts] using hwf.1, AltsExchRel.casesWF h hwf.2⟩
  | _, _, _, _, .let_ h, hwf | _, _, _, _, .letValues h, hwf | _, _, _, _, .inc h, hwf
  | _, _, _, _, .dec h, hwf | _, _, _, _, .del h, hwf | _, _, _, _, .oset h, hwf
  | _, _, _, _, .uset h, hwf | _, _, _, _, .sset h, hwf | _, _, _, _, .setTag h, hwf =>
    ⟨hwf.1, ExchRel.casesWF h hwf.2⟩

theorem AltsExchRel.casesWF : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → Alts.CasesWF as → Alts.CasesWF as'
  | _, _, _, _, .nil, hwf => hwf
  | _, _, _, _, .ctor h1 h2, hwf | _, _, _, _, .default h1 h2, hwf =>
    ⟨ExchRel.casesWF h1 hwf.1, AltsExchRel.casesWF h2 hwf.2⟩

end

mutual

theorem ExchRel.impureTypesKnown : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    Code.ImpureTypesKnown c → Code.ImpureTypesKnown c'
  | _, _, _, _, .refl, htk => htk
  | _, _, _, _, .letExch h hstep, htk => hstep.impureTypesKnown ⟨htk.1, ExchRel.impureTypesKnown h htk.2⟩
  | _, _, _, _, .letRefField h hstep, htk => hstep.impureTypesKnown ⟨htk.1, ExchRel.impureTypesKnown h htk.2⟩
  | _, _, _, _, .jp h1 h2, htk =>
    have htk := (Code.all_jp _ _).1 htk
    (Code.all_jp _ _).2 ⟨htk.1, ExchRel.impureTypesKnown h1 htk.2.1, ExchRel.impureTypesKnown h2 htk.2.2⟩
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, htk => by
    dsimp [Code.ImpureTypesKnown, Code.AllH, Code.All, Head.lift, Head.ImpureTypesKnown,
      Cases.updateAlts] at htk ⊢
    exact ⟨htk.1, AltsExchRel.impureTypesKnown h htk.2⟩
  | _, _, _, _, .let_ h, htk | _, _, _, _, .letValues h, htk | _, _, _, _, .inc h, htk
  | _, _, _, _, .dec h, htk | _, _, _, _, .del h, htk | _, _, _, _, .oset h, htk
  | _, _, _, _, .uset h, htk | _, _, _, _, .sset h, htk | _, _, _, _, .setTag h, htk =>
    ⟨htk.1, ExchRel.impureTypesKnown h htk.2⟩

theorem AltsExchRel.impureTypesKnown : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → Alts.ImpureTypesKnown as → Alts.ImpureTypesKnown as'
  | _, _, _, _, .nil, htk => htk
  | _, _, _, _, .ctor h1 h2, htk | _, _, _, _, .default h1 h2, htk =>
    ⟨ExchRel.impureTypesKnown h1 htk.1, AltsExchRel.impureTypesKnown h2 htk.2⟩

end

mutual

theorem ExchRel.indicesInBounds : ∀ {g g' : NameGenerator} {c c' : Code .impure}, ExchRel g g' c c' →
    Code.IndicesInBounds c → Code.IndicesInBounds c'
  | _, _, _, _, .refl, hib => hib
  | _, _, _, _, .letExch h hstep, hib => hstep.indicesInBounds ⟨hib.1, ExchRel.indicesInBounds h hib.2⟩
  | _, _, _, _, .letRefField h hstep, hib => hstep.indicesInBounds ⟨hib.1, ExchRel.indicesInBounds h hib.2⟩
  | _, _, _, _, .jp h1 h2, hib =>
    have hib := (Code.all_jp _ _).1 hib
    (Code.all_jp _ _).2 ⟨hib.1, ExchRel.indicesInBounds h1 hib.2.1, ExchRel.indicesInBounds h2 hib.2.2⟩
  | _, _, _, _, .cases (c := ⟨tn, rt, d, ⟨alts⟩⟩) (alts' := ⟨alts'_l⟩) h, hib => by
    dsimp [Code.IndicesInBounds, Code.AllH, Code.All, Head.lift, Head.IndicesInBounds,
      Cases.updateAlts] at hib ⊢
    exact ⟨hib.1, AltsExchRel.indicesInBounds h hib.2⟩
  | _, _, _, _, .let_ h, hib | _, _, _, _, .letValues h, hib | _, _, _, _, .inc h, hib
  | _, _, _, _, .dec h, hib | _, _, _, _, .del h, hib | _, _, _, _, .oset h, hib
  | _, _, _, _, .uset h, hib | _, _, _, _, .sset h, hib | _, _, _, _, .setTag h, hib =>
    ⟨hib.1, ExchRel.indicesInBounds h hib.2⟩

theorem AltsExchRel.indicesInBounds : ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
    AltsExchRel g g' as as' → Alts.IndicesInBounds as → Alts.IndicesInBounds as'
  | _, _, _, _, .nil, hib => hib
  | _, _, _, _, .ctor h1 h2, hib | _, _, _, _, .default h1 h2, hib =>
    ⟨ExchRel.indicesInBounds h1 hib.1, AltsExchRel.indicesInBounds h2 hib.2⟩

end

/-! ## `NGFreshAll` and hygiene propagation -/

/-- `g` does not generate any bound or free (value or join-point) variable of `c`. -/
def Code.NGFreshAll (g : NameGenerator) (c : Code .impure) : Prop :=
  NGFresh g (Code.binders c) ∧ ∀ x, Code.fv c x ∨ Code.jfv c x → ¬ GenFrom g x

theorem Code.NGFreshAll.mono {g g' : NameGenerator} {c : Code .impure}
    (h : Code.NGFreshAll g c) (hle : NGLe g g') : Code.NGFreshAll g' c :=
  ⟨h.1.mono hle, fun x hx hg => h.2 x hx (hg.mono hle)⟩

theorem Code.NGFreshAll.of_decl {g : NameGenerator} {d : Decl .impure} {c : Code .impure}
    (hwf : Decl.WF d) (hng : NGenFresh g d) (hv : d.value = .code c) :
    Code.NGFreshAll g c := by
  have hcl := hwf.closed
  simp only [Decl.Closed, hv] at hcl
  refine ⟨NGFresh.sub hng fun x hx => ?_, fun x hx ⟨i, hi, he⟩ => ?_⟩
  · simp [Decl.vars, hv, hx]
  · rcases hx with hfv | hjfv
    · exact hng x (by simp [Decl.vars, hv, hcl.1 x hfv]) i hi he
    · exact hcl.2 x hjfv

theorem Code.NGFreshAll.let_cont {g : NameGenerator} {decl : LetDecl .impure} {k : Code .impure}
    (h : Code.NGFreshAll g (.let decl k)) : Code.NGFreshAll g k := by
  refine ⟨h.1.sub fun _ => List.mem_cons_of_mem _, fun x hx => ?_⟩
  by_cases he : x = decl.fvarId
  · subst he; exact h.1.not_genFrom List.mem_cons_self
  · rcases hx with hfv | hjfv
    · exact h.2 x (.inl (.inr ⟨he, hfv⟩))
    · exact h.2 x (.inr hjfv)

theorem Code.NGFreshAll.letValues_cont {g : NameGenerator} {rs : Array (Param .impure)}
    {f : Name} {as : Array (Arg .impure)} {k : Code .impure} {hh}
    (h : Code.NGFreshAll g (.letValues rs f as k hh)) : Code.NGFreshAll g k := by
  refine ⟨h.1.sub fun _ => List.mem_append_right _, fun x hx => ?_⟩
  by_cases hp : x ∈ rs.toList.map (·.fvarId)
  · exact h.1.not_genFrom (List.mem_append_left _ hp)
  · rcases hx with hfv | hjfv
    · exact h.2 x (.inl (.inr ⟨hp, hfv⟩))
    · exact h.2 x (.inr hjfv)

theorem Code.NGFreshAll.jp_value {g : NameGenerator} {decl : FunDecl .impure} {k : Code .impure}
    (h : Code.NGFreshAll g (.jp decl k)) : Code.NGFreshAll g decl.value := by
  have h1 := h.1
  rw [Code.binders_jp] at h1
  refine ⟨h1.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx)),
    fun x hx => ?_⟩
  by_cases hp : x ∈ decl.params.toList.map (·.fvarId)
  · exact h1.not_genFrom (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hp)))
  · rcases hx with hfv | hjfv
    · exact h.2 x (.inl ((Code.fv_jp _ _ _).2 (.inl ⟨hp, hfv⟩)))
    · exact h.2 x (.inr ((Code.jfv_jp _ _ _).2 (.inl hjfv)))

theorem Code.NGFreshAll.jp_cont {g : NameGenerator} {decl : FunDecl .impure} {k : Code .impure}
    (h : Code.NGFreshAll g (.jp decl k)) : Code.NGFreshAll g k := by
  have h1 := h.1
  rw [Code.binders_jp] at h1
  refine ⟨h1.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx), fun x hx => ?_⟩
  by_cases he : x = decl.fvarId
  · subst he; exact h1.not_genFrom List.mem_cons_self
  · rcases hx with hfv | hjfv
    · exact h.2 x (.inl ((Code.fv_jp _ _ _).2 (.inr hfv)))
    · exact h.2 x (.inr ((Code.jfv_jp _ _ _).2 (.inr ⟨he, hjfv⟩)))

theorem Code.NGFreshAll.alt {g : NameGenerator} {cs : Cases .impure} {a : Alt .impure}
    (h : Code.NGFreshAll g (.cases cs)) (ha : a ∈ cs.alts) : Code.NGFreshAll g a.getCode :=
  ⟨h.1.sub fun _ hx => (Code.binders_sublist_of_mem ha).subset hx, fun x hx =>
    h.2 x (hx.imp (fun hfv => (Code.fv_cases _ _).2 (.inr ⟨a, ha, hfv⟩))
                  (fun hjfv => (Code.jfv_cases _ _).2 ⟨a, ha, hjfv⟩))⟩

theorem Code.NGFreshAll.cont {g : NameGenerator} {c k : Code .impure}
    (h : Code.NGFreshAll g c) (hb : Code.binders k = Code.binders c)
    (hfv : ∀ x, Code.fv k x → Code.fv c x) (hjfv : ∀ x, Code.jfv k x → Code.jfv c x) :
    Code.NGFreshAll g k :=
  ⟨hb ▸ h.1, fun x hx => h.2 x (hx.imp (hfv x) (hjfv x))⟩

theorem ExchRel.hygienic {g g' : NameGenerator} {c c' : Code .impure}
    (h : ExchRel g g' c c') (hhyg : Code.Hygienic c) (hng : Code.NGFreshAll g c)
    (hdd : Code.DecsDead c) :
    Code.Hygienic c' := by
  refine ⟨h.binders_nodup hhyg.1 hng.1, fun x hx hm => ?_⟩
  have hxc : Code.fv c x ∨ Code.jfv c x := hx.imp (h.fv hdd x) (h.jfv x)
  rcases h.binders_mem x hm with hb | hr
  · exact hhyg.2 x hxc hb
  · exact hng.2 x hxc hr.genFrom

/-! ## Declaration-level syntactic invariants -/

theorem DeclExchRel.wf {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (hwf : Decl.WF d) (hng : NGenFresh g d)
    (hdd : Decl.DecsDead d) : Decl.WF d' := by
  have hu := hwf.uniqueBinders
  have hcl := hwf.closed
  have hcw := hwf.casesWF
  have hv := hr.value
  cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv
  case code.code c c' =>
    simp only [Decl.DecsDead, h1] at hdd
    have hng_b : NGFresh g (Code.binders c) := NGFresh.sub hng fun _ hx => by simp [Decl.vars, h1, hx]
    have hng_p : NGFresh g (Decl.paramIds d) := NGFresh.sub hng fun _ hx => by simp [Decl.vars, h1, hx]
    simp only [Decl.UniqueBinders, h1, List.nodup_append] at hu
    simp only [Decl.Closed, h1] at hcl
    refine ⟨?_, ?_, ?_⟩
    · simp only [Decl.UniqueBinders, h2, Decl.paramIds, hr.params, List.nodup_append]
      refine ⟨hu.1, hv.binders_nodup hu.2.1 hng_b, fun x hx y hy he => ?_⟩
      subst he
      rcases hv.binders_mem x hy with hb | hrg
      · exact hu.2.2 x hx x hb rfl
      · exact hng_p.not_gen hx hrg
    · simp only [Decl.Closed, h2, Decl.paramIds, hr.params]
      exact ⟨fun x hx => hcl.1 x (hv.fv hdd x hx), fun x hx => hcl.2 x (hv.jfv x hx)⟩
    · simp only [Decl.CasesWF, Decl.AllH, Decl.All, h1, h2] at hcw ⊢
      exact hv.casesWF hcw
  case extern.extern =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [Decl.UniqueBinders, h1, h2, Decl.paramIds, hr.params] using hu
    · simp [Decl.Closed, h2]
    · simp [Decl.CasesWF, Decl.AllH, Decl.All, h2]

theorem DeclExchRel.impureTypesKnown {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (htk : Decl.ImpureTypesKnown d) : Decl.ImpureTypesKnown d' := by
  refine ⟨hr.type ▸ htk.1, hr.params ▸ htk.2.1, ?_⟩
  have hv := hr.value
  have h3 := htk.2.2
  cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv
  case code.code c c' =>
    simp only [Decl.All, h1, h2] at h3 ⊢
    exact hv.impureTypesKnown h3
  case extern.extern => simp [Decl.All, h2]

theorem DeclExchRel.indicesInBounds {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (hib : Decl.IndicesInBounds d) : Decl.IndicesInBounds d' := by
  have hv := hr.value
  cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv
  case code.code c c' =>
    simp only [Decl.IndicesInBounds, Decl.AllH, Decl.All, h1, h2] at hib ⊢
    exact hv.indicesInBounds hib
  case extern.extern => simp [Decl.IndicesInBounds, Decl.AllH, Decl.All, h2]

theorem DeclExchRel.decsDead {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (hdd : Decl.DecsDead d) : Decl.DecsDead d' := by
  have hv := hr.value
  cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv
  case code.code c c' =>
    simp only [Decl.DecsDead, h1, h2] at hdd ⊢
    exact hv.decsDead hdd
  case extern.extern => simp [Decl.DecsDead, h2]

theorem DeclExchRel.ngenFresh {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (hng : NGenFresh g d) : NGenFresh g' d' := by
  have hv := hr.value
  intro x hx i hi he
  simp only [Decl.vars, Decl.paramIds, hr.params] at hx
  rcases List.mem_append.1 hx with hp | hb
  · exact (NGenFresh.mono hng hr.ngle) x (by simp [Decl.vars, Decl.paramIds, hp]) i hi he
  · cases h1 : d.value <;> cases h2 : d'.value <;> simp only [h1, h2] at hv hb
    case code.code =>
      rcases hv.binders_mem x hb with hbc | hrg
      · exact (NGenFresh.mono hng hr.ngle) x (by simp [Decl.vars, h1, hbc]) i hi he
      · exact hrg.vfresh i hi he
    case extern.extern => simp at hb

theorem DeclsExchRel.sigs {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') :
    ds'.map (fun x => (x.name, x.params, x.type)) = ds.map (fun x => (x.name, x.params, x.type)) := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp [hr.name, hr.params, hr.type, ih]

theorem DeclsExchRel.names {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') :
    ds'.map (·.name) = ds.map (·.name) := by
  have := congrArg (List.map Prod.fst) h.sigs
  simpa [List.map_map, Function.comp_def] using this

theorem DeclsExchRel.mem_right {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') {d' : Decl .impure} (hd' : d' ∈ ds') :
    ∃ g₁ g₂ d, d ∈ ds ∧ NGLe g g₁ ∧ NGLe g₂ g' ∧ DeclExchRel g₁ g₂ d d' := by
  induction h with
  | nil => simp at hd'
  | cons hr hrest ih =>
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact ⟨_, _, _, List.mem_cons_self, NGLe.refl _, hrest.ngle, hr⟩
    · obtain ⟨g₁, g₂, d, hd, hle1, hle2, hrel⟩ := ih hd'
      exact ⟨g₁, g₂, d, List.mem_cons_of_mem _ hd, hr.ngle.trans hle1, hle2, hrel⟩

theorem DeclsExchRel.mem_left {g g' : NameGenerator} {ds ds' : List (Decl .impure)}
    (h : DeclsExchRel g g' ds ds') {d : Decl .impure} (hd : d ∈ ds) :
    ∃ d' ∈ ds', d'.name = d.name := by
  induction h with
  | nil => simp at hd
  | cons hr _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, List.mem_cons_self, hr.name⟩
    · obtain ⟨d', hd', hn⟩ := ih hd
      exact ⟨d', List.mem_cons_of_mem _ hd', hn⟩

/-! ## Heap algebra for array exchange -/

namespace HeapAlg

open Heap

@[simp]
theorem state_set_same (σ : Heap.State) (a : Addr) (o : Obj) :
    (σ.set a o).heap a = some o := by
  simp [Heap.State.set]

@[simp]
theorem state_set_ne (σ : Heap.State) {a b : Addr} (o : Obj) (h : b ≠ a) :
    (σ.set a o).heap b = σ.heap b := by
  simp [Heap.State.set, h]

theorem state_set_overwrite (σ : Heap.State) (a : Addr) (o₁ o₂ : Obj) :
    (σ.set a o₁).set a o₂ = σ.set a o₂ := by
  cases σ; simp only [Heap.State.set, Heap.State.mk.injEq, and_true]
  funext c; by_cases h : c = a <;> simp [h]

theorem state_set_comm (σ : Heap.State) {a b : Addr} (h : a ≠ b) (o₁ o₂ : Obj) :
    (σ.set a o₁).set b o₂ = (σ.set b o₂).set a o₁ := by
  cases σ; simp only [Heap.State.set, Heap.State.mk.injEq, and_true]
  funext c; by_cases h1 : c = a <;> by_cases h2 : c = b <;> simp_all

theorem state_set_id {σ : Heap.State} {a : Addr} {o : Obj} (h : σ.heap a = some o) :
    σ.set a o = σ := by
  cases σ; simp only [Heap.State.set, Heap.State.mk.injEq, and_true]
  funext c; by_cases hc : c = a <;> simp_all

theorem incAll?_persistent {σ σ' : Heap.State} {a : Addr} {d : ObjData} {vs : List Val}
    (ha : σ.heap a = some ⟨0, d⟩) (h : σ.incAll? vs = some σ') :
    σ'.heap a = some ⟨0, d⟩ := by
  induction vs generalizing σ with
  | nil => simp [State.incAll?] at h; exact h ▸ ha
  | cons v vs ih =>
    cases v with
    | box _ => exact ih ha h
    | scalar _ => simp [State.incAll?] at h
    | ptr b =>
      simp only [State.incAll?] at h
      cases hb : σ.heap b with
      | none => simp [hb] at h
      | some o =>
        rcases o with ⟨rc, db⟩
        cases rc with
        | zero => simp only [hb] at h; exact ih ha h
        | succ r =>
          simp only [hb] at h
          have hne : a ≠ b := by rintro rfl; rw [ha] at hb; cases hb
          exact ih (by simp [hne, ha]) h

theorem incAll?_pos {σ σ' : Heap.State} {a : Addr} {rc : Nat} {d : ObjData} {vs : List Val}
    (ha : σ.heap a = some ⟨rc + 1, d⟩) (h : σ.incAll? vs = some σ') :
    σ'.heap a = some ⟨rc + 1 + vs.countP (·.isPtrTo a), d⟩ := by
  induction vs generalizing σ rc with
  | nil => simp [State.incAll?] at h; exact h ▸ ha
  | cons v vs ih =>
    cases v with
    | box _ =>
      simpa [Val.isPtrTo, List.countP_cons] using ih ha h
    | scalar _ => simp [State.incAll?] at h
    | ptr b =>
      simp only [State.incAll?] at h
      cases hb : σ.heap b with
      | none => simp [hb] at h
      | some o =>
        rcases o with ⟨rcb, db⟩
        cases rcb with
        | zero =>
          simp only [hb] at h
          have hne : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb
          simpa [Val.isPtrTo, List.countP_cons, beq_eq_false_iff_ne.2 hne] using ih ha h
        | succ r =>
          simp only [hb] at h
          by_cases hba : b = a
          · subst hba
            rw [ha] at hb; cases hb
            have hstep := ih (σ := σ.set b ⟨rc + 2, d⟩) (rc := rc + 1) (by simp) h
            have hpt : (Val.ptr b).isPtrTo b = true := by simp [Val.isPtrTo]
            simp only [List.countP_cons, hpt, ↓reduceIte]
            rw [hstep]; congr 2; omega
          · have hstep := ih (σ := σ.set b ⟨r + 2, db⟩) (rc := rc) (by simp [Ne.symm hba, ha]) h
            simpa [Val.isPtrTo, List.countP_cons, beq_eq_false_iff_ne.2 hba] using hstep

theorem incAll?_set_rc {σ σ₂ : Heap.State} {b : Addr} {rcb : Nat} {db : ObjData} {vs : List Val}
    (hb : σ.heap b = some ⟨rcb + 1, db⟩)
    (h : (σ.set b ⟨rcb + 2, db⟩).incAll? vs = some σ₂) :
    ∃ σ₂',
      σ.incAll? vs = some σ₂' ∧
      σ₂'.heap b = some ⟨rcb + 1 + vs.countP (·.isPtrTo b), db⟩ ∧
      σ₂ = σ₂'.set b ⟨rcb + 2 + vs.countP (·.isPtrTo b), db⟩ := by
  induction vs generalizing σ rcb with
  | nil =>
    simp [State.incAll?] at h
    exact ⟨σ, rfl, hb, h.symm⟩
  | cons v vs ih =>
    cases v with
    | box _ =>
      simpa [State.incAll?, Val.isPtrTo, List.countP_cons] using ih hb h
    | scalar _ => simp [State.incAll?] at h
    | ptr c =>
      by_cases hcb : c = b
      · subst hcb
        simp only [State.incAll?, state_set_same, hb] at h ⊢
        rw [state_set_overwrite] at h
        have hstep := ih (σ := σ.set c ⟨rcb + 2, db⟩) (rcb := rcb + 1) (by simp)
          (by simpa [state_set_overwrite] using h)
        obtain ⟨σ₂', h1, h2, h3⟩ := hstep
        have hpt : (Val.ptr c).isPtrTo c = true := by simp [Val.isPtrTo]
        refine ⟨σ₂', h1, ?_, ?_⟩
        · simp only [List.countP_cons, hpt, ↓reduceIte]; rw [h2]; congr 2; omega
        · simp only [List.countP_cons, hpt, ↓reduceIte]; rw [h3]; congr 2; omega
      · simp only [State.incAll?, state_set_ne _ _ hcb] at h ⊢
        cases hc : σ.heap c with
        | none => simp [hc] at h
        | some o =>
          rcases o with ⟨rcc, dc⟩
          cases rcc with
          | zero =>
            simp only [hc] at h ⊢
            simpa [Val.isPtrTo, List.countP_cons, beq_eq_false_iff_ne.2 hcb] using ih hb h
          | succ r =>
            simp only [hc] at h ⊢
            rw [state_set_comm σ (Ne.symm hcb)] at h
            have hstep := ih (σ := σ.set c ⟨r + 2, dc⟩) (rcb := rcb) (by simp [Ne.symm hcb, hb]) h
            simpa [Val.isPtrTo, List.countP_cons, beq_eq_false_iff_ne.2 hcb] using hstep

mutual

theorem decRef_persistent : ∀ {σ σ' : Heap.State} {a b : Addr} {db : ObjData},
    DecRef σ a σ' → σ.heap b = some ⟨0, db⟩ → σ'.heap b = some ⟨0, db⟩
  | _, _, _, _, _, .persistent _, hb => hb
  | _, _, a, b, _, .shared ha, hb => by
    have hne : b ≠ a := by rintro rfl; rw [hb] at ha; cases ha
    simp [hne, hb]
  | _, _, a, b, _, .free ha hall, hb => by
    have hne : b ≠ a := by rintro rfl; rw [hb] at ha; cases ha
    exact decAll_persistent hall (by simp [Heap.State.free, hne, hb])

theorem decAll_persistent : ∀ {σ σ' : Heap.State} {vs : List Val} {b : Addr} {db : ObjData},
    DecAll σ vs σ' → σ.heap b = some ⟨0, db⟩ → σ'.heap b = some ⟨0, db⟩
  | _, _, _, _, _, .nil, hb => hb
  | _, _, _, _, _, .box hall, hb => decAll_persistent hall hb
  | _, _, _, _, _, .ptr href hall, hb => decAll_persistent hall (decRef_persistent href hb)

end

theorem countP_pos_of_getElem? {ys : List Val} {idx : Nat} {b : Addr}
    (h : ys[idx]? = some (.ptr b)) : 0 < ys.countP (·.isPtrTo b) := by
  have hmem : Val.ptr b ∈ ys := List.mem_of_getElem? h
  exact List.countP_pos_iff.2 ⟨.ptr b, hmem, by simp [Val.isPtrTo]⟩

theorem decAll_singleton_box {σ σ' : Heap.State} {n : Nat} (h : DecAll σ [.box n] σ') :
    σ' = σ := by
  cases h with
  | box h => cases h; rfl

theorem decAll_singleton_ptr {σ σ' : Heap.State} {b : Addr} (h : DecAll σ [.ptr b] σ') :
    DecRef σ b σ' := by
  cases h with
  | ptr hr hnil => cases hnil; exact hr

private theorem inc?_isObj {σ σ₁ : Heap.State} {v : Heap.Val}
    (h : σ.inc? v 1 true false = some σ₁) : v.isObj = true := by
  cases v <;> simp [Heap.State.inc?, Heap.Val.isObj] at h ⊢

private theorem decRef_set_fresh_non1
    {σ σ₂ : Heap.State} {a a' rc : Nat} {ys : List Heap.Val} {σ₃ : Heap.State}
    (hheap : σ.heap a = some ⟨rc, .arr ys⟩) (hrc : rc ≠ 1)
    (hinc : σ.incAll? ys = some σ₂) (ha' : σ₂.heap a' = none)
    (hdec : DecRef (σ₂.set a' ⟨1, .arr ys⟩) a σ₃) :
    σ₃.heap a' = some ⟨1, .arr ys⟩ := by
  rcases rc with _ | _ | rc'
  · have ha₂ : σ₂.heap a = some ⟨0, .arr ys⟩ := incAll?_persistent hheap hinc
    have hne : a' ≠ a := by rintro rfl; rw [ha₂] at ha'; cases ha'
    have ha₂' : (σ₂.set a' ⟨1, .arr ys⟩).heap a = some ⟨0, .arr ys⟩ := by
      rw [state_set_ne _ _ (Ne.symm hne), ha₂]
    rw [DecRef.det hdec (DecRef.persistent ha₂')]; simp
  · exact absurd rfl hrc
  · have ha₂ : σ₂.heap a = some ⟨(rc' + 1) + 1 + ys.countP (·.isPtrTo a), .arr ys⟩ :=
      incAll?_pos hheap hinc
    have hne : a' ≠ a := by rintro rfl; rw [ha₂] at ha'; cases ha'
    have ha₂' : (σ₂.set a' ⟨1, .arr ys⟩).heap a =
        some ⟨(rc' + ys.countP (·.isPtrTo a)) + 2, .arr ys⟩ := by
      rw [state_set_ne _ _ (Ne.symm hne), ha₂]; congr 2; omega
    rw [DecRef.det hdec (DecRef.shared ha₂'), state_set_ne _ _ hne]; simp

/--
Core heap commutation lemma for `coalesceArrayExchange?`:
`getInternal/uget` (`inc old 1`) followed by `Array.set/uset` (`EnsureExclusiveArray`, overwrite, `DecAll [old]`)
produces the exact same final heap and array pointer as
`EnsureExclusiveArray` followed by `getInternalBorrowed/ugetBorrowed` and `SetExclusiveNoDec`.
-/
theorem arrayExchange_heap_comm
    {σ σ₁ : Heap.State} {a rc idx : Nat} {ys : List Heap.Val} {old v : Heap.Val}
    {K : Addr → Heap.State → Prop}
    (hheap : σ.heap a = some ⟨rc, .arr ys⟩)
    (hnoloop : rc = 1 → Heap.Val.ptr a ∉ ys)
    (hget : ys[idx]? = some old)
    (hold_obj : old.isObj = true)
    (hinc : σ.inc? old 1 true false = some σ₁)
    (hexcl : Heap.EnsureExclusiveArray a σ₁ fun a' ys' σ₂ =>
      Option.Holds do
        let old' ← ys'[idx]?
        ∃ σ₄, DecAll (σ₂.set a' ⟨1, .arr (ys'.set idx v)⟩) [old'] σ₄ ∧ K a' σ₄) :
    Heap.EnsureExclusiveArray a σ fun a' _ σ₂ =>
      σ₂.heap a' = some ⟨1, .arr ys⟩ ∧ K a' (σ₂.set a' ⟨1, .arr (ys.set idx v)⟩) := by
  cases old with
  | scalar _ => simp [Val.isObj] at hold_obj
  | box n =>
    simp only [State.inc?, ↓reduceIte, Option.some.injEq] at hinc
    subst hinc
    simp only [Heap.EnsureExclusiveArray, hheap, Option.Holds_bind, Option.some.injEq,
      exists_eq_left'] at hexcl ⊢
    by_cases hrc : rc = 1
    · simp only [hrc, ↓reduceIte, hget, Option.some.injEq, exists_eq_left',
        Option.Holds_some] at hexcl ⊢
      obtain ⟨hn, σ₄, hdec, hK⟩ := hexcl
      obtain rfl := decAll_singleton_box hdec
      exact ⟨hn, trivial, hK⟩
    · simp only [hrc, ↓reduceIte, Option.Holds_bind] at hexcl ⊢
      obtain ⟨σ₂, hincAll, hex, hcont⟩ := hexcl
      refine ⟨σ₂, hincAll, hex, fun a' ha' => ?_⟩
      have hcont' := hcont a' ha'
      simp only [Option.Holds_some, hget, Option.some.injEq,
        exists_eq_left'] at hcont' ⊢
      obtain ⟨σ₃, hdecA, σ₄, hdecOld, hK⟩ := hcont'
      obtain rfl := decAll_singleton_box hdecOld
      exact ⟨σ₃, hdecA, decRef_set_fresh_non1 hheap hrc hincAll ha' hdecA, hK⟩
  | ptr b =>
    simp only [State.inc?] at hinc
    cases hb : σ.heap b with
    | none => simp [hb] at hinc
    | some ob =>
      rcases ob with ⟨rcb, db⟩
      cases rcb with
      | zero =>
        simp only [hb, Option.some.injEq] at hinc
        subst hinc
        simp only [Heap.EnsureExclusiveArray, hheap, Option.Holds_bind, Option.some.injEq,
          exists_eq_left'] at hexcl ⊢
        by_cases hrc : rc = 1
        · simp only [hrc, ↓reduceIte, hget, Option.some.injEq, exists_eq_left',
            Option.Holds_some] at hexcl ⊢
          obtain ⟨hn, σ₄, hdec, hK⟩ := hexcl
          have hba : b ≠ a := by rintro rfl; rw [hheap] at hb; cases hb; omega
          have hdec_ref := decAll_singleton_ptr hdec
          have hpers : DecRef (σ.set a ⟨1, .arr (ys.set idx v)⟩) b (σ.set a ⟨1, .arr (ys.set idx v)⟩) :=
            DecRef.persistent (d := db) (by simp [hba, hb])
          obtain rfl := DecRef.det hdec_ref hpers
          exact ⟨hn, trivial, hK⟩
        · simp only [hrc, ↓reduceIte, Option.Holds_bind] at hexcl ⊢
          obtain ⟨σ₂, hincAll, hex, hcont⟩ := hexcl
          have hb₂ : σ₂.heap b = some ⟨0, db⟩ := incAll?_persistent hb hincAll
          refine ⟨σ₂, hincAll, hex, fun a' ha' => ?_⟩
          have hcont' := hcont a' ha'
          simp only [Option.Holds_some, hget, Option.some.injEq,
            exists_eq_left'] at hcont' ⊢
          obtain ⟨σ₃, hdecA, σ₄, hdecOld, hK⟩ := hcont'
          have hba' : b ≠ a' := by rintro rfl; rw [ha'] at hb₂; cases hb₂
          have hb₂' : (σ₂.set a' ⟨1, .arr ys⟩).heap b = some ⟨0, db⟩ := by
            rw [state_set_ne _ _ hba', hb₂]
          have hb₃ : σ₃.heap b = some ⟨0, db⟩ := decRef_persistent hdecA hb₂'
          have hdec_ref := decAll_singleton_ptr hdecOld
          have hpers : DecRef (σ₃.set a' ⟨1, .arr (ys.set idx v)⟩) b
              (σ₃.set a' ⟨1, .arr (ys.set idx v)⟩) :=
            DecRef.persistent (d := db) (by simp [hba', hb₃])
          obtain rfl := DecRef.det hdec_ref hpers
          exact ⟨σ₃, hdecA, decRef_set_fresh_non1 hheap hrc hincAll ha' hdecA, hK⟩
      | succ r =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hinc
        subst hinc
        by_cases hba : b = a
        · subst hba
          rw [hheap] at hb; cases hb
          have hrc_ne1 : r + 1 ≠ 1 := fun h1 => hnoloop h1 (List.mem_of_getElem? hget)
          have hr_pos : 0 < r := by omega
          have hheap_a₁ : (σ.set b ⟨r + 2, .arr ys⟩).heap b = some ⟨r + 2, .arr ys⟩ := by simp
          have hrc1_ne1 : r + 2 ≠ 1 := by omega
          simp only [Heap.EnsureExclusiveArray, hheap_a₁, hrc1_ne1, ↓reduceIte, Option.Holds_bind,
            Option.some.injEq, exists_eq_left', Option.Holds_some] at hexcl
          obtain ⟨σ₂, hincAll, ⟨a₀, ha₀⟩, hcont⟩ := hexcl
          obtain ⟨σ₂', hincAll', hσ₂'b, hσ₂eq⟩ := incAll?_set_rc hheap hincAll
          let k := ys.countP (·.isPtrTo b)
          have hk_pos : 0 < k := countP_pos_of_getElem? hget
          have ha₀_ne_b : a₀ ≠ b := by rintro rfl; rw [hσ₂eq, state_set_same] at ha₀; cases ha₀
          have ha₀' : σ₂'.heap a₀ = none := by rwa [hσ₂eq, state_set_ne _ _ ha₀_ne_b] at ha₀
          simp only [Heap.EnsureExclusiveArray, hheap, hrc_ne1, ↓reduceIte, Option.Holds_bind,
            Option.some.injEq, exists_eq_left', Option.Holds_some]
          refine ⟨σ₂', hincAll', ⟨a₀, ha₀'⟩, fun a' ha' => ?_⟩
          have ha'_ne_b : a' ≠ b := by rintro rfl; rw [hσ₂'b] at ha'; cases ha'
          have ha'_none : σ₂.heap a' = none := by rw [hσ₂eq, state_set_ne _ _ ha'_ne_b, ha']
          have hcont' := hcont a' ha'_none
          simp only [Option.Holds_some, hget, Option.some.injEq,
            exists_eq_left'] at hcont' ⊢
          obtain ⟨σ₃, hdecB, σ₄, hdecOld, hK⟩ := hcont'
          have hb₂ : (σ₂.set a' ⟨1, .arr ys⟩).heap b = some ⟨(r + k) + 2, .arr ys⟩ := by
            rw [state_set_ne _ _ (Ne.symm ha'_ne_b), hσ₂eq, state_set_same]; congr 2; omega
          have hdecB_exp : DecRef (σ₂.set a' ⟨1, .arr ys⟩) b
              ((σ₂.set a' ⟨1, .arr ys⟩).set b ⟨r + 1 + k, .arr ys⟩) := by
            simpa [show r + k + 1 = r + 1 + k by omega] using DecRef.shared hb₂
          have hσ₃_eq : σ₃ = σ₂'.set a' ⟨1, .arr ys⟩ := by
            rw [DecRef.det hdecB hdecB_exp, hσ₂eq, state_set_comm σ₂' (Ne.symm ha'_ne_b),
              state_set_overwrite, state_set_comm σ₂' ha'_ne_b, state_set_id hσ₂'b]
          rw [hσ₃_eq, state_set_overwrite] at hdecOld
          have hdec_ref := decAll_singleton_ptr hdecOld
          have hb_set : (σ₂'.set a' ⟨1, .arr (ys.set idx v)⟩).heap b =
              some ⟨(r + k - 1) + 2, .arr ys⟩ := by
            rw [state_set_ne _ _ (Ne.symm ha'_ne_b), hσ₂'b]; congr 2; omega
          have hdec_exp : DecRef (σ₂'.set a' ⟨1, .arr (ys.set idx v)⟩) b
              ((σ₂'.set a' ⟨1, .arr (ys.set idx v)⟩).set b ⟨r + k, .arr ys⟩) := by
            simpa [show r + k - 1 + 1 = r + k by omega] using DecRef.shared hb_set
          have hσ₄ : σ₄ = (σ₂'.set a' ⟨1, .arr (ys.set idx v)⟩).set b ⟨r + k, .arr ys⟩ :=
            DecRef.det hdec_ref hdec_exp
          have hb₂' : (σ₂'.set a' ⟨1, .arr ys⟩).heap b = some ⟨(r + k - 1) + 2, .arr ys⟩ := by
            rw [state_set_ne _ _ (Ne.symm ha'_ne_b), hσ₂'b]; congr 2; omega
          have hdecB' : DecRef (σ₂'.set a' ⟨1, .arr ys⟩) b
              ((σ₂'.set a' ⟨1, .arr ys⟩).set b ⟨r + k, .arr ys⟩) := by
            simpa [show r + k - 1 + 1 = r + k by omega] using DecRef.shared hb₂'
          refine ⟨(σ₂'.set a' ⟨1, .arr ys⟩).set b ⟨r + k, .arr ys⟩, hdecB',
            by rw [state_set_ne _ _ ha'_ne_b]; simp, ?_⟩
          have hfin : ((σ₂'.set a' ⟨1, .arr ys⟩).set b ⟨r + k, .arr ys⟩).set a'
              ⟨1, .arr (ys.set idx v)⟩ = σ₄ := by
            rw [hσ₄, state_set_comm (σ₂'.set a' ⟨1, .arr ys⟩) (Ne.symm ha'_ne_b),
              state_set_overwrite]
          exact hfin ▸ hK
        · have hheap_a₁ : (σ.set b ⟨r + 2, db⟩).heap a = some ⟨rc, .arr ys⟩ := by
            rw [state_set_ne _ _ (Ne.symm hba), hheap]
          simp only [Heap.EnsureExclusiveArray, hheap_a₁, Option.Holds_bind, Option.some.injEq,
            exists_eq_left'] at hexcl
          simp only [Heap.EnsureExclusiveArray, hheap, Option.Holds_bind, Option.some.injEq,
            exists_eq_left']
          by_cases hrc : rc = 1
          · simp only [hrc, ↓reduceIte, hget, Option.some.injEq, exists_eq_left',
              Option.Holds_some] at hexcl ⊢
            obtain ⟨hn, σ₄, hdec, hK⟩ := hexcl
            have hdec_ref := decAll_singleton_ptr hdec
            have hset_b : ((σ.set b ⟨r + 2, db⟩).set a ⟨1, .arr (ys.set idx v)⟩).heap b =
                some ⟨r + 2, db⟩ := by
              rw [state_set_ne _ _ hba, state_set_same]
            have hdec_exp : DecRef ((σ.set b ⟨r + 2, db⟩).set a ⟨1, .arr (ys.set idx v)⟩) b
                (((σ.set b ⟨r + 2, db⟩).set a ⟨1, .arr (ys.set idx v)⟩).set b ⟨r + 1, db⟩) :=
              DecRef.shared hset_b
            have hσ₄ : σ₄ = σ.set a ⟨1, .arr (ys.set idx v)⟩ := by
              rw [DecRef.det hdec_ref hdec_exp, state_set_comm σ hba, state_set_overwrite,
                state_set_comm σ (Ne.symm hba), state_set_id hb]
            exact ⟨hn, trivial, hσ₄ ▸ hK⟩
          · simp only [hrc, ↓reduceIte, Option.Holds_bind] at hexcl ⊢
            obtain ⟨σ₂, hincAll, ⟨a₀, ha₀⟩, hcont⟩ := hexcl
            obtain ⟨σ₂', hincAll', hσ₂'b, hσ₂eq⟩ := incAll?_set_rc hb hincAll
            let k := ys.countP (·.isPtrTo b)
            have hk_pos : 0 < k := countP_pos_of_getElem? hget
            have ha₀_ne_b : a₀ ≠ b := by rintro rfl; rw [hσ₂eq, state_set_same] at ha₀; cases ha₀
            have ha₀' : σ₂'.heap a₀ = none := by rwa [hσ₂eq, state_set_ne _ _ ha₀_ne_b] at ha₀
            refine ⟨σ₂', hincAll', ⟨a₀, ha₀'⟩, fun a' ha' => ?_⟩
            have ha'_ne_b : a' ≠ b := by rintro rfl; rw [hσ₂'b] at ha'; cases ha'
            have ha'_none : σ₂.heap a' = none := by rw [hσ₂eq, state_set_ne _ _ ha'_ne_b, ha']
            have hcont' := hcont a' ha'_none
            simp only [Option.Holds_some, hget, Option.some.injEq,
              exists_eq_left'] at hcont' ⊢
            obtain ⟨σ₃, hdecA, σ₄, hdecOld, hK⟩ := hcont'
            have hdec3 : ∃ σ₃', DecRef (σ₂'.set a' ⟨1, .arr ys⟩) a σ₃' ∧
                σ₃'.heap b = some ⟨r + 1 + k, db⟩ ∧ σ₃ = σ₃'.set b ⟨r + 2 + k, db⟩ := by
              rcases rc with _ | _ | rc'
              · have ha₂' : σ₂'.heap a = some ⟨0, .arr ys⟩ := incAll?_persistent hheap hincAll'
                have ha'_ne_a : a' ≠ a := by rintro rfl; rw [ha₂'] at ha'; cases ha'
                have ha₂'_s : (σ₂'.set a' ⟨1, .arr ys⟩).heap a = some ⟨0, .arr ys⟩ := by
                  rw [state_set_ne _ _ (Ne.symm ha'_ne_a), ha₂']
                have ha₂_s : (σ₂.set a' ⟨1, .arr ys⟩).heap a = some ⟨0, .arr ys⟩ := by
                  rw [state_set_ne _ _ (Ne.symm ha'_ne_a), hσ₂eq, state_set_ne _ _ (Ne.symm hba), ha₂']
                obtain rfl := DecRef.det hdecA (DecRef.persistent ha₂_s)
                exact ⟨σ₂'.set a' ⟨1, .arr ys⟩, DecRef.persistent ha₂'_s,
                  by rw [state_set_ne _ _ (Ne.symm ha'_ne_b), hσ₂'b],
                  by rw [hσ₂eq, state_set_comm σ₂' ha'_ne_b]⟩
              · exact absurd rfl hrc
              · have ha₂' : σ₂'.heap a = some ⟨(rc' + 1) + 1 + ys.countP (·.isPtrTo a), .arr ys⟩ :=
                  incAll?_pos hheap hincAll'
                have ha'_ne_a : a' ≠ a := by rintro rfl; rw [ha₂'] at ha'; cases ha'
                let ka := ys.countP (·.isPtrTo a)
                have ha₂'_s : (σ₂'.set a' ⟨1, .arr ys⟩).heap a = some ⟨(rc' + ka) + 2, .arr ys⟩ := by
                  rw [state_set_ne _ _ (Ne.symm ha'_ne_a), ha₂']; congr 2; omega
                have ha₂_s : (σ₂.set a' ⟨1, .arr ys⟩).heap a = some ⟨(rc' + ka) + 2, .arr ys⟩ := by
                  rw [state_set_ne _ _ (Ne.symm ha'_ne_a), hσ₂eq, state_set_ne _ _ (Ne.symm hba), ha₂']
                  congr 2; omega
                obtain rfl := DecRef.det hdecA (DecRef.shared ha₂_s)
                refine ⟨(σ₂'.set a' ⟨1, .arr ys⟩).set a ⟨rc' + ka + 1, .arr ys⟩,
                  DecRef.shared ha₂'_s, ?_, ?_⟩
                · rw [state_set_ne _ _ hba, state_set_ne _ _ (Ne.symm ha'_ne_b), hσ₂'b]
                · rw [hσ₂eq, state_set_comm σ₂' (Ne.symm ha'_ne_b),
                    state_set_comm (σ₂'.set a' ⟨1, .arr ys⟩) hba]
            obtain ⟨σ₃', hdecA', hσ₃'b, hσ₃eq⟩ := hdec3
            have hdec_ref := decAll_singleton_ptr hdecOld
            have hset_b : (σ₃.set a' ⟨1, .arr (ys.set idx v)⟩).heap b =
                some ⟨(r + k) + 2, db⟩ := by
              rw [state_set_ne _ _ (Ne.symm ha'_ne_b), hσ₃eq, state_set_same]; congr 2; omega
            have hdec_exp : DecRef (σ₃.set a' ⟨1, .arr (ys.set idx v)⟩) b
                ((σ₃.set a' ⟨1, .arr (ys.set idx v)⟩).set b ⟨r + 1 + k, db⟩) := by
              simpa [show r + k + 1 = r + 1 + k by omega] using DecRef.shared hset_b
            have hσ₄ : σ₄ = σ₃'.set a' ⟨1, .arr (ys.set idx v)⟩ := by
              rw [DecRef.det hdec_ref hdec_exp, hσ₃eq,
                state_set_comm σ₃' (Ne.symm ha'_ne_b),
                state_set_overwrite, state_set_comm σ₃' ha'_ne_b, state_set_id hσ₃'b]
            exact ⟨σ₃', hdecA', decRef_set_fresh_non1 hheap hrc hincAll' ha' hdecA', hσ₄ ▸ hK⟩

end HeapAlg

/-! ## Builtin contract lookup and ABI helpers -/

namespace BuiltinHelp

open Heap

theorem withBuiltins_getInternal (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.getInternal = arrayGetNatHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_getInternalBorrowed (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.getInternalBorrowed = arrayGetNatBorrowedHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_uget (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.uget = arrayUgetHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_ugetBorrowed (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.ugetBorrowed = arrayUgetBorrowedHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_set (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.set = arraySetNatHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_uset (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.uset = arrayUsetHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_ensureExclusive (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.ensureExclusive = arrayEnsureExclusiveHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_setExclusiveNoDec (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.setExclusiveNoDec = arraySetExclusiveNoDecHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_usetExclusiveNoDec (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``Array.usetExclusiveNoDec = arrayUsetExclusiveNoDecHeap := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_refGet (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``ST.Prim.Ref.get = Δ₀ ``ST.Prim.Ref.get := by
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem withBuiltins_refGetField (Δ₀ : Heap.Env) :
    Heap.Env.withBuiltins Δ₀ ``ST.Prim.Ref.getField = stRefGetFieldHeap Δ₀ := by
  have : (``ST.Prim.Ref.getField : Name) = `ST.Prim.Ref.getField := rfl
  rw [this]
  simp [Heap.Env.withBuiltins, builtins, Builtin.heapSpec?]

theorem hasTys_2 {ps : List (Param .impure)} {b1 b2 : Bool} {t1 t2 : Expr} {v1 v2 : Val}
    (hm : ps.map (fun p => (p.borrow, p.type)) = [(b1, t1), (b2, t2)])
    (h1 : v1.HasTy t1) (h2 : v2.HasTy t2) : Val.HasTys ps [v1, v2] := by
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hm
  exact ⟨hm.1.2 ▸ h1, hm.2.2 ▸ h2, trivial⟩

theorem hasTys_4 {ps : List (Param .impure)} {b1 b2 b3 b4 : Bool} {t1 t2 t3 t4 : Expr}
    {v1 v2 v3 v4 : Val}
    (hm : ps.map (fun p => (p.borrow, p.type)) = [(b1, t1), (b2, t2), (b3, t3), (b4, t4)])
    (h1 : v1.HasTy t1) (h2 : v2.HasTy t2) (h3 : v3.HasTy t3) (h4 : v4.HasTy t4) :
    Val.HasTys ps [v1, v2, v3, v4] := by
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩ <;> simp at hm
  exact ⟨hm.1.2 ▸ h1, hm.2.1.2 ▸ h2, hm.2.2.1.2 ▸ h3, hm.2.2.2.2 ▸ h4, trivial⟩

theorem hasTys_5 {ps : List (Param .impure)} {b1 b2 b3 b4 b5 : Bool} {t1 t2 t3 t4 t5 : Expr}
    {v1 v2 v3 v4 v5 : Val}
    (hm : ps.map (fun p => (p.borrow, p.type)) = [(b1, t1), (b2, t2), (b3, t3), (b4, t4), (b5, t5)])
    (h1 : v1.HasTy t1) (h2 : v2.HasTy t2) (h3 : v3.HasTy t3) (h4 : v4.HasTy t4) (h5 : v5.HasTy t5) :
    Val.HasTys ps [v1, v2, v3, v4, v5] := by
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩ <;> simp at hm
  exact ⟨hm.1.2 ▸ h1, hm.2.1.2 ▸ h2, hm.2.2.1.2 ▸ h3, hm.2.2.2.1.2 ▸ h4, hm.2.2.2.2.2 ▸ h5, trivial⟩

theorem hasTys_5_arg3 {ps : List (Param .impure)} {b1 b2 b3 b4 b5 : Bool} {t1 t2 t3 t4 t5 : Expr}
    {v1 v2 v3 v4 v5 : Val}
    (hm : ps.map (fun p => (p.borrow, p.type)) = [(b1, t1), (b2, t2), (b3, t3), (b4, t4), (b5, t5)])
    (h : Val.HasTys ps [v1, v2, v3, v4, v5]) : v4.HasTy t4 := by
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩ <;> simp at hm
  exact hm.2.2.2.1.2 ▸ h.2.2.2.1

theorem sig_ensureExclusive {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.ensureExclusive]? = some sig ∧
      sig.type = ImpureType.object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.object)] :=
  hS builtins[5] (by simp) ``Array.ensureExclusive (by simp [builtins, Builtin.names])

theorem sig_getInternal {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.getInternal]? = some sig ∧ sig.type = ImpureType.tobject := by
  obtain ⟨sig, hs, ht, -⟩ :=
    hS builtins[0] (by simp) ``Array.getInternal (by simp [builtins, Builtin.names])
  exact ⟨sig, hs, ht⟩

theorem sig_getInternalBorrowed {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.getInternalBorrowed]? = some sig ∧
      sig.type = ImpureType.tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (true, ImpureType.object),
         (true, ImpureType.tobject), (false, ImpureType.erased)] :=
  hS builtins[0] (by simp) ``Array.getInternalBorrowed (by simp [builtins, Builtin.names])

theorem sig_uget {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.uget]? = some sig ∧ sig.type = ImpureType.tobject := by
  obtain ⟨sig, hs, ht, -⟩ :=
    hS builtins[2] (by simp) ``Array.uget (by simp [builtins, Builtin.names])
  exact ⟨sig, hs, ht⟩

theorem sig_ugetBorrowed {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.ugetBorrowed]? = some sig ∧
      sig.type = ImpureType.tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (true, ImpureType.object),
         (false, ImpureType.usize), (false, ImpureType.erased)] :=
  hS builtins[2] (by simp) ``Array.ugetBorrowed (by simp [builtins, Builtin.names])

theorem sig_set {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.set]? = some sig ∧ sig.type = ImpureType.object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.object),
         (true, ImpureType.tobject), (false, ImpureType.tobject),
         (false, ImpureType.erased)] :=
  hS builtins[3] (by simp) ``Array.set (by simp [builtins, Builtin.names])

theorem sig_uset {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.uset]? = some sig ∧ sig.type = ImpureType.object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.object),
         (false, ImpureType.usize), (false, ImpureType.tobject),
         (false, ImpureType.erased)] :=
  hS builtins[4] (by simp) ``Array.uset (by simp [builtins, Builtin.names])

theorem sig_setExclusiveNoDec {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.setExclusiveNoDec]? = some sig ∧
      sig.type = ImpureType.object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.object),
         (true, ImpureType.tobject), (false, ImpureType.tobject),
         (false, ImpureType.erased)] :=
  hS builtins[6] (by simp) ``Array.setExclusiveNoDec (by simp [builtins, Builtin.names])

theorem sig_usetExclusiveNoDec {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``Array.usetExclusiveNoDec]? = some sig ∧
      sig.type = ImpureType.object ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.object),
         (false, ImpureType.usize), (false, ImpureType.tobject),
         (false, ImpureType.erased)] :=
  hS builtins[7] (by simp) ``Array.usetExclusiveNoDec (by simp [builtins, Builtin.names])

theorem sig_refGet {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``ST.Prim.Ref.get]? = some sig ∧
      sig.type = ImpureType.tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.erased),
         (true, ImpureType.tobject), (false, ImpureType.void)] :=
  hS builtins[8] (by simp) ``ST.Prim.Ref.get (by simp [builtins, Builtin.names])

theorem sig_refGetField {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap) :
    ∃ sig, sigsMap[``ST.Prim.Ref.getField]? = some sig ∧
      sig.type = ImpureType.tobject ∧
      sig.params.toList.map (fun p => (p.borrow, p.type)) =
        [(false, ImpureType.erased), (false, ImpureType.erased),
         (true, ImpureType.tobject), (false, ImpureType.uint32),
         (false, ImpureType.void)] :=
  hS builtins[9] (by simp) `ST.Prim.Ref.getField (by simp [builtins, Builtin.names])

theorem val_hasTy_erased : Heap.Val.HasTy ImpureType.erased .erased := rfl

theorem val_hasTy_void : Heap.Val.HasTy ImpureType.void .erased := rfl

theorem val_hasTy_object (a : Addr) : Heap.Val.HasTy ImpureType.object (.ptr a) := ⟨a, rfl⟩

theorem val_hasTy_tobject {v : Val} (h : v.isObj = true) : Heap.Val.HasTy ImpureType.tobject v := h

theorem val_hasTy_usize (u : USizeVal) : Heap.Val.HasTy ImpureType.usize (.scalar ⟨.usize, u⟩) := by
  have : ScalarTy.ofExpr? ImpureType.usize = some .usize := rfl
  exact Heap.Val.hasTy_scalar this

theorem val_hasTy_uint32 (u : BitVec 32) :
    Heap.Val.HasTy ImpureType.uint32 (.scalar ⟨.uint32, u⟩) := by
  have : ScalarTy.ofExpr? ImpureType.uint32 = some .uint32 := rfl
  exact Heap.Val.hasTy_scalar this

theorem evalArgs_4 (ρ : Heap.ValEnv) (a b : FVarId) :
    ρ.evalArgs #[.erased, .fvar a, .fvar b, .erased] =
      match ρ a, ρ b with
      | some va, some vb => some [.erased, va, vb, .erased]
      | _, _ => none := by
  simp only [Heap.ValEnv.evalArgs, Heap.ValEnv.evalArg, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases ρ a <;> cases ρ b <;> rfl

theorem evalArgs_5 (ρ : Heap.ValEnv) (a b c : FVarId) :
    ρ.evalArgs #[.erased, .fvar a, .fvar b, .fvar c, .erased] =
      match ρ a, ρ b, ρ c with
      | some va, some vb, some vc => some [.erased, va, vb, vc, .erased]
      | _, _, _ => none := by
  simp only [Heap.ValEnv.evalArgs, Heap.ValEnv.evalArg, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases ρ a <;> cases ρ b <;> cases ρ c <;> rfl

theorem evalArgs_2 (ρ : Heap.ValEnv) (a : FVarId) :
    ρ.evalArgs #[.erased, .fvar a] =
      match ρ a with
      | some va => some [.erased, va]
      | none => none := by
  simp only [Heap.ValEnv.evalArgs, Heap.ValEnv.evalArg, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases ρ a <;> rfl

theorem evalArgs_4_ref (ρ : Heap.ValEnv) (r : FVarId) :
    ρ.evalArgs #[.erased, .erased, .fvar r, .erased] =
      match ρ r with
      | some vr => some [.erased, .erased, vr, .erased]
      | none => none := by
  simp only [Heap.ValEnv.evalArgs, Heap.ValEnv.evalArg, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases ρ r <;> rfl

theorem evalArgs_5_ref (ρ : Heap.ValEnv) (r idx : FVarId) :
    ρ.evalArgs #[.erased, .erased, .fvar r, .fvar idx, .erased] =
      match ρ r, ρ idx with
      | some vr, some vi => some [.erased, .erased, vr, vi, .erased]
      | _, _ => none := by
  simp only [Heap.ValEnv.evalArgs, Heap.ValEnv.evalArg, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  cases ρ r <;> cases ρ idx <;> rfl

theorem mem_builtinNames_getInternal : ``Array.getInternal ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_getInternalBorrowed : ``Array.getInternalBorrowed ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_uget : ``Array.uget ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_ugetBorrowed : ``Array.ugetBorrowed ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_set : ``Array.set ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_uset : ``Array.uset ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_ensureExclusive : ``Array.ensureExclusive ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_setExclusiveNoDec : ``Array.setExclusiveNoDec ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_usetExclusiveNoDec : ``Array.usetExclusiveNoDec ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_refGet : ``ST.Prim.Ref.get ∈ builtinNames := by
  simp [builtinNames, builtins, Builtin.names]
theorem mem_builtinNames_refGetField : ``ST.Prim.Ref.getField ∈ builtinNames := by
  have : (``ST.Prim.Ref.getField : Name) = `ST.Prim.Ref.getField := rfl
  rw [this]
  simp [builtinNames, builtins, Builtin.names]

theorem sigs_resultLayout_none_of_hmap
    {S : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    (hmap : ∀ f ∈ builtinNames, S f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {f : Name} (hf : f ∈ builtinNames) :
    S.resultLayout f = none := by
  simp only [Sigs.resultLayout, hmap f hf]
  cases sigsMap[f]? <;> rfl

theorem sigs_eq_some_of_hmap
    {S : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    (hmap : ∀ f ∈ builtinNames, S f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {f : Name} (hf : f ∈ builtinNames) {sig : Signature .impure} (hs : sigsMap[f]? = some sig) :
    S f = some ⟨sig, none⟩ := by
  simp [hmap f hf, hs]

end BuiltinHelp

/-! ## Heap-level refinement of `ExchStep`, `RefFieldStep`, and `ExchRel` -/

/-- Postcondition monotonicity of a Heap-level function contract. -/
def HeapSpecMono (spec : Heap.Spec) : Prop :=
  ∀ args t σ (P Q : Heap.Post), (∀ t' rv σ', P t' rv σ' → Q t' rv σ') →
    spec args t σ P → spec args t σ Q

open BuiltinHelp HeapAlg in
/-- Common Heap-level refinement helper for both `plain` and `placeholder` `ExchStep`s. -/
private theorem exch_core_heapWp
    {S : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap)
    (hmap : ∀ f ∈ builtinNames, S f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {Δ₀ : Heap.Env} {rl? : Option ResultLayout}
    {J : Heap.JEnv} {ρ : Heap.ValEnv} {t : Impure.Trace} {Q : Heap.Post}
    {arr : FVarId} {read write : LetDecl .impure} {placeholder? : Option (LetDecl .impure)}
    {rest : Code .impure} {natIndex : Bool} {xs i v : FVarId} {bn : Name} {σ : Heap.State}
    (hget : read.value = .fap (if natIndex then ``Array.getInternal else ``Array.uget)
      #[.erased, .fvar xs, .fvar i, .erased])
    (hph : ∀ d, placeholder? = some d → ∃ info : CtorInfo, d.value = .ctor info #[] ∧ info.isScalar = true)
    (hput : write.value = .fap (if natIndex then ``Array.set else ``Array.uset)
      #[.erased, .fvar xs, .fvar i, .fvar v, .erased])
    (hxs_read : xs ≠ read.fvarId) (hi_read : i ≠ read.fvarId)
    (hph_ne : ∀ d, placeholder? = some d → xs ≠ d.fvarId ∧ i ≠ d.fvarId ∧ arr ≠ d.fvarId)
    (harr_i : arr ≠ i) (harr_v : arr ≠ v) (harr_read : arr ≠ read.fvarId) (harr_write : arr ≠ write.fvarId)
    (harr_rest : ¬ Code.fv rest arr)
    (hwp : Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q
      (.let read (match placeholder? with | some d => .let d (.let write rest) | none => .let write rest)) σ) :
    Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q
      (.let ⟨arr, bn, write.type, .fap ``Array.ensureExclusive #[.erased, .fvar xs]⟩
        (.let { read with value := (.fap (exchGetB natIndex) #[.erased, .fvar arr, .fvar i, .erased]) }
          (match placeholder? with
           | some d =>
             .let d (.let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) } rest)
           | none =>
             .let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) } rest))) σ := by
  let Δ : Heap.Env := Heap.Env.withBuiltins Δ₀
  have hrl_get : S.resultLayout (if natIndex then ``Array.getInternal else ``Array.uget) = none := by
    cases natIndex <;> exact sigs_resultLayout_none_of_hmap hmap (by first | exact mem_builtinNames_getInternal | exact mem_builtinNames_uget)
  have hrl_put : S.resultLayout (if natIndex then ``Array.set else ``Array.uset) = none := by
    cases natIndex <;> exact sigs_resultLayout_none_of_hmap hmap (by first | exact mem_builtinNames_set | exact mem_builtinNames_uset)
  have hrl_excl : S.resultLayout ``Array.ensureExclusive = none :=
    sigs_resultLayout_none_of_hmap hmap mem_builtinNames_ensureExclusive
  have hrl_getB : S.resultLayout (exchGetB natIndex) = none := by
    cases natIndex <;> exact sigs_resultLayout_none_of_hmap hmap (by first | exact mem_builtinNames_getInternalBorrowed | exact mem_builtinNames_ugetBorrowed)
  have hrl_putND : S.resultLayout (exchPutNoDec natIndex) = none := by
    cases natIndex <;> exact sigs_resultLayout_none_of_hmap hmap (by first | exact mem_builtinNames_setExclusiveNoDec | exact mem_builtinNames_usetExclusiveNoDec)
  rw [Heap.Code.Wp.let_iff] at hwp
  simp only [hget, Heap.LetValue.wp, evalArgs_4, Option.Holds_bind] at hwp
  cases hρxs : ρ xs with
  | none => simp [hρxs] at hwp
  | some xsv =>
    cases hρi : ρ i with
    | none => simp [hρxs, hρi] at hwp
    | some iv =>
      simp only [hρxs, hρi, Option.some.injEq, exists_eq_left', Option.Holds_some] at hwp
      obtain ⟨_, Pget, hPget, hKget⟩ := hwp
      let body : Code .impure := match placeholder? with | some d => .let d (.let write rest) | none => .let write rest
      have hget_ext :
          ∃ a rc ys idx old σ₁,
            xsv = .ptr a ∧
            (if natIndex then iv = .box idx else ∃ u : USizeVal, iv = .scalar ⟨.usize, u⟩ ∧ idx = u.toNat) ∧
            σ.heap a = some ⟨rc, .arr ys⟩ ∧
            (rc = 1 → Heap.Val.ptr a ∉ ys) ∧
            ys[idx]? = some old ∧
            old.isObj = true ∧
            σ.inc? old 1 true false = some σ₁ ∧
            Pget [] (.single old) σ₁ ∧
            old.HasTy read.type ∧
            Heap.Code.Wp S Δ rl? J (ρ.set read.fvarId old) t Q body σ₁ := by
        cases natIndex
        · rw [ite_eq_right Bool.false_ne_true] at hPget
          rw [withBuiltins_uget] at hPget
          cases xsv with
          | ptr a =>
            cases iv with
            | scalar sv =>
              rcases sv with ⟨st, u⟩
              cases st <;> try exact hPget.elim
              simp only [arrayUgetHeap, Option.Holds_bind] at hPget
              obtain ⟨⟨rc, data⟩, hha, hPget⟩ := hPget
              cases data <;> simp only [Option.Holds_none, Option.Holds_bind, Option.Holds_some] at hPget
              rename_i ys
              obtain ⟨old, hyi, σ₁, hinc, hnl, hP⟩ := hPget
              have ho : old.isObj = true := inc?_isObj hinc
              obtain ⟨sig, hsig, hty⟩ := sig_uget hS
              have hSf : S ``Array.uget = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_uget hsig
              have hcont := hKget [] (.single old) σ₁ hP fun sig' hsig' => by
                simp only [Bool.false_eq_true, ↓reduceIte, hSf, Option.some.injEq] at hsig'
                subst hsig'
                exact ⟨old, rfl, by rw [hty]; exact ho⟩
              simp only [hrl_get, Option.Holds_some, List.append_nil] at hcont
              exact ⟨a, rc, ys, u.toNat, old, σ₁, rfl, ⟨u, rfl, rfl⟩, hha, hnl, hyi, ho, hinc, hP, hcont.1,
                by rcases placeholder? with _ | d <;> exact hcont.2⟩
            | _ => exact hPget.elim
          | _ => exact hPget.elim
        · rw [ite_eq_left rfl] at hPget
          rw [withBuiltins_getInternal] at hPget
          cases xsv with
          | ptr a =>
            cases iv with
            | box idx =>
              simp only [arrayGetNatHeap, Option.Holds_bind] at hPget
              obtain ⟨⟨rc, data⟩, hha, hPget⟩ := hPget
              cases data <;> simp only [Option.Holds_none, Option.Holds_bind, Option.Holds_some] at hPget
              rename_i ys
              obtain ⟨old, hyi, σ₁, hinc, hnl, hP⟩ := hPget
              have ho : old.isObj = true := inc?_isObj hinc
              obtain ⟨sig, hsig, hty⟩ := sig_getInternal hS
              have hSf : S ``Array.getInternal = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_getInternal hsig
              have hcont := hKget [] (.single old) σ₁ hP fun sig' hsig' => by
                simp only [↓reduceIte, hSf, Option.some.injEq] at hsig'
                subst hsig'
                exact ⟨old, rfl, by rw [hty]; exact ho⟩
              have hrl_get' : S.resultLayout ``Array.getInternal = none := by
                simpa using hrl_get
              simp only [↓reduceIte, hrl_get', Option.Holds_some, List.append_nil] at hcont
              exact ⟨a, rc, ys, idx, old, σ₁, rfl, rfl, hha, hnl, hyi, ho, hinc, hP, hcont.1,
                by rcases placeholder? with _ | d <;> exact hcont.2⟩
            | _ => exact hPget.elim
          | _ => exact hPget.elim
      obtain ⟨a, rc, ys, idx, old, σ₁, rfl, hiv, hha, hnl, hyi, ho, hinc, _, hty_read, hwp_mid⟩ := hget_ext
      have hmid_ext :
          ∃ ρ₂ : Heap.ValEnv,
            (match placeholder? with
             | some d => ∃ info : CtorInfo, d.value = .ctor info #[] ∧ info.isScalar = true ∧
                 (Heap.Val.box info.cidx).HasTy d.type ∧ ρ₂ = (ρ.set read.fvarId old).set d.fvarId (.box info.cidx)
             | none => ρ₂ = ρ.set read.fvarId old) ∧
            Heap.Code.Wp S Δ rl? J ρ₂ t Q (.let write rest) σ₁ := by
        rcases placeholder? with _ | d
        · exact ⟨ρ.set read.fvarId old, rfl, hwp_mid⟩
        · obtain ⟨info, hdval, hsc⟩ := hph d rfl
          have hzero : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 := by
            simp [CtorInfo.isScalar, CtorInfo.isRef] at hsc; omega
          rw [Heap.Code.Wp.let_iff] at hwp_mid
          simp only [hdval, Heap.LetValue.wp, Heap.ValEnv.evalArgs,
            List.mapM_nil, Option.pure_def, Option.Holds_bind, Option.some.injEq,
            exists_eq_left', Option.Holds_some,
            hzero.1, hzero.2.1, hzero.2.2, and_self, ↓reduceIte, true_and] at hwp_mid
          exact ⟨(ρ.set read.fvarId old).set d.fvarId (.box info.cidx),
            ⟨info, hdval, hsc, hwp_mid.1, rfl⟩, hwp_mid.2⟩
      obtain ⟨ρ₂, hρ₂_eq, hwp_write⟩ := hmid_ext
      have hρ₂_xs : ρ₂ xs = some (.ptr a) := by
        rcases placeholder? with _ | d
        · rw [hρ₂_eq, Heap.ValEnv.set_ne _ _ hxs_read, hρxs]
        · obtain ⟨_, _, _, _, rfl⟩ := hρ₂_eq
          rw [Heap.ValEnv.set_ne _ _ (hph_ne d rfl).1, Heap.ValEnv.set_ne _ _ hxs_read, hρxs]
      have hρ₂_i : ρ₂ i = some iv := by
        rcases placeholder? with _ | d
        · rw [hρ₂_eq, Heap.ValEnv.set_ne _ _ hi_read, hρi]
        · obtain ⟨_, _, _, _, rfl⟩ := hρ₂_eq
          rw [Heap.ValEnv.set_ne _ _ (hph_ne d rfl).2.1, Heap.ValEnv.set_ne _ _ hi_read, hρi]
      rw [Heap.Code.Wp.let_iff] at hwp_write
      simp only [hput, Heap.LetValue.wp, evalArgs_5, hρ₂_xs, hρ₂_i, Option.Holds_bind] at hwp_write
      cases hρ₂v : ρ₂ v with
      | none => simp [hρ₂v] at hwp_write
      | some vv =>
        simp only [hρ₂v, Option.some.injEq, exists_eq_left', Option.Holds_some] at hwp_write
        obtain ⟨hargs_put, Pput, hPput, hKput⟩ := hwp_write
        have hput_ext :
            vv.isObj = true ∧
            Heap.EnsureExclusiveArray a σ₁ (fun a' ys' σ₂ =>
              Option.Holds do
                let old' ← ys'[idx]?
                ∃ σ₄, Heap.DecAll (σ₂.set a' ⟨1, .arr (ys'.set idx vv)⟩) [old'] σ₄ ∧
                  (Heap.Val.ptr a').HasTy write.type ∧
                  Heap.Code.Wp S Δ rl? J (ρ₂.set write.fvarId (.ptr a')) t Q rest σ₄) := by
          have mono_excl : ∀ {K₁ K₂ : Addr → List Heap.Val → Heap.State → Prop},
              (∀ a' ys' σ₂, K₁ a' ys' σ₂ → K₂ a' ys' σ₂) →
              Heap.EnsureExclusiveArray a σ₁ K₁ → Heap.EnsureExclusiveArray a σ₁ K₂ := by
            intro K₁ K₂ hmono he
            unfold Heap.EnsureExclusiveArray at he ⊢
            simp only [Option.Holds_bind] at he ⊢
            obtain ⟨⟨rc₁, data₁⟩, h1, h2⟩ := he
            refine ⟨⟨rc₁, data₁⟩, h1, ?_⟩
            cases data₁ <;> simp only [Option.Holds_none] at h2 ⊢
            rename_i ys₁
            split at h2
            · rename_i hrc₁; simp only [hrc₁, ↓reduceIte, Option.Holds_some] at h2 ⊢
              exact ⟨h2.1, hmono _ _ _ h2.2⟩
            · rename_i hrc₁; simp only [hrc₁, ↓reduceIte, Option.Holds_bind, Option.Holds_some] at h2 ⊢
              obtain ⟨σ₂, hincAll, hex, hcont⟩ := h2
              refine ⟨σ₂, hincAll, hex, fun a' ha' => ?_⟩
              have hc := hcont a' ha'
              simp only [Option.Holds_some] at hc ⊢
              obtain ⟨σ₃, hdec, hk⟩ := hc
              exact ⟨σ₃, hdec, hmono _ _ _ hk⟩
          cases natIndex
          · obtain ⟨u, rfl, rfl⟩ := hiv
            rw [ite_eq_right Bool.false_ne_true] at hPput
            rw [show Δ ``Array.uset = arrayUsetHeap from withBuiltins_uset Δ₀] at hPput
            obtain ⟨sig, hsig, hty, hparams⟩ := sig_uset hS
            have hSf : S ``Array.uset = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_uset hsig
            have hvobj : vv.isObj = true := by
              have hps : S.params (if false = true then ``Array.set else ``Array.uset) = some sig.params := by
                simp [Sigs.params, hSf]
              exact hasTys_5_arg3 hparams (hargs_put sig.params hps)
            have liftK : ∀ a' σ₄, Pput [] (.single (.ptr a')) σ₄ →
                (Heap.Val.ptr a').HasTy write.type ∧
                Heap.Code.Wp S Δ rl? J (ρ₂.set write.fvarId (.ptr a')) t Q rest σ₄ := fun a' σ₄ hP => by
              have hc := hKput [] (.single (.ptr a')) σ₄ hP fun sig' hsig' => by
                simp only [Bool.false_eq_true, ↓reduceIte, hSf, Option.some.injEq] at hsig'
                subst hsig'
                exact ⟨.ptr a', rfl, by rw [hty]; exact ⟨a', rfl⟩⟩
              have hrl_put' : S.resultLayout ``Array.uset = none := by
                simpa using hrl_put
              simpa only [Bool.false_eq_true, ↓reduceIte, hrl_put', Option.Holds_some, List.append_nil] using hc
            refine ⟨hvobj, mono_excl (fun a' ys' σ₂ hk => ?_) hPput⟩
            simp only [Option.Holds_bind, Option.Holds_some] at hk ⊢
            obtain ⟨old', hold', σ₄, hdec, hP⟩ := hk
            exact ⟨old', hold', σ₄, hdec, liftK _ _ hP⟩
          · subst hiv
            rw [ite_eq_left rfl] at hPput
            rw [show Δ ``Array.set = arraySetNatHeap from withBuiltins_set Δ₀] at hPput
            obtain ⟨sig, hsig, hty, hparams⟩ := sig_set hS
            have hSf : S ``Array.set = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_set hsig
            have hvobj : vv.isObj = true := by
              have hps : S.params (if true = true then ``Array.set else ``Array.uset) = some sig.params := by
                simp [Sigs.params, hSf]
              exact hasTys_5_arg3 hparams (hargs_put sig.params hps)
            have liftK : ∀ a' σ₄, Pput [] (.single (.ptr a')) σ₄ →
                (Heap.Val.ptr a').HasTy write.type ∧
                Heap.Code.Wp S Δ rl? J (ρ₂.set write.fvarId (.ptr a')) t Q rest σ₄ := fun a' σ₄ hP => by
              have hc := hKput [] (.single (.ptr a')) σ₄ hP fun sig' hsig' => by
                simp only [↓reduceIte, hSf, Option.some.injEq] at hsig'
                subst hsig'
                exact ⟨.ptr a', rfl, by rw [hty]; exact ⟨a', rfl⟩⟩
              have hrl_put' : S.resultLayout ``Array.set = none := by
                simpa using hrl_put
              simpa only [↓reduceIte, hrl_put', Option.Holds_some, List.append_nil] using hc
            refine ⟨hvobj, mono_excl (fun a' ys' σ₂ hk => ?_) hPput⟩
            simp only [Option.Holds_bind, Option.Holds_some] at hk ⊢
            obtain ⟨old', hold', σ₄, hdec, hP⟩ := hk
            exact ⟨old', hold', σ₄, hdec, liftK _ _ hP⟩
        obtain ⟨hvobj, hexcl₁⟩ := hput_ext
        have hexcl_rhs := arrayExchange_heap_comm hha hnl hyi ho hinc hexcl₁
        rw [Heap.Code.Wp.let_iff]
        simp only [Heap.LetValue.wp, evalArgs_2, hρxs, Option.Holds_bind, Option.some.injEq,
          exists_eq_left', Option.Holds_some]
        refine ⟨?_, fun t' rv σ' => t' = [] ∧ ∃ a', rv = .single (.ptr a') ∧ σ'.heap a' = some ⟨1, .arr ys⟩ ∧
            (Heap.Val.ptr a').HasTy write.type ∧
            Heap.Code.Wp S Δ rl? J (ρ₂.set write.fvarId (.ptr a')) t Q rest (σ'.set a' ⟨1, .arr (ys.set idx vv)⟩),
          ?_, ?_⟩
        · intro ps hps
          obtain ⟨sig, hsig, -, hparams⟩ := sig_ensureExclusive hS
          have hSf : S ``Array.ensureExclusive = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_ensureExclusive hsig
          simp only [Sigs.params, hSf, Option.map_some, Option.some.injEq] at hps
          subst hps
          exact hasTys_2 hparams val_hasTy_erased (val_hasTy_object a)
        · rw [withBuiltins_ensureExclusive]
          unfold arrayEnsureExclusiveHeap
          dsimp only
          unfold Heap.EnsureExclusiveArray at hexcl_rhs ⊢
          simp only [Option.Holds_bind] at hexcl_rhs ⊢
          obtain ⟨⟨rc₀, data₀⟩, hha₀, hbody₀⟩ := hexcl_rhs
          refine ⟨⟨rc₀, data₀⟩, hha₀, ?_⟩
          cases data₀ <;> simp only [Option.Holds_none] at hbody₀ ⊢
          rename_i ys₀
          by_cases hrc₀ : rc₀ = 1
          · simp only [hrc₀, ↓reduceIte, Option.Holds_some] at hbody₀ ⊢
            obtain ⟨hn, h1, h2, h3⟩ := hbody₀
            exact ⟨hn, trivial, a, rfl, h1, h2, h3⟩
          · simp only [hrc₀, ↓reduceIte, Option.Holds_bind, Option.Holds_some] at hbody₀ ⊢
            obtain ⟨σ₂, hincAll, hex, hcont⟩ := hbody₀
            refine ⟨σ₂, hincAll, hex, fun a' ha' => ?_⟩
            have hc := hcont a' ha'
            simp only [Option.Holds_some] at hc ⊢
            obtain ⟨σ₃, hdec, h4, h5, h6⟩ := hc
            exact ⟨σ₃, hdec, trivial, a', rfl, h4, h5, h6⟩
        · rintro _ _ σ_e ⟨rfl, a', rfl, hheap_e, hty_a', hwp_rest⟩ _
          simp only [hrl_excl, Option.Holds_some, List.append_nil]
          refine ⟨hty_a', ?_⟩
          rw [Heap.Code.Wp.let_iff]
          have hρarr_arr : (ρ.set arr (.ptr a')) arr = some (.ptr a') := by simp
          have hρarr_i : (ρ.set arr (.ptr a')) i = some iv := by
            rw [Heap.ValEnv.set_ne _ _ (Ne.symm harr_i), hρi]
          simp only [Heap.LetValue.wp, evalArgs_4, hρarr_arr, hρarr_i, Option.Holds_bind,
            Option.some.injEq, exists_eq_left', Option.Holds_some]
          refine ⟨?_, fun t' rv σ' => t' = [] ∧ rv = .single old ∧ σ' = σ_e, ?_, ?_⟩
          · intro ps hps
            cases natIndex
            · obtain ⟨u, rfl, rfl⟩ := hiv
              obtain ⟨sig, hsig, -, hparams⟩ := sig_ugetBorrowed hS
              have hSf : S ``Array.ugetBorrowed = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_ugetBorrowed hsig
              simp only [exchGetB, Bool.false_eq_true, ↓reduceIte, Sigs.params, hSf,
                Option.map_some, Option.some.injEq] at hps
              subst hps
              exact hasTys_4 hparams val_hasTy_erased (val_hasTy_object a') (val_hasTy_usize u) val_hasTy_erased
            · subst hiv
              obtain ⟨sig, hsig, -, hparams⟩ := sig_getInternalBorrowed hS
              have hSf : S ``Array.getInternalBorrowed = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_getInternalBorrowed hsig
              simp only [exchGetB, ↓reduceIte, Sigs.params, hSf, Option.map_some,
                Option.some.injEq] at hps
              subst hps
              exact hasTys_4 hparams val_hasTy_erased (val_hasTy_object a') (val_hasTy_tobject rfl) val_hasTy_erased
          · cases natIndex
            · obtain ⟨u, rfl, rfl⟩ := hiv
              simp only [exchGetB, Bool.false_eq_true, ↓reduceIte]
              rw [withBuiltins_ugetBorrowed]
              change Option.Holds ((σ_e.heap a').bind fun
                | ⟨_, .arr ys⟩ => ys[u.toNat]?.bind fun v =>
                    some ([] = [] ∧ Heap.RetVal.single v = .single old ∧ σ_e = σ_e)
                | _ => none)
              simp [hheap_e, hyi, Option.Holds_some]
            · subst hiv
              simp only [exchGetB, ↓reduceIte]
              rw [withBuiltins_getInternalBorrowed]
              simp [arrayGetNatBorrowedHeap, Heap.Val.erased, hheap_e, hyi, Option.Holds_some]
          · rintro _ _ σ_e' ⟨rfl, rfl, hσ_e'⟩ _
            rw [hσ_e']
            simp only [hrl_getB, Option.Holds_some, List.append_nil]
            refine ⟨hty_read, ?_⟩
            have hwrite_step : ∀ ρ₂' : Heap.ValEnv,
                ρ₂' = ρ₂.set arr (.ptr a') →
                Heap.Code.Wp S Δ rl? J ρ₂' t Q
                  (.let { write with value := (.fap (exchPutNoDec natIndex) #[.erased, .fvar arr, .fvar i, .fvar v, .erased]) } rest) σ_e := by
              intro ρ₂' hρ₂'
              rw [Heap.Code.Wp.let_iff]
              have hρ₂'_arr : ρ₂' arr = some (.ptr a') := by rw [hρ₂']; simp
              have hρ₂'_i : ρ₂' i = some iv := by rw [hρ₂', Heap.ValEnv.set_ne _ _ (Ne.symm harr_i), hρ₂_i]
              have hρ₂'_v : ρ₂' v = some vv := by rw [hρ₂', Heap.ValEnv.set_ne _ _ (Ne.symm harr_v), hρ₂v]
              simp only [Heap.LetValue.wp, evalArgs_5, hρ₂'_arr, hρ₂'_i, hρ₂'_v,
                Option.Holds_bind, Option.some.injEq, exists_eq_left', Option.Holds_some]
              refine ⟨?_, fun t' rv σ' => t' = [] ∧ rv = .single (.ptr a') ∧ σ' = σ_e.set a' ⟨1, .arr (ys.set idx vv)⟩,
                ?_, ?_⟩
              · intro ps hps
                cases natIndex
                · obtain ⟨u, rfl, rfl⟩ := hiv
                  obtain ⟨sig, hsig, -, hparams⟩ := sig_usetExclusiveNoDec hS
                  have hSf : S ``Array.usetExclusiveNoDec = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_usetExclusiveNoDec hsig
                  simp only [exchPutNoDec, Bool.false_eq_true, ↓reduceIte, Sigs.params, hSf,
                    Option.map_some, Option.some.injEq] at hps
                  subst hps
                  exact hasTys_5 hparams val_hasTy_erased (val_hasTy_object a') (val_hasTy_usize u)
                    (val_hasTy_tobject hvobj) val_hasTy_erased
                · subst hiv
                  obtain ⟨sig, hsig, -, hparams⟩ := sig_setExclusiveNoDec hS
                  have hSf : S ``Array.setExclusiveNoDec = some ⟨sig, none⟩ := sigs_eq_some_of_hmap hmap mem_builtinNames_setExclusiveNoDec hsig
                  simp only [exchPutNoDec, ↓reduceIte, Sigs.params, hSf, Option.map_some,
                    Option.some.injEq] at hps
                  subst hps
                  exact hasTys_5 hparams val_hasTy_erased (val_hasTy_object a') (val_hasTy_tobject rfl)
                    (val_hasTy_tobject hvobj) val_hasTy_erased
              · have hidx_lt : idx < ys.length := (List.getElem?_eq_some_iff.1 hyi).1
                cases natIndex
                · obtain ⟨u, rfl, rfl⟩ := hiv
                  simp only [exchPutNoDec, Bool.false_eq_true, ↓reduceIte]
                  rw [show Δ ``Array.usetExclusiveNoDec = arrayUsetExclusiveNoDecHeap from withBuiltins_usetExclusiveNoDec Δ₀]
                  change Heap.SetExclusiveNoDec a' u.toNat vv σ_e
                    (fun t' rv σ' => t' = [] ∧ rv = .single (.ptr a') ∧
                      σ' = σ_e.set a' ⟨1, .arr (ys.set u.toNat vv)⟩)
                  simp [Heap.SetExclusiveNoDec, hheap_e, hidx_lt, Option.Holds_some]
                · subst hiv
                  simp only [exchPutNoDec, ↓reduceIte]
                  rw [show Δ ``Array.setExclusiveNoDec = arraySetExclusiveNoDecHeap from withBuiltins_setExclusiveNoDec Δ₀]
                  simp [arraySetExclusiveNoDecHeap, Heap.SetExclusiveNoDec, Heap.Val.erased,
                    hheap_e, hidx_lt, Option.Holds_some]
              · rintro _ _ σ_f ⟨rfl, rfl, hσ_f⟩ _
                rw [hσ_f]
                simp only [hrl_putND, Option.Holds_some, List.append_nil]
                refine ⟨hty_a', ?_⟩
                rw [hρ₂', Heap.ValEnv.set_comm ρ₂ harr_write]
                exact (Heap.Code.Wp.set_of_not_fv harr_rest (.ptr a')).2 hwp_rest
            rcases placeholder? with _ | d
            · exact hwrite_step _ (by rw [hρ₂_eq, Heap.ValEnv.set_comm ρ harr_read])
            · obtain ⟨info, hdval, hsc, hty_d, hρ₂_d⟩ := hρ₂_eq
              have hzero : info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 := by
                simp [CtorInfo.isScalar, CtorInfo.isRef] at hsc; omega
              rw [Heap.Code.Wp.let_iff]
              simp only [hdval, Heap.LetValue.wp, Heap.ValEnv.evalArgs,
                List.mapM_nil, Option.pure_def, Option.Holds_bind, Option.some.injEq,
                exists_eq_left', Option.Holds_some,
                hzero.1, hzero.2.1, hzero.2.2, and_self, ↓reduceIte, true_and]
              refine ⟨hty_d, hwrite_step _ ?_⟩
              rw [hρ₂_d, Heap.ValEnv.set_comm ρ harr_read, Heap.ValEnv.set_comm _ (hph_ne d rfl).2.2]

theorem ExchStep.heapWp
    {S : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap)
    (hmap : ∀ f ∈ builtinNames, S f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {Δ₀ : Heap.Env} {rl? : Option ResultLayout}
    {J : Heap.JEnv} {ρ : Heap.ValEnv} {t : Impure.Trace} {Q : Heap.Post}
    {arr : FVarId} {lhs rhs : Code .impure} {σ : Heap.State}
    (hstep : ExchStep arr lhs rhs)
    (hhyg : Code.Hygienic lhs)
    (harr_fv : ¬ Code.fv lhs arr)
    (harr_b : arr ∉ Code.binders lhs)
    (hwp : Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q lhs σ) :
    Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q rhs σ := by
  cases hstep with
  | @plain read write rest natIndex xs i v bn hget hput hv =>
    have hfv_xs : Code.fv (.let read (.let write rest)) xs := by
      simp [Code.fv, LetValue.fv, hget]
    have hfv_i : Code.fv (.let read (.let write rest)) i := by
      simp [Code.fv, LetValue.fv, hget]
    have hfv_v : Code.fv (.let read (.let write rest)) v := by
      simp [Code.fv, LetValue.fv, hput, hv]
    have hxs_read : xs ≠ read.fvarId := fun he => hhyg.2 xs (.inl hfv_xs) (by simp [Code.binders, he])
    have hi_read : i ≠ read.fvarId := fun he => hhyg.2 i (.inl hfv_i) (by simp [Code.binders, he])
    have harr_i : arr ≠ i := fun he => harr_fv (he ▸ hfv_i)
    have harr_v : arr ≠ v := fun he => harr_fv (he ▸ hfv_v)
    have harr_read : arr ≠ read.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_write : arr ≠ write.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_rest : ¬ Code.fv rest arr := fun h =>
      harr_fv (.inr ⟨harr_read, .inr ⟨harr_write, h⟩⟩)
    exact exch_core_heapWp (placeholder? := none) hS hmap hget nofun hput
      hxs_read hi_read nofun harr_i harr_v harr_read harr_write harr_rest hwp
  | @placeholder read d write rest info natIndex xs i v bn hget hd hsc hput hv =>
    have hfv_xs : Code.fv (.let read (.let d (.let write rest))) xs := by
      simp [Code.fv, LetValue.fv, hget]
    have hfv_i : Code.fv (.let read (.let d (.let write rest))) i := by
      simp [Code.fv, LetValue.fv, hget]
    have hxs_read : xs ≠ read.fvarId := fun he => hhyg.2 xs (.inl hfv_xs) (by simp [Code.binders, he])
    have hi_read : i ≠ read.fvarId := fun he => hhyg.2 i (.inl hfv_i) (by simp [Code.binders, he])
    have hxs_d : xs ≠ d.fvarId := fun he => hhyg.2 xs (.inl hfv_xs) (by simp [Code.binders, he])
    have hi_d : i ≠ d.fvarId := fun he => hhyg.2 i (.inl hfv_i) (by simp [Code.binders, he])
    have harr_i : arr ≠ i := fun he => harr_fv (he ▸ hfv_i)
    have harr_read : arr ≠ read.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_d : arr ≠ d.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_write : arr ≠ write.fvarId := fun he => harr_b (by simp [Code.binders, he])
    have harr_v : arr ≠ v := by
      intro he; subst he
      by_cases hvd : arr = d.fvarId
      · exact harr_d hvd
      · exact harr_fv (.inr ⟨hv, .inr ⟨hvd, .inl (by simp [LetValue.fv, hput])⟩⟩)
    have harr_rest : ¬ Code.fv rest arr := fun h =>
      harr_fv (.inr ⟨harr_read, .inr ⟨harr_d, .inr ⟨harr_write, h⟩⟩⟩)
    exact exch_core_heapWp (placeholder? := some d) hS hmap hget
      (fun d' hd' => by cases hd'; exact ⟨info, hd, hsc⟩) hput
      hxs_read hi_read (fun d' hd' => by cases hd'; exact ⟨hxs_d, hi_d, harr_d⟩)
      harr_i harr_v harr_read harr_write harr_rest hwp

private theorem inc?_check_true {σ σ' : Heap.State} {v : Heap.Val} {n : Nat} {chk : Bool}
    (h : σ.inc? v n chk false = some σ') : σ.inc? v n true false = some σ' := by
  cases v with
  | box m => cases chk <;> simp [Heap.State.inc?] at h ⊢; exact h
  | ptr a => simpa [Heap.State.inc?] using h
  | scalar s => simp [Heap.State.inc?] at h

open BuiltinHelp in
theorem RefFieldStep.heapWp
    {S : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap)
    (hmap : ∀ f ∈ builtinNames, S f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {Δ₀ : Heap.Env} (hMono : HeapSpecMono (Δ₀ ``ST.Prim.Ref.get))
    {rl? : Option ResultLayout}
    {J : Heap.JEnv} {ρ : Heap.ValEnv} {t : Impure.Trace} {Q : Heap.Post}
    {idx : FVarId} {lhs rhs : Code .impure} {σ : Heap.State}
    (hstep : RefFieldStep idx lhs rhs)
    (hhyg : Code.Hygienic lhs)
    (hidx_fv : ¬ Code.fv lhs idx)
    (hidx_b : idx ∉ Code.binders lhs)
    (hib : Code.IndicesInBounds lhs)
    (hdd : Code.DecsDead lhs)
    (hwp : Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q lhs σ) :
    Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q rhs σ := by
  cases hstep with
  | @mk read field rest r i incChk decChk decObjs? bn h1 h2 h3 h4 hread hfield =>
    let Δ : Heap.Env := Heap.Env.withBuiltins Δ₀
    have hrl_get : S.resultLayout ``ST.Prim.Ref.get = none :=
      sigs_resultLayout_none_of_hmap hmap mem_builtinNames_refGet
    have hrl_getField : S.resultLayout ``ST.Prim.Ref.getField = none :=
      sigs_resultLayout_none_of_hmap hmap mem_builtinNames_refGetField
    have hi_lt : i < UInt32.size := by
      simp only [Code.IndicesInBounds, Code.AllH, Code.all_let, Head.lift_let,
        Head.IndicesInBounds, hfield] at hib
      exact hib.2.1
    have htoNat : i.toUInt32.toBitVec.toNat = i := by
      simp only [Nat.toUInt32, UInt32.ofNat, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hi_lt
    have hread_dead : ¬ Code.fv rest read.fvarId := hdd.1
    have hne_read_field : read.fvarId ≠ field.fvarId := by
      have hnd := hhyg.1
      simp only [Code.binders, List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.1
    have hidx_ne_r : idx ≠ r := fun he =>
      hidx_fv (he ▸ .inl (by simp [LetValue.fv, hread]))
    have hidx_ne_read : idx ≠ read.fvarId := fun he => hidx_b (by simp [Code.binders, he])
    have hidx_ne_field : idx ≠ field.fvarId := fun he => hidx_b (by simp [Code.binders, he])
    have hidx_not_rest : ¬ Code.fv rest idx := fun h =>
      hidx_fv (.inr ⟨hidx_ne_read, .inr ⟨hidx_ne_field, .inr (.inr h)⟩⟩)
    rw [Heap.Code.Wp.let_iff] at hwp
    simp only [hread, Heap.LetValue.wp, evalArgs_4_ref, Option.Holds_bind] at hwp
    cases hρr : ρ r with
    | none => simp [hρr] at hwp
    | some vr =>
      simp only [hρr, Option.some.injEq, exists_eq_left', Option.Holds_some] at hwp
      obtain ⟨hargs_get, Pget, hPget, hKget⟩ := hwp
      obtain ⟨sig_get, hsig_get, hret_get, hparams_get⟩ := sig_refGet hS
      have hSf_get : S ``ST.Prim.Ref.get = some ⟨sig_get, none⟩ :=
        sigs_eq_some_of_hmap hmap mem_builtinNames_refGet hsig_get
      have hvr_obj : vr.HasTy ImpureType.tobject := by
        have htys := hargs_get sig_get.params (by simp [Sigs.params, hSf_get])
        rcases hps : sig_get.params.toList with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;>
          simp [hps] at hparams_get htys
        exact hparams_get.2.2.1.2 ▸ htys.2.2.1
      rw [withBuiltins_refGet] at hPget
      let idxVal : Heap.Val := .scalar ⟨.uint32, i.toUInt32.toBitVec⟩
      let ρ₁ : Heap.ValEnv := ρ.set idx idxVal
      rw [Heap.Code.Wp.let_iff]
      simp only [Heap.LetValue.wp, Heap.State.lit]
      refine ⟨val_hasTy_uint32 _, ?_⟩
      change Heap.Code.Wp S Δ rl? J ρ₁ t Q _ σ
      rw [Heap.Code.Wp.let_iff]
      have hρ₁_r : ρ₁ r = some vr := by
        simp only [ρ₁]; rw [Heap.ValEnv.set_ne _ _ (Ne.symm hidx_ne_r), hρr]
      have hρ₁_idx : ρ₁ idx = some idxVal := by simp [ρ₁]
      simp only [Heap.LetValue.wp, evalArgs_5_ref, hρ₁_r, hρ₁_idx, Option.Holds_bind,
        Option.some.injEq, exists_eq_left', Option.Holds_some]
      let Pgf : Heap.Post := fun t' rv σ₃ =>
        ∃ f, rv = .single f ∧ f.HasTy field.type ∧
          Heap.Code.Wp S Δ rl? J (ρ₁.set field.fvarId f) (t ++ t') Q rest σ₃
      refine ⟨?_, Pgf, ?_, ?_⟩
      · intro ps hps
        obtain ⟨sig_gf, hsig_gf, -, hparams_gf⟩ := sig_refGetField hS
        have hSf_gf : S ``ST.Prim.Ref.getField = some ⟨sig_gf, none⟩ :=
          sigs_eq_some_of_hmap hmap mem_builtinNames_refGetField hsig_gf
        simp only [Sigs.params, hSf_gf, Option.map_some, Option.some.injEq] at hps
        subst hps
        exact hasTys_5 hparams_gf val_hasTy_erased val_hasTy_erased hvr_obj
          (val_hasTy_uint32 _) val_hasTy_void
      · rw [show Δ ``ST.Prim.Ref.getField = stRefGetFieldHeap Δ₀ from withBuiltins_refGetField Δ₀]
        change Δ₀ ``ST.Prim.Ref.get [.erased, .erased, vr, .erased] t σ _
        refine hMono _ _ _ Pget _ (fun t' rv σ₁ hP => ?_) hPget
        intro x hrv hxobj
        have hcont := hKget t' rv σ₁ hP fun sig' hsig' => by
          rw [hSf_get, Option.some.injEq] at hsig'
          subst hsig'
          exact ⟨x, hrv, by rw [hret_get]; exact hxobj⟩
        simp only [hrl_get, hrv, Option.Holds_some] at hcont
        obtain ⟨_, hwp_field⟩ := hcont
        rw [Heap.Code.Wp.let_iff] at hwp_field
        simp only [hfield, Heap.LetValue.wp, Heap.ValEnv.set_same, Option.Holds_bind,
          Option.some.injEq, exists_eq_left', Option.Holds_some] at hwp_field
        obtain ⟨c, hc, f, hf, hty_f, hwp_inc⟩ := hwp_field
        match hwp_inc with
        | .inc (σ' := σ₂) hρ_f hinc hwp_dec =>
          simp only [Heap.ValEnv.set_same, Option.some.injEq] at hρ_f
          subst hρ_f
          cases hwp_dec with
          | dec Kdec hρ_read hdec hk_dec =>
            rw [Heap.ValEnv.set_ne _ _ hne_read_field, Heap.ValEnv.set_same] at hρ_read
            cases hρ_read
            have hinc' : σ₁.inc? f 1 true false = some σ₂ := inc?_check_true hinc
            simp only [Option.Holds_bind, Option.Holds_pure]
            refine ⟨c, hc, f, ?_, σ₂, hinc', ?_⟩
            · exact htoNat.symm ▸ hf
            have hdec_all : ∃ σ₃, Heap.DecAll σ₂ [x] σ₃ ∧ Kdec σ₃ := by
              cases x with
              | scalar _ | box _ => simp [Heap.State.ctorOf?] at hc
              | ptr a =>
                unfold Heap.State.dec at hdec
                dsimp only at hdec
                cases ha : σ₂.heap a with
                | none => rw [ha] at hdec; exact hdec.elim
                | some o =>
                  rw [ha] at hdec
                  rcases o with ⟨rc, d⟩
                  cases rc with
                  | zero => exact ⟨σ₂, .ptr (.persistent ha) .nil, hdec.2⟩
                  | succ rc =>
                    obtain ⟨_, _, σ₃, hdref, hK⟩ := hdec
                    exact ⟨σ₃, .ptr hdref .nil, hK⟩
            obtain ⟨σ₃, hda, hK⟩ := hdec_all
            refine ⟨σ₃, hda, f, rfl, hty_f, ?_⟩
            have hwp_rest := hk_dec σ₃ hK
            refine hwp_rest.weaken (.refl _) (fun _ _ _ _ _ => id) (fun _ _ _ => id) fun y hy => ?_
            by_cases eyf : y = field.fvarId
            · simp [eyf]
            · have eyr : y ≠ read.fvarId := fun he => hread_dead (he ▸ hy)
              have eyi : y ≠ idx := fun he => hidx_not_rest (he ▸ hy)
              simp [ρ₁, eyf, eyr, eyi]
      · rintro t' rv σ₃ ⟨f, rfl, hty_f, hwp_rest⟩ _
        simp only [hrl_getField, Option.Holds_some]
        exact ⟨hty_f, hwp_rest⟩

mutual

theorem ExchRel.heapWp
    {S : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap)
    (hmap : ∀ f ∈ builtinNames, S f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {Δ₀ : Heap.Env} (hMono : HeapSpecMono (Δ₀ ``ST.Prim.Ref.get))
    {rl? : Option ResultLayout} :
    ∀ {g g' : NameGenerator} {c c' : Code .impure},
      ExchRel g g' c c' →
      Code.Hygienic c →
      Code.NGFreshAll g c →
      Code.IndicesInBounds c →
      Code.DecsDead c →
      ∀ {J ρ t Q σ},
        Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q c σ →
        Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q c' σ
  | _, _, _, _, .refl, _, _, _, _, _, _, _, _, _, hw => hw
  | _, _, _, _, .let_ h, hhyg, hng, hib, hdd, _, _, _, _, _, .let K hv hty hk =>
    .let K hv hty fun t' r σ' hK =>
      ExchRel.heapWp hS hmap hMono h hhyg.let_cont hng.let_cont hib.2 hdd (hk t' r σ' hK)
  | _, _, _, _, .letValues h, hhyg, hng, hib, hdd, _, _, _, _, _, .letValues K hev hvc hk =>
    .letValues K hev hvc fun t' rvs σ' hK =>
      ExchRel.heapWp hS hmap hMono h hhyg.letValues_cont hng.letValues_cont hib.2 hdd (hk t' rvs σ' hK)
  | _, _, _, _, .letExch (g₁ := g₁) (decl := decl) (k' := k') hk hstep, hhyg, hng, hib, hdd, J, ρ, t, Q, σ, hw => by
    have hw' : Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q (.let decl k') σ := by
      cases hw with
      | «let» K hv hty hk' =>
        exact .let K hv hty fun t' r σ' hK =>
          ExchRel.heapWp hS hmap hMono hk hhyg.let_cont hng.let_cont hib.2 hdd (hk' t' r σ' hK)
    have hhyg' : Code.Hygienic (.let decl k') := (ExchRel.let_ hk).hygienic hhyg hng hdd
    have harr_fv : ¬ Code.fv (.let decl k') ⟨g₁.curr⟩ := fun hfv =>
      hng.2 ⟨g₁.curr⟩ (.inl ((ExchRel.let_ hk).fv hdd _ hfv)) ((GenRange.curr g₁).genFrom.mono hk.ngle)
    have harr_b : ⟨g₁.curr⟩ ∉ Code.binders (.let decl k') := fun hm => by
      rcases List.mem_cons.1 hm with he | hk'm
      · exact hng.1.not_genRange hk.ngle List.mem_cons_self (he ▸ GenRange.curr g₁)
      · rcases hk.binders_mem _ hk'm with hkm | hrg
        · exact hng.1.not_genRange hk.ngle (List.mem_cons_of_mem _ hkm) (GenRange.curr g₁)
        · exact hrg.disj (Nat.le_refl _) (GenRange.curr g₁)
    exact hstep.heapWp hS hmap hhyg' harr_fv harr_b hw'
  | _, _, _, _, .letRefField (g₁ := g₁) (decl := decl) (k' := k') hk hstep, hhyg, hng, hib, hdd, J, ρ, t, Q, σ, hw => by
    have hw' : Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q (.let decl k') σ := by
      cases hw with
      | «let» K hv hty hk' =>
        exact .let K hv hty fun t' r σ' hK =>
          ExchRel.heapWp hS hmap hMono hk hhyg.let_cont hng.let_cont hib.2 hdd (hk' t' r σ' hK)
    have hhyg' : Code.Hygienic (.let decl k') := (ExchRel.let_ hk).hygienic hhyg hng hdd
    have hidx_fv : ¬ Code.fv (.let decl k') ⟨g₁.curr⟩ := fun hfv =>
      hng.2 ⟨g₁.curr⟩ (.inl ((ExchRel.let_ hk).fv hdd _ hfv)) ((GenRange.curr g₁).genFrom.mono hk.ngle)
    have hidx_b : ⟨g₁.curr⟩ ∉ Code.binders (.let decl k') := fun hm => by
      rcases List.mem_cons.1 hm with he | hk'm
      · exact hng.1.not_genRange hk.ngle List.mem_cons_self (he ▸ GenRange.curr g₁)
      · rcases hk.binders_mem _ hk'm with hkm | hrg
        · exact hng.1.not_genRange hk.ngle (List.mem_cons_of_mem _ hkm) (GenRange.curr g₁)
        · exact hrg.disj (Nat.le_refl _) (GenRange.curr g₁)
    have hib' : Code.IndicesInBounds (.let decl k') := ⟨hib.1, hk.indicesInBounds hib.2⟩
    have hdd' : Code.DecsDead (.let decl k') := hk.decsDead hdd
    exact hstep.heapWp hS hmap hMono hhyg' hidx_fv hidx_b hib' hdd' hw'
  | _, _, _, _, .jp (decl := ⟨j, bn, ps, ty, body⟩) h1 h2, hhyg, hng, hib, hdd, _, _, _, _, _, hw =>
    have hib := (Code.all_jp _ _).1 hib
    Heap.Code.Wp.jp_of_refine
      (fun _ _ _ _ _ _ hb => ExchRel.heapWp hS hmap hMono h1 hhyg.jp_value hng.jp_value hib.2.1 hdd.1 hb)
      (fun _ hk => ExchRel.heapWp hS hmap hMono h2 hhyg.jp_cont (hng.jp_cont.mono h1.ngle) hib.2.2 hdd.2 hk)
      hw
  | _, _, _, _, .cases (c := ⟨_, _, _, ⟨_⟩⟩) h, hhyg, hng, hib, hdd, _, _, _, _, _, hw =>
    have hib := (Code.all_cases _).1 hib
    Heap.Code.Wp.cases_of_altsRel
      (AltsExchRel.heapWp_all hS hmap hMono h
        (fun a ha => hhyg.alt (Array.mem_toList_iff.1 ha))
        (fun a ha => hng.alt (Array.mem_toList_iff.1 ha))
        (fun a ha => hib.2 a (Array.mem_toList_iff.1 ha))
        hdd)
      (fun _ _ hR hwk => hR _ _ _ _ _ hwk) hw
  | _, _, _, _, .inc h, hhyg, hng, hib, hdd, _, _, _, _, _, .inc hx hs hk =>
    .inc hx hs (ExchRel.heapWp hS hmap hMono h
      (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
      (hng.cont rfl (fun _ => .inr) (fun _ => id)) hib.2 hdd hk)
  | _, _, _, _, .dec h, hhyg, hng, hib, hdd, _, _, _, _, _, .dec K hx hd hk =>
    .dec K hx hd fun σ' hK =>
      ExchRel.heapWp hS hmap hMono h
        (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
        (hng.cont rfl (fun _ => .inr) (fun _ => id)) hib.2 hdd.2 (hk σ' hK)
  | _, _, _, _, .del h, hhyg, hng, hib, hdd, _, _, _, _, _, .delBox hx hk =>
    .delBox hx (ExchRel.heapWp hS hmap hMono h
      (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
      (hng.cont rfl (fun _ => .inr) (fun _ => id)) hib.2 hdd hk)
  | _, _, _, _, .del h, hhyg, hng, hib, hdd, _, _, _, _, _, .delPtr hx ha hk =>
    .delPtr hx ha (ExchRel.heapWp hS hmap hMono h
      (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
      (hng.cont rfl (fun _ => .inr) (fun _ => id)) hib.2 hdd hk)
  | _, _, _, _, .oset h, hhyg, hng, hib, hdd, _, _, _, _, _, .oset hx hy hs hk =>
    .oset hx hy hs (ExchRel.heapWp hS hmap hMono h
      (hhyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id))
      (hng.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id)) hib.2 hdd hk)
  | _, _, _, _, .uset h, hhyg, hng, hib, hdd, _, _, _, _, _, .uset hx hy hs hk =>
    .uset hx hy hs (ExchRel.heapWp hS hmap hMono h
      (hhyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id))
      (hng.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id)) hib.2 hdd hk)
  | _, _, _, _, .sset h, hhyg, hng, hib, hdd, _, _, _, _, _, .sset hx hy ht hs hk =>
    .sset hx hy ht hs (ExchRel.heapWp hS hmap hMono h
      (hhyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id))
      (hng.cont rfl (fun _ h => .inr (.inr h)) (fun _ => id)) hib.2 hdd hk)
  | _, _, _, _, .setTag h, hhyg, hng, hib, hdd, _, _, _, _, _, .setTag hx hs hk =>
    .setTag hx hs (ExchRel.heapWp hS hmap hMono h
      (hhyg.cont rfl (fun _ => .inr) (fun _ => id))
      (hng.cont rfl (fun _ => .inr) (fun _ => id)) hib.2 hdd hk)

theorem AltsExchRel.heapWp_all
    {S : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap)
    (hmap : ∀ f ∈ builtinNames, S f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {Δ₀ : Heap.Env} (hMono : HeapSpecMono (Δ₀ ``ST.Prim.Ref.get))
    {rl? : Option ResultLayout} :
    ∀ {g g' : NameGenerator} {as as' : List (Alt .impure)},
      AltsExchRel g g' as as' →
      (∀ a ∈ as, Code.Hygienic a.getCode) →
      (∀ a ∈ as, Code.NGFreshAll g a.getCode) →
      (∀ a ∈ as, Code.IndicesInBounds a.getCode) →
      Alts.DecsDead as →
      AltsRel (fun _ k k' => ∀ J ρ t Q σ,
        Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q k σ →
        Heap.Code.Wp S (Heap.Env.withBuiltins Δ₀) rl? J ρ t Q k' σ) as as'
  | _, _, _, _, .nil, _, _, _, _ => trivial
  | _, _, _, _, .ctor h1 h2, hhyg, hng, hib, hdd =>
    ⟨⟨rfl, fun _ _ _ _ _ hw => ExchRel.heapWp hS hmap hMono h1 (hhyg _ List.mem_cons_self)
        (hng _ List.mem_cons_self) (hib _ List.mem_cons_self) hdd.1 hw⟩,
      AltsExchRel.heapWp_all hS hmap hMono h2
        (fun a ha => hhyg a (List.mem_cons_of_mem _ ha))
        (fun a ha => (hng a (List.mem_cons_of_mem _ ha)).mono h1.ngle)
        (fun a ha => hib a (List.mem_cons_of_mem _ ha)) hdd.2⟩
  | _, _, _, _, .default h1 h2, hhyg, hng, hib, hdd =>
    ⟨fun _ _ _ _ _ hw => ExchRel.heapWp hS hmap hMono h1 (hhyg _ List.mem_cons_self)
        (hng _ List.mem_cons_self) (hib _ List.mem_cons_self) hdd.1 hw,
      AltsExchRel.heapWp_all hS hmap hMono h2
        (fun a ha => hhyg a (List.mem_cons_of_mem _ ha))
        (fun a ha => (hng a (List.mem_cons_of_mem _ ha)).mono h1.ngle)
        (fun a ha => hib a (List.mem_cons_of_mem _ ha)) hdd.2⟩

end

theorem DeclExchRel.heapWp
    {S : Sigs} {sigsMap : Std.HashMap Name (Signature .impure)}
    (hS : BuiltinSigsAgree sigsMap)
    (hmap : ∀ f ∈ builtinNames, S f = (sigsMap[f]?).map fun signature => ⟨signature, none⟩)
    {Δ₀ : Heap.Env} (hMono : HeapSpecMono (Δ₀ ``ST.Prim.Ref.get))
    {g g' : NameGenerator} {d d' : Decl .impure}
    (hr : DeclExchRel g g' d d') (hwf : Decl.WF d) (hng : NGenFresh g d)
    (hib : Decl.IndicesInBounds d) (hdd : Decl.DecsDead d)
    {args : List Heap.Val} {t : Impure.Trace} {σ : Heap.State} {Q : Heap.Post}
    (hwp : Heap.Decl.wp S (Heap.Env.withBuiltins Δ₀) d args t σ Q) :
    Heap.Decl.wp S (Heap.Env.withBuiltins Δ₀) d' args t σ Q := by
  unfold Heap.Decl.wp at hwp ⊢
  rw [hr.params, hr.name]
  refine ⟨hwp.1, ?_⟩
  have hv := hr.value
  have h2 := hwp.2
  cases hd : d.value <;> cases hd' : d'.value <;> simp only [hd, hd'] at hv h2 ⊢
  case code.code =>
    simp only [Decl.IndicesInBounds, Decl.AllH, Decl.All, hd] at hib
    simp only [Decl.DecsDead, hd] at hdd
    exact hv.heapWp hS hmap hMono (hwf.hygienic hd) (Code.NGFreshAll.of_decl hwf hng hd) hib hdd h2
  case extern.extern => exact h2

/-! ## Compatibility of `ExchRel` with `borrowDiscr?` -/

def OptionExchRel (g g' : NameGenerator) : Option (Code .impure) → Option (Code .impure) → Prop
  | none, none => True
  | some c₁, some c₂ => ExchRel g g' c₁ c₂
  | _, _ => False

private theorem AltsExchRel.append :
    ∀ {g₀ g₁ g₂ as₁ as₂ bs₁ bs₂},
      AltsExchRel g₀ g₁ as₁ as₂ → AltsExchRel g₁ g₂ bs₁ bs₂ →
      AltsExchRel g₀ g₂ (as₁ ++ bs₁) (as₂ ++ bs₂)
  | _, _, _, _, _, _, _, .nil, hb => hb
  | _, _, _, _, _, _, _, .ctor h1 h2, hb => .ctor h1 (h2.append hb)
  | _, _, _, _, _, _, _, .default h1 h2, hb => .default h1 (h2.append hb)

private theorem AltsExchRel.length :
    ∀ {g g' as as'}, AltsExchRel g g' as as' → as'.length = as.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .ctor _ h2 | _, _, _, _, .default _ h2 => congrArg (· + 1) h2.length

private theorem optionExchRel_refl {g : NameGenerator} (o : Option (Code .impure)) :
    OptionExchRel g g o o := by
  cases o with
  | none => trivial
  | some _ => exact .refl

private theorem exchStep_fap_lhs_rhs {arr decl k' out}
    (hstep : ExchStep arr (.let decl k') out) :
    (∃ f args h1, decl.value = .fap f args h1) ∧
    (∃ d2 k2 f2 args2 h2, out = .let d2 k2 ∧ d2.value = .fap f2 args2 h2) := by
  generalize hEq : Code.let decl k' = lhs at hstep
  cases hstep with
  | plain hget _ _ => cases hEq; exact ⟨⟨_, _, _, hget⟩, ⟨_, _, _, _, _, rfl, rfl⟩⟩
  | placeholder hget _ _ _ _ => cases hEq; exact ⟨⟨_, _, _, hget⟩, ⟨_, _, _, _, _, rfl, rfl⟩⟩

private theorem refFieldStep_lhs_rhs {idx decl k' out}
    (hstep : RefFieldStep idx (.let decl k') out) :
    (∃ f args h1, decl.value = .fap f args h1) ∧
    (∃ d2 k2 lv, out = .let d2 k2 ∧ d2.value = .lit lv) := by
  generalize hEq : Code.let decl k' = lhs at hstep
  cases hstep with
  | mk hread _ => cases hEq; exact ⟨⟨_, _, _, hread⟩, ⟨_, _, _, rfl, rfl⟩⟩

private theorem borrowDiscr_project_drop_irrel
    {root : FVarId} {dropChk : Bool} {b₁ b₂ : Code .impure} {h₁ h₂}
    {discr x : FVarId} (c : Code .impure) :
    borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) discr x c =
    borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) discr x c := by
  match c with
  | .let d k =>
    unfold borrowDiscr?.project
    cases d.value with
    | oproj i y h0 =>
      simp only [Option.bind_eq_bind, guard, Option.pure_def]
      split
      · simp only [Option.bind_some]
        have ih := borrowDiscr_project_drop_irrel (root := root) (dropChk := dropChk)
          (b₁ := b₁) (b₂ := b₂) (h₁ := h₁) (h₂ := h₂) (discr := discr) (x := d.fvarId) k
        cases k with
        | inc field n chk pers k' hinc =>
          cases pers
          · cases k' with
            | dec z m dchk dpers dobjs? rest hdec =>
              cases m with
              | zero => simp only [ih]
              | succ m =>
                cases m with
                | zero =>
                  cases dpers
                  · simp only [Nat.zero_add]; split <;> simp [Code.updateCont!]
                  · simp only [ih]
                | succ m => simp only [ih]
            | _ => simp only [ih]
          · simp only [ih]
        | _ => simp only [ih]
      · rfl
    | _ => rfl
  | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .returnValues .. | .unreach ..
  | .oset .. | .uset .. | .sset .. | .setTag .. | .inc .. | .dec .. | .del ..
  | .letValues .. =>
    simp [borrowDiscr?.project]
termination_by sizeOf c

theorem ExchRel.borrowDiscr_project
    {root : FVarId} {dropChk : Bool} {b₁ b₂ : Code .impure} {h₁ h₂}
    {discr x : FVarId} :
    ∀ {g g' : NameGenerator} {c₁ c₂ : Code .impure},
      ExchRel g g' c₁ c₂ →
      OptionExchRel g g'
        (borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) discr x c₁)
        (borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) discr x c₂)
  | _, _, c, _, .refl => by
    rw [borrowDiscr_project_drop_irrel (b₁ := b₁) (b₂ := b₂) c]
    exact optionExchRel_refl _
  | _, _, _, _, .letExch _ hstep => by
    obtain ⟨⟨_, _, _, hget⟩, ⟨_, _, _, _, _, rfl, hf2⟩⟩ := exchStep_fap_lhs_rhs hstep
    unfold borrowDiscr?.project
    simp only [hget, hf2]
    trivial
  | _, _, _, _, .letRefField _ hstep => by
    obtain ⟨⟨_, _, _, hread⟩, ⟨_, _, _, rfl, hlit⟩⟩ := refFieldStep_lhs_rhs hstep
    unfold borrowDiscr?.project
    simp only [hread, hlit]
    trivial
  | _, _, _, _, .letValues _ | _, _, _, _, .jp _ _ | _, _, _, _, .cases _ | _, _, _, _, .inc _
  | _, _, _, _, .dec _ | _, _, _, _, .del _ | _, _, _, _, .oset _
  | _, _, _, _, .uset _ | _, _, _, _, .sset _ | _, _, _, _, .setTag _ => by
    unfold borrowDiscr?.project
    trivial
  | _, _, _, _, .let_ (decl := d) (k := k₁) (k' := k₂) hk => by
    unfold borrowDiscr?.project
    cases hv : d.value with
    | oproj i y h0 =>
      simp only [Option.bind_eq_bind, guard, Option.pure_def]
      split
      · rename_i hyx
        simp only [Option.bind_some]
        cases hk with
        | refl =>
          have hirrel : borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) discr x (.let d k₁) =
              borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) discr x (.let d k₁) :=
            borrowDiscr_project_drop_irrel _
          unfold borrowDiscr?.project at hirrel
          simp only [hv, Option.bind_eq_bind, guard, Option.pure_def, hyx,
            ↓reduceIte, Option.bind_some] at hirrel
          rw [hirrel]
          exact optionExchRel_refl _
        | inc hr =>
          rename_i field n chk pers r₁ r₂ hinc
          cases pers
          · cases hr with
            | refl =>
              have hirrel : borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) discr x
                  (.let d (.inc field n chk false r₁ hinc)) =
                  borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) discr x
                  (.let d (.inc field n chk false r₁ hinc)) :=
                borrowDiscr_project_drop_irrel _
              unfold borrowDiscr?.project at hirrel
              simp only [hv, Option.bind_eq_bind, guard, Option.pure_def, hyx,
                ↓reduceIte, Option.bind_some] at hirrel
              rw [hirrel]
              exact optionExchRel_refl _
            | dec hrest =>
              rename_i z m dchk dpers dobjs? rest₁ rest₂ hdec
              cases m with
              | zero => simp only [borrowDiscr?.project, Option.bind_none]; trivial
              | succ m =>
                cases m with
                | succ _ => simp only [borrowDiscr?.project, Option.bind_none]; trivial
                | zero =>
                  cases dpers
                  · simp only [Nat.zero_add]
                    split
                    · simp only [Option.bind_some, Code.updateCont!]
                      exact .let_ (.inc (.dec hrest))
                    · simp only [failure, Alternative.failure, Option.bind_none]; trivial
                  · simp only [borrowDiscr?.project, Option.bind_none]; trivial
            | letExch _ hstep =>
              obtain ⟨-, ⟨_, _, _, _, _, rfl, -⟩⟩ := exchStep_fap_lhs_rhs hstep
              simp only [borrowDiscr?.project, Option.bind_none]; trivial
            | letRefField _ hstep =>
              obtain ⟨-, ⟨_, _, _, rfl, -⟩⟩ := refFieldStep_lhs_rhs hstep
              simp only [borrowDiscr?.project, Option.bind_none]; trivial
            | let_ _ | letValues _ | jp _ _ | cases _ | inc _ | del _ | oset _ | uset _ | sset _ | setTag _ =>
              simp only [borrowDiscr?.project, Option.bind_none]; trivial
          · simp only [borrowDiscr?.project, Option.bind_none]; trivial
        | @letExch _ _ decl₁ k₁' _ _ _ hstep =>
          obtain ⟨⟨_, _, _, hget⟩, ⟨d2, k2, _, _, _, rfl, hf2⟩⟩ := exchStep_fap_lhs_rhs hstep
          have h1' : borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) discr d.fvarId (.let decl₁ k₁') = none := by
            unfold borrowDiscr?.project; simp [hget]
          have h2' : borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) discr d.fvarId (.let d2 k2) = none := by
            unfold borrowDiscr?.project; simp [hf2]
          simp only [h1', h2', Option.bind_none]; trivial
        | @letRefField _ _ decl₁ k₁' _ _ _ hstep =>
          obtain ⟨⟨_, _, _, hread⟩, ⟨d2, k2, _, rfl, hlit⟩⟩ := refFieldStep_lhs_rhs hstep
          have h1' : borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) discr d.fvarId (.let decl₁ k₁') = none := by
            unfold borrowDiscr?.project; simp [hread]
          have h2' : borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) discr d.fvarId (.let d2 k2) = none := by
            unfold borrowDiscr?.project; simp [hlit]
          simp only [h1', h2', Option.bind_none]; trivial
        | @let_ _ _ decl₁ k₁' k₂' hk' =>
          have ih := ExchRel.borrowDiscr_project (root := root) (dropChk := dropChk)
            (b₁ := b₁) (b₂ := b₂) (h₁ := h₁) (h₂ := h₂) (discr := discr) (x := d.fvarId)
            (ExchRel.let_ (decl := decl₁) hk')
          cases h1' : borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) discr d.fvarId (.let decl₁ k₁') <;>
            cases h2' : borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) discr d.fvarId (.let decl₁ k₂') <;>
            simp only [h1', h2', OptionExchRel, Option.bind_none, Option.bind_some] at ih ⊢
          exact .let_ ih
        | letValues _ | jp _ _ | cases _ | dec _ | del _ | oset _ | uset _ | sset _ | setTag _ =>
          simp only [borrowDiscr?.project, Option.bind_none]; trivial
      · trivial
    | _ => trivial

private def OptionAltsExchRel (g g' : NameGenerator) :
    Option (Array (Alt .impure)) → Option (Array (Alt .impure)) → Prop
  | none, none => True
  | some as₁, some as₂ => AltsExchRel g g' as₁.toList as₂.toList
  | _, _ => False

private theorem altsExchRel_borrowDiscr_forIn
    {root : FVarId} {dropChk : Bool} {b₁ b₂ : Code .impure} {h₁ h₂} {x : FVarId} :
    ∀ {g₀ g₁ g₂ : NameGenerator} {as₁ as₂ : List (Alt .impure)} {acc₁ acc₂ : Array (Alt .impure)},
      AltsExchRel g₀ g₁ acc₁.toList acc₂.toList →
      AltsExchRel g₁ g₂ as₁ as₂ →
      OptionAltsExchRel g₀ g₂
        (forIn (m := Option) as₁ acc₁ fun alt r =>
          match alt with
          | .ctorAlt i arm _ =>
            if i.isScalar = true then
              some (ForInStep.yield (r.push (alt.updateCode ((Code.dec root 1 dropChk false none b₁ h₁).updateCont! arm))))
            else
              (borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) x x arm).bind fun arm' =>
                some (ForInStep.yield (r.push (alt.updateCode arm')))
          | _ => none)
        (forIn (m := Option) as₂ acc₂ fun alt r =>
          match alt with
          | .ctorAlt i arm _ =>
            if i.isScalar = true then
              some (ForInStep.yield (r.push (alt.updateCode ((Code.dec root 1 dropChk false none b₂ h₂).updateCont! arm))))
            else
              (borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) x x arm).bind fun arm' =>
                some (ForInStep.yield (r.push (alt.updateCode arm')))
          | _ => none)
  | _, _, _, _, _, _, _, hacc, .nil => by
    simp only [List.forIn_nil, pure]
    exact hacc
  | _, _, _, _, _, acc₁, acc₂, hacc, .ctor (info := info) (k := k₁) (k' := k₂) hk hrest => by
    simp only [List.forIn_cons, bind]
    by_cases hsc : info.isScalar = true
    · simp only [hsc, ↓reduceIte, Option.bind_some]
      refine altsExchRel_borrowDiscr_forIn (acc₁ := acc₁.push _) (acc₂ := acc₂.push _) ?_ hrest
      simp only [Array.toList_push, Alt.updateCode, Code.updateCont!]
      exact hacc.append (.ctor (.dec hk) .nil)
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
      have hp := ExchRel.borrowDiscr_project (root := root) (dropChk := dropChk)
        (b₁ := b₁) (b₂ := b₂) (h₁ := h₁) (h₂ := h₂) (discr := x) (x := x) hk
      cases h1' : borrowDiscr?.project (.dec root 1 dropChk false none b₁ h₁) x x k₁ <;>
        cases h2' : borrowDiscr?.project (.dec root 1 dropChk false none b₂ h₂) x x k₂ <;>
        simp only [h1', h2', OptionExchRel, Option.bind_none, Option.bind_some] at hp ⊢
      · exact hp
      · refine altsExchRel_borrowDiscr_forIn (acc₁ := acc₁.push _) (acc₂ := acc₂.push _) ?_ hrest
        simp only [Array.toList_push, Alt.updateCode]
        exact hacc.append (.ctor hp .nil)
  | _, _, _, _, _, _, _, _, .default _ _ => by
    simp only [List.forIn_cons, bind, Option.bind_none]
    trivial

theorem ExchRel.borrowDiscr_before {root x : FVarId} :
    ∀ {g g' : NameGenerator} {c₁ c₂ : Code .impure},
      ExchRel g g' c₁ c₂ →
      OptionExchRel g g' (borrowDiscr?.before root x c₁) (borrowDiscr?.before root x c₂)
  | _, _, _, _, .refl => optionExchRel_refl _
  | _, _, _, _, .letExch _ hstep => by
    obtain ⟨⟨_, _, _, hget⟩, ⟨_, _, _, _, _, rfl, hf2⟩⟩ := exchStep_fap_lhs_rhs hstep
    unfold borrowDiscr?.before; simp only [hget, hf2]; trivial
  | _, _, _, _, .letRefField _ hstep => by
    obtain ⟨⟨_, _, _, hread⟩, ⟨_, _, _, rfl, hlit⟩⟩ := refFieldStep_lhs_rhs hstep
    unfold borrowDiscr?.before; simp only [hread, hlit]; trivial
  | _, _, _, _, .let_ (decl := d) (k := k₁) (k' := k₂) hk => by
    unfold borrowDiscr?.before
    cases d.value with
    | oproj i y h0 =>
      simp only [Option.bind_eq_bind, guard, Option.pure_def]
      split
      · simp only [Option.bind_some]
        have ih := ExchRel.borrowDiscr_before (root := root) (x := d.fvarId) hk
        cases h1' : borrowDiscr?.before root d.fvarId k₁ <;>
          cases h2' : borrowDiscr?.before root d.fvarId k₂ <;>
          simp only [h1', h2', OptionExchRel, Option.bind_none, Option.bind_some] at ih ⊢
        simp only [Code.updateCont!]
        exact .let_ ih
      · trivial
    | _ => trivial
  | _, _, _, _, .inc (x := y) (n := n) (chk := chk) (p := pers) (h := hinc) hd => by
    cases n with
    | zero => unfold borrowDiscr?.before; trivial
    | succ n =>
      cases n with
      | succ _ => unfold borrowDiscr?.before; trivial
      | zero =>
        cases pers
        · cases hd with
          | refl => exact optionExchRel_refl _
          | @dec _ _ z m dropChk dpers dobjs? _ _ hdec hb =>
            cases m with
            | zero => unfold borrowDiscr?.before; trivial
            | succ m =>
              cases m with
              | succ _ => unfold borrowDiscr?.before; trivial
              | zero =>
                cases dpers
                · cases dobjs? with
                  | some _ => unfold borrowDiscr?.before; trivial
                  | none =>
                    cases hb with
                    | refl => exact optionExchRel_refl _
                    | @cases _ _ cs alts₂ halts =>
                      unfold borrowDiscr?.before
                      have hcs_discr : (cs.updateAlts alts₂).discr = cs.discr := by rcases cs with ⟨_, _, _, _⟩; rfl
                      have hcs_sz : (cs.updateAlts alts₂).alts.size = cs.alts.size := by
                        rcases cs with ⟨_, _, _, _⟩
                        exact halts.length
                      simp only [Nat.zero_add, Option.bind_eq_bind, guard, Option.pure_def, hcs_discr, hcs_sz]
                      split
                      · rename_i hg
                        simp only [Bool.and_eq_true, beq_iff_eq] at hg
                        obtain ⟨⟨⟨hyx, hzr⟩, -⟩, -⟩ := hg
                        subst hyx; subst hzr
                        simp only [Option.bind_some, Option.bind_none]
                        have hcs_alts : (cs.updateAlts alts₂).alts = alts₂ := by rcases cs with ⟨_, _, _, _⟩; rfl
                        rw [hcs_alts, ← Array.forIn_toList, ← Array.forIn_toList]
                        have hloop := altsExchRel_borrowDiscr_forIn (root := z) (dropChk := dropChk)
                          (b₁ := .cases cs) (b₂ := .cases (cs.updateAlts alts₂)) (h₁ := hdec) (h₂ := hdec)
                          (x := y) (acc₁ := #[]) (acc₂ := #[]) .nil halts
                        have hfn_eq : ∀ (b : Code .impure)
                            (f : Alt .impure → Array (Alt .impure) → Option (ForInStep (Array (Alt .impure)))),
                            (∀ alt r, f alt r = match alt with
                              | .ctorAlt i arm _ =>
                                if i.isScalar = true then
                                  some (ForInStep.yield (r.push (alt.updateCode
                                    ((Code.dec z 1 dropChk false none b hdec).updateCont! arm))))
                                else
                                  (borrowDiscr?.project
                                    (.dec z 1 dropChk false none b hdec) y y arm).bind fun arm' =>
                                    some (ForInStep.yield (r.push (alt.updateCode arm')))
                              | _ => none) →
                            ∀ (xs : List (Alt .impure)), forIn (m := Option) xs #[] f =
                              forIn (m := Option) xs #[] (fun (alt : Alt .impure) r =>
                                match alt with
                                | .ctorAlt i arm _ =>
                                  if i.isScalar = true then
                                    some (ForInStep.yield (r.push (alt.updateCode
                                      ((Code.dec z 1 dropChk false none b hdec).updateCont! arm))))
                                  else
                                    (borrowDiscr?.project
                                      (.dec z 1 dropChk false none b hdec) y y arm).bind fun arm' =>
                                      some (ForInStep.yield (r.push (alt.updateCode arm')))
                                | _ => none) :=
                          fun _ _ hf xs => congrArg (forIn (m := Option) xs #[]) (funext fun alt => funext fun r => hf alt r)
                        rw [hfn_eq (.cases cs) _ (fun alt r => by
                              cases alt with
                              | ctorAlt _ _ _ => rfl
                              | default _ => rfl
                              | alt _ _ _ h => nomatch h) cs.alts.toList,
                            hfn_eq (.cases (cs.updateAlts alts₂)) _ (fun alt r => by
                              cases alt with
                              | ctorAlt _ _ _ => rfl
                              | default _ => rfl
                              | alt _ _ _ h => nomatch h) alts₂.toList]
                        generalize (forIn (m := Option) cs.alts.toList #[] fun alt r =>
                          match alt with
                          | .ctorAlt i arm _ =>
                            if i.isScalar = true then
                              some (ForInStep.yield (r.push (alt.updateCode
                                ((Code.dec z 1 dropChk false none (.cases cs) hdec).updateCont! arm))))
                            else
                              (borrowDiscr?.project
                                (.dec z 1 dropChk false none (.cases cs) hdec) y y arm).bind fun arm' =>
                                some (ForInStep.yield (r.push (alt.updateCode arm')))
                          | _ => none) = r1 at hloop ⊢
                        generalize (forIn (m := Option) alts₂.toList #[] fun alt r =>
                          match alt with
                          | .ctorAlt i arm _ =>
                            if i.isScalar = true then
                              some (ForInStep.yield (r.push (alt.updateCode
                                ((Code.dec z 1 dropChk false none (.cases (cs.updateAlts alts₂)) hdec).updateCont! arm))))
                            else
                              (borrowDiscr?.project
                                (.dec z 1 dropChk false none (.cases (cs.updateAlts alts₂)) hdec) y y arm).bind fun arm' =>
                                some (ForInStep.yield (r.push (alt.updateCode arm')))
                          | _ => none) = r2 at hloop ⊢
                        cases r1 with
                        | none =>
                          cases r2 with
                          | none => simp only [Option.bind_none]; trivial
                          | some _ => exact False.elim hloop
                        | some res₁ =>
                          cases r2 with
                          | none => exact False.elim hloop
                          | some res₂ =>
                            simp only [OptionAltsExchRel, Option.bind_some, OptionExchRel,
                              Code.updateAlts!] at hloop ⊢
                            have hupd_eq : (cs.updateAlts alts₂).updateAlts res₂ = cs.updateAlts res₂ := by
                              rcases cs with ⟨_, _, _, _⟩; rfl
                            rw [hupd_eq]
                            have hupd_eq1 : cs.updateAlts res₂ = (cs.updateAlts res₁).updateAlts res₂ := by
                              rcases cs with ⟨_, _, _, _⟩; rfl
                            have halts_eq : (cs.updateAlts res₁).alts = res₁ := by
                              rcases cs with ⟨_, _, _, _⟩; rfl
                            have hc := ExchRel.cases (c := cs.updateAlts res₁) (alts' := res₂) (by
                              rw [halts_eq]; exact hloop)
                            rwa [← hupd_eq1] at hc
                      · trivial
                    | letExch _ hstep =>
                      obtain ⟨-, ⟨_, _, _, _, _, rfl, -⟩⟩ := exchStep_fap_lhs_rhs hstep
                      unfold borrowDiscr?.before; trivial
                    | letRefField _ hstep =>
                      obtain ⟨-, ⟨_, _, _, rfl, -⟩⟩ := refFieldStep_lhs_rhs hstep
                      unfold borrowDiscr?.before; trivial
                    | let_ _ | letValues _ | jp _ _ | inc _ | dec _ | del _ | oset _ | uset _ | sset _ | setTag _ =>
                      unfold borrowDiscr?.before; trivial
                · unfold borrowDiscr?.before; trivial
          | letExch _ hstep =>
            obtain ⟨-, ⟨_, _, _, _, _, rfl, -⟩⟩ := exchStep_fap_lhs_rhs hstep
            unfold borrowDiscr?.before; trivial
          | letRefField _ hstep =>
            obtain ⟨-, ⟨_, _, _, rfl, -⟩⟩ := refFieldStep_lhs_rhs hstep
            unfold borrowDiscr?.before; trivial
          | let_ _ | letValues _ | jp _ _ | cases _ | inc _ | del _ | oset _ | uset _ | sset _ | setTag _ =>
            unfold borrowDiscr?.before; trivial
        · unfold borrowDiscr?.before; trivial
  | _, _, _, _, .letValues _ | _, _, _, _, .jp _ _ | _, _, _, _, .cases _ | _, _, _, _, .dec _
  | _, _, _, _, .del _ | _, _, _, _, .oset _ | _, _, _, _, .uset _ | _, _, _, _, .sset _
  | _, _, _, _, .setTag _ => by
    unfold borrowDiscr?.before; trivial

theorem ExchRel.borrowDiscr {g g' : NameGenerator} {decl : LetDecl .impure}
    {k₁ k₂ : Code .impure} (h : ExchRel g g' k₁ k₂) :
    ExchRel g g' ((borrowDiscr? decl k₁).getD k₁) ((borrowDiscr? decl k₂).getD k₂) := by
  unfold borrowDiscr?
  cases decl.value with
  | oproj i root h1 =>
    have hb := h.borrowDiscr_before (root := root) (x := decl.fvarId)
    cases h1' : borrowDiscr?.before root decl.fvarId k₁ <;>
      cases h2' : borrowDiscr?.before root decl.fvarId k₂ <;>
      simp only [h1', h2', OptionExchRel, Option.getD_none, Option.getD_some] at hb ⊢
    · exact h
    · exact hb
  | _ => exact h

/-! ## Top-level theorem for `DeclsExchRel` -/

theorem DeclsExchRel.correct
    {d d' : Array (Decl .impure)} {s s' : CompilerM.State}
    (hrel : DeclsExchRel s.ngen s'.ngen d.toList d'.toList)
    (hst : StoreEq s s')
    (hwf : Decls.WF d)
    (htk : ∀ x ∈ d, Decl.ImpureTypesKnown x)
    (hib : ∀ x ∈ d, Decl.IndicesInBounds x)
    (hdd : ∀ x ∈ d, Decl.DecsDead x)
    (hng : ∀ x ∈ d, NGenFresh s.ngen x) :
    Decls.WF d' ∧
    (∀ x ∈ d', Decl.ImpureTypesKnown x) ∧
    (∀ x ∈ d', Decl.IndicesInBounds x) ∧
    (∀ x ∈ d', Decl.DecsDead x) ∧
    StoreEq s s' ∧
    NGLe s.ngen s'.ngen ∧
    (∀ x ∈ d', NGenFresh s'.ngen x) ∧
    d'.toList.map (fun x => (x.name, x.params, x.type)) =
      d.toList.map (fun x => (x.name, x.params, x.type)) ∧
    (∀ x ∈ d, ∃ x' ∈ d', x'.name = x.name) ∧
    (BuiltinSigsAgree s.impureSigs →
      (∀ f ∈ builtinNames, s.resultLayouts[f]? = none) →
      ∀ Δ₀, HeapSpecMono (Δ₀ ``ST.Prim.Ref.get) →
        Heap.ModuleOk s.sigs (Heap.Env.withBuiltins Δ₀) d →
          Heap.ModuleOk s.sigs (Heap.Env.withBuiltins Δ₀) d') := by
  refine ⟨?_, ?_, ?_, ?_, hst, hrel.ngle, ?_, hrel.sigs, ?_, ?_⟩
  · refine ⟨by rw [hrel.names]; exact hwf.namesNodup, fun x' hx' => ?_⟩
    obtain ⟨g₁, g₂, x, hx, hle1, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
    have hxd : x ∈ d := Array.mem_toList_iff.1 hx
    exact hr.wf (hwf.decls x hxd) (NGenFresh.mono (hng x hxd) hle1) (hdd x hxd)
  · intro x' hx'
    obtain ⟨_, _, x, hx, _, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
    exact hr.impureTypesKnown (htk x (Array.mem_toList_iff.1 hx))
  · intro x' hx'
    obtain ⟨_, _, x, hx, _, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
    exact hr.indicesInBounds (hib x (Array.mem_toList_iff.1 hx))
  · intro x' hx'
    obtain ⟨_, _, x, hx, _, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
    exact hr.decsDead (hdd x (Array.mem_toList_iff.1 hx))
  · intro x' hx'
    obtain ⟨g₁, g₂, x, hx, hle1, hle2, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
    have hxd : x ∈ d := Array.mem_toList_iff.1 hx
    exact NGenFresh.mono (hr.ngenFresh (NGenFresh.mono (hng x hxd) hle1)) hle2
  · intro x hx
    obtain ⟨x', hx', hn⟩ := hrel.mem_left (Array.mem_toList_iff.2 hx)
    exact ⟨x', Array.mem_toList_iff.1 hx', hn⟩
  · intro hS hRL Δ₀ hMono hok
    have hmap : ∀ f ∈ builtinNames,
        s.sigs f = (s.impureSigs[f]?).map fun signature => ⟨signature, none⟩ := by
      intro f hf
      simp only [CompilerM.StateModel.sigs, hRL f hf]
      cases s.impureSigs[f]? <;> rfl
    refine ⟨fun x' hx' args t σ Q hΔ => ?_, fun x' hx' => ?_⟩
    · obtain ⟨g₁, g₂, x, hx, hle1, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
      have hxd : x ∈ d := Array.mem_toList_iff.1 hx
      have hwp := hok.1 x hxd args t σ Q (hr.name ▸ hΔ)
      exact hr.heapWp hS hmap hMono (hwf.decls x hxd) (NGenFresh.mono (hng x hxd) hle1)
        (hib x hxd) (hdd x hxd) hwp
    · obtain ⟨_, _, x, hx, _, _, hr⟩ := hrel.mem_right (Array.mem_toList_iff.2 hx')
      obtain ⟨sig, hs, hag⟩ := hok.2 x (Array.mem_toList_iff.1 hx)
      exact ⟨sig, hr.name ▸ hs, hr.type ▸ hag.1, hr.params ▸ hag.2.1, hr.params ▸ hag.2.2⟩

end Lean.Compiler.LCNF.CoalSpec
