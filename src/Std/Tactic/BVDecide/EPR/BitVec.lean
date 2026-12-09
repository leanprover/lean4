/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module
prelude
public import Init.Data.RArray
public import Init.Data.List.Basic
public import Std.Data.HashMap.Basic
import Init.Data.List.Find
import Init.Data.Nat.Order
import Init.Data.BitVec
import Init.ByCases
meta import Init.Data.List.Control
meta import Init.Data.Repr
meta import Init.Data.String.Defs
meta import Init.Data.Range.Polymorphic.PRange
meta import Init.Data.Range.Polymorphic.Iterators
meta import Init.Data.Range.Polymorphic.Nat
meta import Init.Data.Range

/-!
This module contains auxiliary declarations for defining the EPR to `BitVec` encoding. The key
entrypoints are:
- `toBvAux` for encoding individual constants and in particular equality into BitVec
- `InImage` for encoding quantifiers over a sort as quantifiers over BitVec
- the various `toBvPredₙ` for encoding predicates of arity `n` into BitVec
- the various `toBvFunₙ` for encoding functions of arity `n` between sorts into BitVec
-/

namespace Std.Tactic.BVDecide.EPR.BitVec

open Classical in
/--
The translation from a sort of type `α` with elements in `elem` into `BitVec`.
-/
public noncomputable def toBvAux {α : Type u} {w : Nat} (elems : List α) (x : α) : BitVec w :=
  BitVec.ofNat w (elems.idxOf x)

open Classical in
theorem toNat_toBvAux {α : Type u} {w : Nat} {elems : List α} (h : elems.length < 2 ^ w) (x : α) :
    (toBvAux elems x : BitVec w).toNat = elems.idxOf x := by
  simp [toBvAux, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt List.idxOf_le_length h)]

open Classical in
theorem toBvAux_lt_ofNatLT_length_of_mem {w : Nat} {elems : List α}
    (h : elems.length < 2 ^ w) {x : α} (hx : x ∈ elems) :
    toBvAux elems x < BitVec.ofNatLT elems.length h := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNatLT, toNat_toBvAux h]
  exact List.idxOf_lt_length_of_mem hx

/--
This is the bound used for the BitVec representation of each sort element to achieve a basic, sound
encoding. Every element is bound by the overall size `n` of its sort.
-/
public theorem toBvAux_lt_ofNat_length_of_mem {α : Type u} {w : Nat} {elems : List α} {n : Nat}
    (h : elems.length < 2 ^ w) (hn : elems.length = n) {x : α} (hx : x ∈ elems) :
    toBvAux elems x < BitVec.ofNat w n := by
  subst hn
  have := toBvAux_lt_ofNatLT_length_of_mem h hx
  simpa [BitVec.ofNatLT_eq_ofNat] using this

public theorem length_append_eq {α : Type u} (l₁ l₂ : List α) {n₁ n₂ n : Nat}
    (h₁ : l₁.length = n₁) (h₂ : l₂.length = n₂) (h : n₁ + n₂ = n) :
    (List.append l₁ l₂).length = n := by
  subst h₁ h₂ h
  simp

public theorem length_lt_of_length_eq {α : Type u} {l : List α} {n w : Nat} (hl : l.length = n)
    (h : n < 2 ^ w) : l.length < 2 ^ w :=
  hl ▸ h

public theorem mem_append_left' {α : Type u} (l₁ l₂ : List α) (x : α) (h : x ∈ l₁) :
    x ∈ List.append l₁ l₂ :=
  List.mem_append_left l₂ h

public theorem mem_append_right' {α : Type u} (l₁ l₂ : List α) (x : α) (h : x ∈ l₂) :
    x ∈ List.append l₁ l₂ :=
  List.mem_append_right l₁ h

public theorem getElem?_append_left' {α : Type u} (l₁ l₂ : List α) (i : Nat) (x : α)
    (h : l₁[i]? = some x) : (List.append l₁ l₂)[i]? = some x := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  simpa [List.getElem?_append_left hi] using h

public theorem getElem?_append_right' {α : Type u} (l₁ l₂ : List α) (n i k : Nat) (x : α)
    (hn : l₁.length = n) (hk : n + i = k) (h : l₂[i]? = some x) :
    (List.append l₁ l₂)[k]? = some x := by
  subst hn hk
  simpa [List.getElem?_append_right] using h

public theorem length_map_eq {α : Type u} {β : Type v} (f : α → β) (l : List α) {n : Nat}
    (h : l.length = n) : (List.map f l).length = n := by
  simp [h]

public theorem length_flatMap_eq {α : Type u} {β : Type v} (f : α → List β) (l : List α)
    {n m k : Nat} (h₁ : l.length = n) (h₂ : ∀ x, (f x).length = m) (h : n * m = k) :
    (List.flatMap f l).length = k := by
  subst h₁ h
  induction l with
  | nil => simp
  | cons x xs ih => simp [h₂, ih, Nat.succ_mul, Nat.add_comm]

public theorem mem_map_of_mem' {α : Type u} {β : Type v} (f : α → β) (l : List α) (x : α)
    (h : x ∈ l) : f x ∈ List.map f l :=
  List.mem_map_of_mem h

public theorem mem_flatMap_of_mem' {α : Type u} {β : Type v} (f : α → List β) (l : List α) (x : α)
    (y : β) (hx : x ∈ l) (hy : y ∈ f x) : y ∈ List.flatMap f l :=
  List.mem_flatMap_of_mem hx hy

/--
`v` is the encoding of an element of `elems`.
-/
public def InImage {α : Type u} {w : Nat} (elems : List α) (v : BitVec w) : Prop :=
  ∃ x, x ∈ elems ∧ toBvAux elems x = v

public theorem inImage_toBvAux {α : Type u} {w : Nat} (elems : List α) (x : α) (hx : x ∈ elems) :
    InImage elems (toBvAux elems x : BitVec w) :=
  ⟨x, hx, rfl⟩

/--
The encodings of the elements of a sort with elements `elems` of size `n` are below `n`.
-/
public theorem ult_of_inImage {α : Type u} {w : Nat} (elems : List α) (h : elems.length < 2 ^ w)
    (n : Nat) (hn : elems.length = n) (v : BitVec w) (hv : InImage elems v) :
    v.ult (BitVec.ofNat w n) = true := by
  let ⟨x, hx, heq⟩ := hv
  subst heq
  have := toBvAux_lt_ofNat_length_of_mem h hn hx
  simpa [BitVec.lt_def, BitVec.ult] using this

open Classical in
/--
Instead of bounding each element by the overall size of the sort we can use the first half of
Paradox style symmetry breaking by saying:
```
α₀ ≤ 0
α₁ ≤ 1
α₂ ≤ 2
...
```
-/
public theorem toBvAux_le_ofNat_of_getElem?_eq_some {α : Type u} {w : Nat} {elems : List α}
    (h : elems.length < 2 ^ w) {x : α} {i : Nat} (hx : elems[i]? = some x) :
    toBvAux elems x ≤ BitVec.ofNat w i := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hx
  have hi' : i < 2 ^ w := Nat.lt_trans hi h
  simp only [BitVec.le_def, toNat_toBvAux h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi']
  subst hx
  apply Classical.byContradiction
  intro hc
  have hlt : i < elems.idxOf elems[i] := Nat.lt_of_not_le hc
  have := List.not_of_lt_findIdx hlt
  simp at this

open Classical in
/--
As an additional level of symmetry breaking we can say that given a sort represented as a list
`[α₀, α₁, ...]` if `αᵢ` is not at index `i` (i.e. equal to some `αₙ` for `n  < i`) then no sort
member can have the BitVec representation `i`.
-/
public theorem toBvAux_ne_of_toBvAux_lt {α : Type u} {w : Nat} {elems : List α}
    (h : elems.length < 2 ^ w)
    {x : α} {i : Nat} (hx : elems[i]? = some x) (y : α) :
    toBvAux elems x < BitVec.ofNat w i → toBvAux elems y ≠ BitVec.ofNat w i := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hx
  intro h1 h2
  have hi' : i < 2 ^ w := Nat.lt_trans hi h
  simp only [BitVec.lt_def, ← BitVec.toNat_inj, toNat_toBvAux h, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi'] at h1 h2
  have hy' : y ∈ elems := by
    apply Classical.byContradiction
    intro hn
    rw [List.idxOf_eq_length hn] at h2
    exact Nat.lt_irrefl _ (h2 ▸ hi)
  have e := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy')
  simp only [h2] at e
  have hxy : x = y := hx.symm.trans e
  subst hxy
  exact Nat.ne_of_lt h1 h2

/--
The left inverse of `toBvAux`.
-/
public def toSortAux {α : Type u} {w : Nat} (elems : List α) (default : α) (x : BitVec w) : α :=
  elems.getD x.toNat default

open Classical in
public theorem toSortAux_toBvAux_eq_of_mem {α : Type u} {w : Nat} (elems : List α)
    (h : elems.length < 2 ^ w) (default : α) {x : α} (hx : x ∈ elems) :
    toSortAux elems default (toBvAux elems x : BitVec w) = x := by
  unfold toSortAux
  simp [toNat_toBvAux h, List.getElem_idxOf,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx)]

theorem toBvAux_toSortAux_eq_of_inImage {α : Type u} {w : Nat} (elems : List α)
    (h : elems.length < 2 ^ w) (default : α) {v : BitVec w} (hv : InImage elems v) :
    toBvAux elems (toSortAux elems default v) = v := by
  rcases hv with ⟨va, hva, heq⟩
  rw [← heq]
  rw [toSortAux_toBvAux_eq_of_mem _ h _ hva]

public theorem eq_eq_of_toSortAux_eq {α : Type u} {w : Nat} (elems : List α)
    (h : elems.length < 2 ^ w) (default : α) (x y : α) (bvx bvy : BitVec w)
    (hx : toSortAux elems default bvx = x) (hy : toSortAux elems default bvy = y)
    (hix : InImage elems bvx) (hiy : InImage elems bvy) :
    (x = y) = (bvx = bvy) := by
  subst hx hy
  apply propext
  constructor
  · intro heq
    rcases hix with ⟨hvx, hvx1, hvx2⟩
    rcases hiy with ⟨hvy, hvy1, hvy2⟩
    rw [← hvx2, ← hvy2, toSortAux_toBvAux_eq_of_mem _ h _ hvx1, toSortAux_toBvAux_eq_of_mem _ h _ hvy1] at heq
    rw [← hvx2, ← hvy2, heq]
  · intro heq
    rw [heq]

meta def toBvPredNames (kind : String) (n : Nat) : Lean.Name × Lean.Name :=
  let pred := Lean.Name.mkSimple ("toBvPred" ++ kind ++ n.toSubscriptString)
  (pred, pred.appendAfter "_eq_of_toSortAux_eq")

/-
This macro generates for an arity `n` the following declarations:
- `toBvPredPropₙ` which can be used to encode an `n`-ary predicate `p : α₁ → ... → αₙ → Prop`
  to an `n`-ary BitVec predicate: `p' : BitVec w₁ → ... → BitVec wₙ → Bool`
- `toBvPredPropₙ_eq_of_toSortAux_eq` which states that we can replace an application
  `p x₁ ... xₙ` with `p' bv₁ ... bvₙ = true` for `BitVec`s `bvᵢ` that decode to `xᵢ`.
- the same but with `toBvPredBool` for predicates into `Bool`.
-/

open Lean in
set_option hygiene false in
local macro "declare_bv_pred" n:num : command => do
  let n := n.getNat
  let idx (base : String) (i : Nat) : Ident :=
    mkIdent <| Name.mkSimple (base ++ i.toSubscriptString)
  let (propPredName, propThmName) := toBvPredNames "Prop" n
  let (propPredName, propThmName) := (mkIdent propPredName, mkIdent propThmName)
  let (boolPredName, boolThmName) := toBvPredNames "Bool" n
  let (boolPredName, boolThmName) := (mkIdent boolPredName, mkIdent boolThmName)
  let mut defBinders : TSyntaxArray `Lean.Parser.Term.bracketedBinder := #[]
  let mut xBinders : TSyntaxArray `Lean.Parser.Term.bracketedBinder := #[]
  let mut sorts : Array Term := #[]
  let mut predArgs : Array Term := #[]
  let mut bvBinders : TSyntaxArray `Lean.Parser.Term.bracketedBinder := #[]
  let mut sortArgs : Array Term := #[]
  let mut xs : Array Ident := #[]
  let mut bvArgs : Array Term := #[]
  for i in 1...=n do
    let (α, w, elems, default) := (idx "α" i, idx "w" i, idx "elems" i, idx "default" i)
    let (x, hx, bv) := (idx "x" i, idx "hx" i, idx "bv" i)
    let u : TSyntax `level := ⟨idx "u" i⟩
    defBinders := defBinders ++ #[
      ← `(bracketedBinder| {$α : Type $u}), ← `(bracketedBinder| {$w : Nat}),
      ← `(bracketedBinder| ($elems : List $α)), ← `(bracketedBinder| ($default : $α))]
    xBinders := xBinders ++ #[
      ← `(bracketedBinder| ($x : $α)), ← `(bracketedBinder| ($bv : BitVec $w)),
      ← `(bracketedBinder| ($hx : toSortAux $elems $default $bv = $x))]
    sorts := sorts.push α
    predArgs := predArgs ++ #[elems, default]
    bvBinders := bvBinders.push <| ← `(bracketedBinder| ($bv : BitVec $w))
    sortArgs := sortArgs.push <| ← `(toSortAux $elems $default $bv)
    xs := xs.push x
    bvArgs := bvArgs.push bv
  let propPredTy ← sorts.foldrM (fun s acc => `($s → $acc)) (← `(Prop))
  let boolPredTy ← sorts.foldrM (fun s acc => `($s → $acc)) (← `(Bool))
  `(
    public noncomputable def $propPredName $defBinders* (p : $propPredTy) $bvBinders* : Bool :=
      @decide (p $sortArgs*) (Classical.propDecidable _)

    public theorem $propThmName $defBinders* (p : $propPredTy) $xBinders* :
        (p $xs*) = ($propPredName $predArgs* p $bvArgs* = true) := by
      unfold $propPredName
      simp [*]

    public noncomputable def $boolPredName $defBinders* (p : $boolPredTy) $bvBinders* : Bool :=
      p $sortArgs*

    public theorem $boolThmName $defBinders* (p : $boolPredTy) $xBinders* :
        (p $xs*) = ($boolPredName $predArgs* p $bvArgs*) := by
      unfold $boolPredName
      simp [*]
  )

open Lean in
set_option hygiene false in
local macro "declare_bv_preds" maxArity:num : command => do
  let ns ← Macro.getCurrNamespace
  let mut cmds : Array Syntax := #[]
  let mut propArities : Array Term := #[]
  let mut propDecls : Array Term := #[]
  let mut boolArities : Array Term := #[]
  let mut boolDecls : Array Term := #[]
  for i in 1...=maxArity.getNat do
    cmds := cmds.push <| ← `(command| declare_bv_pred $(quote i):num)
    let (propPred, propThm) := toBvPredNames "Prop" i
    let (propPred, propThm) : Term × Term := (quote (ns ++ propPred), quote (ns ++ propThm))
    propArities := propArities.push <| ← `(($propPred, $(quote i):num))
    propDecls := propDecls.push <| ← `(($propPred, $propThm))
    let (boolPred, boolThm) := toBvPredNames "Bool" i
    let (boolPred, boolThm) : Term × Term := (quote (ns ++ boolPred), quote (ns ++ boolThm))
    boolArities := boolArities.push <| ← `(($boolPred, $(quote i):num))
    boolDecls := boolDecls.push <| ← `(($boolPred, $boolThm))
  let tables ← `(
    public def maxToBvPredArity : Nat := $maxArity

    public def toBvPredPropArity : Std.HashMap Lean.Name Nat := Std.HashMap.ofList [$propArities,*]

    public def toBvPredPropDecls : Array (Lean.Name × Lean.Name) := #[$propDecls,*]

    public def toBvPredBoolArity : Std.HashMap Lean.Name Nat := Std.HashMap.ofList [$boolArities,*]

    public def toBvPredBoolDecls : Array (Lean.Name × Lean.Name) := #[$boolDecls,*]
  )
  return ⟨mkNullNode (cmds.push tables)⟩

declare_bv_preds 64

meta def toBvFunNames (n : Nat) : Lean.Name × Lean.Name × Lean.Name :=
  let f := "toBvFun" ++ n.toSubscriptString
  (.mkSimple f, .mkSimple ("toSortAux_" ++ f ++ "_eq"), .mkSimple ("inImage_" ++ f))

/-
This macro generates for an arity `n` the following declarations:
- `toBvFunₙ` which can be used to encode an `n`-ary function `f : α₁ → ... → αₙ → β` between sorts
  to an `n`-ary BitVec function `f' : BitVec w₁ → ... → BitVec wₙ → BitVec w`
- `toSortAux_toBvFunₙ_eq` which states that `f' bv₁ ... bvₙ` decodes to `f x₁ ... xₙ` for `BitVec`s
  `bvᵢ` from the images of the encodings that decode to `xᵢ`, if `f` maps elements to elements.
- `inImage_toBvFunₙ` which states that `f'` maps encodings of elements to encodings of elements if
  `f` maps elements to elements.
-/

open Lean in
set_option hygiene false in
local macro "declare_bv_fun" n:num : command => do
  let n := n.getNat
  let idx (base : String) (i : Nat) : Ident :=
    mkIdent <| Name.mkSimple (base ++ i.toSubscriptString)
  let (funName, decName, imgName) := toBvFunNames n
  let (funName, decName, imgName) := (mkIdent funName, mkIdent decName, mkIdent imgName)
  let mut defBinders : TSyntaxArray `Lean.Parser.Term.bracketedBinder := #[]
  let mut thmBinders : TSyntaxArray `Lean.Parser.Term.bracketedBinder := #[]
  let mut imgBinders : TSyntaxArray `Lean.Parser.Term.bracketedBinder := #[]
  let mut decBinders : TSyntaxArray `Lean.Parser.Term.bracketedBinder := #[]
  let mut sorts : Array Term := #[]
  let mut funArgs : Array Term := #[]
  let mut bvBinders : TSyntaxArray `Lean.Parser.Term.bracketedBinder := #[]
  let mut sortArgs : Array Term := #[]
  let mut xs : Array Ident := #[]
  let mut xArgs : Array Term := #[]
  let mut bvs : Array Ident := #[]
  let mut destructs : Array (TSyntax `tactic) := #[]
  let mut yArgs : Array Term := #[]
  let mut decodes : Array (TSyntax `tactic) := #[]
  let mut xCancels : Array (TSyntax `tactic) := #[]
  let mut yCancels : Array (TSyntax `tactic) := #[]
  let mut closed : Array (Term → MacroM Term) := #[]
  for i in 1...=n do
    let (α, w, elems, default) := (idx "α" i, idx "w" i, idx "elems" i, idx "default" i)
    let (h, x, hx, bv, hbv, heq) := (idx "h" i, idx "x" i, idx "hx" i, idx "bv" i, idx "hbv" i, idx "heq" i)
    let (y, hy, hdec) := (idx "y" i, idx "hy" i, idx "hdec" i)
    let u : TSyntax `level := ⟨idx "u" i⟩
    defBinders := defBinders ++ #[
      ← `(bracketedBinder| {$α : Type $u}), ← `(bracketedBinder| {$w : Nat}),
      ← `(bracketedBinder| ($elems : List $α)), ← `(bracketedBinder| ($default : $α))]
    thmBinders := thmBinders ++ #[
      ← `(bracketedBinder| {$α : Type $u}), ← `(bracketedBinder| {$w : Nat}),
      ← `(bracketedBinder| ($elems : List $α)),
      ← `(bracketedBinder| ($h : List.length $elems < 2 ^ $w)),
      ← `(bracketedBinder| ($default : $α))]
    imgBinders := imgBinders.push <| ← `(bracketedBinder| ($hbv : InImage $elems $bv))
    decBinders := decBinders ++ #[
      ← `(bracketedBinder| ($x : $α)), ← `(bracketedBinder| ($bv : BitVec $w)),
      ← `(bracketedBinder| ($hdec : toSortAux $elems $default $bv = $x)),
      ← `(bracketedBinder| ($hbv : InImage $elems $bv))]
    sorts := sorts.push α
    funArgs := funArgs ++ #[elems, default]
    bvBinders := bvBinders.push <| ← `(bracketedBinder| ($bv : BitVec $w))
    sortArgs := sortArgs.push <| ← `(toSortAux $elems $default $bv)
    xs := xs.push x
    xArgs := xArgs ++ #[x, hx]
    bvs := bvs.push bv
    destructs := destructs.push <| ← `(tactic| let ⟨$x, $hx, $heq⟩ := $hbv)
    destructs := destructs.push <| ← `(tactic| subst $heq)
    xCancels := xCancels.push <| ←
      `(tactic| rw [toSortAux_toBvAux_eq_of_mem $elems $h $default $hx])
    yCancels := yCancels.push <| ←
      `(tactic| rw [toSortAux_toBvAux_eq_of_mem $elems $h $default $hy])
    yArgs := yArgs ++ #[y, hy]
    decodes := decodes.push <| ← `(tactic| let ⟨$y, $hy, $heq⟩ := $hbv)
    decodes := decodes.push <| ← `(tactic| subst $heq)
    decodes := decodes.push <| ←
      `(tactic| rw [toSortAux_toBvAux_eq_of_mem $elems $h $default $hy] at $hdec:ident)
    decodes := decodes.push <| ← `(tactic| subst $hdec)
    closed := closed.push fun body => `(∀ ($x : $α), $x ∈ $elems → $body)
  let funTy ← sorts.foldrM (fun s acc => `($s → $acc)) (← `(β))
  let closedTy ← closed.foldrM (fun mk acc => mk acc) (← `(f $xs* ∈ elems))
  `(
    public noncomputable def $funName $defBinders* {β : Type v} {w : Nat} (elems : List β)
        (f : $funTy) $bvBinders* : BitVec w :=
      toBvAux elems (f $sortArgs*)

    public theorem $decName $thmBinders* {β : Type v} {w : Nat} (elems : List β)
        (h : List.length elems < 2 ^ w) (default : β) (f : $funTy) (hf : $closedTy)
        $decBinders* :
        toSortAux elems default ($funName $funArgs* elems f $bvs* : BitVec w) = f $xs* := by
      $[$decodes]*
      (unfold $funName)
      $[$yCancels]*
      exact toSortAux_toBvAux_eq_of_mem elems h default (hf $yArgs*)

    public theorem $imgName $thmBinders* {β : Type v} {w : Nat} (elems : List β)
        (f : $funTy) (hf : $closedTy) $bvBinders* $imgBinders* :
        InImage elems ($funName $funArgs* elems f $bvs* : BitVec w) := by
      $[$destructs]*
      refine ⟨f $xs*, hf $xArgs*, ?_⟩
      (unfold $funName)
      $[$xCancels]*
  )

open Lean in
set_option hygiene false in
local macro "declare_bv_funs" maxArity:num : command => do
  let ns ← Macro.getCurrNamespace
  let mut cmds : Array Syntax := #[]
  let mut arities : Array Term := #[]
  let mut decls : Array Term := #[]
  for i in 1...=maxArity.getNat do
    cmds := cmds.push <| ← `(command| declare_bv_fun $(quote i):num)
    let (f, thm, img) := toBvFunNames i
    let (f, thm, img) : Term × Term × Term := (quote (ns ++ f), quote (ns ++ thm), quote (ns ++ img))
    arities := arities.push <| ← `(($f, $(quote i):num))
    decls := decls.push <| ← `(($f, $thm, $img))
  let tables ← `(
    public def maxToBvFunArity : Nat := $maxArity

    public def toBvFunArity : Std.HashMap Lean.Name Nat := Std.HashMap.ofList [$arities,*]

    public def toBvFunDecls : Array (Lean.Name × Lean.Name × Lean.Name) := #[$decls,*]
  )
  return ⟨mkNullNode (cmds.push tables)⟩

declare_bv_funs 32

/--
An opaque constant used to instantiate quantifiers during MBQI checks.
-/
public def instConst (w _sortIdx _varIdx : Nat) : BitVec w := 0#w

end Std.Tactic.BVDecide.EPR.BitVec
