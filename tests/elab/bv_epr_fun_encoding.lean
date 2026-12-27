import Std.Tactic.BVDecide

/-!
Tests for the encoding of functions between sorts in `bv_decide +epr`: the universes of the sorts,
which are made up of their elements and the applications of the functions into them, the encoding
and bounds of function terms, and MBQI with function terms that only appear in instances.
-/

/-!
The universe of `β` consists of `c` and the applications of `f` to the universe of `α`, the one of
`γ` additionally of the applications of `g` to the universes of `α` and `β`. Every function term is
encoded as an application of the `BitVec` function and is bounded by the size of its universe.
-/

/--
error: unsolved goals
α β γ : Type
a b : α
c : β
d : γ
f : α → β
g : α → β → γ
P : γ → Prop
h✝ : ¬P (g a (f b))
h :
  (!Std.Tactic.BVDecide.EPR.BitVec.toBvPredProp₁
        ([d].append (List.flatMap (fun x => List.map (g x) ([c].append (List.map f [b]))) [a])) d P
        (Std.Tactic.BVDecide.EPR.BitVec.toBvFun₂ [a] a ([c].append (List.map f [b])) c
          ([d].append (List.flatMap (fun x => List.map (g x) ([c].append (List.map f [b]))) [a])) g
          (Std.Tactic.BVDecide.EPR.BitVec.toBvAux [a] a)
          (Std.Tactic.BVDecide.EPR.BitVec.toBvFun₁ [b] b ([c].append (List.map f [b])) f
            (Std.Tactic.BVDecide.EPR.BitVec.toBvAux [b] b)))) =
    true
a✝⁵ : (Std.Tactic.BVDecide.EPR.BitVec.toBvAux [a] a == 0#1) = true
a✝⁴ : (Std.Tactic.BVDecide.EPR.BitVec.toBvAux [b] b == 0#1) = true
a✝³ : (Std.Tactic.BVDecide.EPR.BitVec.toBvAux ([c].append (List.map f [b])) c).ult 2#2 = true
a✝² :
  (!Std.Tactic.BVDecide.EPR.BitVec.toBvAux
          ([d].append (List.flatMap (fun x => List.map (g x) ([c].append (List.map f [b]))) [a])) d ==
        3#2) =
    true
a✝¹ :
  (Std.Tactic.BVDecide.EPR.BitVec.toBvFun₁ [b] b ([c].append (List.map f [b])) f
          (Std.Tactic.BVDecide.EPR.BitVec.toBvAux [b] b)).ult
      2#2 =
    true
a✝ :
  (!Std.Tactic.BVDecide.EPR.BitVec.toBvFun₂ [a] a ([c].append (List.map f [b])) c
          ([d].append (List.flatMap (fun x => List.map (g x) ([c].append (List.map f [b]))) [a])) g
          (Std.Tactic.BVDecide.EPR.BitVec.toBvAux [a] a)
          (Std.Tactic.BVDecide.EPR.BitVec.toBvFun₁ [b] b ([c].append (List.map f [b])) f
            (Std.Tactic.BVDecide.EPR.BitVec.toBvAux [b] b)) ==
        3#2) =
    true
⊢ False
-/
#guard_msgs in
example (α β γ : Type) (a b : α) (c : β) (d : γ) (f : α → β) (g : α → β → γ) (P : γ → Prop)
    (h : ¬P (g a (f b))) : False := by
  bv_normalize +epr (eprSymBreak := .off)

/-! Instances need function terms that do not occur in the problem otherwise. -/

example (α β γ : Type) (a : α) (b : β) (c : γ) (f : α → β) (g : β → γ) (q : γ → Prop)
    (h1 : ∀ x, q (g (f x))) (h2 : ∀ z, ¬q z) : False := by
  bv_decide +epr +uf

example (α β γ : Type) (a : α) (b : β) (c : γ) (g : α → β → γ) (q : γ → Prop)
    (h1 : ∀ x y, q (g x y)) (h2 : ¬q (g a b)) : False := by
  bv_decide +epr +uf

/-! Function terms are members of the segments of their functions in the universe. -/

example (α β γ : Type) (a : α) (c : γ) (d : β) (f : α → β) (g : γ → β) (h : α → γ → β)
    (P : β → Prop) (h1 : ∀ y, P y) (h2 : ¬(P (f a) ∧ P (g c) ∧ P (h a c))) : False := by
  bv_decide +epr +uf

/-! Functions are congruent and their terms can be compared with elements. -/

example (α β : Type) (a b : α) (c : β) (f : α → β) (p : β → Prop) (h1 : ∀ x, x = a)
    (h2 : p (f a)) (h3 : ¬p (f b)) : False := by
  bv_decide +epr +uf

example (α β : Type) (a : α) (c : β) (f : α → β) (P : β → Prop) (h1 : f a = c)
    (h2 : ∀ y, y = c → P y) (h3 : ¬P (f a)) : False := by
  bv_decide +epr +uf

/-! Function terms work with full symmetry breaking and without projections. -/

example (α β : Type) (a b : α) (c : β) (f : α → β) (q : β → Prop) (h1 : ∀ x, q (f x))
    (h2 : ¬q (f b)) : False := by
  bv_decide +epr +uf (eprSymBreak := .full)

example (α β : Type) (a b : α) (c : β) (f : α → β) (r s : β → Prop) (h1 : ∀ y, r y → s y)
    (h2 : r (f a)) (h3 : ¬s (f a)) : False := by
  bv_decide +epr +uf -eprProjections

/-! Counterexamples show the values of the function terms. -/

/--
error: The prover found a counterexample, consider the following assignment:
p c = False
c = β₀
a = α₀
f a = β₁
p (f a) = True
-/
#guard_msgs in
example (α β : Type) (a : α) (c : β) (f : α → β) (p : β → Prop) (h1 : ∀ x, p (f x))
    (h2 : ¬p c) : False := by
  bv_decide +epr +uf
