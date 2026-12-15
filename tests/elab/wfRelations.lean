module
import Init

/-! Test well-founded product relations with one unrestricted component and lexicographic
relations with dependent and nondependent second components. -/

variable {α β : Type} (ra : α → α → Prop) (rb : β → β → Prop)

example (ha : WellFounded ra) : WellFounded (Prod.Rel ra rb) :=
  Prod.wellFounded_rel_of_left ha

example (hb : WellFounded rb) : WellFounded (Prod.Rel ra rb) :=
  Prod.wellFounded_rel_of_right hb

example (ha : WellFoundedRelation α) :
    WellFounded (Prod.Rel ha.Rel (fun _ _ : β => True)) :=
  (ha.prodRelLeft (fun _ _ : β => True)).wellFounded

example (hb : WellFoundedRelation β) :
    WellFounded (Prod.Rel (fun _ _ : α => True) hb.Rel) :=
  (WellFoundedRelation.prodRelRight (fun _ _ : α => True) hb).wellFounded

example (ha : WellFounded ra) (hb : WellFounded rb) : WellFounded (Prod.Lex ra rb) :=
  Prod.wellFounded_lex ha hb

example {γ : α → Type} {s : ∀ a, γ a → γ a → Prop}
    (ha : WellFounded ra) (hs : ∀ a, WellFounded (s a)) : WellFounded (PSigma.Lex ra s) :=
  PSigma.wellFounded_lex ha hs

example (ha : WellFounded ra) (hb : WellFounded rb) : WellFounded (PSigma.LexNDep ra rb) :=
  PSigma.wellFounded_lexNDep ha hb

example (ha : WellFoundedRelation α) (hb : WellFoundedRelation β) :
    WellFounded (PSigma.RevLex ha.Rel hb.Rel) :=
  (ha.pSigmaRevLex hb).wellFounded

example (ha : WellFounded ra) (hb : WellFounded rb) : WellFounded (PSigma.RevLex ra rb) :=
  PSigma.wellFounded_revLex ha hb

example (ha : WellFounded ra) (hb : WellFounded rb) : WellFounded (Sum.Lex ra rb) :=
  Sum.wellFounded_lex ha hb

example {a a' : α} {b b' : β} (ha : ra a a') (hb : rb b b') :
    Prod.Lex ra rb (a, b) (a', b') :=
  Prod.lex_of_rel _ _ (.intro ha hb)
