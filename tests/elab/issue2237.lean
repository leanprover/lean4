inductive Ty where
| star: Ty
notation " ✶ " => Ty.star

abbrev Context : Type := List Ty

inductive Lookup : Context → Ty → Type where
| z : Lookup (t :: Γ) t

inductive Term : Context → Ty → Type where
| var : Lookup Γ a → Term Γ a
| lam : Term (✶ :: Γ) ✶ → Term Γ ✶
| ap : Term Γ ✶ → Term Γ ✶ → Term Γ ✶

abbrev plus : Term Γ a → Term Γ a
| .var i => .var i
| .lam n => .lam (plus n)
| .ap (.lam _) m => plus m -- This case takes precedence over the next one.
| .ap l m => (plus l).ap (plus m)

/--
error: failed to generate equational theorem for `plus`
  no progress at goal
  Γ : Context
  a : Ty
  x✝ : Term Γ a
  r : Term.below x✝ := (Term.brecOn.go x✝ @plus._f).2
  ⊢ (match (motive :=
          (x : Term Γ a) →
            Term.rec (fun {Γ} {a} a_1 => PUnit) (fun {Γ} a a_ih => Term ( ✶ :: Γ) ✶ ×' a_ih)
                (fun {Γ} a a_1 a_ih a_ih_1 => (Term Γ ✶ ×' a_ih) ×' Term Γ ✶ ×' a_ih_1) x →
              Term Γ a)
          x✝ with
        | Term.var i => fun x => Term.var i
        | n.lam => fun x => x.1.lam
        | a.lam.ap m => fun x => x.2.1
        | l.ap m => fun x => x.1.1.ap x.2.1)
        r =
      match x✝ with
      | Term.var i => Term.var i
      | n.lam => (plus n).lam
      | a_1.lam.ap m => plus m
      | l.ap m => (plus l).ap (plus m)
-/
#guard_msgs in
#print equations plus
