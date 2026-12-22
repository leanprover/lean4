/-!
Benchmark for `Sym.simp` on a rewrite that pushes `T · h` under 400 nested binders. The handler
`h` is a term of size 400 that contains the free variable `r`, and every binder level shares it.
`T_bind` is a `pre` rule, so `h` reaches the innermost binder before `Nat.add_zero` simplifies it.
-/

def bind' (m : Nat) (k : Nat → Nat) : Nat := k m
def T (p _h : Nat) : Nat := p
theorem T_bind (m : Nat) (k : Nat → Nat) (h : Nat) :
    T (bind' m k) h = bind' m (fun a => T (k a) h) := rfl

/-- `prog% n r b` is `bind' r fun _ => ... bind' r fun _ => b` with `n` binds. -/
syntax "prog% " num ident term:max : term
/-- `hdl% n r` is `r + 0 + ... + 0` with `n` summands `0`. -/
syntax "hdl% " num ident : term
open Lean in macro_rules
  | `(prog% $n $r $b) => if n.getNat = 0 then `($b) else
      `(bind' $r fun _ => prog% $(Syntax.mkNumLit (toString (n.getNat - 1))) $r $b)
  | `(hdl% $n $r) => if n.getNat = 0 then `($r) else
      `(hdl% $(Syntax.mkNumLit (toString (n.getNat - 1))) $r + 0)

register_sym_simp pushT where
  pre  := rewrite [T_bind]
  post := rewrite [Nat.add_zero]

set_option maxRecDepth 100000
example : ∀ r : Nat, T (prog% 400 r r) (hdl% 400 r) = prog% 400 r (T r r) := by
  sym =>
    intro r
    simp pushT
    apply Eq.refl
