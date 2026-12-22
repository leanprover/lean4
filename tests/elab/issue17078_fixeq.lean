import Lean

/-!
Regression test for #17078: the kernel check of the `_fix_eq` theorem of a mutual
`partial_fixpoint` block used to take time exponential in the nesting of overlapping matches,
because the recursive calls on the two sides of the equation differ.
-/

inductive T where
  | atom : String → T
  | tuple : List T → T

opaque g : T → T → Option T

mutual
def f1 (x y : T) : Option T :=
  match x, y with
    | .tuple [.atom "t_atom", a], b => g a b
    | a, .tuple [.atom "t_atom", b] => g a b
    | x, y =>
    match x, y with
      | .tuple [.atom "t_bitstring", a], b => g a b
      | a, .tuple [.atom "t_bitstring", b] => g a b
      | x, y =>
      match x, y with
        | .tuple [.atom "t_bs_context", a], b => g a b
        | a, .tuple [.atom "t_bs_context", b] => g a b
        | x, y =>
        match x, y with
          | .tuple [.atom "t_bs_matchable", a], b => g a b
          | a, .tuple [.atom "t_bs_matchable", b] => g a b
          | x, y =>
          match x, y with
            | .tuple [.atom "t_tuple", _, _, _], .tuple [.atom "t_tuple", _, _, _] => g x y
            | .tuple [.atom "t_tuple", _, _, _], .tuple [.atom "t_record", _, _] => g y x
            | .tuple [.atom "t_tuple", _, _, _], _ => g x x
            | _, .tuple [.atom "t_tuple", _, _, _] => f2 y x
            | .tuple [.atom "t_record", .atom "nil", _], .tuple [.atom "t_record", _, _] => g x y
            | .tuple [.atom "t_record", _, _], .tuple [.atom "t_record", .atom "nil", _] => g y x
            | _, _ => g x y
partial_fixpoint
def f2 (x y : T) : Option T := f1 y x
partial_fixpoint
end

/-- info: f2.eq_1 (x y : T) : f2 x y = f1 y x -/
#guard_msgs in #check f2.eq_1

/-!
Re-check the generated declarations in the kernel with a small heartbeat budget, separately from
the elaboration of the definitions.
-/

open Lean in
def recheck (n : Name) : CoreM Unit := do
  let n' := n ++ `recheck
  let decl ← match ← getConstInfo n with
    | .defnInfo i => pure <| Declaration.defnDecl { i with name := n', all := [n'] }
    | .thmInfo i => pure <| Declaration.thmDecl { i with name := n', all := [n'] }
    | _ => throwError "unexpected declaration {n}"
  match (← getEnv).addDeclCore (1000 * 1000).toUSize 512 decl none with
  | .ok _ => pure ()
  | .error e => throwKernelException e

#guard_msgs in run_meta recheck ``f1.mutual._fix_eq
