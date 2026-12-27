import Lean

/-!
Regression test for #17078: the kernel check of a `partial_fixpoint` definition and of its
monotonicity proof used to take time exponential in the nesting of overlapping matches when the
body contained a `have`, because the abstracted monotonicity proof was stated with a zeta-reduced
type.
-/

inductive T where
  | atom : String → T
  | tuple : List T → T

opaque g : T → T → Option T

def f (x y : T) : Option T :=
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
            | _, .tuple [.atom "t_tuple", _, _, _] => f y x
            | .tuple [.atom "t_record", .atom "nil", _], .tuple [.atom "t_record", _, _] => g x y
            | .tuple [.atom "t_record", _, _], .tuple [.atom "t_record", .atom "nil", _] => g y x
            | _, _ => have _unused := x; g x y
partial_fixpoint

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

#guard_msgs in run_meta recheck ``f._proof_1
#guard_msgs in run_meta recheck ``f
