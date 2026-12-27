/-!
`T.ctorIdx.hinj` is a reserved name only if `T.ctorIdx` exists. For inductive types without
`ctorIdx` (inductive predicates, types without large elimination, or `genCtorIdx false`),
referring to it gives a plain unknown constant error instead of a failed realization.
-/

/-- info: Nat.ctorIdx.hinj (x x' : Nat) (x_eq : x = x') : x.ctorIdx = x'.ctorIdx -/
#guard_msgs in #check Nat.ctorIdx.hinj

/-- error: Unknown constant `Or.ctorIdx.hinj` -/
#guard_msgs in #check Or.ctorIdx.hinj

set_option genCtorIdx false in
inductive F | a | b

/-- error: Unknown constant `F.ctorIdx.hinj` -/
#guard_msgs in #check F.ctorIdx.hinj

set_option genInjectivity false in
inductive U (α : Sort u) : Sort u
  | a
  | b (x : α)

/-- error: Unknown constant `U.ctorIdx.hinj` -/
#guard_msgs in #check U.ctorIdx.hinj
