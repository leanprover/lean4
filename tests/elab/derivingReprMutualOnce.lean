/-!
`deriving Repr` on a mutual block generates one block of auxiliary functions for the whole block
instead of one per type, and still names each instance after its own type.
-/

/--
trace: [Elab.Deriving] ✅️ running deriving handlers for `Repr`
  [Elab.Deriving] Instance declaration `instReprA` of type
        Repr A
      and value
        { reprPrec := instReprA.reprPrec }
  [Elab.Deriving] Instance declaration `instReprB` of type
        Repr B
      and value
        { reprPrec := instReprB.reprPrec }
  [Elab.Deriving] Helper declaration `instReprA.reprPrec` of type
        A → Nat → Std.Format
      and value
        fun t =>
          t.casesOn
            (fun b prec =>
              Repr.addAppParen
                (Std.Format.nest (if 1024 ≤ prec then 1 else 2)
                    (Std.Format.text "A.a" ++ (Std.Format.line ++ instReprB.reprPrec b 1024))).group
                prec)
            fun prec => Std.Format.text "A.leaf"
  [Elab.Deriving] Helper declaration `instReprB.reprPrec` of type
        B → Nat → Std.Format
      and value
        fun t =>
          t.casesOn
            (fun a prec =>
              Repr.addAppParen
                (Std.Format.nest (if 1024 ≤ prec then 1 else 2)
                    (Std.Format.text "B.b" ++ (Std.Format.line ++ instReprA.reprPrec a 1024))).group
                prec)
            fun prec => Std.Format.text "B.leaf"
-/
#guard_msgs in
set_option trace.Elab.Deriving true in
mutual
inductive A where
  | a (b : B)
  | leaf
  deriving Repr
inductive B where
  | b (a : A)
  | leaf
  deriving Repr
end

/-- info: A.a (B.b A.leaf) -/
#guard_msgs in #eval A.a (.b .leaf)

/-- info: B.b (A.a B.leaf) -/
#guard_msgs in #eval B.b (.a .leaf)

example : Repr A := instReprA
example : Repr B := instReprB

/-! Types from different mutual blocks in one `deriving instance` command. -/

mutual
inductive C where
  | c (d : D)
  | leaf
inductive D where
  | d (c : C)
  | leaf
end

inductive E where
  | e (n : Nat)

deriving instance Repr for C, E, D

/-- info: C.c (D.d C.leaf) -/
#guard_msgs in #eval C.c (.d .leaf)

/-- info: D.d (C.c D.leaf) -/
#guard_msgs in #eval D.d (.c .leaf)

/-- info: E.e 3 -/
#guard_msgs in #eval E.e 3

example : Repr C := instReprC
example : Repr D := instReprD
example : Repr E := instReprE
