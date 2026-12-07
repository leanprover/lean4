/-!
`deriving Hashable` on a mutual block generates one block of auxiliary functions for the whole
block instead of one per type, and still names each instance after its own type.
-/

/--
trace: [Elab.Deriving] ✅️ running deriving handlers for `Hashable`
  [Elab.Deriving] Instance declaration `instHashableA` of type
        Hashable A
      and value
        { hash := instHashableA.hash }
  [Elab.Deriving] Instance declaration `instHashableB` of type
        Hashable B
      and value
        { hash := instHashableB.hash }
  [Elab.Deriving] Helper declaration `instHashableA.hash` of type
        A → UInt64
      and value
        fun t => t.casesOn (fun b => mixHash 0 (instHashableB.hash b)) 1
  [Elab.Deriving] Helper declaration `instHashableB.hash` of type
        B → UInt64
      and value
        fun t => t.casesOn (fun a => mixHash 0 (instHashableA.hash a)) 1
-/
#guard_msgs (whitespace := lax) in
set_option trace.Elab.Deriving true in
mutual
inductive A where
  | a (b : B)
  | leaf
  deriving Hashable
inductive B where
  | b (a : A)
  | leaf
  deriving Hashable
end

#guard hash (A.a (.b .leaf)) == hash (A.a (.b .leaf))
#guard hash (A.a (.b .leaf)) != hash (A.a .leaf)
#guard hash (B.b (.a .leaf)) != hash B.leaf

example : Hashable A := instHashableA
example : Hashable B := instHashableB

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

deriving instance Hashable for C, E, D

#guard hash (C.c (.d .leaf)) == hash (C.c (.d .leaf))
#guard hash (D.d (.c .leaf)) != hash D.leaf
#guard hash (E.e 3) != hash (E.e 4)

example : Hashable C := instHashableC
example : Hashable D := instHashableD
example : Hashable E := instHashableE
