module

public import PrivateCtor.Defs
public meta import Lean.Elab.Command

/-! Uses of types with private constructors from another module. -/

/-! Everything that the environment refers to exists, and no private constant is visible. -/

open Lean Meta Elab Command

run_cmd
  let env ← getEnv
  let some idx := env.getModuleIdx? `PrivateCtor.Defs | throwError "module not found"
  for n in env.header.moduleData[idx]!.constNames do
    if isPrivateName n then logError m!"{n} is visible"
    let some info := env.find? n | throwError "missing {n}"
    let mut es := #[info.type]
    if let some v := info.value? (allowOpaque := true) then es := es.push v
    for e in es do
      for c in e.getUsedConstants do
        unless env.contains c do
          logError m!"{n} refers to unknown constant {c}"

/-- info: axiom S : Type -/
#guard_msgs in
run_cmd
  let some info := (← getEnv).find? ``S | throwError "?"
  logInfo m!"{if info matches .axiomInfo _ then "axiom" else "other"} S : {info.type}"

run_cmd
  for n in [`S.rec, `S.casesOn, `S.recOn, mkPrivateName (← getEnv) `S.mk] do
    if (← getEnv).contains n then logError m!"{n} is visible"

/-! Projections -/

def useS (s : S) : Nat := s.x + s.z.toNat + s.getY + s.sum
def useProjs (ss : List S) : List Nat := ss.map S.x ++ ss.map (·.x)
def mapS (s : S) : S := s.setX 100

example (n : Nat) : (S.make n).x = n := S.make_x n
example (n : Nat) : (S.make n).x = n := by rw [S.make_x]

/-- error: Field `y` from structure `S` is private -/
#guard_msgs in
example (s : S) := s.y

/-- error: invalid {...} notation, constructor for `S` is marked as private -/
#guard_msgs in
example : S := { x := 1, z := 2 }

/-- error: invalid {...} notation, constructor for `S` is marked as private -/
#guard_msgs in
example (s : S) : S := { s with x := 1 }

/-- error: Invalid `⟨...⟩` notation: Constructor for `S` is marked as private -/
#guard_msgs in
example : S := ⟨1, 2, 3⟩

/--
error: Tactic `cases` failed: the constructors of `S` are not accessible, as its definition involves a private constructor

s : S
⊢ s = s
-/
#guard_msgs in
example (s : S) : s = s := by cases s; rfl

/--
error: Tactic `induction` failed: the constructors of `Mix` are not accessible, as its definition involves a private constructor

m : Mix
⊢ m = m
-/
#guard_msgs in
example (m : Mix) : m = m := by induction m; rfl

/--
error: Tactic `rcases` failed: the constructors of `S` are not accessible, as its definition involves a private constructor
-/
#guard_msgs in
example (s : S) : s = s := by rcases s with ⟨x, y, z⟩; rfl

/--
error: Tactic `constructor` failed: the constructors of `S` are not accessible, as its definition involves a private constructor

⊢ S
-/
#guard_msgs in
example : S := by constructor

#guard_msgs (drop error) in
example (s : S) : Nat := match s with | ⟨x, _, _⟩ => x

/-- error: Cannot extend structure `S`: its constructor is private -/
#guard_msgs in
structure S' extends S where
  w : Nat

/-! Definitional unfolding fails gracefully. -/

#guard_msgs (drop error) in
example (s t : S) : s = t := rfl

#guard_msgs (drop error) in
example (m : Mix) : Nat := match m with | .pub n => n

def usePub : Mix := .pub 3

/-! Types containing abstract types. -/

structure Wrap where
  s : S
  t : Trivial
  e : Enum
  l : List S

instance : Inhabited S := ⟨S.make 0⟩

inductive Nested where
  | leaf | node (ss : List S) (p : P Nat 1) (ns : List Nested)

public def Open.f (o : Open) : Nat := o.s.x + o.n

def cop : Nat := C.op (3 : Nat)
def childP (c : Child) : Nat := c.p + c.toParent.p

theorem Wrap.ext' (a b : Wrap) (h : a = b) : a.s.x = b.s.x := by cases h; rfl

def usePriv : List Nat := [viaPair 257, viaHidden 0 (· + 1), viaHidden 3 (· + 1), viaSingle 2 (· * 2)]

@[noinline] def mkRes (n : Nat) : Res := if n = 5 then .err [1, 2] else Res.make n
def useRes : List Nat :=
  [(Res.make 0).get, (Res.make 3).get, (mkRes 5).sum, (mkRes 4).sum, (Res.make 0).sum]
def useComp : List Nat :=
  [(Comp.make 3).size, (Comp.make 3).left, (Comp.make 3).wrap.size, (Comp.make 3).wrap.left]

def sumBase (b : Base) : Nat := b.h + b.i.sum
def useDerived : List Nat :=
  [sumBase (Derived.make 2).toBase, (Derived.make 3).h, (Derived2.make 4).j, (Derived2.make 4).k,
   sumBase (Diamond.make 7).toBase, (Diamond.make 7).toDerived2.k, (Diamond.make 7).j]
example (d : Diamond) : d.h = d.h := d.l

public def results : List Nat :=
  [useS (S.make 1), useS (mapS (S.make 1)), (mapS (S.make 1)).x,
   (Trivial.ofNat 256).val.toNat, (Trivial.ofNat 5).val.toNat,
   (TrivialPriv.make 12).get,
   (P.make 3).arr.size, (P.make 3).fn 4,
   cop, (Mix.make 4).depth, usePub.depth, Enum.last.toNat, Enum.b.toNat,
   childP Child.make,
   ({ s := S.make 2, t := Trivial.ofNat 9, e := .last, l := [S.make 3] } : Wrap).t.val.toNat,
   ({ s := S.make 2, n := 1 } : Open).f] ++ useProjs [S.make 8] ++ usePriv ++ useRes ++ useComp ++ useDerived

