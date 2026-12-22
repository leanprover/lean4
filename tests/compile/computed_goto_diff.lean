import Lean.Elab.Command

/-!
Differential test of `@[computed_goto]`: `goto_pair f` defines `f` with the attribute and `f'` with
the same body without it. `main` runs both on all inputs and reports each difference. The functions
cover the ways in which a `match` on an inductive type reaches the C backend. Each one names the
tables that its C code has; `computed_goto_diff.lean.after.sh` counts them.
-/

open Lean

/-- `goto_pair <def>` elaborates the definition `f` with `@[computed_goto]`, and again as `f'` -/
macro "goto_pair " d:command : command => do
  let f := d.raw[1][1][0]
  let d' ← d.raw.replaceM fun s =>
    return if s.isIdent && s.getId == f.getId then mkIdentFrom s (f.getId.appendAfter "'") else none
  `($d:command
    attribute [computed_goto] $(⟨f⟩):ident
    $(⟨d'⟩):command)

inductive Op where
  | a | b | c | d | e
  deriving Inhabited, Repr

def ops : Array Op := #[.a, .b, .c, .d, .e]

/-! Which alternatives have an entry in the table -/

-- 1 table
goto_pair @[noinline] def distinct (o : Op) (n : Nat) : Nat :=
  match o with
  | .a => n + 1 | .b => n * 2 | .c => n - 3 | .d => n / 2 | .e => 100 - n

-- 1 table: the compiler merges equal alternatives into a `default`
goto_pair @[noinline] def equalAlts (o : Op) (n : Nat) : Nat :=
  match o with
  | .a => n + 1 | .b => n * 2 | .c => n * 2 | .d => n / 2 | .e => n * 2

-- 1 table: `default` stands for the first and the last constructor
goto_pair @[noinline] def wildcard (o : Op) (n : Nat) : Nat :=
  match o with
  | .b => n + 1 | .c => n * 2 | .d => n + 7 | _ => n - 3

-- 1 table: the alternatives are not in the order of the constructors
goto_pair @[noinline] def permuted (o : Op) (n : Nat) : Nat :=
  match o with
  | .e => n + 1 | .c => n * 2 | .a => n - 3 | .d => n / 2 | .b => 100 - n

-- 1 table: `.c` cannot occur
goto_pair @[noinline] def impossible (o : Op) (h : o ≠ .c) (n : Nat) : Nat :=
  match o with
  | .a => n + 1 | .b => n * 2 | .c => absurd rfl h | .d => n / 2 | .e => 100 - n

-- 0 tables: two alternatives become an `if`
goto_pair @[noinline] def two (o : Op) (n : Nat) : Nat :=
  match o with
  | .d => n + 1 | _ => n * 2

/-! Several `match`es in one function -/

-- 6 tables: one per alternative of `x` and one for `x`
goto_pair @[noinline] def nested (x y : Op) (n : Nat) : Nat :=
  match x with
  | .a => match y with | .a => n + 1 | .b => n + 2 | .c => n + 3 | .d => n + 4 | .e => n + 5
  | .b => match y with | .a => n * 1 | .b => n * 2 | .c => n * 3 | .d => n * 4 | .e => n * 5
  | .c => match y with | .a => n - 1 | .b => n - 2 | .c => n - 3 | .d => n - 4 | .e => n - 5
  | .d => match y with | .a => n / 1 | .b => n / 2 | .c => n / 3 | .d => n / 4 | .e => n / 5
  | .e => match y with | .a => n % 11 | .b => n % 2 | .c => n % 3 | .d => n % 4 | .e => n % 5

-- 3 tables: the results meet in join points, whose code follows the `switch`
goto_pair @[noinline] def sequence (x y : Op) (n : Nat) : Nat :=
  let u := match x with | .a => n + 1 | .b => n * 2 | .c => n - 3 | .d => n / 2 | .e => 7
  let v := match y with | .a => u + 1 | .b => u * 2 | .c => u - 3 | .d => u / 2 | .e => n
  match x with | .a => v + u | .b => v * u | .c => v - u | .d => v / (u + 1) | .e => v % (u + 1)

/-! Loops -/

-- 1 table: tail calls jump back to the start of the function, before the table
goto_pair @[noinline] partial def loop (code : Array Op) (pc fuel acc : Nat) : Nat :=
  if fuel == 0 then acc else
    match code[pc % code.size]! with
    | .a => loop code (pc + 1) (fuel - 1) (acc + 1)
    | .b => loop code (pc + 2) (fuel - 1) (acc * 3 % 1000003)
    | .c => loop code (pc + 3) (fuel - 1) (acc - 5)
    | .d => loop code (pc + acc) (fuel - 1) (acc + 2)
    | .e => if acc > 100 then loop code pc (fuel - 1) (acc / 2) else loop code (pc + 1) (fuel - 1) (acc + 9)

-- 1 table: some alternatives call the function, but not in tail position
goto_pair @[noinline] def tree (o : Op) (n : Nat) : Nat :=
  match n, o with
  | 0, _ => 1
  | n + 1, .a => tree .b n + tree .c n
  | n + 1, .b => tree .c n + 1
  | n + 1, .c => tree .d n
  | n + 1, .d => 2 * tree .e n
  | _ + 1, .e => 5

/-! Reference counts: owned, borrowed and unused objects in the alternatives -/

-- 1 table
goto_pair @[noinline] def objects (o : Op) (xs : Array String) (s : String) : Array String :=
  match o with
  | .a => xs.push s
  | .b => xs
  | .c => #[s, s ++ s]
  | .d => (xs.push (s ++ "!")).push s
  | .e => xs.map (· ++ s)

-- 1 table: the loop updates the array in place
goto_pair @[noinline] partial def stack (code : Array Op) (pc : Nat) (st : Array Nat) : Array Nat :=
  if h : pc < code.size then
    match code[pc] with
    | .a => stack code (pc + 1) (st.push pc)
    | .b => stack code (pc + 1) (st.push (2 ^ 70 + pc))
    | .c => stack code (pc + 1) (if st.size ≥ 2 then st.pop.pop.push (st.back! + st[st.size - 2]!) else st)
    | .d => stack code (pc + 1) (st.map (· * 3))
    | .e => st
  else st.push 0

/-! Effects -/

-- 1 table
goto_pair @[noinline] def effects (o : Op) (r : IO.Ref Nat) : IO Nat := do
  match o with
  | .a => r.set 5; return 1
  | .b => r.modify (· + 1); r.get
  | .c => throw (.userError "c")
  | .d => try throw (.userError "d") catch e => return e.toString.length
  | .e => return (← r.get) + 1

/-! Scalars of all widths, and scalar results -/

-- 1 table
goto_pair @[noinline] def scalars (o : Op) (x : UInt8) (y : UInt64) (f : Float) : Float :=
  match o with
  | .a => f + x.toFloat | .b => y.toFloat | .c => f * 2 | .d => (x.toUInt64 + y).toFloat | .e => -f

/-! Other sources of the enumeration: a structure field, a function result, a type parameter -/

structure Cell where
  tag : UInt16
  op : Op
  arg : Nat

-- 1 table
goto_pair @[noinline] def field (c : Cell) : Nat :=
  match c.op with
  | .a => c.arg + c.tag.toNat | .b => c.arg * 2 | .c => c.arg - 3 | .d => c.tag.toNat | .e => 0

class Machine (σ : Type) where
  op : σ → Op
  step : σ → Nat → σ

/-- the body of an interpreter in continuation-passing style, for each `Machine` -/
@[macro_inline] def stepM {σ α : Type} [Machine σ] (s : σ) (k : σ → α) (done : σ → α) : α :=
  match Machine.op s with
  | .a => k (Machine.step s 1) | .b => k (Machine.step s 2) | .c => k (Machine.step s 3)
  | .d => k (Machine.step s 5) | .e => done s

structure Regs where
  code : Array Op
  pc : Nat
  acc : Nat

@[inline] instance : Machine Regs where
  op s := s.code[s.pc]?.getD .e
  step s n := { s with pc := s.pc + 1, acc := s.acc * 7 + n }

-- 1 table: the `match` comes from an inlined definition
goto_pair @[noinline] partial def runM (code : Array Op) (pc acc : Nat) : Nat :=
  stepM (σ := Regs) ⟨code, pc, acc⟩ (fun s => runM s.code s.pc s.acc) (·.acc)

/-! The number of constructors -/

inductive Three where
  | x | y | z

-- 1 table
goto_pair @[noinline] def three (t : Three) (n : Nat) : Nat :=
  match t with | .x => n + 1 | .y => n * 2 | .z => n - 3

@[noinline] def mix (n i : Nat) : Nat := n * (i % 7) + i * i

/-- `big_enum B f` defines the type `B` with 260 constructors without fields, the array `B.all` of its
values, and `f` with a `match` on all constructors. `big_enum B f with_field` puts a constructor with
a field before them. -/
syntax "big_enum " ident ident (" with_field")? : command

macro_rules
  | `(big_enum $b $f $[with_field%$fld]?) => do
    let ks := (Array.range 260).map fun i => mkIdent (.mkSimple s!"k{i}")
    let rhs ← (Array.range 260).mapM fun i => `(mix n $(quote i))
    let vals := ks.map fun k => mkIdent (b.getId ++ k.getId)
    let all := mkIdent (b.getId ++ `all)
    let f' := mkIdent (f.getId.appendAfter "'")
    let field := mkIdent `field
    let fieldCtor := if fld.isSome then #[field] else #[]
    let fieldVals ← fieldCtor.mapM fun c => `(.$c 3)
    let fields ← fieldCtor.mapM fun _ => `(n + 5)
    `(inductive $b where $[| $fieldCtor:ident (m : Nat)]* $[| $ks:ident]*
      def $all : Array $b := #[$fieldVals,*] ++ #[$vals,*]
      @[noinline, computed_goto] def $f (b : $b) (n : Nat) : Nat :=
        match b with $[| .$fieldCtor _ => $fields]* $[| .$ks => $rhs]*
      @[noinline] def $f' (b : $b) (n : Nat) : Nat :=
        match b with $[| .$fieldCtor _ => $fields]* $[| .$ks => $rhs]*)

-- 1 table
big_enum Big big
-- 1 table: tags above 243 come only from scalars
big_enum BigMixed bigMixed with_field

/-! Constructors with irrelevant fields, and an indexed enumeration -/

inductive WithProof (n : Nat) where
  | small (h : n < 10) | medium (h : n < 100) | large (h : 100 ≤ n)

-- 1 table
goto_pair @[noinline] def withProof (n : Nat) (w : WithProof n) : Nat :=
  match w with | .small _ => n + 1 | .medium _ => n * 2 | .large _ => n - 3

inductive Idx : Bool → Type where
  | p : Idx true | q : Idx true | r : Idx true | s : Idx false | t : Idx false

-- 1 table: `.s` and `.t` cannot occur
goto_pair @[noinline] def indexed (i : Idx true) (n : Nat) : Nat :=
  match i with | .p => n + 1 | .q => n * 2 | .r => n - 3

/-! Types with fields: the tag comes from the object, or from the scalar of a constructor without fields -/

inductive Ins where
  | push (n : Nat) | add | mul | jmp (target : Nat) (cond : Bool) | print (s : String) | halt
  deriving Inhabited

-- 1 table
goto_pair @[noinline] partial def exec (code : Array Ins) (pc fuel : Nat) (st : List Nat) (out : String) : String :=
  if fuel == 0 then out else
    match code[pc]?.getD .halt with
    | .push n => exec code (pc + 1) (fuel - 1) (n :: st) out
    | .add => exec code (pc + 1) (fuel - 1) ((st.head! + st[1]!) :: st.drop 2) out
    | .mul => exec code (pc + 1) (fuel - 1) ((st.head! * st[1]!) :: st.drop 2) out
    | .jmp t c => exec code (if c && st.head! > 1000 then pc + 1 else t) (fuel - 1) st out
    | .print s => exec code (pc + 1) (fuel - 1) st (out ++ s ++ toString st)
    | .halt => out ++ "."

inductive Tm where
  | var (i : UInt8) | lit (f : Float) | neg (t : Tm) | add (s t : Tm) | mul (s t : Tm) | nil

-- 1 table: the alternatives consume `t`, and can reuse its memory
goto_pair @[noinline] def simp (t : Tm) : Tm :=
  match t with
  | .var i => .var (i + 1)
  | .lit f => .lit (-f)
  | .neg t => simp t
  | .add s t => .mul (simp s) (simp t)
  | .mul s t => .add (simp t) (simp s)
  | .nil => .nil

-- 1 table: `t` is borrowed, and the constructors with equal alternatives meet in the `default`
goto_pair @[noinline] def size (t : Tm) : Nat :=
  match t with
  | .var _ | .lit _ | .nil => 1
  | .neg t => size t + 1
  | .add s t => size s + size t
  | .mul s t => size s + size t + 2

/-- the value of `t`, to compare terms -/
def Tm.show : Tm → String
  | .var i => s!"x{i}" | .lit f => s!"{f}" | .neg t => s!"-{t.show}" | .nil => "nil"
  | .add s t => s!"({s.show} + {t.show})" | .mul s t => s!"({s.show} * {t.show})"

/-- a term that contains each constructor -/
def term : Nat → Tm
  | 0 => .add (.var 255) .nil
  | n + 1 => .mul (.neg (term n)) (.add (.lit n.toFloat) (term n))

-- 1 table: the inner `match` becomes an `if`
goto_pair @[noinline] def fieldOfField (i : Ins) (t : Tm) : Nat :=
  match i with
  | .push n => n
  | .add => 1
  | .mul => 2
  | .jmp t c => if c then t else t + 1
  | .print s => s.length
  | .halt => match t with | .neg _ => 3 | _ => 4

/-! `main` -/

def check {α : Type} [BEq α] [ToString α] (what : String) (x y : α) : IO Unit := do
  unless x == y do throw <| .userError s!"{what}: {x} with a table, {y} without"

def main : IO Unit := do
  let nats := [0, 1, 6, 99, 2 ^ 64 + 5]
  for x in ops, i in [0, 1, 2, 3, 4] do
    for n in nats do
      check "distinct" (distinct x n) (distinct' x n)
      check "equalAlts" (equalAlts x n) (equalAlts' x n)
      check "wildcard" (wildcard x n) (wildcard' x n)
      check "permuted" (permuted x n) (permuted' x n)
      if h : i ≠ 2 then
        let y : { y : Op // y ≠ .c } := match i, h with
          | 0, _ => ⟨.a, nofun⟩ | 1, _ => ⟨.b, nofun⟩ | 3, _ => ⟨.d, nofun⟩ | _, _ => ⟨.e, nofun⟩
        check "impossible" (impossible y.1 y.2 n) (impossible' y.1 y.2 n)
      check "two" (two x n) (two' x n)
      check "field" (field ⟨300, x, n⟩) (field' ⟨300, x, n⟩)
      check "scalars" (scalars x n.toUInt8 n.toUInt64 1.5) (scalars' x n.toUInt8 n.toUInt64 1.5)
      for y in ops do
        check "nested" (nested x y n) (nested' x y n)
        check "sequence" (sequence x y n) (sequence' x y n)
    for n in [0, 1, 2, 5, 12] do check "tree" (tree x n) (tree' x n)
    let r ← IO.mkRef 10
    let r' ← IO.mkRef 10
    let out := fun (e : Except IO.Error Nat) => match e with | .ok n => s!"{n}" | .error e => s!"{e}"
    check "effects" (out (← (effects x r).toBaseIO)) (out (← (effects' x r').toBaseIO))
    check "effects (state)" (← r.get) (← r'.get)
    let strs := #["u", "v"]
    check "objects (shared)" (objects x strs "w") (objects' x strs "w")
    check "objects (owned)" (objects x #["u", s!"{i}"] "w") (objects' x #["u", s!"{i}"] "w")
    -- all programs of length 4 that start with `x`
    for o₁ in ops do for o₂ in ops do for o₃ in ops do
      let code := #[x, o₁, o₂, o₃]
      check "loop" (loop code 0 60 0) (loop' code 0 60 0)
      check "stack" (stack code 0 #[]) (stack' code 0 #[])
      check "runM" (runM code 0 0) (runM' code 0 0)
  for t in [Three.x, .y, .z] do for n in nats do check "three" (three t n) (three' t n)
  for b in Big.all do for n in nats do check "big" (big b n) (big' b n)
  for b in BigMixed.all do for n in nats do check "bigMixed" (bigMixed b n) (bigMixed' b n)
  for n in nats do
    if h : n < 10 then check "withProof" (withProof n (.small h)) (withProof' n (.small h))
    if h : n < 100 then check "withProof" (withProof n (.medium h)) (withProof' n (.medium h))
    if h : 100 ≤ n then check "withProof" (withProof n (.large h)) (withProof' n (.large h))
    for i in [Idx.p, .q, .r] do check "indexed" (indexed i n) (indexed' i n)
  let prog := #[Ins.push 2, .push 3, .add, .print "a", .push 7, .mul, .jmp 3 true, .print "end", .halt]
  for fuel in [0, 5, 17, 1000] do check "exec" (exec prog 0 fuel [] "") (exec' prog 0 fuel [] "")
  for n in [0, 1, 2, 5] do
    let shared := term n
    check "size" (size shared) (size' shared)
    check "simp (shared)" (simp shared).show (simp' shared).show
    check "simp (owned)" (simp (term n)).show (simp' (term n)).show
    check "simp leaves its argument" shared.show (term n).show
  for i in prog.push (.jmp 5 false) do for t in [Tm.nil, .neg .nil, .var 3] do
    check "fieldOfField" (fieldOfField i t) (fieldOfField' i t)
  -- fixed results, so that an error in both versions shows
  IO.println s!"{ops.map (distinct · 6)} {ops.map (equalAlts · 6)} {ops.map (wildcard · 6)}"
  IO.println s!"{ops.map (nested .c · 6)} {ops.map (sequence · .a 6)}"
  IO.println s!"{big .k0 1} {big .k255 1} {big .k256 1} {big .k259 1} {bigMixed (.field 3) 1} {bigMixed .k259 1}"
  IO.println s!"{exec prog 0 1000 [] ""} {(simp (term 1)).show} {size (term 3)}"
  -- many iterations without stack growth
  IO.println s!"{loop #[.a, .b, .c, .a, .e] 0 1000000 0}"
  IO.println s!"{stack #[.a, .b, .a, .c, .d, .c] 0 #[]} {runM #[.a, .b, .c, .d, .e, .a] 0 0}"
