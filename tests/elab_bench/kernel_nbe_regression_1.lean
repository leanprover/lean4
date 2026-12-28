module

/-! Run with `LEAN_KERNEL_NBE=off lean -j1 kernel_nbe_regression_1.lean`, then with `on`.
A chain of calls alternates between two signatures. Each call uses a fresh output
and the preceding output. The type checker follows aliases to compare argument types. -/

set_option Elab.async false

inductive Ty where
  | scalar
  | ref (name : Nat)
  | ptr (elem : Ty)
  deriving BEq

def aliases : List (Nat × Ty) :=
  (List.range 48).map fun i => (i, if i == 0 then .scalar else .ref (i - 1))

def resolve : Nat → Ty → Option Ty
  | 0, _ => none
  | _ + 1, .scalar => some .scalar
  | n + 1, .ptr t => Ty.ptr <$> resolve n t
  | n + 1, .ref i => (aliases.lookup i).bind (resolve n)

structure Call where
  params : List Ty
  args : List Nat

def locals : List (Nat × Ty) :=
  (List.range 17).map fun i => (i, .ptr (.ptr .scalar))

def valid (c : Call) : Bool :=
  c.params.length == c.args.length && (c.params.zip c.args).all fun (t, x) =>
    (locals.lookup x).any fun s => resolve 64 t == some s

def call (i : Nat) : Call :=
  let t := Ty.ptr (.ptr (.ref 47))
  if i % 2 == 0 then ⟨[t, t], [i + 1, i]⟩ else ⟨[t, t, t], [i + 1, i, 0]⟩

def chain (n : Nat) := (List.range n).map call

#time example : (chain 1).all valid = true := by decide +kernel
#time example : (chain 8).all valid = true := by decide +kernel
#time example : (chain 16).all valid = true := by decide +kernel

-- The same call repeated 32 times. The two goals are definitionally equal.
#time example : (List.replicate 32 (call 0)).all valid = true := by decide +kernel
#time example : (List.replicate 32 (Call.mk
    [.ptr (.ptr (.ref 47)), .ptr (.ptr (.ref 47))] [1, 0])).all valid = true := by decide +kernel

-- Wrapping the same three inputs in an optional block moves List.all below the outer check.
#time example : (some (chain 16)).all (·.all valid) = true := by decide +kernel
#time example : (some (List.replicate 32 (call 0))).all (·.all valid) = true := by decide +kernel
#time example : (some (List.replicate 32 (Call.mk
    [.ptr (.ptr (.ref 47)), .ptr (.ptr (.ref 47))] [1, 0]))).all (·.all valid) = true := by decide +kernel

-- Hide the traversal behind several definitions and vary the enclosing decision.
def checkBlock (cs : Option (List Call)) := cs.all (·.all valid)
def inBlock (xs : List Call) := checkBlock (some xs)
def validate (xs : List Call) := inBlock xs

#time example : validate (chain 16) = true := by decide +kernel
#time example : true = validate (chain 16) := by decide +kernel
#time example : (validate (chain 16) && true) = true := by decide +kernel
