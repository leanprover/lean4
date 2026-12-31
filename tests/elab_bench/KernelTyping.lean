module

import Lean

/-! Run with `lean KernelTyping.lean`. The kernel checks generated blocks of local
bindings and conditionals. Only earlier bindings are in scope at each initializer. -/

set_option Elab.async false
set_option maxHeartbeats 0

inductive Ty where
  | num | flag
  deriving BEq, Lean.ToExpr

inductive Term where
  | ref (name : String)
  | add (left right : Term)
  | zero (arg : Term)
  deriving Lean.ToExpr

abbrev Context := List (String × Ty)

def infer (ctx : Context) : Term → Option Ty
  | .ref x => ctx.lookup x
  | .add a b => if infer ctx a == some .num && infer ctx b == some .num then some .num else none
  | .zero a => if infer ctx a == some .num then some .flag else none

inductive Step where
  | bind (name : String) (ty : Ty) (value : Term)
  | branch (test : Term) (body : List Step)
  deriving Lean.ToExpr

mutual
  def extend (ctx : Context) : Step → Option Context
    | .bind x ty e => if infer ctx e == some ty then some ((x, ty) :: ctx) else none
    | .branch test body =>
      if infer ctx test == some .flag && check ctx body then some ctx else none

  def check (ctx : Context) : List Step → Bool
    | [] => true
    | s :: rest => (extend ctx s).any fun next => check next rest
end

-- Generate constructor terms outside the timed command.
noncomputable def blocks : List (List Step) := by_elab
  return Lean.toExpr <| (List.range 40).map fun i =>
    let name (j : Nat) := if j == 0 then "x" else s!"v{i}_{j}"
    (List.range 12).flatMap fun j =>
      let sum := Term.add (.ref (name j)) (.ref (name (j / 2)))
      [Step.bind (name (j + 1)) .num sum,
       .branch (.zero (.ref (name (j + 1)))) [.bind "local" .num sum]]

#time example : blocks.all (check [("x", .num)]) = true := by decide +kernel
