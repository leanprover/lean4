/-!
Smart unfolding must not fail when a `match` that guards a recursive call is stuck, but sits in an
argument that reduction discards: the second argument of `&&`/`||`, or the branch of
`cond`/`ite`/`dite` that is not taken.

In each function below, the nested `match n` is stuck because `n` is a free variable, and
`xs := []` makes the argument containing it irrelevant.
-/

def fAnd : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n+1 => !xs.isEmpty && match n with
    | 0 => true
    | m+1 => fAnd xs m

example (n : Nat) : fAnd [] (n+1) = false := rfl

def fOr : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n+1 => xs.isEmpty || match n with
    | 0 => false
    | m+1 => fOr xs m

example (n : Nat) : fOr [] (n+1) = true := rfl

def fCond : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n+1 => bif xs.isEmpty then false else match n with
    | 0 => true
    | m+1 => fCond xs m

example (n : Nat) : fCond [] (n+1) = false := rfl

def fIte : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n+1 => if xs.isEmpty then false else match n with
    | 0 => true
    | m+1 => fIte xs m

example (n : Nat) : fIte [] (n+1) = false := rfl

def fDIte : List Nat → Nat → Bool
  | _, 0 => true
  | xs, n+1 => if _ : xs.isEmpty then false else match n with
    | 0 => true
    | m+1 => fDIte xs m

example (n : Nat) : fDIte [] (n+1) = false := rfl

/-! Self-recursion: the nested `match` is in the `then` branch, and the condition is false. -/

inductive C where
  | a (x : C)
  | u

def C.f : C → C → Bool
  | l, r =>
    if h : l.ctorIdx = r.ctorIdx then
      match l, r, h with
      | .a x, .a x', _ => C.f x x'
      | .u, .u, _ => true
    else false
  termination_by structural l _ => l

example : C.f (.a .u) .u = false := by decide

/-! Mutual recursion: `A.f` calls only `B.f`. -/

mutual
inductive A where
  | a (b : B)
  | u
inductive B where
  | b (a : A)
end

mutual
def A.f : A → A → Bool
  | l, r =>
    if h : l.ctorIdx = r.ctorIdx then
      match l, r, h with
      | .a x, .a x', _ => B.f x x'
      | .u, .u, _ => true
    else false
  termination_by structural l _ => l
def B.f : B → B → Bool
  | .b x, .b x' => A.f x x'
  termination_by structural l _ => l
end

example : A.f (.a (.b .u)) .u = false := by decide

/-! Mutual recursion through `&&`. -/

mutual
inductive T where
  | mk (specs : List Nat) (d : Option D)
inductive D where
  | ptr (t : T)
end

mutual
def T.ok : T → Bool
  | ⟨specs, d⟩ => !specs.isEmpty && (match d with | none => true | some d => D.ok d)
  termination_by structural t => t
def D.ok : D → Bool
  | .ptr t => T.ok t
  termination_by structural d => d
end

example (d : Option D) : T.ok ⟨[], d⟩ = false := rfl
