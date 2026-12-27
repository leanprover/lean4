module
public import Lean
public meta import Lean

/-!
Kernel `whnf_core` regression from #16790: the term after a β step of `whnf_core` must be looked
up in the `whnf_core` cache. Without the lookup the number of `whnf_core` calls in this test is
exponential in `n`.

The test checks `Env.mem (s n) = Env.mem (s' n)` with `Eq.refl`, where `s k` is `start r []` with
`step` applied `k` times, and `s' k` is `start E1 []` with `step` applied `k` times.

The kernel unfolds `Env.tags (s k)` to `(fun self => self.2) (s k)`. Two kinds of `whnf_core`
calls reach the term `(s k).2`:

1. `whnf_core` with `cheap_proj := true` on `(fun self => self.2) (s k)`. The β step gives
   `(s k).2`. With `cheap_proj := true` the structure `s k` is not unfolded, so the projection is
   stuck and the call returns `(s k).2`. A call with `cheap_proj := true` stores nothing.
2. `whnf_core` with `cheap_proj := false` on `(s k).2`. It reduces `s k` to a constructor
   application, returns its second field `f`, and stores `(s k).2 ↦ f`. For `k = 0` the field `f`
   is `Env.tags r`.

Call 1 is made again after call 2. The term after its β step, `(s k).2`, is the key that call 2
stored.

If `whnf_core` looks this term up, call 1 finds the entry and returns `f`.

#16790 does not look up the term after a β step. Then call 1 returns the stuck projection
`(s k).2` every time. `is_def_eq_core`, the caller, then compares the second fields of `s k` and
`s' k` twice, and each comparison makes call 1 for `k - 1` again. The number of calls of kind 1
doubles with each `step`. For the innermost term, `(fun self => self.2) r`, and
`n = 2, ..., 8` it is 11, 27, 59, 123, 251, 507, 1019. With the lookup it is
8, 13, 18, 23, 28, 33, 38.
-/

open Lean Meta

@[expose] public section

structure Env where
  plat : Nat
  tags : Nat
  mem : List Nat

def E1 : Env := ⟨7, 0, []⟩
def start (r : Env) (m : List Nat) : Env := { r with plat := 7, mem := m }
def step (e : Env) : Env := { e with mem := e.plat :: e.mem, tags := e.tags + 1 }

/-- Checks `∀ r, mem (step^n (start r [])) = mem (step^n (start E1 []))` in the kernel with the
proof `fun r => Eq.refl _`, and prints the time the kernel takes. -/
meta def runBench (n : Nat) : MetaM Unit := do
  let listNat := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
  let side (root : Expr) : Expr :=
    mkApp (mkConst ``Env.mem) (Nat.iterate (mkApp (mkConst ``step)) n (mkApp2 (mkConst ``start) root nil))
  let lhs := side (mkBVar 0)
  let type := .forallE `r (mkConst ``Env) (mkApp3 (mkConst ``Eq [1]) listNat lhs (side (mkConst ``E1))) .default
  let value := .lam `r (mkConst ``Env) (mkApp2 (mkConst ``Eq.refl [1]) listNat lhs) .default
  let decl := .thmDecl { name := `t, levelParams := [], type, value }
  let env ← getEnv
  let opts ← getOptions
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ =>
    env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none
  let t1 ← IO.monoNanosNow
  if let .error ex := r then
    throwError "kernel rejected the proof for n = {n}: {ex.toMessageData opts}"
  IO.println s!"measurement: kernel_{n} {(t1 - t0).toFloat / 1e9} s"

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let ns := if bench then [50, 100, 150, 200] else [20, 40]
  for n in ns do
    runBench n
