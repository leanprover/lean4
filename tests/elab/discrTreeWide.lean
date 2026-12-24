module

import Lean

/-!
Check persistent updates of wide discrimination trees against ordinary insertion, including
updates of imported trees, repeated keys, wildcards and traversal order.
-/

open Lean Meta DiscrTree

opaque f : Nat → Nat

private def rootKey := Key.const ``f 1
private def path (i : Nat) := #[rootKey, Key.lit (.natVal i)]

run_meta do
  let entries := (Array.range 512).map fun i => (path (511 - i), 511 - i)
  let imported := ofModuleRoots #[moduleRootsOf entries[:256], moduleRootsOf entries[256:]]
  let mut fresh : DiscrTree Nat := {}
  for (ks, v) in entries do
    fresh := fresh.insertKeyValuePersistent ks v
  unless fresh.toArray == imported.toArray do throwError "incorrect insertion order"
  let mut d := imported
  let mut ref := imported
  -- A one-off insertion such as `simp [h]` should only allocate the changed path.
  let one := imported.insertKeyValuePersistent (path 128) 512
  let some (.wide _ cs) := one.root.find? rootKey | throwError "expected a wide node"
  unless cs.base.size == 512 && cs.updates.size == 1 do throwError "rebuilt imported children"
  let more := #[(path 128, 128), (path 128, 512), (#[rootKey, .star], 513), (path 600, 600),
    (#[rootKey], 601), (#[rootKey, .const ``Nat.succ 1, .star], 602)]
  for (ks, v) in more do
    d := d.insertKeyValuePersistent ks v
    ref := ref.insertKeyValue ks v
    fresh := fresh.insertKeyValue ks v
  let some t := d.root.find? rootKey | throwError "missing root"
  unless t matches .wide .. do throwError "expected a wide node"
  unless imported.getEntriesWithKeys (path 128) == #[128] do throwError "changed old tree"
  unless t.nodeValues == #[601] && t.starChild?.isSome && t.hasChildren do
    throwError "incorrect root values or children"
  unless d.toArray == ref.toArray && fresh.toArray == ref.toArray && d.size == ref.size do
    throwError "incorrect fold order"
  let prune (t : DiscrTree Nat) := (t.mapArrays (·.filter (· % 2 == 0))).toArray
  unless prune d == prune ref do
    throwError "incorrect pruning"
  for (ks, _) in entries ++ more do
    unless d.getEntriesWithKeys ks == ref.getEntriesWithKeys ks do
      throwError "incorrect values for {ks}"
  let x ← mkFreshExprMVar (mkConst ``Nat)
  for arg in #[mkNatLit 128, mkNatLit 600, mkNatLit 700, mkNatSucc x, x] do
    let q := mkApp (mkConst ``f) arg
    unless (← d.getMatch q) == (← ref.getMatch q) && (← d.getUnify q) == (← ref.getUnify q) do
      throwError "lookup mismatch for {q}"
