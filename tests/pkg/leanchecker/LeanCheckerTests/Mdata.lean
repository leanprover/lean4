-- Test: an export written with `--export-mdata` is read back.

def f (x : Nat) : Nat :=
  have _h : x = x := rfl
  x + 1
