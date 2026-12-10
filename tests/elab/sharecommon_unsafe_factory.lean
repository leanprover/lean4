import Init.ShareCommon

/-!
Regression test for #16779: `ShareCommon.StateFactory.mk` trusts its builder to be a lawful map and
set, so it must be `unsafe`. Otherwise a safe definition could supply a lying `setFind?` and make
`State.shareCommon` return a value different from its input, which `native_decide` turns into a
proof of `False`.
-/

/--
error: (kernel) invalid declaration, it uses unsafe declaration 'ShareCommon.StateFactory.mk'
-/
#guard_msgs in
def evilFactory : ShareCommon.StateFactory :=
  ShareCommon.StateFactory.mk {
    Map := fun _ β _ _ => Option β
    mkMap := fun _ => none
    mapFind? := fun m _ => m
    mapInsert := fun _ _ v => some v
    Set := fun α _ _ => Option α
    mkSet := fun _ => none
    setFind? := fun s _ => s
    setInsert := fun _ x => some x
  }
