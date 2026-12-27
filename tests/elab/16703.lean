/-!
# Eta unexpand motives in elab_as_elim procedure

https://github.com/leanprover/lean4/issues/16703
-/

/-!
This used to elaborate as `@Nat.rec (fun x => motive x) zero succ t`
-/

def Nat.myRec {motive : Nat → Sort u}
    (zero : motive .zero) (succ : (n : Nat) → motive n → motive n.succ) (t : Nat) :
    motive t :=
  Nat.rec zero succ t

/--
info: def Nat.myRec.{u} : {motive : Nat → Sort u} →
  motive Nat.zero → ((n : Nat) → motive n → motive n.succ) → (t : Nat) → motive t :=
fun {motive} zero succ t => @Nat.rec motive zero succ t
-/
#guard_msgs in
set_option pp.explicit true in
#print Nat.myRec
