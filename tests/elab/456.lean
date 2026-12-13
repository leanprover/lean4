set_option pp.mvars false

/--
error: Application type mismatch: The argument
  fun s => ?_ s
has type
  Prop → Prop
of sort `Type` but is expected to have type
  ?_ → Prop
of sort `Sort (max 1 u)` in the application
  { s // ?_ s }
-/
#guard_msgs in
def A : Sort u := { s : Prop // _ }
