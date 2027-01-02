def anyLoop [DecidableEq α] (a : α) (as : Array α) (j : Nat) : Bool :=
  if h : j < as.size then
    if a = as[j] then true else anyLoop a as (j+1)
  else
    false
termination_by as.size - j

theorem sizeOf_lt_of_anyLoop [DecidableEq α] [SizeOf α] {as : Array α} (h : anyLoop a as 0 = true) :
    sizeOf a < sizeOf as := by
  let rec aux (j : Nat) : anyLoop a as j = true → sizeOf a < sizeOf as := by
    unfold anyLoop
    intro h
    split at h
    · split at h
      next he => subst a; apply Array.sizeOf_get
      next => have ih := aux (j+1) h; assumption
    · contradiction
    termination_by as.size - j
  apply aux 0 h
