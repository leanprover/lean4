module

/-! Foreign calling conventions must be fixed when the declaration is made. -/

@[export early_export] public def earlyExport (s : String) : Except Nat Nat := .ok s.length
@[extern "early_extern"] public opaque earlyExtern : Nat → Except Nat Nat
@[extern c inline "#1"] def earlyInline (x : Except Nat Nat) := x

structure Wrapper where
  val : Nat

attribute [extern "wrap_nat"] Wrapper.mk
attribute [extern "unwrap_nat"] Wrapper.val

public def lateExport (s : String) : Except Nat Nat := .ok s.length

/-- error: The `[export]` attribute must be attached to the declaration of `lateExport` -/
#guard_msgs in
attribute [export late_export] lateExport

def lateExtern (n : Nat) : Except Nat Nat := .ok n

/-- error: The `[extern]` attribute must be attached to the declaration of `lateExtern` -/
#guard_msgs in
attribute [extern "late_extern"] lateExtern

set_option compiler.postponeCompile true in
def lateInline (x : Except Nat Nat) := x

/-- error: The `[extern]` attribute must be attached to the declaration of `lateInline` -/
#guard_msgs in
attribute [extern c inline "#1"] lateInline

set_option compiler.unboxResults false in
def owned (s : String) := s.length

/-- error: The `[export]` attribute must be attached to the declaration of `owned` -/
#guard_msgs in
attribute [export consume_string] owned

set_option Elab.async true

-- Attributes on speculative declarations must not write to the main environment.
public theorem discarded : True := by
  fail_if_success exact (let rec @[export unused_export] f : Nat := 1; f)
  fail_if_success exact (let rec @[extern "unused_extern"] g : Nat := 1; g)
  trivial

/-- error: Cannot apply `[export]` during asynchronous elaboration of `asyncExport` -/
#guard_msgs in
public theorem asyncExport : True :=
  let rec @[export local_export] f : True := trivial
  f

/-- error: Cannot apply `[extern]` during asynchronous elaboration of `asyncExtern` -/
#guard_msgs in
public theorem asyncExtern : True :=
  let rec @[extern "local_extern"] f : True := trivial
  f
