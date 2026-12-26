module

/-!
With synchronous elaboration, a private theorem declared under `backward.privateInPublic`
must be available in subsequent public signatures, just as in asynchronous elaboration.
-/

set_option Elab.async false

set_option backward.privateInPublic true in
private theorem hiddenProof : True := trivial

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
public theorem usesProof : hiddenProof = True.intro := rfl

set_option linter.unusedVariables true

#guard_msgs in
set_option backward.privateInPublic true in
private theorem proofInfo (h : True) : True := by exact h
