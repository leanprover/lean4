/-
Copyright (c) 2022 Henrik Böving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

public import Verif.VerifiedLcnfImpure.Base.CompilerM
import all Lean.Compiler.LCNF.Basic

/-!
The subset of `Lean.Compiler.LCNF.FVarUtil` used by the translated passes, over the replacement
`CompilerM`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

class TraverseFVar (α : Type) where
  mapFVarM {m : Type → Type} [MonadLiftT CompilerM m] [Monad m] (f : FVarId → m FVarId) (val : α) : m α
  forFVarM {m : Type → Type} [Monad m] (f : FVarId → m Unit) (val : α) : m Unit

export TraverseFVar (mapFVarM forFVarM)

def Expr.mapFVarM [MonadLiftT CompilerM m] [Monad m] (f : FVarId → m FVarId) (e : Expr) : m Expr := do
  if e.hasFVar then
    match e with
    | .app fn arg => return e.updateApp! (← mapFVarM f fn) (← mapFVarM f arg)
    | .fvar fvarId => return e.updateFVar! (← f fvarId)
    | .lam _ ty body _ => return e.updateLambdaE! (← mapFVarM f ty) (← mapFVarM f body)
    | .forallE _ ty body _ => return e.updateForallE! (← mapFVarM f ty) (← mapFVarM f body)
    | .bvar .. | .sort .. => return e
    | .mdata .. | .const .. | .lit .. => return e
    | .letE ..  | .proj .. | .mvar .. => unreachable! -- LCNF types do not have this kind of expr
  else
    return e

def Expr.forFVarM [Monad m] (f : FVarId → m Unit) (e : Expr) : m Unit := do
  if e.hasFVar then
    match e with
    | .app fn arg =>
      forFVarM f fn
      forFVarM f arg
    | .fvar fvarId => f fvarId
    | .lam _ ty body .. =>
      forFVarM f ty
      forFVarM f body
    | .forallE _ ty body .. =>
      forFVarM f ty
      forFVarM f body
    | .bvar .. | .sort .. => return
    | .mdata .. | .const .. | .lit .. => return
    | .mvar .. | .letE .. | .proj .. => unreachable! -- LCNF types do not have this kind of expr
  else
    return ()

instance : TraverseFVar Expr where
  mapFVarM := Expr.mapFVarM
  forFVarM := Expr.forFVarM

def Arg.mapFVarM [MonadLiftT CompilerM m] [Monad m] (f : FVarId → m FVarId) (arg : Arg pu) : m (Arg pu) := do
  match arg with
  | .erased => return .erased
  | .type e _ => return arg.updateType! (← TraverseFVar.mapFVarM f e)
  | .fvar fvarId => return arg.updateFVar! (← f fvarId)

def Arg.forFVarM [Monad m] (f : FVarId → m Unit) (arg : Arg pu) : m Unit := do
  match arg with
  | .erased => return ()
  | .type e _ => TraverseFVar.forFVarM f e
  | .fvar fvarId => f fvarId

instance : TraverseFVar (Arg pu) where
  mapFVarM := Arg.mapFVarM
  forFVarM := Arg.forFVarM

def LetValue.mapFVarM [MonadLiftT CompilerM m] [Monad m] (f : FVarId → m FVarId) (e : LetValue pu) : m (LetValue pu) := do
  match e with
  | .lit .. | .erased => return e
  | .proj _ _ fvarId _ | .oproj _ fvarId _ | .sproj _ _ fvarId _ | .uproj _ fvarId _ =>
    return e.updateProj! (← f fvarId)
  | .const _ _ args _ | .pap _ args _ | .fap _ args _ | .ctor _ args _ =>
    return e.updateArgs! (← args.mapM (TraverseFVar.mapFVarM f))
  | .fvar fvarId args => return e.updateFVar! (← f fvarId) (← args.mapM (TraverseFVar.mapFVarM f))
  | .reset n fvarId _ => return e.updateReset! n (← f fvarId)
  | .reuse fvarId i updateHeader args _ =>
    return e.updateReuse! (← f fvarId) i updateHeader (← args.mapM (TraverseFVar.mapFVarM f))
  | .box ty fvarId _ => return e.updateBox! ty (← f fvarId)
  | .unbox fvarId _ => return e.updateUnbox! (← f fvarId)
  | .isShared fvarId _ => return e.updateIsShared! (← f fvarId)

def LetValue.forFVarM [Monad m] (f : FVarId → m Unit) (e : LetValue pu) : m Unit := do
  match e with
  | .lit .. | .erased => return ()
  | .proj _ _ fvarId _ | .oproj _ fvarId _ | .sproj _ _ fvarId _ | .uproj _ fvarId _
  | .reset _ fvarId _ | .box _ fvarId _ | .unbox fvarId _ | .isShared fvarId _ => f fvarId
  | .const _ _ args _ | .pap _ args _ | .fap _ args _ | .ctor _ args _ =>
    args.forM (TraverseFVar.forFVarM f)
  | .fvar fvarId args | .reuse fvarId _ _ args _ => f fvarId; args.forM (TraverseFVar.forFVarM f)

instance : TraverseFVar (LetValue pu) where
  mapFVarM := LetValue.mapFVarM
  forFVarM := LetValue.forFVarM

end Lean.Compiler.LCNF
