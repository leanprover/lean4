/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.Basic
import Lean.Meta.Check
import Lean.Elab.RawTerm.Subst

/-!
Type checking raw terms for `set_option raw.check true` (see `Lean.Elab.RawTerm.parse`): a kernel
check, and if that fails, locating the innermost ill-typed subterm, using the source positions the
parser recorded.
-/

namespace Lean.Elab.RawTerm
open Meta

/-- Type check `e` with the kernel, in the current local context. The kernel does not support
metavariables, so the hole metavariables `holeMVars` are replaced by free variables of the same
type. -/
public def kernelCheck (e : Expr) (holeMVars : Array Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  let mut lctx ← getLCtx
  let mut subst : Std.HashMap MVarId Expr := {}
  for m in holeMVars do
    let fid ← mkFreshFVarId
    let decl ← m.mvarId!.getDecl
    lctx := lctx.mkLocalDecl fid decl.userName (← instantiateMVars decl.type)
    subst := subst.insert m.mvarId! (.fvar fid)
  let e := if subst.isEmpty then e else e.replace fun
    | .mvar m => subst[m]?
    | _ => none
  if e.hasMVar then
    -- e.g. universe metavariables of the surrounding elaboration problem
    withLCtx' lctx (Meta.check e)
    return
  match Kernel.check (← getEnv) lctx e with
  | .ok _ => return
  | .error ex => throwError (ex.toMessageData (← getOptions))


/-- Locate a type error: check `e` (as built by the parser, with source positions of its
subterms in `positions`) bottom-up, like `Meta.check`, in a single pass. Binder bodies are
instantiated with free variables as we go (`e₁` is `e` with its loose bound variables
instantiated). Each distinct subterm `e₁` is checked once, also when it occurs many times (e.g.
through a meta-let), and all `inferType` calls share Meta's cache. As in the kernel, instantiating
binder bodies costs time proportional to the term size times the binder depth. Throws an error at
the position of the innermost ill-typed subterm. -/
public partial def locateError (srcOffset : Nat) (positions : Std.HashMap USize Nat)
    (metaUses : Std.HashMap USize (Name × Nat)) (e : Expr) (dflt : Nat) : MetaM Unit :=
  withTransparency .all <|
  withOptions (·.setBool `smartUnfolding false) do
  let seen ← IO.mkRef ({} : Std.HashSet USize)
  -- the instantiated subterms are kept alive, so that their addresses in `seen` stay unique
  let keep ← IO.mkRef (#[] : Array Expr)
  go seen keep none e e dflt
where
  /-- `via`: the meta-let whose substituted value the failing subterm is part of. -/
  fail (via : Option (Name × Nat)) (p : Nat) (msg : MessageData) : MetaM Unit := do
    let note ← match via with
      | none => pure MessageData.nil
      | some (n, defPos) =>
        let pos := (← getFileMap).toPosition ⟨srcOffset + defPos⟩
        pure <| .note m!"This term comes from the meta-let `${n}` defined at line {pos.line}, \
          column {pos.column}."
    throwErrorAt (Syntax.ofRange ⟨⟨srcOffset + p⟩, ⟨srcOffset + p + 1⟩⟩)
      m!"raw: this term is not type correct:{indentD msg}{note}"
  isTypeAt (via : Option (Name × Nat)) (p : Nat) (t : Expr) : MetaM Unit := do
    let s ← whnf (← inferType t)
    unless s.isSort do fail via p m!"type expected, got{indentExpr t}\nof type{indentExpr s}"
  /-- A hint for a raw literal `a` where a term of type `ty` is expected. -/
  litHint (a ty : Expr) : MessageData :=
    match a with
    | .lit (.natVal n) =>
      if ty.isConstOf ``Nat then .nil else
      .hint' m!"`{n}` is a raw `Nat` literal (`Expr.lit`), not a numeral of type\
        {indentExpr ty}\nNumerals are written `(@OfNat.ofNat.\{u} T {n} inst)`, typically \
        through a meta-let such as \
        `raw_let $n := fun (k : @Nat) => (@OfNat.ofNat.\{u} T k (?[] : (@OfNat.\{u} T k)));`"
    | _ => .nil
  go (seen : IO.Ref (Std.HashSet USize)) (keep : IO.Ref (Array Expr)) (via : Option (Name × Nat))
      (e e₁ : Expr) (p : Nat) : MetaM Unit := do
    -- subterms without a recorded position are reported at, and inherit `via` from, their parent
    let (p, via) := match positions[exprPtr e]? with
      | some q => (q, metaUses[exprPtr e]?)
      | none => (p, via)
    if (← seen.get).contains (exprPtr e₁) then return
    seen.modify (·.insert (exprPtr e₁))
    keep.modify (·.push e₁)
    let go := go seen keep via
    match e, e₁ with
    | .app .., .app .. =>
      -- the whole spine at once, carrying the function's type along the arguments
      let f₁ := e₁.getAppFn
      let args := e.getAppArgs
      let args₁ := e₁.getAppArgs
      go e.getAppFn f₁ p
      for i in [0:args.size] do go args[i]! args₁[i]! p
      let mut fty ← inferType f₁
      for i in [0:args₁.size] do
        unless fty.isForall do fty ← whnf fty
        let .forallE _ dom body _ := fty
          | fail via p m!"function expected{indentExpr (mkAppN f₁ (args₁.extract 0 i))}\n\
              of type{indentExpr fty}"
        let a₁ := args₁[i]!
        let aty ← inferType a₁
        unless ← isDefEq dom aty do
          let app := mkAppN f₁ (args₁.extract 0 (i + 1))
          fail via p m!"application type mismatch{indentExpr app}\n\
            argument{indentExpr a₁}\nhas type{indentExpr aty}\n\
            but is expected to have type{indentExpr dom}{litHint a₁ dom}"
        fty := body.instantiate1 a₁
    | .lam n t b bi, .lam _ t₁ b₁ _ | .forallE n t b bi, .forallE _ t₁ b₁ _ =>
      go t t₁ p
      isTypeAt via p t₁
      withLocalDecl n bi t₁ fun x => go b (b₁.instantiate1 x) p
    | .letE n t v b nd, .letE _ t₁ v₁ b₁ _ =>
      go t t₁ p; go v v₁ p
      isTypeAt via p t₁
      let vty ← inferType v₁
      unless ← isDefEq t₁ vty do
        fail via p m!"let value{indentExpr v₁}\nhas type{indentExpr vty}\n\
          but is expected to have type{indentExpr t₁}{litHint v₁ t₁}"
      withLetDecl n t₁ v₁ (nondep := nd) fun x => go b (b₁.instantiate1 x) p
    | .proj _ _ s, .proj _ _ s₁ =>
      go s s₁ p
      try discard <| inferType e₁ catch ex => fail via p ex.toMessageData
    | .mdata _ b, .mdata _ b₁ => go b b₁ p
    | _, _ => try discard <| inferType e₁ catch ex => fail via p ex.toMessageData

end Lean.Elab.RawTerm
