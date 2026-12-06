/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Wojciech Nawrocki
-/
module

prelude
public import Lean.Widget.TaggedText
public import Lean.Widget.Basic

public section

/-! RPC infrastructure for storing and formatting code fragments, in particular `Expr`s,
with environment and subexpression information. -/

namespace Lean.Widget
open Server

/-- A tag indicating the diff status of the expression. Used when showing tactic diffs. -/
inductive DiffTag where
  | wasChanged
  | willChange
  | wasDeleted
  | willDelete
  | wasInserted
  | willInsert
  deriving ToJson, FromJson

/-- Information about a span within pretty-printed Lean code.

In prior versions, tagged spans corresponded to subexpressions 1:1.
The name `SubexprInfo` is kept for backwards compatibility. -/
structure SubexprInfo where
  /-- An `Elab.Info` node describing the semantics of this span.
  Some spans (e.g. isolated keywords) have no `info`. -/
  info? : Option (WithRpcRef Lean.Elab.InfoWithCtx) := none
  /-- When the span corresponds to a subexpression,
  this is its position within the top-level expression.
  See `Lean.SubExpr`. -/
  subexprPos? : Option Lean.SubExpr.Pos := none
  -- TODO(WN): add fields for semantic highlighting
  -- kind : Lsp.SymbolKind
  /-- In certain situations such as when goal states change between positions in a tactic-mode proof,
  we can show subexpression-level diffs between two expressions. This field asks the renderer to
  display the subexpression as in a diff view (e.g. red/green like `git diff`). -/
  diffStatus? : Option DiffTag := none
  deriving RpcEncodable

/-- Adapts `SubexprInfo` for `.v0` clients, where `info` and `subexprPos` are non-optional.
Returns `none` for tags that should not be sent to `.v0` clients. -/
def SubexprInfo.toV0? (i : SubexprInfo) : Option SubexprInfo :=
  i.info?.map fun _ => { i with subexprPos? := some (i.subexprPos?.getD .root) }

/-- Pretty-printed syntax (usually but not necessarily an `Expr`) tagged with additional data. -/
structure CodeWithInfos where
  tt : TaggedText SubexprInfo
  deriving Inhabited

instance : RpcEncodable CodeWithInfos where
  rpcEncode a := do
    let tt : TaggedText SubexprInfo :=
      match (← get).subexprInfoVersion with
      | .v0 => a.tt.filterMap (·.toV0?)
      | .v1 => a.tt
    rpcEncode tt
  rpcDecode j := do
    let tt ← rpcDecode j
    return ⟨tt⟩

def CodeWithInfos.mergePosMap [Monad m] (merger : SubexprInfo → α → m SubexprInfo)
    (pm : Lean.SubExpr.PosMap α) (c : CodeWithInfos) : m CodeWithInfos := do
  if pm.isEmpty then return c
  let tt' ← c.tt.mapM (fun (info : SubexprInfo) =>
    match info.subexprPos?.bind pm.get? with
    | some a => merger info a
    | none => pure info)
  return ⟨tt'⟩

def CodeWithInfos.stripTags (c : CodeWithInfos) : String :=
  c.tt.stripTags

@[deprecated CodeWithInfos.stripTags (since := "2026-12-06")]
def CodeWithInfos.pretty := CodeWithInfos.stripTags

def SubexprInfo.withDiffTag (tag : DiffTag) (c : SubexprInfo) : SubexprInfo :=
  { c with diffStatus? := some tag }

/-- Tags pretty-printed code with infos from the delaborator. -/
partial def tagCodeInfos (ctx : Elab.ContextInfo) (infos : SubExpr.PosMap Elab.Info)
    (tt : TaggedText (Nat × Nat)) : BaseIO CodeWithInfos :=
  return ⟨← go tt⟩
where
  go (tt : TaggedText (Nat × Nat)) : BaseIO (TaggedText SubexprInfo) :=
    tt.rewriteM fun (n, _) subTt => do
      match infos.get? n with
      | none   => go subTt
      | some i =>
        let t : SubexprInfo := {
          info? := ← some <$> WithRpcRef.mk { ctx, info := i, children := .empty }
          subexprPos? := if SubExpr.Pos.isExtra n then none else some n
        }
        return TaggedText.tag t (← go subTt)

open PrettyPrinter Delaborator in
/--
Pretty prints the expression `e` using delaborator `delab`, returning an object that represents
the pretty printed syntax paired with information needed to support hovers.
-/
def ppExprTagged (e : Expr) (delab : Delab := Delaborator.delab) : MetaM CodeWithInfos := do
  if pp.raw.get (← getOptions) then
    let e ← if getPPInstantiateMVars (← getOptions) then instantiateMVars e else pure e
    return ⟨.text (toString e)⟩
  let ⟨fmt, infos⟩ ← PrettyPrinter.ppExprWithInfos e (delab := delab)
  let tt := TaggedText.prettyTagged fmt
  let ctx := {
    env           := (← getEnv)
    mctx          := (← getMCtx)
    options       := (← getOptions)
    currNamespace := (← getCurrNamespace)
    openDecls     := (← getOpenDecls)
    fileMap       := default
    ngen          := (← getNGen)
  }
  tagCodeInfos ctx infos tt

end Lean.Widget
