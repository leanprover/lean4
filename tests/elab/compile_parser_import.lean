module
public import Lean.Parser.Extension
import all Lean.Parser.Extension
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Fuse parser entry conversion and insertion while preserving global and scoped entries. -/

open Lean Parser Compiler LCNF
set_option compiler.postponeCompile false

public def loadEntries (as : Array (Array (ScopedEnvExtension.Entry ParserExtension.OLeanEntry))) :=
  ScopedEnvExtension.addImportedGlobals ParserExtension.mkInitial
    ParserExtension.OLeanEntry.toEntry ParserExtension.addEntryImpl as

run_meta do
  let ctx : ImportM.Context := { env := ← getEnv, opts := {} }
  let s ← loadEntries #[#[.global (.kind `globalKind), .scoped `ns (.kind `scopedKind)], #[],
                        #[.global (.kind `otherKind)]] ctx
  unless s.kinds.contains `globalKind && s.kinds.contains `otherKind && !s.kinds.contains `scopedKind do
    throwError "incorrect imported kinds"
  let (decls, _) ← collectUsedDecls #[``loadEntries]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  if c.contains " = l_Lean_Parser_ParserExtension_addEntryImpl(" then
    throwError "parser entry passed to a separate call"
