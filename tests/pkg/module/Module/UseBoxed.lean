module
import Module.Boxed
meta import Lean.Meta.Basic

/-! Interpret boxed selectors from the exported meta closure without importing private IR. -/

run_meta do
  for f in selectors do
    unless f #[1, 2] == #[1, 2] do throwError "incorrect boxed result"
