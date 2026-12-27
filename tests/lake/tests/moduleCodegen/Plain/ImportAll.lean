module

import all Test.A

/-!
Like `PlainImport`, but with `import all`, under which a module that generates code during its own
elaboration reads the import's full `.ir` rather than its `.ir.sig`.
-/

public def fromPlain : Nat := twice 10
