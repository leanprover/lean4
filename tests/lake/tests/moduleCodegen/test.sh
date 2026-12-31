#!/usr/bin/env bash
source ../common.sh

./clean.sh

# ---
# This test covers `compiler.postponeCompile`, under which Lake defers a module system module's
# code generation to a separate `leanir` step producing its `.ir.sig`, `.ir`, and `.c`.
# ---

# The rebuild tests below edit the sources, so work on a copy
copy_to_work lakefile.toml Main.lean Mixed.lean Test.lean Test Plain.lean Plain Eval.lean InServer.lean dep

# Elaboration alone does not generate code
test_run build Test.A:elabArts
test_exp ! -f .lake/build/ir/Test/A.c

# Each module's code generation is a job of its own
echo "# TEST: code generation"
test_out "Built Test.A:irArts" build Test.A:c -v
test_exp -f .lake/build/lib/lean/Test/A.ir.sig
test_exp -f .lake/build/lib/lean/Test/A.ir
test_out "Built Test.B:irArts" build Test.B:c -v
test_run build Test.C:c

# Elaboration does not need the IR of a plain `import` and so must not wait on it; `leanir` does
no_match_text 'A.ir"' .lake/build/ir/Test/B.setup.json
match_text 'A.ir"' .lake/build/ir/Test/B.irsetup.json

# A `meta import` does need the IR, as elaboration runs its code
echo "# TEST: evaluation across a meta import"
test_out "42" build Test.MetaEval -v
match_text 'A.ir"' .lake/build/ir/Test/MetaEval.setup.json

# A build that elaborates at the server level needs the IR of plain imports as well
echo "# TEST: build with Elab.inServer"
test_out "42" build InServer -v
match_text 'A.ir"' .lake/build/ir/InServer.setup.json

# The server allows `#eval` on a plainly imported definition, so it must be able to run it
echo "# TEST: server eval across a plain import"
echo '$' lake setup-file Eval.lean
"$LAKE" setup-file Eval.lean > eval.setup.json
test_cmd_eq 42 lean --setup eval.setup.json -DElab.inServer=true Eval.lean

# The generated code links and runs
echo "# TEST: link and run"
test_eq 42 exe codegen

# ---
# Tests mixing postponed and non-postponed code generation
# ---

echo "# TEST: mixed postponement"

# A library can opt back out of postponement, so that its elaboration generates code as usual
test_run build Plain.P
match_pat '"compiler\.postponeCompile":[[:space:]]*false' .lake/build/ir/Plain/P.setup.json
test_exp -f .lake/build/ir/Plain/P.c

# A postponed module can import a non-postponed one from the same package
test_out "Built Test.UsesPlain:irArts" build Test.UsesPlain:c -v
match_text 'P.ir"' .lake/build/ir/Test/UsesPlain.irsetup.json
# and from a package that does not postpone at all
test_out "Built Test.UsesDep:irArts" build Test.UsesDep:c -v
test_exp -f dep/.lake/build/ir/Dep.setup.json
no_match_text "compiler.postponeCompile" dep/.lake/build/ir/Dep.setup.json
match_text 'Dep.ir"' .lake/build/ir/Test/UsesDep.irsetup.json

# The reverse direction works as well: a module that generates code during its own elaboration
# loads the `.ir.sig` of its postponed imports, with or without `import all`
test_run build Plain.PlainImport
test_exp -f .lake/build/ir/Plain/PlainImport.c
# It is given the `.ir.sig` of a postponed import only, and no IR of a non-postponed one, whose
# signatures are in its `.olean`
match_text 'A.ir.sig"' .lake/build/ir/Plain/PlainImport.setup.json
no_match_text 'A.ir"' .lake/build/ir/Plain/PlainImport.setup.json
test_run build Plain
match_text 'P.olean"' .lake/build/ir/Plain.setup.json
no_match_text 'P.ir' .lake/build/ir/Plain.setup.json
# Under `import all`, it is given the full `.ir` instead
test_run build Plain.ImportAll
match_text 'A.ir"' .lake/build/ir/Plain/ImportAll.setup.json
test_exp -f .lake/build/ir/Plain/ImportAll.c

# The language server imports at the `.server` level, where every import's IR is loaded
echo "# TEST: mixed postponement in server mode"
echo '$' lake setup-file Plain/PlainImport.lean
"$LAKE" setup-file Plain/PlainImport.lean > plainimport.setup.json
test_cmd lean --setup plainimport.setup.json -DElab.inServer=true Plain/PlainImport.lean
# and so `#eval` works across the boundary without `import all`
echo '$' lake setup-file Plain/ServerEval.lean
"$LAKE" setup-file Plain/ServerEval.lean > servereval.setup.json
test_cmd_eq 42 lean --setup servereval.setup.json -DElab.inServer=true Plain/ServerEval.lean

# The mixture links and runs
test_eq 1123 exe mixed

# ---
# Tests that `leanir` is only rerun when needed
# ---

test_run build Test.A:c Test.B:c Test.C:c --no-build

# A non-inlinable definition's body is part of the module's IR, but not of its `.ir.sig`
echo "# TEST: irArts on a value edit"
sed_i 's/n + n/n + n + 0/' Test/A.lean
test_out "Built Test.A:irArts" build Test.A:c -v
# importers read only the `.ir.sig`, so their own IR is unaffected
test_run build Test.B:c Test.C:c --no-build

# A new public definition changes the `.ir.sig` as well
echo "# TEST: irArts on an interface edit"
test_run build Test.A:c Test.B:c Test.C:c
sed_i 's/^private def offset/public def extra : Nat := 7\nprivate def offset/' Test/A.lean
test_out "Built Test.A:irArts" build Test.A:c -v
test_out "Built Test.B:irArts" build Test.B:c -v

# The body of an inlinable definition is part of the `.ir.sig` but not of the `.olean`. A module
# that generates code during its own elaboration reads it, so it must be rebuilt as well.
echo "# TEST: non-postponed importer on an .ir.sig-only edit"
test_run build Plain.PlainImport
test_run build Plain.PlainImport --no-build
sed_i 's/n + offset/n + offset + offset/' Test/A.lean
test_out "Built Plain.PlainImport" build Plain.PlainImport -v
