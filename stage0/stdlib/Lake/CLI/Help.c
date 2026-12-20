// Lean compiler output
// Module: Lake.CLI.Help
// Imports: public import Init.Data.ToString import Lake.Version import Lake.Config.Defaults
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
extern lean_object* l_Lake_defaultMaxRevs;
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lake_defaultMaxTransfers;
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lake_uiVersionString;
static const lean_string_object l_Lake_usage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6772, .m_capacity = 6772, .m_length = 6771, .m_data = "\n\nUSAGE:\n  lake [OPTIONS] <COMMAND>\n\nCOMMANDS:\n  new <name> <temp>     create a Lean package in a new directory\n  init <name> <temp>    create a Lean package in the current directory\n  build <targets>...    build targets\n  query <targets>...    build targets and output results\n  exe <exe> <args>...   build an exe and run it in Lake's environment\n  samply <exe>          profile an exe with samply and demangle Lean names\n  check-build           check if any default build targets are configured\n  test                  test the package using the configured test driver\n  check-test            check if there is a properly configured test driver\n  lint                  lint the package\n  check-lint            check if there is a properly configured lint driver\n  clean                 remove build outputs\n  shake                 minimize imports in source files\n  comparator            judge a solution against a challenge\n  check                 check this project against external checker(s)\n  env <cmd> <args>...   execute a command in Lake's environment\n  lean <file>           elaborate a Lean file in Lake's context\n  update                update dependencies and save them to the manifest\n  pack                  pack build artifacts into an archive for distribution\n  unpack                unpack build artifacts from an distributed archive\n  upload <tag>          upload build artifacts to a GitHub release\n  cache                 manage the Lake cache\n  script                manage and run workspace scripts\n  scripts               shorthand for `lake script list`\n  run <script>          shorthand for `lake script run`\n  translate-config      change language of the package configuration\n  serve                 start the Lean language server\n\nBASIC OPTIONS:\n  --version             print version and exit\n  --help, -h            print help of the program or a command and exit\n  --dir, -d=file        use the package configuration in a specific directory\n  --file, -f=file       use a specific file for the package configuration\n  -K key[=value]        set the configuration file option named key\n  --old                 only rebuild modified modules (ignore transitive deps)\n  --rehash, -H          hash all files for traces (do not trust `.hash` files)\n  --update              update dependencies on load (e.g., before a build)\n  --packages=file       JSON file of package entries that override the manifest\n  --reconfigure, -R     elaborate configuration files instead of using OLeans\n  --keep-toolchain      do not update toolchain on workspace update\n  --allow-empty         accept bare builds with no default targets configured\n  --no-build            exit immediately if a build target is not up-to-date\n  --fail-fast           stop scheduling new build jobs after the first required failure\n  --no-cache            build packages locally; do not download build caches\n  --try-cache           attempt to download build caches for supported packages\n  --json, -J            output JSON-formatted results (in `lake query`,\n                        `lake check` and `lake comparator`)\n  --text                output results as plain text (in `lake query`)\n  --sandbox             run the code of the package and its dependencies\n                        in a sandbox (see SANDBOX)\n  --inadvisably-no-sandbox\n                        run that code without a sandbox even where one was\n                        asked for\n\nOUTPUT OPTIONS:\n  --quiet, -q           hide informational logs and the progress indicator\n  --verbose, -v         show trace logs (command invocations) and built targets\n  --ansi, --no-ansi     toggle the use of ANSI escape codes to prettify output\n  --log-level=lv        minimum log level to output on success\n                        (levels: trace, info, warning, error)\n  --fail-level=lv       minimum log level to fail a build (default: error)\n  --iofail              fail build if any I/O or other info is logged\n                        (same as --fail-level=info)\n  --wfail               fail build if warnings are logged\n                        (same as --fail-level=warning)\n\nSANDBOX:\n  The built-in Lake sandbox can be enabled by either passing `--sandbox`\n  or by setting the environment variable `LAKE_SANDBOX=1`. When enabled the\n  sandbox will isolate Lake commands from most of the system and use a separate\n  local cache if one is configured. Crucially, two Lake commands running in the\n  sandbox in different projects may still influence each other if a local Lake\n  cache is being used. The Lake cache used by the sandbox is however isolated\n  from the one used by the non-sandboxed commands. Furthermore, executing an\n  unsandboxed Lake command in a package that previously executed a sandboxed\n  one is not secure. Using the sandbox requires having `bwrap` (bubblewrap)\n  installed on Linux and nothing additional on MacOS. The is sandbox\n  not supported on Windows.\n\n  The precise guarantees of the sandbox depend on the commands being run\n  as some commands require more access to the system to be sensible.\n\n  The commands for building a package (`lake build`), executing its binaries\n  (`lake exe`), running its tests (`lake test`), running the linter\n  (`lake lint`) running a command in its lake environment (`lake env`),\n  and running its scripts (`lake script`, `lake run`):\n  - generally have read-only access to the entire file system\n  - do not see the home directories, `/run`, `/var`, and `/tmp`\n  - may write to `.lake` and the cache of the sandbox if configured\n  - may run a dependency resolution step that is additionally able to edit\n    `lean-toolchain`, `lake-manifest.json` and has network access. Note that\n    this step can evaluate arbitrary code inside of `lakefile.lean` and\n    potential dependencies with network access. The remaining part of the\n    command does not have network access.\n  Additionally, only Lean's, Lake's and a few common environment variables are\n  kept.\n\n  Updating dependencies (`lake update`) or running `lake build --update` has the\n  same access as the dependency resolution step in a sandboxed build.\n\n  Commands that are expected to interact with the package source, such as\n  `lake lint --record-exceptions`, `lake shake --fix`, and\n  `lake translate-config` additionally get write access to the entire package\n  directory except `.git`.\n\n  `lake new`, `lake init`, `lake cache`, `lake upload` and `lake samply` are\n  not sandboxed. `lake check` and `lake comparator` have a sandbox of their\n  own, which the environment cannot turn off.\n\n  `--inadvisably-no-sandbox` and `LAKE_INADVISABLY_NO_SANDBOX=1` disable the\n  sandbox and take precedence over `--sandbox` and `LAKE_SANDBOX=1`.\n\nSee `lake help <command>` for more information on a specific command."};
static const lean_object* l_Lake_usage___closed__0 = (const lean_object*)&l_Lake_usage___closed__0_value;
static lean_once_cell_t l_Lake_usage___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_usage___closed__1;
LEAN_EXPORT lean_object* l_Lake_usage;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_newInitHelp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 627, .m_capacity = 627, .m_length = 626, .m_data = "If you are using Lake through Elan (which is standard), you can create a\npackage with a specific Lean version via the `+` option.\n\nThe initial configuration and starter files are based on the template:\n\n  std                   library and executable; default\n  exe                   executable only\n  lib                   library only\n  math-lax              library only with a Mathlib dependency\n  math                  library with Mathlib standards for linting and workflows\n\nTemplates can be suffixed with `.lean` or `.toml` to produce a Lean or TOML\nversion of the configuration file, respectively. The default is TOML."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_newInitHelp___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_newInitHelp___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_newInitHelp = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_newInitHelp___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpNew___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 739, .m_capacity = 739, .m_length = 738, .m_data = "Create a Lean package in a new directory\n\nUSAGE:\n  lake [+<lean-version>] new <name> [<template>][.<language>]\n\nIf you are using Lake through Elan (which is standard), you can create a\npackage with a specific Lean version via the `+` option.\n\nThe initial configuration and starter files are based on the template:\n\n  std                   library and executable; default\n  exe                   executable only\n  lib                   library only\n  math-lax              library only with a Mathlib dependency\n  math                  library with Mathlib standards for linting and workflows\n\nTemplates can be suffixed with `.lean` or `.toml` to produce a Lean or TOML\nversion of the configuration file, respectively. The default is TOML."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpNew___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpNew___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpNew = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpNew___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpInit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 845, .m_capacity = 845, .m_length = 844, .m_data = "Create a Lean package in the current directory\n\nUSAGE:\n  lake [+<lean-version>] init [<name>] [<template>][.<language>]\n\nIf you are using Lake through Elan (which is standard), you can create a\npackage with a specific Lean version via the `+` option.\n\nThe initial configuration and starter files are based on the template:\n\n  std                   library and executable; default\n  exe                   executable only\n  lib                   library only\n  math-lax              library only with a Mathlib dependency\n  math                  library with Mathlib standards for linting and workflows\n\nTemplates can be suffixed with `.lean` or `.toml` to produce a Lean or TOML\nversion of the configuration file, respectively. The default is TOML.\n\nYou can create a package with current directory's name via `lake init .`\nor a bare `lake init`."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpInit___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpInit___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpInit = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpInit___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpBuild___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2827, .m_capacity = 2827, .m_length = 2826, .m_data = "Build targets\n\nUSAGE:\n  lake build [<targets>...] [-o <mappings>] [--package <name>]\n\nA target is specified with a string of the form:\n\n  [@[<package>]/][<target>|[+]<module>][:<facet>]\n\nYou can also use the source path of a module as a target. For example,\n\n  lake build Foo/Bar.lean:o\n\nwill build the Lean module (within the workspace) whose source file is\n`Foo/Bar.lean` and compile the generated C file into a native object file.\n\nThe `@` and `+` markers can be used to disambiguate packages and modules\nfrom file paths or other kinds of targets (e.g., executables or libraries).\n\nLIBRARY FACETS:         build the library's ...\n  elabArts              elaboration artifacts (*.olean, *.ilean files)\n  irArts (default)      compilation artifacts (*.ir, *.ir.sig, *.c files)\n  static                static artifact (*.a file)\n  shared                shared artifact (*.so, *.dll, or *.dylib file)\n\nMODULE FACETS:          build the module's ...\n  deps                  dependencies (e.g., imports, shared libraries, etc.)\n  elabArts              elaboration artifacts (*.olean, *.ilean files)\n  irArts (default)      compilation artifacts (*.ir, *.ir.sig, *.c files)\n  olean                 OLean (binary blob of Lean data for importers)\n  ilean                 ILean (binary blob of metadata for the Lean LSP server)\n  c                     compiled C file\n  bc                    compiled LLVM bitcode file\n  c.o                   compiled object file (of its C file)\n  bc.o                  compiled object file (of its LLVM bitcode file)\n  o                     compiled object file (of its configured backend)\n  dynlib                shared library (e.g., for `--load-dynlib`)\n\nTARGET EXAMPLES:        build the ...\n  a                     default facet(s) of target `a`\n  @a                    default target(s) of package `a`\n  +A                    default facet(s) of module `A`\n  @/a                   default facet(s) of target `a` of the root package\n  @a/b                  default facet(s) of target `b` of package `a`\n  @a/+A:c               C file of module `A` of package `a`\n  :foo                  facet `foo` of the root package\n\nA bare `lake build` command will build the default target(s) of the root\npackage. Package dependencies are not updated during a build.\n\nWith the Lake cache enabled, Lake can track the targets the build covers\n(both those up-to-date and those newly built) and write the input-to-outputs\nmappings of each to a file specified by the `-o` option. By default, with `-o`,\nLake will track the targets of the root package, use `--package` to select a\ndifferent one. These mappings can then be used to upload the build artifacts\nto a remote cache with `lake cache put`. This will only include the artifacts\nfrom the covered targets. Other targets in the package will not be tracked."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpBuild___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpBuild___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpBuild = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpBuild___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpQuery___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 512, .m_capacity = 512, .m_length = 511, .m_data = "Build targets and output results\n\nUSAGE:\n  lake query [<targets>...]\n\nBuilds a set of targets, reporting progress on standard error and outputting\nthe results on standard out. Target results are output in the same order they\nare listed and end with a newline. If `--json` is set, results are formatted as\nJSON. Otherwise, they are printed as raw strings. Targets which do not have\noutput configured will be printed as an empty string or `null`.\n\nSee `lake help build` for information on and examples of targets."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpQuery___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpQuery___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpQuery = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpQuery___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCheckBuild___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 305, .m_capacity = 305, .m_length = 304, .m_data = "Check if any default build targets are configured\n\nUSAGE:\n  lake check-build\n\nExits with code 0 if the workspace's root package has any\ndefault targets configured. Errors (with code 1) otherwise.\n\nDoes NOT verify that the configured default targets are valid.\nIt merely verifies that some are specified.\n"};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCheckBuild___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCheckBuild___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCheckBuild = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCheckBuild___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpUpdate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 713, .m_capacity = 713, .m_length = 712, .m_data = "Update dependencies and save them to the manifest\n\nUSAGE:\n  lake update [<package>...]\n\nALIAS: lake upgrade\n\nUpdates the Lake package manifest (i.e., `lake-manifest.json`),\ndownloading and upgrading packages as needed. For each new (transitive) git\ndependency, the appropriate commit is cloned into a subdirectory of\n`packagesDir`. No copy is made of local dependencies.\n\nIf a set of packages are specified, said dependencies are upgraded to\nthe latest version compatible with the package's configuration (or removed if\nremoved from the configuration). If there are dependencies on multiple versions\nof the same package, the version materialized is undefined.\n\nA bare `lake update` will upgrade all dependencies."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpUpdate___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpUpdate___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpUpdate = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpUpdate___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpTest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 617, .m_capacity = 617, .m_length = 616, .m_data = "Test the workspace's root package using its configured test driver\n\nUSAGE:\n  lake test [-- <args>...]\n\nA test driver can be configured by either setting the 'testDriver'\npackage configuration option or by tagging a script, executable, or library\n`@[test_driver]`. A definition in a dependency can be used as a test driver\nby using the `<pkg>/<name>` syntax for the 'testDriver' configuration option.\n\nA script test driver will be run with the  package configuration's\n`testDriverArgs` plus the CLI `args`. An executable test driver will be\nbuilt and then run like a script. A library test driver will just be built.\n"};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpTest___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpTest___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpTest = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpTest___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCheckTest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 344, .m_capacity = 344, .m_length = 343, .m_data = "Check if there is a properly configured test driver\n\nUSAGE:\n  lake check-test\n\nExits with code 0 if the workspace's root package has a properly\nconfigured lint driver. Errors (with code 1) otherwise.\n\nDoes NOT verify that the configured test driver actually exists in the\npackage or its dependencies. It merely verifies that one is specified.\n"};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCheckTest___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCheckTest___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCheckTest = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCheckTest___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpLint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3438, .m_capacity = 3438, .m_length = 3437, .m_data = "Lint the workspace's root package\n\nUSAGE:\n  lake lint [OPTIONS] [<MODULE>...] [-- <args>...]\n\nBy default, runs the package's configured lint driver. If `builtinLint` is\nset to `true` in the package configuration, builtin lints also run.\n\nBuiltin linting (`--builtin-lint`, `--builtin-only`, `--linters`,\n`--lint-only`, or `builtinLint = true` in the package configuration) drives a\nbuild of the targeted modules with the requested linter options enabled.\nThe lint driver path on its own does not trigger a build.\n\nWhich environment linters run on a declaration is determined by the linter\noptions in effect when that declaration was built (e.g. via `set_option` in\nthe source, or via `--linters`/`--lint-only` below). Both override those\noptions for the lint build; `--lint-only` additionally restricts the reported\noutput to exactly the linters its spec enables.\n\nPositional `MODULE` arguments narrow only the builtin lints; if omitted,\nthe workspace's default target roots are used. The lint driver is invoked\nwith `lintDriverArgs` from the package config plus any arguments after\n`--`; the `MODULE` list is not passed to it.\n\nOPTIONS:\n  --builtin-lint        run builtin environment and text linters\n  --builtin-only        run only builtin linters, skip the lint driver\n  --linters <spec>      override linter options for the lint build; <spec> is a\n                        comma-separated list of linter option names, each\n                        optionally prefixed with `-` to disable it. A name\n                        beginning with `.` is shorthand for the `linter.`\n                        prefix, so `.foo` means `linter.foo`. E.g.\n                        `--linters=.foo,-linter.bar`. Repeatable; later\n                        entries override earlier ones for the same linter\n  --lint-only <spec>    like `--linters`, but report ONLY the linters the spec\n                        positively enables, suppressing every other linter\n                        (including default-on linters that are not named).\n                        Expands `linter.all` and linter sets. Uses the same\n                        `<spec>` syntax as `--linters`; switching between\n                        `--linters` and `--lint-only` replaces the prior spec\n  --record-exceptions   record each linter warning as a\n                        `set_option <linter> false in` exception by editing the\n                        offending source files in place, silencing the warning\n                        for that declaration. Implies `--builtin-lint`.\n  --code-quality        records each linter warning as a code quality check result\n                        and runs the registered code quality checks.\n                        Setting this flag will skip lint driver.\n  --checks <mods>       comma-separated list of workspace modules providing\n                        package code quality checks; they are imported\n                        alongside each linted module (implies --code-quality)\n\nA lint driver can be configured by either setting the `lintDriver` package\nconfiguration option or by tagging a script or executable `@[lint_driver]`.\nA definition in a dependency can be used as a lint driver by using the\n`<pkg>/<name>` syntax for the 'lintDriver' configuration option.\n\nA script lint driver will be run with the package configuration's\n`lintDriverArgs` plus the CLI `args`. An executable lint driver will be\nbuilt and then run like a script.\n"};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpLint___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpLint___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpLint = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpLint___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCheckLint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 344, .m_capacity = 344, .m_length = 343, .m_data = "Check if there is a properly configured lint driver\n\nUSAGE:\n  lake check-lint\n\nExits with code 0 if the workspace's root package has a properly\nconfigured lint driver. Errors (with code 1) otherwise.\n\nDoes NOT verify that the configured lint driver actually exists in the\npackage or its dependencies. It merely verifies that one is specified.\n"};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCheckLint___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCheckLint___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCheckLint = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCheckLint___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpPack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 377, .m_capacity = 377, .m_length = 376, .m_data = "Pack build artifacts into an archive for distribution\n\nUSAGE:\n  lake pack [<file.tgz>]\n\nPacks the root package's `buildDir` into a gzip tar archive using `tar`.\nIf a path for the archive is not specified, creates an archive in the package's\nLake directory (`.lake`) named according to its `buildArchive` setting.\n\nDoes NOT build any artifacts. It just packs the existing ones."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpPack___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpPack___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpPack = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpPack___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpUnpack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 297, .m_capacity = 297, .m_length = 296, .m_data = "Unpack build artifacts from a distributed archive\n\nUSAGE:\n  lake unpack [<file.tgz>]\n\nUnpack build artifacts from the gzip tar archive `file.tgz` into the root\npackage's `buildDir`. If a path for the archive is not specified, uses the\nthe package's `buildArchive` in its Lake directory (`.lake`)."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpUnpack___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpUnpack___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpUnpack = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpUnpack___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpUpload___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 224, .m_capacity = 224, .m_length = 223, .m_data = "Upload build artifacts to a GitHub release\n\nUSAGE:\n  lake upload <tag>\n\nPacks the root package's `buildDir` into a `tar.gz` archive using `tar` and\nthen uploads the asset to the pre-existing GitHub release `tag` using `gh`."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpUpload___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpUpload___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpUpload = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpUpload___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpClean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 208, .m_capacity = 208, .m_length = 207, .m_data = "Remove build outputs\n\nUSAGE:\n  lake clean [<package>...]\n\nIf no package is specified, deletes the build directories of every package in\nthe workspace. Otherwise, just deletes those of the specified packages."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpClean___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpClean___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpClean = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpClean___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpShake___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2099, .m_capacity = 2099, .m_length = 2098, .m_data = "Minimize imports in Lean source files\n\nUSAGE:\n  lake shake [OPTIONS] [<MODULE>...]\n\nChecks the current project for unused imports by analyzing generated `.olean`\nfiles to deduce required imports and ensuring that every import contributes\nsome constant or other elaboration dependency.\n\nARGUMENTS:\n  <MODULE>              A module path like `Mathlib`. All files transitively\n                        reachable from the provided module(s) will be checked.\n                        If not specified, uses the package's default targets.\n\nOPTIONS:\n  --force               Skip the `lake build --no-build` sanity check\n  --keep-implied        Preserve imports implied by other imports\n  --keep-prefix         Prefer parent module imports over specific submodules\n  --keep-public         Preserve all `public` imports for API stability\n  --add-public          Add new imports as `public` if they were in the\n                        original public closure\n  --add-downstream <MODULE>\n                        Add the module as an `import` to every checked\n                        module that does not reach it yet, except where\n                        that would create an import cycle\n  --add-public-downstream <MODULE>\n                        Like `--add-downstream`, but add the module as a\n                        `public import` wherever it is not reached through\n                        public imports yet. As these are passed on to\n                        importing modules, this adds far fewer imports.\n                        Only one of these two options can be used, once\n  --explain             Show which constants require each import\n  --fix                 Apply suggested fixes directly to source files\n  --gh-style            Output in GitHub problem matcher format\n\nANNOTATIONS:\n  Source files can contain special comments to control shake behavior:\n\n  * `module -- shake: keep-downstream`\n    Preserves this module in all downstream modules\n\n  * `module -- shake: keep-all`\n    Preserves all existing imports in this module\n\n  * `import X -- shake: keep`\n    Preserves this specific import"};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpShake___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpShake___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpShake = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpShake___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpComparator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8043, .m_capacity = 8043, .m_length = 8042, .m_data = "Judge a solution against a challenge\n\nUSAGE:\n  lake comparator [--config <FILE>] [--challenge-from-export <FILE>]\n                  [--solution-from-export <FILE>] [--paranoid]\n                  [--inadvisably-no-sandbox] [--json]\n\nEstablishes that every named theorem in a solution Lean file proves the same\nstatement as in a challenge Lean file, uses no axiom outside the permitted\nlist, and is accepted by the kernel.\n\nNote, that comparator has no way to figure out whether the statements in\nthe challenge file properly correspond to the meaning intended by their author.\nIt can only establish that the statements as written down are correct with\na very high degree of certainty.\n\nREQUIREMENTS:\n  Comparator is only able to provide these guarantees under the following\n  assumptions:\n  1. Everything (transitively) imported by the challenge file is trusted.\n  2. `lakefile.toml`/`lakefile.lean` and `lake-manifest.json` as well as\n     all the dependencies they require are trusted.\n  3. The project operates from a clean build, that is, there is no\n     pre-existing `.lake` directory.\n  4. The, potentially dangerous, build of the solution can be sandboxed:\n     - on Linux you must have `bubblewrap` installed\n     - on macOS the system provides `sandbox-exec`\n     There is no sandbox for other systems, so comparator can only be safely\n     used on Linux and macOS.\n  5. You are not running `lake comparator` as a privileged user.\n  6. The lean default kernel, or with `--paranoid` at least one of\n     the used kernels, does not have a soundness issue that causes\n     it to accept an incorrect proof.\n  7. The solution file does not make use of unknown exploits against\n     other software or hardware on the machine you are running this on.\n\n\nOPTIONS:\n  --config=<file>            JSON file describing the challenge (see below)\n                             (default: `comparator.json` in the current\n                             directory)\n  --challenge-from-export=<file>\n                             judge this export as the challenge, instead of\n                             building and exporting `challenge_module`\n  --solution-from-export=<file>\n                             judge this export as the solution, instead of\n                             building and exporting `solution_module`\n  --paranoid                 also run all external checkers bundled with Lean\n                             besides Lean's own kernel: `leanchecker-paranoid`,\n                             `con-leche` and `con-ron`. `con-leche` also\n                             compares the statements.\n  --inadvisably-no-sandbox   disable the built-in sandbox. This can compromise\n                             the result fully and is only advised for expert\n                             users.\n  --json                     print a JSON report of every step instead of\n                             progress\n\nCONFIGURATION:\n  The challenge author writes the file and distributes it with the project, so\n  that a solver need only point `lake comparator` at it:\n\n  {\n    \"challenge_module\": \"Challenge\",\n    \"solution_module\": \"Solution\",\n    \"theorem_names\": [\"imo2024_p1\"],\n    \"definition_names\": [],\n    \"permitted_axioms\": [\"propext\", \"Quot.sound\", \"Classical.choice\"],\n    \"external_kernels\": {\n      \"nanoda\": [\"nanoda_bin\"],\n      \"my-con-leche\": {\"command\": [\"con-leche\", \"--compare\"], \"comparer\": true}\n    }\n  }\n\n  `challenge_module`, `solution_module`, `theorem_names` and\n  `permitted_axioms` are required; the rest may be omitted.\n  `definition_names` lists the challenge's definition holes, each of which the\n  challenge has to define as `sorry`.\n  `permitted_axioms` is deliberately not defaulted: it is what the verdict\n  means, so the challenge author states it. The three above are the ones\n  `#print axioms` treats as a clean proof.\n\n  `external_kernels` names additional checkers to run over the export, each as\n  the command to execute; the solution must satisfy every one of them as well\n  as Lean's own kernel. `enable_nanoda: true` is still accepted and is\n  equivalent to a \"nanoda\" entry of [\"nanoda_bin\"]; name the command in\n  `external_kernels` instead to run it from elsewhere.\n\n  A kernel capable of comparing the statement can be marked as such and gets\n  be handed both the challenge and the solution export as parameters. The\n  kernel is expected to both check and compare the statements in one go.\n\nEXIT CODES:\n  0                     accepted\n  1                     rejected: statement mismatch, forbidden axiom, kernel\n                        rejection, or a build that did not succeed\n  2                     could not start: the sandbox or the manifest is\n                        missing, or the configuration is missing, unreadable\n                        or malformed\n\nJSON REPORT:\n  With `--json` comparator only prints one final JSON report to stdout\n  instead of continous progress. An example output looks as follows:\n\n  {\"version\": \"0.2.0\",\n   \"sandboxed\": true,\n   \"report\":\n   {\"resolve_dependencies\":\n    {\"output\": {\"proc\": {\"stdout\": \"\", \"stderr\": \"\"}}, \"judgement\": \"success\"},\n    \"kernel_reports\":\n    {\"Lean default\":\n     {\"output\": {\"proc\": {\"stdout\": \"\", \"stderr\": \"\"}}, \"judgement\": \"success\"}},\n    \"export_solution\":\n    {\"output\": {\"proc\": {\"stdout\": \"\", \"stderr\": \"\"}}, \"judgement\": \"success\"},\n    \"export_challenge\":\n    {\"output\": {\"proc\": {\"stdout\": \"\", \"stderr\": \"\"}}, \"judgement\": \"success\"},\n    \"config\":\n    {\"theorem_names\": [\"comm\"],\n     \"solution_module\": \"Solution\",\n     \"permitted_axioms\": [\"propext\", \"Quot.sound\", \"Classical.choice\"],\n     \"definition_names\": null,\n     \"challenge_module\": \"Challenge\"},\n    \"compare_statements\":\n    {\"comparator\":\n     {\"output\": {\"str\": {\"string\": \"\"}}, \"judgement\": \"success\"}},\n    \"check_axioms\": {\"output\": {\"str\": {\"string\": \"\"}}, \"judgement\": \"success\"},\n    \"build_solution\":\n    {\"output\":\n     {\"proc\":\n      {\"stdout\": \"Build completed successfully (4 jobs).\\n\", \"stderr\": \"\"}},\n     \"judgement\": \"success\"},\n    \"build_challenge\":\n    {\"output\":\n     {\"proc\":\n      {\"stdout\": \"Build completed successfully (4 jobs).\\n\", \"stderr\": \"\"}},\n     \"judgement\": \"success\"}},\n   \"judgement\": \"accepted\"}\n\nEXPORTS:\n  The `--*-from-export` options take an NDJSON export as generated by\n  `leanexport` instead of building and exporting either the challenge or the\n  solution. Note that this option does not check that the provided export\n  matches the challenge or solution in the project this command is being run\n  in. This is useful for several scenarios:\n  - Using export files built in virtual machines for extra isolation.\n  - Using export files built by third parties, e.g. because they require\n    extensive computational resources to generate.\n  - Using export files generated through means other than a standard\n    `lake build`.\n\nENVIRONMENT:\n  COMPARATOR_BWRAP      sandbox executable on Linux (default: `bwrap` on PATH)\n\n  The exporter is always the `leanexport` of this toolchain, and deliberately\n  not configurable: the export format has to match the compiler that produced\n  the `.olean` files being exported.\n\nHARDENING:\n  On Linux, `comparator` uses `bwrap` for sandboxing. `/` is bound read-only and the home directories\n  are then covered, so the code being judged builds against the system it expects and reads none of\n  the invoking user's files. Only `.lake` is writable. Only dependency resolution has a network,\n  because it has to fetch git dependencies; the build, the export and any external kernels run in an\n  empty network namespace.\n\n  On macOS, `comparator` uses `sandbox-exec` to apply a Seatbelt profile to the same effect: the\n  home directories, other volumes and the temporary directories are unreadable, only `.lake` and a\n  temporary directory of the run are writable, and only dependency resolution has a network. A\n  profile restricts processes but does not isolate them in namespaces, so unlike on Linux, processes\n  started by the code being judged are not terminated at the end of the run."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpComparator___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpComparator___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpComparator = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpComparator___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCheck___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3856, .m_capacity = 3856, .m_length = 3855, .m_data = "Check this project against external checker(s)\n\nUSAGE:\n  lake check [--from-export <FILE>] [--paranoid] [--inadvisably-no-sandbox]\n             [--json]\n\nBuilds the default build targets, exports them, and replays the result through\nthe kernel, erroring on any use of non-standard axioms.\n\nThe project is untrusted input: its configuration is evaluated, and its code\nbuilt and exported, inside a sandbox, and none of its `.olean` files is ever\nloaded into Lake's own address space. On Linux, `bubblewrap` is required, and\nneeds either unprivileged user namespaces or to be installed setuid root. On\nmacOS, the system's `sandbox-exec` is used. Other systems have no sandbox.\n\nThe project has to carry a `lake-manifest.json`, because dependencies are\nresolved inside the sandbox and it cannot write to the project directory.\nBuilding the project once is enough to write one.\n\nOPTIONS:\n  --from-export=<file>       check this export, instead of building and\n                             exporting the project (see below)\n  --paranoid                 also run all external checkers bundled with Lean\n                             besides Lean's own kernel: `leanchecker-paranoid`,\n                             `con-leche` and `con-ron`.\n  --inadvisably-no-sandbox   disable the built-in sandbox. This can compromise\n                             the result fully and is only advised for expert\n                             users.\n  --json                     print a JSON report of every step instead of\n                             progress\n\nEXPORTS:\n  The `--from-export` option takes an NDJSON export as generated by\n  `leanexport` instead of building and exporting the entire project. Note that\n  using this option only establishes that the export file is accepted and\n  nothing about the project this command is being run in. This is useful for\n  several scenarios:\n  - Using export files built in virtual machines for extra isolation.\n  - Using export files built by third parties, e.g. because they require\n    extensive computational resources to generate.\n  - Using export files generated through means other than a standard\n    `lake build`.\n\nEXIT CODES:\n  0                     every selected checker accepts the project and it uses\n                        only the permitted axioms\n  1                     a checker rejects it, an axiom is not permitted, or a\n                        build did not succeed\n  2                     could not start: the sandbox is missing, the project\n                        has no `lake-manifest.json`, or it has no default\n                        targets\n\nJSON REPORT:\n  With `--json` check only prints one final JSON report to stdout\n  instead of continous progress. An example output looks as follows:\n\n\n  {\"version\": \"0.2.0\",\n   \"sandboxed\": true,\n   \"report\":\n   {\"resolve_dependencies\":\n    {\"output\": {\"proc\": {\"stdout\": \"\", \"stderr\": \"\"}}, \"judgement\": \"success\"},\n    \"kernel_reports\":\n    {\"Lean default\":\n     {\"output\": {\"proc\": {\"stdout\": \"\", \"stderr\": \"\"}}, \"judgement\": \"success\"}},\n    \"check_axioms\":\n    {\"output\":\n     {\"str\": {\"string\": \"Uses axioms: propext, Classical.choice, Quot.sound\"}},\n     \"judgement\": \"success\"},\n    \"build_report\":\n    {\"output\": {\"proc\": {\"stdout\": \"\", \"stderr\": \"\"}}, \"judgement\": \"success\"}},\n   \"judgement\": \"accepted\"}\n\nENVIRONMENT:\n  COMPARATOR_BWRAP      sandbox executable on Linux (default: `bwrap` on PATH)\n\n  The exporter is always the `leanexport` of this toolchain, and deliberately\n  not configurable: the export format has to match the compiler that produced\n  the `.olean` files being exported.\n\nHARDENING:\n  The sandbox bounds writes and the network exactly as `lake comparator`'s\n  does, and its limits apply here too. See the HARDENING section of\n  `lake help comparator`.\n\nSee `lake help comparator` to judge a solution against a challenge instead."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCheck___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCheck___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCheck = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCheck___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheCli___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 704, .m_capacity = 704, .m_length = 703, .m_data = "Manage the Lake cache\n\nUSAGE:\n  lake cache <COMMAND>\n\nCOMMANDS:\n  get [<mappings>]      download build outputs into the local Lake cache\n  put <mappings>        upload build outputs to a remote cache\n  add <mappings>        add input-to-output mappings to the Lake cache\n  clean                 removes ALL from the local Lake cache\n  services              print configured remote cache services\n\nSTAGING COMMANDS:\n  stage <map> <dir>     copy build outputs from the cache to a directory\n  unstage <dir>         cache build outputs from a staging directory\n  put-staged <dir>      upload build outputs from a staging directory\n\nSee `lake cache help <command>` for more information on a specific command."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheCli___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheCli___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheCli = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheCli___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 186, .m_capacity = 186, .m_length = 185, .m_data = "Download build outputs from a remote service into the Lake cache\n\nUSAGE:\n  lake cache get [<mappings>]\n\nOPTIONS:\n  --max-revs=<n>                  backtrack up to n revisions (default: "};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__0_value;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__1;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__2;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 706, .m_capacity = 706, .m_length = 705, .m_data = ")\n  --rev=<commit-hash>             lookup artifacts only for set revision\n  --package=<name>                fetch outputs for set package\n  --service=<name>                fetch outputs from set cache service\n  --scope=<remote-scope>          verbatim scope for a custom endpoint\n  --repo=<github-repo>            GitHub repository of the package or its fork\n  --platform=<target-triple>      without --scope, set the platform\n  --toolchain=<name>              without --scope, set the toolchain\n  --mappings-only                 only download mappings, delay artifacts\n  --force-download                redownload existing files\n  --max-transfers=<n>             parallelize up to n artifacts (default: "};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__3 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__3_value;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__4;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__6;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2408, .m_capacity = 2408, .m_length = 2407, .m_data = ")\n\nDownloads build outputs for packages in the workspace from a remote cache\nservice. The cache service used can be specified via the `--service` option.\nOtherwise, Lake will use the configured default or, if none, Reservoir. See\n`lake cache services` for more information on how to configure services.\n\nIf an input-to-outputs mappings file, `--scope`, `--repo`, or `--package`\nis provided, Lake will download outputs for a single package (by default,\nwithout `--package`, the workspace root). Otherwise (e.g., on a bare\n`lake cache get`), Lake will download outputs for each package in the\nworkspace (in order). For a multi-package `get`, if a package has configured\na `downloadCacheService`, that service will be used. Otherwise, by default,\nLake uses Reservoir. Packages without a `downloadCacheService` that are not\nReservoir dependencies will be skipped.\n\nTo determine what to download, Lake searches for input-to-output mappings for\na given build of a package via the cache service. This mapping is identified\nby a Git revision and prefixed with a scope derived from the package's name,\nGitHub repository, Lean toolchain, and current platform. The specifics can be\ncustomized using options.\n\nFor Reservoir, setting `--repo` will cause Lake to lookup outputs for the\npackage by a repository name, rather than the package's. This can be used to\ndownload outputs for a fork of the Reservoir package (if such artifacts are\navailable). The `--platform` and `--toolchain` options can be used to download\nartifacts for a different platform/toolchain configuration than Lake detects.\nFor a custom endpoint, the full prefix Lake uses can be set via `--scope`.\n\nIf `--rev` is not set, Lake uses the package's current revision to lookup\nartifacts. If no mappings are found, Lake will backtrack the Git history up to\n`--max-revs`, looking for a revision with mappings. If `--max-revs` is 0, Lake\nwill search the repository's entire history (or as far as Git will allow).\n\nBy default, Lake will download both the input-to-output mappings and the\noutput artifacts for a package. By using `--mappings-only`, Lake will only\ndownload the mappings and delay downloading artifacts until they are needed.\n\nIf a download for an artifact fails or the download process for a whole\npackage fails, Lake will report this and continue on to the next. Once done,\nif any download failed, Lake will exit with a nonzero status code."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__7 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__7_value;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__8;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheGet;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 659, .m_capacity = 659, .m_length = 658, .m_data = "Upload build outputs from the Lake cache to a remote service\n\nUSAGE:\n  lake cache put <mappings>\n\nOPTIONS:\n  --package=<name>                upload for set package\n  --service=<name>                upload to set cache service\n  --scope=<remote-scope>          upload under set scope verbatim\n  --repo=<github-repo>            scope w/ repository + toolchain & platform\n  --toolchain=<name>              without --scope, sets the toolchain\n  --platform=<target-triple>      without --scope, sets the platform\n  --force-overwrite               overwrite artifacts already in the bucket\n  --max-transfers=<n>             parallelize up to n artifacts (default: "};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__0_value;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__1;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1718, .m_capacity = 1718, .m_length = 1717, .m_data = ")\n\nUploads the input-to-output mappings contained in the specified file along\nwith the corresponding output artifacts to a remote cache. The cache service\nused can be specified via the `--service` option. If not specified, Lake will\nuse the system default, or error if none is configured. See the help page of\n`lake cache services` for more information on how to configure services.\n\nFiles are uploaded using the AWS Signature Version 4 authentication protocol\nvia `curl`. Thus, the service should generally be an S3-compatible bucket.\nThe authentication key is set via the `LAKE_CACHE_KEY` environment variable.\nWith temporary credentials, `LAKE_CACHE_KEY` holds the temporary key, and\nthe `LAKE_CACHE_SESSION_TOKEN` environment variable holds their session token.\n\nSince Lake does not currently use cryptographically secure hashes for\nartifacts and outputs, uploads to a multi-package cache are prefixed with a\nscope to avoid clashes. This is controlled by `--scope` or `--repo`.\nWith `--repo`, Lake will produce a scope by augmenting the repository with\ntoolchain and platform information as it deems necessary. With `--scope`,\nLake will use the specified scope verbatim.\n\nArtifacts are uploaded to the artifact endpoint with a file name derived\nfrom their Lake content hash and, in a multi-package cache, prefixed by\nthe repository or scope. Unless `--force-overwrite` is specified, Lake does\nnot overwrite any artifact that already exists in the bucket.\nThe mappings file is uploaded to the revision endpoint with a file name derived\nfrom the package's current Git revision (and prefixed by the full scope), and\noverwrites any existing file. As such, the command will warn if the work tree\ncurrently has changes."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__2 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__2_value;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__3;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePut;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1310, .m_capacity = 1310, .m_length = 1309, .m_data = "Add input-to-output mappings to the Lake cache\n\nUSAGE:\n  lake cache add <mappings>\n\nOPTIONS:\n  --package=<name>                add mappings to set package\n  --service=<name>                cache service to fetch from on demand\n  --scope=<remote-scope>          the prefix of artifacts within the service\n  --repo=<github-repo>            for Reservoir, a GitHub repository scope\n  --no-overwrite                  do not overwrite existing mappings\n\nReads a list of input-to-output mappings from the provided file and adds\nthem to the local Lake cache. Mappings already in the cache are overwritten\nunless `--no-overwrite` is specified. Mappings are added for the root package\nunless `--package` is specified.\n\nIf `--service` is provided, the output artifacts can then be fetched lazily\nfrom that service during a Lake build. The service must either be `reservoir`\nor be configured through the Lake system configuration (see the help page of\n`lake cache services` for details).\n\nSince Lake does not currently use cryptographically secure hashes for\nartifacts and outputs, artifacts in a multi-package cache service are prefixed\nwith a scope to avoid clashes. For Reservoir, this scope can either be a\npackage (set via `--scope`) or a repository (set via `--repo`). For S3\nservices, both options are synonymous."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheAdd___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheAdd___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheAdd = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheAdd___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheStage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 475, .m_capacity = 475, .m_length = 474, .m_data = "Copy build outputs from the cache to a staging directory\n\nUSAGE:\n  lake cache stage <mappings> <staging-directory> [--force-overwrite]\n\nCreates the staging directory and copies the mappings file to it. Then,\nit copies all artifacts described within the mappings file from the cache to\nthe staging directory. Artifacts in the staging directory are not overwritten\nunless `--force-overwrite` is specified. Errors if any of the artifacts\ndescribed cannot be found in the cache."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheStage___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheStage___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheStage = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheStage___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheUnstage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 541, .m_capacity = 541, .m_length = 540, .m_data = "Cache build outputs from a staging directory\n\nUSAGE:\n  lake cache unstage <staging-directory> [--force-overwrite]\n\nCopies the mappings and artifacts stored in staging directory (e.g., via\n`lake cache stage`) back into the cache.\n\nReads the mappings file located at `outputs.jsonl` within the staging\ndirectory and writes the mappings to the Lake cache. Then, it copies the\ndescribed artifacts from the staging directory into the cache. Mappings and\nartifacts already in the cache are not overwritten unless `--force-overwrite`\nis specified."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheUnstage___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheUnstage___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheUnstage = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheUnstage___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 679, .m_capacity = 679, .m_length = 678, .m_data = "Upload build outputs from a staging directory to a remote service\n\nUSAGE:\n  lake cache put-staged <staging-directory>\n\nOPTIONS:\n  --rev=<commit-hash>             upload for set revision\n  --service=<name>                upload to set cache service\n  --scope=<remote-scope>          upload under set scope verbatim\n  --repo=<github-repo>            scope w/ repository + toolchain & platform\n  --toolchain=<name>              without --scope, set the toolchain\n  --platform=<target-triple>      without --scope, set the platform\n  --force-overwrite               overwrite artifacts already in the bucket\n  --max-transfers=<n>             parallelize up to n artifacts (default: "};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__0_value;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__1;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 482, .m_capacity = 482, .m_length = 481, .m_data = ")\n\nWorks like `lake cache put` but uploads outputs from the staging directory\ninstead of the Lake cache.\n\nDoes not configure the workspace and thus does not execute arbitrary user\ncode. However, because of this, the package's platform and toolchain settings\nwill not be automatically detected for `--repo` and must be specified manually\nvia `--platform` and `--toolchain` (if needed). Similarly, the source revision\nthe outputs correspond to must be manually specified via `--rev`."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__2 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__2_value;
static lean_once_cell_t l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__3;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheClean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 275, .m_capacity = 275, .m_length = 274, .m_data = "Removes ALL files from the local Lake cache\n\nUSAGE:\n  lake cache clean\n\nDeletes the configured Lake cache directory. If a workspace configuration\nexists, this will delete the cache directory it uses. Otherwise, it will\ndelete the default Lake cache directory for the system."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheClean___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheClean___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheClean = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheClean___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpCacheServices___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1075, .m_capacity = 1075, .m_length = 1074, .m_data = "Print configured remote cache services\n\nUSAGE:\n  lake cache services\n\nPrints the name of each configured remote cache services (one per line).\nAdditional services can be added by modifying the system Lake configuration\nor by declaring them in a package configuration file with `cache_service`.\nThe exact location of the system configuration file is system dependent and can\nbe set by `LAKE_CONFIG`, but it is usually located at `~/.lake/config.toml`.\n\nA system configuration of the cache could look something like the following:\n\n  cache.defaultService = \"my-s3\"\n  cache.defaultUploadService = \"my-s3\"\n\n  [[cache.service]]\n  name = \"my-s3\"\n  kind = \"s3\"\n  artifactEndpoint = \"https://my-s3.com/a0\"\n  revisionEndpoint = \"https://my-s3.com/r0\"\n  hasPackageScopes = true\n\nIf no `cache.defaultService` is configured, Lake will use Reservoir by default.\nIf `hasPackageScopes = true` (the default), the service is a multi-package\ncache and requires `--scope` or `--repo` for uploads and downloads. Otherwise,\nit is assumed to hold a single package and does not accept the options."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheServices___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheServices___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpCacheServices = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpCacheServices___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpScriptCli___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 287, .m_capacity = 287, .m_length = 286, .m_data = "Manage Lake scripts\n\nUSAGE:\n  lake script <COMMAND>\n\nCOMMANDS:\n  list                  list available scripts\n  run <script>          run a script\n  doc <script>          print the docstring of a given script\n\nSee `lake script help <command>` for more information on a specific command."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpScriptCli___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpScriptCli___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpScriptCli = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpScriptCli___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpScriptList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 144, .m_capacity = 144, .m_length = 143, .m_data = "List available scripts\n\nUSAGE:\n  lake script list\n\nALIAS: lake scripts\n\nThis command prints the list of all available scripts in the workspace."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpScriptList___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpScriptList___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpScriptList = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpScriptList___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpScriptRun___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 290, .m_capacity = 290, .m_length = 289, .m_data = "Run a script\n\nUSAGE:\n  lake script run [[<package>/]<script>] [<args>...]\n\nALIAS: lake run\n\nThis command runs the `script` of the workspace (or the specific `package`),\npassing `args` to it.\n\nA bare `lake run` command will run the default script(s) of the root package\n(with no arguments)."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpScriptRun___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpScriptRun___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpScriptRun = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpScriptRun___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpScriptDoc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 151, .m_capacity = 151, .m_length = 150, .m_data = "Print a script's docstring\n\nUSAGE:\n  lake script doc [<package>/]<script>\n\nPrint the docstring of `script` in the workspace or the specific `package`."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpScriptDoc___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpScriptDoc___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpScriptDoc = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpScriptDoc___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpServe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 214, .m_capacity = 214, .m_length = 213, .m_data = "Start the Lean language server\n\nUSAGE:\n  lake serve [-- <args>...]\n\nRun the language server of the Lean installation (i.e., via `lean --server`)\nwith the package configuration's `moreServerArgs` field and `args`.\n"};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpServe___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpServe___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpServe = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpServe___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpEnv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1235, .m_capacity = 1235, .m_length = 1234, .m_data = "Execute a command in Lake's environment\n\nUSAGE:\n  lake env [<cmd>] [<args>...]\n\nSpawns a new process executing `cmd` with the given `args` and with\nthe environment set based on the detected Lean/Lake installations and\nthe workspace configuration (if it exists).\n\nSpecifically, this command sets the following environment variables:\n\n  LAKE                  set to the detected Lake executable\n  LAKE_HOME             set to the detected Lake home\n  LEAN_SYSROOT          set to the detected Lean toolchain directory\n  LEAN_AR               set to the detected Lean `ar` binary\n  LEAN_CC               set to the detected `cc` (if not using the bundled one)\n  LEAN_PATH             adds Lake's and the workspace's Lean library dirs\n  LEAN_SRC_PATH         adds Lake's and the workspace's source dirs\n  PATH                  adds Lean's, Lake's, and the workspace's binary dirs\n  PATH                  adds Lean's and the workspace's library dirs (Windows)\n  DYLD_LIBRARY_PATH     adds Lean's and the workspace's library dirs (MacOS)\n  LD_LIBRARY_PATH       adds Lean's and the workspace's library dirs (other)\n\nA bare `lake env` will print out the variables set and their values,\nusing the form NAME=VALUE like the POSIX `env` command."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpEnv___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpEnv___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpEnv = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpEnv___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpExe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 379, .m_capacity = 379, .m_length = 378, .m_data = "Build an executable target and run it in Lake's environment\n\nUSAGE:\n  lake exe <exe-target> [<args>...]\n\nALIAS: lake exec\n\nLooks for the executable target in the workspace (see `lake help build` to\nlearn how to specify targets), builds it if it is out of date, and then runs\nit with the given `args` in Lake's environment (see `lake help env` for how\nthe environment is set up)."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpExe___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpExe___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpExe = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpExe___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpSamply___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1247, .m_capacity = 1247, .m_length = 1246, .m_data = "Profile an executable target with samply and demangle Lean names\n\nUSAGE:\n  lake samply [OPTIONS] <exe-target> [-- [<samply-args>...] [-- <exe-args>...]]\n\nBuilds the executable target, records a CPU profile using samply, symbolicates\nthe raw addresses, demangles Lean compiler names, and writes a Firefox Profiler\nJSON file.\n\nOPTIONS:\n  -o FILE               output path (default: ./profile-demangled.json.gz)\n  --raw                 save the raw profile without serving (default: ./profile-raw.json.gz)\n  --no-serve            write output file and exit without serving it\n\nAnything after `--` is forwarded verbatim to `samply record`. An inner `--`\nseparates samply's own flags from the profiled executable's arguments, e.g.:\n\n  lake samply mergeSort                          # no samply or exe args\n  lake samply mergeSort -- --rate 2000           # only samply args\n  lake samply mergeSort -- -- 10                 # only exe args\n  lake samply mergeSort -- --rate 2000 -- 10     # both\n\nRun `samply record --help` to see samply's flags.\n\nREQUIREMENTS:\n  samply                cargo install samply\n  curl, gzip            standard on most Linux/macOS systems\n\nOpen the output file in Firefox Profiler at https://profiler.firefox.com/from-file/"};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpSamply___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpSamply___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpSamply = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpSamply___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpLean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 395, .m_capacity = 395, .m_length = 394, .m_data = "Elaborate a Lean file in the context of the Lake workspace\n\nUSAGE:\n  lake lean <file> [-- <args>...]\n\nBuild the imports of the given file and then runs `lean` on it using\nthe workspace's root package's additional Lean arguments and the given args\n(in that order). The `lean` process is executed in Lake's environment like\n`lake env lean` (see `lake help env` for how the environment is set up)."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpLean___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpLean___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpLean = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpLean___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Help_0__Lake_helpTranslateConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 557, .m_capacity = 557, .m_length = 556, .m_data = "Translate a Lake configuration file into a different language\n\nUSAGE:\n  lake translate-config <lang> [<out-file>]\n\nTranslates the loaded package's configuration into another of\nLake's supported configuration languages (i.e., either `lean` or `toml`).\nThe produced file is written to `out-file` or, if not provided, the path of\nthe configuration file with the new language's extension. If the output file\nalready exists, Lake will error.\n\nTranslation is lossy. It does not preserve comments or formatting and\nnon-declarative configuration will be discarded."};
static const lean_object* l___private_Lake_CLI_Help_0__Lake_helpTranslateConfig___closed__0 = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpTranslateConfig___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Help_0__Lake_helpTranslateConfig = (const lean_object*)&l___private_Lake_CLI_Help_0__Lake_helpTranslateConfig___closed__0_value;
static const lean_string_object l_Lake_helpScript___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "list"};
static const lean_object* l_Lake_helpScript___closed__0 = (const lean_object*)&l_Lake_helpScript___closed__0_value;
static const lean_string_object l_Lake_helpScript___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "run"};
static const lean_object* l_Lake_helpScript___closed__1 = (const lean_object*)&l_Lake_helpScript___closed__1_value;
static const lean_string_object l_Lake_helpScript___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "doc"};
static const lean_object* l_Lake_helpScript___closed__2 = (const lean_object*)&l_Lake_helpScript___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_helpScript(lean_object*);
LEAN_EXPORT lean_object* l_Lake_helpScript___boxed(lean_object*);
static const lean_string_object l_Lake_helpCache___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "get"};
static const lean_object* l_Lake_helpCache___closed__0 = (const lean_object*)&l_Lake_helpCache___closed__0_value;
static const lean_string_object l_Lake_helpCache___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "put"};
static const lean_object* l_Lake_helpCache___closed__1 = (const lean_object*)&l_Lake_helpCache___closed__1_value;
static const lean_string_object l_Lake_helpCache___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l_Lake_helpCache___closed__2 = (const lean_object*)&l_Lake_helpCache___closed__2_value;
static const lean_string_object l_Lake_helpCache___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "stage"};
static const lean_object* l_Lake_helpCache___closed__3 = (const lean_object*)&l_Lake_helpCache___closed__3_value;
static const lean_string_object l_Lake_helpCache___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "unstage"};
static const lean_object* l_Lake_helpCache___closed__4 = (const lean_object*)&l_Lake_helpCache___closed__4_value;
static const lean_string_object l_Lake_helpCache___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "put-staged"};
static const lean_object* l_Lake_helpCache___closed__5 = (const lean_object*)&l_Lake_helpCache___closed__5_value;
static const lean_string_object l_Lake_helpCache___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "clean"};
static const lean_object* l_Lake_helpCache___closed__6 = (const lean_object*)&l_Lake_helpCache___closed__6_value;
static const lean_string_object l_Lake_helpCache___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "services"};
static const lean_object* l_Lake_helpCache___closed__7 = (const lean_object*)&l_Lake_helpCache___closed__7_value;
LEAN_EXPORT lean_object* l_Lake_helpCache(lean_object*);
LEAN_EXPORT lean_object* l_Lake_helpCache___boxed(lean_object*);
static const lean_string_object l_Lake_help___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "new"};
static const lean_object* l_Lake_help___closed__0 = (const lean_object*)&l_Lake_help___closed__0_value;
static const lean_string_object l_Lake_help___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "init"};
static const lean_object* l_Lake_help___closed__1 = (const lean_object*)&l_Lake_help___closed__1_value;
static const lean_string_object l_Lake_help___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "build"};
static const lean_object* l_Lake_help___closed__2 = (const lean_object*)&l_Lake_help___closed__2_value;
static const lean_string_object l_Lake_help___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "check-build"};
static const lean_object* l_Lake_help___closed__3 = (const lean_object*)&l_Lake_help___closed__3_value;
static const lean_string_object l_Lake_help___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "query"};
static const lean_object* l_Lake_help___closed__4 = (const lean_object*)&l_Lake_help___closed__4_value;
static const lean_string_object l_Lake_help___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "update"};
static const lean_object* l_Lake_help___closed__5 = (const lean_object*)&l_Lake_help___closed__5_value;
static const lean_string_object l_Lake_help___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "upgrade"};
static const lean_object* l_Lake_help___closed__6 = (const lean_object*)&l_Lake_help___closed__6_value;
static const lean_string_object l_Lake_help___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pack"};
static const lean_object* l_Lake_help___closed__7 = (const lean_object*)&l_Lake_help___closed__7_value;
static const lean_string_object l_Lake_help___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unpack"};
static const lean_object* l_Lake_help___closed__8 = (const lean_object*)&l_Lake_help___closed__8_value;
static const lean_string_object l_Lake_help___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "upload"};
static const lean_object* l_Lake_help___closed__9 = (const lean_object*)&l_Lake_help___closed__9_value;
static const lean_string_object l_Lake_help___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cache"};
static const lean_object* l_Lake_help___closed__10 = (const lean_object*)&l_Lake_help___closed__10_value;
static const lean_string_object l_Lake_help___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "test"};
static const lean_object* l_Lake_help___closed__11 = (const lean_object*)&l_Lake_help___closed__11_value;
static const lean_string_object l_Lake_help___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "check-test"};
static const lean_object* l_Lake_help___closed__12 = (const lean_object*)&l_Lake_help___closed__12_value;
static const lean_string_object l_Lake_help___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lint"};
static const lean_object* l_Lake_help___closed__13 = (const lean_object*)&l_Lake_help___closed__13_value;
static const lean_string_object l_Lake_help___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "check-lint"};
static const lean_object* l_Lake_help___closed__14 = (const lean_object*)&l_Lake_help___closed__14_value;
static const lean_string_object l_Lake_help___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "shake"};
static const lean_object* l_Lake_help___closed__15 = (const lean_object*)&l_Lake_help___closed__15_value;
static const lean_string_object l_Lake_help___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "comparator"};
static const lean_object* l_Lake_help___closed__16 = (const lean_object*)&l_Lake_help___closed__16_value;
static const lean_string_object l_Lake_help___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "check"};
static const lean_object* l_Lake_help___closed__17 = (const lean_object*)&l_Lake_help___closed__17_value;
static const lean_string_object l_Lake_help___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "script"};
static const lean_object* l_Lake_help___closed__18 = (const lean_object*)&l_Lake_help___closed__18_value;
static const lean_string_object l_Lake_help___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "scripts"};
static const lean_object* l_Lake_help___closed__19 = (const lean_object*)&l_Lake_help___closed__19_value;
static const lean_string_object l_Lake_help___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "serve"};
static const lean_object* l_Lake_help___closed__20 = (const lean_object*)&l_Lake_help___closed__20_value;
static const lean_string_object l_Lake_help___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "env"};
static const lean_object* l_Lake_help___closed__21 = (const lean_object*)&l_Lake_help___closed__21_value;
static const lean_string_object l_Lake_help___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "exe"};
static const lean_object* l_Lake_help___closed__22 = (const lean_object*)&l_Lake_help___closed__22_value;
static const lean_string_object l_Lake_help___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "exec"};
static const lean_object* l_Lake_help___closed__23 = (const lean_object*)&l_Lake_help___closed__23_value;
static const lean_string_object l_Lake_help___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "samply"};
static const lean_object* l_Lake_help___closed__24 = (const lean_object*)&l_Lake_help___closed__24_value;
static const lean_string_object l_Lake_help___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lake_help___closed__25 = (const lean_object*)&l_Lake_help___closed__25_value;
static const lean_string_object l_Lake_help___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "translate-config"};
static const lean_object* l_Lake_help___closed__26 = (const lean_object*)&l_Lake_help___closed__26_value;
LEAN_EXPORT lean_object* l_Lake_help(lean_object*);
LEAN_EXPORT lean_object* l_Lake_help___boxed(lean_object*);
static lean_object* _init_l_Lake_usage___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_2_ = ((lean_object*)(l_Lake_usage___closed__0));
v___x_3_ = l_Lake_uiVersionString;
v___x_4_ = lean_string_append(v___x_3_, v___x_2_);
return v___x_4_;
}
}
static lean_object* _init_l_Lake_usage(void){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_obj_once(&l_Lake_usage___closed__1, &l_Lake_usage___closed__1_once, _init_l_Lake_usage___closed__1);
return v___x_5_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__1(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = l_Lake_defaultMaxRevs;
v___x_46_ = l_Nat_reprFast(v___x_45_);
return v___x_46_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__2(void){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_47_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__1, &l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__1_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__1);
v___x_48_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__0));
v___x_49_ = lean_string_append(v___x_48_, v___x_47_);
return v___x_49_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__4(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_51_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__3));
v___x_52_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__2, &l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__2_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__2);
v___x_53_ = lean_string_append(v___x_52_, v___x_51_);
return v___x_53_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = l_Lake_defaultMaxTransfers;
v___x_55_ = l_Nat_reprFast(v___x_54_);
return v___x_55_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__6(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5, &l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5);
v___x_57_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__4, &l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__4_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__4);
v___x_58_ = lean_string_append(v___x_57_, v___x_56_);
return v___x_58_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__8(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__7));
v___x_61_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__6, &l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__6_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__6);
v___x_62_ = lean_string_append(v___x_61_, v___x_60_);
return v___x_62_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet(void){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__8, &l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__8_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__8);
return v___x_63_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__1(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5, &l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5);
v___x_66_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__0));
v___x_67_ = lean_string_append(v___x_66_, v___x_65_);
return v___x_67_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__3(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_69_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__2));
v___x_70_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__1, &l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__1_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__1);
v___x_71_ = lean_string_append(v___x_70_, v___x_69_);
return v___x_71_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCachePut(void){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__3, &l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__3_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCachePut___closed__3);
return v___x_72_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__1(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_80_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5, &l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet___closed__5);
v___x_81_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__0));
v___x_82_ = lean_string_append(v___x_81_, v___x_80_);
return v___x_82_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__3(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_84_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__2));
v___x_85_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__1, &l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__1_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__1);
v___x_86_ = lean_string_append(v___x_85_, v___x_84_);
return v___x_86_;
}
}
static lean_object* _init_l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged(void){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = lean_obj_once(&l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__3, &l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__3_once, _init_l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged___closed__3);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lake_helpScript(lean_object* v_x_115_){
_start:
{
lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_116_ = ((lean_object*)(l_Lake_helpScript___closed__0));
v___x_117_ = lean_string_dec_eq(v_x_115_, v___x_116_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = ((lean_object*)(l_Lake_helpScript___closed__1));
v___x_119_ = lean_string_dec_eq(v_x_115_, v___x_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_120_ = ((lean_object*)(l_Lake_helpScript___closed__2));
v___x_121_ = lean_string_dec_eq(v_x_115_, v___x_120_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; 
v___x_122_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpScriptCli___closed__0));
return v___x_122_;
}
else
{
lean_object* v___x_123_; 
v___x_123_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpScriptDoc___closed__0));
return v___x_123_;
}
}
else
{
lean_object* v___x_124_; 
v___x_124_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpScriptRun___closed__0));
return v___x_124_;
}
}
else
{
lean_object* v___x_125_; 
v___x_125_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpScriptList___closed__0));
return v___x_125_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_helpScript___boxed(lean_object* v_x_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Lake_helpScript(v_x_126_);
lean_dec_ref(v_x_126_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lake_helpCache(lean_object* v_x_136_){
_start:
{
lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_137_ = ((lean_object*)(l_Lake_helpCache___closed__0));
v___x_138_ = lean_string_dec_eq(v_x_136_, v___x_137_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_139_ = ((lean_object*)(l_Lake_helpCache___closed__1));
v___x_140_ = lean_string_dec_eq(v_x_136_, v___x_139_);
if (v___x_140_ == 0)
{
lean_object* v___x_141_; uint8_t v___x_142_; 
v___x_141_ = ((lean_object*)(l_Lake_helpCache___closed__2));
v___x_142_ = lean_string_dec_eq(v_x_136_, v___x_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_143_ = ((lean_object*)(l_Lake_helpCache___closed__3));
v___x_144_ = lean_string_dec_eq(v_x_136_, v___x_143_);
if (v___x_144_ == 0)
{
lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_145_ = ((lean_object*)(l_Lake_helpCache___closed__4));
v___x_146_ = lean_string_dec_eq(v_x_136_, v___x_145_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_147_ = ((lean_object*)(l_Lake_helpCache___closed__5));
v___x_148_ = lean_string_dec_eq(v_x_136_, v___x_147_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_149_ = ((lean_object*)(l_Lake_helpCache___closed__6));
v___x_150_ = lean_string_dec_eq(v_x_136_, v___x_149_);
if (v___x_150_ == 0)
{
lean_object* v___x_151_; uint8_t v___x_152_; 
v___x_151_ = ((lean_object*)(l_Lake_helpCache___closed__7));
v___x_152_ = lean_string_dec_eq(v_x_136_, v___x_151_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; 
v___x_153_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheCli___closed__0));
return v___x_153_;
}
else
{
lean_object* v___x_154_; 
v___x_154_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheServices___closed__0));
return v___x_154_;
}
}
else
{
lean_object* v___x_155_; 
v___x_155_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheClean___closed__0));
return v___x_155_;
}
}
else
{
lean_object* v___x_156_; 
v___x_156_ = l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged;
return v___x_156_;
}
}
else
{
lean_object* v___x_157_; 
v___x_157_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheUnstage___closed__0));
return v___x_157_;
}
}
else
{
lean_object* v___x_158_; 
v___x_158_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheStage___closed__0));
return v___x_158_;
}
}
else
{
lean_object* v___x_159_; 
v___x_159_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheAdd___closed__0));
return v___x_159_;
}
}
else
{
lean_object* v___x_160_; 
v___x_160_ = l___private_Lake_CLI_Help_0__Lake_helpCachePut;
return v___x_160_;
}
}
else
{
lean_object* v___x_161_; 
v___x_161_ = l___private_Lake_CLI_Help_0__Lake_helpCacheGet;
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_helpCache___boxed(lean_object* v_x_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Lake_helpCache(v_x_162_);
lean_dec_ref(v_x_162_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lake_help(lean_object* v_x_191_){
_start:
{
lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_192_ = ((lean_object*)(l_Lake_help___closed__0));
v___x_193_ = lean_string_dec_eq(v_x_191_, v___x_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_194_ = ((lean_object*)(l_Lake_help___closed__1));
v___x_195_ = lean_string_dec_eq(v_x_191_, v___x_194_);
if (v___x_195_ == 0)
{
lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_196_ = ((lean_object*)(l_Lake_help___closed__2));
v___x_197_ = lean_string_dec_eq(v_x_191_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; uint8_t v___x_199_; 
v___x_198_ = ((lean_object*)(l_Lake_help___closed__3));
v___x_199_ = lean_string_dec_eq(v_x_191_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_200_ = ((lean_object*)(l_Lake_help___closed__4));
v___x_201_ = lean_string_dec_eq(v_x_191_, v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; uint8_t v___x_203_; 
v___x_202_ = ((lean_object*)(l_Lake_help___closed__5));
v___x_203_ = lean_string_dec_eq(v_x_191_, v___x_202_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_204_ = ((lean_object*)(l_Lake_help___closed__6));
v___x_205_ = lean_string_dec_eq(v_x_191_, v___x_204_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; uint8_t v___x_207_; 
v___x_206_ = ((lean_object*)(l_Lake_help___closed__7));
v___x_207_ = lean_string_dec_eq(v_x_191_, v___x_206_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_208_ = ((lean_object*)(l_Lake_help___closed__8));
v___x_209_ = lean_string_dec_eq(v_x_191_, v___x_208_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; uint8_t v___x_211_; 
v___x_210_ = ((lean_object*)(l_Lake_help___closed__9));
v___x_211_ = lean_string_dec_eq(v_x_191_, v___x_210_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_212_ = ((lean_object*)(l_Lake_help___closed__10));
v___x_213_ = lean_string_dec_eq(v_x_191_, v___x_212_);
if (v___x_213_ == 0)
{
lean_object* v___x_214_; uint8_t v___x_215_; 
v___x_214_ = ((lean_object*)(l_Lake_help___closed__11));
v___x_215_ = lean_string_dec_eq(v_x_191_, v___x_214_);
if (v___x_215_ == 0)
{
lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_216_ = ((lean_object*)(l_Lake_help___closed__12));
v___x_217_ = lean_string_dec_eq(v_x_191_, v___x_216_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; uint8_t v___x_219_; 
v___x_218_ = ((lean_object*)(l_Lake_help___closed__13));
v___x_219_ = lean_string_dec_eq(v_x_191_, v___x_218_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; uint8_t v___x_221_; 
v___x_220_ = ((lean_object*)(l_Lake_help___closed__14));
v___x_221_ = lean_string_dec_eq(v_x_191_, v___x_220_);
if (v___x_221_ == 0)
{
lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_222_ = ((lean_object*)(l_Lake_helpCache___closed__6));
v___x_223_ = lean_string_dec_eq(v_x_191_, v___x_222_);
if (v___x_223_ == 0)
{
lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_224_ = ((lean_object*)(l_Lake_help___closed__15));
v___x_225_ = lean_string_dec_eq(v_x_191_, v___x_224_);
if (v___x_225_ == 0)
{
lean_object* v___x_226_; uint8_t v___x_227_; 
v___x_226_ = ((lean_object*)(l_Lake_help___closed__16));
v___x_227_ = lean_string_dec_eq(v_x_191_, v___x_226_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; uint8_t v___x_229_; 
v___x_228_ = ((lean_object*)(l_Lake_help___closed__17));
v___x_229_ = lean_string_dec_eq(v_x_191_, v___x_228_);
if (v___x_229_ == 0)
{
lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_230_ = ((lean_object*)(l_Lake_help___closed__18));
v___x_231_ = lean_string_dec_eq(v_x_191_, v___x_230_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; uint8_t v___x_233_; 
v___x_232_ = ((lean_object*)(l_Lake_help___closed__19));
v___x_233_ = lean_string_dec_eq(v_x_191_, v___x_232_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_234_ = ((lean_object*)(l_Lake_helpScript___closed__1));
v___x_235_ = lean_string_dec_eq(v_x_191_, v___x_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_236_ = ((lean_object*)(l_Lake_help___closed__20));
v___x_237_ = lean_string_dec_eq(v_x_191_, v___x_236_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_238_ = ((lean_object*)(l_Lake_help___closed__21));
v___x_239_ = lean_string_dec_eq(v_x_191_, v___x_238_);
if (v___x_239_ == 0)
{
lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_240_ = ((lean_object*)(l_Lake_help___closed__22));
v___x_241_ = lean_string_dec_eq(v_x_191_, v___x_240_);
if (v___x_241_ == 0)
{
lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_242_ = ((lean_object*)(l_Lake_help___closed__23));
v___x_243_ = lean_string_dec_eq(v_x_191_, v___x_242_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_244_ = ((lean_object*)(l_Lake_help___closed__24));
v___x_245_ = lean_string_dec_eq(v_x_191_, v___x_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_246_ = ((lean_object*)(l_Lake_help___closed__25));
v___x_247_ = lean_string_dec_eq(v_x_191_, v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; uint8_t v___x_249_; 
v___x_248_ = ((lean_object*)(l_Lake_help___closed__26));
v___x_249_ = lean_string_dec_eq(v_x_191_, v___x_248_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; 
v___x_250_ = l_Lake_usage;
return v___x_250_;
}
else
{
lean_object* v___x_251_; 
v___x_251_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpTranslateConfig___closed__0));
return v___x_251_;
}
}
else
{
lean_object* v___x_252_; 
v___x_252_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpLean___closed__0));
return v___x_252_;
}
}
else
{
lean_object* v___x_253_; 
v___x_253_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpSamply___closed__0));
return v___x_253_;
}
}
else
{
lean_object* v___x_254_; 
v___x_254_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpExe___closed__0));
return v___x_254_;
}
}
else
{
lean_object* v___x_255_; 
v___x_255_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpExe___closed__0));
return v___x_255_;
}
}
else
{
lean_object* v___x_256_; 
v___x_256_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpEnv___closed__0));
return v___x_256_;
}
}
else
{
lean_object* v___x_257_; 
v___x_257_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpServe___closed__0));
return v___x_257_;
}
}
else
{
lean_object* v___x_258_; 
v___x_258_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpScriptRun___closed__0));
return v___x_258_;
}
}
else
{
lean_object* v___x_259_; 
v___x_259_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpScriptList___closed__0));
return v___x_259_;
}
}
else
{
lean_object* v___x_260_; 
v___x_260_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpScriptCli___closed__0));
return v___x_260_;
}
}
else
{
lean_object* v___x_261_; 
v___x_261_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCheck___closed__0));
return v___x_261_;
}
}
else
{
lean_object* v___x_262_; 
v___x_262_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpComparator___closed__0));
return v___x_262_;
}
}
else
{
lean_object* v___x_263_; 
v___x_263_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpShake___closed__0));
return v___x_263_;
}
}
else
{
lean_object* v___x_264_; 
v___x_264_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpClean___closed__0));
return v___x_264_;
}
}
else
{
lean_object* v___x_265_; 
v___x_265_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCheckLint___closed__0));
return v___x_265_;
}
}
else
{
lean_object* v___x_266_; 
v___x_266_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpLint___closed__0));
return v___x_266_;
}
}
else
{
lean_object* v___x_267_; 
v___x_267_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCheckTest___closed__0));
return v___x_267_;
}
}
else
{
lean_object* v___x_268_; 
v___x_268_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpTest___closed__0));
return v___x_268_;
}
}
else
{
lean_object* v___x_269_; 
v___x_269_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCacheCli___closed__0));
return v___x_269_;
}
}
else
{
lean_object* v___x_270_; 
v___x_270_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpUpload___closed__0));
return v___x_270_;
}
}
else
{
lean_object* v___x_271_; 
v___x_271_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpUnpack___closed__0));
return v___x_271_;
}
}
else
{
lean_object* v___x_272_; 
v___x_272_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpPack___closed__0));
return v___x_272_;
}
}
else
{
lean_object* v___x_273_; 
v___x_273_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpUpdate___closed__0));
return v___x_273_;
}
}
else
{
lean_object* v___x_274_; 
v___x_274_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpUpdate___closed__0));
return v___x_274_;
}
}
else
{
lean_object* v___x_275_; 
v___x_275_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpQuery___closed__0));
return v___x_275_;
}
}
else
{
lean_object* v___x_276_; 
v___x_276_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpCheckBuild___closed__0));
return v___x_276_;
}
}
else
{
lean_object* v___x_277_; 
v___x_277_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpBuild___closed__0));
return v___x_277_;
}
}
else
{
lean_object* v___x_278_; 
v___x_278_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpInit___closed__0));
return v___x_278_;
}
}
else
{
lean_object* v___x_279_; 
v___x_279_ = ((lean_object*)(l___private_Lake_CLI_Help_0__Lake_helpNew___closed__0));
return v___x_279_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_help___boxed(lean_object* v_x_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_Lake_help(v_x_280_);
lean_dec_ref(v_x_280_);
return v_res_281_;
}
}
lean_object* runtime_initialize_Init_Data_ToString(uint8_t builtin);
lean_object* runtime_initialize_Lake_Version(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Defaults(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_CLI_Help(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_ToString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Defaults(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_usage = _init_l_Lake_usage();
lean_mark_persistent(l_Lake_usage);
l___private_Lake_CLI_Help_0__Lake_helpCacheGet = _init_l___private_Lake_CLI_Help_0__Lake_helpCacheGet();
lean_mark_persistent(l___private_Lake_CLI_Help_0__Lake_helpCacheGet);
l___private_Lake_CLI_Help_0__Lake_helpCachePut = _init_l___private_Lake_CLI_Help_0__Lake_helpCachePut();
lean_mark_persistent(l___private_Lake_CLI_Help_0__Lake_helpCachePut);
l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged = _init_l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged();
lean_mark_persistent(l___private_Lake_CLI_Help_0__Lake_helpCachePutStaged);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_CLI_Help(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ToString(uint8_t builtin);
lean_object* initialize_Lake_Version(uint8_t builtin);
lean_object* initialize_Lake_Config_Defaults(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_CLI_Help(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ToString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Version(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Defaults(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_CLI_Help(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_CLI_Help(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_CLI_Help(builtin);
}
#ifdef __cplusplus
}
#endif
