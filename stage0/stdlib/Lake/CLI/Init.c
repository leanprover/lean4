// Lean compiler output
// Module: Lake.CLI.Init
// Imports: public import Lake.Config.Env public import Lake.Config.Lang import Lake.Util.Git import Lake.Load.Workspace import Init.Data.String.Modify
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern uint32_t l_Lean_idBeginEscape;
lean_object* lean_string_push(lean_object*, uint32_t);
extern uint32_t l_Lean_idEndEscape;
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lake_defaultConfigFile;
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
extern lean_object* l_Lake_defaultManifestFile;
extern lean_object* l_Lean_Options_empty;
extern lean_object* l_Lean_NameSet_empty;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_updateManifest(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
extern lean_object* l_Lake_defaultLakeDir;
lean_object* lean_io_prim_handle_put_str(lean_object*, lean_object*);
extern lean_object* l_Lake_toolchainFileName;
lean_object* lean_string_utf8_byte_size(lean_object*);
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lake_Git_upstreamBranch;
lean_object* l_Lake_GitRepo_checkoutBranch(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_GitRepo_quietInit(lean_object*, lean_object*);
uint8_t l_Lake_GitRepo_insideWorkTree(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_utf8_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_IO_FS_createDirAll(lean_object*);
lean_object* l_Lake_ConfigLang_fileExtension(uint8_t);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
uint32_t lean_uint32_add(uint32_t, uint32_t);
lean_object* l_Lake_StdVer_toString(lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* l_Lake_ToolchainVer_ofString(lean_object*);
lean_object* l_Lake_toUpperCamelCase(lean_object*);
lean_object* l_Lean_modToFilePath(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_stringToLegalOrSimpleName(lean_object*);
lean_object* lean_io_realpath(lean_object*);
lean_object* l_System_FilePath_fileName(lean_object*);
static const lean_string_object l_Lake_defaultExeRoot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Main"};
static const lean_object* l_Lake_defaultExeRoot___closed__0 = (const lean_object*)&l_Lake_defaultExeRoot___closed__0_value;
static const lean_ctor_object l_Lake_defaultExeRoot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_defaultExeRoot___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 217, 115, 245, 30, 114, 54, 221)}};
static const lean_object* l_Lake_defaultExeRoot___closed__1 = (const lean_object*)&l_Lake_defaultExeRoot___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_defaultExeRoot = (const lean_object*)&l_Lake_defaultExeRoot___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__0_value;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__1;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2_value;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__3;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_gitignoreContents;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_basicFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "def hello := \"world\"\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_basicFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_basicFileContents___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Init_0__Lake_basicFileContents = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_basicFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "-- This module serves as the root of the `"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 87, .m_capacity = 87, .m_length = 86, .m_data = "` library.\n-- Import modules here that should be built as part of the library.\nimport "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ".Basic\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libRootFileContents(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libRootFileContents___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "import "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents(lean_object*);
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__0;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".lean"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__1_value;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__2;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mainFileName;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mainFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "\n\ndef main : IO Unit :=\n  IO.println s!\"Hello, {hello}!\"\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mainFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mainFileContents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mainFileContents(lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_exeFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "def main : IO Unit :=\n  IO.println s!\"Hello, world!\"\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_exeFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_exeFileContents___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Init_0__Lake_exeFileContents = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_exeFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "import Lake\nopen Lake DSL\n\npackage "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = " where\n  version := v!\"0.1.0\"\n\nlean_lib "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = " where\n  -- add library configuration options here\n\n@[default_target]\nlean_exe "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = " where\n  root := `Main\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__3 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "name = "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "\nversion = \"0.1.0\"\ndefaultTargets = ["};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "]\n\n[[lean_lib]]\nname = "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "\n\n[[lean_exe]]\nname = "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__3 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__3_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "\nroot = \"Main\"\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__4 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_exeLeanConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = " where\n  version := v!\"0.1.0\"\n\n@[default_target]\nlean_exe "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_exeLeanConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_exeLeanConfigFileContents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_exeLeanConfigFileContents(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_exeTomlConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "]\n\n[[lean_exe]]\nname = "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_exeTomlConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_exeTomlConfigFileContents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_exeTomlConfigFileContents(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = " where\n  version := v!\"0.1.0\"\n\n@[default_target]\nlean_lib "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = " where\n  -- add library configuration options here\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libTomlConfigFileContents(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 192, .m_capacity = 192, .m_length = 185, .m_data = " where\n  version := v!\"0.1.0\"\n  keywords := #[\"math\"]\n  leanOptions := #[\n    ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b`\n  ]\n\nrequire \"leanprover-community\" / \"mathlib\" @ git "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "\n\n@[default_target]\nlean_lib "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = " where\n  -- add any library configuration options here\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "\nversion = \"0.1.0\"\nkeywords = [\"math\"]\ndefaultTargets = ["};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 137, .m_capacity = 137, .m_length = 134, .m_data = "]\n\n[leanOptions]\npp.unicode.fun = true # pretty-prints `fun a ↦ b`\n\n[[require]]\nname = \"mathlib\"\nscope = \"leanprover-community\"\nrev = "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "\n\n[[lean_lib]]\nname = "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 324, .m_capacity = 324, .m_length = 305, .m_data = " where\n  version := v!\"0.1.0\"\n  keywords := #[\"math\"]\n  leanOptions := #[\n    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`\n    ⟨`relaxedAutoImplicit, false⟩,\n    ⟨`maxSynthPendingDepth, .ofNat 3⟩,\n    ⟨`weak.linter.mathlibStandardSet, true⟩,\n  ]\n\nrequire \"leanprover-community\" / \"mathlib\" @ git "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathTomlConfigFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 228, .m_capacity = 228, .m_length = 225, .m_data = "]\n\n[leanOptions]\npp.unicode.fun = true # pretty-prints `fun a ↦ b`\nrelaxedAutoImplicit = false\nweak.linter.mathlibStandardSet = true\nmaxSynthPendingDepth = 3\n\n[[require]]\nname = \"mathlib\"\nscope = \"leanprover-community\"\nrev = "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathTomlConfigFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathTomlConfigFileContents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathTomlConfigFileContents(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_readmeFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "# "};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_readmeFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_readmeFileContents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_readmeFileContents(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_readmeFileContents___boxed(lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 476, .m_capacity = 476, .m_length = 475, .m_data = "\n\n## GitHub configuration\n\nTo set up your new GitHub repository, follow these steps:\n\n* Under your repository name, click **Settings**.\n* In the **Actions** section of the sidebar, click \"General\".\n* Check the box **Allow GitHub Actions to create and approve pull requests**.\n* Click the **Pages** section of the settings sidebar.\n* In the **Source** dropdown menu, select \"GitHub Actions\".\n\nAfter following the steps above, you can remove this section from the README file.\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents___boxed(lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_leanActionWorkflowContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 201, .m_capacity = 201, .m_length = 200, .m_data = "name: Lean Action CI\n\non:\n  push:\n  pull_request:\n  workflow_dispatch:\n\njobs:\n  build:\n    runs-on: ubuntu-latest\n\n    steps:\n      - uses: actions/checkout@v7\n      - uses: leanprover/lean-action@v1\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_leanActionWorkflowContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_leanActionWorkflowContents___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Init_0__Lake_leanActionWorkflowContents = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_leanActionWorkflowContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathBuildActionWorkflowContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 488, .m_capacity = 488, .m_length = 487, .m_data = "name: Lean Action CI\n\non:\n  push:\n  pull_request:\n  workflow_dispatch:\n\n# Sets permissions of the GITHUB_TOKEN to allow deployment to GitHub Pages\npermissions:\n  contents: read # Read access to repository contents\n  pages: write # Write access to GitHub Pages\n  id-token: write # Write access to ID tokens\n\njobs:\n  build:\n    runs-on: ubuntu-latest\n\n    steps:\n      - uses: actions/checkout@v7\n      - uses: leanprover/lean-action@v1\n      - uses: leanprover-community/docgen-action@v1\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathBuildActionWorkflowContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathBuildActionWorkflowContents___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Init_0__Lake_mathBuildActionWorkflowContents = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathBuildActionWorkflowContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_mathUpdateActionWorkflowContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1951, .m_capacity = 1951, .m_length = 1950, .m_data = "name: Update Dependencies\n\non:\n  # schedule:             # Sets a schedule to trigger the workflow\n  #   - cron: \"0 8 * * *\" # Every day at 08:00 AM UTC (see https://docs.github.com/en/actions/writing-workflows/choosing-when-your-workflow-runs/events-that-trigger-workflows#schedule)\n  workflow_dispatch:    # Allows the workflow to be triggered manually via the GitHub interface\n\njobs:\n  check-for-updates: # Determines which updates to apply.\n    runs-on: ubuntu-latest\n    outputs:\n      is-update-available: ${{ steps.check-for-updates.outputs.is-update-available }}\n      new-tags: ${{ steps.check-for-updates.outputs.new-tags }}\n    steps:\n      - name: Run the action\n        id: check-for-updates\n        uses: leanprover-community/mathlib-update-action@v1\n        # START CONFIGURATION BLOCK 1\n        # END CONFIGURATION BLOCK 1\n  do-update: # Runs the upgrade, tests it, and makes a PR/issue/commit.\n    runs-on: ubuntu-latest\n    permissions:\n      contents: write      # Grants permission to push changes to the repository\n      issues: write        # Grants permission to create or update issues\n      pull-requests: write # Grants permission to create or update pull requests\n    needs: check-for-updates\n    if: ${{ needs.check-for-updates.outputs.is-update-available == 'true' }}\n    strategy: # Runs for each update discovered by the `check-for-updates` job.\n      max-parallel: 1 # Ensures that the PRs/issues are created in order.\n      matrix:\n        tag: ${{ fromJSON(needs.check-for-updates.outputs.new-tags) }}\n    steps:\n      - name: Run the action\n        id: update-the-repo\n        uses: leanprover-community/mathlib-update-action/do-update@v1\n        with:\n          tag: ${{ matrix.tag }}\n          # START CONFIGURATION BLOCK 2\n          on_update_succeeds: pr # Create a pull request if the update succeeds\n          on_update_fails: issue # Create an issue if the update fails\n          # END CONFIGURATION BLOCK 2\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_mathUpdateActionWorkflowContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathUpdateActionWorkflowContents___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Init_0__Lake_mathUpdateActionWorkflowContents = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_mathUpdateActionWorkflowContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createReleaseActionWorkflowContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 428, .m_capacity = 428, .m_length = 427, .m_data = "name: Create Release\n\non:\n  push:\n    branches:\n      - 'main'\n      - 'master'\n    paths:\n      - 'lean-toolchain'\n\njobs:\n  lean-release-tag:\n    name: Add Lean release tag\n    runs-on: ubuntu-latest\n    permissions:\n      contents: write\n    steps:\n    - name: lean-release-tag action\n      uses: leanprover-community/lean-release-tag@v1\n      with:\n        do-release: true\n        GITHUB_TOKEN: ${{ secrets.GITHUB_TOKEN }}\n"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createReleaseActionWorkflowContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createReleaseActionWorkflowContents___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_CLI_Init_0__Lake_createReleaseActionWorkflowContents = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createReleaseActionWorkflowContents___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_std_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_std_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_std_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_std_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_exe_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_exe_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_exe_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_exe_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_lib_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_lib_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_lib_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_lib_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_mathLax_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_mathLax_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_mathLax_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_mathLax_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_math_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_math_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_math_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_math_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_instReprInitTemplate_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lake.InitTemplate.std"};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__0 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprInitTemplate_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprInitTemplate_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__1 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__1_value;
static const lean_string_object l_Lake_instReprInitTemplate_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lake.InitTemplate.exe"};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__2 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__2_value;
static const lean_ctor_object l_Lake_instReprInitTemplate_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprInitTemplate_repr___closed__2_value)}};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__3 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__3_value;
static const lean_string_object l_Lake_instReprInitTemplate_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lake.InitTemplate.lib"};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__4 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__4_value;
static const lean_ctor_object l_Lake_instReprInitTemplate_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprInitTemplate_repr___closed__4_value)}};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__5 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__5_value;
static const lean_string_object l_Lake_instReprInitTemplate_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lake.InitTemplate.mathLax"};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__6 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__6_value;
static const lean_ctor_object l_Lake_instReprInitTemplate_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprInitTemplate_repr___closed__6_value)}};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__7 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__7_value;
static const lean_string_object l_Lake_instReprInitTemplate_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lake.InitTemplate.math"};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__8 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__8_value;
static const lean_ctor_object l_Lake_instReprInitTemplate_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprInitTemplate_repr___closed__8_value)}};
static const lean_object* l_Lake_instReprInitTemplate_repr___closed__9 = (const lean_object*)&l_Lake_instReprInitTemplate_repr___closed__9_value;
static lean_once_cell_t l_Lake_instReprInitTemplate_repr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprInitTemplate_repr___closed__10;
static lean_once_cell_t l_Lake_instReprInitTemplate_repr___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprInitTemplate_repr___closed__11;
LEAN_EXPORT lean_object* l_Lake_instReprInitTemplate_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprInitTemplate_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprInitTemplate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprInitTemplate_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprInitTemplate___closed__0 = (const lean_object*)&l_Lake_instReprInitTemplate___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprInitTemplate = (const lean_object*)&l_Lake_instReprInitTemplate___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_InitTemplate_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqInitTemplate(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqInitTemplate___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instInhabitedInitTemplate;
static const lean_string_object l_Lake_InitTemplate_ofString_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "std"};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__0 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__0_value;
static const lean_string_object l_Lake_InitTemplate_ofString_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "exe"};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__1 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__1_value;
static const lean_string_object l_Lake_InitTemplate_ofString_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lib"};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__2 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__2_value;
static const lean_string_object l_Lake_InitTemplate_ofString_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "math-lax"};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__3 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__3_value;
static const lean_string_object l_Lake_InitTemplate_ofString_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "math"};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__4 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__4_value;
static const lean_ctor_object l_Lake_InitTemplate_ofString_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__5 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__5_value;
static const lean_ctor_object l_Lake_InitTemplate_ofString_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__6 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__6_value;
static const lean_ctor_object l_Lake_InitTemplate_ofString_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__7 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__7_value;
static const lean_ctor_object l_Lake_InitTemplate_ofString_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__8 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__8_value;
static const lean_ctor_object l_Lake_InitTemplate_ofString_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_InitTemplate_ofString_x3f___closed__9 = (const lean_object*)&l_Lake_InitTemplate_ofString_x3f___closed__9_value;
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ofString_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ofString_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0_value;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__1;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__2;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_escapeIdent(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_escapeIdent___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_CLI_Init_0__Lake_escapeName_x21_spec__0(lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lake.CLI.Init"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "_private.Lake.CLI.Init.0.Lake.escapeName!"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__2_value;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__3;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__4 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__4_value;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__5;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_dotlessName_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_dotlessName(lean_object*);
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "master"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "v"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "creating lean-action CI workflow"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__0_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ".github"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "workflows"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__3 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__3_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "lean_action_ci.yml"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__4 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__4_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "created lean-action CI workflow at '"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__5 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__5_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__6 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__6_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "update.yml"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__7 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__7_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "created Mathlib update CI workflow at '"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__8 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__8_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "create-release.yml"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__9 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__9_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "created create-release CI workflow at '"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__10 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__10_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "create-release CI workflow already exists"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__11 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__11_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__11_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__12 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__12_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Mathlib update CI workflow already exists"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__13 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__13_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__13_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__14 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__14_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "lean-action CI workflow already exists"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__15 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__15_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__15_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__16 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__16_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 93, .m_capacity = 93, .m_length = 92, .m_data = "creating a new math package with a non-release Lean toolchain; Mathlib may not work properly"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__1_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 117, .m_capacity = 117, .m_length = 116, .m_data = "could not create a `lean-toolchain` file for the new package; no known toolchain name for the current Elan/Lean/Lake"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__3 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__3_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__4 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__4_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ".gitignore"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__5 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__5_value;
static const lean_array_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6_value;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "failed to initialize git repository"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__10 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__10_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__11 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__11_value;
static lean_once_cell_t l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "README.md"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__13 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__13_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Basic.lean"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__14 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__14_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__15 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__15_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "package already initialized"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__16 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__16_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_initPkg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__16_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___closed__17 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__17_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Init_0__Lake_initPkg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__0(uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0___boxed__const__1;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1___boxed__const__1;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1;
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2___boxed(lean_object*);
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "illegal package name '"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__0 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "init"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__1 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lake"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__2 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "main"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__3 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__3_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__4 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__4_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__2_value),((lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__4_value)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__5 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__5_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__15_value),((lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__5_value)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__6 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__6_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__1_value),((lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__6_value)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__7 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__7_value;
static const lean_string_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "reserved package name"};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__8 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__8_value;
static const lean_ctor_object l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__8_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__9 = (const lean_object*)&l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Init_0__Lake_initPkg___at___00Lake_init_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___at___00Lake_init_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_init___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "illegal package name: could not derive one from '"};
static const lean_object* l_Lake_init___closed__0 = (const lean_object*)&l_Lake_init___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_init(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_init___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_new(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_new___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__1(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_6_ = l_Lake_defaultLakeDir;
v___x_7_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__0));
v___x_8_ = lean_string_append(v___x_7_, v___x_6_);
return v___x_8_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__3(void){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_10_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2));
v___x_11_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__1, &l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__1_once, _init_l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__1);
v___x_12_ = lean_string_append(v___x_11_, v___x_10_);
return v___x_12_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_gitignoreContents(void){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__3, &l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__3_once, _init_l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__3);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libRootFileContents(lean_object* v_libName_19_, lean_object* v_libRoot_20_){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_21_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__0));
v___x_22_ = lean_string_append(v___x_21_, v_libName_19_);
v___x_23_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__1));
v___x_24_ = lean_string_append(v___x_22_, v___x_23_);
v___x_25_ = 1;
v___x_26_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_libRoot_20_, v___x_25_);
v___x_27_ = lean_string_append(v___x_24_, v___x_26_);
lean_dec_ref(v___x_26_);
v___x_28_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__2));
v___x_29_ = lean_string_append(v___x_27_, v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libRootFileContents___boxed(lean_object* v_libName_30_, lean_object* v_libRoot_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l___private_Lake_CLI_Init_0__Lake_libRootFileContents(v_libName_30_, v_libRoot_31_);
lean_dec_ref(v_libName_30_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents(lean_object* v_libRoot_34_){
_start:
{
lean_object* v___x_35_; uint8_t v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_35_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents___closed__0));
v___x_36_ = 1;
v___x_37_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_libRoot_34_, v___x_36_);
v___x_38_ = lean_string_append(v___x_35_, v___x_37_);
lean_dec_ref(v___x_37_);
v___x_39_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_libRootFileContents___closed__2));
v___x_40_ = lean_string_append(v___x_38_, v___x_39_);
return v___x_40_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__0(void){
_start:
{
uint8_t v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_41_ = 1;
v___x_42_ = ((lean_object*)(l_Lake_defaultExeRoot));
v___x_43_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_42_, v___x_41_);
return v___x_43_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__2(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_45_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__1));
v___x_46_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__0, &l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__0_once, _init_l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__0);
v___x_47_ = lean_string_append(v___x_46_, v___x_45_);
return v___x_47_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_mainFileName(void){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__2, &l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__2_once, _init_l___private_Lake_CLI_Init_0__Lake_mainFileName___closed__2);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mainFileContents(lean_object* v_libRoot_50_){
_start:
{
lean_object* v___x_51_; uint8_t v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_51_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents___closed__0));
v___x_52_ = 1;
v___x_53_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_libRoot_50_, v___x_52_);
v___x_54_ = lean_string_append(v___x_51_, v___x_53_);
lean_dec_ref(v___x_53_);
v___x_55_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mainFileContents___closed__0));
v___x_56_ = lean_string_append(v___x_54_, v___x_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents(lean_object* v_pkgName_63_, lean_object* v_libRoot_64_, lean_object* v_exeName_65_){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_66_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__0));
v___x_67_ = l_String_quote(v_pkgName_63_);
v___x_68_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_68_, 0, v___x_67_);
v___x_69_ = l_Std_Format_defWidth;
v___x_70_ = lean_unsigned_to_nat(0u);
v___x_71_ = l_Std_Format_pretty(v___x_68_, v___x_69_, v___x_70_, v___x_70_);
v___x_72_ = lean_string_append(v___x_66_, v___x_71_);
lean_dec_ref(v___x_71_);
v___x_73_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__1));
v___x_74_ = lean_string_append(v___x_72_, v___x_73_);
v___x_75_ = lean_string_append(v___x_74_, v_libRoot_64_);
v___x_76_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__2));
v___x_77_ = lean_string_append(v___x_75_, v___x_76_);
v___x_78_ = l_String_quote(v_exeName_65_);
v___x_79_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_79_, 0, v___x_78_);
v___x_80_ = l_Std_Format_pretty(v___x_79_, v___x_69_, v___x_70_, v___x_70_);
v___x_81_ = lean_string_append(v___x_77_, v___x_80_);
lean_dec_ref(v___x_80_);
v___x_82_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__3));
v___x_83_ = lean_string_append(v___x_81_, v___x_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___boxed(lean_object* v_pkgName_84_, lean_object* v_libRoot_85_, lean_object* v_exeName_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents(v_pkgName_84_, v_libRoot_85_, v_exeName_86_);
lean_dec_ref(v_libRoot_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents(lean_object* v_pkgName_93_, lean_object* v_libRoot_94_, lean_object* v_exeName_95_){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_96_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__0));
v___x_97_ = l_String_quote(v_pkgName_93_);
v___x_98_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
v___x_99_ = l_Std_Format_defWidth;
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = l_Std_Format_pretty(v___x_98_, v___x_99_, v___x_100_, v___x_100_);
v___x_102_ = lean_string_append(v___x_96_, v___x_101_);
lean_dec_ref(v___x_101_);
v___x_103_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__1));
v___x_104_ = lean_string_append(v___x_102_, v___x_103_);
v___x_105_ = l_String_quote(v_exeName_95_);
v___x_106_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
v___x_107_ = l_Std_Format_pretty(v___x_106_, v___x_99_, v___x_100_, v___x_100_);
v___x_108_ = lean_string_append(v___x_104_, v___x_107_);
v___x_109_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__2));
v___x_110_ = lean_string_append(v___x_108_, v___x_109_);
v___x_111_ = l_String_quote(v_libRoot_94_);
v___x_112_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
v___x_113_ = l_Std_Format_pretty(v___x_112_, v___x_99_, v___x_100_, v___x_100_);
v___x_114_ = lean_string_append(v___x_110_, v___x_113_);
lean_dec_ref(v___x_113_);
v___x_115_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__3));
v___x_116_ = lean_string_append(v___x_114_, v___x_115_);
v___x_117_ = lean_string_append(v___x_116_, v___x_107_);
lean_dec_ref(v___x_107_);
v___x_118_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__4));
v___x_119_ = lean_string_append(v___x_117_, v___x_118_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_exeLeanConfigFileContents(lean_object* v_pkgName_121_, lean_object* v_exeName_122_){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_123_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__0));
v___x_124_ = l_String_quote(v_pkgName_121_);
v___x_125_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
v___x_126_ = l_Std_Format_defWidth;
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = l_Std_Format_pretty(v___x_125_, v___x_126_, v___x_127_, v___x_127_);
v___x_129_ = lean_string_append(v___x_123_, v___x_128_);
lean_dec_ref(v___x_128_);
v___x_130_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_exeLeanConfigFileContents___closed__0));
v___x_131_ = lean_string_append(v___x_129_, v___x_130_);
v___x_132_ = l_String_quote(v_exeName_122_);
v___x_133_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
v___x_134_ = l_Std_Format_pretty(v___x_133_, v___x_126_, v___x_127_, v___x_127_);
v___x_135_ = lean_string_append(v___x_131_, v___x_134_);
lean_dec_ref(v___x_134_);
v___x_136_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__3));
v___x_137_ = lean_string_append(v___x_135_, v___x_136_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_exeTomlConfigFileContents(lean_object* v_pkgName_139_, lean_object* v_exeName_140_){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_141_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__0));
v___x_142_ = l_String_quote(v_pkgName_139_);
v___x_143_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_143_, 0, v___x_142_);
v___x_144_ = l_Std_Format_defWidth;
v___x_145_ = lean_unsigned_to_nat(0u);
v___x_146_ = l_Std_Format_pretty(v___x_143_, v___x_144_, v___x_145_, v___x_145_);
v___x_147_ = lean_string_append(v___x_141_, v___x_146_);
lean_dec_ref(v___x_146_);
v___x_148_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__1));
v___x_149_ = lean_string_append(v___x_147_, v___x_148_);
v___x_150_ = l_String_quote(v_exeName_140_);
v___x_151_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_151_, 0, v___x_150_);
v___x_152_ = l_Std_Format_pretty(v___x_151_, v___x_144_, v___x_145_, v___x_145_);
v___x_153_ = lean_string_append(v___x_149_, v___x_152_);
v___x_154_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_exeTomlConfigFileContents___closed__0));
v___x_155_ = lean_string_append(v___x_153_, v___x_154_);
v___x_156_ = lean_string_append(v___x_155_, v___x_152_);
lean_dec_ref(v___x_152_);
v___x_157_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__4));
v___x_158_ = lean_string_append(v___x_156_, v___x_157_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents(lean_object* v_pkgName_161_, lean_object* v_libRoot_162_){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_163_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__0));
v___x_164_ = l_String_quote(v_pkgName_161_);
v___x_165_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
v___x_166_ = l_Std_Format_defWidth;
v___x_167_ = lean_unsigned_to_nat(0u);
v___x_168_ = l_Std_Format_pretty(v___x_165_, v___x_166_, v___x_167_, v___x_167_);
v___x_169_ = lean_string_append(v___x_163_, v___x_168_);
lean_dec_ref(v___x_168_);
v___x_170_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___closed__0));
v___x_171_ = lean_string_append(v___x_169_, v___x_170_);
v___x_172_ = lean_string_append(v___x_171_, v_libRoot_162_);
v___x_173_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___closed__1));
v___x_174_ = lean_string_append(v___x_172_, v___x_173_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents___boxed(lean_object* v_pkgName_175_, lean_object* v_libRoot_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents(v_pkgName_175_, v_libRoot_176_);
lean_dec_ref(v_libRoot_176_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_libTomlConfigFileContents(lean_object* v_pkgName_178_, lean_object* v_libRoot_179_){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_180_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__0));
v___x_181_ = l_String_quote(v_pkgName_178_);
v___x_182_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
v___x_183_ = l_Std_Format_defWidth;
v___x_184_ = lean_unsigned_to_nat(0u);
v___x_185_ = l_Std_Format_pretty(v___x_182_, v___x_183_, v___x_184_, v___x_184_);
v___x_186_ = lean_string_append(v___x_180_, v___x_185_);
lean_dec_ref(v___x_185_);
v___x_187_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__1));
v___x_188_ = lean_string_append(v___x_186_, v___x_187_);
v___x_189_ = l_String_quote(v_libRoot_179_);
v___x_190_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
v___x_191_ = l_Std_Format_pretty(v___x_190_, v___x_183_, v___x_184_, v___x_184_);
v___x_192_ = lean_string_append(v___x_188_, v___x_191_);
v___x_193_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__2));
v___x_194_ = lean_string_append(v___x_192_, v___x_193_);
v___x_195_ = lean_string_append(v___x_194_, v___x_191_);
lean_dec_ref(v___x_191_);
v___x_196_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2));
v___x_197_ = lean_string_append(v___x_195_, v___x_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents(lean_object* v_pkgName_201_, lean_object* v_libRoot_202_, lean_object* v_rev_203_){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_204_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__0));
v___x_205_ = l_String_quote(v_pkgName_201_);
v___x_206_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
v___x_207_ = l_Std_Format_defWidth;
v___x_208_ = lean_unsigned_to_nat(0u);
v___x_209_ = l_Std_Format_pretty(v___x_206_, v___x_207_, v___x_208_, v___x_208_);
v___x_210_ = lean_string_append(v___x_204_, v___x_209_);
lean_dec_ref(v___x_209_);
v___x_211_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__0));
v___x_212_ = lean_string_append(v___x_210_, v___x_211_);
v___x_213_ = l_String_quote(v_rev_203_);
v___x_214_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
v___x_215_ = l_Std_Format_pretty(v___x_214_, v___x_207_, v___x_208_, v___x_208_);
v___x_216_ = lean_string_append(v___x_212_, v___x_215_);
lean_dec_ref(v___x_215_);
v___x_217_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__1));
v___x_218_ = lean_string_append(v___x_216_, v___x_217_);
v___x_219_ = lean_string_append(v___x_218_, v_libRoot_202_);
v___x_220_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__2));
v___x_221_ = lean_string_append(v___x_219_, v___x_220_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___boxed(lean_object* v_pkgName_222_, lean_object* v_libRoot_223_, lean_object* v_rev_224_){
_start:
{
lean_object* v_res_225_; 
v_res_225_ = l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents(v_pkgName_222_, v_libRoot_223_, v_rev_224_);
lean_dec_ref(v_libRoot_223_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents(lean_object* v_pkgName_229_, lean_object* v_libRoot_230_, lean_object* v_rev_231_){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_232_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__0));
v___x_233_ = l_String_quote(v_pkgName_229_);
v___x_234_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
v___x_235_ = l_Std_Format_defWidth;
v___x_236_ = lean_unsigned_to_nat(0u);
v___x_237_ = l_Std_Format_pretty(v___x_234_, v___x_235_, v___x_236_, v___x_236_);
v___x_238_ = lean_string_append(v___x_232_, v___x_237_);
lean_dec_ref(v___x_237_);
v___x_239_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__0));
v___x_240_ = lean_string_append(v___x_238_, v___x_239_);
v___x_241_ = l_String_quote(v_libRoot_230_);
v___x_242_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
v___x_243_ = l_Std_Format_pretty(v___x_242_, v___x_235_, v___x_236_, v___x_236_);
v___x_244_ = lean_string_append(v___x_240_, v___x_243_);
v___x_245_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__1));
v___x_246_ = lean_string_append(v___x_244_, v___x_245_);
v___x_247_ = l_String_quote(v_rev_231_);
v___x_248_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_248_, 0, v___x_247_);
v___x_249_ = l_Std_Format_pretty(v___x_248_, v___x_235_, v___x_236_, v___x_236_);
v___x_250_ = lean_string_append(v___x_246_, v___x_249_);
lean_dec_ref(v___x_249_);
v___x_251_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__2));
v___x_252_ = lean_string_append(v___x_250_, v___x_251_);
v___x_253_ = lean_string_append(v___x_252_, v___x_243_);
lean_dec_ref(v___x_243_);
v___x_254_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2));
v___x_255_ = lean_string_append(v___x_253_, v___x_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents(lean_object* v_pkgName_257_, lean_object* v_libRoot_258_, lean_object* v_rev_259_){
_start:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_260_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents___closed__0));
v___x_261_ = l_String_quote(v_pkgName_257_);
v___x_262_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
v___x_263_ = l_Std_Format_defWidth;
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = l_Std_Format_pretty(v___x_262_, v___x_263_, v___x_264_, v___x_264_);
v___x_266_ = lean_string_append(v___x_260_, v___x_265_);
lean_dec_ref(v___x_265_);
v___x_267_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents___closed__0));
v___x_268_ = lean_string_append(v___x_266_, v___x_267_);
v___x_269_ = l_String_quote(v_rev_259_);
v___x_270_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
v___x_271_ = l_Std_Format_pretty(v___x_270_, v___x_263_, v___x_264_, v___x_264_);
v___x_272_ = lean_string_append(v___x_268_, v___x_271_);
lean_dec_ref(v___x_271_);
v___x_273_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__1));
v___x_274_ = lean_string_append(v___x_272_, v___x_273_);
v___x_275_ = lean_string_append(v___x_274_, v_libRoot_258_);
v___x_276_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents___closed__2));
v___x_277_ = lean_string_append(v___x_275_, v___x_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents___boxed(lean_object* v_pkgName_278_, lean_object* v_libRoot_279_, lean_object* v_rev_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents(v_pkgName_278_, v_libRoot_279_, v_rev_280_);
lean_dec_ref(v_libRoot_279_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathTomlConfigFileContents(lean_object* v_pkgName_283_, lean_object* v_libRoot_284_, lean_object* v_rev_285_){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_286_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents___closed__0));
v___x_287_ = l_String_quote(v_pkgName_283_);
v___x_288_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
v___x_289_ = l_Std_Format_defWidth;
v___x_290_ = lean_unsigned_to_nat(0u);
v___x_291_ = l_Std_Format_pretty(v___x_288_, v___x_289_, v___x_290_, v___x_290_);
v___x_292_ = lean_string_append(v___x_286_, v___x_291_);
lean_dec_ref(v___x_291_);
v___x_293_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__0));
v___x_294_ = lean_string_append(v___x_292_, v___x_293_);
v___x_295_ = l_String_quote(v_libRoot_284_);
v___x_296_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
v___x_297_ = l_Std_Format_pretty(v___x_296_, v___x_289_, v___x_290_, v___x_290_);
v___x_298_ = lean_string_append(v___x_294_, v___x_297_);
v___x_299_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathTomlConfigFileContents___closed__0));
v___x_300_ = lean_string_append(v___x_298_, v___x_299_);
v___x_301_ = l_String_quote(v_rev_285_);
v___x_302_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
v___x_303_ = l_Std_Format_pretty(v___x_302_, v___x_289_, v___x_290_, v___x_290_);
v___x_304_ = lean_string_append(v___x_300_, v___x_303_);
lean_dec_ref(v___x_303_);
v___x_305_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents___closed__2));
v___x_306_ = lean_string_append(v___x_304_, v___x_305_);
v___x_307_ = lean_string_append(v___x_306_, v___x_297_);
lean_dec_ref(v___x_297_);
v___x_308_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2));
v___x_309_ = lean_string_append(v___x_307_, v___x_308_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_readmeFileContents(lean_object* v_pkgName_311_){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_312_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_readmeFileContents___closed__0));
v___x_313_ = lean_string_append(v___x_312_, v_pkgName_311_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_readmeFileContents___boxed(lean_object* v_pkgName_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l___private_Lake_CLI_Init_0__Lake_readmeFileContents(v_pkgName_314_);
lean_dec_ref(v_pkgName_314_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents(lean_object* v_pkgName_317_){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_318_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_readmeFileContents___closed__0));
v___x_319_ = lean_string_append(v___x_318_, v_pkgName_317_);
v___x_320_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents___closed__0));
v___x_321_ = lean_string_append(v___x_319_, v___x_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents___boxed(lean_object* v_pkgName_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents(v_pkgName_322_);
lean_dec_ref(v_pkgName_322_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorIdx___impl(uint8_t v_x_332_){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = lean_box(v_x_332_);
v___x_334_ = lean_obj_tag_nat(v___x_333_);
lean_dec(v___x_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorIdx___impl___boxed(lean_object* v_x_335_){
_start:
{
uint8_t v_x_4__boxed_336_; lean_object* v_res_337_; 
v_x_4__boxed_336_ = lean_unbox(v_x_335_);
v_res_337_ = l_Lake_InitTemplate_ctorIdx___impl(v_x_4__boxed_336_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorElim___redArg(lean_object* v_k_338_){
_start:
{
lean_inc(v_k_338_);
return v_k_338_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorElim___redArg___boxed(lean_object* v_k_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l_Lake_InitTemplate_ctorElim___redArg(v_k_339_);
lean_dec(v_k_339_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorElim(lean_object* v_motive_341_, lean_object* v_ctorIdx_342_, uint8_t v_t_343_, lean_object* v_h_344_, lean_object* v_k_345_){
_start:
{
lean_inc(v_k_345_);
return v_k_345_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ctorElim___boxed(lean_object* v_motive_346_, lean_object* v_ctorIdx_347_, lean_object* v_t_348_, lean_object* v_h_349_, lean_object* v_k_350_){
_start:
{
uint8_t v_t_boxed_351_; lean_object* v_res_352_; 
v_t_boxed_351_ = lean_unbox(v_t_348_);
v_res_352_ = l_Lake_InitTemplate_ctorElim(v_motive_346_, v_ctorIdx_347_, v_t_boxed_351_, v_h_349_, v_k_350_);
lean_dec(v_k_350_);
lean_dec(v_ctorIdx_347_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_std_elim___redArg(lean_object* v_std_353_){
_start:
{
lean_inc(v_std_353_);
return v_std_353_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_std_elim___redArg___boxed(lean_object* v_std_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l_Lake_InitTemplate_std_elim___redArg(v_std_354_);
lean_dec(v_std_354_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_std_elim(lean_object* v_motive_356_, uint8_t v_t_357_, lean_object* v_h_358_, lean_object* v_std_359_){
_start:
{
lean_inc(v_std_359_);
return v_std_359_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_std_elim___boxed(lean_object* v_motive_360_, lean_object* v_t_361_, lean_object* v_h_362_, lean_object* v_std_363_){
_start:
{
uint8_t v_t_boxed_364_; lean_object* v_res_365_; 
v_t_boxed_364_ = lean_unbox(v_t_361_);
v_res_365_ = l_Lake_InitTemplate_std_elim(v_motive_360_, v_t_boxed_364_, v_h_362_, v_std_363_);
lean_dec(v_std_363_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_exe_elim___redArg(lean_object* v_exe_366_){
_start:
{
lean_inc(v_exe_366_);
return v_exe_366_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_exe_elim___redArg___boxed(lean_object* v_exe_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l_Lake_InitTemplate_exe_elim___redArg(v_exe_367_);
lean_dec(v_exe_367_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_exe_elim(lean_object* v_motive_369_, uint8_t v_t_370_, lean_object* v_h_371_, lean_object* v_exe_372_){
_start:
{
lean_inc(v_exe_372_);
return v_exe_372_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_exe_elim___boxed(lean_object* v_motive_373_, lean_object* v_t_374_, lean_object* v_h_375_, lean_object* v_exe_376_){
_start:
{
uint8_t v_t_boxed_377_; lean_object* v_res_378_; 
v_t_boxed_377_ = lean_unbox(v_t_374_);
v_res_378_ = l_Lake_InitTemplate_exe_elim(v_motive_373_, v_t_boxed_377_, v_h_375_, v_exe_376_);
lean_dec(v_exe_376_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_lib_elim___redArg(lean_object* v_lib_379_){
_start:
{
lean_inc(v_lib_379_);
return v_lib_379_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_lib_elim___redArg___boxed(lean_object* v_lib_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l_Lake_InitTemplate_lib_elim___redArg(v_lib_380_);
lean_dec(v_lib_380_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_lib_elim(lean_object* v_motive_382_, uint8_t v_t_383_, lean_object* v_h_384_, lean_object* v_lib_385_){
_start:
{
lean_inc(v_lib_385_);
return v_lib_385_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_lib_elim___boxed(lean_object* v_motive_386_, lean_object* v_t_387_, lean_object* v_h_388_, lean_object* v_lib_389_){
_start:
{
uint8_t v_t_boxed_390_; lean_object* v_res_391_; 
v_t_boxed_390_ = lean_unbox(v_t_387_);
v_res_391_ = l_Lake_InitTemplate_lib_elim(v_motive_386_, v_t_boxed_390_, v_h_388_, v_lib_389_);
lean_dec(v_lib_389_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_mathLax_elim___redArg(lean_object* v_mathLax_392_){
_start:
{
lean_inc(v_mathLax_392_);
return v_mathLax_392_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_mathLax_elim___redArg___boxed(lean_object* v_mathLax_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l_Lake_InitTemplate_mathLax_elim___redArg(v_mathLax_393_);
lean_dec(v_mathLax_393_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_mathLax_elim(lean_object* v_motive_395_, uint8_t v_t_396_, lean_object* v_h_397_, lean_object* v_mathLax_398_){
_start:
{
lean_inc(v_mathLax_398_);
return v_mathLax_398_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_mathLax_elim___boxed(lean_object* v_motive_399_, lean_object* v_t_400_, lean_object* v_h_401_, lean_object* v_mathLax_402_){
_start:
{
uint8_t v_t_boxed_403_; lean_object* v_res_404_; 
v_t_boxed_403_ = lean_unbox(v_t_400_);
v_res_404_ = l_Lake_InitTemplate_mathLax_elim(v_motive_399_, v_t_boxed_403_, v_h_401_, v_mathLax_402_);
lean_dec(v_mathLax_402_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_math_elim___redArg(lean_object* v_math_405_){
_start:
{
lean_inc(v_math_405_);
return v_math_405_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_math_elim___redArg___boxed(lean_object* v_math_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Lake_InitTemplate_math_elim___redArg(v_math_406_);
lean_dec(v_math_406_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_math_elim(lean_object* v_motive_408_, uint8_t v_t_409_, lean_object* v_h_410_, lean_object* v_math_411_){
_start:
{
lean_inc(v_math_411_);
return v_math_411_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_math_elim___boxed(lean_object* v_motive_412_, lean_object* v_t_413_, lean_object* v_h_414_, lean_object* v_math_415_){
_start:
{
uint8_t v_t_boxed_416_; lean_object* v_res_417_; 
v_t_boxed_416_ = lean_unbox(v_t_413_);
v_res_417_ = l_Lake_InitTemplate_math_elim(v_motive_412_, v_t_boxed_416_, v_h_414_, v_math_415_);
lean_dec(v_math_415_);
return v_res_417_;
}
}
static lean_object* _init_l_Lake_instReprInitTemplate_repr___closed__10(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = lean_unsigned_to_nat(2u);
v___x_434_ = lean_nat_to_int(v___x_433_);
return v___x_434_;
}
}
static lean_object* _init_l_Lake_instReprInitTemplate_repr___closed__11(void){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = lean_unsigned_to_nat(1u);
v___x_436_ = lean_nat_to_int(v___x_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprInitTemplate_repr(uint8_t v_x_437_, lean_object* v_prec_438_){
_start:
{
lean_object* v___y_440_; lean_object* v___y_447_; lean_object* v___y_454_; lean_object* v___y_461_; lean_object* v___y_468_; 
switch(v_x_437_)
{
case 0:
{
lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = lean_unsigned_to_nat(1024u);
v___x_475_ = lean_nat_dec_le(v___x_474_, v_prec_438_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; 
v___x_476_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__10, &l_Lake_instReprInitTemplate_repr___closed__10_once, _init_l_Lake_instReprInitTemplate_repr___closed__10);
v___y_440_ = v___x_476_;
goto v___jp_439_;
}
else
{
lean_object* v___x_477_; 
v___x_477_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__11, &l_Lake_instReprInitTemplate_repr___closed__11_once, _init_l_Lake_instReprInitTemplate_repr___closed__11);
v___y_440_ = v___x_477_;
goto v___jp_439_;
}
}
case 1:
{
lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_478_ = lean_unsigned_to_nat(1024u);
v___x_479_ = lean_nat_dec_le(v___x_478_, v_prec_438_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
v___x_480_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__10, &l_Lake_instReprInitTemplate_repr___closed__10_once, _init_l_Lake_instReprInitTemplate_repr___closed__10);
v___y_447_ = v___x_480_;
goto v___jp_446_;
}
else
{
lean_object* v___x_481_; 
v___x_481_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__11, &l_Lake_instReprInitTemplate_repr___closed__11_once, _init_l_Lake_instReprInitTemplate_repr___closed__11);
v___y_447_ = v___x_481_;
goto v___jp_446_;
}
}
case 2:
{
lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_482_ = lean_unsigned_to_nat(1024u);
v___x_483_ = lean_nat_dec_le(v___x_482_, v_prec_438_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; 
v___x_484_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__10, &l_Lake_instReprInitTemplate_repr___closed__10_once, _init_l_Lake_instReprInitTemplate_repr___closed__10);
v___y_454_ = v___x_484_;
goto v___jp_453_;
}
else
{
lean_object* v___x_485_; 
v___x_485_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__11, &l_Lake_instReprInitTemplate_repr___closed__11_once, _init_l_Lake_instReprInitTemplate_repr___closed__11);
v___y_454_ = v___x_485_;
goto v___jp_453_;
}
}
case 3:
{
lean_object* v___x_486_; uint8_t v___x_487_; 
v___x_486_ = lean_unsigned_to_nat(1024u);
v___x_487_ = lean_nat_dec_le(v___x_486_, v_prec_438_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; 
v___x_488_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__10, &l_Lake_instReprInitTemplate_repr___closed__10_once, _init_l_Lake_instReprInitTemplate_repr___closed__10);
v___y_461_ = v___x_488_;
goto v___jp_460_;
}
else
{
lean_object* v___x_489_; 
v___x_489_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__11, &l_Lake_instReprInitTemplate_repr___closed__11_once, _init_l_Lake_instReprInitTemplate_repr___closed__11);
v___y_461_ = v___x_489_;
goto v___jp_460_;
}
}
case 4:
{
lean_object* v___x_490_; uint8_t v___x_491_; 
v___x_490_ = lean_unsigned_to_nat(1024u);
v___x_491_ = lean_nat_dec_le(v___x_490_, v_prec_438_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; 
v___x_492_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__10, &l_Lake_instReprInitTemplate_repr___closed__10_once, _init_l_Lake_instReprInitTemplate_repr___closed__10);
v___y_468_ = v___x_492_;
goto v___jp_467_;
}
else
{
lean_object* v___x_493_; 
v___x_493_ = lean_obj_once(&l_Lake_instReprInitTemplate_repr___closed__11, &l_Lake_instReprInitTemplate_repr___closed__11_once, _init_l_Lake_instReprInitTemplate_repr___closed__11);
v___y_468_ = v___x_493_;
goto v___jp_467_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_439_:
{
lean_object* v___x_441_; lean_object* v___x_442_; uint8_t v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_441_ = ((lean_object*)(l_Lake_instReprInitTemplate_repr___closed__1));
lean_inc(v___y_440_);
v___x_442_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_442_, 0, v___y_440_);
lean_ctor_set(v___x_442_, 1, v___x_441_);
v___x_443_ = 0;
v___x_444_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_444_, 0, v___x_442_);
lean_ctor_set_uint8(v___x_444_, sizeof(void*)*1, v___x_443_);
v___x_445_ = l_Repr_addAppParen(v___x_444_, v_prec_438_);
return v___x_445_;
}
v___jp_446_:
{
lean_object* v___x_448_; lean_object* v___x_449_; uint8_t v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_448_ = ((lean_object*)(l_Lake_instReprInitTemplate_repr___closed__3));
lean_inc(v___y_447_);
v___x_449_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_449_, 0, v___y_447_);
lean_ctor_set(v___x_449_, 1, v___x_448_);
v___x_450_ = 0;
v___x_451_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_451_, 0, v___x_449_);
lean_ctor_set_uint8(v___x_451_, sizeof(void*)*1, v___x_450_);
v___x_452_ = l_Repr_addAppParen(v___x_451_, v_prec_438_);
return v___x_452_;
}
v___jp_453_:
{
lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_455_ = ((lean_object*)(l_Lake_instReprInitTemplate_repr___closed__5));
lean_inc(v___y_454_);
v___x_456_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_456_, 0, v___y_454_);
lean_ctor_set(v___x_456_, 1, v___x_455_);
v___x_457_ = 0;
v___x_458_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_458_, 0, v___x_456_);
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*1, v___x_457_);
v___x_459_ = l_Repr_addAppParen(v___x_458_, v_prec_438_);
return v___x_459_;
}
v___jp_460_:
{
lean_object* v___x_462_; lean_object* v___x_463_; uint8_t v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_462_ = ((lean_object*)(l_Lake_instReprInitTemplate_repr___closed__7));
lean_inc(v___y_461_);
v___x_463_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_463_, 0, v___y_461_);
lean_ctor_set(v___x_463_, 1, v___x_462_);
v___x_464_ = 0;
v___x_465_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_465_, 0, v___x_463_);
lean_ctor_set_uint8(v___x_465_, sizeof(void*)*1, v___x_464_);
v___x_466_ = l_Repr_addAppParen(v___x_465_, v_prec_438_);
return v___x_466_;
}
v___jp_467_:
{
lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_469_ = ((lean_object*)(l_Lake_instReprInitTemplate_repr___closed__9));
lean_inc(v___y_468_);
v___x_470_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_470_, 0, v___y_468_);
lean_ctor_set(v___x_470_, 1, v___x_469_);
v___x_471_ = 0;
v___x_472_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_472_, 0, v___x_470_);
lean_ctor_set_uint8(v___x_472_, sizeof(void*)*1, v___x_471_);
v___x_473_ = l_Repr_addAppParen(v___x_472_, v_prec_438_);
return v___x_473_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprInitTemplate_repr___boxed(lean_object* v_x_494_, lean_object* v_prec_495_){
_start:
{
uint8_t v_x_279__boxed_496_; lean_object* v_res_497_; 
v_x_279__boxed_496_ = lean_unbox(v_x_494_);
v_res_497_ = l_Lake_instReprInitTemplate_repr(v_x_279__boxed_496_, v_prec_495_);
lean_dec(v_prec_495_);
return v_res_497_;
}
}
LEAN_EXPORT uint8_t l_Lake_InitTemplate_ofNat(lean_object* v_n_500_){
_start:
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = lean_unsigned_to_nat(1u);
v___x_502_ = lean_nat_dec_le(v_n_500_, v___x_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_503_ = lean_unsigned_to_nat(2u);
v___x_504_ = lean_nat_dec_le(v_n_500_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = lean_unsigned_to_nat(3u);
v___x_506_ = lean_nat_dec_le(v_n_500_, v___x_505_);
if (v___x_506_ == 0)
{
uint8_t v___x_507_; 
v___x_507_ = 4;
return v___x_507_;
}
else
{
uint8_t v___x_508_; 
v___x_508_ = 3;
return v___x_508_;
}
}
else
{
uint8_t v___x_509_; 
v___x_509_ = 2;
return v___x_509_;
}
}
else
{
lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_510_ = lean_unsigned_to_nat(0u);
v___x_511_ = lean_nat_dec_le(v_n_500_, v___x_510_);
if (v___x_511_ == 0)
{
uint8_t v___x_512_; 
v___x_512_ = 1;
return v___x_512_;
}
else
{
uint8_t v___x_513_; 
v___x_513_ = 0;
return v___x_513_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ofNat___boxed(lean_object* v_n_514_){
_start:
{
uint8_t v_res_515_; lean_object* v_r_516_; 
v_res_515_ = l_Lake_InitTemplate_ofNat(v_n_514_);
lean_dec(v_n_514_);
v_r_516_ = lean_box(v_res_515_);
return v_r_516_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqInitTemplate(uint8_t v_x_517_, uint8_t v_y_518_){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; uint8_t v___x_523_; 
v___x_519_ = lean_box(v_x_517_);
v___x_520_ = lean_obj_tag_nat(v___x_519_);
lean_dec(v___x_519_);
v___x_521_ = lean_box(v_y_518_);
v___x_522_ = lean_obj_tag_nat(v___x_521_);
lean_dec(v___x_521_);
v___x_523_ = lean_nat_dec_eq(v___x_520_, v___x_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqInitTemplate___boxed(lean_object* v_x_524_, lean_object* v_y_525_){
_start:
{
uint8_t v_x_23__boxed_526_; uint8_t v_y_24__boxed_527_; uint8_t v_res_528_; lean_object* v_r_529_; 
v_x_23__boxed_526_ = lean_unbox(v_x_524_);
v_y_24__boxed_527_ = lean_unbox(v_y_525_);
v_res_528_ = l_Lake_instDecidableEqInitTemplate(v_x_23__boxed_526_, v_y_24__boxed_527_);
v_r_529_ = lean_box(v_res_528_);
return v_r_529_;
}
}
static uint8_t _init_l_Lake_instInhabitedInitTemplate(void){
_start:
{
uint8_t v___x_530_; 
v___x_530_ = 0;
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ofString_x3f(lean_object* v_x_551_){
_start:
{
lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_552_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__0));
v___x_553_ = lean_string_dec_eq(v_x_551_, v___x_552_);
if (v___x_553_ == 0)
{
lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_554_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__1));
v___x_555_ = lean_string_dec_eq(v_x_551_, v___x_554_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_556_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__2));
v___x_557_ = lean_string_dec_eq(v_x_551_, v___x_556_);
if (v___x_557_ == 0)
{
lean_object* v___x_558_; uint8_t v___x_559_; 
v___x_558_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__3));
v___x_559_ = lean_string_dec_eq(v_x_551_, v___x_558_);
if (v___x_559_ == 0)
{
lean_object* v___x_560_; uint8_t v___x_561_; 
v___x_560_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__4));
v___x_561_ = lean_string_dec_eq(v_x_551_, v___x_560_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; 
v___x_562_ = lean_box(0);
return v___x_562_;
}
else
{
lean_object* v___x_563_; 
v___x_563_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__5));
return v___x_563_;
}
}
else
{
lean_object* v___x_564_; 
v___x_564_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__6));
return v___x_564_;
}
}
else
{
lean_object* v___x_565_; 
v___x_565_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__7));
return v___x_565_;
}
}
else
{
lean_object* v___x_566_; 
v___x_566_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__8));
return v___x_566_;
}
}
else
{
lean_object* v___x_567_; 
v___x_567_ = ((lean_object*)(l_Lake_InitTemplate_ofString_x3f___closed__9));
return v___x_567_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_InitTemplate_ofString_x3f___boxed(lean_object* v_x_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Lake_InitTemplate_ofString_x3f(v_x_568_);
lean_dec_ref(v_x_568_);
return v_res_569_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__1(void){
_start:
{
uint32_t v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_571_ = l_Lean_idBeginEscape;
v___x_572_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0));
v___x_573_ = lean_string_push(v___x_572_, v___x_571_);
return v___x_573_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__2(void){
_start:
{
uint32_t v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_574_ = l_Lean_idEndEscape;
v___x_575_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0));
v___x_576_ = lean_string_push(v___x_575_, v___x_574_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_escapeIdent(lean_object* v_id_577_){
_start:
{
lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_578_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__1, &l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__1_once, _init_l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__1);
v___x_579_ = lean_string_append(v___x_578_, v_id_577_);
v___x_580_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__2, &l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__2_once, _init_l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__2);
v___x_581_ = lean_string_append(v___x_579_, v___x_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_escapeIdent___boxed(lean_object* v_id_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l___private_Lake_CLI_Init_0__Lake_escapeIdent(v_id_582_);
lean_dec_ref(v_id_582_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_CLI_Init_0__Lake_escapeName_x21_spec__0(lean_object* v_msg_584_){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_585_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0));
v___x_586_ = lean_panic_fn_borrowed(v___x_585_, v_msg_584_);
return v___x_586_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__3(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_590_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__2));
v___x_591_ = lean_unsigned_to_nat(23u);
v___x_592_ = lean_unsigned_to_nat(350u);
v___x_593_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__1));
v___x_594_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__0));
v___x_595_ = l_mkPanicMessageWithDecl(v___x_594_, v___x_593_, v___x_592_, v___x_591_, v___x_590_);
return v___x_595_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__5(void){
_start:
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_597_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__2));
v___x_598_ = lean_unsigned_to_nat(23u);
v___x_599_ = lean_unsigned_to_nat(353u);
v___x_600_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__1));
v___x_601_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__0));
v___x_602_ = l_mkPanicMessageWithDecl(v___x_601_, v___x_600_, v___x_599_, v___x_598_, v___x_597_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21(lean_object* v_x_603_){
_start:
{
switch(lean_obj_tag(v_x_603_))
{
case 0:
{
lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_604_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__3, &l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__3_once, _init_l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__3);
v___x_605_ = l_panic___at___00__private_Lake_CLI_Init_0__Lake_escapeName_x21_spec__0(v___x_604_);
return v___x_605_;
}
case 1:
{
lean_object* v_pre_606_; 
v_pre_606_ = lean_ctor_get(v_x_603_, 0);
if (lean_obj_tag(v_pre_606_) == 0)
{
lean_object* v_str_607_; lean_object* v___x_608_; 
v_str_607_ = lean_ctor_get(v_x_603_, 1);
v___x_608_ = l___private_Lake_CLI_Init_0__Lake_escapeIdent(v_str_607_);
return v___x_608_;
}
else
{
lean_object* v_str_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v_str_609_ = lean_ctor_get(v_x_603_, 1);
v___x_610_ = l___private_Lake_CLI_Init_0__Lake_escapeName_x21(v_pre_606_);
v___x_611_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__4));
v___x_612_ = lean_string_append(v___x_610_, v___x_611_);
v___x_613_ = l___private_Lake_CLI_Init_0__Lake_escapeIdent(v_str_609_);
v___x_614_ = lean_string_append(v___x_612_, v___x_613_);
lean_dec_ref(v___x_613_);
return v___x_614_;
}
}
default: 
{
lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_615_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__5, &l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__5_once, _init_l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__5);
v___x_616_ = l_panic___at___00__private_Lake_CLI_Init_0__Lake_escapeName_x21_spec__0(v___x_615_);
return v___x_616_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_escapeName_x21___boxed(lean_object* v_x_617_){
_start:
{
lean_object* v_res_618_; 
v_res_618_ = l___private_Lake_CLI_Init_0__Lake_escapeName_x21(v_x_617_);
lean_dec(v_x_617_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_dotlessName_spec__0(lean_object* v_s_619_, lean_object* v_p_620_){
_start:
{
lean_object* v___y_622_; lean_object* v___y_623_; uint32_t v___y_627_; lean_object* v___x_639_; uint8_t v_decide_640_; 
v___x_639_ = lean_string_utf8_byte_size(v_s_619_);
v_decide_640_ = lean_nat_dec_eq(v_p_620_, v___x_639_);
if (v_decide_640_ == 0)
{
uint32_t v___x_641_; uint32_t v___x_642_; uint8_t v___x_643_; 
v___x_641_ = lean_string_utf8_get_fast(v_s_619_, v_p_620_);
v___x_642_ = 46;
v___x_643_ = lean_uint32_dec_eq(v___x_641_, v___x_642_);
if (v___x_643_ == 0)
{
v___y_627_ = v___x_641_;
goto v___jp_626_;
}
else
{
uint32_t v___x_644_; 
v___x_644_ = 45;
v___y_627_ = v___x_644_;
goto v___jp_626_;
}
}
else
{
lean_dec(v_p_620_);
return v_s_619_;
}
v___jp_621_:
{
lean_object* v___x_624_; 
v___x_624_ = lean_nat_add(v_p_620_, v___y_623_);
lean_dec(v_p_620_);
v_s_619_ = v___y_622_;
v_p_620_ = v___x_624_;
goto _start;
}
v___jp_626_:
{
lean_object* v___x_628_; uint32_t v___x_629_; uint8_t v___x_630_; 
lean_inc(v_p_620_);
v___x_628_ = lean_string_utf8_set(v_s_619_, v_p_620_, v___y_627_);
v___x_629_ = 127;
v___x_630_ = lean_uint32_dec_le(v___y_627_, v___x_629_);
if (v___x_630_ == 0)
{
uint32_t v___x_631_; uint8_t v___x_632_; 
v___x_631_ = 2047;
v___x_632_ = lean_uint32_dec_le(v___y_627_, v___x_631_);
if (v___x_632_ == 0)
{
uint32_t v___x_633_; uint8_t v___x_634_; 
v___x_633_ = 65535;
v___x_634_ = lean_uint32_dec_le(v___y_627_, v___x_633_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; 
v___x_635_ = lean_unsigned_to_nat(4u);
v___y_622_ = v___x_628_;
v___y_623_ = v___x_635_;
goto v___jp_621_;
}
else
{
lean_object* v___x_636_; 
v___x_636_ = lean_unsigned_to_nat(3u);
v___y_622_ = v___x_628_;
v___y_623_ = v___x_636_;
goto v___jp_621_;
}
}
else
{
lean_object* v___x_637_; 
v___x_637_ = lean_unsigned_to_nat(2u);
v___y_622_ = v___x_628_;
v___y_623_ = v___x_637_;
goto v___jp_621_;
}
}
else
{
lean_object* v___x_638_; 
v___x_638_ = lean_unsigned_to_nat(1u);
v___y_622_ = v___x_628_;
v___y_623_ = v___x_638_;
goto v___jp_621_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_dotlessName(lean_object* v_name_645_){
_start:
{
uint8_t v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_646_ = 0;
v___x_647_ = l_Lean_Name_toString(v_name_645_, v___x_646_);
v___x_648_ = lean_unsigned_to_nat(0u);
v___x_649_ = l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_dotlessName_spec__0(v___x_647_, v___x_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents_spec__0(lean_object* v_s_650_, lean_object* v_p_651_){
_start:
{
lean_object* v___y_653_; lean_object* v___y_654_; uint32_t v___y_658_; lean_object* v___x_670_; uint8_t v_decide_671_; 
v___x_670_ = lean_string_utf8_byte_size(v_s_650_);
v_decide_671_ = lean_nat_dec_eq(v_p_651_, v___x_670_);
if (v_decide_671_ == 0)
{
uint32_t v___x_672_; uint32_t v___x_673_; uint8_t v___x_674_; 
v___x_672_ = lean_string_utf8_get_fast(v_s_650_, v_p_651_);
v___x_673_ = 65;
v___x_674_ = lean_uint32_dec_le(v___x_673_, v___x_672_);
if (v___x_674_ == 0)
{
v___y_658_ = v___x_672_;
goto v___jp_657_;
}
else
{
uint32_t v___x_675_; uint8_t v___x_676_; 
v___x_675_ = 90;
v___x_676_ = lean_uint32_dec_le(v___x_672_, v___x_675_);
if (v___x_676_ == 0)
{
v___y_658_ = v___x_672_;
goto v___jp_657_;
}
else
{
uint32_t v___x_677_; uint32_t v___x_678_; 
v___x_677_ = 32;
v___x_678_ = lean_uint32_add(v___x_672_, v___x_677_);
v___y_658_ = v___x_678_;
goto v___jp_657_;
}
}
}
else
{
lean_dec(v_p_651_);
return v_s_650_;
}
v___jp_652_:
{
lean_object* v___x_655_; 
v___x_655_ = lean_nat_add(v_p_651_, v___y_654_);
lean_dec(v_p_651_);
v_s_650_ = v___y_653_;
v_p_651_ = v___x_655_;
goto _start;
}
v___jp_657_:
{
lean_object* v___x_659_; uint32_t v___x_660_; uint8_t v___x_661_; 
lean_inc(v_p_651_);
v___x_659_ = lean_string_utf8_set(v_s_650_, v_p_651_, v___y_658_);
v___x_660_ = 127;
v___x_661_ = lean_uint32_dec_le(v___y_658_, v___x_660_);
if (v___x_661_ == 0)
{
uint32_t v___x_662_; uint8_t v___x_663_; 
v___x_662_ = 2047;
v___x_663_ = lean_uint32_dec_le(v___y_658_, v___x_662_);
if (v___x_663_ == 0)
{
uint32_t v___x_664_; uint8_t v___x_665_; 
v___x_664_ = 65535;
v___x_665_ = lean_uint32_dec_le(v___y_658_, v___x_664_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; 
v___x_666_ = lean_unsigned_to_nat(4u);
v___y_653_ = v___x_659_;
v___y_654_ = v___x_666_;
goto v___jp_652_;
}
else
{
lean_object* v___x_667_; 
v___x_667_ = lean_unsigned_to_nat(3u);
v___y_653_ = v___x_659_;
v___y_654_ = v___x_667_;
goto v___jp_652_;
}
}
else
{
lean_object* v___x_668_; 
v___x_668_ = lean_unsigned_to_nat(2u);
v___y_653_ = v___x_659_;
v___y_654_ = v___x_668_;
goto v___jp_652_;
}
}
else
{
lean_object* v___x_669_; 
v___x_669_ = lean_unsigned_to_nat(1u);
v___y_653_ = v___x_659_;
v___y_654_ = v___x_669_;
goto v___jp_652_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents(uint8_t v_tmp_681_, uint8_t v_lang_682_, lean_object* v_pkgName_683_, lean_object* v_root_684_, lean_object* v_leanVer_x3f_685_){
_start:
{
lean_object* v_pkgNameStr_686_; lean_object* v___y_688_; 
v_pkgNameStr_686_ = l___private_Lake_CLI_Init_0__Lake_dotlessName(v_pkgName_683_);
if (!lean_is_scalar(v_leanVer_x3f_685_))
{
lean_object* v_val_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_val_720_ = lean_ctor_get(v_leanVer_x3f_685_, 0);
v___x_721_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__1));
v___x_722_ = l_Lake_StdVer_toString(v_val_720_);
v___x_723_ = lean_string_append(v___x_721_, v___x_722_);
lean_dec_ref(v___x_722_);
v___y_688_ = v___x_723_;
goto v___jp_687_;
}
else
{
lean_object* v___x_719_; 
v___x_719_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__0));
v___y_688_ = v___x_719_;
goto v___jp_687_;
}
v___jp_687_:
{
switch(v_tmp_681_)
{
case 0:
{
lean_dec_ref(v___y_688_);
if (v_lang_682_ == 0)
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_689_ = l___private_Lake_CLI_Init_0__Lake_escapeName_x21(v_root_684_);
lean_dec(v_root_684_);
v___x_690_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_pkgNameStr_686_);
v___x_691_ = l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents_spec__0(v_pkgNameStr_686_, v___x_690_);
v___x_692_ = l___private_Lake_CLI_Init_0__Lake_stdLeanConfigFileContents(v_pkgNameStr_686_, v___x_689_, v___x_691_);
lean_dec_ref(v___x_689_);
return v___x_692_;
}
else
{
uint8_t v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_693_ = 1;
v___x_694_ = l_Lean_Name_toString(v_root_684_, v___x_693_);
v___x_695_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_pkgNameStr_686_);
v___x_696_ = l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents_spec__0(v_pkgNameStr_686_, v___x_695_);
v___x_697_ = l___private_Lake_CLI_Init_0__Lake_stdTomlConfigFileContents(v_pkgNameStr_686_, v___x_694_, v___x_696_);
return v___x_697_;
}
}
case 1:
{
lean_dec_ref(v___y_688_);
lean_dec(v_root_684_);
if (v_lang_682_ == 0)
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_698_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_pkgNameStr_686_);
v___x_699_ = l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents_spec__0(v_pkgNameStr_686_, v___x_698_);
v___x_700_ = l___private_Lake_CLI_Init_0__Lake_exeLeanConfigFileContents(v_pkgNameStr_686_, v___x_699_);
return v___x_700_;
}
else
{
lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_701_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_pkgNameStr_686_);
v___x_702_ = l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents_spec__0(v_pkgNameStr_686_, v___x_701_);
v___x_703_ = l___private_Lake_CLI_Init_0__Lake_exeTomlConfigFileContents(v_pkgNameStr_686_, v___x_702_);
return v___x_703_;
}
}
case 2:
{
lean_dec_ref(v___y_688_);
if (v_lang_682_ == 0)
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = l___private_Lake_CLI_Init_0__Lake_escapeName_x21(v_root_684_);
lean_dec(v_root_684_);
v___x_705_ = l___private_Lake_CLI_Init_0__Lake_libLeanConfigFileContents(v_pkgNameStr_686_, v___x_704_);
lean_dec_ref(v___x_704_);
return v___x_705_;
}
else
{
uint8_t v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_706_ = 1;
v___x_707_ = l_Lean_Name_toString(v_root_684_, v___x_706_);
v___x_708_ = l___private_Lake_CLI_Init_0__Lake_libTomlConfigFileContents(v_pkgNameStr_686_, v___x_707_);
return v___x_708_;
}
}
case 3:
{
if (v_lang_682_ == 0)
{
lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_709_ = l___private_Lake_CLI_Init_0__Lake_escapeName_x21(v_root_684_);
lean_dec(v_root_684_);
v___x_710_ = l___private_Lake_CLI_Init_0__Lake_mathLaxLeanConfigFileContents(v_pkgNameStr_686_, v___x_709_, v___y_688_);
lean_dec_ref(v___x_709_);
return v___x_710_;
}
else
{
uint8_t v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_711_ = 1;
v___x_712_ = l_Lean_Name_toString(v_root_684_, v___x_711_);
v___x_713_ = l___private_Lake_CLI_Init_0__Lake_mathLaxTomlConfigFileContents(v_pkgNameStr_686_, v___x_712_, v___y_688_);
return v___x_713_;
}
}
case 4:
{
if (v_lang_682_ == 0)
{
lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_714_ = l___private_Lake_CLI_Init_0__Lake_escapeName_x21(v_root_684_);
lean_dec(v_root_684_);
v___x_715_ = l___private_Lake_CLI_Init_0__Lake_mathLeanConfigFileContents(v_pkgNameStr_686_, v___x_714_, v___y_688_);
lean_dec_ref(v___x_714_);
return v___x_715_;
}
else
{
uint8_t v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_716_ = 1;
v___x_717_ = l_Lean_Name_toString(v_root_684_, v___x_716_);
v___x_718_ = l___private_Lake_CLI_Init_0__Lake_mathTomlConfigFileContents(v_pkgNameStr_686_, v___x_717_, v___y_688_);
return v___x_718_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___boxed(lean_object* v_tmp_724_, lean_object* v_lang_725_, lean_object* v_pkgName_726_, lean_object* v_root_727_, lean_object* v_leanVer_x3f_728_){
_start:
{
uint8_t v_tmp_boxed_729_; uint8_t v_lang_boxed_730_; lean_object* v_res_731_; 
v_tmp_boxed_729_ = lean_unbox(v_tmp_724_);
v_lang_boxed_730_ = lean_unbox(v_lang_725_);
v_res_731_ = l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents(v_tmp_boxed_729_, v_lang_boxed_730_, v_pkgName_726_, v_root_727_, v_leanVer_x3f_728_);
lean_dec(v_leanVer_x3f_728_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow(lean_object* v_dir_757_, uint8_t v_tmp_758_, lean_object* v_a_759_){
_start:
{
uint8_t v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___y_768_; uint8_t v___y_769_; 
v___x_761_ = 0;
v___x_762_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__1));
v___x_763_ = lean_array_push(v_a_759_, v___x_762_);
v___x_764_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__2));
v___x_765_ = l_Lake_joinRelative(v_dir_757_, v___x_764_);
v___x_766_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__3));
v___x_767_ = l_Lake_joinRelative(v___x_765_, v___x_766_);
lean_inc_ref(v___x_767_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v___x_767_);
v___y_768_ = _res.v0;
v___y_769_ = _res.v1;
}
if (v___y_769_ == 0)
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___y_773_; uint8_t v___x_830_; 
lean_dec(v___y_768_);
v___x_770_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__4));
lean_inc_ref(v___x_767_);
v___x_771_ = l_Lake_joinRelative(v___x_767_, v___x_770_);
v___x_830_ = l_System_FilePath_pathExists(v___x_771_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; uint8_t v___x_834_; 
v___x_831_ = lean_box(v_tmp_758_);
v___x_832_ = lean_obj_tag_nat(v___x_831_);
lean_dec(v___x_831_);
v___x_833_ = lean_unsigned_to_nat(4u);
v___x_834_ = lean_nat_dec_eq(v___x_832_, v___x_833_);
if (v___x_834_ == 0)
{
lean_object* v___x_835_; lean_object* v___y_836_; uint8_t v___y_837_; 
v___x_835_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_leanActionWorkflowContents___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_771_, v___x_835_);
v___y_836_ = _res.v0;
v___y_837_ = _res.v1;
}
if (v___y_837_ == 0)
{
lean_dec(v___y_836_);
v___y_773_ = v___x_763_;
goto v___jp_772_;
}
else
{
lean_object* v___x_838_; uint8_t v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_767_);
v___x_838_ = lean_io_error_to_string(v___y_836_);
v___x_839_ = 3;
v___x_840_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_840_, 0, v___x_838_);
lean_ctor_set_uint8(v___x_840_, sizeof(void*)*1, v___x_839_);
v___x_841_ = lean_array_get_size(v___x_763_);
v___x_842_ = lean_array_push(v___x_763_, v___x_840_);
v___x_843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_841_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
return v___x_843_;
}
}
else
{
lean_object* v___x_844_; lean_object* v___y_845_; uint8_t v___y_846_; 
v___x_844_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathBuildActionWorkflowContents___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_771_, v___x_844_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
if (v___y_846_ == 0)
{
lean_dec(v___y_845_);
v___y_773_ = v___x_763_;
goto v___jp_772_;
}
else
{
lean_object* v___x_847_; uint8_t v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_767_);
v___x_847_ = lean_io_error_to_string(v___y_845_);
v___x_848_ = 3;
v___x_849_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_849_, 0, v___x_847_);
lean_ctor_set_uint8(v___x_849_, sizeof(void*)*1, v___x_848_);
v___x_850_ = lean_array_get_size(v___x_763_);
v___x_851_ = lean_array_push(v___x_763_, v___x_849_);
v___x_852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_850_);
lean_ctor_set(v___x_852_, 1, v___x_851_);
return v___x_852_;
}
}
}
else
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_767_);
v___x_853_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__16));
v___x_854_ = lean_array_push(v___x_763_, v___x_853_);
v___x_855_ = lean_box(0);
v___x_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_856_, 0, v___x_855_);
lean_ctor_set(v___x_856_, 1, v___x_854_);
return v___x_856_;
}
v___jp_772_:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; uint8_t v___x_783_; 
v___x_774_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__5));
v___x_775_ = lean_string_append(v___x_774_, v___x_771_);
lean_dec_ref(v___x_771_);
v___x_776_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__6));
v___x_777_ = lean_string_append(v___x_775_, v___x_776_);
v___x_778_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_778_, 0, v___x_777_);
lean_ctor_set_uint8(v___x_778_, sizeof(void*)*1, v___x_761_);
v___x_779_ = lean_array_push(v___y_773_, v___x_778_);
v___x_780_ = lean_box(v_tmp_758_);
v___x_781_ = lean_obj_tag_nat(v___x_780_);
lean_dec(v___x_780_);
v___x_782_ = lean_unsigned_to_nat(4u);
v___x_783_ = lean_nat_dec_eq(v___x_781_, v___x_782_);
if (v___x_783_ == 0)
{
lean_object* v___x_784_; lean_object* v___x_785_; 
lean_dec_ref(v___x_767_);
v___x_784_ = lean_box(0);
v___x_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_785_, 0, v___x_784_);
lean_ctor_set(v___x_785_, 1, v___x_779_);
return v___x_785_;
}
else
{
lean_object* v___x_786_; lean_object* v___x_787_; uint8_t v___x_788_; 
v___x_786_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__7));
lean_inc_ref(v___x_767_);
v___x_787_ = l_Lake_joinRelative(v___x_767_, v___x_786_);
v___x_788_ = l_System_FilePath_pathExists(v___x_787_);
if (v___x_788_ == 0)
{
lean_object* v___x_789_; lean_object* v___y_790_; uint8_t v___y_791_; 
v___x_789_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_mathUpdateActionWorkflowContents___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_787_, v___x_789_);
v___y_790_ = _res.v0;
v___y_791_ = _res.v1;
}
if (v___y_791_ == 0)
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; uint8_t v___x_799_; 
lean_dec(v___y_790_);
v___x_792_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__8));
v___x_793_ = lean_string_append(v___x_792_, v___x_787_);
lean_dec_ref(v___x_787_);
v___x_794_ = lean_string_append(v___x_793_, v___x_776_);
v___x_795_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_795_, 0, v___x_794_);
lean_ctor_set_uint8(v___x_795_, sizeof(void*)*1, v___x_761_);
v___x_796_ = lean_array_push(v___x_779_, v___x_795_);
v___x_797_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__9));
v___x_798_ = l_Lake_joinRelative(v___x_767_, v___x_797_);
v___x_799_ = l_System_FilePath_pathExists(v___x_798_);
if (v___x_799_ == 0)
{
lean_object* v___x_800_; lean_object* v___y_801_; uint8_t v___y_802_; 
v___x_800_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createReleaseActionWorkflowContents___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_798_, v___x_800_);
v___y_801_ = _res.v0;
v___y_802_ = _res.v1;
}
if (v___y_802_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
lean_dec(v___y_801_);
v___x_803_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__10));
v___x_804_ = lean_string_append(v___x_803_, v___x_798_);
lean_dec_ref(v___x_798_);
v___x_805_ = lean_string_append(v___x_804_, v___x_776_);
v___x_806_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_806_, 0, v___x_805_);
lean_ctor_set_uint8(v___x_806_, sizeof(void*)*1, v___x_761_);
v___x_807_ = lean_box(0);
v___x_808_ = lean_array_push(v___x_796_, v___x_806_);
v___x_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_807_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
return v___x_809_;
}
else
{
lean_object* v___x_810_; uint8_t v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
lean_dec_ref(v___x_798_);
v___x_810_ = lean_io_error_to_string(v___y_801_);
v___x_811_ = 3;
v___x_812_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_812_, 0, v___x_810_);
lean_ctor_set_uint8(v___x_812_, sizeof(void*)*1, v___x_811_);
v___x_813_ = lean_array_get_size(v___x_796_);
v___x_814_ = lean_array_push(v___x_796_, v___x_812_);
v___x_815_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_815_, 0, v___x_813_);
lean_ctor_set(v___x_815_, 1, v___x_814_);
return v___x_815_;
}
}
else
{
lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; 
lean_dec_ref(v___x_798_);
v___x_816_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__12));
v___x_817_ = lean_array_push(v___x_796_, v___x_816_);
v___x_818_ = lean_box(0);
v___x_819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
lean_ctor_set(v___x_819_, 1, v___x_817_);
return v___x_819_;
}
}
else
{
lean_object* v___x_820_; uint8_t v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
lean_dec_ref(v___x_787_);
lean_dec_ref(v___x_767_);
v___x_820_ = lean_io_error_to_string(v___y_790_);
v___x_821_ = 3;
v___x_822_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_822_, 0, v___x_820_);
lean_ctor_set_uint8(v___x_822_, sizeof(void*)*1, v___x_821_);
v___x_823_ = lean_array_get_size(v___x_779_);
v___x_824_ = lean_array_push(v___x_779_, v___x_822_);
v___x_825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_823_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
return v___x_825_;
}
}
else
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
lean_dec_ref(v___x_787_);
lean_dec_ref(v___x_767_);
v___x_826_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__14));
v___x_827_ = lean_array_push(v___x_779_, v___x_826_);
v___x_828_ = lean_box(0);
v___x_829_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
lean_ctor_set(v___x_829_, 1, v___x_827_);
return v___x_829_;
}
}
}
}
else
{
lean_object* v___x_857_; uint8_t v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
lean_dec_ref(v___x_767_);
v___x_857_ = lean_io_error_to_string(v___y_768_);
v___x_858_ = 3;
v___x_859_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_859_, 0, v___x_857_);
lean_ctor_set_uint8(v___x_859_, sizeof(void*)*1, v___x_858_);
v___x_860_ = lean_array_get_size(v___x_763_);
v___x_861_ = lean_array_push(v___x_763_, v___x_859_);
v___x_862_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_862_, 0, v___x_860_);
lean_ctor_set(v___x_862_, 1, v___x_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___boxed(lean_object* v_dir_863_, lean_object* v_tmp_864_, lean_object* v_a_865_, lean_object* v_a_866_){
_start:
{
uint8_t v_tmp_boxed_867_; lean_object* v_res_868_; 
v_tmp_boxed_867_ = lean_unbox(v_tmp_864_);
v_res_868_ = l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow(v_dir_863_, v_tmp_boxed_867_, v_a_865_);
return v_res_868_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(lean_object* v_as_869_, size_t v_i_870_, size_t v_stop_871_, lean_object* v_b_872_, lean_object* v___y_873_){
_start:
{
uint8_t v___x_875_; 
v___x_875_ = lean_usize_dec_eq(v_i_870_, v_stop_871_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; lean_object* v___x_877_; size_t v___x_878_; size_t v___x_879_; 
v___x_876_ = lean_array_uget_borrowed(v_as_869_, v_i_870_);
lean_inc_ref(v___y_873_);
lean_inc(v___x_876_);
v___x_877_ = lean_apply_2(v___y_873_, v___x_876_, lean_box(0));
v___x_878_ = ((size_t)1ULL);
v___x_879_ = lean_usize_add(v_i_870_, v___x_878_);
v_i_870_ = v___x_879_;
v_b_872_ = v___x_877_;
goto _start;
}
else
{
uint8_t v_tag_882_; 
v_tag_882_ = 0;
struct lean_results_1 _res = {v_b_872_, v_tag_882_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0___boxed(lean_object* v_as_883_, lean_object* v_i_884_, lean_object* v_stop_885_, lean_object* v_b_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
size_t v_i_boxed_889_; size_t v_stop_boxed_890_; lean_object* v_res_891_; 
v_i_boxed_889_ = lean_unbox_usize(v_i_884_);
lean_dec(v_i_884_);
v_stop_boxed_890_ = lean_unbox_usize(v_stop_885_);
lean_dec(v_stop_885_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_as_883_, v_i_boxed_889_, v_stop_boxed_890_, v_b_886_, v___y_887_);
v_res_891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_891_, 0, _res.v0);
}
lean_dec_ref(v___y_887_);
lean_dec_ref(v_as_883_);
return v_res_891_;
}
}
static lean_object* _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7(void){
_start:
{
lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_905_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_906_ = lean_array_get_size(v___x_905_);
return v___x_906_;
}
}
static uint8_t _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8(void){
_start:
{
lean_object* v___x_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
v___x_907_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7);
v___x_908_ = lean_unsigned_to_nat(0u);
v___x_909_ = lean_nat_dec_lt(v___x_908_, v___x_907_);
return v___x_909_;
}
}
static size_t _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9(void){
_start:
{
lean_object* v___x_910_; size_t v___x_911_; 
v___x_910_ = lean_obj_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__7);
v___x_911_ = lean_usize_of_nat(v___x_910_);
return v___x_911_;
}
}
static uint8_t _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12(void){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; uint8_t v___x_918_; 
v___x_916_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents___closed__0));
v___x_917_ = l_Lake_Git_upstreamBranch;
v___x_918_ = lean_string_dec_eq(v___x_917_, v___x_916_);
return v___x_918_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Init_0__Lake_initPkg(lean_object* v_dir_926_, lean_object* v_name_927_, uint8_t v_tmp_928_, uint8_t v_lang_929_, lean_object* v_env_930_, uint8_t v_offline_931_, lean_object* v_a_932_){
_start:
{
lean_object* v___x_934_; lean_object* v___y_936_; lean_object* v___y_955_; lean_object* v___y_956_; lean_object* v___y_960_; lean_object* v___y_961_; lean_object* v___y_965_; lean_object* v___y_966_; uint8_t v_a_967_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v___y_974_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; uint8_t v_a_1060_; lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; uint8_t v_a_1114_; lean_object* v___y_1124_; lean_object* v___y_1125_; lean_object* v___y_1126_; lean_object* v___y_1127_; lean_object* v___y_1139_; lean_object* v___y_1140_; lean_object* v___y_1141_; lean_object* v___y_1142_; lean_object* v___y_1143_; lean_object* v___y_1144_; uint8_t v_a_1145_; lean_object* v___y_1169_; lean_object* v___y_1170_; lean_object* v___y_1171_; lean_object* v___y_1172_; lean_object* v___y_1173_; lean_object* v___y_1185_; lean_object* v___y_1186_; lean_object* v___y_1187_; lean_object* v___y_1188_; lean_object* v___y_1189_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; uint8_t v_a_1229_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v_configFile_1249_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v_fst_1279_; lean_object* v_snd_1280_; lean_object* v___y_1290_; lean_object* v___y_1291_; uint8_t v_a_1292_; lean_object* v___y_1296_; uint8_t v_a_1297_; uint8_t v_a_1324_; lean_object* v___x_1351_; uint8_t v___x_1352_; uint8_t v___x_1353_; 
v___x_934_ = l_Lake_defaultConfigFile;
v___x_1247_ = l_Lake_ConfigLang_fileExtension(v_lang_929_);
v___x_1248_ = l_System_FilePath_addExtension(v___x_934_, v___x_1247_);
lean_dec_ref(v___x_1247_);
lean_inc_ref(v_dir_926_);
v_configFile_1249_ = l_Lake_joinRelative(v_dir_926_, v___x_1248_);
v___x_1351_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1352_ = l_System_FilePath_pathExists(v_configFile_1249_);
v___x_1353_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1353_ == 0)
{
v_a_1324_ = v___x_1352_;
goto v___jp_1323_;
}
else
{
lean_object* v___x_1354_; size_t v___x_1355_; size_t v___x_1356_; lean_object* v___y_1357_; uint8_t v___y_1358_; 
v___x_1354_ = lean_box(0);
v___x_1355_ = ((size_t)0ULL);
v___x_1356_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1351_, v___x_1355_, v___x_1356_, v___x_1354_, v_a_932_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
if (v___y_1358_ == 0)
{
lean_dec(v___y_1357_);
v_a_1324_ = v___x_1352_;
goto v___jp_1323_;
}
else
{
lean_dec_ref(v_configFile_1249_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1357_, v___y_1358_};
return _res;
}
}
v___jp_935_:
{
if (v_offline_931_ == 0)
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_937_ = lean_box(0);
v___x_938_ = lean_unsigned_to_nat(0u);
v___x_939_ = lean_box(0);
v___x_940_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__4));
lean_inc_ref(v_dir_926_);
v___x_941_ = l_Lake_joinRelative(v_dir_926_, v___x_940_);
lean_inc_ref(v___x_941_);
v___x_942_ = l_Lake_joinRelative(v___x_941_, v___x_934_);
v___x_943_ = l_Lake_defaultManifestFile;
v___x_944_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__0));
v___x_945_ = lean_box(1);
v___x_946_ = l_Lean_Options_empty;
v___x_947_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0));
v___x_948_ = lean_alloc_ctor(0, 16, 3);
lean_ctor_set(v___x_948_, 0, v_env_930_);
lean_ctor_set(v___x_948_, 1, v___x_937_);
lean_ctor_set(v___x_948_, 2, v_dir_926_);
lean_ctor_set(v___x_948_, 3, v___x_938_);
lean_ctor_set(v___x_948_, 4, v___x_939_);
lean_ctor_set(v___x_948_, 5, v___x_940_);
lean_ctor_set(v___x_948_, 6, v___x_941_);
lean_ctor_set(v___x_948_, 7, v___x_934_);
lean_ctor_set(v___x_948_, 8, v___x_942_);
lean_ctor_set(v___x_948_, 9, v___x_937_);
lean_ctor_set(v___x_948_, 10, v___x_943_);
lean_ctor_set(v___x_948_, 11, v___x_944_);
lean_ctor_set(v___x_948_, 12, v___x_945_);
lean_ctor_set(v___x_948_, 13, v___x_946_);
lean_ctor_set(v___x_948_, 14, v___x_947_);
lean_ctor_set(v___x_948_, 15, v___x_947_);
lean_ctor_set_uint8(v___x_948_, sizeof(void*)*16, v_offline_931_);
lean_ctor_set_uint8(v___x_948_, sizeof(void*)*16 + 1, v_offline_931_);
lean_ctor_set_uint8(v___x_948_, sizeof(void*)*16 + 2, v_offline_931_);
v___x_949_ = l_Lean_NameSet_empty;
return l_Lake_updateManifest(v___x_948_, v___x_949_, v___y_936_);
}
else
{
lean_object* v___x_952_; uint8_t v_tag_953_; 
lean_dec_ref(v_env_930_);
lean_dec_ref(v_dir_926_);
v___x_952_ = lean_box(0);
v_tag_953_ = 0;
struct lean_results_1 _res = {v___x_952_, v_tag_953_};
return _res;
}
}
v___jp_954_:
{
if (!lean_is_scalar(v___y_955_))
{
lean_dec_ref_known(v___y_955_, 1);
v___y_936_ = v___y_956_;
goto v___jp_935_;
}
else
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__2));
lean_inc_ref(v___y_956_);
v___x_958_ = lean_apply_2(v___y_956_, v___x_957_, lean_box(0));
v___y_936_ = v___y_956_;
goto v___jp_935_;
}
}
v___jp_959_:
{
switch(v_tmp_928_)
{
case 3:
{
v___y_955_ = v___y_960_;
v___y_956_ = v___y_961_;
goto v___jp_954_;
}
case 4:
{
v___y_955_ = v___y_960_;
v___y_956_ = v___y_961_;
goto v___jp_954_;
}
default: 
{
lean_object* v___x_962_; uint8_t v_tag_963_; 
lean_dec(v___y_960_);
lean_dec_ref(v_env_930_);
lean_dec_ref(v_dir_926_);
v___x_962_ = lean_box(0);
v_tag_963_ = 0;
struct lean_results_1 _res = {v___x_962_, v_tag_963_};
return _res;
}
}
}
v___jp_964_:
{
if (v_a_967_ == 0)
{
lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_968_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__4));
lean_inc_ref(v___y_966_);
v___x_969_ = lean_apply_2(v___y_966_, v___x_968_, lean_box(0));
v___y_960_ = v___y_965_;
v___y_961_ = v___y_966_;
goto v___jp_959_;
}
else
{
v___y_960_ = v___y_965_;
v___y_961_ = v___y_966_;
goto v___jp_959_;
}
}
v___jp_970_:
{
lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v___x_977_; lean_object* v___x_978_; 
v___x_975_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__5));
lean_inc_ref(v_dir_926_);
v___x_976_ = l_Lake_joinRelative(v_dir_926_, v___x_975_);
v___x_977_ = 4;
v___x_978_ = lean_io_prim_handle_mk(v___x_976_, v___x_977_);
lean_dec_ref(v___x_976_);
if (lean_ptr_tag(v___x_978_) == 0)
{
lean_object* v_a_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
v_a_979_ = lean_ctor_get(v___x_978_, 0);
lean_inc(v_a_979_);
lean_dec_ref_known(v___x_978_, 1);
v___x_980_ = l___private_Lake_CLI_Init_0__Lake_gitignoreContents;
v___x_981_ = lean_io_prim_handle_put_str(v_a_979_, v___x_980_);
lean_dec(v_a_979_);
if (lean_ptr_tag(v___x_981_) == 0)
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; uint8_t v___x_986_; 
lean_dec_ref_known(v___x_981_, 1);
v___x_982_ = l_Lake_toolchainFileName;
lean_inc_ref(v_dir_926_);
v___x_983_ = l_Lake_joinRelative(v_dir_926_, v___x_982_);
v___x_984_ = lean_string_utf8_byte_size(v___y_973_);
v___x_985_ = lean_unsigned_to_nat(0u);
v___x_986_ = lean_nat_dec_eq(v___x_984_, v___x_985_);
if (v___x_986_ == 0)
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___y_989_; uint8_t v___y_990_; 
lean_dec_ref(v___y_971_);
v___x_987_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2));
v___x_988_ = lean_string_append(v___y_973_, v___x_987_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_983_, v___x_988_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
lean_dec_ref(v___x_988_);
lean_dec_ref(v___x_983_);
if (v___y_990_ == 0)
{
lean_dec(v___y_989_);
v___y_960_ = v___y_972_;
v___y_961_ = v___y_974_;
goto v___jp_959_;
}
else
{
lean_object* v___x_991_; uint8_t v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; uint8_t v_tag_996_; 
lean_dec(v___y_972_);
lean_dec_ref(v_env_930_);
lean_dec_ref(v_dir_926_);
v___x_991_ = lean_io_error_to_string(v___y_989_);
v___x_992_ = 3;
v___x_993_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_993_, 0, v___x_991_);
lean_ctor_set_uint8(v___x_993_, sizeof(void*)*1, v___x_992_);
lean_inc_ref(v___y_974_);
v___x_994_ = lean_apply_2(v___y_974_, v___x_993_, lean_box(0));
v___x_995_ = lean_box(0);
v_tag_996_ = 1;
struct lean_results_1 _res = {v___x_995_, v_tag_996_};
return _res;
}
}
else
{
lean_object* v_githash_997_; lean_object* v___x_998_; uint8_t v___x_999_; 
lean_dec_ref(v___y_973_);
v_githash_997_ = lean_ctor_get(v___y_971_, 1);
lean_inc_ref(v_githash_997_);
lean_dec_ref(v___y_971_);
v___x_998_ = lean_string_utf8_byte_size(v_githash_997_);
lean_dec_ref(v_githash_997_);
v___x_999_ = lean_nat_dec_eq(v___x_998_, v___x_985_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; uint8_t v___x_1001_; uint8_t v___x_1002_; 
v___x_1000_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1001_ = l_System_FilePath_pathExists(v___x_983_);
lean_dec_ref(v___x_983_);
v___x_1002_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1002_ == 0)
{
v___y_965_ = v___y_972_;
v___y_966_ = v___y_974_;
v_a_967_ = v___x_1001_;
goto v___jp_964_;
}
else
{
lean_object* v___x_1003_; size_t v___x_1004_; size_t v___x_1005_; lean_object* v___y_1006_; uint8_t v___y_1007_; 
v___x_1003_ = lean_box(0);
v___x_1004_ = ((size_t)0ULL);
v___x_1005_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1000_, v___x_1004_, v___x_1005_, v___x_1003_, v___y_974_);
v___y_1006_ = _res.v0;
v___y_1007_ = _res.v1;
}
if (v___y_1007_ == 0)
{
lean_dec(v___y_1006_);
v___y_965_ = v___y_972_;
v___y_966_ = v___y_974_;
v_a_967_ = v___x_1001_;
goto v___jp_964_;
}
else
{
lean_dec(v___y_972_);
lean_dec_ref(v_env_930_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1006_, v___y_1007_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_983_);
v___y_960_ = v___y_972_;
v___y_961_ = v___y_974_;
goto v___jp_959_;
}
}
}
else
{
lean_object* v_a_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v_tag_1014_; 
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec_ref(v_env_930_);
lean_dec_ref(v_dir_926_);
v_a_1008_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_a_1008_);
lean_dec_ref_known(v___x_981_, 1);
v___x_1009_ = lean_io_error_to_string(v_a_1008_);
v___x_1010_ = 3;
v___x_1011_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set_uint8(v___x_1011_, sizeof(void*)*1, v___x_1010_);
lean_inc_ref(v___y_974_);
v___x_1012_ = lean_apply_2(v___y_974_, v___x_1011_, lean_box(0));
v___x_1013_ = lean_box(0);
v_tag_1014_ = 1;
struct lean_results_1 _res = {v___x_1013_, v_tag_1014_};
return _res;
}
}
else
{
lean_object* v_a_1015_; lean_object* v___x_1016_; uint8_t v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; uint8_t v_tag_1021_; 
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec_ref(v_env_930_);
lean_dec_ref(v_dir_926_);
v_a_1015_ = lean_ctor_get(v___x_978_, 0);
lean_inc(v_a_1015_);
lean_dec_ref_known(v___x_978_, 1);
v___x_1016_ = lean_io_error_to_string(v_a_1015_);
v___x_1017_ = 3;
v___x_1018_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1018_, 0, v___x_1016_);
lean_ctor_set_uint8(v___x_1018_, sizeof(void*)*1, v___x_1017_);
lean_inc_ref(v___y_974_);
v___x_1019_ = lean_apply_2(v___y_974_, v___x_1018_, lean_box(0));
v___x_1020_ = lean_box(0);
v_tag_1021_ = 1;
struct lean_results_1 _res = {v___x_1020_, v_tag_1021_};
return _res;
}
}
v___jp_1022_:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__11));
lean_inc_ref(v___y_1026_);
v___x_1028_ = lean_apply_2(v___y_1026_, v___x_1027_, lean_box(0));
v___y_971_ = v___y_1023_;
v___y_972_ = v___y_1024_;
v___y_973_ = v___y_1025_;
v___y_974_ = v___y_1026_;
goto v___jp_970_;
}
v___jp_1029_:
{
lean_object* v___x_1034_; uint8_t v___x_1035_; 
v___x_1034_ = l_Lake_Git_upstreamBranch;
v___x_1035_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1036_ = lean_unsigned_to_nat(0u);
v___x_1037_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_dir_926_);
v___x_1038_ = l_Lake_GitRepo_checkoutBranch(v___x_1034_, v_dir_926_, v___x_1037_);
if (lean_ptr_tag(v___x_1038_) == 0)
{
lean_object* v_a_1039_; lean_object* v___x_1040_; uint8_t v___x_1041_; 
v_a_1039_ = lean_ctor_get(v___x_1038_, 1);
lean_inc(v_a_1039_);
lean_dec_ref_known(v___x_1038_, 2);
v___x_1040_ = lean_array_get_size(v_a_1039_);
v___x_1041_ = lean_nat_dec_lt(v___x_1036_, v___x_1040_);
if (v___x_1041_ == 0)
{
lean_dec(v_a_1039_);
v___y_971_ = v___y_1030_;
v___y_972_ = v___y_1031_;
v___y_973_ = v___y_1032_;
v___y_974_ = v___y_1033_;
goto v___jp_970_;
}
else
{
lean_object* v___x_1042_; size_t v___x_1043_; size_t v___x_1044_; lean_object* v___y_1045_; uint8_t v___y_1046_; 
v___x_1042_ = lean_box(0);
v___x_1043_ = ((size_t)0ULL);
v___x_1044_ = lean_usize_of_nat(v___x_1040_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1039_, v___x_1043_, v___x_1044_, v___x_1042_, v___y_1033_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
lean_dec(v_a_1039_);
lean_dec(v___y_1045_);
if (v___y_1046_ == 0)
{
v___y_971_ = v___y_1030_;
v___y_972_ = v___y_1031_;
v___y_973_ = v___y_1032_;
v___y_974_ = v___y_1033_;
goto v___jp_970_;
}
else
{
v___y_1023_ = v___y_1030_;
v___y_1024_ = v___y_1031_;
v___y_1025_ = v___y_1032_;
v___y_1026_ = v___y_1033_;
goto v___jp_1022_;
}
}
}
else
{
lean_object* v_a_1047_; lean_object* v___x_1048_; uint8_t v___x_1049_; 
v_a_1047_ = lean_ctor_get(v___x_1038_, 1);
lean_inc(v_a_1047_);
lean_dec_ref_known(v___x_1038_, 2);
v___x_1048_ = lean_array_get_size(v_a_1047_);
v___x_1049_ = lean_nat_dec_lt(v___x_1036_, v___x_1048_);
if (v___x_1049_ == 0)
{
lean_dec(v_a_1047_);
v___y_1023_ = v___y_1030_;
v___y_1024_ = v___y_1031_;
v___y_1025_ = v___y_1032_;
v___y_1026_ = v___y_1033_;
goto v___jp_1022_;
}
else
{
lean_object* v___x_1050_; size_t v___x_1051_; size_t v___x_1052_; lean_object* v___y_1053_; uint8_t v___y_1054_; 
v___x_1050_ = lean_box(0);
v___x_1051_ = ((size_t)0ULL);
v___x_1052_ = lean_usize_of_nat(v___x_1048_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1047_, v___x_1051_, v___x_1052_, v___x_1050_, v___y_1033_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
lean_dec(v_a_1047_);
lean_dec(v___y_1053_);
v___y_1023_ = v___y_1030_;
v___y_1024_ = v___y_1031_;
v___y_1025_ = v___y_1032_;
v___y_1026_ = v___y_1033_;
goto v___jp_1022_;
}
}
}
else
{
v___y_971_ = v___y_1030_;
v___y_972_ = v___y_1031_;
v___y_973_ = v___y_1032_;
v___y_974_ = v___y_1033_;
goto v___jp_970_;
}
}
v___jp_1055_:
{
if (v_a_1060_ == 0)
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1061_ = lean_unsigned_to_nat(0u);
v___x_1062_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_dir_926_);
v___x_1063_ = l_Lake_GitRepo_quietInit(v_dir_926_, v___x_1062_);
if (lean_ptr_tag(v___x_1063_) == 0)
{
lean_object* v_a_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; 
v_a_1064_ = lean_ctor_get(v___x_1063_, 1);
lean_inc(v_a_1064_);
lean_dec_ref_known(v___x_1063_, 2);
v___x_1065_ = lean_array_get_size(v_a_1064_);
v___x_1066_ = lean_nat_dec_lt(v___x_1061_, v___x_1065_);
if (v___x_1066_ == 0)
{
lean_dec(v_a_1064_);
v___y_1030_ = v___y_1056_;
v___y_1031_ = v___y_1057_;
v___y_1032_ = v___y_1059_;
v___y_1033_ = v___y_1058_;
goto v___jp_1029_;
}
else
{
lean_object* v___x_1067_; size_t v___x_1068_; size_t v___x_1069_; lean_object* v___y_1070_; uint8_t v___y_1071_; 
v___x_1067_ = lean_box(0);
v___x_1068_ = ((size_t)0ULL);
v___x_1069_ = lean_usize_of_nat(v___x_1065_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1064_, v___x_1068_, v___x_1069_, v___x_1067_, v___y_1058_);
v___y_1070_ = _res.v0;
v___y_1071_ = _res.v1;
}
lean_dec(v_a_1064_);
lean_dec(v___y_1070_);
if (v___y_1071_ == 0)
{
v___y_1030_ = v___y_1056_;
v___y_1031_ = v___y_1057_;
v___y_1032_ = v___y_1059_;
v___y_1033_ = v___y_1058_;
goto v___jp_1029_;
}
else
{
v___y_1023_ = v___y_1056_;
v___y_1024_ = v___y_1057_;
v___y_1025_ = v___y_1059_;
v___y_1026_ = v___y_1058_;
goto v___jp_1022_;
}
}
}
else
{
lean_object* v_a_1072_; lean_object* v___x_1073_; uint8_t v___x_1074_; 
v_a_1072_ = lean_ctor_get(v___x_1063_, 1);
lean_inc(v_a_1072_);
lean_dec_ref_known(v___x_1063_, 2);
v___x_1073_ = lean_array_get_size(v_a_1072_);
v___x_1074_ = lean_nat_dec_lt(v___x_1061_, v___x_1073_);
if (v___x_1074_ == 0)
{
lean_dec(v_a_1072_);
v___y_1023_ = v___y_1056_;
v___y_1024_ = v___y_1057_;
v___y_1025_ = v___y_1059_;
v___y_1026_ = v___y_1058_;
goto v___jp_1022_;
}
else
{
lean_object* v___x_1075_; size_t v___x_1076_; size_t v___x_1077_; lean_object* v___y_1078_; uint8_t v___y_1079_; 
v___x_1075_ = lean_box(0);
v___x_1076_ = ((size_t)0ULL);
v___x_1077_ = lean_usize_of_nat(v___x_1073_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1072_, v___x_1076_, v___x_1077_, v___x_1075_, v___y_1058_);
v___y_1078_ = _res.v0;
v___y_1079_ = _res.v1;
}
lean_dec(v_a_1072_);
lean_dec(v___y_1078_);
v___y_1023_ = v___y_1056_;
v___y_1024_ = v___y_1057_;
v___y_1025_ = v___y_1059_;
v___y_1026_ = v___y_1058_;
goto v___jp_1022_;
}
}
}
else
{
v___y_971_ = v___y_1056_;
v___y_972_ = v___y_1057_;
v___y_973_ = v___y_1059_;
v___y_974_ = v___y_1058_;
goto v___jp_970_;
}
}
v___jp_1080_:
{
lean_object* v___x_1085_; uint8_t v___x_1086_; uint8_t v___x_1087_; 
v___x_1085_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_dir_926_);
v___x_1086_ = l_Lake_GitRepo_insideWorkTree(v_dir_926_);
v___x_1087_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1087_ == 0)
{
v___y_1056_ = v___y_1081_;
v___y_1057_ = v___y_1082_;
v___y_1058_ = v___y_1084_;
v___y_1059_ = v___y_1083_;
v_a_1060_ = v___x_1086_;
goto v___jp_1055_;
}
else
{
lean_object* v___x_1088_; size_t v___x_1089_; size_t v___x_1090_; lean_object* v___y_1091_; uint8_t v___y_1092_; 
v___x_1088_ = lean_box(0);
v___x_1089_ = ((size_t)0ULL);
v___x_1090_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1085_, v___x_1089_, v___x_1090_, v___x_1088_, v___y_1084_);
v___y_1091_ = _res.v0;
v___y_1092_ = _res.v1;
}
if (v___y_1092_ == 0)
{
lean_dec(v___y_1091_);
v___y_1056_ = v___y_1081_;
v___y_1057_ = v___y_1082_;
v___y_1058_ = v___y_1084_;
v___y_1059_ = v___y_1083_;
v_a_1060_ = v___x_1086_;
goto v___jp_1055_;
}
else
{
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec_ref(v_env_930_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1091_, v___y_1092_};
return _res;
}
}
}
v___jp_1093_:
{
lean_object* v___y_1100_; uint8_t v___y_1101_; 
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1097_, v___y_1099_);
v___y_1100_ = _res.v0;
v___y_1101_ = _res.v1;
}
lean_dec_ref(v___y_1099_);
lean_dec_ref(v___y_1097_);
if (v___y_1101_ == 0)
{
lean_dec(v___y_1100_);
v___y_1081_ = v___y_1094_;
v___y_1082_ = v___y_1096_;
v___y_1083_ = v___y_1098_;
v___y_1084_ = v___y_1095_;
goto v___jp_1080_;
}
else
{
lean_object* v___x_1102_; uint8_t v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v_tag_1107_; 
lean_dec_ref(v___y_1098_);
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1094_);
lean_dec_ref(v_env_930_);
lean_dec_ref(v_dir_926_);
v___x_1102_ = lean_io_error_to_string(v___y_1100_);
v___x_1103_ = 3;
v___x_1104_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1104_, 0, v___x_1102_);
lean_ctor_set_uint8(v___x_1104_, sizeof(void*)*1, v___x_1103_);
lean_inc_ref(v___y_1095_);
v___x_1105_ = lean_apply_2(v___y_1095_, v___x_1104_, lean_box(0));
v___x_1106_ = lean_box(0);
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
}
v___jp_1108_:
{
if (v_a_1114_ == 0)
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1115_ = lean_box(v_tmp_928_);
v___x_1116_ = lean_obj_tag_nat(v___x_1115_);
lean_dec(v___x_1115_);
v___x_1117_ = lean_unsigned_to_nat(4u);
v___x_1118_ = lean_nat_dec_eq(v___x_1116_, v___x_1117_);
if (v___x_1118_ == 0)
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = l___private_Lake_CLI_Init_0__Lake_dotlessName(v_name_927_);
v___x_1120_ = l___private_Lake_CLI_Init_0__Lake_readmeFileContents(v___x_1119_);
lean_dec_ref(v___x_1119_);
v___y_1094_ = v___y_1110_;
v___y_1095_ = v___y_1109_;
v___y_1096_ = v___y_1112_;
v___y_1097_ = v___y_1111_;
v___y_1098_ = v___y_1113_;
v___y_1099_ = v___x_1120_;
goto v___jp_1093_;
}
else
{
lean_object* v___x_1121_; lean_object* v___x_1122_; 
v___x_1121_ = l___private_Lake_CLI_Init_0__Lake_dotlessName(v_name_927_);
v___x_1122_ = l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents(v___x_1121_);
lean_dec_ref(v___x_1121_);
v___y_1094_ = v___y_1110_;
v___y_1095_ = v___y_1109_;
v___y_1096_ = v___y_1112_;
v___y_1097_ = v___y_1111_;
v___y_1098_ = v___y_1113_;
v___y_1099_ = v___x_1122_;
goto v___jp_1093_;
}
}
else
{
lean_dec_ref(v___y_1111_);
lean_dec(v_name_927_);
v___y_1081_ = v___y_1110_;
v___y_1082_ = v___y_1112_;
v___y_1083_ = v___y_1113_;
v___y_1084_ = v___y_1109_;
goto v___jp_1080_;
}
}
v___jp_1123_:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; uint8_t v___x_1131_; uint8_t v___x_1132_; 
v___x_1128_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__13));
lean_inc_ref(v_dir_926_);
v___x_1129_ = l_Lake_joinRelative(v_dir_926_, v___x_1128_);
v___x_1130_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1131_ = l_System_FilePath_pathExists(v___x_1129_);
v___x_1132_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1132_ == 0)
{
v___y_1109_ = v___y_1127_;
v___y_1110_ = v___y_1124_;
v___y_1111_ = v___x_1129_;
v___y_1112_ = v___y_1125_;
v___y_1113_ = v___y_1126_;
v_a_1114_ = v___x_1131_;
goto v___jp_1108_;
}
else
{
lean_object* v___x_1133_; size_t v___x_1134_; size_t v___x_1135_; lean_object* v___y_1136_; uint8_t v___y_1137_; 
v___x_1133_ = lean_box(0);
v___x_1134_ = ((size_t)0ULL);
v___x_1135_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1130_, v___x_1134_, v___x_1135_, v___x_1133_, v___y_1127_);
v___y_1136_ = _res.v0;
v___y_1137_ = _res.v1;
}
if (v___y_1137_ == 0)
{
lean_dec(v___y_1136_);
v___y_1109_ = v___y_1127_;
v___y_1110_ = v___y_1124_;
v___y_1111_ = v___x_1129_;
v___y_1112_ = v___y_1125_;
v___y_1113_ = v___y_1126_;
v_a_1114_ = v___x_1131_;
goto v___jp_1108_;
}
else
{
lean_dec_ref(v___x_1129_);
lean_dec_ref(v___y_1126_);
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1136_, v___y_1137_};
return _res;
}
}
}
v___jp_1138_:
{
if (v_a_1145_ == 0)
{
lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; uint8_t v___x_1149_; 
v___x_1146_ = lean_box(v_tmp_928_);
v___x_1147_ = lean_obj_tag_nat(v___x_1146_);
lean_dec(v___x_1146_);
v___x_1148_ = lean_unsigned_to_nat(1u);
v___x_1149_ = lean_nat_dec_eq(v___x_1147_, v___x_1148_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; lean_object* v___y_1151_; uint8_t v___y_1152_; 
v___x_1150_ = l___private_Lake_CLI_Init_0__Lake_mainFileContents(v___y_1141_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1142_, v___x_1150_);
v___y_1151_ = _res.v0;
v___y_1152_ = _res.v1;
}
lean_dec_ref(v___x_1150_);
lean_dec_ref(v___y_1142_);
if (v___y_1152_ == 0)
{
lean_dec(v___y_1151_);
v___y_1124_ = v___y_1139_;
v___y_1125_ = v___y_1140_;
v___y_1126_ = v___y_1143_;
v___y_1127_ = v___y_1144_;
goto v___jp_1123_;
}
else
{
lean_object* v___x_1153_; uint8_t v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; uint8_t v_tag_1158_; 
lean_dec_ref(v___y_1143_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
v___x_1153_ = lean_io_error_to_string(v___y_1151_);
v___x_1154_ = 3;
v___x_1155_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1155_, 0, v___x_1153_);
lean_ctor_set_uint8(v___x_1155_, sizeof(void*)*1, v___x_1154_);
lean_inc_ref(v___y_1144_);
v___x_1156_ = lean_apply_2(v___y_1144_, v___x_1155_, lean_box(0));
v___x_1157_ = lean_box(0);
v_tag_1158_ = 1;
struct lean_results_1 _res = {v___x_1157_, v_tag_1158_};
return _res;
}
}
else
{
lean_object* v___x_1159_; lean_object* v___y_1160_; uint8_t v___y_1161_; 
lean_dec(v___y_1141_);
v___x_1159_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_exeFileContents___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1142_, v___x_1159_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
lean_dec_ref(v___y_1142_);
if (v___y_1161_ == 0)
{
lean_dec(v___y_1160_);
v___y_1124_ = v___y_1139_;
v___y_1125_ = v___y_1140_;
v___y_1126_ = v___y_1143_;
v___y_1127_ = v___y_1144_;
goto v___jp_1123_;
}
else
{
lean_object* v___x_1162_; uint8_t v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; uint8_t v_tag_1167_; 
lean_dec_ref(v___y_1143_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
v___x_1162_ = lean_io_error_to_string(v___y_1160_);
v___x_1163_ = 3;
v___x_1164_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1164_, 0, v___x_1162_);
lean_ctor_set_uint8(v___x_1164_, sizeof(void*)*1, v___x_1163_);
lean_inc_ref(v___y_1144_);
v___x_1165_ = lean_apply_2(v___y_1144_, v___x_1164_, lean_box(0));
v___x_1166_ = lean_box(0);
v_tag_1167_ = 1;
struct lean_results_1 _res = {v___x_1166_, v_tag_1167_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
v___y_1124_ = v___y_1139_;
v___y_1125_ = v___y_1140_;
v___y_1126_ = v___y_1143_;
v___y_1127_ = v___y_1144_;
goto v___jp_1123_;
}
}
v___jp_1168_:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; uint8_t v___x_1177_; uint8_t v___x_1178_; 
v___x_1174_ = l___private_Lake_CLI_Init_0__Lake_mainFileName;
lean_inc_ref(v_dir_926_);
v___x_1175_ = l_Lake_joinRelative(v_dir_926_, v___x_1174_);
v___x_1176_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1177_ = l_System_FilePath_pathExists(v___x_1175_);
v___x_1178_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1178_ == 0)
{
v___y_1139_ = v___y_1169_;
v___y_1140_ = v___y_1171_;
v___y_1141_ = v___y_1170_;
v___y_1142_ = v___x_1175_;
v___y_1143_ = v___y_1173_;
v___y_1144_ = v___y_1172_;
v_a_1145_ = v___x_1177_;
goto v___jp_1138_;
}
else
{
lean_object* v___x_1179_; size_t v___x_1180_; size_t v___x_1181_; lean_object* v___y_1182_; uint8_t v___y_1183_; 
v___x_1179_ = lean_box(0);
v___x_1180_ = ((size_t)0ULL);
v___x_1181_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1176_, v___x_1180_, v___x_1181_, v___x_1179_, v___y_1172_);
v___y_1182_ = _res.v0;
v___y_1183_ = _res.v1;
}
if (v___y_1183_ == 0)
{
lean_dec(v___y_1182_);
v___y_1139_ = v___y_1169_;
v___y_1140_ = v___y_1171_;
v___y_1141_ = v___y_1170_;
v___y_1142_ = v___x_1175_;
v___y_1143_ = v___y_1173_;
v___y_1144_ = v___y_1172_;
v_a_1145_ = v___x_1177_;
goto v___jp_1138_;
}
else
{
lean_dec_ref(v___x_1175_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1182_, v___y_1183_};
return _res;
}
}
}
v___jp_1184_:
{
switch(v_tmp_928_)
{
case 0:
{
v___y_1169_ = v___y_1185_;
v___y_1170_ = v___y_1187_;
v___y_1171_ = v___y_1186_;
v___y_1172_ = v___y_1189_;
v___y_1173_ = v___y_1188_;
goto v___jp_1168_;
}
case 1:
{
v___y_1169_ = v___y_1185_;
v___y_1170_ = v___y_1187_;
v___y_1171_ = v___y_1186_;
v___y_1172_ = v___y_1189_;
v___y_1173_ = v___y_1188_;
goto v___jp_1168_;
}
default: 
{
lean_dec(v___y_1187_);
v___y_1124_ = v___y_1185_;
v___y_1125_ = v___y_1186_;
v___y_1126_ = v___y_1188_;
v___y_1127_ = v___y_1189_;
goto v___jp_1123_;
}
}
}
v___jp_1190_:
{
lean_object* v___y_1198_; uint8_t v___y_1199_; 
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1194_, v___y_1197_);
v___y_1198_ = _res.v0;
v___y_1199_ = _res.v1;
}
lean_dec_ref(v___y_1197_);
lean_dec_ref(v___y_1194_);
if (v___y_1199_ == 0)
{
lean_dec(v___y_1198_);
v___y_1185_ = v___y_1191_;
v___y_1186_ = v___y_1193_;
v___y_1187_ = v___y_1192_;
v___y_1188_ = v___y_1195_;
v___y_1189_ = v___y_1196_;
goto v___jp_1184_;
}
else
{
lean_object* v___x_1200_; uint8_t v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; uint8_t v_tag_1205_; 
lean_dec_ref(v___y_1195_);
lean_dec(v___y_1193_);
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
v___x_1200_ = lean_io_error_to_string(v___y_1198_);
v___x_1201_ = 3;
v___x_1202_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1202_, 0, v___x_1200_);
lean_ctor_set_uint8(v___x_1202_, sizeof(void*)*1, v___x_1201_);
lean_inc_ref(v___y_1196_);
v___x_1203_ = lean_apply_2(v___y_1196_, v___x_1202_, lean_box(0));
v___x_1204_ = lean_box(0);
v_tag_1205_ = 1;
struct lean_results_1 _res = {v___x_1204_, v_tag_1205_};
return _res;
}
}
v___jp_1206_:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v___x_1213_ = lean_box(v_tmp_928_);
v___x_1214_ = lean_obj_tag_nat(v___x_1213_);
lean_dec(v___x_1213_);
v___x_1215_ = lean_unsigned_to_nat(4u);
v___x_1216_ = lean_nat_dec_eq(v___x_1214_, v___x_1215_);
if (v___x_1216_ == 0)
{
uint8_t v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1217_ = 1;
lean_inc_n(v___y_1209_, 2);
v___x_1218_ = l_Lean_Name_toString(v___y_1209_, v___x_1217_);
v___x_1219_ = l___private_Lake_CLI_Init_0__Lake_libRootFileContents(v___x_1218_, v___y_1209_);
lean_dec_ref(v___x_1218_);
v___y_1191_ = v___y_1207_;
v___y_1192_ = v___y_1209_;
v___y_1193_ = v___y_1208_;
v___y_1194_ = v___y_1210_;
v___y_1195_ = v___y_1211_;
v___y_1196_ = v___y_1212_;
v___y_1197_ = v___x_1219_;
goto v___jp_1190_;
}
else
{
lean_object* v___x_1220_; 
lean_inc(v___y_1209_);
v___x_1220_ = l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents(v___y_1209_);
v___y_1191_ = v___y_1207_;
v___y_1192_ = v___y_1209_;
v___y_1193_ = v___y_1208_;
v___y_1194_ = v___y_1210_;
v___y_1195_ = v___y_1211_;
v___y_1196_ = v___y_1212_;
v___y_1197_ = v___x_1220_;
goto v___jp_1190_;
}
}
v___jp_1221_:
{
if (v_a_1229_ == 0)
{
lean_object* v___y_1230_; uint8_t v___y_1231_; 
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v___y_1228_);
v___y_1230_ = _res.v0;
v___y_1231_ = _res.v1;
}
if (v___y_1231_ == 0)
{
lean_object* v___x_1232_; lean_object* v___y_1233_; uint8_t v___y_1234_; 
lean_dec(v___y_1230_);
v___x_1232_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_basicFileContents___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1226_, v___x_1232_);
v___y_1233_ = _res.v0;
v___y_1234_ = _res.v1;
}
lean_dec_ref(v___y_1226_);
if (v___y_1234_ == 0)
{
lean_dec(v___y_1233_);
v___y_1207_ = v___y_1222_;
v___y_1208_ = v___y_1224_;
v___y_1209_ = v___y_1223_;
v___y_1210_ = v___y_1225_;
v___y_1211_ = v___y_1227_;
v___y_1212_ = v_a_932_;
goto v___jp_1206_;
}
else
{
lean_object* v___x_1235_; uint8_t v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; uint8_t v_tag_1240_; 
lean_dec_ref(v___y_1227_);
lean_dec_ref(v___y_1225_);
lean_dec(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
v___x_1235_ = lean_io_error_to_string(v___y_1233_);
v___x_1236_ = 3;
v___x_1237_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1237_, 0, v___x_1235_);
lean_ctor_set_uint8(v___x_1237_, sizeof(void*)*1, v___x_1236_);
lean_inc_ref(v_a_932_);
v___x_1238_ = lean_apply_2(v_a_932_, v___x_1237_, lean_box(0));
v___x_1239_ = lean_box(0);
v_tag_1240_ = 1;
struct lean_results_1 _res = {v___x_1239_, v_tag_1240_};
return _res;
}
}
else
{
lean_object* v___x_1241_; uint8_t v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v_tag_1246_; 
lean_dec_ref(v___y_1227_);
lean_dec_ref(v___y_1226_);
lean_dec_ref(v___y_1225_);
lean_dec(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
v___x_1241_ = lean_io_error_to_string(v___y_1230_);
v___x_1242_ = 3;
v___x_1243_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1243_, 0, v___x_1241_);
lean_ctor_set_uint8(v___x_1243_, sizeof(void*)*1, v___x_1242_);
lean_inc_ref(v_a_932_);
v___x_1244_ = lean_apply_2(v_a_932_, v___x_1243_, lean_box(0));
v___x_1245_ = lean_box(0);
v_tag_1246_ = 1;
struct lean_results_1 _res = {v___x_1245_, v_tag_1246_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1228_);
lean_dec_ref(v___y_1226_);
v___y_1207_ = v___y_1222_;
v___y_1208_ = v___y_1224_;
v___y_1209_ = v___y_1223_;
v___y_1210_ = v___y_1225_;
v___y_1211_ = v___y_1227_;
v___y_1212_ = v_a_932_;
goto v___jp_1206_;
}
}
v___jp_1250_:
{
lean_object* v___x_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; 
lean_inc(v___y_1252_);
lean_inc(v_name_927_);
v___x_1256_ = l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents(v_tmp_928_, v_lang_929_, v_name_927_, v___y_1252_, v___y_1255_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_configFile_1249_, v___x_1256_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
lean_dec_ref(v___x_1256_);
lean_dec_ref(v_configFile_1249_);
if (v___y_1258_ == 0)
{
lean_dec(v___y_1257_);
if (lean_obj_tag(v___y_1253_) == 1)
{
lean_object* v_val_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v___x_1265_; uint8_t v___x_1266_; 
v_val_1259_ = lean_ctor_get(v___y_1253_, 0);
lean_inc_n(v_val_1259_, 2);
lean_dec_ref_known(v___y_1253_, 1);
v___x_1260_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0));
v___x_1261_ = l_System_FilePath_withExtension(v_val_1259_, v___x_1260_);
v___x_1262_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__14));
lean_inc_ref(v___x_1261_);
v___x_1263_ = l_Lake_joinRelative(v___x_1261_, v___x_1262_);
v___x_1264_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1265_ = l_System_FilePath_pathExists(v___x_1263_);
v___x_1266_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1266_ == 0)
{
v___y_1222_ = v___y_1251_;
v___y_1223_ = v___y_1252_;
v___y_1224_ = v___y_1255_;
v___y_1225_ = v_val_1259_;
v___y_1226_ = v___x_1263_;
v___y_1227_ = v___y_1254_;
v___y_1228_ = v___x_1261_;
v_a_1229_ = v___x_1265_;
goto v___jp_1221_;
}
else
{
lean_object* v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; lean_object* v___y_1270_; uint8_t v___y_1271_; 
v___x_1267_ = lean_box(0);
v___x_1268_ = ((size_t)0ULL);
v___x_1269_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1264_, v___x_1268_, v___x_1269_, v___x_1267_, v_a_932_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
if (v___y_1271_ == 0)
{
lean_dec(v___y_1270_);
v___y_1222_ = v___y_1251_;
v___y_1223_ = v___y_1252_;
v___y_1224_ = v___y_1255_;
v___y_1225_ = v_val_1259_;
v___y_1226_ = v___x_1263_;
v___y_1227_ = v___y_1254_;
v___y_1228_ = v___x_1261_;
v_a_1229_ = v___x_1265_;
goto v___jp_1221_;
}
else
{
lean_dec_ref(v___x_1263_);
lean_dec_ref(v___x_1261_);
lean_dec(v_val_1259_);
lean_dec(v___y_1255_);
lean_dec_ref(v___y_1254_);
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1270_, v___y_1271_};
return _res;
}
}
}
else
{
lean_dec(v___y_1253_);
v___y_1185_ = v___y_1251_;
v___y_1186_ = v___y_1255_;
v___y_1187_ = v___y_1252_;
v___y_1188_ = v___y_1254_;
v___y_1189_ = v_a_932_;
goto v___jp_1184_;
}
}
else
{
lean_object* v___x_1272_; uint8_t v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; uint8_t v_tag_1277_; 
lean_dec(v___y_1255_);
lean_dec_ref(v___y_1254_);
lean_dec(v___y_1253_);
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
v___x_1272_ = lean_io_error_to_string(v___y_1257_);
v___x_1273_ = 3;
v___x_1274_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1274_, 0, v___x_1272_);
lean_ctor_set_uint8(v___x_1274_, sizeof(void*)*1, v___x_1273_);
lean_inc_ref(v_a_932_);
v___x_1275_ = lean_apply_2(v_a_932_, v___x_1274_, lean_box(0));
v___x_1276_ = lean_box(0);
v_tag_1277_ = 1;
struct lean_results_1 _res = {v___x_1276_, v_tag_1277_};
return _res;
}
}
v___jp_1278_:
{
lean_object* v_lean_1281_; lean_object* v_toolchain_1282_; lean_object* v___x_1283_; 
v_lean_1281_ = lean_ctor_get(v_env_930_, 1);
v_toolchain_1282_ = lean_ctor_get(v_env_930_, 20);
lean_inc_ref(v_toolchain_1282_);
v___x_1283_ = l_Lake_ToolchainVer_ofString(v_toolchain_1282_);
if (lean_ptr_tag(v___x_1283_) == 0)
{
lean_object* v_ver_1284_; lean_object* v___x_1285_; 
v_ver_1284_ = lean_ctor_get(v___x_1283_, 1);
lean_inc_ref(v_ver_1284_);
lean_dec_ref_known(v___x_1283_, 2);
v___x_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1285_, 0, v_ver_1284_);
lean_inc_ref(v_toolchain_1282_);
lean_inc_ref(v_lean_1281_);
v___y_1251_ = v_lean_1281_;
v___y_1252_ = v_fst_1279_;
v___y_1253_ = v_snd_1280_;
v___y_1254_ = v_toolchain_1282_;
v___y_1255_ = v___x_1285_;
goto v___jp_1250_;
}
else
{
lean_object* v___x_1286_; 
lean_dec_ref(v___x_1283_);
v___x_1286_ = lean_box(0);
lean_inc_ref(v_toolchain_1282_);
lean_inc_ref(v_lean_1281_);
v___y_1251_ = v_lean_1281_;
v___y_1252_ = v_fst_1279_;
v___y_1253_ = v_snd_1280_;
v___y_1254_ = v_toolchain_1282_;
v___y_1255_ = v___x_1286_;
goto v___jp_1250_;
}
}
v___jp_1287_:
{
lean_object* v___x_1288_; 
v___x_1288_ = lean_box(0);
lean_inc(v_name_927_);
v_fst_1279_ = v_name_927_;
v_snd_1280_ = v___x_1288_;
goto v___jp_1278_;
}
v___jp_1289_:
{
if (v_a_1292_ == 0)
{
lean_object* v___x_1293_; 
v___x_1293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1293_, 0, v___y_1290_);
v_fst_1279_ = v___y_1291_;
v_snd_1280_ = v___x_1293_;
goto v___jp_1278_;
}
else
{
lean_object* v___x_1294_; 
lean_dec_ref(v___y_1290_);
v___x_1294_ = lean_box(0);
v_fst_1279_ = v___y_1291_;
v_snd_1280_ = v___x_1294_;
goto v___jp_1278_;
}
}
v___jp_1295_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1298_ = lean_box(v_tmp_928_);
v___x_1299_ = lean_obj_tag_nat(v___x_1298_);
lean_dec(v___x_1298_);
v___x_1300_ = lean_unsigned_to_nat(1u);
v___x_1301_ = lean_nat_dec_eq(v___x_1299_, v___x_1300_);
if (v___x_1301_ == 0)
{
if (v_a_1297_ == 0)
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v___x_1305_; uint8_t v___x_1306_; 
lean_inc(v_name_927_);
v___x_1302_ = l_Lake_toUpperCamelCase(v_name_927_);
lean_inc(v___x_1302_);
v___x_1303_ = l_Lean_modToFilePath(v_dir_926_, v___x_1302_, v___y_1296_);
v___x_1304_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1305_ = l_System_FilePath_pathExists(v___x_1303_);
v___x_1306_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1306_ == 0)
{
v___y_1290_ = v___x_1303_;
v___y_1291_ = v___x_1302_;
v_a_1292_ = v___x_1305_;
goto v___jp_1289_;
}
else
{
lean_object* v___x_1307_; size_t v___x_1308_; size_t v___x_1309_; lean_object* v___y_1310_; uint8_t v___y_1311_; 
v___x_1307_ = lean_box(0);
v___x_1308_ = ((size_t)0ULL);
v___x_1309_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1304_, v___x_1308_, v___x_1309_, v___x_1307_, v_a_932_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_dec(v___y_1310_);
v___y_1290_ = v___x_1303_;
v___y_1291_ = v___x_1302_;
v_a_1292_ = v___x_1305_;
goto v___jp_1289_;
}
else
{
lean_dec_ref(v___x_1303_);
lean_dec(v___x_1302_);
lean_dec_ref(v_configFile_1249_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1310_, v___y_1311_};
return _res;
}
}
}
else
{
goto v___jp_1287_;
}
}
else
{
goto v___jp_1287_;
}
}
v___jp_1312_:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; uint8_t v___x_1316_; uint8_t v___x_1317_; 
v___x_1313_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__15));
lean_inc(v_name_927_);
v___x_1314_ = l_Lean_modToFilePath(v_dir_926_, v_name_927_, v___x_1313_);
v___x_1315_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1316_ = l_System_FilePath_pathExists(v___x_1314_);
lean_dec_ref(v___x_1314_);
v___x_1317_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1317_ == 0)
{
v___y_1296_ = v___x_1313_;
v_a_1297_ = v___x_1316_;
goto v___jp_1295_;
}
else
{
lean_object* v___x_1318_; size_t v___x_1319_; size_t v___x_1320_; lean_object* v___y_1321_; uint8_t v___y_1322_; 
v___x_1318_ = lean_box(0);
v___x_1319_ = ((size_t)0ULL);
v___x_1320_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1315_, v___x_1319_, v___x_1320_, v___x_1318_, v_a_932_);
v___y_1321_ = _res.v0;
v___y_1322_ = _res.v1;
}
if (v___y_1322_ == 0)
{
lean_dec(v___y_1321_);
v___y_1296_ = v___x_1313_;
v_a_1297_ = v___x_1316_;
goto v___jp_1295_;
}
else
{
lean_dec_ref(v_configFile_1249_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1321_, v___y_1322_};
return _res;
}
}
}
v___jp_1323_:
{
if (v_a_1324_ == 0)
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1325_ = lean_unsigned_to_nat(0u);
v___x_1326_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_dir_926_);
v___x_1327_ = l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow(v_dir_926_, v_tmp_928_, v___x_1326_);
if (lean_ptr_tag(v___x_1327_) == 0)
{
lean_object* v_a_1328_; lean_object* v___x_1329_; uint8_t v___x_1330_; 
v_a_1328_ = lean_ctor_get(v___x_1327_, 1);
lean_inc(v_a_1328_);
lean_dec_ref_known(v___x_1327_, 2);
v___x_1329_ = lean_array_get_size(v_a_1328_);
v___x_1330_ = lean_nat_dec_lt(v___x_1325_, v___x_1329_);
if (v___x_1330_ == 0)
{
lean_dec(v_a_1328_);
goto v___jp_1312_;
}
else
{
lean_object* v___x_1331_; size_t v___x_1332_; size_t v___x_1333_; lean_object* v___y_1334_; uint8_t v___y_1335_; 
v___x_1331_ = lean_box(0);
v___x_1332_ = ((size_t)0ULL);
v___x_1333_ = lean_usize_of_nat(v___x_1329_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1328_, v___x_1332_, v___x_1333_, v___x_1331_, v_a_932_);
v___y_1334_ = _res.v0;
v___y_1335_ = _res.v1;
}
lean_dec(v_a_1328_);
if (v___y_1335_ == 0)
{
lean_dec(v___y_1334_);
goto v___jp_1312_;
}
else
{
lean_dec_ref(v_configFile_1249_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
struct lean_results_1 _res = {v___y_1334_, v___y_1335_};
return _res;
}
}
}
else
{
lean_object* v_a_1336_; lean_object* v___x_1337_; uint8_t v___x_1338_; 
lean_dec_ref(v_configFile_1249_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
v_a_1336_ = lean_ctor_get(v___x_1327_, 1);
lean_inc(v_a_1336_);
lean_dec_ref_known(v___x_1327_, 2);
v___x_1337_ = lean_array_get_size(v_a_1336_);
v___x_1338_ = lean_nat_dec_lt(v___x_1325_, v___x_1337_);
if (v___x_1338_ == 0)
{
lean_object* v___x_1339_; uint8_t v_tag_1340_; 
lean_dec(v_a_1336_);
v___x_1339_ = lean_box(0);
v_tag_1340_ = 1;
struct lean_results_1 _res = {v___x_1339_, v_tag_1340_};
return _res;
}
else
{
lean_object* v___x_1341_; size_t v___x_1342_; size_t v___x_1343_; lean_object* v___y_1344_; uint8_t v___y_1345_; 
v___x_1341_ = lean_box(0);
v___x_1342_ = ((size_t)0ULL);
v___x_1343_ = lean_usize_of_nat(v___x_1337_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1336_, v___x_1342_, v___x_1343_, v___x_1341_, v_a_932_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
lean_dec(v_a_1336_);
if (v___y_1345_ == 0)
{
uint8_t v_tag_1346_; 
lean_dec(v___y_1344_);
v_tag_1346_ = 1;
struct lean_results_1 _res = {v___x_1341_, v_tag_1346_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1344_, v___y_1345_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; uint8_t v_tag_1350_; 
lean_dec_ref(v_configFile_1249_);
lean_dec_ref(v_env_930_);
lean_dec(v_name_927_);
lean_dec_ref(v_dir_926_);
v___x_1347_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__17));
lean_inc_ref(v_a_932_);
v___x_1348_ = lean_apply_2(v_a_932_, v___x_1347_, lean_box(0));
v___x_1349_ = lean_box(0);
v_tag_1350_ = 1;
struct lean_results_1 _res = {v___x_1349_, v_tag_1350_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___boxed(lean_object* v_dir_1359_, lean_object* v_name_1360_, lean_object* v_tmp_1361_, lean_object* v_lang_1362_, lean_object* v_env_1363_, lean_object* v_offline_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_){
_start:
{
uint8_t v_tmp_boxed_1367_; uint8_t v_lang_boxed_1368_; uint8_t v_offline_boxed_1369_; lean_object* v_res_1370_; 
v_tmp_boxed_1367_ = lean_unbox(v_tmp_1361_);
v_lang_boxed_1368_ = lean_unbox(v_lang_1362_);
v_offline_boxed_1369_ = lean_unbox(v_offline_1364_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Init_0__Lake_initPkg(v_dir_1359_, v_name_1360_, v_tmp_boxed_1367_, v_lang_boxed_1368_, v_env_1363_, v_offline_boxed_1369_, v_a_1365_);
v_res_1370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1370_, 0, _res.v0);
}
lean_dec_ref(v_a_1365_);
return v_res_1370_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__3(lean_object* v_a_1371_, lean_object* v_x_1372_){
_start:
{
if (!lean_is_scalar(v_x_1372_))
{
lean_object* v_head_1374_; lean_object* v_tail_1375_; uint8_t v___x_1376_; 
v_head_1374_ = lean_ctor_get(v_x_1372_, 0);
v_tail_1375_ = lean_ctor_get(v_x_1372_, 1);
v___x_1376_ = lean_string_dec_eq(v_a_1371_, v_head_1374_);
if (v___x_1376_ == 0)
{
v_x_1372_ = v_tail_1375_;
goto _start;
}
else
{
return v___x_1376_;
}
}
else
{
uint8_t v___x_1373_; 
v___x_1373_ = 0;
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__3___boxed(lean_object* v_a_1378_, lean_object* v_x_1379_){
_start:
{
uint8_t v_res_1380_; lean_object* v_r_1381_; 
v_res_1380_ = l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__3(v_a_1378_, v_x_1379_);
lean_dec(v_x_1379_);
lean_dec_ref(v_a_1378_);
v_r_1381_ = lean_box(v_res_1380_);
return v_r_1381_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__1(lean_object* v_s_1382_, lean_object* v_pos_1383_){
_start:
{
lean_object* v_str_1384_; lean_object* v_startInclusive_1385_; lean_object* v_endExclusive_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v_decide_1390_; 
v_str_1384_ = lean_ctor_get(v_s_1382_, 0);
v_startInclusive_1385_ = lean_ctor_get(v_s_1382_, 1);
v_endExclusive_1386_ = lean_ctor_get(v_s_1382_, 2);
v___x_1387_ = lean_nat_add(v_startInclusive_1385_, v_pos_1383_);
v___x_1388_ = lean_unsigned_to_nat(0u);
v___x_1389_ = lean_nat_sub(v_endExclusive_1386_, v___x_1387_);
v_decide_1390_ = lean_nat_dec_eq(v___x_1388_, v___x_1389_);
lean_dec(v___x_1389_);
if (v_decide_1390_ == 0)
{
uint32_t v___x_1391_; uint32_t v___x_1392_; uint8_t v___x_1393_; 
v___x_1391_ = lean_string_utf8_get_fast(v_str_1384_, v___x_1387_);
v___x_1392_ = 46;
v___x_1393_ = lean_uint32_dec_eq(v___x_1391_, v___x_1392_);
if (v___x_1393_ == 0)
{
lean_dec(v___x_1387_);
return v_pos_1383_;
}
else
{
lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; uint8_t v___x_1397_; 
v___x_1394_ = lean_string_utf8_next_fast(v_str_1384_, v___x_1387_);
v___x_1395_ = lean_nat_sub(v___x_1394_, v___x_1387_);
lean_dec(v___x_1387_);
v___x_1396_ = lean_nat_add(v_pos_1383_, v___x_1395_);
lean_dec(v___x_1395_);
v___x_1397_ = lean_nat_dec_lt(v_pos_1383_, v___x_1396_);
if (v___x_1397_ == 0)
{
lean_dec(v___x_1396_);
return v_pos_1383_;
}
else
{
lean_dec(v_pos_1383_);
v_pos_1383_ = v___x_1396_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1387_);
return v_pos_1383_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__1___boxed(lean_object* v_s_1399_, lean_object* v_pos_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__1(v_s_1399_, v_pos_1400_);
lean_dec_ref(v_s_1399_);
return v_res_1401_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__0(uint32_t v_a_1402_, lean_object* v_x_1403_){
_start:
{
if (!lean_is_scalar(v_x_1403_))
{
lean_object* v_head_1405_; lean_object* v_tail_1406_; uint32_t v___x_1407_; uint8_t v___x_1408_; 
v_head_1405_ = lean_ctor_get(v_x_1403_, 0);
v_tail_1406_ = lean_ctor_get(v_x_1403_, 1);
v___x_1407_ = lean_unbox_uint32(v_head_1405_);
v___x_1408_ = lean_uint32_dec_eq(v_a_1402_, v___x_1407_);
if (v___x_1408_ == 0)
{
v_x_1403_ = v_tail_1406_;
goto _start;
}
else
{
return v___x_1408_;
}
}
else
{
uint8_t v___x_1404_; 
v___x_1404_ = 0;
return v___x_1404_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__0___boxed(lean_object* v_a_1410_, lean_object* v_x_1411_){
_start:
{
uint32_t v_a_boxed_1412_; uint8_t v_res_1413_; lean_object* v_r_1414_; 
v_a_boxed_1412_ = lean_unbox_uint32(v_a_1410_);
lean_dec(v_a_1410_);
v_res_1413_ = l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__0(v_a_boxed_1412_, v_x_1411_);
lean_dec(v_x_1411_);
v_r_1414_ = lean_box(v_res_1413_);
return v_r_1414_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = 92;
v___x_1416_ = lean_box_uint32(v___x_1415_);
return v___x_1416_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1417_ = lean_box(0);
v___x_1418_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0___boxed__const__1;
v___x_1419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1418_);
lean_ctor_set(v___x_1419_, 1, v___x_1417_);
return v___x_1419_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_1420_; lean_object* v___x_1421_; 
v___x_1420_ = 47;
v___x_1421_ = lean_box_uint32(v___x_1420_);
return v___x_1421_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1422_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0);
v___x_1423_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1___boxed__const__1;
v___x_1424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
lean_ctor_set(v___x_1424_, 1, v___x_1422_);
return v___x_1424_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg(lean_object* v_s_1425_, lean_object* v_a_1426_, uint8_t v_b_1427_){
_start:
{
lean_object* v_str_1428_; lean_object* v_startInclusive_1429_; lean_object* v_endExclusive_1430_; lean_object* v___x_1431_; uint8_t v_decide_1432_; 
v_str_1428_ = lean_ctor_get(v_s_1425_, 0);
v_startInclusive_1429_ = lean_ctor_get(v_s_1425_, 1);
v_endExclusive_1430_ = lean_ctor_get(v_s_1425_, 2);
v___x_1431_ = lean_nat_sub(v_endExclusive_1430_, v_startInclusive_1429_);
v_decide_1432_ = lean_nat_dec_eq(v_a_1426_, v___x_1431_);
lean_dec(v___x_1431_);
if (v_decide_1432_ == 0)
{
lean_object* v___x_1433_; uint32_t v___x_1434_; lean_object* v___x_1435_; uint8_t v___x_1436_; 
v___x_1433_ = lean_nat_add(v_startInclusive_1429_, v_a_1426_);
lean_dec(v_a_1426_);
v___x_1434_ = lean_string_utf8_get_fast(v_str_1428_, v___x_1433_);
v___x_1435_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1);
v___x_1436_ = l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__0(v___x_1434_, v___x_1435_);
if (v___x_1436_ == 0)
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1437_ = lean_string_utf8_next_fast(v_str_1428_, v___x_1433_);
lean_dec(v___x_1433_);
v___x_1438_ = lean_nat_sub(v___x_1437_, v_startInclusive_1429_);
v_a_1426_ = v___x_1438_;
v_b_1427_ = v___x_1436_;
goto _start;
}
else
{
lean_dec(v___x_1433_);
return v___x_1436_;
}
}
else
{
lean_dec(v_a_1426_);
return v_b_1427_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___boxed(lean_object* v_s_1440_, lean_object* v_a_1441_, lean_object* v_b_1442_){
_start:
{
uint8_t v_b_boxed_1443_; uint8_t v_res_1444_; lean_object* v_r_1445_; 
v_b_boxed_1443_ = lean_unbox(v_b_1442_);
v_res_1444_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg(v_s_1440_, v_a_1441_, v_b_boxed_1443_);
lean_dec_ref(v_s_1440_);
v_r_1445_ = lean_box(v_res_1444_);
return v_r_1445_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2(lean_object* v_s_1446_){
_start:
{
lean_object* v_searcher_1447_; uint8_t v___x_1448_; uint8_t v___x_1449_; 
v_searcher_1447_ = lean_unsigned_to_nat(0u);
v___x_1448_ = 0;
v___x_1449_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg(v_s_1446_, v_searcher_1447_, v___x_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2___boxed(lean_object* v_s_1450_){
_start:
{
uint8_t v_res_1451_; lean_object* v_r_1452_; 
v_res_1451_ = l_String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2(v_s_1450_);
lean_dec_ref(v_s_1450_);
v_r_1452_ = lean_box(v_res_1451_);
return v_r_1452_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName(lean_object* v_pkgName_1473_, lean_object* v_a_1474_){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; uint8_t v___x_1488_; 
v___x_1486_ = lean_string_utf8_byte_size(v_pkgName_1473_);
v___x_1487_ = lean_unsigned_to_nat(0u);
v___x_1488_ = lean_nat_dec_eq(v___x_1486_, v___x_1487_);
if (v___x_1488_ == 0)
{
lean_object* v___x_1489_; lean_object* v___x_1490_; uint8_t v_decide_1491_; 
lean_inc_ref(v_pkgName_1473_);
v___x_1489_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1489_, 0, v_pkgName_1473_);
lean_ctor_set(v___x_1489_, 1, v___x_1487_);
lean_ctor_set(v___x_1489_, 2, v___x_1486_);
v___x_1490_ = l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__1(v___x_1489_, v___x_1487_);
v_decide_1491_ = lean_nat_dec_eq(v___x_1490_, v___x_1486_);
lean_dec(v___x_1490_);
if (v_decide_1491_ == 0)
{
uint8_t v___x_1492_; 
v___x_1492_ = l_String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2(v___x_1489_);
lean_dec_ref_known(v___x_1489_, 3);
if (v___x_1492_ == 0)
{
lean_object* v___x_1493_; lean_object* v___x_1494_; uint8_t v___x_1495_; 
v___x_1493_ = l_String_mapAux___at___00__private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents_spec__0(v_pkgName_1473_, v___x_1487_);
v___x_1494_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__7));
v___x_1495_ = l_List_elem___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__3(v___x_1493_, v___x_1494_);
lean_dec_ref(v___x_1493_);
if (v___x_1495_ == 0)
{
lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1496_ = lean_box(0);
v___x_1497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1497_, 0, v___x_1496_);
lean_ctor_set(v___x_1497_, 1, v_a_1474_);
return v___x_1497_;
}
else
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1498_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__9));
v___x_1499_ = lean_array_get_size(v_a_1474_);
v___x_1500_ = lean_array_push(v_a_1474_, v___x_1498_);
v___x_1501_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1501_, 0, v___x_1499_);
lean_ctor_set(v___x_1501_, 1, v___x_1500_);
return v___x_1501_;
}
}
else
{
goto v___jp_1476_;
}
}
else
{
lean_dec_ref_known(v___x_1489_, 3);
goto v___jp_1476_;
}
}
else
{
goto v___jp_1476_;
}
v___jp_1476_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; uint8_t v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; 
v___x_1477_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_validatePkgName___closed__0));
v___x_1478_ = lean_string_append(v___x_1477_, v_pkgName_1473_);
lean_dec_ref(v_pkgName_1473_);
v___x_1479_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__6));
v___x_1480_ = lean_string_append(v___x_1478_, v___x_1479_);
v___x_1481_ = 3;
v___x_1482_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1482_, 0, v___x_1480_);
lean_ctor_set_uint8(v___x_1482_, sizeof(void*)*1, v___x_1481_);
v___x_1483_ = lean_array_get_size(v_a_1474_);
v___x_1484_ = lean_array_push(v_a_1474_, v___x_1482_);
v___x_1485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1483_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
return v___x_1485_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_validatePkgName___boxed(lean_object* v_pkgName_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_){
_start:
{
lean_object* v_res_1505_; 
v_res_1505_ = l___private_Lake_CLI_Init_0__Lake_validatePkgName(v_pkgName_1502_, v_a_1503_);
return v_res_1505_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2(lean_object* v_s_1506_, lean_object* v_inst_1507_, lean_object* v_R_1508_, lean_object* v_a_1509_, uint8_t v_b_1510_, lean_object* v_c_1511_){
_start:
{
uint8_t v___x_1512_; 
v___x_1512_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg(v_s_1506_, v_a_1509_, v_b_1510_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___boxed(lean_object* v_s_1513_, lean_object* v_inst_1514_, lean_object* v_R_1515_, lean_object* v_a_1516_, lean_object* v_b_1517_, lean_object* v_c_1518_){
_start:
{
uint8_t v_b_boxed_1519_; uint8_t v_res_1520_; lean_object* v_r_1521_; 
v_b_boxed_1519_ = lean_unbox(v_b_1517_);
v_res_1520_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2(v_s_1513_, v_inst_1514_, v_R_1515_, v_a_1516_, v_b_boxed_1519_, v_c_1518_);
lean_dec_ref(v_s_1513_);
v_r_1521_ = lean_box(v_res_1520_);
return v_r_1521_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Init_0__Lake_initPkg___at___00Lake_init_spec__0(lean_object* v_a_1522_, lean_object* v_dir_1523_, lean_object* v_name_1524_, uint8_t v_tmp_1525_, uint8_t v_lang_1526_, lean_object* v_env_1527_, uint8_t v_offline_1528_){
_start:
{
lean_object* v___x_1530_; lean_object* v___y_1532_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1561_; lean_object* v___y_1562_; uint8_t v_a_1563_; lean_object* v___y_1567_; lean_object* v___y_1568_; lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1626_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1629_; lean_object* v___y_1652_; lean_object* v___y_1653_; lean_object* v___y_1654_; lean_object* v___y_1655_; uint8_t v_a_1656_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; lean_object* v___y_1694_; lean_object* v___y_1695_; lean_object* v___y_1705_; lean_object* v___y_1706_; lean_object* v___y_1707_; lean_object* v___y_1708_; lean_object* v___y_1709_; uint8_t v_a_1710_; lean_object* v___y_1720_; lean_object* v___y_1721_; lean_object* v___y_1722_; lean_object* v___y_1723_; lean_object* v___y_1735_; lean_object* v___y_1736_; lean_object* v___y_1737_; lean_object* v___y_1738_; lean_object* v___y_1739_; lean_object* v___y_1740_; uint8_t v_a_1741_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v___y_1768_; lean_object* v___y_1769_; lean_object* v___y_1781_; lean_object* v___y_1782_; lean_object* v___y_1783_; lean_object* v___y_1784_; lean_object* v___y_1785_; lean_object* v___y_1787_; lean_object* v___y_1788_; lean_object* v___y_1789_; lean_object* v___y_1790_; lean_object* v___y_1791_; lean_object* v___y_1792_; lean_object* v___y_1793_; lean_object* v___y_1803_; lean_object* v___y_1804_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; uint8_t v_a_1825_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v_configFile_1845_; lean_object* v___y_1847_; lean_object* v___y_1848_; lean_object* v___y_1849_; lean_object* v___y_1850_; lean_object* v___y_1851_; lean_object* v_fst_1875_; lean_object* v_snd_1876_; lean_object* v___y_1886_; lean_object* v___y_1887_; uint8_t v_a_1888_; lean_object* v___y_1892_; uint8_t v_a_1893_; uint8_t v_a_1920_; lean_object* v___x_1947_; uint8_t v___x_1948_; uint8_t v___x_1949_; 
v___x_1530_ = l_Lake_defaultConfigFile;
v___x_1843_ = l_Lake_ConfigLang_fileExtension(v_lang_1526_);
v___x_1844_ = l_System_FilePath_addExtension(v___x_1530_, v___x_1843_);
lean_dec_ref(v___x_1843_);
lean_inc_ref(v_dir_1523_);
v_configFile_1845_ = l_Lake_joinRelative(v_dir_1523_, v___x_1844_);
v___x_1947_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1948_ = l_System_FilePath_pathExists(v_configFile_1845_);
v___x_1949_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1949_ == 0)
{
v_a_1920_ = v___x_1948_;
goto v___jp_1919_;
}
else
{
lean_object* v___x_1950_; size_t v___x_1951_; size_t v___x_1952_; lean_object* v___y_1953_; uint8_t v___y_1954_; 
v___x_1950_ = lean_box(0);
v___x_1951_ = ((size_t)0ULL);
v___x_1952_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1947_, v___x_1951_, v___x_1952_, v___x_1950_, v_a_1522_);
v___y_1953_ = _res.v0;
v___y_1954_ = _res.v1;
}
if (v___y_1954_ == 0)
{
lean_dec(v___y_1953_);
v_a_1920_ = v___x_1948_;
goto v___jp_1919_;
}
else
{
lean_dec_ref(v_configFile_1845_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1953_, v___y_1954_};
return _res;
}
}
v___jp_1531_:
{
if (v_offline_1528_ == 0)
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; 
v___x_1533_ = lean_box(0);
v___x_1534_ = lean_unsigned_to_nat(0u);
v___x_1535_ = lean_box(0);
v___x_1536_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__4));
lean_inc_ref(v_dir_1523_);
v___x_1537_ = l_Lake_joinRelative(v_dir_1523_, v___x_1536_);
lean_inc_ref(v___x_1537_);
v___x_1538_ = l_Lake_joinRelative(v___x_1537_, v___x_1530_);
v___x_1539_ = l_Lake_defaultManifestFile;
v___x_1540_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__0));
v___x_1541_ = lean_box(1);
v___x_1542_ = l_Lean_Options_empty;
v___x_1543_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0));
v___x_1544_ = lean_alloc_ctor(0, 16, 3);
lean_ctor_set(v___x_1544_, 0, v_env_1527_);
lean_ctor_set(v___x_1544_, 1, v___x_1533_);
lean_ctor_set(v___x_1544_, 2, v_dir_1523_);
lean_ctor_set(v___x_1544_, 3, v___x_1534_);
lean_ctor_set(v___x_1544_, 4, v___x_1535_);
lean_ctor_set(v___x_1544_, 5, v___x_1536_);
lean_ctor_set(v___x_1544_, 6, v___x_1537_);
lean_ctor_set(v___x_1544_, 7, v___x_1530_);
lean_ctor_set(v___x_1544_, 8, v___x_1538_);
lean_ctor_set(v___x_1544_, 9, v___x_1533_);
lean_ctor_set(v___x_1544_, 10, v___x_1539_);
lean_ctor_set(v___x_1544_, 11, v___x_1540_);
lean_ctor_set(v___x_1544_, 12, v___x_1541_);
lean_ctor_set(v___x_1544_, 13, v___x_1542_);
lean_ctor_set(v___x_1544_, 14, v___x_1543_);
lean_ctor_set(v___x_1544_, 15, v___x_1543_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*16, v_offline_1528_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*16 + 1, v_offline_1528_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*16 + 2, v_offline_1528_);
v___x_1545_ = l_Lean_NameSet_empty;
return l_Lake_updateManifest(v___x_1544_, v___x_1545_, v___y_1532_);
}
else
{
lean_object* v___x_1548_; uint8_t v_tag_1549_; 
lean_dec_ref(v_env_1527_);
lean_dec_ref(v_dir_1523_);
v___x_1548_ = lean_box(0);
v_tag_1549_ = 0;
struct lean_results_1 _res = {v___x_1548_, v_tag_1549_};
return _res;
}
}
v___jp_1550_:
{
if (!lean_is_scalar(v___y_1551_))
{
lean_dec_ref_known(v___y_1551_, 1);
v___y_1532_ = v___y_1552_;
goto v___jp_1531_;
}
else
{
lean_object* v___x_1553_; lean_object* v___x_1554_; 
v___x_1553_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__2));
lean_inc_ref(v___y_1552_);
v___x_1554_ = lean_apply_2(v___y_1552_, v___x_1553_, lean_box(0));
v___y_1532_ = v___y_1552_;
goto v___jp_1531_;
}
}
v___jp_1555_:
{
switch(v_tmp_1525_)
{
case 3:
{
v___y_1551_ = v___y_1556_;
v___y_1552_ = v___y_1557_;
goto v___jp_1550_;
}
case 4:
{
v___y_1551_ = v___y_1556_;
v___y_1552_ = v___y_1557_;
goto v___jp_1550_;
}
default: 
{
lean_object* v___x_1558_; uint8_t v_tag_1559_; 
lean_dec(v___y_1556_);
lean_dec_ref(v_env_1527_);
lean_dec_ref(v_dir_1523_);
v___x_1558_ = lean_box(0);
v_tag_1559_ = 0;
struct lean_results_1 _res = {v___x_1558_, v_tag_1559_};
return _res;
}
}
}
v___jp_1560_:
{
if (v_a_1563_ == 0)
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1564_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__4));
lean_inc_ref(v___y_1561_);
v___x_1565_ = lean_apply_2(v___y_1561_, v___x_1564_, lean_box(0));
v___y_1556_ = v___y_1562_;
v___y_1557_ = v___y_1561_;
goto v___jp_1555_;
}
else
{
v___y_1556_ = v___y_1562_;
v___y_1557_ = v___y_1561_;
goto v___jp_1555_;
}
}
v___jp_1566_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; lean_object* v___x_1574_; 
v___x_1571_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__5));
lean_inc_ref(v_dir_1523_);
v___x_1572_ = l_Lake_joinRelative(v_dir_1523_, v___x_1571_);
v___x_1573_ = 4;
v___x_1574_ = lean_io_prim_handle_mk(v___x_1572_, v___x_1573_);
lean_dec_ref(v___x_1572_);
if (lean_ptr_tag(v___x_1574_) == 0)
{
lean_object* v_a_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; 
v_a_1575_ = lean_ctor_get(v___x_1574_, 0);
lean_inc(v_a_1575_);
lean_dec_ref_known(v___x_1574_, 1);
v___x_1576_ = l___private_Lake_CLI_Init_0__Lake_gitignoreContents;
v___x_1577_ = lean_io_prim_handle_put_str(v_a_1575_, v___x_1576_);
lean_dec(v_a_1575_);
if (lean_ptr_tag(v___x_1577_) == 0)
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; uint8_t v___x_1582_; 
lean_dec_ref_known(v___x_1577_, 1);
v___x_1578_ = l_Lake_toolchainFileName;
lean_inc_ref(v_dir_1523_);
v___x_1579_ = l_Lake_joinRelative(v_dir_1523_, v___x_1578_);
v___x_1580_ = lean_string_utf8_byte_size(v___y_1567_);
v___x_1581_ = lean_unsigned_to_nat(0u);
v___x_1582_ = lean_nat_dec_eq(v___x_1580_, v___x_1581_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___y_1585_; uint8_t v___y_1586_; 
lean_dec_ref(v___y_1568_);
v___x_1583_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_gitignoreContents___closed__2));
v___x_1584_ = lean_string_append(v___y_1567_, v___x_1583_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_1579_, v___x_1584_);
v___y_1585_ = _res.v0;
v___y_1586_ = _res.v1;
}
lean_dec_ref(v___x_1584_);
lean_dec_ref(v___x_1579_);
if (v___y_1586_ == 0)
{
lean_dec(v___y_1585_);
v___y_1556_ = v___y_1569_;
v___y_1557_ = v___y_1570_;
goto v___jp_1555_;
}
else
{
lean_object* v___x_1587_; uint8_t v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v_tag_1592_; 
lean_dec(v___y_1569_);
lean_dec_ref(v_env_1527_);
lean_dec_ref(v_dir_1523_);
v___x_1587_ = lean_io_error_to_string(v___y_1585_);
v___x_1588_ = 3;
v___x_1589_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1589_, 0, v___x_1587_);
lean_ctor_set_uint8(v___x_1589_, sizeof(void*)*1, v___x_1588_);
lean_inc_ref(v___y_1570_);
v___x_1590_ = lean_apply_2(v___y_1570_, v___x_1589_, lean_box(0));
v___x_1591_ = lean_box(0);
v_tag_1592_ = 1;
struct lean_results_1 _res = {v___x_1591_, v_tag_1592_};
return _res;
}
}
else
{
lean_object* v_githash_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; 
lean_dec_ref(v___y_1567_);
v_githash_1593_ = lean_ctor_get(v___y_1568_, 1);
lean_inc_ref(v_githash_1593_);
lean_dec_ref(v___y_1568_);
v___x_1594_ = lean_string_utf8_byte_size(v_githash_1593_);
lean_dec_ref(v_githash_1593_);
v___x_1595_ = lean_nat_dec_eq(v___x_1594_, v___x_1581_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; uint8_t v___x_1597_; uint8_t v___x_1598_; 
v___x_1596_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1597_ = l_System_FilePath_pathExists(v___x_1579_);
lean_dec_ref(v___x_1579_);
v___x_1598_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1598_ == 0)
{
v___y_1561_ = v___y_1570_;
v___y_1562_ = v___y_1569_;
v_a_1563_ = v___x_1597_;
goto v___jp_1560_;
}
else
{
lean_object* v___x_1599_; size_t v___x_1600_; size_t v___x_1601_; lean_object* v___y_1602_; uint8_t v___y_1603_; 
v___x_1599_ = lean_box(0);
v___x_1600_ = ((size_t)0ULL);
v___x_1601_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1596_, v___x_1600_, v___x_1601_, v___x_1599_, v___y_1570_);
v___y_1602_ = _res.v0;
v___y_1603_ = _res.v1;
}
if (v___y_1603_ == 0)
{
lean_dec(v___y_1602_);
v___y_1561_ = v___y_1570_;
v___y_1562_ = v___y_1569_;
v_a_1563_ = v___x_1597_;
goto v___jp_1560_;
}
else
{
lean_dec(v___y_1569_);
lean_dec_ref(v_env_1527_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1602_, v___y_1603_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_1579_);
v___y_1556_ = v___y_1569_;
v___y_1557_ = v___y_1570_;
goto v___jp_1555_;
}
}
}
else
{
lean_object* v_a_1604_; lean_object* v___x_1605_; uint8_t v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; uint8_t v_tag_1610_; 
lean_dec(v___y_1569_);
lean_dec_ref(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec_ref(v_env_1527_);
lean_dec_ref(v_dir_1523_);
v_a_1604_ = lean_ctor_get(v___x_1577_, 0);
lean_inc(v_a_1604_);
lean_dec_ref_known(v___x_1577_, 1);
v___x_1605_ = lean_io_error_to_string(v_a_1604_);
v___x_1606_ = 3;
v___x_1607_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1607_, 0, v___x_1605_);
lean_ctor_set_uint8(v___x_1607_, sizeof(void*)*1, v___x_1606_);
lean_inc_ref(v___y_1570_);
v___x_1608_ = lean_apply_2(v___y_1570_, v___x_1607_, lean_box(0));
v___x_1609_ = lean_box(0);
v_tag_1610_ = 1;
struct lean_results_1 _res = {v___x_1609_, v_tag_1610_};
return _res;
}
}
else
{
lean_object* v_a_1611_; lean_object* v___x_1612_; uint8_t v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; uint8_t v_tag_1617_; 
lean_dec(v___y_1569_);
lean_dec_ref(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec_ref(v_env_1527_);
lean_dec_ref(v_dir_1523_);
v_a_1611_ = lean_ctor_get(v___x_1574_, 0);
lean_inc(v_a_1611_);
lean_dec_ref_known(v___x_1574_, 1);
v___x_1612_ = lean_io_error_to_string(v_a_1611_);
v___x_1613_ = 3;
v___x_1614_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1614_, 0, v___x_1612_);
lean_ctor_set_uint8(v___x_1614_, sizeof(void*)*1, v___x_1613_);
lean_inc_ref(v___y_1570_);
v___x_1615_ = lean_apply_2(v___y_1570_, v___x_1614_, lean_box(0));
v___x_1616_ = lean_box(0);
v_tag_1617_ = 1;
struct lean_results_1 _res = {v___x_1616_, v_tag_1617_};
return _res;
}
}
v___jp_1618_:
{
lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1623_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__11));
lean_inc_ref(v___y_1621_);
v___x_1624_ = lean_apply_2(v___y_1621_, v___x_1623_, lean_box(0));
v___y_1567_ = v___y_1619_;
v___y_1568_ = v___y_1620_;
v___y_1569_ = v___y_1622_;
v___y_1570_ = v___y_1621_;
goto v___jp_1566_;
}
v___jp_1625_:
{
lean_object* v___x_1630_; uint8_t v___x_1631_; 
v___x_1630_ = l_Lake_Git_upstreamBranch;
v___x_1631_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__12);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1632_ = lean_unsigned_to_nat(0u);
v___x_1633_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_dir_1523_);
v___x_1634_ = l_Lake_GitRepo_checkoutBranch(v___x_1630_, v_dir_1523_, v___x_1633_);
if (lean_ptr_tag(v___x_1634_) == 0)
{
lean_object* v_a_1635_; lean_object* v___x_1636_; uint8_t v___x_1637_; 
v_a_1635_ = lean_ctor_get(v___x_1634_, 1);
lean_inc(v_a_1635_);
lean_dec_ref_known(v___x_1634_, 2);
v___x_1636_ = lean_array_get_size(v_a_1635_);
v___x_1637_ = lean_nat_dec_lt(v___x_1632_, v___x_1636_);
if (v___x_1637_ == 0)
{
lean_dec(v_a_1635_);
v___y_1567_ = v___y_1626_;
v___y_1568_ = v___y_1627_;
v___y_1569_ = v___y_1629_;
v___y_1570_ = v___y_1628_;
goto v___jp_1566_;
}
else
{
lean_object* v___x_1638_; size_t v___x_1639_; size_t v___x_1640_; lean_object* v___y_1641_; uint8_t v___y_1642_; 
v___x_1638_ = lean_box(0);
v___x_1639_ = ((size_t)0ULL);
v___x_1640_ = lean_usize_of_nat(v___x_1636_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1635_, v___x_1639_, v___x_1640_, v___x_1638_, v___y_1628_);
v___y_1641_ = _res.v0;
v___y_1642_ = _res.v1;
}
lean_dec(v_a_1635_);
lean_dec(v___y_1641_);
if (v___y_1642_ == 0)
{
v___y_1567_ = v___y_1626_;
v___y_1568_ = v___y_1627_;
v___y_1569_ = v___y_1629_;
v___y_1570_ = v___y_1628_;
goto v___jp_1566_;
}
else
{
v___y_1619_ = v___y_1626_;
v___y_1620_ = v___y_1627_;
v___y_1621_ = v___y_1628_;
v___y_1622_ = v___y_1629_;
goto v___jp_1618_;
}
}
}
else
{
lean_object* v_a_1643_; lean_object* v___x_1644_; uint8_t v___x_1645_; 
v_a_1643_ = lean_ctor_get(v___x_1634_, 1);
lean_inc(v_a_1643_);
lean_dec_ref_known(v___x_1634_, 2);
v___x_1644_ = lean_array_get_size(v_a_1643_);
v___x_1645_ = lean_nat_dec_lt(v___x_1632_, v___x_1644_);
if (v___x_1645_ == 0)
{
lean_dec(v_a_1643_);
v___y_1619_ = v___y_1626_;
v___y_1620_ = v___y_1627_;
v___y_1621_ = v___y_1628_;
v___y_1622_ = v___y_1629_;
goto v___jp_1618_;
}
else
{
lean_object* v___x_1646_; size_t v___x_1647_; size_t v___x_1648_; lean_object* v___y_1649_; uint8_t v___y_1650_; 
v___x_1646_ = lean_box(0);
v___x_1647_ = ((size_t)0ULL);
v___x_1648_ = lean_usize_of_nat(v___x_1644_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1643_, v___x_1647_, v___x_1648_, v___x_1646_, v___y_1628_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
lean_dec(v_a_1643_);
lean_dec(v___y_1649_);
v___y_1619_ = v___y_1626_;
v___y_1620_ = v___y_1627_;
v___y_1621_ = v___y_1628_;
v___y_1622_ = v___y_1629_;
goto v___jp_1618_;
}
}
}
else
{
v___y_1567_ = v___y_1626_;
v___y_1568_ = v___y_1627_;
v___y_1569_ = v___y_1629_;
v___y_1570_ = v___y_1628_;
goto v___jp_1566_;
}
}
v___jp_1651_:
{
if (v_a_1656_ == 0)
{
lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1657_ = lean_unsigned_to_nat(0u);
v___x_1658_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_dir_1523_);
v___x_1659_ = l_Lake_GitRepo_quietInit(v_dir_1523_, v___x_1658_);
if (lean_ptr_tag(v___x_1659_) == 0)
{
lean_object* v_a_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
v_a_1660_ = lean_ctor_get(v___x_1659_, 1);
lean_inc(v_a_1660_);
lean_dec_ref_known(v___x_1659_, 2);
v___x_1661_ = lean_array_get_size(v_a_1660_);
v___x_1662_ = lean_nat_dec_lt(v___x_1657_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_dec(v_a_1660_);
v___y_1626_ = v___y_1652_;
v___y_1627_ = v___y_1653_;
v___y_1628_ = v___y_1654_;
v___y_1629_ = v___y_1655_;
goto v___jp_1625_;
}
else
{
lean_object* v___x_1663_; size_t v___x_1664_; size_t v___x_1665_; lean_object* v___y_1666_; uint8_t v___y_1667_; 
v___x_1663_ = lean_box(0);
v___x_1664_ = ((size_t)0ULL);
v___x_1665_ = lean_usize_of_nat(v___x_1661_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1660_, v___x_1664_, v___x_1665_, v___x_1663_, v___y_1654_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
lean_dec(v_a_1660_);
lean_dec(v___y_1666_);
if (v___y_1667_ == 0)
{
v___y_1626_ = v___y_1652_;
v___y_1627_ = v___y_1653_;
v___y_1628_ = v___y_1654_;
v___y_1629_ = v___y_1655_;
goto v___jp_1625_;
}
else
{
v___y_1619_ = v___y_1652_;
v___y_1620_ = v___y_1653_;
v___y_1621_ = v___y_1654_;
v___y_1622_ = v___y_1655_;
goto v___jp_1618_;
}
}
}
else
{
lean_object* v_a_1668_; lean_object* v___x_1669_; uint8_t v___x_1670_; 
v_a_1668_ = lean_ctor_get(v___x_1659_, 1);
lean_inc(v_a_1668_);
lean_dec_ref_known(v___x_1659_, 2);
v___x_1669_ = lean_array_get_size(v_a_1668_);
v___x_1670_ = lean_nat_dec_lt(v___x_1657_, v___x_1669_);
if (v___x_1670_ == 0)
{
lean_dec(v_a_1668_);
v___y_1619_ = v___y_1652_;
v___y_1620_ = v___y_1653_;
v___y_1621_ = v___y_1654_;
v___y_1622_ = v___y_1655_;
goto v___jp_1618_;
}
else
{
lean_object* v___x_1671_; size_t v___x_1672_; size_t v___x_1673_; lean_object* v___y_1674_; uint8_t v___y_1675_; 
v___x_1671_ = lean_box(0);
v___x_1672_ = ((size_t)0ULL);
v___x_1673_ = lean_usize_of_nat(v___x_1669_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1668_, v___x_1672_, v___x_1673_, v___x_1671_, v___y_1654_);
v___y_1674_ = _res.v0;
v___y_1675_ = _res.v1;
}
lean_dec(v_a_1668_);
lean_dec(v___y_1674_);
v___y_1619_ = v___y_1652_;
v___y_1620_ = v___y_1653_;
v___y_1621_ = v___y_1654_;
v___y_1622_ = v___y_1655_;
goto v___jp_1618_;
}
}
}
else
{
v___y_1567_ = v___y_1652_;
v___y_1568_ = v___y_1653_;
v___y_1569_ = v___y_1655_;
v___y_1570_ = v___y_1654_;
goto v___jp_1566_;
}
}
v___jp_1676_:
{
lean_object* v___x_1681_; uint8_t v___x_1682_; uint8_t v___x_1683_; 
v___x_1681_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_dir_1523_);
v___x_1682_ = l_Lake_GitRepo_insideWorkTree(v_dir_1523_);
v___x_1683_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1683_ == 0)
{
v___y_1652_ = v___y_1677_;
v___y_1653_ = v___y_1678_;
v___y_1654_ = v___y_1680_;
v___y_1655_ = v___y_1679_;
v_a_1656_ = v___x_1682_;
goto v___jp_1651_;
}
else
{
lean_object* v___x_1684_; size_t v___x_1685_; size_t v___x_1686_; lean_object* v___y_1687_; uint8_t v___y_1688_; 
v___x_1684_ = lean_box(0);
v___x_1685_ = ((size_t)0ULL);
v___x_1686_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1681_, v___x_1685_, v___x_1686_, v___x_1684_, v___y_1680_);
v___y_1687_ = _res.v0;
v___y_1688_ = _res.v1;
}
if (v___y_1688_ == 0)
{
lean_dec(v___y_1687_);
v___y_1652_ = v___y_1677_;
v___y_1653_ = v___y_1678_;
v___y_1654_ = v___y_1680_;
v___y_1655_ = v___y_1679_;
v_a_1656_ = v___x_1682_;
goto v___jp_1651_;
}
else
{
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec_ref(v_env_1527_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1687_, v___y_1688_};
return _res;
}
}
}
v___jp_1689_:
{
lean_object* v___y_1696_; uint8_t v___y_1697_; 
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1693_, v___y_1695_);
v___y_1696_ = _res.v0;
v___y_1697_ = _res.v1;
}
lean_dec_ref(v___y_1695_);
lean_dec_ref(v___y_1693_);
if (v___y_1697_ == 0)
{
lean_dec(v___y_1696_);
v___y_1677_ = v___y_1690_;
v___y_1678_ = v___y_1691_;
v___y_1679_ = v___y_1692_;
v___y_1680_ = v___y_1694_;
goto v___jp_1676_;
}
else
{
lean_object* v___x_1698_; uint8_t v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; uint8_t v_tag_1703_; 
lean_dec(v___y_1692_);
lean_dec_ref(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec_ref(v_env_1527_);
lean_dec_ref(v_dir_1523_);
v___x_1698_ = lean_io_error_to_string(v___y_1696_);
v___x_1699_ = 3;
v___x_1700_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1700_, 0, v___x_1698_);
lean_ctor_set_uint8(v___x_1700_, sizeof(void*)*1, v___x_1699_);
lean_inc_ref(v___y_1694_);
v___x_1701_ = lean_apply_2(v___y_1694_, v___x_1700_, lean_box(0));
v___x_1702_ = lean_box(0);
v_tag_1703_ = 1;
struct lean_results_1 _res = {v___x_1702_, v_tag_1703_};
return _res;
}
}
v___jp_1704_:
{
if (v_a_1710_ == 0)
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1711_ = lean_box(v_tmp_1525_);
v___x_1712_ = lean_obj_tag_nat(v___x_1711_);
lean_dec(v___x_1711_);
v___x_1713_ = lean_unsigned_to_nat(4u);
v___x_1714_ = lean_nat_dec_eq(v___x_1712_, v___x_1713_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1715_ = l___private_Lake_CLI_Init_0__Lake_dotlessName(v_name_1524_);
v___x_1716_ = l___private_Lake_CLI_Init_0__Lake_readmeFileContents(v___x_1715_);
lean_dec_ref(v___x_1715_);
v___y_1690_ = v___y_1705_;
v___y_1691_ = v___y_1706_;
v___y_1692_ = v___y_1707_;
v___y_1693_ = v___y_1708_;
v___y_1694_ = v___y_1709_;
v___y_1695_ = v___x_1716_;
goto v___jp_1689_;
}
else
{
lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1717_ = l___private_Lake_CLI_Init_0__Lake_dotlessName(v_name_1524_);
v___x_1718_ = l___private_Lake_CLI_Init_0__Lake_mathReadmeFileContents(v___x_1717_);
lean_dec_ref(v___x_1717_);
v___y_1690_ = v___y_1705_;
v___y_1691_ = v___y_1706_;
v___y_1692_ = v___y_1707_;
v___y_1693_ = v___y_1708_;
v___y_1694_ = v___y_1709_;
v___y_1695_ = v___x_1718_;
goto v___jp_1689_;
}
}
else
{
lean_dec_ref(v___y_1708_);
lean_dec(v_name_1524_);
v___y_1677_ = v___y_1705_;
v___y_1678_ = v___y_1706_;
v___y_1679_ = v___y_1707_;
v___y_1680_ = v___y_1709_;
goto v___jp_1676_;
}
}
v___jp_1719_:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; uint8_t v___x_1727_; uint8_t v___x_1728_; 
v___x_1724_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__13));
lean_inc_ref(v_dir_1523_);
v___x_1725_ = l_Lake_joinRelative(v_dir_1523_, v___x_1724_);
v___x_1726_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1727_ = l_System_FilePath_pathExists(v___x_1725_);
v___x_1728_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1728_ == 0)
{
v___y_1705_ = v___y_1720_;
v___y_1706_ = v___y_1721_;
v___y_1707_ = v___y_1722_;
v___y_1708_ = v___x_1725_;
v___y_1709_ = v___y_1723_;
v_a_1710_ = v___x_1727_;
goto v___jp_1704_;
}
else
{
lean_object* v___x_1729_; size_t v___x_1730_; size_t v___x_1731_; lean_object* v___y_1732_; uint8_t v___y_1733_; 
v___x_1729_ = lean_box(0);
v___x_1730_ = ((size_t)0ULL);
v___x_1731_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1726_, v___x_1730_, v___x_1731_, v___x_1729_, v___y_1723_);
v___y_1732_ = _res.v0;
v___y_1733_ = _res.v1;
}
if (v___y_1733_ == 0)
{
lean_dec(v___y_1732_);
v___y_1705_ = v___y_1720_;
v___y_1706_ = v___y_1721_;
v___y_1707_ = v___y_1722_;
v___y_1708_ = v___x_1725_;
v___y_1709_ = v___y_1723_;
v_a_1710_ = v___x_1727_;
goto v___jp_1704_;
}
else
{
lean_dec_ref(v___x_1725_);
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec_ref(v___y_1720_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1732_, v___y_1733_};
return _res;
}
}
}
v___jp_1734_:
{
if (v_a_1741_ == 0)
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; uint8_t v___x_1745_; 
v___x_1742_ = lean_box(v_tmp_1525_);
v___x_1743_ = lean_obj_tag_nat(v___x_1742_);
lean_dec(v___x_1742_);
v___x_1744_ = lean_unsigned_to_nat(1u);
v___x_1745_ = lean_nat_dec_eq(v___x_1743_, v___x_1744_);
if (v___x_1745_ == 0)
{
lean_object* v___x_1746_; lean_object* v___y_1747_; uint8_t v___y_1748_; 
v___x_1746_ = l___private_Lake_CLI_Init_0__Lake_mainFileContents(v___y_1740_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1738_, v___x_1746_);
v___y_1747_ = _res.v0;
v___y_1748_ = _res.v1;
}
lean_dec_ref(v___x_1746_);
lean_dec_ref(v___y_1738_);
if (v___y_1748_ == 0)
{
lean_dec(v___y_1747_);
v___y_1720_ = v___y_1735_;
v___y_1721_ = v___y_1737_;
v___y_1722_ = v___y_1739_;
v___y_1723_ = v___y_1736_;
goto v___jp_1719_;
}
else
{
lean_object* v___x_1749_; uint8_t v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; uint8_t v_tag_1754_; 
lean_dec(v___y_1739_);
lean_dec_ref(v___y_1737_);
lean_dec_ref(v___y_1735_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
v___x_1749_ = lean_io_error_to_string(v___y_1747_);
v___x_1750_ = 3;
v___x_1751_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1751_, 0, v___x_1749_);
lean_ctor_set_uint8(v___x_1751_, sizeof(void*)*1, v___x_1750_);
lean_inc_ref(v___y_1736_);
v___x_1752_ = lean_apply_2(v___y_1736_, v___x_1751_, lean_box(0));
v___x_1753_ = lean_box(0);
v_tag_1754_ = 1;
struct lean_results_1 _res = {v___x_1753_, v_tag_1754_};
return _res;
}
}
else
{
lean_object* v___x_1755_; lean_object* v___y_1756_; uint8_t v___y_1757_; 
lean_dec(v___y_1740_);
v___x_1755_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_exeFileContents___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1738_, v___x_1755_);
v___y_1756_ = _res.v0;
v___y_1757_ = _res.v1;
}
lean_dec_ref(v___y_1738_);
if (v___y_1757_ == 0)
{
lean_dec(v___y_1756_);
v___y_1720_ = v___y_1735_;
v___y_1721_ = v___y_1737_;
v___y_1722_ = v___y_1739_;
v___y_1723_ = v___y_1736_;
goto v___jp_1719_;
}
else
{
lean_object* v___x_1758_; uint8_t v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; uint8_t v_tag_1763_; 
lean_dec(v___y_1739_);
lean_dec_ref(v___y_1737_);
lean_dec_ref(v___y_1735_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
v___x_1758_ = lean_io_error_to_string(v___y_1756_);
v___x_1759_ = 3;
v___x_1760_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1760_, 0, v___x_1758_);
lean_ctor_set_uint8(v___x_1760_, sizeof(void*)*1, v___x_1759_);
lean_inc_ref(v___y_1736_);
v___x_1761_ = lean_apply_2(v___y_1736_, v___x_1760_, lean_box(0));
v___x_1762_ = lean_box(0);
v_tag_1763_ = 1;
struct lean_results_1 _res = {v___x_1762_, v_tag_1763_};
return _res;
}
}
}
else
{
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1738_);
v___y_1720_ = v___y_1735_;
v___y_1721_ = v___y_1737_;
v___y_1722_ = v___y_1739_;
v___y_1723_ = v___y_1736_;
goto v___jp_1719_;
}
}
v___jp_1764_:
{
lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; uint8_t v___x_1773_; uint8_t v___x_1774_; 
v___x_1770_ = l___private_Lake_CLI_Init_0__Lake_mainFileName;
lean_inc_ref(v_dir_1523_);
v___x_1771_ = l_Lake_joinRelative(v_dir_1523_, v___x_1770_);
v___x_1772_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1773_ = l_System_FilePath_pathExists(v___x_1771_);
v___x_1774_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1774_ == 0)
{
v___y_1735_ = v___y_1766_;
v___y_1736_ = v___y_1765_;
v___y_1737_ = v___y_1767_;
v___y_1738_ = v___x_1771_;
v___y_1739_ = v___y_1768_;
v___y_1740_ = v___y_1769_;
v_a_1741_ = v___x_1773_;
goto v___jp_1734_;
}
else
{
lean_object* v___x_1775_; size_t v___x_1776_; size_t v___x_1777_; lean_object* v___y_1778_; uint8_t v___y_1779_; 
v___x_1775_ = lean_box(0);
v___x_1776_ = ((size_t)0ULL);
v___x_1777_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1772_, v___x_1776_, v___x_1777_, v___x_1775_, v___y_1765_);
v___y_1778_ = _res.v0;
v___y_1779_ = _res.v1;
}
if (v___y_1779_ == 0)
{
lean_dec(v___y_1778_);
v___y_1735_ = v___y_1766_;
v___y_1736_ = v___y_1765_;
v___y_1737_ = v___y_1767_;
v___y_1738_ = v___x_1771_;
v___y_1739_ = v___y_1768_;
v___y_1740_ = v___y_1769_;
v_a_1741_ = v___x_1773_;
goto v___jp_1734_;
}
else
{
lean_dec_ref(v___x_1771_);
lean_dec(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1778_, v___y_1779_};
return _res;
}
}
}
v___jp_1780_:
{
switch(v_tmp_1525_)
{
case 0:
{
v___y_1765_ = v___y_1785_;
v___y_1766_ = v___y_1781_;
v___y_1767_ = v___y_1782_;
v___y_1768_ = v___y_1783_;
v___y_1769_ = v___y_1784_;
goto v___jp_1764_;
}
case 1:
{
v___y_1765_ = v___y_1785_;
v___y_1766_ = v___y_1781_;
v___y_1767_ = v___y_1782_;
v___y_1768_ = v___y_1783_;
v___y_1769_ = v___y_1784_;
goto v___jp_1764_;
}
default: 
{
lean_dec(v___y_1784_);
v___y_1720_ = v___y_1781_;
v___y_1721_ = v___y_1782_;
v___y_1722_ = v___y_1783_;
v___y_1723_ = v___y_1785_;
goto v___jp_1719_;
}
}
}
v___jp_1786_:
{
lean_object* v___y_1794_; uint8_t v___y_1795_; 
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1788_, v___y_1793_);
v___y_1794_ = _res.v0;
v___y_1795_ = _res.v1;
}
lean_dec_ref(v___y_1793_);
lean_dec_ref(v___y_1788_);
if (v___y_1795_ == 0)
{
lean_dec(v___y_1794_);
v___y_1781_ = v___y_1787_;
v___y_1782_ = v___y_1789_;
v___y_1783_ = v___y_1790_;
v___y_1784_ = v___y_1791_;
v___y_1785_ = v___y_1792_;
goto v___jp_1780_;
}
else
{
lean_object* v___x_1796_; uint8_t v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; uint8_t v_tag_1801_; 
lean_dec(v___y_1791_);
lean_dec(v___y_1790_);
lean_dec_ref(v___y_1789_);
lean_dec_ref(v___y_1787_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
v___x_1796_ = lean_io_error_to_string(v___y_1794_);
v___x_1797_ = 3;
v___x_1798_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1798_, 0, v___x_1796_);
lean_ctor_set_uint8(v___x_1798_, sizeof(void*)*1, v___x_1797_);
lean_inc_ref(v___y_1792_);
v___x_1799_ = lean_apply_2(v___y_1792_, v___x_1798_, lean_box(0));
v___x_1800_ = lean_box(0);
v_tag_1801_ = 1;
struct lean_results_1 _res = {v___x_1800_, v_tag_1801_};
return _res;
}
}
v___jp_1802_:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; uint8_t v___x_1812_; 
v___x_1809_ = lean_box(v_tmp_1525_);
v___x_1810_ = lean_obj_tag_nat(v___x_1809_);
lean_dec(v___x_1809_);
v___x_1811_ = lean_unsigned_to_nat(4u);
v___x_1812_ = lean_nat_dec_eq(v___x_1810_, v___x_1811_);
if (v___x_1812_ == 0)
{
uint8_t v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1813_ = 1;
lean_inc_n(v___y_1807_, 2);
v___x_1814_ = l_Lean_Name_toString(v___y_1807_, v___x_1813_);
v___x_1815_ = l___private_Lake_CLI_Init_0__Lake_libRootFileContents(v___x_1814_, v___y_1807_);
lean_dec_ref(v___x_1814_);
v___y_1787_ = v___y_1803_;
v___y_1788_ = v___y_1804_;
v___y_1789_ = v___y_1805_;
v___y_1790_ = v___y_1806_;
v___y_1791_ = v___y_1807_;
v___y_1792_ = v___y_1808_;
v___y_1793_ = v___x_1815_;
goto v___jp_1786_;
}
else
{
lean_object* v___x_1816_; 
lean_inc(v___y_1807_);
v___x_1816_ = l___private_Lake_CLI_Init_0__Lake_mathLibRootFileContents(v___y_1807_);
v___y_1787_ = v___y_1803_;
v___y_1788_ = v___y_1804_;
v___y_1789_ = v___y_1805_;
v___y_1790_ = v___y_1806_;
v___y_1791_ = v___y_1807_;
v___y_1792_ = v___y_1808_;
v___y_1793_ = v___x_1816_;
goto v___jp_1786_;
}
}
v___jp_1817_:
{
if (v_a_1825_ == 0)
{
lean_object* v___y_1826_; uint8_t v___y_1827_; 
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v___y_1823_);
v___y_1826_ = _res.v0;
v___y_1827_ = _res.v1;
}
if (v___y_1827_ == 0)
{
lean_object* v___x_1828_; lean_object* v___y_1829_; uint8_t v___y_1830_; 
lean_dec(v___y_1826_);
v___x_1828_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_basicFileContents___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___y_1820_, v___x_1828_);
v___y_1829_ = _res.v0;
v___y_1830_ = _res.v1;
}
lean_dec_ref(v___y_1820_);
if (v___y_1830_ == 0)
{
lean_dec(v___y_1829_);
v___y_1803_ = v___y_1818_;
v___y_1804_ = v___y_1819_;
v___y_1805_ = v___y_1821_;
v___y_1806_ = v___y_1822_;
v___y_1807_ = v___y_1824_;
v___y_1808_ = v_a_1522_;
goto v___jp_1802_;
}
else
{
lean_object* v___x_1831_; uint8_t v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; uint8_t v_tag_1836_; 
lean_dec(v___y_1824_);
lean_dec(v___y_1822_);
lean_dec_ref(v___y_1821_);
lean_dec_ref(v___y_1819_);
lean_dec_ref(v___y_1818_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
v___x_1831_ = lean_io_error_to_string(v___y_1829_);
v___x_1832_ = 3;
v___x_1833_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1833_, 0, v___x_1831_);
lean_ctor_set_uint8(v___x_1833_, sizeof(void*)*1, v___x_1832_);
lean_inc_ref(v_a_1522_);
v___x_1834_ = lean_apply_2(v_a_1522_, v___x_1833_, lean_box(0));
v___x_1835_ = lean_box(0);
v_tag_1836_ = 1;
struct lean_results_1 _res = {v___x_1835_, v_tag_1836_};
return _res;
}
}
else
{
lean_object* v___x_1837_; uint8_t v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; uint8_t v_tag_1842_; 
lean_dec(v___y_1824_);
lean_dec(v___y_1822_);
lean_dec_ref(v___y_1821_);
lean_dec_ref(v___y_1820_);
lean_dec_ref(v___y_1819_);
lean_dec_ref(v___y_1818_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
v___x_1837_ = lean_io_error_to_string(v___y_1826_);
v___x_1838_ = 3;
v___x_1839_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1839_, 0, v___x_1837_);
lean_ctor_set_uint8(v___x_1839_, sizeof(void*)*1, v___x_1838_);
lean_inc_ref(v_a_1522_);
v___x_1840_ = lean_apply_2(v_a_1522_, v___x_1839_, lean_box(0));
v___x_1841_ = lean_box(0);
v_tag_1842_ = 1;
struct lean_results_1 _res = {v___x_1841_, v_tag_1842_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1823_);
lean_dec_ref(v___y_1820_);
v___y_1803_ = v___y_1818_;
v___y_1804_ = v___y_1819_;
v___y_1805_ = v___y_1821_;
v___y_1806_ = v___y_1822_;
v___y_1807_ = v___y_1824_;
v___y_1808_ = v_a_1522_;
goto v___jp_1802_;
}
}
v___jp_1846_:
{
lean_object* v___x_1852_; lean_object* v___y_1853_; uint8_t v___y_1854_; 
lean_inc(v___y_1850_);
lean_inc(v_name_1524_);
v___x_1852_ = l___private_Lake_CLI_Init_0__Lake_InitTemplate_configFileContents(v_tmp_1525_, v_lang_1526_, v_name_1524_, v___y_1850_, v___y_1851_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_configFile_1845_, v___x_1852_);
v___y_1853_ = _res.v0;
v___y_1854_ = _res.v1;
}
lean_dec_ref(v___x_1852_);
lean_dec_ref(v_configFile_1845_);
if (v___y_1854_ == 0)
{
lean_dec(v___y_1853_);
if (lean_obj_tag(v___y_1849_) == 1)
{
lean_object* v_val_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; uint8_t v___x_1861_; uint8_t v___x_1862_; 
v_val_1855_ = lean_ctor_get(v___y_1849_, 0);
lean_inc_n(v_val_1855_, 2);
lean_dec_ref_known(v___y_1849_, 1);
v___x_1856_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeIdent___closed__0));
v___x_1857_ = l_System_FilePath_withExtension(v_val_1855_, v___x_1856_);
v___x_1858_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__14));
lean_inc_ref(v___x_1857_);
v___x_1859_ = l_Lake_joinRelative(v___x_1857_, v___x_1858_);
v___x_1860_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1861_ = l_System_FilePath_pathExists(v___x_1859_);
v___x_1862_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1862_ == 0)
{
v___y_1818_ = v___y_1847_;
v___y_1819_ = v_val_1855_;
v___y_1820_ = v___x_1859_;
v___y_1821_ = v___y_1848_;
v___y_1822_ = v___y_1851_;
v___y_1823_ = v___x_1857_;
v___y_1824_ = v___y_1850_;
v_a_1825_ = v___x_1861_;
goto v___jp_1817_;
}
else
{
lean_object* v___x_1863_; size_t v___x_1864_; size_t v___x_1865_; lean_object* v___y_1866_; uint8_t v___y_1867_; 
v___x_1863_ = lean_box(0);
v___x_1864_ = ((size_t)0ULL);
v___x_1865_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1860_, v___x_1864_, v___x_1865_, v___x_1863_, v_a_1522_);
v___y_1866_ = _res.v0;
v___y_1867_ = _res.v1;
}
if (v___y_1867_ == 0)
{
lean_dec(v___y_1866_);
v___y_1818_ = v___y_1847_;
v___y_1819_ = v_val_1855_;
v___y_1820_ = v___x_1859_;
v___y_1821_ = v___y_1848_;
v___y_1822_ = v___y_1851_;
v___y_1823_ = v___x_1857_;
v___y_1824_ = v___y_1850_;
v_a_1825_ = v___x_1861_;
goto v___jp_1817_;
}
else
{
lean_dec_ref(v___x_1859_);
lean_dec_ref(v___x_1857_);
lean_dec(v_val_1855_);
lean_dec(v___y_1851_);
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1866_, v___y_1867_};
return _res;
}
}
}
else
{
lean_dec(v___y_1849_);
v___y_1781_ = v___y_1847_;
v___y_1782_ = v___y_1848_;
v___y_1783_ = v___y_1851_;
v___y_1784_ = v___y_1850_;
v___y_1785_ = v_a_1522_;
goto v___jp_1780_;
}
}
else
{
lean_object* v___x_1868_; uint8_t v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; uint8_t v_tag_1873_; 
lean_dec(v___y_1851_);
lean_dec(v___y_1850_);
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
v___x_1868_ = lean_io_error_to_string(v___y_1853_);
v___x_1869_ = 3;
v___x_1870_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1870_, 0, v___x_1868_);
lean_ctor_set_uint8(v___x_1870_, sizeof(void*)*1, v___x_1869_);
lean_inc_ref(v_a_1522_);
v___x_1871_ = lean_apply_2(v_a_1522_, v___x_1870_, lean_box(0));
v___x_1872_ = lean_box(0);
v_tag_1873_ = 1;
struct lean_results_1 _res = {v___x_1872_, v_tag_1873_};
return _res;
}
}
v___jp_1874_:
{
lean_object* v_lean_1877_; lean_object* v_toolchain_1878_; lean_object* v___x_1879_; 
v_lean_1877_ = lean_ctor_get(v_env_1527_, 1);
v_toolchain_1878_ = lean_ctor_get(v_env_1527_, 20);
lean_inc_ref(v_toolchain_1878_);
v___x_1879_ = l_Lake_ToolchainVer_ofString(v_toolchain_1878_);
if (lean_ptr_tag(v___x_1879_) == 0)
{
lean_object* v_ver_1880_; lean_object* v___x_1881_; 
v_ver_1880_ = lean_ctor_get(v___x_1879_, 1);
lean_inc_ref(v_ver_1880_);
lean_dec_ref_known(v___x_1879_, 2);
v___x_1881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1881_, 0, v_ver_1880_);
lean_inc_ref(v_lean_1877_);
lean_inc_ref(v_toolchain_1878_);
v___y_1847_ = v_toolchain_1878_;
v___y_1848_ = v_lean_1877_;
v___y_1849_ = v_snd_1876_;
v___y_1850_ = v_fst_1875_;
v___y_1851_ = v___x_1881_;
goto v___jp_1846_;
}
else
{
lean_object* v___x_1882_; 
lean_dec_ref(v___x_1879_);
v___x_1882_ = lean_box(0);
lean_inc_ref(v_lean_1877_);
lean_inc_ref(v_toolchain_1878_);
v___y_1847_ = v_toolchain_1878_;
v___y_1848_ = v_lean_1877_;
v___y_1849_ = v_snd_1876_;
v___y_1850_ = v_fst_1875_;
v___y_1851_ = v___x_1882_;
goto v___jp_1846_;
}
}
v___jp_1883_:
{
lean_object* v___x_1884_; 
v___x_1884_ = lean_box(0);
lean_inc(v_name_1524_);
v_fst_1875_ = v_name_1524_;
v_snd_1876_ = v___x_1884_;
goto v___jp_1874_;
}
v___jp_1885_:
{
if (v_a_1888_ == 0)
{
lean_object* v___x_1889_; 
v___x_1889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1889_, 0, v___y_1886_);
v_fst_1875_ = v___y_1887_;
v_snd_1876_ = v___x_1889_;
goto v___jp_1874_;
}
else
{
lean_object* v___x_1890_; 
lean_dec_ref(v___y_1886_);
v___x_1890_ = lean_box(0);
v_fst_1875_ = v___y_1887_;
v_snd_1876_ = v___x_1890_;
goto v___jp_1874_;
}
}
v___jp_1891_:
{
lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; uint8_t v___x_1897_; 
v___x_1894_ = lean_box(v_tmp_1525_);
v___x_1895_ = lean_obj_tag_nat(v___x_1894_);
lean_dec(v___x_1894_);
v___x_1896_ = lean_unsigned_to_nat(1u);
v___x_1897_ = lean_nat_dec_eq(v___x_1895_, v___x_1896_);
if (v___x_1897_ == 0)
{
if (v_a_1893_ == 0)
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; uint8_t v___x_1901_; uint8_t v___x_1902_; 
lean_inc(v_name_1524_);
v___x_1898_ = l_Lake_toUpperCamelCase(v_name_1524_);
lean_inc(v___x_1898_);
v___x_1899_ = l_Lean_modToFilePath(v_dir_1523_, v___x_1898_, v___y_1892_);
v___x_1900_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1901_ = l_System_FilePath_pathExists(v___x_1899_);
v___x_1902_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1902_ == 0)
{
v___y_1886_ = v___x_1899_;
v___y_1887_ = v___x_1898_;
v_a_1888_ = v___x_1901_;
goto v___jp_1885_;
}
else
{
lean_object* v___x_1903_; size_t v___x_1904_; size_t v___x_1905_; lean_object* v___y_1906_; uint8_t v___y_1907_; 
v___x_1903_ = lean_box(0);
v___x_1904_ = ((size_t)0ULL);
v___x_1905_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1900_, v___x_1904_, v___x_1905_, v___x_1903_, v_a_1522_);
v___y_1906_ = _res.v0;
v___y_1907_ = _res.v1;
}
if (v___y_1907_ == 0)
{
lean_dec(v___y_1906_);
v___y_1886_ = v___x_1899_;
v___y_1887_ = v___x_1898_;
v_a_1888_ = v___x_1901_;
goto v___jp_1885_;
}
else
{
lean_dec_ref(v___x_1899_);
lean_dec(v___x_1898_);
lean_dec_ref(v_configFile_1845_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1906_, v___y_1907_};
return _res;
}
}
}
else
{
goto v___jp_1883_;
}
}
else
{
goto v___jp_1883_;
}
}
v___jp_1908_:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; uint8_t v___x_1912_; uint8_t v___x_1913_; 
v___x_1909_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__15));
lean_inc(v_name_1524_);
v___x_1910_ = l_Lean_modToFilePath(v_dir_1523_, v_name_1524_, v___x_1909_);
v___x_1911_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
v___x_1912_ = l_System_FilePath_pathExists(v___x_1910_);
lean_dec_ref(v___x_1910_);
v___x_1913_ = lean_uint8_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__8);
if (v___x_1913_ == 0)
{
v___y_1892_ = v___x_1909_;
v_a_1893_ = v___x_1912_;
goto v___jp_1891_;
}
else
{
lean_object* v___x_1914_; size_t v___x_1915_; size_t v___x_1916_; lean_object* v___y_1917_; uint8_t v___y_1918_; 
v___x_1914_ = lean_box(0);
v___x_1915_ = ((size_t)0ULL);
v___x_1916_ = lean_usize_once(&l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9, &l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9_once, _init_l___private_Lake_CLI_Init_0__Lake_initPkg___closed__9);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v___x_1911_, v___x_1915_, v___x_1916_, v___x_1914_, v_a_1522_);
v___y_1917_ = _res.v0;
v___y_1918_ = _res.v1;
}
if (v___y_1918_ == 0)
{
lean_dec(v___y_1917_);
v___y_1892_ = v___x_1909_;
v_a_1893_ = v___x_1912_;
goto v___jp_1891_;
}
else
{
lean_dec_ref(v_configFile_1845_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1917_, v___y_1918_};
return _res;
}
}
}
v___jp_1919_:
{
if (v_a_1920_ == 0)
{
lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; 
v___x_1921_ = lean_unsigned_to_nat(0u);
v___x_1922_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_dir_1523_);
v___x_1923_ = l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow(v_dir_1523_, v_tmp_1525_, v___x_1922_);
if (lean_ptr_tag(v___x_1923_) == 0)
{
lean_object* v_a_1924_; lean_object* v___x_1925_; uint8_t v___x_1926_; 
v_a_1924_ = lean_ctor_get(v___x_1923_, 1);
lean_inc(v_a_1924_);
lean_dec_ref_known(v___x_1923_, 2);
v___x_1925_ = lean_array_get_size(v_a_1924_);
v___x_1926_ = lean_nat_dec_lt(v___x_1921_, v___x_1925_);
if (v___x_1926_ == 0)
{
lean_dec(v_a_1924_);
goto v___jp_1908_;
}
else
{
lean_object* v___x_1927_; size_t v___x_1928_; size_t v___x_1929_; lean_object* v___y_1930_; uint8_t v___y_1931_; 
v___x_1927_ = lean_box(0);
v___x_1928_ = ((size_t)0ULL);
v___x_1929_ = lean_usize_of_nat(v___x_1925_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1924_, v___x_1928_, v___x_1929_, v___x_1927_, v_a_1522_);
v___y_1930_ = _res.v0;
v___y_1931_ = _res.v1;
}
lean_dec(v_a_1924_);
if (v___y_1931_ == 0)
{
lean_dec(v___y_1930_);
goto v___jp_1908_;
}
else
{
lean_dec_ref(v_configFile_1845_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
struct lean_results_1 _res = {v___y_1930_, v___y_1931_};
return _res;
}
}
}
else
{
lean_object* v_a_1932_; lean_object* v___x_1933_; uint8_t v___x_1934_; 
lean_dec_ref(v_configFile_1845_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
v_a_1932_ = lean_ctor_get(v___x_1923_, 1);
lean_inc(v_a_1932_);
lean_dec_ref_known(v___x_1923_, 2);
v___x_1933_ = lean_array_get_size(v_a_1932_);
v___x_1934_ = lean_nat_dec_lt(v___x_1921_, v___x_1933_);
if (v___x_1934_ == 0)
{
lean_object* v___x_1935_; uint8_t v_tag_1936_; 
lean_dec(v_a_1932_);
v___x_1935_ = lean_box(0);
v_tag_1936_ = 1;
struct lean_results_1 _res = {v___x_1935_, v_tag_1936_};
return _res;
}
else
{
lean_object* v___x_1937_; size_t v___x_1938_; size_t v___x_1939_; lean_object* v___y_1940_; uint8_t v___y_1941_; 
v___x_1937_ = lean_box(0);
v___x_1938_ = ((size_t)0ULL);
v___x_1939_ = lean_usize_of_nat(v___x_1933_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_1932_, v___x_1938_, v___x_1939_, v___x_1937_, v_a_1522_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
lean_dec(v_a_1932_);
if (v___y_1941_ == 0)
{
uint8_t v_tag_1942_; 
lean_dec(v___y_1940_);
v_tag_1942_ = 1;
struct lean_results_1 _res = {v___x_1937_, v_tag_1942_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1940_, v___y_1941_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; uint8_t v_tag_1946_; 
lean_dec_ref(v_configFile_1845_);
lean_dec_ref(v_env_1527_);
lean_dec(v_name_1524_);
lean_dec_ref(v_dir_1523_);
v___x_1943_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__17));
lean_inc_ref(v_a_1522_);
v___x_1944_ = lean_apply_2(v_a_1522_, v___x_1943_, lean_box(0));
v___x_1945_ = lean_box(0);
v_tag_1946_ = 1;
struct lean_results_1 _res = {v___x_1945_, v_tag_1946_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Init_0__Lake_initPkg___at___00Lake_init_spec__0___boxed(lean_object* v_a_1955_, lean_object* v_dir_1956_, lean_object* v_name_1957_, lean_object* v_tmp_1958_, lean_object* v_lang_1959_, lean_object* v_env_1960_, lean_object* v_offline_1961_, lean_object* v_a_1962_){
_start:
{
uint8_t v_tmp_boxed_1963_; uint8_t v_lang_boxed_1964_; uint8_t v_offline_boxed_1965_; lean_object* v_res_1966_; 
v_tmp_boxed_1963_ = lean_unbox(v_tmp_1958_);
v_lang_boxed_1964_ = lean_unbox(v_lang_1959_);
v_offline_boxed_1965_ = lean_unbox(v_offline_1961_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Init_0__Lake_initPkg___at___00Lake_init_spec__0(v_a_1955_, v_dir_1956_, v_name_1957_, v_tmp_boxed_1963_, v_lang_boxed_1964_, v_env_1960_, v_offline_boxed_1965_);
v_res_1966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1966_, 0, _res.v0);
}
lean_dec_ref(v_a_1955_);
return v_res_1966_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_init(lean_object* v_name_1968_, uint8_t v_tmp_1969_, uint8_t v_lang_1970_, lean_object* v_env_1971_, lean_object* v_cwd_1972_, uint8_t v_offline_1973_, lean_object* v_a_1974_){
_start:
{
lean_object* v___y_1977_; lean_object* v_a_1990_; lean_object* v___x_2020_; uint8_t v___x_2021_; 
v___x_2020_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_escapeName_x21___closed__4));
v___x_2021_ = lean_string_dec_eq(v_name_1968_, v___x_2020_);
if (v___x_2021_ == 0)
{
v_a_1990_ = v_name_1968_;
goto v___jp_1989_;
}
else
{
lean_object* v___x_2022_; 
lean_dec_ref(v_name_1968_);
lean_inc_ref(v_cwd_1972_);
v___x_2022_ = lean_io_realpath(v_cwd_1972_);
if (lean_ptr_tag(v___x_2022_) == 0)
{
lean_object* v_a_2023_; lean_object* v___x_2024_; 
v_a_2023_ = lean_ctor_get(v___x_2022_, 0);
lean_inc_n(v_a_2023_, 2);
lean_dec_ref_known(v___x_2022_, 1);
v___x_2024_ = l_System_FilePath_fileName(v_a_2023_);
if (!lean_is_scalar(v___x_2024_))
{
lean_object* v_val_2034_; 
lean_dec(v_a_2023_);
v_val_2034_ = lean_ctor_get(v___x_2024_, 0);
lean_inc(v_val_2034_);
lean_dec_ref_known(v___x_2024_, 1);
v_a_1990_ = v_val_2034_;
goto v___jp_1989_;
}
else
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; uint8_t v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; uint8_t v_tag_2033_; 
lean_dec_ref(v_cwd_1972_);
lean_dec_ref(v_env_1971_);
v___x_2025_ = ((lean_object*)(l_Lake_init___closed__0));
v___x_2026_ = lean_string_append(v___x_2025_, v_a_2023_);
lean_dec(v_a_2023_);
v___x_2027_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_createLeanActionWorkflow___closed__6));
v___x_2028_ = lean_string_append(v___x_2026_, v___x_2027_);
v___x_2029_ = 3;
v___x_2030_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2030_, 0, v___x_2028_);
lean_ctor_set_uint8(v___x_2030_, sizeof(void*)*1, v___x_2029_);
lean_inc_ref(v_a_1974_);
v___x_2031_ = lean_apply_2(v_a_1974_, v___x_2030_, lean_box(0));
v___x_2032_ = lean_box(0);
v_tag_2033_ = 1;
struct lean_results_1 _res = {v___x_2032_, v_tag_2033_};
return _res;
}
}
else
{
lean_object* v_a_2035_; lean_object* v___x_2036_; uint8_t v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; uint8_t v_tag_2041_; 
lean_dec_ref(v_cwd_1972_);
lean_dec_ref(v_env_1971_);
v_a_2035_ = lean_ctor_get(v___x_2022_, 0);
lean_inc(v_a_2035_);
lean_dec_ref_known(v___x_2022_, 1);
v___x_2036_ = lean_io_error_to_string(v_a_2035_);
v___x_2037_ = 3;
v___x_2038_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2038_, 0, v___x_2036_);
lean_ctor_set_uint8(v___x_2038_, sizeof(void*)*1, v___x_2037_);
lean_inc_ref(v_a_1974_);
v___x_2039_ = lean_apply_2(v_a_1974_, v___x_2038_, lean_box(0));
v___x_2040_ = lean_box(0);
v_tag_2041_ = 1;
struct lean_results_1 _res = {v___x_2040_, v_tag_2041_};
return _res;
}
}
v___jp_1976_:
{
lean_object* v___y_1978_; uint8_t v___y_1979_; 
lean_inc_ref(v_cwd_1972_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_cwd_1972_);
v___y_1978_ = _res.v0;
v___y_1979_ = _res.v1;
}
if (v___y_1979_ == 0)
{
lean_object* v___x_1980_; 
lean_dec(v___y_1978_);
v___x_1980_ = l_Lake_stringToLegalOrSimpleName(v___y_1977_);
return l___private_Lake_CLI_Init_0__Lake_initPkg___at___00Lake_init_spec__0(v_a_1974_, v_cwd_1972_, v___x_1980_, v_tmp_1969_, v_lang_1970_, v_env_1971_, v_offline_1973_);
}
else
{
lean_object* v___x_1983_; uint8_t v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; uint8_t v_tag_1988_; 
lean_dec_ref(v___y_1977_);
lean_dec_ref(v_cwd_1972_);
lean_dec_ref(v_env_1971_);
v___x_1983_ = lean_io_error_to_string(v___y_1978_);
v___x_1984_ = 3;
v___x_1985_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1985_, 0, v___x_1983_);
lean_ctor_set_uint8(v___x_1985_, sizeof(void*)*1, v___x_1984_);
lean_inc_ref(v_a_1974_);
v___x_1986_ = lean_apply_2(v_a_1974_, v___x_1985_, lean_box(0));
v___x_1987_ = lean_box(0);
v_tag_1988_ = 1;
struct lean_results_1 _res = {v___x_1987_, v_tag_1988_};
return _res;
}
}
v___jp_1989_:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v_str_1995_; lean_object* v_startInclusive_1996_; lean_object* v_endExclusive_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v___x_1991_ = lean_unsigned_to_nat(0u);
v___x_1992_ = lean_string_utf8_byte_size(v_a_1990_);
v___x_1993_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1993_, 0, v_a_1990_);
lean_ctor_set(v___x_1993_, 1, v___x_1991_);
lean_ctor_set(v___x_1993_, 2, v___x_1992_);
v___x_1994_ = l_String_Slice_trimAscii(v___x_1993_);
v_str_1995_ = lean_ctor_get(v___x_1994_, 0);
lean_inc_ref(v_str_1995_);
v_startInclusive_1996_ = lean_ctor_get(v___x_1994_, 1);
lean_inc(v_startInclusive_1996_);
v_endExclusive_1997_ = lean_ctor_get(v___x_1994_, 2);
lean_inc(v_endExclusive_1997_);
lean_dec_ref(v___x_1994_);
v___x_1998_ = lean_string_utf8_extract_fast(v_str_1995_, v_startInclusive_1996_, v_endExclusive_1997_);
lean_dec(v_endExclusive_1997_);
lean_dec(v_startInclusive_1996_);
lean_dec_ref(v_str_1995_);
v___x_1999_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v___x_1998_);
v___x_2000_ = l___private_Lake_CLI_Init_0__Lake_validatePkgName(v___x_1998_, v___x_1999_);
if (lean_ptr_tag(v___x_2000_) == 0)
{
lean_object* v_a_2001_; lean_object* v___x_2002_; uint8_t v___x_2003_; 
v_a_2001_ = lean_ctor_get(v___x_2000_, 1);
lean_inc(v_a_2001_);
lean_dec_ref_known(v___x_2000_, 2);
v___x_2002_ = lean_array_get_size(v_a_2001_);
v___x_2003_ = lean_nat_dec_lt(v___x_1991_, v___x_2002_);
if (v___x_2003_ == 0)
{
lean_dec(v_a_2001_);
v___y_1977_ = v___x_1998_;
goto v___jp_1976_;
}
else
{
lean_object* v___x_2004_; size_t v___x_2005_; size_t v___x_2006_; lean_object* v___y_2007_; uint8_t v___y_2008_; 
v___x_2004_ = lean_box(0);
v___x_2005_ = ((size_t)0ULL);
v___x_2006_ = lean_usize_of_nat(v___x_2002_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_2001_, v___x_2005_, v___x_2006_, v___x_2004_, v_a_1974_);
v___y_2007_ = _res.v0;
v___y_2008_ = _res.v1;
}
lean_dec(v_a_2001_);
if (v___y_2008_ == 0)
{
lean_dec(v___y_2007_);
v___y_1977_ = v___x_1998_;
goto v___jp_1976_;
}
else
{
lean_dec_ref(v___x_1998_);
lean_dec_ref(v_cwd_1972_);
lean_dec_ref(v_env_1971_);
struct lean_results_1 _res = {v___y_2007_, v___y_2008_};
return _res;
}
}
}
else
{
lean_object* v_a_2009_; lean_object* v___x_2010_; uint8_t v___x_2011_; 
lean_dec_ref(v___x_1998_);
lean_dec_ref(v_cwd_1972_);
lean_dec_ref(v_env_1971_);
v_a_2009_ = lean_ctor_get(v___x_2000_, 1);
lean_inc(v_a_2009_);
lean_dec_ref_known(v___x_2000_, 2);
v___x_2010_ = lean_array_get_size(v_a_2009_);
v___x_2011_ = lean_nat_dec_lt(v___x_1991_, v___x_2010_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2012_; uint8_t v_tag_2013_; 
lean_dec(v_a_2009_);
v___x_2012_ = lean_box(0);
v_tag_2013_ = 1;
struct lean_results_1 _res = {v___x_2012_, v_tag_2013_};
return _res;
}
else
{
lean_object* v___x_2014_; size_t v___x_2015_; size_t v___x_2016_; lean_object* v___y_2017_; uint8_t v___y_2018_; 
v___x_2014_ = lean_box(0);
v___x_2015_ = ((size_t)0ULL);
v___x_2016_ = lean_usize_of_nat(v___x_2010_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_2009_, v___x_2015_, v___x_2016_, v___x_2014_, v_a_1974_);
v___y_2017_ = _res.v0;
v___y_2018_ = _res.v1;
}
lean_dec(v_a_2009_);
if (v___y_2018_ == 0)
{
uint8_t v_tag_2019_; 
lean_dec(v___y_2017_);
v_tag_2019_ = 1;
struct lean_results_1 _res = {v___x_2014_, v_tag_2019_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2017_, v___y_2018_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_init___boxed(lean_object* v_name_2042_, lean_object* v_tmp_2043_, lean_object* v_lang_2044_, lean_object* v_env_2045_, lean_object* v_cwd_2046_, lean_object* v_offline_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_){
_start:
{
uint8_t v_tmp_boxed_2050_; uint8_t v_lang_boxed_2051_; uint8_t v_offline_boxed_2052_; lean_object* v_res_2053_; 
v_tmp_boxed_2050_ = lean_unbox(v_tmp_2043_);
v_lang_boxed_2051_ = lean_unbox(v_lang_2044_);
v_offline_boxed_2052_ = lean_unbox(v_offline_2047_);
{
struct lean_results_1 _res = l_Lake_init(v_name_2042_, v_tmp_boxed_2050_, v_lang_boxed_2051_, v_env_2045_, v_cwd_2046_, v_offline_boxed_2052_, v_a_2048_);
v_res_2053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2053_, 0, _res.v0);
}
lean_dec_ref(v_a_2048_);
return v_res_2053_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_new(lean_object* v_name_2054_, uint8_t v_tmp_2055_, uint8_t v_lang_2056_, lean_object* v_env_2057_, lean_object* v_cwd_2058_, uint8_t v_offline_2059_, lean_object* v_a_2060_){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v_str_2066_; lean_object* v_startInclusive_2067_; lean_object* v_endExclusive_2068_; lean_object* v_name_2069_; lean_object* v___x_2084_; lean_object* v___x_2085_; 
v___x_2062_ = lean_unsigned_to_nat(0u);
v___x_2063_ = lean_string_utf8_byte_size(v_name_2054_);
v___x_2064_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2064_, 0, v_name_2054_);
lean_ctor_set(v___x_2064_, 1, v___x_2062_);
lean_ctor_set(v___x_2064_, 2, v___x_2063_);
v___x_2065_ = l_String_Slice_trimAscii(v___x_2064_);
v_str_2066_ = lean_ctor_get(v___x_2065_, 0);
lean_inc_ref(v_str_2066_);
v_startInclusive_2067_ = lean_ctor_get(v___x_2065_, 1);
lean_inc(v_startInclusive_2067_);
v_endExclusive_2068_ = lean_ctor_get(v___x_2065_, 2);
lean_inc(v_endExclusive_2068_);
lean_dec_ref(v___x_2065_);
v_name_2069_ = lean_string_utf8_extract_fast(v_str_2066_, v_startInclusive_2067_, v_endExclusive_2068_);
lean_dec(v_endExclusive_2068_);
lean_dec(v_startInclusive_2067_);
lean_dec_ref(v_str_2066_);
v___x_2084_ = ((lean_object*)(l___private_Lake_CLI_Init_0__Lake_initPkg___closed__6));
lean_inc_ref(v_name_2069_);
v___x_2085_ = l___private_Lake_CLI_Init_0__Lake_validatePkgName(v_name_2069_, v___x_2084_);
if (lean_ptr_tag(v___x_2085_) == 0)
{
lean_object* v_a_2086_; lean_object* v___x_2087_; uint8_t v___x_2088_; 
v_a_2086_ = lean_ctor_get(v___x_2085_, 1);
lean_inc(v_a_2086_);
lean_dec_ref_known(v___x_2085_, 2);
v___x_2087_ = lean_array_get_size(v_a_2086_);
v___x_2088_ = lean_nat_dec_lt(v___x_2062_, v___x_2087_);
if (v___x_2088_ == 0)
{
lean_dec(v_a_2086_);
goto v___jp_2070_;
}
else
{
lean_object* v___x_2089_; size_t v___x_2090_; size_t v___x_2091_; lean_object* v___y_2092_; uint8_t v___y_2093_; 
v___x_2089_ = lean_box(0);
v___x_2090_ = ((size_t)0ULL);
v___x_2091_ = lean_usize_of_nat(v___x_2087_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_2086_, v___x_2090_, v___x_2091_, v___x_2089_, v_a_2060_);
v___y_2092_ = _res.v0;
v___y_2093_ = _res.v1;
}
lean_dec(v_a_2086_);
if (v___y_2093_ == 0)
{
lean_dec(v___y_2092_);
goto v___jp_2070_;
}
else
{
lean_dec_ref(v_name_2069_);
lean_dec_ref(v_cwd_2058_);
lean_dec_ref(v_env_2057_);
struct lean_results_1 _res = {v___y_2092_, v___y_2093_};
return _res;
}
}
}
else
{
lean_object* v_a_2094_; lean_object* v___x_2095_; uint8_t v___x_2096_; 
lean_dec_ref(v_name_2069_);
lean_dec_ref(v_cwd_2058_);
lean_dec_ref(v_env_2057_);
v_a_2094_ = lean_ctor_get(v___x_2085_, 1);
lean_inc(v_a_2094_);
lean_dec_ref_known(v___x_2085_, 2);
v___x_2095_ = lean_array_get_size(v_a_2094_);
v___x_2096_ = lean_nat_dec_lt(v___x_2062_, v___x_2095_);
if (v___x_2096_ == 0)
{
lean_object* v___x_2097_; uint8_t v_tag_2098_; 
lean_dec(v_a_2094_);
v___x_2097_ = lean_box(0);
v_tag_2098_ = 1;
struct lean_results_1 _res = {v___x_2097_, v_tag_2098_};
return _res;
}
else
{
lean_object* v___x_2099_; size_t v___x_2100_; size_t v___x_2101_; lean_object* v___y_2102_; uint8_t v___y_2103_; 
v___x_2099_ = lean_box(0);
v___x_2100_ = ((size_t)0ULL);
v___x_2101_ = lean_usize_of_nat(v___x_2095_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_CLI_Init_0__Lake_initPkg_spec__0(v_a_2094_, v___x_2100_, v___x_2101_, v___x_2099_, v_a_2060_);
v___y_2102_ = _res.v0;
v___y_2103_ = _res.v1;
}
lean_dec(v_a_2094_);
if (v___y_2103_ == 0)
{
uint8_t v_tag_2104_; 
lean_dec(v___y_2102_);
v_tag_2104_ = 1;
struct lean_results_1 _res = {v___x_2099_, v_tag_2104_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2102_, v___y_2103_};
return _res;
}
}
}
v___jp_2070_:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___y_2074_; uint8_t v___y_2075_; 
v___x_2071_ = l_Lake_stringToLegalOrSimpleName(v_name_2069_);
lean_inc(v___x_2071_);
v___x_2072_ = l___private_Lake_CLI_Init_0__Lake_dotlessName(v___x_2071_);
v___x_2073_ = l_Lake_joinRelative(v_cwd_2058_, v___x_2072_);
lean_inc_ref(v___x_2073_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v___x_2073_);
v___y_2074_ = _res.v0;
v___y_2075_ = _res.v1;
}
if (v___y_2075_ == 0)
{
lean_dec(v___y_2074_);
return l___private_Lake_CLI_Init_0__Lake_initPkg___at___00Lake_init_spec__0(v_a_2060_, v___x_2073_, v___x_2071_, v_tmp_2055_, v_lang_2056_, v_env_2057_, v_offline_2059_);
}
else
{
lean_object* v___x_2078_; uint8_t v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; uint8_t v_tag_2083_; 
lean_dec_ref(v___x_2073_);
lean_dec(v___x_2071_);
lean_dec_ref(v_env_2057_);
v___x_2078_ = lean_io_error_to_string(v___y_2074_);
v___x_2079_ = 3;
v___x_2080_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2080_, 0, v___x_2078_);
lean_ctor_set_uint8(v___x_2080_, sizeof(void*)*1, v___x_2079_);
lean_inc_ref(v_a_2060_);
v___x_2081_ = lean_apply_2(v_a_2060_, v___x_2080_, lean_box(0));
v___x_2082_ = lean_box(0);
v_tag_2083_ = 1;
struct lean_results_1 _res = {v___x_2082_, v_tag_2083_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_new___boxed(lean_object* v_name_2105_, lean_object* v_tmp_2106_, lean_object* v_lang_2107_, lean_object* v_env_2108_, lean_object* v_cwd_2109_, lean_object* v_offline_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_){
_start:
{
uint8_t v_tmp_boxed_2113_; uint8_t v_lang_boxed_2114_; uint8_t v_offline_boxed_2115_; lean_object* v_res_2116_; 
v_tmp_boxed_2113_ = lean_unbox(v_tmp_2106_);
v_lang_boxed_2114_ = lean_unbox(v_lang_2107_);
v_offline_boxed_2115_ = lean_unbox(v_offline_2110_);
{
struct lean_results_1 _res = l_Lake_new(v_name_2105_, v_tmp_boxed_2113_, v_lang_boxed_2114_, v_env_2108_, v_cwd_2109_, v_offline_boxed_2115_, v_a_2111_);
v_res_2116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2116_, 0, _res.v0);
}
lean_dec_ref(v_a_2111_);
return v_res_2116_;
}
}
lean_object* runtime_initialize_Lake_Config_Env(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Lang(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Git(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Workspace(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Modify(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_CLI_Init(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Lang(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Modify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lake_CLI_Init_0__Lake_gitignoreContents = _init_l___private_Lake_CLI_Init_0__Lake_gitignoreContents();
lean_mark_persistent(l___private_Lake_CLI_Init_0__Lake_gitignoreContents);
l___private_Lake_CLI_Init_0__Lake_mainFileName = _init_l___private_Lake_CLI_Init_0__Lake_mainFileName();
lean_mark_persistent(l___private_Lake_CLI_Init_0__Lake_mainFileName);
l_Lake_instInhabitedInitTemplate = _init_l_Lake_instInhabitedInitTemplate();
l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0___boxed__const__1 = _init_l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0___boxed__const__1();
lean_mark_persistent(l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0___boxed__const__1);
l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1___boxed__const__1 = _init_l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1___boxed__const__1();
lean_mark_persistent(l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_CLI_Init(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Env(uint8_t builtin);
lean_object* initialize_Lake_Config_Lang(uint8_t builtin);
lean_object* initialize_Lake_Util_Git(uint8_t builtin);
lean_object* initialize_Lake_Load_Workspace(uint8_t builtin);
lean_object* initialize_Init_Data_String_Modify(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_CLI_Init(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Env(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Lang(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Modify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_CLI_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_CLI_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_CLI_Init(builtin);
}
#ifdef __cplusplus
}
#endif
