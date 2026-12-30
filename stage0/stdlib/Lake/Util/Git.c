// Lean compiler output
// Module: Lake.Util.Git
// Imports: public import Init.Data.ToString public import Lake.Util.Proc import Init.Data.String.TakeDrop import Init.Data.String.Search import Lake.Util.String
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lake_proc(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lake_captureProc_x3f(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t l_Lake_testProc(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lake_mkCmdLog(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_Process_output(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t l_Lake_isHex(lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
uint8_t l_System_FilePath_isDir(lean_object*);
lean_object* l_Lake_captureProc_x27(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
static const lean_string_object l_Lake_Git_defaultRemote___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "origin"};
static const lean_object* l_Lake_Git_defaultRemote___closed__0 = (const lean_object*)&l_Lake_Git_defaultRemote___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Git_defaultRemote = (const lean_object*)&l_Lake_Git_defaultRemote___closed__0_value;
static const lean_string_object l_Lake_Git_upstreamBranch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "master"};
static const lean_object* l_Lake_Git_upstreamBranch___closed__0 = (const lean_object*)&l_Lake_Git_upstreamBranch___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Git_upstreamBranch = (const lean_object*)&l_Lake_Git_upstreamBranch___closed__0_value;
static const lean_string_object l_Lake_Git_filterUrl_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ".git"};
static const lean_object* l_Lake_Git_filterUrl_x3f___closed__0 = (const lean_object*)&l_Lake_Git_filterUrl_x3f___closed__0_value;
static const lean_string_object l_Lake_Git_filterUrl_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "git"};
static const lean_object* l_Lake_Git_filterUrl_x3f___closed__1 = (const lean_object*)&l_Lake_Git_filterUrl_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Git_filterUrl_x3f(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Git_isFullObjectName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Git_isFullObjectName___boxed(lean_object*);
static const lean_string_object l_Lake_GitRev_head___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HEAD"};
static const lean_object* l_Lake_GitRev_head___closed__0 = (const lean_object*)&l_Lake_GitRev_head___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_GitRev_head = (const lean_object*)&l_Lake_GitRev_head___closed__0_value;
static const lean_string_object l_Lake_GitRev_fetchHead___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "FETCH_HEAD"};
static const lean_object* l_Lake_GitRev_fetchHead___closed__0 = (const lean_object*)&l_Lake_GitRev_fetchHead___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_GitRev_fetchHead = (const lean_object*)&l_Lake_GitRev_fetchHead___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_GitRev_isFullSha1(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRev_isFullSha1___boxed(lean_object*);
static const lean_string_object l_Lake_GitRev_withRemote___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Lake_GitRev_withRemote___closed__0 = (const lean_object*)&l_Lake_GitRev_withRemote___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_GitRev_withRemote(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRev_withRemote___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_instCoeFilePath___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_instCoeFilePath___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_GitRepo_instCoeFilePath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_GitRepo_instCoeFilePath___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_GitRepo_instCoeFilePath___closed__0 = (const lean_object*)&l_Lake_GitRepo_instCoeFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_GitRepo_instCoeFilePath = (const lean_object*)&l_Lake_GitRepo_instCoeFilePath___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_GitRepo_instToString = (const lean_object*)&l_Lake_GitRepo_instCoeFilePath___closed__0_value;
static const lean_string_object l_Lake_GitRepo_cwd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_GitRepo_cwd___closed__0 = (const lean_object*)&l_Lake_GitRepo_cwd___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_GitRepo_cwd = (const lean_object*)&l_Lake_GitRepo_cwd___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_GitRepo_dirExists(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_dirExists___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_GitRepo_gitExists(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_gitExists___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lake_GitRepo_captureGit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_GitRepo_captureGit___closed__0 = (const lean_object*)&l_Lake_GitRepo_captureGit___closed__0_value;
static const lean_array_object l_Lake_GitRepo_captureGit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_GitRepo_captureGit___closed__1 = (const lean_object*)&l_Lake_GitRepo_captureGit___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_captureGit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_captureGit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_captureGit_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_captureGit_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_execGit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_execGit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_GitRepo_testGit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_testGit___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0(uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stderr:\n"};
static const lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1___closed__0 = (const lean_object*)&l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stdout:\n"};
static const lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__0 = (const lean_object*)&l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__0_value;
static const lean_string_object l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "failed to execute 'git': "};
static const lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__1 = (const lean_object*)&l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_clone___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "clone"};
static const lean_object* l_Lake_GitRepo_clone___closed__0 = (const lean_object*)&l_Lake_GitRepo_clone___closed__0_value;
static lean_once_cell_t l_Lake_GitRepo_clone___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_clone___closed__1;
LEAN_EXPORT lean_object* l_Lake_GitRepo_clone(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_clone___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_quietInit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "init"};
static const lean_object* l_Lake_GitRepo_quietInit___closed__0 = (const lean_object*)&l_Lake_GitRepo_quietInit___closed__0_value;
static const lean_string_object l_Lake_GitRepo_quietInit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-q"};
static const lean_object* l_Lake_GitRepo_quietInit___closed__1 = (const lean_object*)&l_Lake_GitRepo_quietInit___closed__1_value;
static const lean_array_object l_Lake_GitRepo_quietInit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lake_GitRepo_quietInit___closed__0_value),((lean_object*)&l_Lake_GitRepo_quietInit___closed__1_value)}};
static const lean_object* l_Lake_GitRepo_quietInit___closed__2 = (const lean_object*)&l_Lake_GitRepo_quietInit___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_quietInit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_quietInit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_bareInit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "--bare"};
static const lean_object* l_Lake_GitRepo_bareInit___closed__0 = (const lean_object*)&l_Lake_GitRepo_bareInit___closed__0_value;
static const lean_array_object l_Lake_GitRepo_bareInit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 246}, .m_size = 3, .m_capacity = 3, .m_data = {((lean_object*)&l_Lake_GitRepo_quietInit___closed__0_value),((lean_object*)&l_Lake_GitRepo_bareInit___closed__0_value),((lean_object*)&l_Lake_GitRepo_quietInit___closed__1_value)}};
static const lean_object* l_Lake_GitRepo_bareInit___closed__1 = (const lean_object*)&l_Lake_GitRepo_bareInit___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_bareInit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_bareInit___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_insideWorkTree___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rev-parse"};
static const lean_object* l_Lake_GitRepo_insideWorkTree___closed__0 = (const lean_object*)&l_Lake_GitRepo_insideWorkTree___closed__0_value;
static const lean_string_object l_Lake_GitRepo_insideWorkTree___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "--is-inside-work-tree"};
static const lean_object* l_Lake_GitRepo_insideWorkTree___closed__1 = (const lean_object*)&l_Lake_GitRepo_insideWorkTree___closed__1_value;
static const lean_array_object l_Lake_GitRepo_insideWorkTree___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lake_GitRepo_insideWorkTree___closed__0_value),((lean_object*)&l_Lake_GitRepo_insideWorkTree___closed__1_value)}};
static const lean_object* l_Lake_GitRepo_insideWorkTree___closed__2 = (const lean_object*)&l_Lake_GitRepo_insideWorkTree___closed__2_value;
LEAN_EXPORT uint8_t l_Lake_GitRepo_insideWorkTree(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_insideWorkTree___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_fetch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "fetch"};
static const lean_object* l_Lake_GitRepo_fetch___closed__0 = (const lean_object*)&l_Lake_GitRepo_fetch___closed__0_value;
static const lean_string_object l_Lake_GitRepo_fetch___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "--tags"};
static const lean_object* l_Lake_GitRepo_fetch___closed__1 = (const lean_object*)&l_Lake_GitRepo_fetch___closed__1_value;
static const lean_string_object l_Lake_GitRepo_fetch___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "--force"};
static const lean_object* l_Lake_GitRepo_fetch___closed__2 = (const lean_object*)&l_Lake_GitRepo_fetch___closed__2_value;
static lean_once_cell_t l_Lake_GitRepo_fetch___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_fetch___closed__3;
static lean_once_cell_t l_Lake_GitRepo_fetch___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_fetch___closed__4;
static lean_once_cell_t l_Lake_GitRepo_fetch___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_fetch___closed__5;
LEAN_EXPORT lean_object* l_Lake_GitRepo_fetch(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_fetch___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_addWorktreeDetach___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "worktree"};
static const lean_object* l_Lake_GitRepo_addWorktreeDetach___closed__0 = (const lean_object*)&l_Lake_GitRepo_addWorktreeDetach___closed__0_value;
static const lean_string_object l_Lake_GitRepo_addWorktreeDetach___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l_Lake_GitRepo_addWorktreeDetach___closed__1 = (const lean_object*)&l_Lake_GitRepo_addWorktreeDetach___closed__1_value;
static const lean_string_object l_Lake_GitRepo_addWorktreeDetach___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "--detach"};
static const lean_object* l_Lake_GitRepo_addWorktreeDetach___closed__2 = (const lean_object*)&l_Lake_GitRepo_addWorktreeDetach___closed__2_value;
static lean_once_cell_t l_Lake_GitRepo_addWorktreeDetach___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_addWorktreeDetach___closed__3;
static lean_once_cell_t l_Lake_GitRepo_addWorktreeDetach___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_addWorktreeDetach___closed__4;
static lean_once_cell_t l_Lake_GitRepo_addWorktreeDetach___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_addWorktreeDetach___closed__5;
LEAN_EXPORT lean_object* l_Lake_GitRepo_addWorktreeDetach(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_addWorktreeDetach___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_checkoutBranch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "checkout"};
static const lean_object* l_Lake_GitRepo_checkoutBranch___closed__0 = (const lean_object*)&l_Lake_GitRepo_checkoutBranch___closed__0_value;
static const lean_string_object l_Lake_GitRepo_checkoutBranch___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-B"};
static const lean_object* l_Lake_GitRepo_checkoutBranch___closed__1 = (const lean_object*)&l_Lake_GitRepo_checkoutBranch___closed__1_value;
static lean_once_cell_t l_Lake_GitRepo_checkoutBranch___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_checkoutBranch___closed__2;
static lean_once_cell_t l_Lake_GitRepo_checkoutBranch___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_checkoutBranch___closed__3;
LEAN_EXPORT lean_object* l_Lake_GitRepo_checkoutBranch(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_checkoutBranch___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_checkoutDetach___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "--"};
static const lean_object* l_Lake_GitRepo_checkoutDetach___closed__0 = (const lean_object*)&l_Lake_GitRepo_checkoutDetach___closed__0_value;
static lean_once_cell_t l_Lake_GitRepo_checkoutDetach___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_checkoutDetach___closed__1;
static lean_once_cell_t l_Lake_GitRepo_checkoutDetach___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_checkoutDetach___closed__2;
LEAN_EXPORT lean_object* l_Lake_GitRepo_checkoutDetach(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_checkoutDetach___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_gcAuto___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "gc"};
static const lean_object* l_Lake_GitRepo_gcAuto___closed__0 = (const lean_object*)&l_Lake_GitRepo_gcAuto___closed__0_value;
static const lean_string_object l_Lake_GitRepo_gcAuto___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "--auto"};
static const lean_object* l_Lake_GitRepo_gcAuto___closed__1 = (const lean_object*)&l_Lake_GitRepo_gcAuto___closed__1_value;
static const lean_array_object l_Lake_GitRepo_gcAuto___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lake_GitRepo_gcAuto___closed__0_value),((lean_object*)&l_Lake_GitRepo_gcAuto___closed__1_value)}};
static const lean_object* l_Lake_GitRepo_gcAuto___closed__2 = (const lean_object*)&l_Lake_GitRepo_gcAuto___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_gcAuto(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_gcAuto___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_clean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "clean"};
static const lean_object* l_Lake_GitRepo_clean___closed__0 = (const lean_object*)&l_Lake_GitRepo_clean___closed__0_value;
static const lean_string_object l_Lake_GitRepo_clean___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "-xf"};
static const lean_object* l_Lake_GitRepo_clean___closed__1 = (const lean_object*)&l_Lake_GitRepo_clean___closed__1_value;
static const lean_array_object l_Lake_GitRepo_clean___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lake_GitRepo_clean___closed__0_value),((lean_object*)&l_Lake_GitRepo_clean___closed__1_value)}};
static const lean_object* l_Lake_GitRepo_clean___closed__2 = (const lean_object*)&l_Lake_GitRepo_clean___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_clean(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_clean___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_resolveRevision_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "--verify"};
static const lean_object* l_Lake_GitRepo_resolveRevision_x3f___closed__0 = (const lean_object*)&l_Lake_GitRepo_resolveRevision_x3f___closed__0_value;
static const lean_string_object l_Lake_GitRepo_resolveRevision_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "--end-of-options"};
static const lean_object* l_Lake_GitRepo_resolveRevision_x3f___closed__1 = (const lean_object*)&l_Lake_GitRepo_resolveRevision_x3f___closed__1_value;
static lean_once_cell_t l_Lake_GitRepo_resolveRevision_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_resolveRevision_x3f___closed__2;
static lean_once_cell_t l_Lake_GitRepo_resolveRevision_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_resolveRevision_x3f___closed__3;
static lean_once_cell_t l_Lake_GitRepo_resolveRevision_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_resolveRevision_x3f___closed__4;
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRevision_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRevision_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_findCommit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "^0"};
static const lean_object* l_Lake_GitRepo_findCommit_x3f___closed__0 = (const lean_object*)&l_Lake_GitRepo_findCommit_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_findCommit_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_findCommit_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_resolveRevision___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = ": revision not found '"};
static const lean_object* l_Lake_GitRepo_resolveRevision___closed__0 = (const lean_object*)&l_Lake_GitRepo_resolveRevision___closed__0_value;
static const lean_string_object l_Lake_GitRepo_resolveRevision___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lake_GitRepo_resolveRevision___closed__1 = (const lean_object*)&l_Lake_GitRepo_resolveRevision___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRevision(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRevision___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevision_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevision_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_getHeadRevision___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 114, .m_capacity = 114, .m_length = 113, .m_data = ": could not resolve 'HEAD' to a commit; the repository may be corrupt, so you may need to remove it and try again"};
static const lean_object* l_Lake_GitRepo_getHeadRevision___closed__0 = (const lean_object*)&l_Lake_GitRepo_getHeadRevision___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevision(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevision___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_fetchRevision_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "--filter=tree:0"};
static const lean_object* l_Lake_GitRepo_fetchRevision_x3f___closed__0 = (const lean_object*)&l_Lake_GitRepo_fetchRevision_x3f___closed__0_value;
static lean_once_cell_t l_Lake_GitRepo_fetchRevision_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_fetchRevision_x3f___closed__1;
static lean_once_cell_t l_Lake_GitRepo_fetchRevision_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_fetchRevision_x3f___closed__2;
static lean_once_cell_t l_Lake_GitRepo_fetchRevision_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_fetchRevision_x3f___closed__3;
static lean_once_cell_t l_Lake_GitRepo_fetchRevision_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_fetchRevision_x3f___closed__4;
static const lean_string_object l_Lake_GitRepo_fetchRevision_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 110, .m_capacity = 110, .m_length = 109, .m_data = ": could not resolve 'FETCH_HEAD' to a commit after fetching; this may be an issue with Lake; please report it"};
static const lean_object* l_Lake_GitRepo_fetchRevision_x3f___closed__5 = (const lean_object*)&l_Lake_GitRepo_fetchRevision_x3f___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_fetchRevision_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_fetchRevision_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_getHeadRevisions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "rev-list"};
static const lean_object* l_Lake_GitRepo_getHeadRevisions___closed__0 = (const lean_object*)&l_Lake_GitRepo_getHeadRevisions___closed__0_value;
static const lean_array_object l_Lake_GitRepo_getHeadRevisions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lake_GitRepo_getHeadRevisions___closed__0_value),((lean_object*)&l_Lake_GitRev_head___closed__0_value)}};
static const lean_object* l_Lake_GitRepo_getHeadRevisions___closed__1 = (const lean_object*)&l_Lake_GitRepo_getHeadRevisions___closed__1_value;
static const lean_string_object l_Lake_GitRepo_getHeadRevisions___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-n"};
static const lean_object* l_Lake_GitRepo_getHeadRevisions___closed__2 = (const lean_object*)&l_Lake_GitRepo_getHeadRevisions___closed__2_value;
static lean_once_cell_t l_Lake_GitRepo_getHeadRevisions___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_getHeadRevisions___closed__3;
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevisions(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevisions___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRemoteRevision(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRemoteRevision___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_findRemoteRevision(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_findRemoteRevision___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_branchExists___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "show-ref"};
static const lean_object* l_Lake_GitRepo_branchExists___closed__0 = (const lean_object*)&l_Lake_GitRepo_branchExists___closed__0_value;
static const lean_string_object l_Lake_GitRepo_branchExists___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "refs/heads/"};
static const lean_object* l_Lake_GitRepo_branchExists___closed__1 = (const lean_object*)&l_Lake_GitRepo_branchExists___closed__1_value;
static lean_once_cell_t l_Lake_GitRepo_branchExists___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_branchExists___closed__2;
static lean_once_cell_t l_Lake_GitRepo_branchExists___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_branchExists___closed__3;
LEAN_EXPORT uint8_t l_Lake_GitRepo_branchExists(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_branchExists___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_GitRepo_revisionExists___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_revisionExists___closed__0;
static lean_once_cell_t l_Lake_GitRepo_revisionExists___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_revisionExists___closed__1;
LEAN_EXPORT uint8_t l_Lake_GitRepo_revisionExists(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_revisionExists___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_getTags___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "tag"};
static const lean_object* l_Lake_GitRepo_getTags___closed__0 = (const lean_object*)&l_Lake_GitRepo_getTags___closed__0_value;
static const lean_array_object l_Lake_GitRepo_getTags___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lake_GitRepo_getTags___closed__0_value)}};
static const lean_object* l_Lake_GitRepo_getTags___closed__1 = (const lean_object*)&l_Lake_GitRepo_getTags___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_GitRepo_getTags(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_getTags___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_findTag_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "describe"};
static const lean_object* l_Lake_GitRepo_findTag_x3f___closed__0 = (const lean_object*)&l_Lake_GitRepo_findTag_x3f___closed__0_value;
static const lean_string_object l_Lake_GitRepo_findTag_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "--exact-match"};
static const lean_object* l_Lake_GitRepo_findTag_x3f___closed__1 = (const lean_object*)&l_Lake_GitRepo_findTag_x3f___closed__1_value;
static lean_once_cell_t l_Lake_GitRepo_findTag_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_findTag_x3f___closed__2;
static lean_once_cell_t l_Lake_GitRepo_findTag_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_findTag_x3f___closed__3;
static lean_once_cell_t l_Lake_GitRepo_findTag_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_findTag_x3f___closed__4;
LEAN_EXPORT lean_object* l_Lake_GitRepo_findTag_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_findTag_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_getRemoteUrl_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "remote"};
static const lean_object* l_Lake_GitRepo_getRemoteUrl_x3f___closed__0 = (const lean_object*)&l_Lake_GitRepo_getRemoteUrl_x3f___closed__0_value;
static const lean_string_object l_Lake_GitRepo_getRemoteUrl_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "get-url"};
static const lean_object* l_Lake_GitRepo_getRemoteUrl_x3f___closed__1 = (const lean_object*)&l_Lake_GitRepo_getRemoteUrl_x3f___closed__1_value;
static lean_once_cell_t l_Lake_GitRepo_getRemoteUrl_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_getRemoteUrl_x3f___closed__2;
static lean_once_cell_t l_Lake_GitRepo_getRemoteUrl_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_getRemoteUrl_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lake_GitRepo_getRemoteUrl_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_getRemoteUrl_x3f___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_GitRepo_addRemote___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_addRemote___closed__0;
static lean_once_cell_t l_Lake_GitRepo_addRemote___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_addRemote___closed__1;
LEAN_EXPORT lean_object* l_Lake_GitRepo_addRemote(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_addRemote___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_setRemoteUrl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "set-url"};
static const lean_object* l_Lake_GitRepo_setRemoteUrl___closed__0 = (const lean_object*)&l_Lake_GitRepo_setRemoteUrl___closed__0_value;
static lean_once_cell_t l_Lake_GitRepo_setRemoteUrl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_setRemoteUrl___closed__1;
LEAN_EXPORT lean_object* l_Lake_GitRepo_setRemoteUrl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_setRemoteUrl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_getFilteredRemoteUrl_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_getFilteredRemoteUrl_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_pruneRemote___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "prune"};
static const lean_object* l_Lake_GitRepo_pruneRemote___closed__0 = (const lean_object*)&l_Lake_GitRepo_pruneRemote___closed__0_value;
static lean_once_cell_t l_Lake_GitRepo_pruneRemote___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_GitRepo_pruneRemote___closed__1;
LEAN_EXPORT lean_object* l_Lake_GitRepo_pruneRemote(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_pruneRemote___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_GitRepo_hasNoDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "diff"};
static const lean_object* l_Lake_GitRepo_hasNoDiff___closed__0 = (const lean_object*)&l_Lake_GitRepo_hasNoDiff___closed__0_value;
static const lean_string_object l_Lake_GitRepo_hasNoDiff___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "--exit-code"};
static const lean_object* l_Lake_GitRepo_hasNoDiff___closed__1 = (const lean_object*)&l_Lake_GitRepo_hasNoDiff___closed__1_value;
static const lean_array_object l_Lake_GitRepo_hasNoDiff___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 246}, .m_size = 3, .m_capacity = 3, .m_data = {((lean_object*)&l_Lake_GitRepo_hasNoDiff___closed__0_value),((lean_object*)&l_Lake_GitRepo_hasNoDiff___closed__1_value),((lean_object*)&l_Lake_GitRev_head___closed__0_value)}};
static const lean_object* l_Lake_GitRepo_hasNoDiff___closed__2 = (const lean_object*)&l_Lake_GitRepo_hasNoDiff___closed__2_value;
LEAN_EXPORT uint8_t l_Lake_GitRepo_hasNoDiff(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_hasNoDiff___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_GitRepo_hasDiff(lean_object*);
LEAN_EXPORT lean_object* l_Lake_GitRepo_hasDiff___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Git_filterUrl_x3f(lean_object* v_url_7_){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; uint8_t v___x_24_; 
v___x_22_ = lean_string_utf8_byte_size(v_url_7_);
v___x_23_ = lean_unsigned_to_nat(3u);
v___x_24_ = lean_nat_dec_le(v___x_23_, v___x_22_);
if (v___x_24_ == 0)
{
goto v___jp_8_;
}
else
{
lean_object* v___x_25_; lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_25_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_26_ = lean_unsigned_to_nat(0u);
v___x_27_ = lean_string_memcmp(v_url_7_, v___x_25_, v___x_26_, v___x_26_, v___x_23_);
if (v___x_27_ == 0)
{
goto v___jp_8_;
}
else
{
lean_object* v___x_28_; 
lean_dec_ref(v_url_7_);
v___x_28_ = lean_box(0);
return v___x_28_;
}
}
v___jp_8_:
{
lean_object* v___x_9_; lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_9_ = lean_string_utf8_byte_size(v_url_7_);
v___x_10_ = lean_unsigned_to_nat(4u);
v___x_11_ = lean_nat_dec_le(v___x_10_, v___x_9_);
if (v___x_11_ == 0)
{
lean_object* v___x_12_; 
v___x_12_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_12_, 0, v_url_7_);
return v___x_12_;
}
else
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; 
v___x_13_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__0));
v___x_14_ = lean_unsigned_to_nat(0u);
v___x_15_ = lean_nat_sub(v___x_9_, v___x_10_);
v___x_16_ = lean_string_memcmp(v_url_7_, v___x_13_, v___x_15_, v___x_14_, v___x_10_);
lean_dec(v___x_15_);
if (v___x_16_ == 0)
{
lean_object* v___x_17_; 
v___x_17_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_17_, 0, v_url_7_);
return v___x_17_;
}
else
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
lean_inc_ref(v_url_7_);
v___x_18_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_18_, 0, v_url_7_);
lean_ctor_set(v___x_18_, 1, v___x_14_);
lean_ctor_set(v___x_18_, 2, v___x_9_);
v___x_19_ = l_String_Slice_Pos_prevn(v___x_18_, v___x_9_, v___x_10_);
lean_dec_ref_known(v___x_18_, 3);
v___x_20_ = lean_string_utf8_extract_fast(v_url_7_, v___x_14_, v___x_19_);
lean_dec(v___x_19_);
lean_dec_ref(v_url_7_);
v___x_21_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_21_, 0, v___x_20_);
return v___x_21_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lake_Git_isFullObjectName(lean_object* v_rev_29_){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; uint8_t v___x_32_; 
v___x_30_ = lean_string_utf8_byte_size(v_rev_29_);
v___x_31_ = lean_unsigned_to_nat(40u);
v___x_32_ = lean_nat_dec_eq(v___x_30_, v___x_31_);
if (v___x_32_ == 0)
{
return v___x_32_;
}
else
{
uint8_t v___x_33_; 
v___x_33_ = l_Lake_isHex(v_rev_29_);
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Git_isFullObjectName___boxed(lean_object* v_rev_34_){
_start:
{
uint8_t v_res_35_; lean_object* v_r_36_; 
v_res_35_ = l_Lake_Git_isFullObjectName(v_rev_34_);
lean_dec_ref(v_rev_34_);
v_r_36_ = lean_box(v_res_35_);
return v_r_36_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRev_isFullSha1(lean_object* v_rev_41_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; 
v___x_42_ = lean_string_utf8_byte_size(v_rev_41_);
v___x_43_ = lean_unsigned_to_nat(40u);
v___x_44_ = lean_nat_dec_eq(v___x_42_, v___x_43_);
if (v___x_44_ == 0)
{
return v___x_44_;
}
else
{
uint8_t v___x_45_; 
v___x_45_ = l_Lake_isHex(v_rev_41_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRev_isFullSha1___boxed(lean_object* v_rev_46_){
_start:
{
uint8_t v_res_47_; lean_object* v_r_48_; 
v_res_47_ = l_Lake_GitRev_isFullSha1(v_rev_46_);
lean_dec_ref(v_rev_46_);
v_r_48_ = lean_box(v_res_47_);
return v_r_48_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRev_withRemote(lean_object* v_remote_50_, lean_object* v_rev_51_){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_52_ = ((lean_object*)(l_Lake_GitRev_withRemote___closed__0));
v___x_53_ = lean_string_append(v_remote_50_, v___x_52_);
v___x_54_ = lean_string_append(v___x_53_, v_rev_51_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRev_withRemote___boxed(lean_object* v_remote_55_, lean_object* v_rev_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l_Lake_GitRev_withRemote(v_remote_55_, v_rev_56_);
lean_dec_ref(v_rev_56_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_instCoeFilePath___lam__0(lean_object* v_x_58_){
_start:
{
lean_inc_ref(v_x_58_);
return v_x_58_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_instCoeFilePath___lam__0___boxed(lean_object* v_x_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l_Lake_GitRepo_instCoeFilePath___lam__0(v_x_59_);
lean_dec_ref(v_x_59_);
return v_res_60_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRepo_dirExists(lean_object* v_repo_66_){
_start:
{
uint8_t v___x_68_; 
v___x_68_ = l_System_FilePath_isDir(v_repo_66_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_dirExists___boxed(lean_object* v_repo_69_, lean_object* v_a_70_){
_start:
{
uint8_t v_res_71_; lean_object* v_r_72_; 
v_res_71_ = l_Lake_GitRepo_dirExists(v_repo_69_);
lean_dec_ref(v_repo_69_);
v_r_72_ = lean_box(v_res_71_);
return v_r_72_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRepo_gitExists(lean_object* v_repo_73_){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_75_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__0));
v___x_76_ = l_System_FilePath_join(v_repo_73_, v___x_75_);
v___x_77_ = l_System_FilePath_pathExists(v___x_76_);
lean_dec_ref(v___x_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_gitExists___boxed(lean_object* v_repo_78_, lean_object* v_a_79_){
_start:
{
uint8_t v_res_80_; lean_object* v_r_81_; 
v_res_80_ = l_Lake_GitRepo_gitExists(v_repo_78_);
v_r_81_ = lean_box(v_res_80_);
return v_r_81_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_captureGit(lean_object* v_args_86_, lean_object* v_repo_87_, lean_object* v_a_88_){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; uint8_t v___x_95_; uint8_t v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_90_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_91_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_92_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_92_, 0, v_repo_87_);
v___x_93_ = lean_unsigned_to_nat(0u);
v___x_94_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_95_ = 1;
v___x_96_ = 0;
v___x_97_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_97_, 0, v___x_90_);
lean_ctor_set(v___x_97_, 1, v___x_91_);
lean_ctor_set(v___x_97_, 2, v_args_86_);
lean_ctor_set(v___x_97_, 3, v___x_92_);
lean_ctor_set(v___x_97_, 4, v___x_94_);
lean_ctor_set_uint8(v___x_97_, sizeof(void*)*5, v___x_95_);
lean_ctor_set_uint8(v___x_97_, sizeof(void*)*5 + 1, v___x_96_);
v___x_98_ = l_Lake_captureProc_x27(v___x_97_, v_a_88_);
if (lean_ptr_tag(v___x_98_) == 0)
{
lean_object* v_a_99_; lean_object* v_a_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_115_; 
v_a_99_ = lean_ctor_get(v___x_98_, 0);
v_a_100_ = lean_ctor_get(v___x_98_, 1);
v_isSharedCheck_115_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_115_ == 0)
{
v___x_102_ = v___x_98_;
v_isShared_103_ = v_isSharedCheck_115_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_a_100_);
lean_inc(v_a_99_);
lean_dec(v___x_98_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_115_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v_stdout_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v_str_108_; lean_object* v_startInclusive_109_; lean_object* v_endExclusive_110_; lean_object* v___x_111_; lean_object* v___x_113_; 
v_stdout_104_ = lean_ctor_get(v_a_99_, 0);
lean_inc_ref(v_stdout_104_);
lean_dec(v_a_99_);
v___x_105_ = lean_string_utf8_byte_size(v_stdout_104_);
v___x_106_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_106_, 0, v_stdout_104_);
lean_ctor_set(v___x_106_, 1, v___x_93_);
lean_ctor_set(v___x_106_, 2, v___x_105_);
v___x_107_ = l_String_Slice_trimAscii(v___x_106_);
v_str_108_ = lean_ctor_get(v___x_107_, 0);
lean_inc_ref(v_str_108_);
v_startInclusive_109_ = lean_ctor_get(v___x_107_, 1);
lean_inc(v_startInclusive_109_);
v_endExclusive_110_ = lean_ctor_get(v___x_107_, 2);
lean_inc(v_endExclusive_110_);
lean_dec_ref(v___x_107_);
v___x_111_ = lean_string_utf8_extract_fast(v_str_108_, v_startInclusive_109_, v_endExclusive_110_);
lean_dec(v_endExclusive_110_);
lean_dec(v_startInclusive_109_);
lean_dec_ref(v_str_108_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 0, v___x_111_);
v___x_113_ = v___x_102_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v___x_111_);
lean_ctor_set(v_reuseFailAlloc_114_, 1, v_a_100_);
v___x_113_ = v_reuseFailAlloc_114_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
return v___x_113_;
}
}
}
else
{
lean_object* v_a_116_; lean_object* v_a_117_; lean_object* v___x_119_; uint8_t v_isShared_120_; uint8_t v_isSharedCheck_124_; 
v_a_116_ = lean_ctor_get(v___x_98_, 0);
v_a_117_ = lean_ctor_get(v___x_98_, 1);
v_isSharedCheck_124_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_124_ == 0)
{
v___x_119_ = v___x_98_;
v_isShared_120_ = v_isSharedCheck_124_;
goto v_resetjp_118_;
}
else
{
lean_inc(v_a_117_);
lean_inc(v_a_116_);
lean_dec(v___x_98_);
v___x_119_ = lean_box(0);
v_isShared_120_ = v_isSharedCheck_124_;
goto v_resetjp_118_;
}
v_resetjp_118_:
{
lean_object* v___x_122_; 
if (v_isShared_120_ == 0)
{
v___x_122_ = v___x_119_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v_a_116_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_a_117_);
v___x_122_ = v_reuseFailAlloc_123_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
return v___x_122_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_captureGit___boxed(lean_object* v_args_125_, lean_object* v_repo_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = l_Lake_GitRepo_captureGit(v_args_125_, v_repo_126_, v_a_127_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_captureGit_x3f(lean_object* v_args_130_, lean_object* v_repo_131_){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; uint8_t v___x_137_; uint8_t v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_133_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_134_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_135_, 0, v_repo_131_);
v___x_136_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_137_ = 1;
v___x_138_ = 0;
v___x_139_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_139_, 0, v___x_133_);
lean_ctor_set(v___x_139_, 1, v___x_134_);
lean_ctor_set(v___x_139_, 2, v_args_130_);
lean_ctor_set(v___x_139_, 3, v___x_135_);
lean_ctor_set(v___x_139_, 4, v___x_136_);
lean_ctor_set_uint8(v___x_139_, sizeof(void*)*5, v___x_137_);
lean_ctor_set_uint8(v___x_139_, sizeof(void*)*5 + 1, v___x_138_);
v___x_140_ = l_Lake_captureProc_x3f(v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_captureGit_x3f___boxed(lean_object* v_args_141_, lean_object* v_repo_142_, lean_object* v_a_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lake_GitRepo_captureGit_x3f(v_args_141_, v_repo_142_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_execGit(lean_object* v_args_145_, lean_object* v_repo_146_, lean_object* v_a_147_){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; uint8_t v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_149_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_150_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_151_, 0, v_repo_146_);
v___x_152_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_153_ = 1;
v___x_154_ = 0;
v___x_155_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_155_, 0, v___x_149_);
lean_ctor_set(v___x_155_, 1, v___x_150_);
lean_ctor_set(v___x_155_, 2, v_args_145_);
lean_ctor_set(v___x_155_, 3, v___x_151_);
lean_ctor_set(v___x_155_, 4, v___x_152_);
lean_ctor_set_uint8(v___x_155_, sizeof(void*)*5, v___x_153_);
lean_ctor_set_uint8(v___x_155_, sizeof(void*)*5 + 1, v___x_154_);
v___x_156_ = lean_box(0);
v___x_157_ = l_Lake_proc(v___x_155_, v___x_153_, v___x_156_, v_a_147_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_execGit___boxed(lean_object* v_args_158_, lean_object* v_repo_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_Lake_GitRepo_execGit(v_args_158_, v_repo_159_, v_a_160_);
return v_res_162_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRepo_testGit(lean_object* v_args_163_, lean_object* v_repo_164_){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; uint8_t v___x_171_; lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_166_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_167_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_168_, 0, v_repo_164_);
v___x_169_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_170_ = 1;
v___x_171_ = 0;
v___x_172_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_172_, 0, v___x_166_);
lean_ctor_set(v___x_172_, 1, v___x_167_);
lean_ctor_set(v___x_172_, 2, v_args_163_);
lean_ctor_set(v___x_172_, 3, v___x_168_);
lean_ctor_set(v___x_172_, 4, v___x_169_);
lean_ctor_set_uint8(v___x_172_, sizeof(void*)*5, v___x_170_);
lean_ctor_set_uint8(v___x_172_, sizeof(void*)*5 + 1, v___x_171_);
v___x_173_ = l_Lake_testProc(v___x_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_testGit___boxed(lean_object* v_args_174_, lean_object* v_repo_175_, lean_object* v_a_176_){
_start:
{
uint8_t v_res_177_; lean_object* v_r_178_; 
v_res_177_ = l_Lake_GitRepo_testGit(v_args_174_, v_repo_175_);
v_r_178_ = lean_box(v_res_177_);
return v_r_178_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0(uint8_t v___x_179_, uint8_t v___x_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
if (v___x_179_ == 0)
{
uint8_t v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_184_ = 1;
v___x_185_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_185_, 0, v___y_181_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*1, v___x_184_);
v___x_186_ = lean_box(0);
v___x_187_ = lean_array_push(v___y_182_, v___x_185_);
v___x_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_188_, 0, v___x_186_);
lean_ctor_set(v___x_188_, 1, v___x_187_);
return v___x_188_;
}
else
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_189_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_189_, 0, v___y_181_);
lean_ctor_set_uint8(v___x_189_, sizeof(void*)*1, v___x_180_);
v___x_190_ = lean_box(0);
v___x_191_ = lean_array_push(v___y_182_, v___x_189_);
v___x_192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_192_, 0, v___x_190_);
lean_ctor_set(v___x_192_, 1, v___x_191_);
return v___x_192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0___boxed(lean_object* v___x_193_, lean_object* v___x_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
uint8_t v___x_1557__boxed_198_; uint8_t v___x_1558__boxed_199_; lean_object* v_res_200_; 
v___x_1557__boxed_198_ = lean_unbox(v___x_193_);
v___x_1558__boxed_199_ = lean_unbox(v___x_194_);
v_res_200_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0(v___x_1557__boxed_198_, v___x_1558__boxed_199_, v___y_195_, v___y_196_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1(lean_object* v_stderr_202_, lean_object* v___x_203_, lean_object* v___y_204_, lean_object* v_____r_205_, lean_object* v___y_206_){
_start:
{
lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_208_ = lean_string_utf8_byte_size(v_stderr_202_);
v___x_209_ = lean_nat_dec_eq(v___x_208_, v___x_203_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_210_ = ((lean_object*)(l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1___closed__0));
v___x_211_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_211_, 0, v_stderr_202_);
lean_ctor_set(v___x_211_, 1, v___x_203_);
lean_ctor_set(v___x_211_, 2, v___x_208_);
v___x_212_ = l_String_Slice_trimAscii(v___x_211_);
v___x_213_ = l_String_Slice_toString(v___x_212_);
lean_dec_ref(v___x_212_);
v___x_214_ = lean_string_append(v___x_210_, v___x_213_);
lean_dec_ref(v___x_213_);
v___x_215_ = lean_apply_3(v___y_204_, v___x_214_, v___y_206_, lean_box(0));
return v___x_215_;
}
else
{
lean_object* v___x_216_; lean_object* v___x_217_; 
lean_dec_ref(v___y_204_);
lean_dec(v___x_203_);
lean_dec_ref(v_stderr_202_);
v___x_216_ = lean_box(0);
v___x_217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
lean_ctor_set(v___x_217_, 1, v___y_206_);
return v___x_217_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1___boxed(lean_object* v_stderr_218_, lean_object* v___x_219_, lean_object* v___y_220_, lean_object* v_____r_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1(v_stderr_218_, v___x_219_, v___y_220_, v_____r_221_, v___y_222_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit(lean_object* v_args_227_, lean_object* v_repo_228_, lean_object* v_a_229_){
_start:
{
lean_object* v_a_232_; lean_object* v_a_233_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; uint8_t v___x_240_; uint8_t v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; uint8_t v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___y_249_; uint8_t v___y_250_; 
v___x_235_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_236_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_237_, 0, v_repo_228_);
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_240_ = 1;
v___x_241_ = 0;
v___x_242_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_242_, 0, v___x_235_);
lean_ctor_set(v___x_242_, 1, v___x_236_);
lean_ctor_set(v___x_242_, 2, v_args_227_);
lean_ctor_set(v___x_242_, 3, v___x_237_);
lean_ctor_set(v___x_242_, 4, v___x_239_);
lean_ctor_set_uint8(v___x_242_, sizeof(void*)*5, v___x_240_);
lean_ctor_set_uint8(v___x_242_, sizeof(void*)*5 + 1, v___x_241_);
v___x_243_ = lean_box(0);
v___x_244_ = lean_array_get_size(v_a_229_);
lean_inc_ref(v___x_242_);
v___x_245_ = l_Lake_mkCmdLog(v___x_242_);
v___x_246_ = 0;
v___x_247_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_247_, 0, v___x_245_);
lean_ctor_set_uint8(v___x_247_, sizeof(void*)*1, v___x_246_);
v___x_248_ = lean_array_push(v_a_229_, v___x_247_);
{
struct lean_results_1 _res = l_IO_Process_output(v___x_242_, v___x_243_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
uint32_t v_exitCode_251_; lean_object* v_stdout_252_; lean_object* v_stderr_253_; uint32_t v___x_254_; uint8_t v___x_255_; lean_object* v___y_257_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___y_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v_exitCode_251_ = lean_ctor_get_uint32(v___y_249_, sizeof(void*)*2);
v_stdout_252_ = lean_ctor_get(v___y_249_, 0);
lean_inc_ref(v_stdout_252_);
v_stderr_253_ = lean_ctor_get(v___y_249_, 1);
lean_inc_ref(v_stderr_253_);
lean_dec(v___y_249_);
v___x_254_ = 0;
v___x_255_ = lean_uint32_dec_eq(v_exitCode_251_, v___x_254_);
v___x_270_ = lean_box(v___x_255_);
v___x_271_ = lean_box(v___x_246_);
v___y_272_ = lean_alloc_closure((void*)(l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0___boxed), 5, 2);
lean_closure_set(v___y_272_, 0, v___x_270_);
lean_closure_set(v___y_272_, 1, v___x_271_);
v___x_273_ = lean_string_utf8_byte_size(v_stdout_252_);
v___x_274_ = lean_nat_dec_eq(v___x_273_, v___x_238_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v_a_281_; lean_object* v_a_282_; lean_object* v___x_283_; 
v___x_275_ = ((lean_object*)(l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__0));
v___x_276_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_276_, 0, v_stdout_252_);
lean_ctor_set(v___x_276_, 1, v___x_238_);
lean_ctor_set(v___x_276_, 2, v___x_273_);
v___x_277_ = l_String_Slice_trimAscii(v___x_276_);
v___x_278_ = l_String_Slice_toString(v___x_277_);
lean_dec_ref(v___x_277_);
v___x_279_ = lean_string_append(v___x_275_, v___x_278_);
lean_dec_ref(v___x_278_);
v___x_280_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0(v___x_255_, v___x_246_, v___x_279_, v___x_248_);
v_a_281_ = lean_ctor_get(v___x_280_, 0);
lean_inc(v_a_281_);
v_a_282_ = lean_ctor_get(v___x_280_, 1);
lean_inc(v_a_282_);
lean_dec_ref(v___x_280_);
v___x_283_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1(v_stderr_253_, v___x_238_, v___y_272_, v_a_281_, v_a_282_);
v___y_257_ = v___x_283_;
goto v___jp_256_;
}
else
{
lean_object* v___x_284_; lean_object* v___x_285_; 
lean_dec_ref(v_stdout_252_);
v___x_284_ = lean_box(0);
v___x_285_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1(v_stderr_253_, v___x_238_, v___y_272_, v___x_284_, v___x_248_);
v___y_257_ = v___x_285_;
goto v___jp_256_;
}
v___jp_256_:
{
if (lean_ptr_tag(v___y_257_) == 0)
{
lean_object* v_a_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_266_; 
v_a_258_ = lean_ctor_get(v___y_257_, 1);
v_isSharedCheck_266_ = !lean_is_exclusive(v___y_257_);
if (v_isSharedCheck_266_ == 0)
{
lean_object* v_unused_267_; 
v_unused_267_ = lean_ctor_get(v___y_257_, 0);
lean_dec(v_unused_267_);
v___x_260_ = v___y_257_;
v_isShared_261_ = v_isSharedCheck_266_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_a_258_);
lean_dec(v___y_257_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_266_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v___x_262_; lean_object* v___x_264_; 
v___x_262_ = lean_box(v___x_255_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 0, v___x_262_);
v___x_264_ = v___x_260_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_262_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_a_258_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
}
else
{
lean_object* v_a_268_; lean_object* v_a_269_; 
v_a_268_ = lean_ctor_get(v___y_257_, 0);
lean_inc(v_a_268_);
v_a_269_ = lean_ctor_get(v___y_257_, 1);
lean_inc(v_a_269_);
lean_dec_ref_known(v___y_257_, 2);
v_a_232_ = v_a_268_;
v_a_233_ = v_a_269_;
goto v___jp_231_;
}
}
}
else
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; uint8_t v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_286_ = ((lean_object*)(l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__1));
v___x_287_ = lean_io_error_to_string(v___y_249_);
v___x_288_ = lean_string_append(v___x_286_, v___x_287_);
lean_dec_ref(v___x_287_);
v___x_289_ = 3;
v___x_290_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_290_, 0, v___x_288_);
lean_ctor_set_uint8(v___x_290_, sizeof(void*)*1, v___x_289_);
v___x_291_ = lean_array_push(v___x_248_, v___x_290_);
v___x_292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_244_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
return v___x_292_;
}
v___jp_231_:
{
lean_object* v___x_234_; 
v___x_234_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_234_, 0, v_a_232_);
lean_ctor_set(v___x_234_, 1, v_a_233_);
return v___x_234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___boxed(lean_object* v_args_293_, lean_object* v_repo_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit(v_args_293_, v_repo_294_, v_a_295_);
return v_res_297_;
}
}
static lean_object* _init_l_Lake_GitRepo_clone___closed__1(void){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_299_ = ((lean_object*)(l_Lake_GitRepo_clone___closed__0));
v___x_300_ = lean_unsigned_to_nat(3u);
v___x_301_ = lean_mk_empty_array_with_capacity(v___x_300_);
v___x_302_ = lean_array_push(v___x_301_, v___x_299_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_clone(lean_object* v_url_303_, lean_object* v_repo_304_, lean_object* v_a_305_){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v___x_314_; uint8_t v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_307_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_308_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_309_ = lean_obj_once(&l_Lake_GitRepo_clone___closed__1, &l_Lake_GitRepo_clone___closed__1_once, _init_l_Lake_GitRepo_clone___closed__1);
v___x_310_ = lean_array_push(v___x_309_, v_url_303_);
v___x_311_ = lean_array_push(v___x_310_, v_repo_304_);
v___x_312_ = lean_box(0);
v___x_313_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_314_ = 1;
v___x_315_ = 0;
v___x_316_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_316_, 0, v___x_307_);
lean_ctor_set(v___x_316_, 1, v___x_308_);
lean_ctor_set(v___x_316_, 2, v___x_311_);
lean_ctor_set(v___x_316_, 3, v___x_312_);
lean_ctor_set(v___x_316_, 4, v___x_313_);
lean_ctor_set_uint8(v___x_316_, sizeof(void*)*5, v___x_314_);
lean_ctor_set_uint8(v___x_316_, sizeof(void*)*5 + 1, v___x_315_);
v___x_317_ = l_Lake_proc(v___x_316_, v___x_314_, v___x_312_, v_a_305_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_clone___boxed(lean_object* v_url_318_, lean_object* v_repo_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Lake_GitRepo_clone(v_url_318_, v_repo_319_, v_a_320_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_quietInit(lean_object* v_repo_331_, lean_object* v_a_332_){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; uint8_t v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_334_ = ((lean_object*)(l_Lake_GitRepo_quietInit___closed__2));
v___x_335_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_336_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_337_, 0, v_repo_331_);
v___x_338_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_339_ = 1;
v___x_340_ = 0;
v___x_341_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_341_, 0, v___x_335_);
lean_ctor_set(v___x_341_, 1, v___x_336_);
lean_ctor_set(v___x_341_, 2, v___x_334_);
lean_ctor_set(v___x_341_, 3, v___x_337_);
lean_ctor_set(v___x_341_, 4, v___x_338_);
lean_ctor_set_uint8(v___x_341_, sizeof(void*)*5, v___x_339_);
lean_ctor_set_uint8(v___x_341_, sizeof(void*)*5 + 1, v___x_340_);
v___x_342_ = lean_box(0);
v___x_343_ = l_Lake_proc(v___x_341_, v___x_339_, v___x_342_, v_a_332_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_quietInit___boxed(lean_object* v_repo_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lake_GitRepo_quietInit(v_repo_344_, v_a_345_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_bareInit(lean_object* v_repo_357_, lean_object* v_a_358_){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; uint8_t v___x_365_; uint8_t v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_360_ = ((lean_object*)(l_Lake_GitRepo_bareInit___closed__1));
v___x_361_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_362_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_363_, 0, v_repo_357_);
v___x_364_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_365_ = 1;
v___x_366_ = 0;
v___x_367_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_367_, 0, v___x_361_);
lean_ctor_set(v___x_367_, 1, v___x_362_);
lean_ctor_set(v___x_367_, 2, v___x_360_);
lean_ctor_set(v___x_367_, 3, v___x_363_);
lean_ctor_set(v___x_367_, 4, v___x_364_);
lean_ctor_set_uint8(v___x_367_, sizeof(void*)*5, v___x_365_);
lean_ctor_set_uint8(v___x_367_, sizeof(void*)*5 + 1, v___x_366_);
v___x_368_ = lean_box(0);
v___x_369_ = l_Lake_proc(v___x_367_, v___x_365_, v___x_368_, v_a_358_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_bareInit___boxed(lean_object* v_repo_370_, lean_object* v_a_371_, lean_object* v_a_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_Lake_GitRepo_bareInit(v_repo_370_, v_a_371_);
return v_res_373_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRepo_insideWorkTree(lean_object* v_repo_382_){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; uint8_t v___x_390_; lean_object* v___x_391_; uint8_t v___x_392_; 
v___x_384_ = ((lean_object*)(l_Lake_GitRepo_insideWorkTree___closed__2));
v___x_385_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_386_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_387_, 0, v_repo_382_);
v___x_388_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_389_ = 1;
v___x_390_ = 0;
v___x_391_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_391_, 0, v___x_385_);
lean_ctor_set(v___x_391_, 1, v___x_386_);
lean_ctor_set(v___x_391_, 2, v___x_384_);
lean_ctor_set(v___x_391_, 3, v___x_387_);
lean_ctor_set(v___x_391_, 4, v___x_388_);
lean_ctor_set_uint8(v___x_391_, sizeof(void*)*5, v___x_389_);
lean_ctor_set_uint8(v___x_391_, sizeof(void*)*5 + 1, v___x_390_);
v___x_392_ = l_Lake_testProc(v___x_391_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_insideWorkTree___boxed(lean_object* v_repo_393_, lean_object* v_a_394_){
_start:
{
uint8_t v_res_395_; lean_object* v_r_396_; 
v_res_395_ = l_Lake_GitRepo_insideWorkTree(v_repo_393_);
v_r_396_ = lean_box(v_res_395_);
return v_r_396_;
}
}
static lean_object* _init_l_Lake_GitRepo_fetch___closed__3(void){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_400_ = ((lean_object*)(l_Lake_GitRepo_fetch___closed__0));
v___x_401_ = lean_unsigned_to_nat(4u);
v___x_402_ = lean_mk_empty_array_with_capacity(v___x_401_);
v___x_403_ = lean_array_push(v___x_402_, v___x_400_);
return v___x_403_;
}
}
static lean_object* _init_l_Lake_GitRepo_fetch___closed__4(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_404_ = ((lean_object*)(l_Lake_GitRepo_fetch___closed__1));
v___x_405_ = lean_obj_once(&l_Lake_GitRepo_fetch___closed__3, &l_Lake_GitRepo_fetch___closed__3_once, _init_l_Lake_GitRepo_fetch___closed__3);
v___x_406_ = lean_array_push(v___x_405_, v___x_404_);
return v___x_406_;
}
}
static lean_object* _init_l_Lake_GitRepo_fetch___closed__5(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_407_ = ((lean_object*)(l_Lake_GitRepo_fetch___closed__2));
v___x_408_ = lean_obj_once(&l_Lake_GitRepo_fetch___closed__4, &l_Lake_GitRepo_fetch___closed__4_once, _init_l_Lake_GitRepo_fetch___closed__4);
v___x_409_ = lean_array_push(v___x_408_, v___x_407_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_fetch(lean_object* v_repo_410_, lean_object* v_remote_411_, lean_object* v_a_412_){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; uint8_t v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_414_ = lean_obj_once(&l_Lake_GitRepo_fetch___closed__5, &l_Lake_GitRepo_fetch___closed__5_once, _init_l_Lake_GitRepo_fetch___closed__5);
v___x_415_ = lean_array_push(v___x_414_, v_remote_411_);
v___x_416_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_417_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_418_, 0, v_repo_410_);
v___x_419_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_420_ = 1;
v___x_421_ = 0;
v___x_422_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_422_, 0, v___x_416_);
lean_ctor_set(v___x_422_, 1, v___x_417_);
lean_ctor_set(v___x_422_, 2, v___x_415_);
lean_ctor_set(v___x_422_, 3, v___x_418_);
lean_ctor_set(v___x_422_, 4, v___x_419_);
lean_ctor_set_uint8(v___x_422_, sizeof(void*)*5, v___x_420_);
lean_ctor_set_uint8(v___x_422_, sizeof(void*)*5 + 1, v___x_421_);
v___x_423_ = lean_box(0);
v___x_424_ = l_Lake_proc(v___x_422_, v___x_420_, v___x_423_, v_a_412_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_fetch___boxed(lean_object* v_repo_425_, lean_object* v_remote_426_, lean_object* v_a_427_, lean_object* v_a_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_Lake_GitRepo_fetch(v_repo_425_, v_remote_426_, v_a_427_);
return v_res_429_;
}
}
static lean_object* _init_l_Lake_GitRepo_addWorktreeDetach___closed__3(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_433_ = ((lean_object*)(l_Lake_GitRepo_addWorktreeDetach___closed__0));
v___x_434_ = lean_unsigned_to_nat(5u);
v___x_435_ = lean_mk_empty_array_with_capacity(v___x_434_);
v___x_436_ = lean_array_push(v___x_435_, v___x_433_);
return v___x_436_;
}
}
static lean_object* _init_l_Lake_GitRepo_addWorktreeDetach___closed__4(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_437_ = ((lean_object*)(l_Lake_GitRepo_addWorktreeDetach___closed__1));
v___x_438_ = lean_obj_once(&l_Lake_GitRepo_addWorktreeDetach___closed__3, &l_Lake_GitRepo_addWorktreeDetach___closed__3_once, _init_l_Lake_GitRepo_addWorktreeDetach___closed__3);
v___x_439_ = lean_array_push(v___x_438_, v___x_437_);
return v___x_439_;
}
}
static lean_object* _init_l_Lake_GitRepo_addWorktreeDetach___closed__5(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_440_ = ((lean_object*)(l_Lake_GitRepo_addWorktreeDetach___closed__2));
v___x_441_ = lean_obj_once(&l_Lake_GitRepo_addWorktreeDetach___closed__4, &l_Lake_GitRepo_addWorktreeDetach___closed__4_once, _init_l_Lake_GitRepo_addWorktreeDetach___closed__4);
v___x_442_ = lean_array_push(v___x_441_, v___x_440_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_addWorktreeDetach(lean_object* v_path_443_, lean_object* v_rev_444_, lean_object* v_repo_445_, lean_object* v_a_446_){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; uint8_t v___x_455_; uint8_t v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_448_ = lean_obj_once(&l_Lake_GitRepo_addWorktreeDetach___closed__5, &l_Lake_GitRepo_addWorktreeDetach___closed__5_once, _init_l_Lake_GitRepo_addWorktreeDetach___closed__5);
v___x_449_ = lean_array_push(v___x_448_, v_path_443_);
v___x_450_ = lean_array_push(v___x_449_, v_rev_444_);
v___x_451_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_452_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_453_, 0, v_repo_445_);
v___x_454_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_455_ = 1;
v___x_456_ = 0;
v___x_457_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_457_, 0, v___x_451_);
lean_ctor_set(v___x_457_, 1, v___x_452_);
lean_ctor_set(v___x_457_, 2, v___x_450_);
lean_ctor_set(v___x_457_, 3, v___x_453_);
lean_ctor_set(v___x_457_, 4, v___x_454_);
lean_ctor_set_uint8(v___x_457_, sizeof(void*)*5, v___x_455_);
lean_ctor_set_uint8(v___x_457_, sizeof(void*)*5 + 1, v___x_456_);
v___x_458_ = lean_box(0);
v___x_459_ = l_Lake_proc(v___x_457_, v___x_455_, v___x_458_, v_a_446_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_addWorktreeDetach___boxed(lean_object* v_path_460_, lean_object* v_rev_461_, lean_object* v_repo_462_, lean_object* v_a_463_, lean_object* v_a_464_){
_start:
{
lean_object* v_res_465_; 
v_res_465_ = l_Lake_GitRepo_addWorktreeDetach(v_path_460_, v_rev_461_, v_repo_462_, v_a_463_);
return v_res_465_;
}
}
static lean_object* _init_l_Lake_GitRepo_checkoutBranch___closed__2(void){
_start:
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_468_ = ((lean_object*)(l_Lake_GitRepo_checkoutBranch___closed__0));
v___x_469_ = lean_unsigned_to_nat(3u);
v___x_470_ = lean_mk_empty_array_with_capacity(v___x_469_);
v___x_471_ = lean_array_push(v___x_470_, v___x_468_);
return v___x_471_;
}
}
static lean_object* _init_l_Lake_GitRepo_checkoutBranch___closed__3(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_472_ = ((lean_object*)(l_Lake_GitRepo_checkoutBranch___closed__1));
v___x_473_ = lean_obj_once(&l_Lake_GitRepo_checkoutBranch___closed__2, &l_Lake_GitRepo_checkoutBranch___closed__2_once, _init_l_Lake_GitRepo_checkoutBranch___closed__2);
v___x_474_ = lean_array_push(v___x_473_, v___x_472_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_checkoutBranch(lean_object* v_branch_475_, lean_object* v_repo_476_, lean_object* v_a_477_){
_start:
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v___x_485_; uint8_t v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_479_ = lean_obj_once(&l_Lake_GitRepo_checkoutBranch___closed__3, &l_Lake_GitRepo_checkoutBranch___closed__3_once, _init_l_Lake_GitRepo_checkoutBranch___closed__3);
v___x_480_ = lean_array_push(v___x_479_, v_branch_475_);
v___x_481_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_482_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_483_, 0, v_repo_476_);
v___x_484_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_485_ = 1;
v___x_486_ = 0;
v___x_487_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_487_, 0, v___x_481_);
lean_ctor_set(v___x_487_, 1, v___x_482_);
lean_ctor_set(v___x_487_, 2, v___x_480_);
lean_ctor_set(v___x_487_, 3, v___x_483_);
lean_ctor_set(v___x_487_, 4, v___x_484_);
lean_ctor_set_uint8(v___x_487_, sizeof(void*)*5, v___x_485_);
lean_ctor_set_uint8(v___x_487_, sizeof(void*)*5 + 1, v___x_486_);
v___x_488_ = lean_box(0);
v___x_489_ = l_Lake_proc(v___x_487_, v___x_485_, v___x_488_, v_a_477_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_checkoutBranch___boxed(lean_object* v_branch_490_, lean_object* v_repo_491_, lean_object* v_a_492_, lean_object* v_a_493_){
_start:
{
lean_object* v_res_494_; 
v_res_494_ = l_Lake_GitRepo_checkoutBranch(v_branch_490_, v_repo_491_, v_a_492_);
return v_res_494_;
}
}
static lean_object* _init_l_Lake_GitRepo_checkoutDetach___closed__1(void){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_496_ = ((lean_object*)(l_Lake_GitRepo_checkoutBranch___closed__0));
v___x_497_ = lean_unsigned_to_nat(4u);
v___x_498_ = lean_mk_empty_array_with_capacity(v___x_497_);
v___x_499_ = lean_array_push(v___x_498_, v___x_496_);
return v___x_499_;
}
}
static lean_object* _init_l_Lake_GitRepo_checkoutDetach___closed__2(void){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_500_ = ((lean_object*)(l_Lake_GitRepo_addWorktreeDetach___closed__2));
v___x_501_ = lean_obj_once(&l_Lake_GitRepo_checkoutDetach___closed__1, &l_Lake_GitRepo_checkoutDetach___closed__1_once, _init_l_Lake_GitRepo_checkoutDetach___closed__1);
v___x_502_ = lean_array_push(v___x_501_, v___x_500_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_checkoutDetach(lean_object* v_hash_503_, lean_object* v_repo_504_, lean_object* v_a_505_){
_start:
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; uint8_t v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_507_ = ((lean_object*)(l_Lake_GitRepo_checkoutDetach___closed__0));
v___x_508_ = lean_obj_once(&l_Lake_GitRepo_checkoutDetach___closed__2, &l_Lake_GitRepo_checkoutDetach___closed__2_once, _init_l_Lake_GitRepo_checkoutDetach___closed__2);
v___x_509_ = lean_array_push(v___x_508_, v_hash_503_);
v___x_510_ = lean_array_push(v___x_509_, v___x_507_);
v___x_511_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_512_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_513_, 0, v_repo_504_);
v___x_514_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_515_ = 1;
v___x_516_ = 0;
v___x_517_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_517_, 0, v___x_511_);
lean_ctor_set(v___x_517_, 1, v___x_512_);
lean_ctor_set(v___x_517_, 2, v___x_510_);
lean_ctor_set(v___x_517_, 3, v___x_513_);
lean_ctor_set(v___x_517_, 4, v___x_514_);
lean_ctor_set_uint8(v___x_517_, sizeof(void*)*5, v___x_515_);
lean_ctor_set_uint8(v___x_517_, sizeof(void*)*5 + 1, v___x_516_);
v___x_518_ = lean_box(0);
v___x_519_ = l_Lake_proc(v___x_517_, v___x_515_, v___x_518_, v_a_505_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_checkoutDetach___boxed(lean_object* v_hash_520_, lean_object* v_repo_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Lake_GitRepo_checkoutDetach(v_hash_520_, v_repo_521_, v_a_522_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_gcAuto(lean_object* v_repo_533_, lean_object* v_a_534_){
_start:
{
lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; uint8_t v___x_541_; uint8_t v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_536_ = ((lean_object*)(l_Lake_GitRepo_gcAuto___closed__2));
v___x_537_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_538_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_539_, 0, v_repo_533_);
v___x_540_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_541_ = 1;
v___x_542_ = 0;
v___x_543_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_543_, 0, v___x_537_);
lean_ctor_set(v___x_543_, 1, v___x_538_);
lean_ctor_set(v___x_543_, 2, v___x_536_);
lean_ctor_set(v___x_543_, 3, v___x_539_);
lean_ctor_set(v___x_543_, 4, v___x_540_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*5, v___x_541_);
lean_ctor_set_uint8(v___x_543_, sizeof(void*)*5 + 1, v___x_542_);
v___x_544_ = lean_box(0);
v___x_545_ = l_Lake_proc(v___x_543_, v___x_541_, v___x_544_, v_a_534_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_gcAuto___boxed(lean_object* v_repo_546_, lean_object* v_a_547_, lean_object* v_a_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l_Lake_GitRepo_gcAuto(v_repo_546_, v_a_547_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_clean(lean_object* v_repo_558_, lean_object* v_a_559_){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v___x_566_; uint8_t v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_561_ = ((lean_object*)(l_Lake_GitRepo_clean___closed__2));
v___x_562_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_563_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_564_, 0, v_repo_558_);
v___x_565_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_566_ = 1;
v___x_567_ = 0;
v___x_568_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_568_, 0, v___x_562_);
lean_ctor_set(v___x_568_, 1, v___x_563_);
lean_ctor_set(v___x_568_, 2, v___x_561_);
lean_ctor_set(v___x_568_, 3, v___x_564_);
lean_ctor_set(v___x_568_, 4, v___x_565_);
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*5, v___x_566_);
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*5 + 1, v___x_567_);
v___x_569_ = lean_box(0);
v___x_570_ = l_Lake_proc(v___x_568_, v___x_566_, v___x_569_, v_a_559_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_clean___boxed(lean_object* v_repo_571_, lean_object* v_a_572_, lean_object* v_a_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l_Lake_GitRepo_clean(v_repo_571_, v_a_572_);
return v_res_574_;
}
}
static lean_object* _init_l_Lake_GitRepo_resolveRevision_x3f___closed__2(void){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; 
v___x_577_ = ((lean_object*)(l_Lake_GitRepo_insideWorkTree___closed__0));
v___x_578_ = lean_unsigned_to_nat(4u);
v___x_579_ = lean_mk_empty_array_with_capacity(v___x_578_);
v___x_580_ = lean_array_push(v___x_579_, v___x_577_);
return v___x_580_;
}
}
static lean_object* _init_l_Lake_GitRepo_resolveRevision_x3f___closed__3(void){
_start:
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_581_ = ((lean_object*)(l_Lake_GitRepo_resolveRevision_x3f___closed__0));
v___x_582_ = lean_obj_once(&l_Lake_GitRepo_resolveRevision_x3f___closed__2, &l_Lake_GitRepo_resolveRevision_x3f___closed__2_once, _init_l_Lake_GitRepo_resolveRevision_x3f___closed__2);
v___x_583_ = lean_array_push(v___x_582_, v___x_581_);
return v___x_583_;
}
}
static lean_object* _init_l_Lake_GitRepo_resolveRevision_x3f___closed__4(void){
_start:
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_584_ = ((lean_object*)(l_Lake_GitRepo_resolveRevision_x3f___closed__1));
v___x_585_ = lean_obj_once(&l_Lake_GitRepo_resolveRevision_x3f___closed__3, &l_Lake_GitRepo_resolveRevision_x3f___closed__3_once, _init_l_Lake_GitRepo_resolveRevision_x3f___closed__3);
v___x_586_ = lean_array_push(v___x_585_, v___x_584_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRevision_x3f(lean_object* v_rev_587_, lean_object* v_repo_588_){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; uint8_t v___x_596_; uint8_t v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_590_ = lean_obj_once(&l_Lake_GitRepo_resolveRevision_x3f___closed__4, &l_Lake_GitRepo_resolveRevision_x3f___closed__4_once, _init_l_Lake_GitRepo_resolveRevision_x3f___closed__4);
v___x_591_ = lean_array_push(v___x_590_, v_rev_587_);
v___x_592_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_593_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_594_, 0, v_repo_588_);
v___x_595_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_596_ = 1;
v___x_597_ = 0;
v___x_598_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_598_, 0, v___x_592_);
lean_ctor_set(v___x_598_, 1, v___x_593_);
lean_ctor_set(v___x_598_, 2, v___x_591_);
lean_ctor_set(v___x_598_, 3, v___x_594_);
lean_ctor_set(v___x_598_, 4, v___x_595_);
lean_ctor_set_uint8(v___x_598_, sizeof(void*)*5, v___x_596_);
lean_ctor_set_uint8(v___x_598_, sizeof(void*)*5 + 1, v___x_597_);
v___x_599_ = l_Lake_captureProc_x3f(v___x_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRevision_x3f___boxed(lean_object* v_rev_600_, lean_object* v_repo_601_, lean_object* v_a_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_Lake_GitRepo_resolveRevision_x3f(v_rev_600_, v_repo_601_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_findCommit_x3f(lean_object* v_rev_605_, lean_object* v_repo_606_){
_start:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; uint8_t v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_608_ = ((lean_object*)(l_Lake_GitRepo_findCommit_x3f___closed__0));
v___x_609_ = lean_string_append(v_rev_605_, v___x_608_);
v___x_610_ = lean_obj_once(&l_Lake_GitRepo_resolveRevision_x3f___closed__4, &l_Lake_GitRepo_resolveRevision_x3f___closed__4_once, _init_l_Lake_GitRepo_resolveRevision_x3f___closed__4);
v___x_611_ = lean_array_push(v___x_610_, v___x_609_);
v___x_612_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_613_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_614_, 0, v_repo_606_);
v___x_615_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_616_ = 1;
v___x_617_ = 0;
v___x_618_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_618_, 0, v___x_612_);
lean_ctor_set(v___x_618_, 1, v___x_613_);
lean_ctor_set(v___x_618_, 2, v___x_611_);
lean_ctor_set(v___x_618_, 3, v___x_614_);
lean_ctor_set(v___x_618_, 4, v___x_615_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*5, v___x_616_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*5 + 1, v___x_617_);
v___x_619_ = l_Lake_captureProc_x3f(v___x_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_findCommit_x3f___boxed(lean_object* v_rev_620_, lean_object* v_repo_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lake_GitRepo_findCommit_x3f(v_rev_620_, v_repo_621_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRevision(lean_object* v_rev_626_, lean_object* v_repo_627_, lean_object* v_a_628_){
_start:
{
uint8_t v___x_630_; 
v___x_630_ = l_Lake_GitRev_isFullSha1(v_rev_626_);
if (v___x_630_ == 0)
{
lean_object* v___x_631_; 
lean_inc_ref(v_repo_627_);
lean_inc_ref(v_rev_626_);
v___x_631_ = l_Lake_GitRepo_resolveRevision_x3f(v_rev_626_, v_repo_627_);
if (lean_obj_tag(v___x_631_) == 1)
{
lean_object* v_val_632_; lean_object* v___x_633_; 
lean_dec_ref(v_repo_627_);
lean_dec_ref(v_rev_626_);
v_val_632_ = lean_ctor_get(v___x_631_, 0);
lean_inc(v_val_632_);
lean_dec_ref_known(v___x_631_, 1);
v___x_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_633_, 0, v_val_632_);
lean_ctor_set(v___x_633_, 1, v_a_628_);
return v___x_633_;
}
else
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; uint8_t v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
lean_dec(v___x_631_);
v___x_634_ = ((lean_object*)(l_Lake_GitRepo_resolveRevision___closed__0));
v___x_635_ = lean_string_append(v_repo_627_, v___x_634_);
v___x_636_ = lean_string_append(v___x_635_, v_rev_626_);
lean_dec_ref(v_rev_626_);
v___x_637_ = ((lean_object*)(l_Lake_GitRepo_resolveRevision___closed__1));
v___x_638_ = lean_string_append(v___x_636_, v___x_637_);
v___x_639_ = 3;
v___x_640_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_640_, 0, v___x_638_);
lean_ctor_set_uint8(v___x_640_, sizeof(void*)*1, v___x_639_);
v___x_641_ = lean_array_get_size(v_a_628_);
v___x_642_ = lean_array_push(v_a_628_, v___x_640_);
v___x_643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_641_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
return v___x_643_;
}
}
else
{
lean_object* v___x_644_; 
lean_dec_ref(v_repo_627_);
v___x_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_644_, 0, v_rev_626_);
lean_ctor_set(v___x_644_, 1, v_a_628_);
return v___x_644_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRevision___boxed(lean_object* v_rev_645_, lean_object* v_repo_646_, lean_object* v_a_647_, lean_object* v_a_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l_Lake_GitRepo_resolveRevision(v_rev_645_, v_repo_646_, v_a_647_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevision_x3f(lean_object* v_repo_650_){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_652_ = ((lean_object*)(l_Lake_GitRev_head___closed__0));
v___x_653_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_652_, v_repo_650_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevision_x3f___boxed(lean_object* v_repo_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Lake_GitRepo_getHeadRevision_x3f(v_repo_654_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevision(lean_object* v_repo_658_, lean_object* v_a_659_){
_start:
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = ((lean_object*)(l_Lake_GitRev_head___closed__0));
lean_inc_ref(v_repo_658_);
v___x_662_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_661_, v_repo_658_);
if (lean_obj_tag(v___x_662_) == 1)
{
lean_object* v_val_663_; lean_object* v___x_664_; 
lean_dec_ref(v_repo_658_);
v_val_663_ = lean_ctor_get(v___x_662_, 0);
lean_inc(v_val_663_);
lean_dec_ref_known(v___x_662_, 1);
v___x_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_664_, 0, v_val_663_);
lean_ctor_set(v___x_664_, 1, v_a_659_);
return v___x_664_;
}
else
{
lean_object* v___x_665_; lean_object* v___x_666_; uint8_t v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
lean_dec(v___x_662_);
v___x_665_ = ((lean_object*)(l_Lake_GitRepo_getHeadRevision___closed__0));
v___x_666_ = lean_string_append(v_repo_658_, v___x_665_);
v___x_667_ = 3;
v___x_668_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_668_, 0, v___x_666_);
lean_ctor_set_uint8(v___x_668_, sizeof(void*)*1, v___x_667_);
v___x_669_ = lean_array_get_size(v_a_659_);
v___x_670_ = lean_array_push(v_a_659_, v___x_668_);
v___x_671_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_671_, 0, v___x_669_);
lean_ctor_set(v___x_671_, 1, v___x_670_);
return v___x_671_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevision___boxed(lean_object* v_repo_672_, lean_object* v_a_673_, lean_object* v_a_674_){
_start:
{
lean_object* v_res_675_; 
v_res_675_ = l_Lake_GitRepo_getHeadRevision(v_repo_672_, v_a_673_);
return v_res_675_;
}
}
static lean_object* _init_l_Lake_GitRepo_fetchRevision_x3f___closed__1(void){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_677_ = ((lean_object*)(l_Lake_GitRepo_fetch___closed__0));
v___x_678_ = lean_unsigned_to_nat(6u);
v___x_679_ = lean_mk_empty_array_with_capacity(v___x_678_);
v___x_680_ = lean_array_push(v___x_679_, v___x_677_);
return v___x_680_;
}
}
static lean_object* _init_l_Lake_GitRepo_fetchRevision_x3f___closed__2(void){
_start:
{
lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_681_ = ((lean_object*)(l_Lake_GitRepo_fetch___closed__1));
v___x_682_ = lean_obj_once(&l_Lake_GitRepo_fetchRevision_x3f___closed__1, &l_Lake_GitRepo_fetchRevision_x3f___closed__1_once, _init_l_Lake_GitRepo_fetchRevision_x3f___closed__1);
v___x_683_ = lean_array_push(v___x_682_, v___x_681_);
return v___x_683_;
}
}
static lean_object* _init_l_Lake_GitRepo_fetchRevision_x3f___closed__3(void){
_start:
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_684_ = ((lean_object*)(l_Lake_GitRepo_fetch___closed__2));
v___x_685_ = lean_obj_once(&l_Lake_GitRepo_fetchRevision_x3f___closed__2, &l_Lake_GitRepo_fetchRevision_x3f___closed__2_once, _init_l_Lake_GitRepo_fetchRevision_x3f___closed__2);
v___x_686_ = lean_array_push(v___x_685_, v___x_684_);
return v___x_686_;
}
}
static lean_object* _init_l_Lake_GitRepo_fetchRevision_x3f___closed__4(void){
_start:
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_687_ = ((lean_object*)(l_Lake_GitRepo_fetchRevision_x3f___closed__0));
v___x_688_ = lean_obj_once(&l_Lake_GitRepo_fetchRevision_x3f___closed__3, &l_Lake_GitRepo_fetchRevision_x3f___closed__3_once, _init_l_Lake_GitRepo_fetchRevision_x3f___closed__3);
v___x_689_ = lean_array_push(v___x_688_, v___x_687_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_fetchRevision_x3f(lean_object* v_repo_691_, lean_object* v_remote_692_, lean_object* v_rev_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_a_697_; lean_object* v_a_698_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v_args_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; uint8_t v___x_708_; uint8_t v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; uint8_t v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___y_717_; uint8_t v___y_718_; 
v___x_700_ = lean_obj_once(&l_Lake_GitRepo_fetchRevision_x3f___closed__4, &l_Lake_GitRepo_fetchRevision_x3f___closed__4_once, _init_l_Lake_GitRepo_fetchRevision_x3f___closed__4);
v___x_701_ = lean_array_push(v___x_700_, v_remote_692_);
v_args_702_ = lean_array_push(v___x_701_, v_rev_693_);
v___x_703_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_704_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
lean_inc_ref(v_repo_691_);
v___x_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_705_, 0, v_repo_691_);
v___x_706_ = lean_unsigned_to_nat(0u);
v___x_707_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_708_ = 1;
v___x_709_ = 0;
v___x_710_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_710_, 0, v___x_703_);
lean_ctor_set(v___x_710_, 1, v___x_704_);
lean_ctor_set(v___x_710_, 2, v_args_702_);
lean_ctor_set(v___x_710_, 3, v___x_705_);
lean_ctor_set(v___x_710_, 4, v___x_707_);
lean_ctor_set_uint8(v___x_710_, sizeof(void*)*5, v___x_708_);
lean_ctor_set_uint8(v___x_710_, sizeof(void*)*5 + 1, v___x_709_);
v___x_711_ = lean_box(0);
v___x_712_ = lean_array_get_size(v_a_694_);
lean_inc_ref(v___x_710_);
v___x_713_ = l_Lake_mkCmdLog(v___x_710_);
v___x_714_ = 0;
v___x_715_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_715_, 0, v___x_713_);
lean_ctor_set_uint8(v___x_715_, sizeof(void*)*1, v___x_714_);
v___x_716_ = lean_array_push(v_a_694_, v___x_715_);
{
struct lean_results_1 _res = l_IO_Process_output(v___x_710_, v___x_711_);
v___y_717_ = _res.v0;
v___y_718_ = _res.v1;
}
if (v___y_718_ == 0)
{
uint32_t v_exitCode_719_; lean_object* v_stdout_720_; lean_object* v_stderr_721_; uint32_t v___x_722_; uint8_t v___x_723_; lean_object* v___y_725_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___y_759_; lean_object* v___x_760_; uint8_t v___x_761_; 
v_exitCode_719_ = lean_ctor_get_uint32(v___y_717_, sizeof(void*)*2);
v_stdout_720_ = lean_ctor_get(v___y_717_, 0);
lean_inc_ref(v_stdout_720_);
v_stderr_721_ = lean_ctor_get(v___y_717_, 1);
lean_inc_ref(v_stderr_721_);
lean_dec(v___y_717_);
v___x_722_ = 0;
v___x_723_ = lean_uint32_dec_eq(v_exitCode_719_, v___x_722_);
v___x_757_ = lean_box(v___x_723_);
v___x_758_ = lean_box(v___x_714_);
v___y_759_ = lean_alloc_closure((void*)(l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0___boxed), 5, 2);
lean_closure_set(v___y_759_, 0, v___x_757_);
lean_closure_set(v___y_759_, 1, v___x_758_);
v___x_760_ = lean_string_utf8_byte_size(v_stdout_720_);
v___x_761_ = lean_nat_dec_eq(v___x_760_, v___x_706_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v_a_768_; lean_object* v_a_769_; lean_object* v___x_770_; 
v___x_762_ = ((lean_object*)(l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__0));
v___x_763_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_763_, 0, v_stdout_720_);
lean_ctor_set(v___x_763_, 1, v___x_706_);
lean_ctor_set(v___x_763_, 2, v___x_760_);
v___x_764_ = l_String_Slice_trimAscii(v___x_763_);
v___x_765_ = l_String_Slice_toString(v___x_764_);
lean_dec_ref(v___x_764_);
v___x_766_ = lean_string_append(v___x_762_, v___x_765_);
lean_dec_ref(v___x_765_);
v___x_767_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__0(v___x_723_, v___x_714_, v___x_766_, v___x_716_);
v_a_768_ = lean_ctor_get(v___x_767_, 0);
lean_inc(v_a_768_);
v_a_769_ = lean_ctor_get(v___x_767_, 1);
lean_inc(v_a_769_);
lean_dec_ref(v___x_767_);
v___x_770_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1(v_stderr_721_, v___x_706_, v___y_759_, v_a_768_, v_a_769_);
v___y_725_ = v___x_770_;
goto v___jp_724_;
}
else
{
lean_object* v___x_771_; lean_object* v___x_772_; 
lean_dec_ref(v_stdout_720_);
v___x_771_ = lean_box(0);
v___x_772_ = l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___lam__1(v_stderr_721_, v___x_706_, v___y_759_, v___x_771_, v___x_716_);
v___y_725_ = v___x_772_;
goto v___jp_724_;
}
v___jp_724_:
{
if (lean_ptr_tag(v___y_725_) == 0)
{
if (v___x_723_ == 0)
{
lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_733_; 
lean_dec_ref(v_repo_691_);
v_a_726_ = lean_ctor_get(v___y_725_, 1);
v_isSharedCheck_733_ = !lean_is_exclusive(v___y_725_);
if (v_isSharedCheck_733_ == 0)
{
lean_object* v_unused_734_; 
v_unused_734_ = lean_ctor_get(v___y_725_, 0);
lean_dec(v_unused_734_);
v___x_728_ = v___y_725_;
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_dec(v___y_725_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 0, v___x_711_);
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_711_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_a_726_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
else
{
lean_object* v_a_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_753_; 
v_a_735_ = lean_ctor_get(v___y_725_, 1);
v_isSharedCheck_753_ = !lean_is_exclusive(v___y_725_);
if (v_isSharedCheck_753_ == 0)
{
lean_object* v_unused_754_; 
v_unused_754_ = lean_ctor_get(v___y_725_, 0);
lean_dec(v_unused_754_);
v___x_737_ = v___y_725_;
v_isShared_738_ = v_isSharedCheck_753_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_a_735_);
lean_dec(v___y_725_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_753_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_739_ = ((lean_object*)(l_Lake_GitRev_fetchHead___closed__0));
lean_inc_ref(v_repo_691_);
v___x_740_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_739_, v_repo_691_);
if (lean_obj_tag(v___x_740_) == 1)
{
lean_object* v___x_742_; 
lean_dec_ref(v_repo_691_);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 0, v___x_740_);
v___x_742_ = v___x_737_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v_a_735_);
v___x_742_ = v_reuseFailAlloc_743_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
return v___x_742_;
}
}
else
{
lean_object* v___x_744_; lean_object* v___x_745_; uint8_t v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_751_; 
lean_dec(v___x_740_);
v___x_744_ = ((lean_object*)(l_Lake_GitRepo_fetchRevision_x3f___closed__5));
v___x_745_ = lean_string_append(v_repo_691_, v___x_744_);
v___x_746_ = 3;
v___x_747_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_747_, 0, v___x_745_);
lean_ctor_set_uint8(v___x_747_, sizeof(void*)*1, v___x_746_);
v___x_748_ = lean_array_get_size(v_a_735_);
v___x_749_ = lean_array_push(v_a_735_, v___x_747_);
if (v_isShared_738_ == 0)
{
lean_ctor_set_tag(v___x_737_, 1);
lean_ctor_set(v___x_737_, 1, v___x_749_);
lean_ctor_set(v___x_737_, 0, v___x_748_);
v___x_751_ = v___x_737_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v___x_748_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v___x_749_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
return v___x_751_;
}
}
}
}
}
else
{
lean_object* v_a_755_; lean_object* v_a_756_; 
lean_dec_ref(v_repo_691_);
v_a_755_ = lean_ctor_get(v___y_725_, 0);
lean_inc(v_a_755_);
v_a_756_ = lean_ctor_get(v___y_725_, 1);
lean_inc(v_a_756_);
lean_dec_ref_known(v___y_725_, 2);
v_a_697_ = v_a_755_;
v_a_698_ = v_a_756_;
goto v___jp_696_;
}
}
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
lean_dec_ref(v_repo_691_);
v___x_773_ = ((lean_object*)(l___private_Lake_Util_Git_0__Lake_GitRepo_testExecGit___closed__1));
v___x_774_ = lean_io_error_to_string(v___y_717_);
v___x_775_ = lean_string_append(v___x_773_, v___x_774_);
lean_dec_ref(v___x_774_);
v___x_776_ = 3;
v___x_777_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_777_, 0, v___x_775_);
lean_ctor_set_uint8(v___x_777_, sizeof(void*)*1, v___x_776_);
v___x_778_ = lean_array_push(v___x_716_, v___x_777_);
v_a_697_ = v___x_712_;
v_a_698_ = v___x_778_;
goto v___jp_696_;
}
v___jp_696_:
{
lean_object* v___x_699_; 
v___x_699_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_699_, 0, v_a_697_);
lean_ctor_set(v___x_699_, 1, v_a_698_);
return v___x_699_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_fetchRevision_x3f___boxed(lean_object* v_repo_779_, lean_object* v_remote_780_, lean_object* v_rev_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_Lake_GitRepo_fetchRevision_x3f(v_repo_779_, v_remote_780_, v_rev_781_, v_a_782_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg(){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg___closed__0));
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg___boxed(lean_object* v___dummy_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg();
return v_res_790_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0(void){
_start:
{
lean_object* v___x_791_; 
v___x_791_ = l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___redArg();
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0(lean_object* v_s_792_){
_start:
{
lean_object* v___x_793_; 
v___x_793_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___boxed(lean_object* v_s_794_){
_start:
{
lean_object* v_res_795_; 
v_res_795_ = l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0(v_s_794_);
lean_dec_ref(v_s_794_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___redArg(lean_object* v___x_796_, lean_object* v___x_797_, lean_object* v___x_798_, lean_object* v_a_799_, lean_object* v_b_800_){
_start:
{
lean_object* v_it_802_; lean_object* v_startInclusive_803_; lean_object* v_endExclusive_804_; 
if (!lean_is_scalar(v_a_799_))
{
lean_object* v_currPos_809_; lean_object* v_searcher_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_833_; 
v_currPos_809_ = lean_ctor_get(v_a_799_, 0);
v_searcher_810_ = lean_ctor_get(v_a_799_, 1);
v_isSharedCheck_833_ = !lean_is_exclusive(v_a_799_);
if (v_isSharedCheck_833_ == 0)
{
v___x_812_ = v_a_799_;
v_isShared_813_ = v_isSharedCheck_833_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_searcher_810_);
lean_inc(v_currPos_809_);
lean_dec(v_a_799_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_833_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
uint8_t v_decide_814_; 
v_decide_814_ = lean_nat_dec_eq(v_searcher_810_, v___x_798_);
if (v_decide_814_ == 0)
{
uint32_t v___x_815_; uint32_t v___x_816_; uint8_t v___x_817_; 
v___x_815_ = 10;
v___x_816_ = lean_string_utf8_get_fast(v___x_796_, v_searcher_810_);
v___x_817_ = lean_uint32_dec_eq(v___x_816_, v___x_815_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; lean_object* v___x_820_; 
v___x_818_ = lean_string_utf8_next_fast(v___x_796_, v_searcher_810_);
lean_dec(v_searcher_810_);
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 1, v___x_818_);
v___x_820_ = v___x_812_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v_currPos_809_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v___x_818_);
v___x_820_ = v_reuseFailAlloc_822_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
v_a_799_ = v___x_820_;
goto _start;
}
}
else
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v_slice_826_; lean_object* v_nextIt_828_; 
v___x_823_ = lean_string_utf8_next_fast(v___x_796_, v_searcher_810_);
v___x_824_ = lean_nat_sub(v___x_823_, v_searcher_810_);
v___x_825_ = lean_nat_add(v_searcher_810_, v___x_824_);
lean_dec(v___x_824_);
v_slice_826_ = l_String_Slice_subslice_x21(v___x_797_, v_currPos_809_, v_searcher_810_);
lean_inc(v___x_825_);
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 1, v___x_825_);
lean_ctor_set(v___x_812_, 0, v___x_825_);
v_nextIt_828_ = v___x_812_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v___x_825_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v___x_825_);
v_nextIt_828_ = v_reuseFailAlloc_831_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
lean_object* v_startInclusive_829_; lean_object* v_endExclusive_830_; 
v_startInclusive_829_ = lean_ctor_get(v_slice_826_, 0);
lean_inc(v_startInclusive_829_);
v_endExclusive_830_ = lean_ctor_get(v_slice_826_, 1);
lean_inc(v_endExclusive_830_);
lean_dec_ref(v_slice_826_);
v_it_802_ = v_nextIt_828_;
v_startInclusive_803_ = v_startInclusive_829_;
v_endExclusive_804_ = v_endExclusive_830_;
goto v___jp_801_;
}
}
}
else
{
lean_object* v___x_832_; 
lean_del_object(v___x_812_);
lean_dec(v_searcher_810_);
v___x_832_ = lean_box(1);
lean_inc(v___x_798_);
v_it_802_ = v___x_832_;
v_startInclusive_803_ = v_currPos_809_;
v_endExclusive_804_ = v___x_798_;
goto v___jp_801_;
}
}
}
else
{
lean_dec(v___x_798_);
lean_dec_ref(v___x_796_);
return v_b_800_;
}
v___jp_801_:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
lean_inc_ref(v___x_796_);
v___x_805_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_805_, 0, v___x_796_);
lean_ctor_set(v___x_805_, 1, v_startInclusive_803_);
lean_ctor_set(v___x_805_, 2, v_endExclusive_804_);
v___x_806_ = l_String_Slice_toString(v___x_805_);
lean_dec_ref_known(v___x_805_, 3);
v___x_807_ = lean_array_push(v_b_800_, v___x_806_);
v_a_799_ = v_it_802_;
v_b_800_ = v___x_807_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___redArg___boxed(lean_object* v___x_834_, lean_object* v___x_835_, lean_object* v___x_836_, lean_object* v_a_837_, lean_object* v_b_838_){
_start:
{
lean_object* v_res_839_; 
v_res_839_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___redArg(v___x_834_, v___x_835_, v___x_836_, v_a_837_, v_b_838_);
lean_dec_ref(v___x_835_);
return v_res_839_;
}
}
static lean_object* _init_l_Lake_GitRepo_getHeadRevisions___closed__3(void){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_848_ = ((lean_object*)(l_Lake_GitRepo_getHeadRevisions___closed__2));
v___x_849_ = lean_unsigned_to_nat(2u);
v___x_850_ = lean_mk_empty_array_with_capacity(v___x_849_);
v___x_851_ = lean_array_push(v___x_850_, v___x_848_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevisions(lean_object* v_repo_852_, lean_object* v_n_853_, lean_object* v_a_854_){
_start:
{
lean_object* v___y_857_; lean_object* v_args_903_; lean_object* v___x_904_; uint8_t v___x_905_; 
v_args_903_ = ((lean_object*)(l_Lake_GitRepo_getHeadRevisions___closed__1));
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = lean_nat_dec_eq(v_n_853_, v___x_904_);
if (v___x_905_ == 0)
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_906_ = l_Nat_reprFast(v_n_853_);
v___x_907_ = lean_obj_once(&l_Lake_GitRepo_getHeadRevisions___closed__3, &l_Lake_GitRepo_getHeadRevisions___closed__3_once, _init_l_Lake_GitRepo_getHeadRevisions___closed__3);
v___x_908_ = lean_array_push(v___x_907_, v___x_906_);
v___x_909_ = l_Array_append___redArg(v_args_903_, v___x_908_);
lean_dec_ref(v___x_908_);
v___y_857_ = v___x_909_;
goto v___jp_856_;
}
else
{
v___y_857_ = v_args_903_;
goto v___jp_856_;
}
v___jp_856_:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; uint8_t v___x_863_; uint8_t v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_858_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_859_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_860_, 0, v_repo_852_);
v___x_861_ = lean_unsigned_to_nat(0u);
v___x_862_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_863_ = 1;
v___x_864_ = 0;
v___x_865_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_865_, 0, v___x_858_);
lean_ctor_set(v___x_865_, 1, v___x_859_);
lean_ctor_set(v___x_865_, 2, v___y_857_);
lean_ctor_set(v___x_865_, 3, v___x_860_);
lean_ctor_set(v___x_865_, 4, v___x_862_);
lean_ctor_set_uint8(v___x_865_, sizeof(void*)*5, v___x_863_);
lean_ctor_set_uint8(v___x_865_, sizeof(void*)*5 + 1, v___x_864_);
v___x_866_ = l_Lake_captureProc_x27(v___x_865_, v_a_854_);
if (lean_ptr_tag(v___x_866_) == 0)
{
lean_object* v_a_867_; lean_object* v_a_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_893_; 
v_a_867_ = lean_ctor_get(v___x_866_, 0);
v_a_868_ = lean_ctor_get(v___x_866_, 1);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_866_);
if (v_isSharedCheck_893_ == 0)
{
v___x_870_ = v___x_866_;
v_isShared_871_ = v_isSharedCheck_893_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_a_868_);
lean_inc(v_a_867_);
lean_dec(v___x_866_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_893_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v_stdout_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v_str_876_; lean_object* v_startInclusive_877_; lean_object* v_endExclusive_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_892_; 
v_stdout_872_ = lean_ctor_get(v_a_867_, 0);
lean_inc_ref(v_stdout_872_);
lean_dec(v_a_867_);
v___x_873_ = lean_string_utf8_byte_size(v_stdout_872_);
v___x_874_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_874_, 0, v_stdout_872_);
lean_ctor_set(v___x_874_, 1, v___x_861_);
lean_ctor_set(v___x_874_, 2, v___x_873_);
v___x_875_ = l_String_Slice_trimAscii(v___x_874_);
v_str_876_ = lean_ctor_get(v___x_875_, 0);
v_startInclusive_877_ = lean_ctor_get(v___x_875_, 1);
v_endExclusive_878_ = lean_ctor_get(v___x_875_, 2);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_875_);
if (v_isSharedCheck_892_ == 0)
{
v___x_880_ = v___x_875_;
v_isShared_881_ = v_isSharedCheck_892_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_endExclusive_878_);
lean_inc(v_startInclusive_877_);
lean_inc(v_str_876_);
lean_dec(v___x_875_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_892_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_885_; 
v___x_882_ = lean_string_utf8_extract_fast(v_str_876_, v_startInclusive_877_, v_endExclusive_878_);
lean_dec(v_endExclusive_878_);
lean_dec(v_startInclusive_877_);
lean_dec_ref(v_str_876_);
v___x_883_ = lean_string_utf8_byte_size(v___x_882_);
lean_inc_ref(v___x_882_);
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 2, v___x_883_);
lean_ctor_set(v___x_880_, 1, v___x_861_);
lean_ctor_set(v___x_880_, 0, v___x_882_);
v___x_885_ = v___x_880_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v___x_882_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v___x_861_);
lean_ctor_set(v_reuseFailAlloc_891_, 2, v___x_883_);
v___x_885_ = v_reuseFailAlloc_891_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_889_; 
v___x_886_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0);
v___x_887_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___redArg(v___x_882_, v___x_885_, v___x_883_, v___x_886_, v___x_862_);
lean_dec_ref(v___x_885_);
if (v_isShared_871_ == 0)
{
lean_ctor_set(v___x_870_, 0, v___x_887_);
v___x_889_ = v___x_870_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___x_887_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v_a_868_);
v___x_889_ = v_reuseFailAlloc_890_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
return v___x_889_;
}
}
}
}
}
else
{
lean_object* v_a_894_; lean_object* v_a_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_902_; 
v_a_894_ = lean_ctor_get(v___x_866_, 0);
v_a_895_ = lean_ctor_get(v___x_866_, 1);
v_isSharedCheck_902_ = !lean_is_exclusive(v___x_866_);
if (v_isSharedCheck_902_ == 0)
{
v___x_897_ = v___x_866_;
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_a_895_);
lean_inc(v_a_894_);
lean_dec(v___x_866_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_900_; 
if (v_isShared_898_ == 0)
{
v___x_900_ = v___x_897_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_a_894_);
lean_ctor_set(v_reuseFailAlloc_901_, 1, v_a_895_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getHeadRevisions___boxed(lean_object* v_repo_910_, lean_object* v_n_911_, lean_object* v_a_912_, lean_object* v_a_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Lake_GitRepo_getHeadRevisions(v_repo_910_, v_n_911_, v_a_912_);
lean_dec(v_n_911_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1(lean_object* v___x_915_, lean_object* v___x_916_, lean_object* v___x_917_, lean_object* v_inst_918_, lean_object* v_R_919_, lean_object* v_a_920_, lean_object* v_b_921_){
_start:
{
lean_object* v___x_922_; 
v___x_922_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___redArg(v___x_915_, v___x_916_, v___x_917_, v_a_920_, v_b_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___boxed(lean_object* v___x_923_, lean_object* v___x_924_, lean_object* v___x_925_, lean_object* v_inst_926_, lean_object* v_R_927_, lean_object* v_a_928_, lean_object* v_b_929_){
_start:
{
lean_object* v_res_930_; 
v_res_930_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1(v___x_923_, v___x_924_, v___x_925_, v_inst_926_, v_R_927_, v_a_928_, v_b_929_);
lean_dec_ref(v___x_924_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRemoteRevision(lean_object* v_rev_931_, lean_object* v_remote_932_, lean_object* v_repo_933_, lean_object* v_a_934_){
_start:
{
lean_object* v_rev_937_; lean_object* v___y_938_; uint8_t v___x_940_; 
v___x_940_ = l_Lake_GitRev_isFullSha1(v_rev_931_);
if (v___x_940_ == 0)
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_941_ = ((lean_object*)(l_Lake_GitRev_withRemote___closed__0));
v___x_942_ = lean_string_append(v_remote_932_, v___x_941_);
v___x_943_ = lean_string_append(v___x_942_, v_rev_931_);
lean_inc_ref(v_repo_933_);
v___x_944_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_943_, v_repo_933_);
if (lean_obj_tag(v___x_944_) == 1)
{
lean_object* v_val_945_; 
lean_dec_ref(v_repo_933_);
lean_dec_ref(v_rev_931_);
v_val_945_ = lean_ctor_get(v___x_944_, 0);
lean_inc(v_val_945_);
lean_dec_ref_known(v___x_944_, 1);
v_rev_937_ = v_val_945_;
v___y_938_ = v_a_934_;
goto v___jp_936_;
}
else
{
lean_object* v___x_946_; 
lean_dec(v___x_944_);
lean_inc_ref(v_repo_933_);
lean_inc_ref(v_rev_931_);
v___x_946_ = l_Lake_GitRepo_resolveRevision_x3f(v_rev_931_, v_repo_933_);
if (lean_obj_tag(v___x_946_) == 1)
{
lean_object* v_val_947_; 
lean_dec_ref(v_repo_933_);
lean_dec_ref(v_rev_931_);
v_val_947_ = lean_ctor_get(v___x_946_, 0);
lean_inc(v_val_947_);
lean_dec_ref_known(v___x_946_, 1);
v_rev_937_ = v_val_947_;
v___y_938_ = v_a_934_;
goto v___jp_936_;
}
else
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; uint8_t v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; 
lean_dec(v___x_946_);
v___x_948_ = ((lean_object*)(l_Lake_GitRepo_resolveRevision___closed__0));
v___x_949_ = lean_string_append(v_repo_933_, v___x_948_);
v___x_950_ = lean_string_append(v___x_949_, v_rev_931_);
lean_dec_ref(v_rev_931_);
v___x_951_ = ((lean_object*)(l_Lake_GitRepo_resolveRevision___closed__1));
v___x_952_ = lean_string_append(v___x_950_, v___x_951_);
v___x_953_ = 3;
v___x_954_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_954_, 0, v___x_952_);
lean_ctor_set_uint8(v___x_954_, sizeof(void*)*1, v___x_953_);
v___x_955_ = lean_array_get_size(v_a_934_);
v___x_956_ = lean_array_push(v_a_934_, v___x_954_);
v___x_957_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_957_, 0, v___x_955_);
lean_ctor_set(v___x_957_, 1, v___x_956_);
return v___x_957_;
}
}
}
else
{
lean_object* v___x_958_; 
lean_dec_ref(v_repo_933_);
lean_dec_ref(v_remote_932_);
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v_rev_931_);
lean_ctor_set(v___x_958_, 1, v_a_934_);
return v___x_958_;
}
v___jp_936_:
{
lean_object* v___x_939_; 
v___x_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_939_, 0, v_rev_937_);
lean_ctor_set(v___x_939_, 1, v___y_938_);
return v___x_939_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_resolveRemoteRevision___boxed(lean_object* v_rev_959_, lean_object* v_remote_960_, lean_object* v_repo_961_, lean_object* v_a_962_, lean_object* v_a_963_){
_start:
{
lean_object* v_res_964_; 
v_res_964_ = l_Lake_GitRepo_resolveRemoteRevision(v_rev_959_, v_remote_960_, v_repo_961_, v_a_962_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_findRemoteRevision(lean_object* v_repo_965_, lean_object* v_rev_x3f_966_, lean_object* v_remote_967_, lean_object* v_a_968_){
_start:
{
lean_object* v___x_970_; 
lean_inc_ref(v_remote_967_);
lean_inc_ref(v_repo_965_);
v___x_970_ = l_Lake_GitRepo_fetch(v_repo_965_, v_remote_967_, v_a_968_);
if (lean_ptr_tag(v___x_970_) == 0)
{
if (!lean_is_scalar(v_rev_x3f_966_))
{
lean_object* v_a_974_; lean_object* v_val_975_; lean_object* v___x_976_; 
v_a_974_ = lean_ctor_get(v___x_970_, 1);
lean_inc(v_a_974_);
lean_dec_ref_known(v___x_970_, 2);
v_val_975_ = lean_ctor_get(v_rev_x3f_966_, 0);
lean_inc(v_val_975_);
lean_dec_ref_known(v_rev_x3f_966_, 1);
v___x_976_ = l_Lake_GitRepo_resolveRemoteRevision(v_val_975_, v_remote_967_, v_repo_965_, v_a_974_);
return v___x_976_;
}
else
{
lean_object* v_a_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v_a_971_ = lean_ctor_get(v___x_970_, 1);
lean_inc(v_a_971_);
lean_dec_ref_known(v___x_970_, 2);
v___x_972_ = ((lean_object*)(l_Lake_Git_upstreamBranch___closed__0));
v___x_973_ = l_Lake_GitRepo_resolveRemoteRevision(v___x_972_, v_remote_967_, v_repo_965_, v_a_971_);
return v___x_973_;
}
}
else
{
lean_object* v_a_977_; lean_object* v_a_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_985_; 
lean_dec_ref(v_remote_967_);
lean_dec(v_rev_x3f_966_);
lean_dec_ref(v_repo_965_);
v_a_977_ = lean_ctor_get(v___x_970_, 0);
v_a_978_ = lean_ctor_get(v___x_970_, 1);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_970_);
if (v_isSharedCheck_985_ == 0)
{
v___x_980_ = v___x_970_;
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_a_978_);
lean_inc(v_a_977_);
lean_dec(v___x_970_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_983_; 
if (v_isShared_981_ == 0)
{
v___x_983_ = v___x_980_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_a_977_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_a_978_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_findRemoteRevision___boxed(lean_object* v_repo_986_, lean_object* v_rev_x3f_987_, lean_object* v_remote_988_, lean_object* v_a_989_, lean_object* v_a_990_){
_start:
{
lean_object* v_res_991_; 
v_res_991_ = l_Lake_GitRepo_findRemoteRevision(v_repo_986_, v_rev_x3f_987_, v_remote_988_, v_a_989_);
return v_res_991_;
}
}
static lean_object* _init_l_Lake_GitRepo_branchExists___closed__2(void){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_994_ = ((lean_object*)(l_Lake_GitRepo_branchExists___closed__0));
v___x_995_ = lean_unsigned_to_nat(3u);
v___x_996_ = lean_mk_empty_array_with_capacity(v___x_995_);
v___x_997_ = lean_array_push(v___x_996_, v___x_994_);
return v___x_997_;
}
}
static lean_object* _init_l_Lake_GitRepo_branchExists___closed__3(void){
_start:
{
lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_998_ = ((lean_object*)(l_Lake_GitRepo_resolveRevision_x3f___closed__0));
v___x_999_ = lean_obj_once(&l_Lake_GitRepo_branchExists___closed__2, &l_Lake_GitRepo_branchExists___closed__2_once, _init_l_Lake_GitRepo_branchExists___closed__2);
v___x_1000_ = lean_array_push(v___x_999_, v___x_998_);
return v___x_1000_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRepo_branchExists(lean_object* v_rev_1001_, lean_object* v_repo_1002_){
_start:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; uint8_t v___x_1012_; uint8_t v___x_1013_; lean_object* v___x_1014_; uint8_t v___x_1015_; 
v___x_1004_ = ((lean_object*)(l_Lake_GitRepo_branchExists___closed__1));
v___x_1005_ = lean_string_append(v___x_1004_, v_rev_1001_);
v___x_1006_ = lean_obj_once(&l_Lake_GitRepo_branchExists___closed__3, &l_Lake_GitRepo_branchExists___closed__3_once, _init_l_Lake_GitRepo_branchExists___closed__3);
v___x_1007_ = lean_array_push(v___x_1006_, v___x_1005_);
v___x_1008_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1009_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1010_, 0, v_repo_1002_);
v___x_1011_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1012_ = 1;
v___x_1013_ = 0;
v___x_1014_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1014_, 0, v___x_1008_);
lean_ctor_set(v___x_1014_, 1, v___x_1009_);
lean_ctor_set(v___x_1014_, 2, v___x_1007_);
lean_ctor_set(v___x_1014_, 3, v___x_1010_);
lean_ctor_set(v___x_1014_, 4, v___x_1011_);
lean_ctor_set_uint8(v___x_1014_, sizeof(void*)*5, v___x_1012_);
lean_ctor_set_uint8(v___x_1014_, sizeof(void*)*5 + 1, v___x_1013_);
v___x_1015_ = l_Lake_testProc(v___x_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_branchExists___boxed(lean_object* v_rev_1016_, lean_object* v_repo_1017_, lean_object* v_a_1018_){
_start:
{
uint8_t v_res_1019_; lean_object* v_r_1020_; 
v_res_1019_ = l_Lake_GitRepo_branchExists(v_rev_1016_, v_repo_1017_);
lean_dec_ref(v_rev_1016_);
v_r_1020_ = lean_box(v_res_1019_);
return v_r_1020_;
}
}
static lean_object* _init_l_Lake_GitRepo_revisionExists___closed__0(void){
_start:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1021_ = ((lean_object*)(l_Lake_GitRepo_insideWorkTree___closed__0));
v___x_1022_ = lean_unsigned_to_nat(3u);
v___x_1023_ = lean_mk_empty_array_with_capacity(v___x_1022_);
v___x_1024_ = lean_array_push(v___x_1023_, v___x_1021_);
return v___x_1024_;
}
}
static lean_object* _init_l_Lake_GitRepo_revisionExists___closed__1(void){
_start:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1025_ = ((lean_object*)(l_Lake_GitRepo_resolveRevision_x3f___closed__0));
v___x_1026_ = lean_obj_once(&l_Lake_GitRepo_revisionExists___closed__0, &l_Lake_GitRepo_revisionExists___closed__0_once, _init_l_Lake_GitRepo_revisionExists___closed__0);
v___x_1027_ = lean_array_push(v___x_1026_, v___x_1025_);
return v___x_1027_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRepo_revisionExists(lean_object* v_rev_1028_, lean_object* v_repo_1029_){
_start:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; uint8_t v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1031_ = ((lean_object*)(l_Lake_GitRepo_findCommit_x3f___closed__0));
v___x_1032_ = lean_string_append(v_rev_1028_, v___x_1031_);
v___x_1033_ = lean_obj_once(&l_Lake_GitRepo_revisionExists___closed__1, &l_Lake_GitRepo_revisionExists___closed__1_once, _init_l_Lake_GitRepo_revisionExists___closed__1);
v___x_1034_ = lean_array_push(v___x_1033_, v___x_1032_);
v___x_1035_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1036_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1037_, 0, v_repo_1029_);
v___x_1038_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1039_ = 1;
v___x_1040_ = 0;
v___x_1041_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1041_, 0, v___x_1035_);
lean_ctor_set(v___x_1041_, 1, v___x_1036_);
lean_ctor_set(v___x_1041_, 2, v___x_1034_);
lean_ctor_set(v___x_1041_, 3, v___x_1037_);
lean_ctor_set(v___x_1041_, 4, v___x_1038_);
lean_ctor_set_uint8(v___x_1041_, sizeof(void*)*5, v___x_1039_);
lean_ctor_set_uint8(v___x_1041_, sizeof(void*)*5 + 1, v___x_1040_);
v___x_1042_ = l_Lake_testProc(v___x_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_revisionExists___boxed(lean_object* v_rev_1043_, lean_object* v_repo_1044_, lean_object* v_a_1045_){
_start:
{
uint8_t v_res_1046_; lean_object* v_r_1047_; 
v_res_1046_ = l_Lake_GitRepo_revisionExists(v_rev_1043_, v_repo_1044_);
v_r_1047_ = lean_box(v_res_1046_);
return v_r_1047_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getTags(lean_object* v_repo_1053_){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; uint8_t v___x_1062_; uint8_t v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1055_ = lean_box(0);
v___x_1056_ = ((lean_object*)(l_Lake_GitRepo_getTags___closed__1));
v___x_1057_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1058_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1059_, 0, v_repo_1053_);
v___x_1060_ = lean_unsigned_to_nat(0u);
v___x_1061_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1062_ = 1;
v___x_1063_ = 0;
v___x_1064_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1064_, 0, v___x_1057_);
lean_ctor_set(v___x_1064_, 1, v___x_1058_);
lean_ctor_set(v___x_1064_, 2, v___x_1056_);
lean_ctor_set(v___x_1064_, 3, v___x_1059_);
lean_ctor_set(v___x_1064_, 4, v___x_1061_);
lean_ctor_set_uint8(v___x_1064_, sizeof(void*)*5, v___x_1062_);
lean_ctor_set_uint8(v___x_1064_, sizeof(void*)*5 + 1, v___x_1063_);
v___x_1065_ = l_Lake_captureProc_x3f(v___x_1064_);
if (lean_obj_tag(v___x_1065_) == 1)
{
lean_object* v_val_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v_val_1066_ = lean_ctor_get(v___x_1065_, 0);
lean_inc_n(v_val_1066_, 2);
lean_dec_ref_known(v___x_1065_, 1);
v___x_1067_ = lean_string_utf8_byte_size(v_val_1066_);
v___x_1068_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1068_, 0, v_val_1066_);
lean_ctor_set(v___x_1068_, 1, v___x_1060_);
lean_ctor_set(v___x_1068_, 2, v___x_1067_);
v___x_1069_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_GitRepo_getHeadRevisions_spec__0___closed__0);
v___x_1070_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_GitRepo_getHeadRevisions_spec__1___redArg(v_val_1066_, v___x_1068_, v___x_1067_, v___x_1069_, v___x_1061_);
lean_dec_ref_known(v___x_1068_, 3);
v___x_1071_ = lean_array_to_list(v___x_1070_);
return v___x_1071_;
}
else
{
lean_dec(v___x_1065_);
return v___x_1055_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getTags___boxed(lean_object* v_repo_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Lake_GitRepo_getTags(v_repo_1072_);
return v_res_1074_;
}
}
static lean_object* _init_l_Lake_GitRepo_findTag_x3f___closed__2(void){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1077_ = ((lean_object*)(l_Lake_GitRepo_findTag_x3f___closed__0));
v___x_1078_ = lean_unsigned_to_nat(4u);
v___x_1079_ = lean_mk_empty_array_with_capacity(v___x_1078_);
v___x_1080_ = lean_array_push(v___x_1079_, v___x_1077_);
return v___x_1080_;
}
}
static lean_object* _init_l_Lake_GitRepo_findTag_x3f___closed__3(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1081_ = ((lean_object*)(l_Lake_GitRepo_fetch___closed__1));
v___x_1082_ = lean_obj_once(&l_Lake_GitRepo_findTag_x3f___closed__2, &l_Lake_GitRepo_findTag_x3f___closed__2_once, _init_l_Lake_GitRepo_findTag_x3f___closed__2);
v___x_1083_ = lean_array_push(v___x_1082_, v___x_1081_);
return v___x_1083_;
}
}
static lean_object* _init_l_Lake_GitRepo_findTag_x3f___closed__4(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1084_ = ((lean_object*)(l_Lake_GitRepo_findTag_x3f___closed__1));
v___x_1085_ = lean_obj_once(&l_Lake_GitRepo_findTag_x3f___closed__3, &l_Lake_GitRepo_findTag_x3f___closed__3_once, _init_l_Lake_GitRepo_findTag_x3f___closed__3);
v___x_1086_ = lean_array_push(v___x_1085_, v___x_1084_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_findTag_x3f(lean_object* v_rev_1087_, lean_object* v_repo_1088_){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; uint8_t v___x_1096_; uint8_t v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1090_ = lean_obj_once(&l_Lake_GitRepo_findTag_x3f___closed__4, &l_Lake_GitRepo_findTag_x3f___closed__4_once, _init_l_Lake_GitRepo_findTag_x3f___closed__4);
v___x_1091_ = lean_array_push(v___x_1090_, v_rev_1087_);
v___x_1092_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1093_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1094_, 0, v_repo_1088_);
v___x_1095_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1096_ = 1;
v___x_1097_ = 0;
v___x_1098_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1098_, 0, v___x_1092_);
lean_ctor_set(v___x_1098_, 1, v___x_1093_);
lean_ctor_set(v___x_1098_, 2, v___x_1091_);
lean_ctor_set(v___x_1098_, 3, v___x_1094_);
lean_ctor_set(v___x_1098_, 4, v___x_1095_);
lean_ctor_set_uint8(v___x_1098_, sizeof(void*)*5, v___x_1096_);
lean_ctor_set_uint8(v___x_1098_, sizeof(void*)*5 + 1, v___x_1097_);
v___x_1099_ = l_Lake_captureProc_x3f(v___x_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_findTag_x3f___boxed(lean_object* v_rev_1100_, lean_object* v_repo_1101_, lean_object* v_a_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_Lake_GitRepo_findTag_x3f(v_rev_1100_, v_repo_1101_);
return v_res_1103_;
}
}
static lean_object* _init_l_Lake_GitRepo_getRemoteUrl_x3f___closed__2(void){
_start:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1106_ = ((lean_object*)(l_Lake_GitRepo_getRemoteUrl_x3f___closed__0));
v___x_1107_ = lean_unsigned_to_nat(3u);
v___x_1108_ = lean_mk_empty_array_with_capacity(v___x_1107_);
v___x_1109_ = lean_array_push(v___x_1108_, v___x_1106_);
return v___x_1109_;
}
}
static lean_object* _init_l_Lake_GitRepo_getRemoteUrl_x3f___closed__3(void){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1110_ = ((lean_object*)(l_Lake_GitRepo_getRemoteUrl_x3f___closed__1));
v___x_1111_ = lean_obj_once(&l_Lake_GitRepo_getRemoteUrl_x3f___closed__2, &l_Lake_GitRepo_getRemoteUrl_x3f___closed__2_once, _init_l_Lake_GitRepo_getRemoteUrl_x3f___closed__2);
v___x_1112_ = lean_array_push(v___x_1111_, v___x_1110_);
return v___x_1112_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getRemoteUrl_x3f(lean_object* v_remote_1113_, lean_object* v_repo_1114_){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; uint8_t v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1116_ = lean_obj_once(&l_Lake_GitRepo_getRemoteUrl_x3f___closed__3, &l_Lake_GitRepo_getRemoteUrl_x3f___closed__3_once, _init_l_Lake_GitRepo_getRemoteUrl_x3f___closed__3);
v___x_1117_ = lean_array_push(v___x_1116_, v_remote_1113_);
v___x_1118_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1119_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1120_, 0, v_repo_1114_);
v___x_1121_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1122_ = 1;
v___x_1123_ = 0;
v___x_1124_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1124_, 0, v___x_1118_);
lean_ctor_set(v___x_1124_, 1, v___x_1119_);
lean_ctor_set(v___x_1124_, 2, v___x_1117_);
lean_ctor_set(v___x_1124_, 3, v___x_1120_);
lean_ctor_set(v___x_1124_, 4, v___x_1121_);
lean_ctor_set_uint8(v___x_1124_, sizeof(void*)*5, v___x_1122_);
lean_ctor_set_uint8(v___x_1124_, sizeof(void*)*5 + 1, v___x_1123_);
v___x_1125_ = l_Lake_captureProc_x3f(v___x_1124_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getRemoteUrl_x3f___boxed(lean_object* v_remote_1126_, lean_object* v_repo_1127_, lean_object* v_a_1128_){
_start:
{
lean_object* v_res_1129_; 
v_res_1129_ = l_Lake_GitRepo_getRemoteUrl_x3f(v_remote_1126_, v_repo_1127_);
return v_res_1129_;
}
}
static lean_object* _init_l_Lake_GitRepo_addRemote___closed__0(void){
_start:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1130_ = ((lean_object*)(l_Lake_GitRepo_getRemoteUrl_x3f___closed__0));
v___x_1131_ = lean_unsigned_to_nat(4u);
v___x_1132_ = lean_mk_empty_array_with_capacity(v___x_1131_);
v___x_1133_ = lean_array_push(v___x_1132_, v___x_1130_);
return v___x_1133_;
}
}
static lean_object* _init_l_Lake_GitRepo_addRemote___closed__1(void){
_start:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1134_ = ((lean_object*)(l_Lake_GitRepo_addWorktreeDetach___closed__1));
v___x_1135_ = lean_obj_once(&l_Lake_GitRepo_addRemote___closed__0, &l_Lake_GitRepo_addRemote___closed__0_once, _init_l_Lake_GitRepo_addRemote___closed__0);
v___x_1136_ = lean_array_push(v___x_1135_, v___x_1134_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_addRemote(lean_object* v_remote_1137_, lean_object* v_url_1138_, lean_object* v_repo_1139_, lean_object* v_a_1140_){
_start:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; uint8_t v___x_1149_; uint8_t v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1142_ = lean_obj_once(&l_Lake_GitRepo_addRemote___closed__1, &l_Lake_GitRepo_addRemote___closed__1_once, _init_l_Lake_GitRepo_addRemote___closed__1);
v___x_1143_ = lean_array_push(v___x_1142_, v_remote_1137_);
v___x_1144_ = lean_array_push(v___x_1143_, v_url_1138_);
v___x_1145_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1146_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1147_, 0, v_repo_1139_);
v___x_1148_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1149_ = 1;
v___x_1150_ = 0;
v___x_1151_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1151_, 0, v___x_1145_);
lean_ctor_set(v___x_1151_, 1, v___x_1146_);
lean_ctor_set(v___x_1151_, 2, v___x_1144_);
lean_ctor_set(v___x_1151_, 3, v___x_1147_);
lean_ctor_set(v___x_1151_, 4, v___x_1148_);
lean_ctor_set_uint8(v___x_1151_, sizeof(void*)*5, v___x_1149_);
lean_ctor_set_uint8(v___x_1151_, sizeof(void*)*5 + 1, v___x_1150_);
v___x_1152_ = lean_box(0);
v___x_1153_ = l_Lake_proc(v___x_1151_, v___x_1149_, v___x_1152_, v_a_1140_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_addRemote___boxed(lean_object* v_remote_1154_, lean_object* v_url_1155_, lean_object* v_repo_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Lake_GitRepo_addRemote(v_remote_1154_, v_url_1155_, v_repo_1156_, v_a_1157_);
return v_res_1159_;
}
}
static lean_object* _init_l_Lake_GitRepo_setRemoteUrl___closed__1(void){
_start:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1161_ = ((lean_object*)(l_Lake_GitRepo_setRemoteUrl___closed__0));
v___x_1162_ = lean_obj_once(&l_Lake_GitRepo_addRemote___closed__0, &l_Lake_GitRepo_addRemote___closed__0_once, _init_l_Lake_GitRepo_addRemote___closed__0);
v___x_1163_ = lean_array_push(v___x_1162_, v___x_1161_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_setRemoteUrl(lean_object* v_remote_1164_, lean_object* v_url_1165_, lean_object* v_repo_1166_, lean_object* v_a_1167_){
_start:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; uint8_t v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1169_ = lean_obj_once(&l_Lake_GitRepo_setRemoteUrl___closed__1, &l_Lake_GitRepo_setRemoteUrl___closed__1_once, _init_l_Lake_GitRepo_setRemoteUrl___closed__1);
v___x_1170_ = lean_array_push(v___x_1169_, v_remote_1164_);
v___x_1171_ = lean_array_push(v___x_1170_, v_url_1165_);
v___x_1172_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1173_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1174_, 0, v_repo_1166_);
v___x_1175_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1176_ = 1;
v___x_1177_ = 0;
v___x_1178_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1178_, 0, v___x_1172_);
lean_ctor_set(v___x_1178_, 1, v___x_1173_);
lean_ctor_set(v___x_1178_, 2, v___x_1171_);
lean_ctor_set(v___x_1178_, 3, v___x_1174_);
lean_ctor_set(v___x_1178_, 4, v___x_1175_);
lean_ctor_set_uint8(v___x_1178_, sizeof(void*)*5, v___x_1176_);
lean_ctor_set_uint8(v___x_1178_, sizeof(void*)*5 + 1, v___x_1177_);
v___x_1179_ = lean_box(0);
v___x_1180_ = l_Lake_proc(v___x_1178_, v___x_1176_, v___x_1179_, v_a_1167_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_setRemoteUrl___boxed(lean_object* v_remote_1181_, lean_object* v_url_1182_, lean_object* v_repo_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_){
_start:
{
lean_object* v_res_1186_; 
v_res_1186_ = l_Lake_GitRepo_setRemoteUrl(v_remote_1181_, v_url_1182_, v_repo_1183_, v_a_1184_);
return v_res_1186_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getFilteredRemoteUrl_x3f(lean_object* v_remote_1187_, lean_object* v_repo_1188_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = l_Lake_GitRepo_getRemoteUrl_x3f(v_remote_1187_, v_repo_1188_);
if (!lean_is_scalar(v___x_1190_))
{
lean_object* v_val_1191_; lean_object* v___x_1192_; 
v_val_1191_ = lean_ctor_get(v___x_1190_, 0);
lean_inc(v_val_1191_);
lean_dec_ref_known(v___x_1190_, 1);
v___x_1192_ = l_Lake_Git_filterUrl_x3f(v_val_1191_);
return v___x_1192_;
}
else
{
return v___x_1190_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_getFilteredRemoteUrl_x3f___boxed(lean_object* v_remote_1193_, lean_object* v_repo_1194_, lean_object* v_a_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l_Lake_GitRepo_getFilteredRemoteUrl_x3f(v_remote_1193_, v_repo_1194_);
return v_res_1196_;
}
}
static lean_object* _init_l_Lake_GitRepo_pruneRemote___closed__1(void){
_start:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1198_ = ((lean_object*)(l_Lake_GitRepo_pruneRemote___closed__0));
v___x_1199_ = lean_obj_once(&l_Lake_GitRepo_getRemoteUrl_x3f___closed__2, &l_Lake_GitRepo_getRemoteUrl_x3f___closed__2_once, _init_l_Lake_GitRepo_getRemoteUrl_x3f___closed__2);
v___x_1200_ = lean_array_push(v___x_1199_, v___x_1198_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_pruneRemote(lean_object* v_remote_1201_, lean_object* v_repo_1202_, lean_object* v_a_1203_){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; uint8_t v___x_1211_; uint8_t v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1205_ = lean_obj_once(&l_Lake_GitRepo_pruneRemote___closed__1, &l_Lake_GitRepo_pruneRemote___closed__1_once, _init_l_Lake_GitRepo_pruneRemote___closed__1);
v___x_1206_ = lean_array_push(v___x_1205_, v_remote_1201_);
v___x_1207_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1208_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1209_, 0, v_repo_1202_);
v___x_1210_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1211_ = 1;
v___x_1212_ = 0;
v___x_1213_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1213_, 0, v___x_1207_);
lean_ctor_set(v___x_1213_, 1, v___x_1208_);
lean_ctor_set(v___x_1213_, 2, v___x_1206_);
lean_ctor_set(v___x_1213_, 3, v___x_1209_);
lean_ctor_set(v___x_1213_, 4, v___x_1210_);
lean_ctor_set_uint8(v___x_1213_, sizeof(void*)*5, v___x_1211_);
lean_ctor_set_uint8(v___x_1213_, sizeof(void*)*5 + 1, v___x_1212_);
v___x_1214_ = lean_box(0);
v___x_1215_ = l_Lake_proc(v___x_1213_, v___x_1211_, v___x_1214_, v_a_1203_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_pruneRemote___boxed(lean_object* v_remote_1216_, lean_object* v_repo_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_){
_start:
{
lean_object* v_res_1220_; 
v_res_1220_ = l_Lake_GitRepo_pruneRemote(v_remote_1216_, v_repo_1217_, v_a_1218_);
return v_res_1220_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRepo_hasNoDiff(lean_object* v_repo_1231_){
_start:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; uint8_t v___x_1238_; uint8_t v___x_1239_; lean_object* v___x_1240_; uint8_t v___x_1241_; 
v___x_1233_ = ((lean_object*)(l_Lake_GitRepo_hasNoDiff___closed__2));
v___x_1234_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__0));
v___x_1235_ = ((lean_object*)(l_Lake_Git_filterUrl_x3f___closed__1));
v___x_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1236_, 0, v_repo_1231_);
v___x_1237_ = ((lean_object*)(l_Lake_GitRepo_captureGit___closed__1));
v___x_1238_ = 1;
v___x_1239_ = 0;
v___x_1240_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1240_, 0, v___x_1234_);
lean_ctor_set(v___x_1240_, 1, v___x_1235_);
lean_ctor_set(v___x_1240_, 2, v___x_1233_);
lean_ctor_set(v___x_1240_, 3, v___x_1236_);
lean_ctor_set(v___x_1240_, 4, v___x_1237_);
lean_ctor_set_uint8(v___x_1240_, sizeof(void*)*5, v___x_1238_);
lean_ctor_set_uint8(v___x_1240_, sizeof(void*)*5 + 1, v___x_1239_);
v___x_1241_ = l_Lake_testProc(v___x_1240_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_hasNoDiff___boxed(lean_object* v_repo_1242_, lean_object* v_a_1243_){
_start:
{
uint8_t v_res_1244_; lean_object* v_r_1245_; 
v_res_1244_ = l_Lake_GitRepo_hasNoDiff(v_repo_1242_);
v_r_1245_ = lean_box(v_res_1244_);
return v_r_1245_;
}
}
LEAN_EXPORT uint8_t l_Lake_GitRepo_hasDiff(lean_object* v_repo_1246_){
_start:
{
uint8_t v___x_1248_; 
v___x_1248_ = l_Lake_GitRepo_hasNoDiff(v_repo_1246_);
if (v___x_1248_ == 0)
{
uint8_t v___x_1249_; 
v___x_1249_ = 1;
return v___x_1249_;
}
else
{
uint8_t v___x_1250_; 
v___x_1250_ = 0;
return v___x_1250_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_GitRepo_hasDiff___boxed(lean_object* v_repo_1251_, lean_object* v_a_1252_){
_start:
{
uint8_t v_res_1253_; lean_object* v_r_1254_; 
v_res_1253_ = l_Lake_GitRepo_hasDiff(v_repo_1251_);
v_r_1254_ = lean_box(v_res_1253_);
return v_r_1254_;
}
}
lean_object* runtime_initialize_Init_Data_ToString(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Proc(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_String(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_Git(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init_Data_ToString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_Git(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_ToString(uint8_t builtin);
lean_object* initialize_Lake_Util_Proc(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Lake_Util_String(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_Git(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_ToString(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_Git(builtin);
}
#ifdef __cplusplus
}
#endif
