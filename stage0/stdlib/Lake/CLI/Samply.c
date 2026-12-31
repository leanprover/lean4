// Lean compiler output
// Module: Lake.CLI.Samply
// Imports: public import Init.System.IO import Lean.Data.Json import Lean.Compiler.NameDemangling import Lake.Util.IO import Lake.Util.Url import Init.Data.String.Extra import Init.Data.String.Search import Init.Data.String.TakeDrop import Init.System.Uri import Init.While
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
lean_object* l_String_Slice_slice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_Process_output(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_process_child_kill(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stderr();
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* lean_io_process_child_try_wait(lean_object*, lean_object*);
struct lean_results_1 l_IO_FS_readFile(lean_object*);
lean_object* l_System_Uri_unescapeUri(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_IO_sleep(uint32_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_IO_Process_run(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Json_getObjVal_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_Demangle_demangleSymbol(lean_object*);
lean_object* l_Lean_Json_setObjVal_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_rename(lean_object*, lean_object*);
struct lean_results_1 l_Lake_copyFile(lean_object*, lean_object*);
lean_object* l_Lake_uriEncode(lean_object*, lean_object*);
lean_object* lean_io_create_tempdir();
struct lean_results_1 l_IO_FS_removeDirAll(lean_object*);
static const lean_ctor_object l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__0 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "sh"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__1 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-c"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__2 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "command -v "};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__3 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__3_value;
static lean_once_cell_t l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4;
static const lean_array_object l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__5 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__5_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "' not found. "};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__7 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__1 = (const lean_object*)&l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__2;
static lean_once_cell_t l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__3;
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_shellQuote___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "'\\''"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_shellQuote___closed__0 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_shellQuote___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_shellQuote(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "http://127.0.0.1:"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__0 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__1 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__1_value;
static const lean_ctor_object l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__2 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "samply exited with code "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":\n"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "timeout waiting for samply server to start"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lake.CLI.Samply"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__0 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "_private.Lake.CLI.Samply.0.Lake.Samply.waitForServer"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__1 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__2 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__2_value;
static lean_once_cell_t l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8_spec__13(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14_spec__18___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "frameTable"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "funcTable"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "resourceTable"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "func"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "address"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "resource"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lib"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__8;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "debugName"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "breakpadId"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "libs"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__0 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "threads"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__1 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__1_value;
static const lean_ctor_object l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__0_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__0_value)}};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__2 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__2_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "memoryMap"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__3 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__3_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "stacks"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__4 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14_spec__18(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "function"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__0;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "symbolication returned the wrong number of frames"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "stringArray"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "results"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__0 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "symbolication returned no results"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__1 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__1_value;
static lean_once_cell_t l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__2;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "symbolication returned the wrong number of stacks"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__3 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__3_value;
static lean_once_cell_t l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__4;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__5 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__5_value;
static const lean_string_object l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "symbolicated"};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__6 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_killSafe(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_killSafe___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "--"};
static const lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0___closed__0 = (const lean_object*)&l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash___closed__0 = (const lean_object*)&l___private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash(lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Samply_run___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Samply_run___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00IO_eprintln___at___00Lake_Samply_run_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00Lake_Samply_run_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00Lake_Samply_run_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00Lake_Samply_run_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_Samply_run___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "profile.json.gz"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__0 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__0_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Recording profile..."};
static const lean_object* l_Lake_Samply_run___lam__1___closed__1 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__1_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "record"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__2 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__2_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "--save-only"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__3 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__3_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-o"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__4 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__4_value;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__5;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__6;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__7;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__8;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "samply record failed (exit "};
static const lean_object* l_Lake_Samply_run___lam__1___closed__9 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__9_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__10 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__10_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Starting symbolication server..."};
static const lean_object* l_Lake_Samply_run___lam__1___closed__11 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__11_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "samply.log"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__12 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__12_value;
static const lean_ctor_object l_Lake_Samply_run___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(2, 2, 2, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_Samply_run___lam__1___closed__13 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__13_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "exec samply load --no-open -P "};
static const lean_object* l_Lake_Samply_run___lam__1___closed__14 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__14_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lake_Samply_run___lam__1___closed__15 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__15_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " >"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__16 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__16_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " 2>&1"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__17 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__17_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Symbolicating and demangling..."};
static const lean_object* l_Lake_Samply_run___lam__1___closed__18 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__18_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "-dc"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__19 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__19_value;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__20;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "curl"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__21 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__21_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "--fail"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__22 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__22_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "-sS"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__23 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__23_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "--noproxy"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__24 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__24_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__25 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__25_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "/symbolicate/v5"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__26 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__26_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-H"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__27 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__27_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Content-Type: application/json"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__28 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__28_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "--data-binary"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__29 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__29_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@-"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__30 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__30_value;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__31;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__32;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__33;
static lean_once_cell_t l_Lake_Samply_run___lam__1___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Samply_run___lam__1___closed__34;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "demangled.json"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__35 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__35_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "demangled.json.gz"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__36 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__36_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Wrote demangled profile: "};
static const lean_object* l_Lake_Samply_run___lam__1___closed__37 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__37_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Serving on "};
static const lean_object* l_Lake_Samply_run___lam__1___closed__38 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__38_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "\nOpen in Firefox Profiler:"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__39 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__39_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "  https://profiler.firefox.com/from-url/"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__40 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__40_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "/profile.json"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__41 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__41_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "\nPress Ctrl+C to stop."};
static const lean_object* l_Lake_Samply_run___lam__1___closed__42 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__42_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "samply server exited with code "};
static const lean_object* l_Lake_Samply_run___lam__1___closed__43 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__43_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Raw profile: "};
static const lean_object* l_Lake_Samply_run___lam__1___closed__44 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__44_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "profile-demangled.json.gz"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__45 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__45_value;
static const lean_string_object l_Lake_Samply_run___lam__1___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "profile-raw.json.gz"};
static const lean_object* l_Lake_Samply_run___lam__1___closed__46 = (const lean_object*)&l_Lake_Samply_run___lam__1___closed__46_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Samply_run___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Samply_run___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Samply_run___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "samply"};
static const lean_object* l_Lake_Samply_run___closed__0 = (const lean_object*)&l_Lake_Samply_run___closed__0_value;
static const lean_string_object l_Lake_Samply_run___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Install with: cargo install samply"};
static const lean_object* l_Lake_Samply_run___closed__1 = (const lean_object*)&l_Lake_Samply_run___closed__1_value;
static const lean_string_object l_Lake_Samply_run___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "gzip"};
static const lean_object* l_Lake_Samply_run___closed__2 = (const lean_object*)&l_Lake_Samply_run___closed__2_value;
static const lean_string_object l_Lake_Samply_run___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "gzip is required for profile compression"};
static const lean_object* l_Lake_Samply_run___closed__3 = (const lean_object*)&l_Lake_Samply_run___closed__3_value;
static const lean_string_object l_Lake_Samply_run___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "curl is required for symbolication"};
static const lean_object* l_Lake_Samply_run___closed__4 = (const lean_object*)&l_Lake_Samply_run___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Samply_run(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Samply_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_6_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__2));
v___x_7_ = lean_unsigned_to_nat(2u);
v___x_8_ = lean_mk_empty_array_with_capacity(v___x_7_);
v___x_9_ = lean_array_push(v___x_8_, v___x_6_);
return v___x_9_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd(lean_object* v_cmd_14_, lean_object* v_installHint_15_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v___x_25_; uint8_t v___x_26_; lean_object* v___x_27_; lean_object* v___y_28_; uint8_t v___y_29_; 
v___x_17_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__0));
v___x_18_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__1));
v___x_19_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__3));
v___x_20_ = lean_string_append(v___x_19_, v_cmd_14_);
v___x_21_ = lean_obj_once(&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4, &l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4_once, _init_l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4);
v___x_22_ = lean_array_push(v___x_21_, v___x_20_);
v___x_23_ = lean_box(0);
v___x_24_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__5));
v___x_25_ = 1;
v___x_26_ = 0;
v___x_27_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_27_, 0, v___x_17_);
lean_ctor_set(v___x_27_, 1, v___x_18_);
lean_ctor_set(v___x_27_, 2, v___x_22_);
lean_ctor_set(v___x_27_, 3, v___x_23_);
lean_ctor_set(v___x_27_, 4, v___x_24_);
lean_ctor_set_uint8(v___x_27_, sizeof(void*)*5, v___x_25_);
lean_ctor_set_uint8(v___x_27_, sizeof(void*)*5 + 1, v___x_26_);
{
struct lean_results_1 _res = l_IO_Process_output(v___x_27_, v___x_23_);
v___y_28_ = _res.v0;
v___y_29_ = _res.v1;
}
if (v___y_29_ == 0)
{
uint32_t v_exitCode_30_; uint32_t v___x_31_; uint8_t v___x_32_; 
v_exitCode_30_ = lean_ctor_get_uint32(v___y_28_, sizeof(void*)*2);
lean_dec(v___y_28_);
v___x_31_ = 0;
v___x_32_ = lean_uint32_dec_eq(v_exitCode_30_, v___x_31_);
if (v___x_32_ == 0)
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; uint8_t v_tag_39_; 
v___x_33_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6));
v___x_34_ = lean_string_append(v___x_33_, v_cmd_14_);
v___x_35_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__7));
v___x_36_ = lean_string_append(v___x_34_, v___x_35_);
v___x_37_ = lean_string_append(v___x_36_, v_installHint_15_);
v___x_38_ = lean_mk_io_user_error(v___x_37_);
v_tag_39_ = 1;
struct lean_results_1 _res = {v___x_38_, v_tag_39_};
return _res;
}
else
{
lean_object* v___x_40_; uint8_t v_tag_41_; 
v___x_40_ = lean_box(0);
v_tag_41_ = 0;
struct lean_results_1 _res = {v___x_40_, v_tag_41_};
return _res;
}
}
else
{
uint8_t v_tag_42_; 
v_tag_42_ = 1;
struct lean_results_1 _res = {v___y_28_, v_tag_42_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___boxed(lean_object* v_cmd_43_, lean_object* v_installHint_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd(v_cmd_43_, v_installHint_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec_ref(v_installHint_44_);
lean_dec_ref(v_cmd_43_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___redArg(lean_object* v_s_47_, lean_object* v_replacement_48_, lean_object* v_a_49_, lean_object* v_b_50_){
_start:
{
lean_object* v_it_52_; lean_object* v_startPos_53_; lean_object* v_endPos_54_; lean_object* v_it_63_; 
switch(lean_obj_tag(v_a_49_))
{
case 0:
{
lean_object* v_pos_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_81_; 
v_pos_69_ = lean_ctor_get(v_a_49_, 0);
v_isSharedCheck_81_ = !lean_is_exclusive(v_a_49_);
if (v_isSharedCheck_81_ == 0)
{
v___x_71_ = v_a_49_;
v_isShared_72_ = v_isSharedCheck_81_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_pos_69_);
lean_dec(v_a_49_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_81_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
lean_object* v_startInclusive_73_; lean_object* v_endExclusive_74_; lean_object* v___x_75_; uint8_t v_decide_76_; 
v_startInclusive_73_ = lean_ctor_get(v_s_47_, 1);
v_endExclusive_74_ = lean_ctor_get(v_s_47_, 2);
v___x_75_ = lean_nat_sub(v_endExclusive_74_, v_startInclusive_73_);
v_decide_76_ = lean_nat_dec_eq(v_pos_69_, v___x_75_);
lean_dec(v___x_75_);
if (v_decide_76_ == 0)
{
lean_object* v___x_78_; 
if (v_isShared_72_ == 0)
{
lean_ctor_set_tag(v___x_71_, 1);
v___x_78_ = v___x_71_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v_pos_69_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
v_it_63_ = v___x_78_;
goto v___jp_62_;
}
}
else
{
lean_object* v___x_80_; 
lean_del_object(v___x_71_);
lean_dec(v_pos_69_);
v___x_80_ = lean_box(3);
v_it_63_ = v___x_80_;
goto v___jp_62_;
}
}
}
case 1:
{
lean_object* v_pos_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_94_; 
v_pos_82_ = lean_ctor_get(v_a_49_, 0);
v_isSharedCheck_94_ = !lean_is_exclusive(v_a_49_);
if (v_isSharedCheck_94_ == 0)
{
v___x_84_ = v_a_49_;
v_isShared_85_ = v_isSharedCheck_94_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_pos_82_);
lean_dec(v_a_49_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_94_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
lean_object* v_str_86_; lean_object* v_startInclusive_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_92_; 
v_str_86_ = lean_ctor_get(v_s_47_, 0);
v_startInclusive_87_ = lean_ctor_get(v_s_47_, 1);
v___x_88_ = lean_nat_add(v_startInclusive_87_, v_pos_82_);
v___x_89_ = lean_string_utf8_next_fast(v_str_86_, v___x_88_);
lean_dec(v___x_88_);
v___x_90_ = lean_nat_sub(v___x_89_, v_startInclusive_87_);
lean_inc(v___x_90_);
if (v_isShared_85_ == 0)
{
lean_ctor_set_tag(v___x_84_, 0);
lean_ctor_set(v___x_84_, 0, v___x_90_);
v___x_92_ = v___x_84_;
goto v_reusejp_91_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v___x_90_);
v___x_92_ = v_reuseFailAlloc_93_;
goto v_reusejp_91_;
}
v_reusejp_91_:
{
v_it_52_ = v___x_92_;
v_startPos_53_ = v_pos_82_;
v_endPos_54_ = v___x_90_;
goto v___jp_51_;
}
}
}
case 2:
{
lean_object* v_needle_95_; lean_object* v_table_96_; lean_object* v_stackPos_97_; lean_object* v_needlePos_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_157_; 
v_needle_95_ = lean_ctor_get(v_a_49_, 0);
v_table_96_ = lean_ctor_get(v_a_49_, 1);
v_stackPos_97_ = lean_ctor_get(v_a_49_, 2);
v_needlePos_98_ = lean_ctor_get(v_a_49_, 3);
v_isSharedCheck_157_ = !lean_is_exclusive(v_a_49_);
if (v_isSharedCheck_157_ == 0)
{
v___x_100_ = v_a_49_;
v_isShared_101_ = v_isSharedCheck_157_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_needlePos_98_);
lean_inc(v_stackPos_97_);
lean_inc(v_table_96_);
lean_inc(v_needle_95_);
lean_dec(v_a_49_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_157_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
lean_object* v_str_102_; lean_object* v_startInclusive_103_; lean_object* v_endExclusive_104_; lean_object* v_str_105_; lean_object* v_startInclusive_106_; lean_object* v_endExclusive_107_; lean_object* v_basePos_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v___x_112_; 
v_str_102_ = lean_ctor_get(v_needle_95_, 0);
v_startInclusive_103_ = lean_ctor_get(v_needle_95_, 1);
v_endExclusive_104_ = lean_ctor_get(v_needle_95_, 2);
v_str_105_ = lean_ctor_get(v_s_47_, 0);
v_startInclusive_106_ = lean_ctor_get(v_s_47_, 1);
v_endExclusive_107_ = lean_ctor_get(v_s_47_, 2);
v_basePos_108_ = lean_nat_sub(v_stackPos_97_, v_needlePos_98_);
v___x_109_ = lean_nat_sub(v_endExclusive_104_, v_startInclusive_103_);
v___x_110_ = lean_nat_add(v_basePos_108_, v___x_109_);
v___x_111_ = lean_nat_sub(v_endExclusive_107_, v_startInclusive_106_);
v___x_112_ = lean_nat_dec_le(v___x_110_, v___x_111_);
lean_dec(v___x_110_);
if (v___x_112_ == 0)
{
uint8_t v___x_113_; 
lean_dec(v___x_109_);
lean_del_object(v___x_100_);
lean_dec(v_needlePos_98_);
lean_dec(v_stackPos_97_);
lean_dec_ref(v_table_96_);
lean_dec_ref(v_needle_95_);
v___x_113_ = lean_nat_dec_lt(v_basePos_108_, v___x_111_);
if (v___x_113_ == 0)
{
lean_dec(v___x_111_);
lean_dec(v_basePos_108_);
lean_dec_ref(v_s_47_);
return v_b_50_;
}
else
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = l_String_Slice_pos_x21(v_s_47_, v_basePos_108_);
lean_dec(v_basePos_108_);
v___x_115_ = lean_box(3);
v_it_52_ = v___x_115_;
v_startPos_53_ = v___x_114_;
v_endPos_54_ = v___x_111_;
goto v___jp_51_;
}
}
else
{
lean_object* v___x_116_; uint8_t v_stackByte_117_; lean_object* v___x_118_; uint8_t v_patByte_119_; uint8_t v___x_120_; 
lean_dec(v___x_111_);
v___x_116_ = lean_nat_add(v_startInclusive_106_, v_stackPos_97_);
v_stackByte_117_ = lean_string_get_byte_fast(v_str_105_, v___x_116_);
v___x_118_ = lean_nat_add(v_startInclusive_103_, v_needlePos_98_);
v_patByte_119_ = lean_string_get_byte_fast(v_str_102_, v___x_118_);
v___x_120_ = lean_uint8_dec_eq(v_stackByte_117_, v_patByte_119_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; uint8_t v_decide_122_; 
lean_dec(v___x_109_);
v___x_121_ = lean_unsigned_to_nat(0u);
v_decide_122_ = lean_nat_dec_eq(v_needlePos_98_, v___x_121_);
if (v_decide_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v_newNeedlePos_125_; uint8_t v___x_126_; 
v___x_123_ = lean_unsigned_to_nat(1u);
v___x_124_ = lean_nat_sub(v_needlePos_98_, v___x_123_);
lean_dec(v_needlePos_98_);
v_newNeedlePos_125_ = lean_array_fget_borrowed(v_table_96_, v___x_124_);
lean_dec(v___x_124_);
v___x_126_ = lean_nat_dec_eq(v_newNeedlePos_125_, v___x_121_);
if (v___x_126_ == 0)
{
lean_object* v_oldBasePos_127_; lean_object* v___x_128_; lean_object* v_newBasePos_129_; lean_object* v___x_131_; 
lean_inc(v_newNeedlePos_125_);
v_oldBasePos_127_ = l_String_Slice_pos_x21(v_s_47_, v_basePos_108_);
lean_dec(v_basePos_108_);
v___x_128_ = lean_nat_sub(v_stackPos_97_, v_newNeedlePos_125_);
v_newBasePos_129_ = l_String_Slice_pos_x21(v_s_47_, v___x_128_);
lean_dec(v___x_128_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 3, v_newNeedlePos_125_);
v___x_131_ = v___x_100_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v_needle_95_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v_table_96_);
lean_ctor_set(v_reuseFailAlloc_132_, 2, v_stackPos_97_);
lean_ctor_set(v_reuseFailAlloc_132_, 3, v_newNeedlePos_125_);
v___x_131_ = v_reuseFailAlloc_132_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
v_it_52_ = v___x_131_;
v_startPos_53_ = v_oldBasePos_127_;
v_endPos_54_ = v_newBasePos_129_;
goto v___jp_51_;
}
}
else
{
lean_object* v_basePos_133_; lean_object* v_nextStackPos_134_; lean_object* v___x_136_; 
v_basePos_133_ = l_String_Slice_pos_x21(v_s_47_, v_basePos_108_);
lean_dec(v_basePos_108_);
v_nextStackPos_134_ = l_String_Slice_posGE___redArg(v_s_47_, v_stackPos_97_);
lean_inc(v_nextStackPos_134_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 3, v___x_121_);
lean_ctor_set(v___x_100_, 2, v_nextStackPos_134_);
v___x_136_ = v___x_100_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v_needle_95_);
lean_ctor_set(v_reuseFailAlloc_137_, 1, v_table_96_);
lean_ctor_set(v_reuseFailAlloc_137_, 2, v_nextStackPos_134_);
lean_ctor_set(v_reuseFailAlloc_137_, 3, v___x_121_);
v___x_136_ = v_reuseFailAlloc_137_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
v_it_52_ = v___x_136_;
v_startPos_53_ = v_basePos_133_;
v_endPos_54_ = v_nextStackPos_134_;
goto v___jp_51_;
}
}
}
else
{
lean_object* v_basePos_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v_nextStackPos_141_; lean_object* v___x_143_; 
lean_dec(v_basePos_108_);
lean_dec(v_needlePos_98_);
v_basePos_138_ = l_String_Slice_pos_x21(v_s_47_, v_stackPos_97_);
v___x_139_ = lean_unsigned_to_nat(1u);
v___x_140_ = lean_nat_add(v_stackPos_97_, v___x_139_);
lean_dec(v_stackPos_97_);
v_nextStackPos_141_ = l_String_Slice_posGE___redArg(v_s_47_, v___x_140_);
lean_inc(v_nextStackPos_141_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 3, v___x_121_);
lean_ctor_set(v___x_100_, 2, v_nextStackPos_141_);
v___x_143_ = v___x_100_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_needle_95_);
lean_ctor_set(v_reuseFailAlloc_144_, 1, v_table_96_);
lean_ctor_set(v_reuseFailAlloc_144_, 2, v_nextStackPos_141_);
lean_ctor_set(v_reuseFailAlloc_144_, 3, v___x_121_);
v___x_143_ = v_reuseFailAlloc_144_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
v_it_52_ = v___x_143_;
v_startPos_53_ = v_basePos_138_;
v_endPos_54_ = v_nextStackPos_141_;
goto v___jp_51_;
}
}
}
else
{
lean_object* v___x_145_; lean_object* v_nextStackPos_146_; lean_object* v_nextNeedlePos_147_; uint8_t v_decide_148_; 
lean_dec(v_basePos_108_);
v___x_145_ = lean_unsigned_to_nat(1u);
v_nextStackPos_146_ = lean_nat_add(v_stackPos_97_, v___x_145_);
lean_dec(v_stackPos_97_);
v_nextNeedlePos_147_ = lean_nat_add(v_needlePos_98_, v___x_145_);
lean_dec(v_needlePos_98_);
v_decide_148_ = lean_nat_dec_eq(v_nextNeedlePos_147_, v___x_109_);
lean_dec(v___x_109_);
if (v_decide_148_ == 0)
{
lean_object* v___x_150_; 
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 3, v_nextNeedlePos_147_);
lean_ctor_set(v___x_100_, 2, v_nextStackPos_146_);
v___x_150_ = v___x_100_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_152_; 
v_reuseFailAlloc_152_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_152_, 0, v_needle_95_);
lean_ctor_set(v_reuseFailAlloc_152_, 1, v_table_96_);
lean_ctor_set(v_reuseFailAlloc_152_, 2, v_nextStackPos_146_);
lean_ctor_set(v_reuseFailAlloc_152_, 3, v_nextNeedlePos_147_);
v___x_150_ = v_reuseFailAlloc_152_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
v_a_49_ = v___x_150_;
goto _start;
}
}
else
{
lean_object* v___x_153_; lean_object* v___x_155_; 
lean_dec(v_nextNeedlePos_147_);
v___x_153_ = lean_unsigned_to_nat(0u);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 3, v___x_153_);
lean_ctor_set(v___x_100_, 2, v_nextStackPos_146_);
v___x_155_ = v___x_100_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_needle_95_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_table_96_);
lean_ctor_set(v_reuseFailAlloc_156_, 2, v_nextStackPos_146_);
lean_ctor_set(v_reuseFailAlloc_156_, 3, v___x_153_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
v_it_63_ = v___x_155_;
goto v___jp_62_;
}
}
}
}
}
}
case 3:
{
lean_dec_ref(v_s_47_);
return v_b_50_;
}
default: LEAN_UNREACHABLE();
}
v___jp_51_:
{
lean_object* v___x_55_; lean_object* v_str_56_; lean_object* v_startInclusive_57_; lean_object* v_endExclusive_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
lean_inc_ref(v_s_47_);
v___x_55_ = l_String_Slice_slice_x21(v_s_47_, v_startPos_53_, v_endPos_54_);
lean_dec(v_endPos_54_);
lean_dec(v_startPos_53_);
v_str_56_ = lean_ctor_get(v___x_55_, 0);
lean_inc_ref(v_str_56_);
v_startInclusive_57_ = lean_ctor_get(v___x_55_, 1);
lean_inc(v_startInclusive_57_);
v_endExclusive_58_ = lean_ctor_get(v___x_55_, 2);
lean_inc(v_endExclusive_58_);
lean_dec_ref(v___x_55_);
v___x_59_ = lean_string_utf8_extract_fast(v_str_56_, v_startInclusive_57_, v_endExclusive_58_);
lean_dec(v_endExclusive_58_);
lean_dec(v_startInclusive_57_);
lean_dec_ref(v_str_56_);
v___x_60_ = lean_string_append(v_b_50_, v___x_59_);
lean_dec_ref(v___x_59_);
v_a_49_ = v_it_52_;
v_b_50_ = v___x_60_;
goto _start;
}
v___jp_62_:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = lean_string_utf8_byte_size(v_replacement_48_);
v___x_66_ = lean_string_utf8_extract_fast(v_replacement_48_, v___x_64_, v___x_65_);
v___x_67_ = lean_string_append(v_b_50_, v___x_66_);
lean_dec_ref(v___x_66_);
v_a_49_ = v_it_63_;
v_b_50_ = v___x_67_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___redArg___boxed(lean_object* v_s_158_, lean_object* v_replacement_159_, lean_object* v_a_160_, lean_object* v_b_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___redArg(v_s_158_, v_replacement_159_, v_a_160_, v_b_161_);
lean_dec_ref(v_replacement_159_);
return v_res_162_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_168_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__1));
v___x_169_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_168_);
return v___x_169_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_170_ = lean_unsigned_to_nat(0u);
v___x_171_ = lean_obj_once(&l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__2, &l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__2_once, _init_l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__2);
v___x_172_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__1));
v___x_173_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v___x_171_);
lean_ctor_set(v___x_173_, 2, v___x_170_);
lean_ctor_set(v___x_173_, 3, v___x_170_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg(lean_object* v_s_174_, lean_object* v_replacement_175_){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_176_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__0));
v___x_177_ = lean_obj_once(&l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__3, &l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__3_once, _init_l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__3);
v___x_178_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___redArg(v_s_174_, v_replacement_175_, v___x_177_, v___x_176_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___boxed(lean_object* v_s_179_, lean_object* v_replacement_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg(v_s_179_, v_replacement_180_);
lean_dec_ref(v_replacement_180_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_shellQuote(lean_object* v_s_183_){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_184_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6));
v___x_185_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_shellQuote___closed__0));
v___x_186_ = lean_unsigned_to_nat(0u);
v___x_187_ = lean_string_utf8_byte_size(v_s_183_);
v___x_188_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_188_, 0, v_s_183_);
lean_ctor_set(v___x_188_, 1, v___x_186_);
lean_ctor_set(v___x_188_, 2, v___x_187_);
v___x_189_ = l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg(v___x_188_, v___x_185_);
v___x_190_ = lean_string_append(v___x_184_, v___x_189_);
lean_dec_ref(v___x_189_);
v___x_191_ = lean_string_append(v___x_190_, v___x_184_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0(lean_object* v_s_192_, lean_object* v_pattern_193_, lean_object* v_replacement_194_){
_start:
{
lean_object* v___x_195_; 
v___x_195_ = l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg(v_s_192_, v_replacement_194_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___boxed(lean_object* v_s_196_, lean_object* v_pattern_197_, lean_object* v_replacement_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0(v_s_196_, v_pattern_197_, v_replacement_198_);
lean_dec_ref(v_replacement_198_);
lean_dec_ref(v_pattern_197_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0(lean_object* v_s_200_, lean_object* v_replacement_201_, lean_object* v_inst_202_, lean_object* v_R_203_, lean_object* v_a_204_, lean_object* v_b_205_, lean_object* v_c_206_){
_start:
{
lean_object* v___x_207_; 
v___x_207_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___redArg(v_s_200_, v_replacement_201_, v_a_204_, v_b_205_);
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0___boxed(lean_object* v_s_208_, lean_object* v_replacement_209_, lean_object* v_inst_210_, lean_object* v_R_211_, lean_object* v_a_212_, lean_object* v_b_213_, lean_object* v_c_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0_spec__0(v_s_208_, v_replacement_209_, v_inst_210_, v_R_211_, v_a_212_, v_b_213_, v_c_214_);
lean_dec_ref(v_replacement_209_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__1(lean_object* v_s_216_, lean_object* v_pos_217_){
_start:
{
lean_object* v_str_218_; lean_object* v_startInclusive_219_; lean_object* v_endExclusive_220_; lean_object* v___x_221_; lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v_decide_230_; 
v_str_218_ = lean_ctor_get(v_s_216_, 0);
v_startInclusive_219_ = lean_ctor_get(v_s_216_, 1);
v_endExclusive_220_ = lean_ctor_get(v_s_216_, 2);
v___x_221_ = lean_nat_add(v_startInclusive_219_, v_pos_217_);
v___x_228_ = lean_unsigned_to_nat(0u);
v___x_229_ = lean_nat_sub(v_endExclusive_220_, v___x_221_);
v_decide_230_ = lean_nat_dec_eq(v___x_228_, v___x_229_);
lean_dec(v___x_229_);
if (v_decide_230_ == 0)
{
uint32_t v___x_231_; uint32_t v___x_242_; uint8_t v___x_243_; 
v___x_231_ = lean_string_utf8_get_fast(v_str_218_, v___x_221_);
v___x_242_ = 65;
v___x_243_ = lean_uint32_dec_le(v___x_242_, v___x_231_);
if (v___x_243_ == 0)
{
goto v___jp_237_;
}
else
{
uint32_t v___x_244_; uint8_t v___x_245_; 
v___x_244_ = 90;
v___x_245_ = lean_uint32_dec_le(v___x_231_, v___x_244_);
if (v___x_245_ == 0)
{
goto v___jp_237_;
}
else
{
goto v___jp_222_;
}
}
v___jp_232_:
{
uint32_t v___x_233_; uint8_t v___x_234_; 
v___x_233_ = 48;
v___x_234_ = lean_uint32_dec_le(v___x_233_, v___x_231_);
if (v___x_234_ == 0)
{
lean_dec(v___x_221_);
return v_pos_217_;
}
else
{
uint32_t v___x_235_; uint8_t v___x_236_; 
v___x_235_ = 57;
v___x_236_ = lean_uint32_dec_le(v___x_231_, v___x_235_);
if (v___x_236_ == 0)
{
lean_dec(v___x_221_);
return v_pos_217_;
}
else
{
goto v___jp_222_;
}
}
}
v___jp_237_:
{
uint32_t v___x_238_; uint8_t v___x_239_; 
v___x_238_ = 97;
v___x_239_ = lean_uint32_dec_le(v___x_238_, v___x_231_);
if (v___x_239_ == 0)
{
goto v___jp_232_;
}
else
{
uint32_t v___x_240_; uint8_t v___x_241_; 
v___x_240_ = 122;
v___x_241_ = lean_uint32_dec_le(v___x_231_, v___x_240_);
if (v___x_241_ == 0)
{
goto v___jp_232_;
}
else
{
goto v___jp_222_;
}
}
}
}
else
{
lean_dec(v___x_221_);
return v_pos_217_;
}
v___jp_222_:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_223_ = lean_string_utf8_next_fast(v_str_218_, v___x_221_);
v___x_224_ = lean_nat_sub(v___x_223_, v___x_221_);
lean_dec(v___x_221_);
v___x_225_ = lean_nat_add(v_pos_217_, v___x_224_);
lean_dec(v___x_224_);
v___x_226_ = lean_nat_dec_lt(v_pos_217_, v___x_225_);
if (v___x_226_ == 0)
{
lean_dec(v___x_225_);
return v_pos_217_;
}
else
{
lean_dec(v_pos_217_);
v_pos_217_ = v___x_225_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__1___boxed(lean_object* v_s_246_, lean_object* v_pos_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__1(v_s_246_, v_pos_247_);
lean_dec_ref(v_s_246_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___redArg(lean_object* v_decoded_249_, lean_object* v___x_250_, lean_object* v___x_251_, lean_object* v_a_252_, lean_object* v_b_253_){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = lean_box(0);
switch(lean_obj_tag(v_a_252_))
{
case 0:
{
lean_object* v_pos_255_; lean_object* v___x_256_; 
v_pos_255_ = lean_ctor_get(v_a_252_, 0);
lean_inc(v_pos_255_);
lean_dec_ref_known(v_a_252_, 1);
v___x_256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_256_, 0, v_pos_255_);
return v___x_256_;
}
case 1:
{
lean_object* v_pos_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_266_; 
v_pos_257_ = lean_ctor_get(v_a_252_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v_a_252_);
if (v_isSharedCheck_266_ == 0)
{
v___x_259_ = v_a_252_;
v_isShared_260_ = v_isSharedCheck_266_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_pos_257_);
lean_dec(v_a_252_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_266_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_261_ = lean_string_utf8_next_fast(v_decoded_249_, v_pos_257_);
lean_dec(v_pos_257_);
if (v_isShared_260_ == 0)
{
lean_ctor_set_tag(v___x_259_, 0);
lean_ctor_set(v___x_259_, 0, v___x_261_);
v___x_263_ = v___x_259_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_261_);
v___x_263_ = v_reuseFailAlloc_265_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
v_a_252_ = v___x_263_;
v_b_253_ = v___x_254_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_267_; lean_object* v_table_268_; lean_object* v_stackPos_269_; lean_object* v_needlePos_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_321_; 
v_needle_267_ = lean_ctor_get(v_a_252_, 0);
v_table_268_ = lean_ctor_get(v_a_252_, 1);
v_stackPos_269_ = lean_ctor_get(v_a_252_, 2);
v_needlePos_270_ = lean_ctor_get(v_a_252_, 3);
v_isSharedCheck_321_ = !lean_is_exclusive(v_a_252_);
if (v_isSharedCheck_321_ == 0)
{
v___x_272_ = v_a_252_;
v_isShared_273_ = v_isSharedCheck_321_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_needlePos_270_);
lean_inc(v_stackPos_269_);
lean_inc(v_table_268_);
lean_inc(v_needle_267_);
lean_dec(v_a_252_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_321_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v_str_274_; lean_object* v_startInclusive_275_; lean_object* v_endExclusive_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
v_str_274_ = lean_ctor_get(v_needle_267_, 0);
v_startInclusive_275_ = lean_ctor_get(v_needle_267_, 1);
v_endExclusive_276_ = lean_ctor_get(v_needle_267_, 2);
v___x_277_ = lean_nat_sub(v_stackPos_269_, v_needlePos_270_);
v___x_278_ = lean_nat_sub(v_endExclusive_276_, v_startInclusive_275_);
v___x_279_ = lean_nat_add(v___x_277_, v___x_278_);
v___x_280_ = lean_nat_dec_le(v___x_279_, v___x_251_);
lean_dec(v___x_279_);
if (v___x_280_ == 0)
{
uint8_t v___x_281_; 
lean_dec(v___x_278_);
lean_del_object(v___x_272_);
lean_dec(v_needlePos_270_);
lean_dec(v_stackPos_269_);
lean_dec_ref(v_table_268_);
lean_dec_ref(v_needle_267_);
v___x_281_ = lean_nat_dec_lt(v___x_277_, v___x_251_);
lean_dec(v___x_277_);
if (v___x_281_ == 0)
{
lean_inc(v_b_253_);
return v_b_253_;
}
else
{
lean_object* v___x_282_; 
v___x_282_ = lean_box(3);
v_a_252_ = v___x_282_;
v_b_253_ = v___x_254_;
goto _start;
}
}
else
{
uint8_t v_stackByte_284_; lean_object* v___x_285_; uint8_t v_patByte_286_; uint8_t v___x_287_; 
lean_dec(v___x_277_);
lean_inc(v_stackPos_269_);
v_stackByte_284_ = lean_string_get_byte_fast(v_decoded_249_, v_stackPos_269_);
v___x_285_ = lean_nat_add(v_startInclusive_275_, v_needlePos_270_);
v_patByte_286_ = lean_string_get_byte_fast(v_str_274_, v___x_285_);
v___x_287_ = lean_uint8_dec_eq(v_stackByte_284_, v_patByte_286_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; uint8_t v_decide_289_; 
lean_dec(v___x_278_);
v___x_288_ = lean_unsigned_to_nat(0u);
v_decide_289_ = lean_nat_dec_eq(v_needlePos_270_, v___x_288_);
if (v_decide_289_ == 0)
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v_newNeedlePos_292_; uint8_t v___x_293_; 
v___x_290_ = lean_unsigned_to_nat(1u);
v___x_291_ = lean_nat_sub(v_needlePos_270_, v___x_290_);
lean_dec(v_needlePos_270_);
v_newNeedlePos_292_ = lean_array_fget_borrowed(v_table_268_, v___x_291_);
lean_dec(v___x_291_);
v___x_293_ = lean_nat_dec_eq(v_newNeedlePos_292_, v___x_288_);
if (v___x_293_ == 0)
{
lean_object* v___x_295_; 
lean_inc(v_newNeedlePos_292_);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 3, v_newNeedlePos_292_);
v___x_295_ = v___x_272_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_needle_267_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_table_268_);
lean_ctor_set(v_reuseFailAlloc_297_, 2, v_stackPos_269_);
lean_ctor_set(v_reuseFailAlloc_297_, 3, v_newNeedlePos_292_);
v___x_295_ = v_reuseFailAlloc_297_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
v_a_252_ = v___x_295_;
v_b_253_ = v___x_254_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_298_; lean_object* v___x_300_; 
v_nextStackPos_298_ = l_String_Slice_posGE___redArg(v___x_250_, v_stackPos_269_);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 3, v___x_288_);
lean_ctor_set(v___x_272_, 2, v_nextStackPos_298_);
v___x_300_ = v___x_272_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_needle_267_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_table_268_);
lean_ctor_set(v_reuseFailAlloc_302_, 2, v_nextStackPos_298_);
lean_ctor_set(v_reuseFailAlloc_302_, 3, v___x_288_);
v___x_300_ = v_reuseFailAlloc_302_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
v_a_252_ = v___x_300_;
v_b_253_ = v___x_254_;
goto _start;
}
}
}
else
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v_nextStackPos_305_; lean_object* v___x_307_; 
lean_dec(v_needlePos_270_);
v___x_303_ = lean_unsigned_to_nat(1u);
v___x_304_ = lean_nat_add(v_stackPos_269_, v___x_303_);
lean_dec(v_stackPos_269_);
v_nextStackPos_305_ = l_String_Slice_posGE___redArg(v___x_250_, v___x_304_);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 3, v___x_288_);
lean_ctor_set(v___x_272_, 2, v_nextStackPos_305_);
v___x_307_ = v___x_272_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_needle_267_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_table_268_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v_nextStackPos_305_);
lean_ctor_set(v_reuseFailAlloc_309_, 3, v___x_288_);
v___x_307_ = v_reuseFailAlloc_309_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
v_a_252_ = v___x_307_;
v_b_253_ = v___x_254_;
goto _start;
}
}
}
else
{
lean_object* v___x_310_; lean_object* v_nextStackPos_311_; lean_object* v_nextNeedlePos_312_; uint8_t v_decide_313_; 
v___x_310_ = lean_unsigned_to_nat(1u);
v_nextStackPos_311_ = lean_nat_add(v_stackPos_269_, v___x_310_);
lean_dec(v_stackPos_269_);
v_nextNeedlePos_312_ = lean_nat_add(v_needlePos_270_, v___x_310_);
lean_dec(v_needlePos_270_);
v_decide_313_ = lean_nat_dec_eq(v_nextNeedlePos_312_, v___x_278_);
lean_dec(v___x_278_);
if (v_decide_313_ == 0)
{
lean_object* v___x_315_; 
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 3, v_nextNeedlePos_312_);
lean_ctor_set(v___x_272_, 2, v_nextStackPos_311_);
v___x_315_ = v___x_272_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_needle_267_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_table_268_);
lean_ctor_set(v_reuseFailAlloc_317_, 2, v_nextStackPos_311_);
lean_ctor_set(v_reuseFailAlloc_317_, 3, v_nextNeedlePos_312_);
v___x_315_ = v_reuseFailAlloc_317_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
v_a_252_ = v___x_315_;
goto _start;
}
}
else
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
lean_del_object(v___x_272_);
lean_dec_ref(v_table_268_);
lean_dec_ref(v_needle_267_);
v___x_318_ = lean_nat_sub(v_nextStackPos_311_, v_nextNeedlePos_312_);
lean_dec(v_nextNeedlePos_312_);
lean_dec(v_nextStackPos_311_);
v___x_319_ = l_String_Slice_pos_x21(v___x_250_, v___x_318_);
lean_dec(v___x_318_);
v___x_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
return v___x_320_;
}
}
}
}
}
case 3:
{
lean_inc(v_b_253_);
return v_b_253_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___redArg___boxed(lean_object* v_decoded_322_, lean_object* v___x_323_, lean_object* v___x_324_, lean_object* v_a_325_, lean_object* v_b_326_){
_start:
{
lean_object* v_res_327_; 
v_res_327_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___redArg(v_decoded_322_, v___x_323_, v___x_324_, v_a_325_, v_b_326_);
lean_dec(v_b_326_);
lean_dec(v___x_324_);
lean_dec_ref(v___x_323_);
lean_dec_ref(v_decoded_322_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken(lean_object* v_output_332_, lean_object* v_port_333_){
_start:
{
lean_object* v_decoded_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v_serverUrl_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___y_344_; lean_object* v___x_369_; uint8_t v___x_370_; 
v_decoded_334_ = l_System_Uri_unescapeUri(v_output_332_);
v___x_335_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__0));
v___x_336_ = l_Nat_reprFast(v_port_333_);
v___x_337_ = lean_string_append(v___x_335_, v___x_336_);
lean_dec_ref(v___x_336_);
v___x_338_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__1));
v_serverUrl_339_ = lean_string_append(v___x_337_, v___x_338_);
v___x_340_ = lean_unsigned_to_nat(0u);
v___x_341_ = lean_string_utf8_byte_size(v_decoded_334_);
lean_inc_ref(v_decoded_334_);
v___x_342_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_342_, 0, v_decoded_334_);
lean_ctor_set(v___x_342_, 1, v___x_340_);
lean_ctor_set(v___x_342_, 2, v___x_341_);
v___x_369_ = lean_string_utf8_byte_size(v_serverUrl_339_);
v___x_370_ = lean_nat_dec_eq(v___x_369_, v___x_340_);
if (v___x_370_ == 0)
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
lean_inc_ref(v_serverUrl_339_);
v___x_371_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_371_, 0, v_serverUrl_339_);
lean_ctor_set(v___x_371_, 1, v___x_340_);
lean_ctor_set(v___x_371_, 2, v___x_369_);
v___x_372_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_371_);
v___x_373_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_373_, 0, v___x_371_);
lean_ctor_set(v___x_373_, 1, v___x_372_);
lean_ctor_set(v___x_373_, 2, v___x_340_);
lean_ctor_set(v___x_373_, 3, v___x_340_);
v___y_344_ = v___x_373_;
goto v___jp_343_;
}
else
{
lean_object* v___x_374_; 
v___x_374_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__2));
v___y_344_ = v___x_374_;
goto v___jp_343_;
}
v___jp_343_:
{
lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_345_ = lean_box(0);
v___x_346_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___redArg(v_decoded_334_, v___x_342_, v___x_341_, v___y_344_, v___x_345_);
lean_dec_ref_known(v___x_342_, 3);
if (!lean_is_scalar(v___x_346_))
{
lean_object* v_val_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_368_; 
v_val_347_ = lean_ctor_get(v___x_346_, 0);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_346_);
if (v_isSharedCheck_368_ == 0)
{
v___x_349_ = v___x_346_;
v_isShared_350_ = v_isSharedCheck_368_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_val_347_);
lean_dec(v___x_346_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_368_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_351_ = lean_string_utf8_byte_size(v_serverUrl_339_);
v___x_352_ = lean_nat_sub(v___x_341_, v_val_347_);
v___x_353_ = lean_nat_dec_le(v___x_351_, v___x_352_);
lean_dec(v___x_352_);
if (v___x_353_ == 0)
{
lean_del_object(v___x_349_);
lean_dec(v_val_347_);
lean_dec_ref(v_serverUrl_339_);
lean_dec_ref(v_decoded_334_);
return v___x_345_;
}
else
{
uint8_t v___x_354_; 
v___x_354_ = lean_string_memcmp(v_decoded_334_, v_serverUrl_339_, v_val_347_, v___x_340_, v___x_351_);
lean_dec_ref(v_serverUrl_339_);
if (v___x_354_ == 0)
{
lean_del_object(v___x_349_);
lean_dec(v_val_347_);
lean_dec_ref(v_decoded_334_);
return v___x_345_;
}
else
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; 
lean_inc(v_val_347_);
lean_inc_ref_n(v_decoded_334_, 2);
v___x_355_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_355_, 0, v_decoded_334_);
lean_ctor_set(v___x_355_, 1, v_val_347_);
lean_ctor_set(v___x_355_, 2, v___x_341_);
v___x_356_ = l_String_Slice_pos_x21(v___x_355_, v___x_351_);
lean_dec_ref_known(v___x_355_, 3);
v___x_357_ = lean_nat_add(v_val_347_, v___x_356_);
lean_dec(v___x_356_);
lean_dec(v_val_347_);
lean_inc(v___x_357_);
v___x_358_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_358_, 0, v_decoded_334_);
lean_ctor_set(v___x_358_, 1, v___x_357_);
lean_ctor_set(v___x_358_, 2, v___x_341_);
v___x_359_ = l_String_Slice_Pos_skipWhile___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__1(v___x_358_, v___x_340_);
lean_dec_ref_known(v___x_358_, 3);
v___x_360_ = lean_nat_add(v___x_357_, v___x_359_);
lean_dec(v___x_359_);
v___x_361_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_361_, 0, v_decoded_334_);
lean_ctor_set(v___x_361_, 1, v___x_357_);
lean_ctor_set(v___x_361_, 2, v___x_360_);
v___x_362_ = l_String_Slice_toString(v___x_361_);
lean_dec_ref_known(v___x_361_, 3);
v___x_363_ = lean_string_utf8_byte_size(v___x_362_);
v___x_364_ = lean_nat_dec_eq(v___x_363_, v___x_340_);
if (v___x_364_ == 0)
{
lean_object* v___x_366_; 
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 0, v___x_362_);
v___x_366_ = v___x_349_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_362_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
else
{
lean_dec_ref(v___x_362_);
lean_del_object(v___x_349_);
return v___x_345_;
}
}
}
}
}
else
{
lean_dec_ref(v_serverUrl_339_);
lean_dec_ref(v_decoded_334_);
return v___x_345_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___boxed(lean_object* v_output_375_, lean_object* v_port_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken(v_output_375_, v_port_376_);
lean_dec(v_port_376_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0(lean_object* v_decoded_378_, lean_object* v___x_379_, lean_object* v___x_380_, lean_object* v_inst_381_, lean_object* v_R_382_, lean_object* v_a_383_, lean_object* v_b_384_, lean_object* v_c_385_){
_start:
{
lean_object* v___x_386_; 
v___x_386_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___redArg(v_decoded_378_, v___x_379_, v___x_380_, v_a_383_, v_b_384_);
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0___boxed(lean_object* v_decoded_387_, lean_object* v___x_388_, lean_object* v___x_389_, lean_object* v_inst_390_, lean_object* v_R_391_, lean_object* v_a_392_, lean_object* v_b_393_, lean_object* v_c_394_){
_start:
{
lean_object* v_res_395_; 
v_res_395_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_CLI_Samply_0__Lake_Samply_extractToken_spec__0(v_decoded_387_, v___x_388_, v___x_389_, v_inst_390_, v_R_391_, v_a_392_, v_b_393_, v_c_394_);
lean_dec(v_b_393_);
lean_dec(v___x_389_);
lean_dec_ref(v___x_388_);
lean_dec_ref(v_decoded_387_);
return v_res_395_;
}
}
static lean_object* _init_l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1___closed__0(void){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_396_ = l_instInhabitedError;
v___x_397_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_397_, 0, lean_box(0));
lean_closure_set(v___x_397_, 1, lean_box(0));
lean_closure_set(v___x_397_, 2, v___x_396_);
return v___x_397_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1(lean_object* v_msg_398_){
_start:
{
lean_object* v___x_400_; lean_object* v___x_1071__overap_401_; lean_object* v___x_402_; 
v___x_400_ = lean_obj_once(&l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1___closed__0, &l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1___closed__0_once, _init_l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1___closed__0);
v___x_1071__overap_401_ = lean_panic_fn_borrowed(v___x_400_, v_msg_398_);
v___x_402_ = lean_apply_1(v___x_1071__overap_401_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_402_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_402_);
lean_dec_ref(v___x_402_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1___boxed(lean_object* v_msg_403_, lean_object* v___y_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1(v_msg_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
return v_res_405_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__2));
v___x_410_ = lean_mk_io_user_error(v___x_409_);
return v___x_410_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg(lean_object* v_val_411_, lean_object* v_timeoutMs_412_, lean_object* v_cfg_413_, lean_object* v_proc_414_, lean_object* v_logFile_415_, lean_object* v_port_416_){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; 
v___x_418_ = lean_box(0);
v___x_419_ = lean_io_mono_ms_now();
v___x_420_ = lean_nat_sub(v___x_419_, v_val_411_);
lean_dec(v___x_419_);
v___x_421_ = lean_nat_dec_lt(v_timeoutMs_412_, v___x_420_);
lean_dec(v___x_420_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; 
v___x_422_ = lean_io_process_child_try_wait(v_cfg_413_, v_proc_414_);
if (lean_ptr_tag(v___x_422_) == 0)
{
lean_object* v_a_423_; 
v_a_423_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_a_423_);
lean_dec_ref_known(v___x_422_, 1);
if (lean_obj_tag(v_a_423_) == 1)
{
lean_object* v_val_424_; lean_object* v___y_425_; uint8_t v___y_426_; 
v_val_424_ = lean_ctor_get(v_a_423_, 0);
lean_inc(v_val_424_);
lean_dec_ref_known(v_a_423_, 1);
{
struct lean_results_1 _res = l_IO_FS_readFile(v_logFile_415_);
v___y_425_ = _res.v0;
v___y_426_ = _res.v1;
}
if (v___y_426_ == 0)
{
lean_object* v___x_427_; uint32_t v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; uint8_t v_tag_436_; 
v___x_427_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__0));
v___x_428_ = lean_unbox_uint32(v_val_424_);
lean_dec(v_val_424_);
v___x_429_ = lean_uint32_to_nat(v___x_428_);
v___x_430_ = l_Nat_reprFast(v___x_429_);
lean_dec(v___x_429_);
v___x_431_ = lean_string_append(v___x_427_, v___x_430_);
lean_dec_ref(v___x_430_);
v___x_432_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__1));
v___x_433_ = lean_string_append(v___x_431_, v___x_432_);
v___x_434_ = lean_string_append(v___x_433_, v___y_425_);
lean_dec(v___y_425_);
v___x_435_ = lean_mk_io_user_error(v___x_434_);
v_tag_436_ = 1;
struct lean_results_1 _res = {v___x_435_, v_tag_436_};
return _res;
}
else
{
uint8_t v_tag_437_; 
lean_dec(v_val_424_);
v_tag_437_ = 1;
struct lean_results_1 _res = {v___y_425_, v_tag_437_};
return _res;
}
}
else
{
lean_object* v___y_438_; uint8_t v___y_439_; 
lean_dec(v_a_423_);
{
struct lean_results_1 _res = l_IO_FS_readFile(v_logFile_415_);
v___y_438_ = _res.v0;
v___y_439_ = _res.v1;
}
if (v___y_439_ == 0)
{
lean_object* v___x_440_; 
v___x_440_ = l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken(v___y_438_, v_port_416_);
if (lean_obj_tag(v___x_440_) == 1)
{
lean_object* v___x_441_; uint8_t v_tag_442_; 
v___x_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
lean_ctor_set(v___x_441_, 1, v___x_418_);
v_tag_442_ = 0;
struct lean_results_1 _res = {v___x_441_, v_tag_442_};
return _res;
}
else
{
uint32_t v___x_443_; lean_object* v___x_444_; 
lean_dec(v___x_440_);
v___x_443_ = 200;
v___x_444_ = l_IO_sleep(v___x_443_);
goto _start;
}
}
else
{
uint8_t v_tag_447_; 
v_tag_447_ = 1;
struct lean_results_1 _res = {v___y_438_, v_tag_447_};
return _res;
}
}
}
else
{
lean_object* v_a_448_; uint8_t v_tag_449_; 
v_a_448_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_a_448_);
lean_dec_ref_known(v___x_422_, 1);
v_tag_449_ = 1;
struct lean_results_1 _res = {v_a_448_, v_tag_449_};
return _res;
}
}
else
{
lean_object* v___x_450_; uint8_t v_tag_451_; 
v___x_450_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___closed__3);
v_tag_451_ = 1;
struct lean_results_1 _res = {v___x_450_, v_tag_451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg___boxed(lean_object* v_val_452_, lean_object* v_timeoutMs_453_, lean_object* v_cfg_454_, lean_object* v_proc_455_, lean_object* v_logFile_456_, lean_object* v_port_457_, lean_object* v___y_458_){
_start:
{
lean_object* v_res_459_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg(v_val_452_, v_timeoutMs_453_, v_cfg_454_, v_proc_455_, v_logFile_456_, v_port_457_);
v_res_459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_459_, 0, _res.v0);
}
lean_dec(v_port_457_);
lean_dec_ref(v_logFile_456_);
lean_dec_ref(v_proc_455_);
lean_dec_ref(v_cfg_454_);
lean_dec(v_timeoutMs_453_);
lean_dec(v_val_452_);
return v_res_459_;
}
}
static lean_object* _init_l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__3(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_463_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__2));
v___x_464_ = lean_unsigned_to_nat(2u);
v___x_465_ = lean_unsigned_to_nat(58u);
v___x_466_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__1));
v___x_467_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__0));
v___x_468_ = l_mkPanicMessageWithDecl(v___x_467_, v___x_466_, v___x_465_, v___x_464_, v___x_463_);
return v___x_468_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer(lean_object* v_cfg_469_, lean_object* v_logFile_470_, lean_object* v_proc_471_, lean_object* v_port_472_, lean_object* v_timeoutMs_473_){
_start:
{
lean_object* v___x_475_; lean_object* v___y_476_; uint8_t v___y_477_; 
v___x_475_ = lean_io_mono_ms_now();
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg(v___x_475_, v_timeoutMs_473_, v_cfg_469_, v_proc_471_, v_logFile_470_, v_port_472_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
lean_dec(v___x_475_);
if (v___y_477_ == 0)
{
lean_object* v_fst_478_; 
v_fst_478_ = lean_ctor_get(v___y_476_, 0);
lean_inc(v_fst_478_);
lean_dec(v___y_476_);
if (!lean_is_scalar(v_fst_478_))
{
lean_object* v_val_482_; uint8_t v_tag_483_; 
v_val_482_ = lean_ctor_get(v_fst_478_, 0);
lean_inc(v_val_482_);
lean_dec_ref_known(v_fst_478_, 1);
v_tag_483_ = 0;
struct lean_results_1 _res = {v_val_482_, v_tag_483_};
return _res;
}
else
{
lean_object* v___x_479_; 
v___x_479_ = lean_obj_once(&l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__3, &l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__3_once, _init_l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___closed__3);
return l_panic___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__1(v___x_479_);
}
}
else
{
uint8_t v_tag_484_; 
v_tag_484_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer___boxed(lean_object* v_cfg_485_, lean_object* v_logFile_486_, lean_object* v_proc_487_, lean_object* v_port_488_, lean_object* v_timeoutMs_489_, lean_object* v_a_490_){
_start:
{
lean_object* v_res_491_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer(v_cfg_485_, v_logFile_486_, v_proc_487_, v_port_488_, v_timeoutMs_489_);
v_res_491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_491_, 0, _res.v0);
}
lean_dec(v_timeoutMs_489_);
lean_dec(v_port_488_);
lean_dec_ref(v_proc_487_);
lean_dec_ref(v_logFile_486_);
lean_dec_ref(v_cfg_485_);
return v_res_491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0(lean_object* v_val_492_, lean_object* v_timeoutMs_493_, lean_object* v_cfg_494_, lean_object* v_proc_495_, lean_object* v_logFile_496_, lean_object* v_port_497_, lean_object* v_inst_498_, lean_object* v_a_499_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___redArg(v_val_492_, v_timeoutMs_493_, v_cfg_494_, v_proc_495_, v_logFile_496_, v_port_497_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0___boxed(lean_object* v_val_503_, lean_object* v_timeoutMs_504_, lean_object* v_cfg_505_, lean_object* v_proc_506_, lean_object* v_logFile_507_, lean_object* v_port_508_, lean_object* v_inst_509_, lean_object* v_a_510_, lean_object* v___y_511_){
_start:
{
lean_object* v_res_512_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lake_CLI_Samply_0__Lake_Samply_waitForServer_spec__0(v_val_503_, v_timeoutMs_504_, v_cfg_505_, v_proc_506_, v_logFile_507_, v_port_508_, v_inst_509_, v_a_510_);
v_res_512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_512_, 0, _res.v0);
}
lean_dec_ref(v_a_510_);
lean_dec(v_port_508_);
lean_dec_ref(v_logFile_507_);
lean_dec_ref(v_proc_506_);
lean_dec_ref(v_cfg_505_);
lean_dec(v_timeoutMs_504_);
lean_dec(v_val_503_);
return v_res_512_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__0(lean_object* v_j_513_, lean_object* v_k_514_){
_start:
{
lean_object* v___x_515_; lean_object* v___y_516_; uint8_t v___y_517_; 
v___x_515_ = l_Lean_Json_getObjValD(v_j_513_, v_k_514_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_515_);
v___y_516_ = _res.v0;
v___y_517_ = _res.v1;
}
lean_dec(v___x_515_);
struct lean_results_1 _res = {v___y_516_, v___y_517_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__0___boxed(lean_object* v_j_518_, lean_object* v_k_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__0(v_j_518_, v_k_519_);
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
lean_dec_ref(v_k_519_);
lean_dec(v_j_518_);
return v_res_520_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(lean_object* v_e_521_){
_start:
{
if (lean_ptr_tag(v_e_521_) == 0)
{
lean_object* v_a_523_; lean_object* v___x_524_; uint8_t v_tag_525_; 
v_a_523_ = lean_ctor_get(v_e_521_, 0);
lean_inc(v_a_523_);
lean_dec_ref_known(v_e_521_, 1);
v___x_524_ = lean_mk_io_user_error(v_a_523_);
v_tag_525_ = 1;
struct lean_results_1 _res = {v___x_524_, v_tag_525_};
return _res;
}
else
{
lean_object* v_a_526_; uint8_t v_tag_527_; 
v_a_526_ = lean_ctor_get(v_e_521_, 0);
lean_inc(v_a_526_);
lean_dec_ref_known(v_e_521_, 1);
v_tag_527_ = 0;
struct lean_results_1 _res = {v_a_526_, v_tag_527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg___boxed(lean_object* v_e_528_, lean_object* v_a_529_){
_start:
{
lean_object* v_res_530_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v_e_528_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
return v_res_530_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1(lean_object* v_00_u03b1_531_, lean_object* v_e_532_){
_start:
{
return l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v_e_532_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___boxed(lean_object* v_00_u03b1_536_, lean_object* v_e_537_, lean_object* v_a_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1(v_00_u03b1_536_, v_e_537_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4_spec__5(size_t v_sz_540_, size_t v_i_541_, lean_object* v_bs_542_){
_start:
{
uint8_t v___x_543_; 
v___x_543_ = lean_usize_dec_lt(v_i_541_, v_sz_540_);
if (v___x_543_ == 0)
{
uint8_t v_tag_544_; 
v_tag_544_ = 1;
struct lean_results_1 _res = {v_bs_542_, v_tag_544_};
return _res;
}
else
{
lean_object* v_v_545_; lean_object* v___x_546_; lean_object* v_bs_x27_547_; size_t v___x_548_; size_t v___x_549_; lean_object* v___x_550_; 
v_v_545_ = lean_array_uget(v_bs_542_, v_i_541_);
v___x_546_ = lean_unsigned_to_nat(0u);
v_bs_x27_547_ = lean_array_uset(v_bs_542_, v_i_541_, v___x_546_);
v___x_548_ = ((size_t)1ULL);
v___x_549_ = lean_usize_add(v_i_541_, v___x_548_);
v___x_550_ = lean_array_uset(v_bs_x27_547_, v_i_541_, v_v_545_);
v_i_541_ = v___x_549_;
v_bs_542_ = v___x_550_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4_spec__5___boxed(lean_object* v_sz_553_, lean_object* v_i_554_, lean_object* v_bs_555_){
_start:
{
size_t v_sz_boxed_556_; size_t v_i_boxed_557_; lean_object* v_res_558_; 
v_sz_boxed_556_ = lean_unbox_usize(v_sz_553_);
lean_dec(v_sz_553_);
v_i_boxed_557_ = lean_unbox_usize(v_i_554_);
lean_dec(v_i_554_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4_spec__5(v_sz_boxed_556_, v_i_boxed_557_, v_bs_555_);
v_res_558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_558_, 0, _res.v0);
}
return v_res_558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4(lean_object* v_x_560_){
_start:
{
if (lean_obj_tag(v_x_560_) == 4)
{
lean_object* v_elems_561_; size_t v_sz_562_; size_t v___x_563_; 
v_elems_561_ = lean_ctor_get(v_x_560_, 0);
lean_inc_ref(v_elems_561_);
lean_dec_ref_known(v_x_560_, 1);
v_sz_562_ = lean_array_size(v_elems_561_);
v___x_563_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4_spec__5(v_sz_562_, v___x_563_, v_elems_561_);
}
else
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; uint8_t v_tag_572_; 
v___x_566_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___closed__0));
v___x_567_ = lean_unsigned_to_nat(80u);
v___x_568_ = l_Lean_Json_pretty(v_x_560_, v___x_567_);
v___x_569_ = lean_string_append(v___x_566_, v___x_568_);
lean_dec_ref(v___x_568_);
v___x_570_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6));
v___x_571_ = lean_string_append(v___x_569_, v___x_570_);
v_tag_572_ = 0;
struct lean_results_1 _res = {v___x_571_, v_tag_572_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___boxed(lean_object* v_x_573_){
_start:
{
lean_object* v_res_574_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4(v_x_573_);
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
return v_res_574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(lean_object* v_j_575_, lean_object* v_k_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Lean_Json_getObjValD(v_j_575_, v_k_576_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4(v___x_577_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3___boxed(lean_object* v_j_580_, lean_object* v_k_581_){
_start:
{
lean_object* v_res_582_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(v_j_580_, v_k_581_);
v_res_582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_582_, 0, _res.v0);
}
lean_dec_ref(v_k_581_);
lean_dec(v_j_580_);
return v_res_582_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7_spec__9(size_t v_sz_583_, size_t v_i_584_, lean_object* v_bs_585_){
_start:
{
uint8_t v___x_586_; 
v___x_586_ = lean_usize_dec_lt(v_i_584_, v_sz_583_);
if (v___x_586_ == 0)
{
uint8_t v_tag_587_; 
v_tag_587_ = 1;
struct lean_results_1 _res = {v_bs_585_, v_tag_587_};
return _res;
}
else
{
lean_object* v_v_588_; lean_object* v___y_589_; uint8_t v___y_590_; 
v_v_588_ = lean_array_uget_borrowed(v_bs_585_, v_i_584_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_v_588_);
v___y_589_ = _res.v0;
v___y_590_ = _res.v1;
}
if (v___y_590_ == 0)
{
uint8_t v_tag_591_; 
lean_dec_ref(v_bs_585_);
v_tag_591_ = 0;
struct lean_results_1 _res = {v___y_589_, v_tag_591_};
return _res;
}
else
{
lean_object* v___x_592_; lean_object* v_bs_x27_593_; size_t v___x_594_; size_t v___x_595_; lean_object* v___x_596_; 
v___x_592_ = lean_unsigned_to_nat(0u);
v_bs_x27_593_ = lean_array_uset(v_bs_585_, v_i_584_, v___x_592_);
v___x_594_ = ((size_t)1ULL);
v___x_595_ = lean_usize_add(v_i_584_, v___x_594_);
v___x_596_ = lean_array_uset(v_bs_x27_593_, v_i_584_, v___y_589_);
v_i_584_ = v___x_595_;
v_bs_585_ = v___x_596_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7_spec__9___boxed(lean_object* v_sz_599_, lean_object* v_i_600_, lean_object* v_bs_601_){
_start:
{
size_t v_sz_boxed_602_; size_t v_i_boxed_603_; lean_object* v_res_604_; 
v_sz_boxed_602_ = lean_unbox_usize(v_sz_599_);
lean_dec(v_sz_599_);
v_i_boxed_603_ = lean_unbox_usize(v_i_600_);
lean_dec(v_i_600_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7_spec__9(v_sz_boxed_602_, v_i_boxed_603_, v_bs_601_);
v_res_604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_604_, 0, _res.v0);
}
return v_res_604_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7(lean_object* v_x_605_){
_start:
{
if (lean_obj_tag(v_x_605_) == 4)
{
lean_object* v_elems_606_; size_t v_sz_607_; size_t v___x_608_; 
v_elems_606_ = lean_ctor_get(v_x_605_, 0);
lean_inc_ref(v_elems_606_);
lean_dec_ref_known(v_x_605_, 1);
v_sz_607_ = lean_array_size(v_elems_606_);
v___x_608_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7_spec__9(v_sz_607_, v___x_608_, v_elems_606_);
}
else
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; uint8_t v_tag_617_; 
v___x_611_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___closed__0));
v___x_612_ = lean_unsigned_to_nat(80u);
v___x_613_ = l_Lean_Json_pretty(v_x_605_, v___x_612_);
v___x_614_ = lean_string_append(v___x_611_, v___x_613_);
lean_dec_ref(v___x_613_);
v___x_615_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6));
v___x_616_ = lean_string_append(v___x_614_, v___x_615_);
v_tag_617_ = 0;
struct lean_results_1 _res = {v___x_616_, v_tag_617_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7___boxed(lean_object* v_x_618_){
_start:
{
lean_object* v_res_619_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7(v_x_618_);
v_res_619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_619_, 0, _res.v0);
}
return v_res_619_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5(lean_object* v_j_620_, lean_object* v_k_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_Json_getObjValD(v_j_620_, v_k_621_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5_spec__7(v___x_622_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5___boxed(lean_object* v_j_625_, lean_object* v_k_626_){
_start:
{
lean_object* v_res_627_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5(v_j_625_, v_k_626_);
v_res_627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_627_, 0, _res.v0);
}
lean_dec_ref(v_k_626_);
lean_dec(v_j_625_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8_spec__13(size_t v_sz_628_, size_t v_i_629_, lean_object* v_bs_630_){
_start:
{
uint8_t v___x_631_; 
v___x_631_ = lean_usize_dec_lt(v_i_629_, v_sz_628_);
if (v___x_631_ == 0)
{
return v_bs_630_;
}
else
{
lean_object* v_v_632_; lean_object* v___x_633_; lean_object* v_bs_x27_634_; lean_object* v___x_635_; lean_object* v___x_636_; size_t v___x_637_; size_t v___x_638_; lean_object* v___x_639_; 
v_v_632_ = lean_array_uget(v_bs_630_, v_i_629_);
v___x_633_ = lean_unsigned_to_nat(0u);
v_bs_x27_634_ = lean_array_uset(v_bs_630_, v_i_629_, v___x_633_);
v___x_635_ = l_Lean_JsonNumber_fromNat(v_v_632_);
v___x_636_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
v___x_637_ = ((size_t)1ULL);
v___x_638_ = lean_usize_add(v_i_629_, v___x_637_);
v___x_639_ = lean_array_uset(v_bs_x27_634_, v_i_629_, v___x_636_);
v_i_629_ = v___x_638_;
v_bs_630_ = v___x_639_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8_spec__13___boxed(lean_object* v_sz_641_, lean_object* v_i_642_, lean_object* v_bs_643_){
_start:
{
size_t v_sz_boxed_644_; size_t v_i_boxed_645_; lean_object* v_res_646_; 
v_sz_boxed_644_ = lean_unbox_usize(v_sz_641_);
lean_dec(v_sz_641_);
v_i_boxed_645_ = lean_unbox_usize(v_i_642_);
lean_dec(v_i_642_);
v_res_646_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8_spec__13(v_sz_boxed_644_, v_i_boxed_645_, v_bs_643_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8(lean_object* v_a_647_){
_start:
{
size_t v_sz_648_; size_t v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v_sz_648_ = lean_array_size(v_a_647_);
v___x_649_ = ((size_t)0ULL);
v___x_650_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8_spec__13(v_sz_648_, v___x_649_, v_a_647_);
v___x_651_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
return v___x_651_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___redArg(lean_object* v_a_652_, lean_object* v_x_653_){
_start:
{
if (!lean_is_scalar(v_x_653_))
{
lean_object* v_key_655_; lean_object* v_tail_656_; uint8_t v___x_657_; 
v_key_655_ = lean_ctor_get(v_x_653_, 0);
v_tail_656_ = lean_ctor_get(v_x_653_, 2);
v___x_657_ = lean_nat_dec_eq(v_key_655_, v_a_652_);
if (v___x_657_ == 0)
{
v_x_653_ = v_tail_656_;
goto _start;
}
else
{
return v___x_657_;
}
}
else
{
uint8_t v___x_654_; 
v___x_654_ = 0;
return v___x_654_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___redArg___boxed(lean_object* v_a_659_, lean_object* v_x_660_){
_start:
{
uint8_t v_res_661_; lean_object* v_r_662_; 
v_res_661_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___redArg(v_a_659_, v_x_660_);
lean_dec(v_x_660_);
lean_dec(v_a_659_);
v_r_662_ = lean_box(v_res_661_);
return v_r_662_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___redArg(lean_object* v_m_663_, lean_object* v_a_664_){
_start:
{
lean_object* v_buckets_665_; lean_object* v___x_666_; uint64_t v___x_667_; uint64_t v___x_668_; uint64_t v___x_669_; uint64_t v_fold_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v___x_673_; size_t v___x_674_; size_t v___x_675_; size_t v___x_676_; size_t v___x_677_; size_t v___x_678_; lean_object* v___x_679_; uint8_t v___x_680_; 
v_buckets_665_ = lean_ctor_get(v_m_663_, 1);
v___x_666_ = lean_array_get_size(v_buckets_665_);
v___x_667_ = lean_uint64_of_nat(v_a_664_);
v___x_668_ = 32ULL;
v___x_669_ = lean_uint64_shift_right(v___x_667_, v___x_668_);
v_fold_670_ = lean_uint64_xor(v___x_667_, v___x_669_);
v___x_671_ = 16ULL;
v___x_672_ = lean_uint64_shift_right(v_fold_670_, v___x_671_);
v___x_673_ = lean_uint64_xor(v_fold_670_, v___x_672_);
v___x_674_ = lean_uint64_to_usize(v___x_673_);
v___x_675_ = lean_usize_of_nat(v___x_666_);
v___x_676_ = ((size_t)1ULL);
v___x_677_ = lean_usize_sub(v___x_675_, v___x_676_);
v___x_678_ = lean_usize_land(v___x_674_, v___x_677_);
v___x_679_ = lean_array_uget_borrowed(v_buckets_665_, v___x_678_);
v___x_680_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___redArg(v_a_664_, v___x_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___redArg___boxed(lean_object* v_m_681_, lean_object* v_a_682_){
_start:
{
uint8_t v_res_683_; lean_object* v_r_684_; 
v_res_683_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___redArg(v_m_681_, v_a_682_);
lean_dec(v_a_682_);
lean_dec_ref(v_m_681_);
v_r_684_ = lean_box(v_res_683_);
return v_r_684_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14_spec__18___redArg(lean_object* v_x_685_, lean_object* v_x_686_){
_start:
{
if (!lean_is_scalar(v_x_686_))
{
lean_object* v_key_687_; lean_object* v_value_688_; lean_object* v_tail_689_; lean_object* v___x_691_; uint8_t v_isShared_692_; uint8_t v_isSharedCheck_712_; 
v_key_687_ = lean_ctor_get(v_x_686_, 0);
v_value_688_ = lean_ctor_get(v_x_686_, 1);
v_tail_689_ = lean_ctor_get(v_x_686_, 2);
v_isSharedCheck_712_ = !lean_is_exclusive(v_x_686_);
if (v_isSharedCheck_712_ == 0)
{
v___x_691_ = v_x_686_;
v_isShared_692_ = v_isSharedCheck_712_;
goto v_resetjp_690_;
}
else
{
lean_inc(v_tail_689_);
lean_inc(v_value_688_);
lean_inc(v_key_687_);
lean_dec(v_x_686_);
v___x_691_ = lean_box(0);
v_isShared_692_ = v_isSharedCheck_712_;
goto v_resetjp_690_;
}
v_resetjp_690_:
{
lean_object* v___x_693_; uint64_t v___x_694_; uint64_t v___x_695_; uint64_t v___x_696_; uint64_t v_fold_697_; uint64_t v___x_698_; uint64_t v___x_699_; uint64_t v___x_700_; size_t v___x_701_; size_t v___x_702_; size_t v___x_703_; size_t v___x_704_; size_t v___x_705_; lean_object* v___x_706_; lean_object* v___x_708_; 
v___x_693_ = lean_array_get_size(v_x_685_);
v___x_694_ = lean_uint64_of_nat(v_key_687_);
v___x_695_ = 32ULL;
v___x_696_ = lean_uint64_shift_right(v___x_694_, v___x_695_);
v_fold_697_ = lean_uint64_xor(v___x_694_, v___x_696_);
v___x_698_ = 16ULL;
v___x_699_ = lean_uint64_shift_right(v_fold_697_, v___x_698_);
v___x_700_ = lean_uint64_xor(v_fold_697_, v___x_699_);
v___x_701_ = lean_uint64_to_usize(v___x_700_);
v___x_702_ = lean_usize_of_nat(v___x_693_);
v___x_703_ = ((size_t)1ULL);
v___x_704_ = lean_usize_sub(v___x_702_, v___x_703_);
v___x_705_ = lean_usize_land(v___x_701_, v___x_704_);
v___x_706_ = lean_array_uget_borrowed(v_x_685_, v___x_705_);
lean_inc(v___x_706_);
if (v_isShared_692_ == 0)
{
lean_ctor_set(v___x_691_, 2, v___x_706_);
v___x_708_ = v___x_691_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v_key_687_);
lean_ctor_set(v_reuseFailAlloc_711_, 1, v_value_688_);
lean_ctor_set(v_reuseFailAlloc_711_, 2, v___x_706_);
v___x_708_ = v_reuseFailAlloc_711_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
lean_object* v___x_709_; 
v___x_709_ = lean_array_uset(v_x_685_, v___x_705_, v___x_708_);
v_x_685_ = v___x_709_;
v_x_686_ = v_tail_689_;
goto _start;
}
}
}
else
{
return v_x_685_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14___redArg(lean_object* v_i_713_, lean_object* v_source_714_, lean_object* v_target_715_){
_start:
{
lean_object* v___x_716_; uint8_t v___x_717_; 
v___x_716_ = lean_array_get_size(v_source_714_);
v___x_717_ = lean_nat_dec_lt(v_i_713_, v___x_716_);
if (v___x_717_ == 0)
{
lean_dec_ref(v_source_714_);
lean_dec(v_i_713_);
return v_target_715_;
}
else
{
lean_object* v_xs_718_; lean_object* v_es_719_; lean_object* v___x_720_; lean_object* v_source_721_; lean_object* v_target_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v_xs_718_ = lean_ensure_exclusive_array(v_source_714_);
v_es_719_ = lean_array_fget_borrowed(v_xs_718_, v_i_713_);
v___x_720_ = lean_box(0);
v_source_721_ = lean_array_fset_exclusive_no_dec(v_xs_718_, v_i_713_, v___x_720_);
v_target_722_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14_spec__18___redArg(v_target_715_, v_es_719_);
v___x_723_ = lean_unsigned_to_nat(1u);
v___x_724_ = lean_nat_add(v_i_713_, v___x_723_);
lean_dec(v_i_713_);
v_i_713_ = v___x_724_;
v_source_714_ = v_source_721_;
v_target_715_ = v_target_722_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11___redArg(lean_object* v_data_726_){
_start:
{
lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v_nbuckets_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_727_ = lean_array_get_size(v_data_726_);
v___x_728_ = lean_unsigned_to_nat(2u);
v_nbuckets_729_ = lean_nat_mul(v___x_727_, v___x_728_);
v___x_730_ = lean_unsigned_to_nat(0u);
v___x_731_ = lean_box(0);
v___x_732_ = lean_mk_array(v_nbuckets_729_, v___x_731_);
v___x_733_ = lean_array_propagate_mark(v_data_726_, v___x_732_);
v___x_734_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14___redArg(v___x_730_, v_data_726_, v___x_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7___redArg(lean_object* v_m_735_, lean_object* v_a_736_, lean_object* v_b_737_){
_start:
{
lean_object* v_size_738_; lean_object* v_buckets_739_; lean_object* v___x_740_; uint64_t v___x_741_; uint64_t v___x_742_; uint64_t v___x_743_; uint64_t v_fold_744_; uint64_t v___x_745_; uint64_t v___x_746_; uint64_t v___x_747_; size_t v___x_748_; size_t v___x_749_; size_t v___x_750_; size_t v___x_751_; size_t v___x_752_; lean_object* v_bkt_753_; uint8_t v___x_754_; 
v_size_738_ = lean_ctor_get(v_m_735_, 0);
v_buckets_739_ = lean_ctor_get(v_m_735_, 1);
v___x_740_ = lean_array_get_size(v_buckets_739_);
v___x_741_ = lean_uint64_of_nat(v_a_736_);
v___x_742_ = 32ULL;
v___x_743_ = lean_uint64_shift_right(v___x_741_, v___x_742_);
v_fold_744_ = lean_uint64_xor(v___x_741_, v___x_743_);
v___x_745_ = 16ULL;
v___x_746_ = lean_uint64_shift_right(v_fold_744_, v___x_745_);
v___x_747_ = lean_uint64_xor(v_fold_744_, v___x_746_);
v___x_748_ = lean_uint64_to_usize(v___x_747_);
v___x_749_ = lean_usize_of_nat(v___x_740_);
v___x_750_ = ((size_t)1ULL);
v___x_751_ = lean_usize_sub(v___x_749_, v___x_750_);
v___x_752_ = lean_usize_land(v___x_748_, v___x_751_);
v_bkt_753_ = lean_array_uget_borrowed(v_buckets_739_, v___x_752_);
v___x_754_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___redArg(v_a_736_, v_bkt_753_);
if (v___x_754_ == 0)
{
lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_775_; 
lean_inc_ref(v_buckets_739_);
lean_inc(v_size_738_);
v_isSharedCheck_775_ = !lean_is_exclusive(v_m_735_);
if (v_isSharedCheck_775_ == 0)
{
lean_object* v_unused_776_; lean_object* v_unused_777_; 
v_unused_776_ = lean_ctor_get(v_m_735_, 1);
lean_dec(v_unused_776_);
v_unused_777_ = lean_ctor_get(v_m_735_, 0);
lean_dec(v_unused_777_);
v___x_756_ = v_m_735_;
v_isShared_757_ = v_isSharedCheck_775_;
goto v_resetjp_755_;
}
else
{
lean_dec(v_m_735_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_775_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_758_; lean_object* v_size_x27_759_; lean_object* v___x_760_; lean_object* v_buckets_x27_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v___x_758_ = lean_unsigned_to_nat(1u);
v_size_x27_759_ = lean_nat_add(v_size_738_, v___x_758_);
lean_dec(v_size_738_);
lean_inc(v_bkt_753_);
v___x_760_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_760_, 0, v_a_736_);
lean_ctor_set(v___x_760_, 1, v_b_737_);
lean_ctor_set(v___x_760_, 2, v_bkt_753_);
v_buckets_x27_761_ = lean_array_uset(v_buckets_739_, v___x_752_, v___x_760_);
v___x_762_ = lean_unsigned_to_nat(4u);
v___x_763_ = lean_nat_mul(v_size_x27_759_, v___x_762_);
v___x_764_ = lean_unsigned_to_nat(3u);
v___x_765_ = lean_nat_div(v___x_763_, v___x_764_);
lean_dec(v___x_763_);
v___x_766_ = lean_array_get_size(v_buckets_x27_761_);
v___x_767_ = lean_nat_dec_le(v___x_765_, v___x_766_);
lean_dec(v___x_765_);
if (v___x_767_ == 0)
{
lean_object* v_val_768_; lean_object* v___x_770_; 
v_val_768_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11___redArg(v_buckets_x27_761_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v_val_768_);
lean_ctor_set(v___x_756_, 0, v_size_x27_759_);
v___x_770_ = v___x_756_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_size_x27_759_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_val_768_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
else
{
lean_object* v___x_773_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v_buckets_x27_761_);
lean_ctor_set(v___x_756_, 0, v_size_x27_759_);
v___x_773_ = v___x_756_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v_size_x27_759_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v_buckets_x27_761_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
}
else
{
lean_dec(v_b_737_);
lean_dec(v_a_736_);
return v_m_735_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__9(lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_as_781_, size_t v_sz_782_, size_t v_i_783_, lean_object* v_b_784_){
_start:
{
lean_object* v_a_787_; uint8_t v___x_792_; 
v___x_792_ = lean_usize_dec_lt(v_i_783_, v_sz_782_);
if (v___x_792_ == 0)
{
uint8_t v_tag_793_; 
v_tag_793_ = 0;
struct lean_results_1 _res = {v_b_784_, v_tag_793_};
return _res;
}
else
{
lean_object* v_snd_794_; lean_object* v_snd_795_; lean_object* v_snd_796_; lean_object* v_fst_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_881_; 
v_snd_794_ = lean_ctor_get(v_b_784_, 1);
lean_inc(v_snd_794_);
v_snd_795_ = lean_ctor_get(v_snd_794_, 1);
lean_inc(v_snd_795_);
v_snd_796_ = lean_ctor_get(v_snd_795_, 1);
lean_inc(v_snd_796_);
v_fst_797_ = lean_ctor_get(v_b_784_, 0);
v_isSharedCheck_881_ = !lean_is_exclusive(v_b_784_);
if (v_isSharedCheck_881_ == 0)
{
lean_object* v_unused_882_; 
v_unused_882_ = lean_ctor_get(v_b_784_, 1);
lean_dec(v_unused_882_);
v___x_799_ = v_b_784_;
v_isShared_800_ = v_isSharedCheck_881_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_fst_797_);
lean_dec(v_b_784_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_881_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v_fst_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_879_; 
v_fst_801_ = lean_ctor_get(v_snd_794_, 0);
v_isSharedCheck_879_ = !lean_is_exclusive(v_snd_794_);
if (v_isSharedCheck_879_ == 0)
{
lean_object* v_unused_880_; 
v_unused_880_ = lean_ctor_get(v_snd_794_, 1);
lean_dec(v_unused_880_);
v___x_803_ = v_snd_794_;
v_isShared_804_ = v_isSharedCheck_879_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_fst_801_);
lean_dec(v_snd_794_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_879_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v_fst_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_877_; 
v_fst_805_ = lean_ctor_get(v_snd_795_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v_snd_795_);
if (v_isSharedCheck_877_ == 0)
{
lean_object* v_unused_878_; 
v_unused_878_ = lean_ctor_get(v_snd_795_, 1);
lean_dec(v_unused_878_);
v___x_807_ = v_snd_795_;
v_isShared_808_ = v_isSharedCheck_877_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_fst_805_);
lean_dec(v_snd_795_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_877_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v_array_809_; lean_object* v_start_810_; lean_object* v_stop_811_; uint8_t v___x_812_; 
v_array_809_ = lean_ctor_get(v_snd_796_, 0);
v_start_810_ = lean_ctor_get(v_snd_796_, 1);
v_stop_811_ = lean_ctor_get(v_snd_796_, 2);
v___x_812_ = lean_nat_dec_lt(v_start_810_, v_stop_811_);
if (v___x_812_ == 0)
{
lean_object* v___x_814_; 
if (v_isShared_808_ == 0)
{
v___x_814_ = v___x_807_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v_fst_805_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v_snd_796_);
v___x_814_ = v_reuseFailAlloc_822_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
lean_object* v___x_816_; 
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 1, v___x_814_);
v___x_816_ = v___x_803_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v_fst_801_);
lean_ctor_set(v_reuseFailAlloc_821_, 1, v___x_814_);
v___x_816_ = v_reuseFailAlloc_821_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
lean_object* v___x_818_; 
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 1, v___x_816_);
v___x_818_ = v___x_799_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_fst_797_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v___x_816_);
v___x_818_ = v_reuseFailAlloc_820_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
uint8_t v_tag_819_; 
v_tag_819_ = 0;
struct lean_results_1 _res = {v___x_818_, v_tag_819_};
return _res;
}
}
}
}
else
{
lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_873_; 
lean_inc(v_stop_811_);
lean_inc(v_start_810_);
lean_inc_ref(v_array_809_);
v_isSharedCheck_873_ = !lean_is_exclusive(v_snd_796_);
if (v_isSharedCheck_873_ == 0)
{
lean_object* v_unused_874_; lean_object* v_unused_875_; lean_object* v_unused_876_; 
v_unused_874_ = lean_ctor_get(v_snd_796_, 2);
lean_dec(v_unused_874_);
v_unused_875_ = lean_ctor_get(v_snd_796_, 1);
lean_dec(v_unused_875_);
v_unused_876_ = lean_ctor_get(v_snd_796_, 0);
lean_dec(v_unused_876_);
v___x_824_ = v_snd_796_;
v_isShared_825_ = v_isSharedCheck_873_;
goto v_resetjp_823_;
}
else
{
lean_dec(v_snd_796_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_873_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v_a_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_831_; 
v_a_826_ = lean_array_uget_borrowed(v_as_781_, v_i_783_);
v___x_827_ = lean_array_fget(v_array_809_, v_start_810_);
v___x_828_ = lean_unsigned_to_nat(1u);
v___x_829_ = lean_nat_add(v_start_810_, v___x_828_);
lean_dec(v_start_810_);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 1, v___x_829_);
v___x_831_ = v___x_824_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_array_809_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v___x_829_);
lean_ctor_set(v_reuseFailAlloc_872_, 2, v_stop_811_);
v___x_831_ = v_reuseFailAlloc_872_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
uint8_t v___x_842_; 
v___x_842_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___redArg(v_fst_797_, v_a_826_);
if (v___x_842_ == 0)
{
lean_object* v___y_843_; uint8_t v___y_844_; 
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_827_);
v___y_843_ = _res.v0;
v___y_844_ = _res.v1;
}
lean_dec(v___x_827_);
if (v___y_844_ == 0)
{
lean_dec(v___y_843_);
goto v___jp_832_;
}
else
{
lean_object* v___x_845_; uint8_t v___x_846_; 
v___x_845_ = lean_array_get_size(v_a_778_);
v___x_846_ = lean_nat_dec_lt(v_a_826_, v___x_845_);
if (v___x_846_ == 0)
{
lean_dec(v___y_843_);
goto v___jp_832_;
}
else
{
lean_object* v___x_847_; lean_object* v___y_848_; uint8_t v___y_849_; 
v___x_847_ = lean_array_fget_borrowed(v_a_778_, v_a_826_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_847_);
v___y_848_ = _res.v0;
v___y_849_ = _res.v1;
}
if (v___y_849_ == 0)
{
lean_dec(v___y_848_);
lean_dec(v___y_843_);
goto v___jp_832_;
}
else
{
lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_850_ = lean_array_get_size(v_a_779_);
v___x_851_ = lean_nat_dec_lt(v___y_848_, v___x_850_);
if (v___x_851_ == 0)
{
lean_dec(v___y_848_);
lean_dec(v___y_843_);
goto v___jp_832_;
}
else
{
lean_object* v___x_852_; lean_object* v___y_853_; uint8_t v___y_854_; 
v___x_852_ = lean_array_fget_borrowed(v_a_779_, v___y_848_);
lean_dec(v___y_848_);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v___x_852_);
v___y_853_ = _res.v0;
v___y_854_ = _res.v1;
}
if (v___y_854_ == 0)
{
lean_dec(v___y_853_);
lean_dec(v___y_843_);
goto v___jp_832_;
}
else
{
lean_object* v___x_855_; uint8_t v___x_856_; 
v___x_855_ = lean_array_get_size(v_a_780_);
v___x_856_ = lean_nat_dec_lt(v___y_853_, v___x_855_);
if (v___x_856_ == 0)
{
lean_dec(v___y_853_);
lean_dec(v___y_843_);
goto v___jp_832_;
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
lean_del_object(v___x_807_);
lean_del_object(v___x_803_);
lean_del_object(v___x_799_);
v___x_857_ = lean_box(0);
lean_inc_n(v_a_826_, 2);
v___x_858_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7___redArg(v_fst_797_, v_a_826_, v___x_857_);
v___x_859_ = lean_unsigned_to_nat(2u);
v___x_860_ = lean_mk_empty_array_with_capacity(v___x_859_);
v___x_861_ = lean_array_push(v___x_860_, v___y_853_);
v___x_862_ = lean_array_push(v___x_861_, v___y_843_);
v___x_863_ = l_Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8(v___x_862_);
v___x_864_ = lean_array_push(v_fst_801_, v___x_863_);
v___x_865_ = lean_array_push(v_fst_805_, v_a_826_);
v___x_866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_866_, 0, v___x_865_);
lean_ctor_set(v___x_866_, 1, v___x_831_);
v___x_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_867_, 0, v___x_864_);
lean_ctor_set(v___x_867_, 1, v___x_866_);
v___x_868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_868_, 0, v___x_858_);
lean_ctor_set(v___x_868_, 1, v___x_867_);
v_a_787_ = v___x_868_;
goto v___jp_786_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
lean_dec(v___x_827_);
lean_del_object(v___x_807_);
lean_del_object(v___x_803_);
lean_del_object(v___x_799_);
v___x_869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_869_, 0, v_fst_805_);
lean_ctor_set(v___x_869_, 1, v___x_831_);
v___x_870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_870_, 0, v_fst_801_);
lean_ctor_set(v___x_870_, 1, v___x_869_);
v___x_871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_871_, 0, v_fst_797_);
lean_ctor_set(v___x_871_, 1, v___x_870_);
v_a_787_ = v___x_871_;
goto v___jp_786_;
}
v___jp_832_:
{
lean_object* v___x_834_; 
if (v_isShared_808_ == 0)
{
lean_ctor_set(v___x_807_, 1, v___x_831_);
v___x_834_ = v___x_807_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_fst_805_);
lean_ctor_set(v_reuseFailAlloc_841_, 1, v___x_831_);
v___x_834_ = v_reuseFailAlloc_841_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
lean_object* v___x_836_; 
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 1, v___x_834_);
v___x_836_ = v___x_803_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v_fst_801_);
lean_ctor_set(v_reuseFailAlloc_840_, 1, v___x_834_);
v___x_836_ = v_reuseFailAlloc_840_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
lean_object* v___x_838_; 
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 1, v___x_836_);
v___x_838_ = v___x_799_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_fst_797_);
lean_ctor_set(v_reuseFailAlloc_839_, 1, v___x_836_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
v_a_787_ = v___x_838_;
goto v___jp_786_;
}
}
}
}
}
}
}
}
}
}
}
v___jp_786_:
{
size_t v___x_788_; size_t v___x_789_; 
v___x_788_ = ((size_t)1ULL);
v___x_789_ = lean_usize_add(v_i_783_, v___x_788_);
v_i_783_ = v___x_789_;
v_b_784_ = v_a_787_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__9___boxed(lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_as_886_, lean_object* v_sz_887_, lean_object* v_i_888_, lean_object* v_b_889_, lean_object* v___y_890_){
_start:
{
size_t v_sz_boxed_891_; size_t v_i_boxed_892_; lean_object* v_res_893_; 
v_sz_boxed_891_ = lean_unbox_usize(v_sz_887_);
lean_dec(v_sz_887_);
v_i_boxed_892_ = lean_unbox_usize(v_i_888_);
lean_dec(v_i_888_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__9(v_a_883_, v_a_884_, v_a_885_, v_as_886_, v_sz_boxed_891_, v_i_boxed_892_, v_b_889_);
v_res_893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_893_, 0, _res.v0);
}
lean_dec_ref(v_as_886_);
lean_dec_ref(v_a_885_);
lean_dec_ref(v_a_884_);
lean_dec_ref(v_a_883_);
return v_res_893_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__8(void){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_903_ = lean_box(0);
v___x_904_ = lean_unsigned_to_nat(16u);
v___x_905_ = lean_mk_array(v___x_904_, v___x_903_);
return v___x_905_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__9(void){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_906_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__8);
v___x_907_ = lean_unsigned_to_nat(0u);
v___x_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_907_);
lean_ctor_set(v___x_908_, 1, v___x_906_);
return v___x_908_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10(lean_object* v_a_909_, lean_object* v_as_910_, size_t v_sz_911_, size_t v_i_912_, lean_object* v_b_913_){
_start:
{
uint8_t v___x_915_; 
v___x_915_ = lean_usize_dec_lt(v_i_912_, v_sz_911_);
if (v___x_915_ == 0)
{
uint8_t v_tag_916_; 
v_tag_916_ = 0;
struct lean_results_1 _res = {v_b_913_, v_tag_916_};
return _res;
}
else
{
lean_object* v_fst_917_; lean_object* v_snd_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_992_; 
v_fst_917_ = lean_ctor_get(v_b_913_, 0);
v_snd_918_ = lean_ctor_get(v_b_913_, 1);
v_isSharedCheck_992_ = !lean_is_exclusive(v_b_913_);
if (v_isSharedCheck_992_ == 0)
{
v___x_920_ = v_b_913_;
v_isShared_921_ = v_isSharedCheck_992_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_snd_918_);
lean_inc(v_fst_917_);
lean_dec(v_b_913_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_992_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v_a_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___y_927_; uint8_t v___y_928_; 
v___x_922_ = lean_unsigned_to_nat(0u);
v___x_923_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__0));
v_a_924_ = lean_array_uget_borrowed(v_as_910_, v_i_912_);
v___x_925_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_a_924_, v___x_925_);
v___x_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_926_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_926_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (v___y_928_ == 0)
{
lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___y_931_; uint8_t v___y_932_; 
v___x_929_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__2));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_a_924_, v___x_929_);
v___x_930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_930_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_930_);
v___y_931_ = _res.v0;
v___y_932_ = _res.v1;
}
if (v___y_932_ == 0)
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___y_935_; uint8_t v___y_936_; 
v___x_933_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__3));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_a_924_, v___x_933_);
v___x_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_934_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_934_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___y_939_; uint8_t v___y_940_; 
v___x_937_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5(v___y_927_, v___x_937_);
v___x_938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_938_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_938_);
v___y_939_ = _res.v0;
v___y_940_ = _res.v1;
}
if (v___y_940_ == 0)
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___y_943_; uint8_t v___y_944_; 
v___x_941_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(v___y_927_, v___x_941_);
v___x_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_942_, 0, _res.v0);
}
lean_dec(v___y_927_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_942_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
if (v___y_944_ == 0)
{
lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___y_947_; uint8_t v___y_948_; 
v___x_945_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(v___y_931_, v___x_945_);
v___x_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_946_, 0, _res.v0);
}
lean_dec(v___y_931_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_946_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
if (v___y_948_ == 0)
{
lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___y_951_; uint8_t v___y_952_; 
v___x_949_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__7));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(v___y_935_, v___x_949_);
v___x_950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_950_, 0, _res.v0);
}
lean_dec(v___y_935_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_950_);
v___y_951_ = _res.v0;
v___y_952_ = _res.v1;
}
if (v___y_952_ == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_957_; 
v___x_953_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__9, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__9);
v___x_954_ = lean_array_get_size(v___y_943_);
v___x_955_ = l_Array_toSubarray___redArg(v___y_943_, v___x_922_, v___x_954_);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v___x_955_);
lean_ctor_set(v___x_920_, 0, v___x_923_);
v___x_957_ = v___x_920_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_923_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v___x_955_);
v___x_957_ = v_reuseFailAlloc_984_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
lean_object* v___x_958_; lean_object* v___x_959_; size_t v_sz_960_; size_t v___x_961_; lean_object* v___y_962_; uint8_t v___y_963_; 
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v___x_923_);
lean_ctor_set(v___x_958_, 1, v___x_957_);
v___x_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_959_, 0, v___x_953_);
lean_ctor_set(v___x_959_, 1, v___x_958_);
v_sz_960_ = lean_array_size(v___y_939_);
v___x_961_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__9(v___y_947_, v___y_951_, v_a_909_, v___y_939_, v_sz_960_, v___x_961_, v___x_959_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
lean_dec(v___y_939_);
lean_dec(v___y_951_);
lean_dec(v___y_947_);
if (v___y_963_ == 0)
{
lean_object* v_snd_964_; lean_object* v_snd_965_; lean_object* v_fst_966_; lean_object* v_fst_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_981_; 
v_snd_964_ = lean_ctor_get(v___y_962_, 1);
lean_inc(v_snd_964_);
lean_dec(v___y_962_);
v_snd_965_ = lean_ctor_get(v_snd_964_, 1);
lean_inc(v_snd_965_);
v_fst_966_ = lean_ctor_get(v_snd_964_, 0);
lean_inc(v_fst_966_);
lean_dec(v_snd_964_);
v_fst_967_ = lean_ctor_get(v_snd_965_, 0);
v_isSharedCheck_981_ = !lean_is_exclusive(v_snd_965_);
if (v_isSharedCheck_981_ == 0)
{
lean_object* v_unused_982_; 
v_unused_982_ = lean_ctor_get(v_snd_965_, 1);
lean_dec(v_unused_982_);
v___x_969_ = v_snd_965_;
v_isShared_970_ = v_isSharedCheck_981_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_fst_967_);
lean_dec(v_snd_965_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_981_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_975_; 
v___x_971_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_971_, 0, v_fst_966_);
v___x_972_ = lean_array_push(v_fst_917_, v___x_971_);
v___x_973_ = lean_array_push(v_snd_918_, v_fst_967_);
if (v_isShared_970_ == 0)
{
lean_ctor_set(v___x_969_, 1, v___x_973_);
lean_ctor_set(v___x_969_, 0, v___x_972_);
v___x_975_ = v___x_969_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v___x_972_);
lean_ctor_set(v_reuseFailAlloc_980_, 1, v___x_973_);
v___x_975_ = v_reuseFailAlloc_980_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
size_t v___x_976_; size_t v___x_977_; 
v___x_976_ = ((size_t)1ULL);
v___x_977_ = lean_usize_add(v_i_912_, v___x_976_);
v_i_912_ = v___x_977_;
v_b_913_ = v___x_975_;
goto _start;
}
}
}
else
{
uint8_t v_tag_983_; 
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
v_tag_983_ = 1;
struct lean_results_1 _res = {v___y_962_, v_tag_983_};
return _res;
}
}
}
else
{
uint8_t v_tag_985_; 
lean_dec(v___y_947_);
lean_dec(v___y_943_);
lean_dec(v___y_939_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
v_tag_985_ = 1;
struct lean_results_1 _res = {v___y_951_, v_tag_985_};
return _res;
}
}
else
{
uint8_t v_tag_986_; 
lean_dec(v___y_943_);
lean_dec(v___y_939_);
lean_dec(v___y_935_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
v_tag_986_ = 1;
struct lean_results_1 _res = {v___y_947_, v_tag_986_};
return _res;
}
}
else
{
uint8_t v_tag_987_; 
lean_dec(v___y_939_);
lean_dec(v___y_935_);
lean_dec(v___y_931_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
v_tag_987_ = 1;
struct lean_results_1 _res = {v___y_943_, v_tag_987_};
return _res;
}
}
else
{
uint8_t v_tag_988_; 
lean_dec(v___y_935_);
lean_dec(v___y_931_);
lean_dec(v___y_927_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
v_tag_988_ = 1;
struct lean_results_1 _res = {v___y_939_, v_tag_988_};
return _res;
}
}
else
{
uint8_t v_tag_989_; 
lean_dec(v___y_931_);
lean_dec(v___y_927_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
v_tag_989_ = 1;
struct lean_results_1 _res = {v___y_935_, v_tag_989_};
return _res;
}
}
else
{
uint8_t v_tag_990_; 
lean_dec(v___y_927_);
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
v_tag_990_ = 1;
struct lean_results_1 _res = {v___y_931_, v_tag_990_};
return _res;
}
}
else
{
uint8_t v_tag_991_; 
lean_del_object(v___x_920_);
lean_dec(v_snd_918_);
lean_dec(v_fst_917_);
v_tag_991_ = 1;
struct lean_results_1 _res = {v___y_927_, v_tag_991_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___boxed(lean_object* v_a_993_, lean_object* v_as_994_, lean_object* v_sz_995_, lean_object* v_i_996_, lean_object* v_b_997_, lean_object* v___y_998_){
_start:
{
size_t v_sz_boxed_999_; size_t v_i_boxed_1000_; lean_object* v_res_1001_; 
v_sz_boxed_999_ = lean_unbox_usize(v_sz_995_);
lean_dec(v_sz_995_);
v_i_boxed_1000_ = lean_unbox_usize(v_i_996_);
lean_dec(v_i_996_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10(v_a_993_, v_as_994_, v_sz_boxed_999_, v_i_boxed_1000_, v_b_997_);
v_res_1001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1001_, 0, _res.v0);
}
lean_dec_ref(v_as_994_);
lean_dec_ref(v_a_993_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2_spec__2(size_t v_sz_1002_, size_t v_i_1003_, lean_object* v_bs_1004_){
_start:
{
uint8_t v___x_1005_; 
v___x_1005_ = lean_usize_dec_lt(v_i_1003_, v_sz_1002_);
if (v___x_1005_ == 0)
{
return v_bs_1004_;
}
else
{
lean_object* v_v_1006_; lean_object* v___x_1007_; lean_object* v_bs_x27_1008_; lean_object* v___x_1009_; size_t v___x_1010_; size_t v___x_1011_; lean_object* v___x_1012_; 
v_v_1006_ = lean_array_uget(v_bs_1004_, v_i_1003_);
v___x_1007_ = lean_unsigned_to_nat(0u);
v_bs_x27_1008_ = lean_array_uset(v_bs_1004_, v_i_1003_, v___x_1007_);
v___x_1009_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1009_, 0, v_v_1006_);
v___x_1010_ = ((size_t)1ULL);
v___x_1011_ = lean_usize_add(v_i_1003_, v___x_1010_);
v___x_1012_ = lean_array_uset(v_bs_x27_1008_, v_i_1003_, v___x_1009_);
v_i_1003_ = v___x_1011_;
v_bs_1004_ = v___x_1012_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2_spec__2___boxed(lean_object* v_sz_1014_, lean_object* v_i_1015_, lean_object* v_bs_1016_){
_start:
{
size_t v_sz_boxed_1017_; size_t v_i_boxed_1018_; lean_object* v_res_1019_; 
v_sz_boxed_1017_ = lean_unbox_usize(v_sz_1014_);
lean_dec(v_sz_1014_);
v_i_boxed_1018_ = lean_unbox_usize(v_i_1015_);
lean_dec(v_i_1015_);
v_res_1019_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2_spec__2(v_sz_boxed_1017_, v_i_boxed_1018_, v_bs_1016_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2(lean_object* v_a_1020_){
_start:
{
size_t v_sz_1021_; size_t v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v_sz_1021_ = lean_array_size(v_a_1020_);
v___x_1022_ = ((size_t)0ULL);
v___x_1023_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2_spec__2(v_sz_1021_, v___x_1022_, v_a_1020_);
v___x_1024_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4(size_t v_sz_1027_, size_t v_i_1028_, lean_object* v_bs_1029_){
_start:
{
uint8_t v___x_1031_; 
v___x_1031_ = lean_usize_dec_lt(v_i_1028_, v_sz_1027_);
if (v___x_1031_ == 0)
{
uint8_t v_tag_1032_; 
v_tag_1032_ = 0;
struct lean_results_1 _res = {v_bs_1029_, v_tag_1032_};
return _res;
}
else
{
lean_object* v_v_1033_; lean_object* v___x_1034_; lean_object* v_bs_x27_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v_v_1033_ = lean_array_uget(v_bs_1029_, v_i_1028_);
v___x_1034_ = lean_unsigned_to_nat(0u);
v_bs_x27_1035_ = lean_array_uset(v_bs_1029_, v_i_1028_, v___x_1034_);
v___x_1036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__0(v_v_1033_, v___x_1036_);
v___x_1037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1037_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1037_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___y_1042_; uint8_t v___y_1043_; 
v___x_1040_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__0(v_v_1033_, v___x_1040_);
v___x_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1041_, 0, _res.v0);
}
lean_dec(v_v_1033_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1041_);
v___y_1042_ = _res.v0;
v___y_1043_ = _res.v1;
}
if (v___y_1043_ == 0)
{
lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; size_t v___x_1049_; size_t v___x_1050_; lean_object* v___x_1051_; 
v___x_1044_ = lean_unsigned_to_nat(2u);
v___x_1045_ = lean_mk_empty_array_with_capacity(v___x_1044_);
v___x_1046_ = lean_array_push(v___x_1045_, v___y_1038_);
v___x_1047_ = lean_array_push(v___x_1046_, v___y_1042_);
v___x_1048_ = l_Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2(v___x_1047_);
v___x_1049_ = ((size_t)1ULL);
v___x_1050_ = lean_usize_add(v_i_1028_, v___x_1049_);
v___x_1051_ = lean_array_uset(v_bs_x27_1035_, v_i_1028_, v___x_1048_);
v_i_1028_ = v___x_1050_;
v_bs_1029_ = v___x_1051_;
goto _start;
}
else
{
uint8_t v_tag_1054_; 
lean_dec(v___y_1038_);
lean_dec_ref(v_bs_x27_1035_);
v_tag_1054_ = 1;
struct lean_results_1 _res = {v___y_1042_, v_tag_1054_};
return _res;
}
}
else
{
uint8_t v_tag_1055_; 
lean_dec_ref(v_bs_x27_1035_);
lean_dec(v_v_1033_);
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1055_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4___boxed(lean_object* v_sz_1056_, lean_object* v_i_1057_, lean_object* v_bs_1058_, lean_object* v___y_1059_){
_start:
{
size_t v_sz_boxed_1060_; size_t v_i_boxed_1061_; lean_object* v_res_1062_; 
v_sz_boxed_1060_ = lean_unbox_usize(v_sz_1056_);
lean_dec(v_sz_1056_);
v_i_boxed_1061_ = lean_unbox_usize(v_i_1057_);
lean_dec(v_i_1057_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4(v_sz_boxed_1060_, v_i_boxed_1061_, v_bs_1058_);
v_res_1062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1062_, 0, _res.v0);
}
return v_res_1062_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest(lean_object* v_profile_1069_){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___y_1073_; uint8_t v___y_1074_; 
v___x_1071_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(v_profile_1069_, v___x_1071_);
v___x_1072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1072_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1072_);
v___y_1073_ = _res.v0;
v___y_1074_ = _res.v1;
}
if (v___y_1074_ == 0)
{
size_t v_sz_1075_; size_t v___x_1076_; lean_object* v___y_1077_; uint8_t v___y_1078_; 
v_sz_1075_ = lean_array_size(v___y_1073_);
v___x_1076_ = ((size_t)0ULL);
lean_inc(v___y_1073_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__4(v_sz_1075_, v___x_1076_, v___y_1073_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
if (v___y_1078_ == 0)
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___y_1081_; uint8_t v___y_1082_; 
v___x_1079_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(v_profile_1069_, v___x_1079_);
v___x_1080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1080_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1080_);
v___y_1081_ = _res.v0;
v___y_1082_ = _res.v1;
}
if (v___y_1082_ == 0)
{
lean_object* v___x_1083_; size_t v_sz_1084_; lean_object* v___y_1085_; uint8_t v___y_1086_; 
v___x_1083_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__2));
v_sz_1084_ = lean_array_size(v___y_1081_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10(v___y_1073_, v___y_1081_, v_sz_1084_, v___x_1076_, v___x_1083_);
v___y_1085_ = _res.v0;
v___y_1086_ = _res.v1;
}
lean_dec(v___y_1081_);
lean_dec(v___y_1073_);
if (v___y_1086_ == 0)
{
lean_object* v_fst_1087_; lean_object* v_snd_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1106_; 
v_fst_1087_ = lean_ctor_get(v___y_1085_, 0);
v_snd_1088_ = lean_ctor_get(v___y_1085_, 1);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___y_1085_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1090_ = v___y_1085_;
v_isShared_1091_ = v_isSharedCheck_1106_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_snd_1088_);
lean_inc(v_fst_1087_);
lean_dec(v___y_1085_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1106_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1095_; 
v___x_1092_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__3));
v___x_1093_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1093_, 0, v___y_1077_);
if (v_isShared_1091_ == 0)
{
lean_ctor_set(v___x_1090_, 1, v___x_1093_);
lean_ctor_set(v___x_1090_, 0, v___x_1092_);
v___x_1095_ = v___x_1090_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v___x_1092_);
lean_ctor_set(v_reuseFailAlloc_1105_, 1, v___x_1093_);
v___x_1095_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; uint8_t v_tag_1104_; 
v___x_1096_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__4));
v___x_1097_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1097_, 0, v_fst_1087_);
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1096_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
v___x_1099_ = lean_box(0);
v___x_1100_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1098_);
lean_ctor_set(v___x_1100_, 1, v___x_1099_);
v___x_1101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1095_);
lean_ctor_set(v___x_1101_, 1, v___x_1100_);
v___x_1102_ = l_Lean_Json_mkObj(v___x_1101_);
lean_dec_ref_known(v___x_1101_, 2);
v___x_1103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1102_);
lean_ctor_set(v___x_1103_, 1, v_snd_1088_);
v_tag_1104_ = 0;
struct lean_results_1 _res = {v___x_1103_, v_tag_1104_};
return _res;
}
}
}
else
{
uint8_t v_tag_1107_; 
lean_dec(v___y_1077_);
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___y_1085_, v_tag_1107_};
return _res;
}
}
else
{
uint8_t v_tag_1108_; 
lean_dec(v___y_1077_);
lean_dec(v___y_1073_);
v_tag_1108_ = 1;
struct lean_results_1 _res = {v___y_1081_, v_tag_1108_};
return _res;
}
}
else
{
uint8_t v_tag_1109_; 
lean_dec(v___y_1073_);
v_tag_1109_ = 1;
struct lean_results_1 _res = {v___y_1077_, v_tag_1109_};
return _res;
}
}
else
{
uint8_t v_tag_1110_; 
v_tag_1110_ = 1;
struct lean_results_1 _res = {v___y_1073_, v_tag_1110_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___boxed(lean_object* v_profile_1111_, lean_object* v_a_1112_){
_start:
{
lean_object* v_res_1113_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest(v_profile_1111_);
v_res_1113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1113_, 0, _res.v0);
}
lean_dec(v_profile_1111_);
return v_res_1113_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6(lean_object* v_00_u03b2_1114_, lean_object* v_m_1115_, lean_object* v_a_1116_){
_start:
{
uint8_t v___x_1117_; 
v___x_1117_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___redArg(v_m_1115_, v_a_1116_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6___boxed(lean_object* v_00_u03b2_1118_, lean_object* v_m_1119_, lean_object* v_a_1120_){
_start:
{
uint8_t v_res_1121_; lean_object* v_r_1122_; 
v_res_1121_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6(v_00_u03b2_1118_, v_m_1119_, v_a_1120_);
lean_dec(v_a_1120_);
lean_dec_ref(v_m_1119_);
v_r_1122_ = lean_box(v_res_1121_);
return v_r_1122_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7(lean_object* v_00_u03b2_1123_, lean_object* v_m_1124_, lean_object* v_a_1125_, lean_object* v_b_1126_){
_start:
{
lean_object* v___x_1127_; 
v___x_1127_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7___redArg(v_m_1124_, v_a_1125_, v_b_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9(lean_object* v_00_u03b2_1128_, lean_object* v_a_1129_, lean_object* v_x_1130_){
_start:
{
uint8_t v___x_1131_; 
v___x_1131_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___redArg(v_a_1129_, v_x_1130_);
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9___boxed(lean_object* v_00_u03b2_1132_, lean_object* v_a_1133_, lean_object* v_x_1134_){
_start:
{
uint8_t v_res_1135_; lean_object* v_r_1136_; 
v_res_1135_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__6_spec__9(v_00_u03b2_1132_, v_a_1133_, v_x_1134_);
lean_dec(v_x_1134_);
lean_dec(v_a_1133_);
v_r_1136_ = lean_box(v_res_1135_);
return v_r_1136_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11(lean_object* v_00_u03b2_1137_, lean_object* v_data_1138_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11___redArg(v_data_1138_);
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14(lean_object* v_00_u03b2_1140_, lean_object* v_i_1141_, lean_object* v_source_1142_, lean_object* v_target_1143_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14___redArg(v_i_1141_, v_source_1142_, v_target_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14_spec__18(lean_object* v_00_u03b2_1145_, lean_object* v_x_1146_, lean_object* v_x_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__7_spec__11_spec__14_spec__18___redArg(v_x_1146_, v_x_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0_spec__1(size_t v_sz_1149_, size_t v_i_1150_, lean_object* v_bs_1151_){
_start:
{
uint8_t v___x_1152_; 
v___x_1152_ = lean_usize_dec_lt(v_i_1150_, v_sz_1149_);
if (v___x_1152_ == 0)
{
uint8_t v_tag_1153_; 
v_tag_1153_ = 1;
struct lean_results_1 _res = {v_bs_1151_, v_tag_1153_};
return _res;
}
else
{
lean_object* v_v_1154_; lean_object* v___y_1155_; uint8_t v___y_1156_; 
v_v_1154_ = lean_array_uget_borrowed(v_bs_1151_, v_i_1150_);
lean_inc(v_v_1154_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4(v_v_1154_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
uint8_t v_tag_1157_; 
lean_dec_ref(v_bs_1151_);
v_tag_1157_ = 0;
struct lean_results_1 _res = {v___y_1155_, v_tag_1157_};
return _res;
}
else
{
lean_object* v___x_1158_; lean_object* v_bs_x27_1159_; size_t v___x_1160_; size_t v___x_1161_; lean_object* v___x_1162_; 
v___x_1158_ = lean_unsigned_to_nat(0u);
v_bs_x27_1159_ = lean_array_uset(v_bs_1151_, v_i_1150_, v___x_1158_);
v___x_1160_ = ((size_t)1ULL);
v___x_1161_ = lean_usize_add(v_i_1150_, v___x_1160_);
v___x_1162_ = lean_array_uset(v_bs_x27_1159_, v_i_1150_, v___y_1155_);
v_i_1150_ = v___x_1161_;
v_bs_1151_ = v___x_1162_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1165_, lean_object* v_i_1166_, lean_object* v_bs_1167_){
_start:
{
size_t v_sz_boxed_1168_; size_t v_i_boxed_1169_; lean_object* v_res_1170_; 
v_sz_boxed_1168_ = lean_unbox_usize(v_sz_1165_);
lean_dec(v_sz_1165_);
v_i_boxed_1169_ = lean_unbox_usize(v_i_1166_);
lean_dec(v_i_1166_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0_spec__1(v_sz_boxed_1168_, v_i_boxed_1169_, v_bs_1167_);
v_res_1170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1170_, 0, _res.v0);
}
return v_res_1170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0(lean_object* v_x_1171_){
_start:
{
if (lean_obj_tag(v_x_1171_) == 4)
{
lean_object* v_elems_1172_; size_t v_sz_1173_; size_t v___x_1174_; 
v_elems_1172_ = lean_ctor_get(v_x_1171_, 0);
lean_inc_ref(v_elems_1172_);
lean_dec_ref_known(v_x_1171_, 1);
v_sz_1173_ = lean_array_size(v_elems_1172_);
v___x_1174_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0_spec__1(v_sz_1173_, v___x_1174_, v_elems_1172_);
}
else
{
lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; uint8_t v_tag_1183_; 
v___x_1177_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___closed__0));
v___x_1178_ = lean_unsigned_to_nat(80u);
v___x_1179_ = l_Lean_Json_pretty(v_x_1171_, v___x_1178_);
v___x_1180_ = lean_string_append(v___x_1177_, v___x_1179_);
lean_dec_ref(v___x_1179_);
v___x_1181_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6));
v___x_1182_ = lean_string_append(v___x_1180_, v___x_1181_);
v_tag_1183_ = 0;
struct lean_results_1 _res = {v___x_1182_, v_tag_1183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0___boxed(lean_object* v_x_1184_){
_start:
{
lean_object* v_res_1185_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0(v_x_1184_);
v_res_1185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1185_, 0, _res.v0);
}
return v_res_1185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0(lean_object* v_j_1186_, lean_object* v_k_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_Json_getObjValD(v_j_1186_, v_k_1187_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0_spec__0(v___x_1188_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0___boxed(lean_object* v_j_1191_, lean_object* v_k_1192_){
_start:
{
lean_object* v_res_1193_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0(v_j_1191_, v_k_1192_);
v_res_1193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1193_, 0, _res.v0);
}
lean_dec_ref(v_k_1192_);
lean_dec(v_j_1191_);
return v_res_1193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2_spec__4(size_t v_sz_1194_, size_t v_i_1195_, lean_object* v_bs_1196_){
_start:
{
uint8_t v___x_1197_; 
v___x_1197_ = lean_usize_dec_lt(v_i_1195_, v_sz_1194_);
if (v___x_1197_ == 0)
{
uint8_t v_tag_1198_; 
v_tag_1198_ = 1;
struct lean_results_1 _res = {v_bs_1196_, v_tag_1198_};
return _res;
}
else
{
lean_object* v_v_1199_; lean_object* v___y_1200_; uint8_t v___y_1201_; 
v_v_1199_ = lean_array_uget_borrowed(v_bs_1196_, v_i_1195_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_v_1199_);
v___y_1200_ = _res.v0;
v___y_1201_ = _res.v1;
}
if (v___y_1201_ == 0)
{
uint8_t v_tag_1202_; 
lean_dec_ref(v_bs_1196_);
v_tag_1202_ = 0;
struct lean_results_1 _res = {v___y_1200_, v_tag_1202_};
return _res;
}
else
{
lean_object* v___x_1203_; lean_object* v_bs_x27_1204_; size_t v___x_1205_; size_t v___x_1206_; lean_object* v___x_1207_; 
v___x_1203_ = lean_unsigned_to_nat(0u);
v_bs_x27_1204_ = lean_array_uset(v_bs_1196_, v_i_1195_, v___x_1203_);
v___x_1205_ = ((size_t)1ULL);
v___x_1206_ = lean_usize_add(v_i_1195_, v___x_1205_);
v___x_1207_ = lean_array_uset(v_bs_x27_1204_, v_i_1195_, v___y_1200_);
v_i_1195_ = v___x_1206_;
v_bs_1196_ = v___x_1207_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_1210_, lean_object* v_i_1211_, lean_object* v_bs_1212_){
_start:
{
size_t v_sz_boxed_1213_; size_t v_i_boxed_1214_; lean_object* v_res_1215_; 
v_sz_boxed_1213_ = lean_unbox_usize(v_sz_1210_);
lean_dec(v_sz_1210_);
v_i_boxed_1214_ = lean_unbox_usize(v_i_1211_);
lean_dec(v_i_1211_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2_spec__4(v_sz_boxed_1213_, v_i_boxed_1214_, v_bs_1212_);
v_res_1215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1215_, 0, _res.v0);
}
return v_res_1215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2(lean_object* v_x_1216_){
_start:
{
if (lean_obj_tag(v_x_1216_) == 4)
{
lean_object* v_elems_1217_; size_t v_sz_1218_; size_t v___x_1219_; 
v_elems_1217_ = lean_ctor_get(v_x_1216_, 0);
lean_inc_ref(v_elems_1217_);
lean_dec_ref_known(v_x_1216_, 1);
v_sz_1218_ = lean_array_size(v_elems_1217_);
v___x_1219_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2_spec__4(v_sz_1218_, v___x_1219_, v_elems_1217_);
}
else
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; uint8_t v_tag_1228_; 
v___x_1222_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3_spec__4___closed__0));
v___x_1223_ = lean_unsigned_to_nat(80u);
v___x_1224_ = l_Lean_Json_pretty(v_x_1216_, v___x_1223_);
v___x_1225_ = lean_string_append(v___x_1222_, v___x_1224_);
lean_dec_ref(v___x_1224_);
v___x_1226_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__6));
v___x_1227_ = lean_string_append(v___x_1225_, v___x_1226_);
v_tag_1228_ = 0;
struct lean_results_1 _res = {v___x_1227_, v_tag_1228_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2___boxed(lean_object* v_x_1229_){
_start:
{
lean_object* v_res_1230_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2(v_x_1229_);
v_res_1230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1230_, 0, _res.v0);
}
return v_res_1230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1(lean_object* v_j_1231_, lean_object* v_k_1232_){
_start:
{
lean_object* v___x_1233_; 
v___x_1233_ = l_Lean_Json_getObjValD(v_j_1231_, v_k_1232_);
return l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1_spec__2(v___x_1233_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1___boxed(lean_object* v_j_1236_, lean_object* v_k_1237_){
_start:
{
lean_object* v_res_1238_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1(v_j_1236_, v_k_1237_);
v_res_1238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1238_, 0, _res.v0);
}
lean_dec_ref(v_k_1237_);
lean_dec(v_j_1236_);
return v_res_1238_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2(lean_object* v_as_1240_, size_t v_sz_1241_, size_t v_i_1242_, lean_object* v_b_1243_){
_start:
{
lean_object* v_a_1246_; uint8_t v___x_1251_; 
v___x_1251_ = lean_usize_dec_lt(v_i_1242_, v_sz_1241_);
if (v___x_1251_ == 0)
{
uint8_t v_tag_1252_; 
v_tag_1252_ = 0;
struct lean_results_1 _res = {v_b_1243_, v_tag_1252_};
return _res;
}
else
{
lean_object* v_snd_1253_; lean_object* v_snd_1254_; lean_object* v_fst_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1316_; 
v_snd_1253_ = lean_ctor_get(v_b_1243_, 1);
lean_inc(v_snd_1253_);
v_snd_1254_ = lean_ctor_get(v_snd_1253_, 1);
lean_inc(v_snd_1254_);
v_fst_1255_ = lean_ctor_get(v_b_1243_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_b_1243_);
if (v_isSharedCheck_1316_ == 0)
{
lean_object* v_unused_1317_; 
v_unused_1317_ = lean_ctor_get(v_b_1243_, 1);
lean_dec(v_unused_1317_);
v___x_1257_ = v_b_1243_;
v_isShared_1258_ = v_isSharedCheck_1316_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_fst_1255_);
lean_dec(v_b_1243_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1316_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v_fst_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1314_; 
v_fst_1259_ = lean_ctor_get(v_snd_1253_, 0);
v_isSharedCheck_1314_ = !lean_is_exclusive(v_snd_1253_);
if (v_isSharedCheck_1314_ == 0)
{
lean_object* v_unused_1315_; 
v_unused_1315_ = lean_ctor_get(v_snd_1253_, 1);
lean_dec(v_unused_1315_);
v___x_1261_ = v_snd_1253_;
v_isShared_1262_ = v_isSharedCheck_1314_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_fst_1259_);
lean_dec(v_snd_1253_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1314_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v_array_1263_; lean_object* v_start_1264_; lean_object* v_stop_1265_; uint8_t v___x_1266_; 
v_array_1263_ = lean_ctor_get(v_snd_1254_, 0);
v_start_1264_ = lean_ctor_get(v_snd_1254_, 1);
v_stop_1265_ = lean_ctor_get(v_snd_1254_, 2);
v___x_1266_ = lean_nat_dec_lt(v_start_1264_, v_stop_1265_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1268_; 
if (v_isShared_1262_ == 0)
{
v___x_1268_ = v___x_1261_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_fst_1259_);
lean_ctor_set(v_reuseFailAlloc_1273_, 1, v_snd_1254_);
v___x_1268_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
lean_object* v___x_1270_; 
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 1, v___x_1268_);
v___x_1270_ = v___x_1257_;
goto v_reusejp_1269_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v_fst_1255_);
lean_ctor_set(v_reuseFailAlloc_1272_, 1, v___x_1268_);
v___x_1270_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1269_;
}
v_reusejp_1269_:
{
uint8_t v_tag_1271_; 
v_tag_1271_ = 0;
struct lean_results_1 _res = {v___x_1270_, v_tag_1271_};
return _res;
}
}
}
else
{
lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1310_; 
lean_inc(v_stop_1265_);
lean_inc(v_start_1264_);
lean_inc_ref(v_array_1263_);
v_isSharedCheck_1310_ = !lean_is_exclusive(v_snd_1254_);
if (v_isSharedCheck_1310_ == 0)
{
lean_object* v_unused_1311_; lean_object* v_unused_1312_; lean_object* v_unused_1313_; 
v_unused_1311_ = lean_ctor_get(v_snd_1254_, 2);
lean_dec(v_unused_1311_);
v_unused_1312_ = lean_ctor_get(v_snd_1254_, 1);
lean_dec(v_unused_1312_);
v_unused_1313_ = lean_ctor_get(v_snd_1254_, 0);
lean_dec(v_unused_1313_);
v___x_1275_ = v_snd_1254_;
v_isShared_1276_ = v_isSharedCheck_1310_;
goto v_resetjp_1274_;
}
else
{
lean_dec(v_snd_1254_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1310_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
lean_object* v_a_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1282_; 
v_a_1277_ = lean_array_uget_borrowed(v_as_1240_, v_i_1242_);
v___x_1278_ = lean_array_fget(v_array_1263_, v_start_1264_);
v___x_1279_ = lean_unsigned_to_nat(1u);
v___x_1280_ = lean_nat_add(v_start_1264_, v___x_1279_);
lean_dec(v_start_1264_);
if (v_isShared_1276_ == 0)
{
lean_ctor_set(v___x_1275_, 1, v___x_1280_);
v___x_1282_ = v___x_1275_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1309_, 0, v_array_1263_);
lean_ctor_set(v_reuseFailAlloc_1309_, 1, v___x_1280_);
lean_ctor_set(v_reuseFailAlloc_1309_, 2, v_stop_1265_);
v___x_1282_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
lean_object* v___y_1284_; lean_object* v_a_1295_; lean_object* v___y_1302_; uint8_t v___y_1303_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1278_);
v___y_1302_ = _res.v0;
v___y_1303_ = _res.v1;
}
if (v___y_1303_ == 0)
{
lean_object* v___x_1304_; lean_object* v___y_1305_; uint8_t v___y_1306_; 
lean_dec(v___y_1302_);
v___x_1304_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__0(v___x_1278_, v___x_1304_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
lean_dec(v___x_1278_);
if (v___y_1306_ == 0)
{
lean_object* v___x_1307_; lean_object* v___x_1308_; 
lean_dec(v___y_1305_);
lean_del_object(v___x_1261_);
lean_del_object(v___x_1257_);
v___x_1307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1307_, 0, v_fst_1259_);
lean_ctor_set(v___x_1307_, 1, v___x_1282_);
v___x_1308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1308_, 0, v_fst_1255_);
lean_ctor_set(v___x_1308_, 1, v___x_1307_);
v_a_1246_ = v___x_1308_;
goto v___jp_1245_;
}
else
{
v_a_1295_ = v___y_1305_;
goto v___jp_1294_;
}
}
else
{
lean_dec(v___x_1278_);
v_a_1295_ = v___y_1302_;
goto v___jp_1294_;
}
v___jp_1283_:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1289_; 
v___x_1285_ = lean_array_get_size(v_fst_1259_);
v___x_1286_ = lean_array_fset(v_fst_1255_, v_a_1277_, v___x_1285_);
v___x_1287_ = lean_array_push(v_fst_1259_, v___y_1284_);
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 1, v___x_1282_);
lean_ctor_set(v___x_1261_, 0, v___x_1287_);
v___x_1289_ = v___x_1261_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1293_, 1, v___x_1282_);
v___x_1289_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
lean_object* v___x_1291_; 
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 1, v___x_1289_);
lean_ctor_set(v___x_1257_, 0, v___x_1286_);
v___x_1291_ = v___x_1257_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v___x_1286_);
lean_ctor_set(v_reuseFailAlloc_1292_, 1, v___x_1289_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
v_a_1246_ = v___x_1291_;
goto v___jp_1245_;
}
}
}
v___jp_1294_:
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = lean_array_get_size(v_fst_1255_);
v___x_1297_ = lean_nat_dec_lt(v_a_1277_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_object* v___x_1298_; lean_object* v___x_1299_; 
lean_dec_ref(v_a_1295_);
lean_del_object(v___x_1261_);
lean_del_object(v___x_1257_);
v___x_1298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1298_, 0, v_fst_1259_);
lean_ctor_set(v___x_1298_, 1, v___x_1282_);
v___x_1299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1299_, 0, v_fst_1255_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v_a_1246_ = v___x_1299_;
goto v___jp_1245_;
}
else
{
lean_object* v___x_1300_; 
lean_inc_ref(v_a_1295_);
v___x_1300_ = l_Lean_Name_Demangle_demangleSymbol(v_a_1295_);
if (!lean_is_scalar(v___x_1300_))
{
lean_object* v_val_1301_; 
lean_dec_ref(v_a_1295_);
v_val_1301_ = lean_ctor_get(v___x_1300_, 0);
lean_inc(v_val_1301_);
lean_dec_ref_known(v___x_1300_, 1);
v___y_1284_ = v_val_1301_;
goto v___jp_1283_;
}
else
{
v___y_1284_ = v_a_1295_;
goto v___jp_1283_;
}
}
}
}
}
}
}
}
}
v___jp_1245_:
{
size_t v___x_1247_; size_t v___x_1248_; 
v___x_1247_ = ((size_t)1ULL);
v___x_1248_ = lean_usize_add(v_i_1242_, v___x_1247_);
v_i_1242_ = v___x_1248_;
v_b_1243_ = v_a_1246_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2___boxed(lean_object* v_as_1318_, lean_object* v_sz_1319_, lean_object* v_i_1320_, lean_object* v_b_1321_, lean_object* v___y_1322_){
_start:
{
size_t v_sz_boxed_1323_; size_t v_i_boxed_1324_; lean_object* v_res_1325_; 
v_sz_boxed_1323_ = lean_unbox_usize(v_sz_1319_);
lean_dec(v_sz_1319_);
v_i_boxed_1324_ = lean_unbox_usize(v_i_1320_);
lean_dec(v_i_1320_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2(v_as_1318_, v_sz_boxed_1323_, v_i_boxed_1324_, v_b_1321_);
v_res_1325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1325_, 0, _res.v0);
}
lean_dec_ref(v_as_1318_);
return v_res_1325_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_1326_; 
v___x_1326_ = l_Array_instInhabited___redArg();
return v___x_1326_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1328_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__1));
v___x_1329_ = lean_mk_io_user_error(v___x_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg(lean_object* v_a_1332_, lean_object* v_funcMaps_1333_, size_t v_sz_1334_, size_t v_i_1335_, lean_object* v_bs_1336_){
_start:
{
uint8_t v___x_1338_; 
v___x_1338_ = lean_usize_dec_lt(v_i_1335_, v_sz_1334_);
if (v___x_1338_ == 0)
{
uint8_t v_tag_1339_; 
v_tag_1339_ = 0;
struct lean_results_1 _res = {v_bs_1336_, v_tag_1339_};
return _res;
}
else
{
lean_object* v___x_1340_; lean_object* v_v_1341_; lean_object* v___x_1342_; lean_object* v_bs_x27_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; uint8_t v___x_1349_; 
v___x_1340_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__0);
v_v_1341_ = lean_array_uget(v_bs_1336_, v_i_1335_);
v___x_1342_ = lean_unsigned_to_nat(0u);
v_bs_x27_1343_ = lean_array_uset(v_bs_1336_, v_i_1335_, v___x_1342_);
v___x_1344_ = lean_usize_to_nat(v_i_1335_);
v___x_1345_ = lean_array_get_borrowed(v___x_1340_, v_a_1332_, v___x_1344_);
v___x_1346_ = lean_array_get_borrowed(v___x_1340_, v_funcMaps_1333_, v___x_1344_);
lean_dec(v___x_1344_);
v___x_1347_ = lean_array_get_size(v___x_1345_);
v___x_1348_ = lean_array_get_size(v___x_1346_);
v___x_1349_ = lean_nat_dec_eq(v___x_1347_, v___x_1348_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; uint8_t v_tag_1351_; 
lean_dec_ref(v_bs_x27_1343_);
lean_dec(v_v_1341_);
v___x_1350_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__2);
v_tag_1351_ = 1;
struct lean_results_1 _res = {v___x_1350_, v_tag_1351_};
return _res;
}
else
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___y_1354_; uint8_t v___y_1355_; 
v___x_1352_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__10___closed__2));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_v_1341_, v___x_1352_);
v___x_1353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1353_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1353_);
v___y_1354_ = _res.v0;
v___y_1355_ = _res.v1;
}
if (v___y_1355_ == 0)
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___y_1358_; uint8_t v___y_1359_; 
v___x_1356_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__3));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__5(v___y_1354_, v___x_1356_);
v___x_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1357_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1357_);
v___y_1358_ = _res.v0;
v___y_1359_ = _res.v1;
}
if (v___y_1359_ == 0)
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___y_1362_; uint8_t v___y_1363_; 
v___x_1360_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__1(v_v_1341_, v___x_1360_);
v___x_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1361_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1361_);
v___y_1362_ = _res.v0;
v___y_1363_ = _res.v1;
}
if (v___y_1363_ == 0)
{
lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; size_t v_sz_1367_; size_t v___x_1368_; lean_object* v___y_1369_; uint8_t v___y_1370_; 
lean_inc(v___x_1345_);
v___x_1364_ = l_Array_toSubarray___redArg(v___x_1345_, v___x_1342_, v___x_1347_);
v___x_1365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1365_, 0, v___y_1362_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
v___x_1366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1366_, 0, v___y_1358_);
lean_ctor_set(v___x_1366_, 1, v___x_1365_);
v_sz_1367_ = lean_array_size(v___x_1346_);
v___x_1368_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__2(v___x_1346_, v_sz_1367_, v___x_1368_, v___x_1366_);
v___y_1369_ = _res.v0;
v___y_1370_ = _res.v1;
}
if (v___y_1370_ == 0)
{
lean_object* v_snd_1371_; lean_object* v_fst_1372_; lean_object* v_fst_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; size_t v___x_1379_; size_t v___x_1380_; lean_object* v___x_1381_; 
v_snd_1371_ = lean_ctor_get(v___y_1369_, 1);
lean_inc(v_snd_1371_);
v_fst_1372_ = lean_ctor_get(v___y_1369_, 0);
lean_inc(v_fst_1372_);
lean_dec(v___y_1369_);
v_fst_1373_ = lean_ctor_get(v_snd_1371_, 0);
lean_inc(v_fst_1373_);
lean_dec(v_snd_1371_);
v___x_1374_ = l_Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__8(v_fst_1372_);
v___x_1375_ = l_Lean_Json_setObjVal_x21(v___y_1354_, v___x_1356_, v___x_1374_);
v___x_1376_ = l_Lean_Json_setObjVal_x21(v_v_1341_, v___x_1352_, v___x_1375_);
v___x_1377_ = l_Lean_Array_toJson___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__2(v_fst_1373_);
v___x_1378_ = l_Lean_Json_setObjVal_x21(v___x_1376_, v___x_1360_, v___x_1377_);
v___x_1379_ = ((size_t)1ULL);
v___x_1380_ = lean_usize_add(v_i_1335_, v___x_1379_);
v___x_1381_ = lean_array_uset(v_bs_x27_1343_, v_i_1335_, v___x_1378_);
v_i_1335_ = v___x_1380_;
v_bs_1336_ = v___x_1381_;
goto _start;
}
else
{
uint8_t v_tag_1384_; 
lean_dec(v___y_1354_);
lean_dec_ref(v_bs_x27_1343_);
lean_dec(v_v_1341_);
v_tag_1384_ = 1;
struct lean_results_1 _res = {v___y_1369_, v_tag_1384_};
return _res;
}
}
else
{
uint8_t v_tag_1385_; 
lean_dec(v___y_1358_);
lean_dec(v___y_1354_);
lean_dec_ref(v_bs_x27_1343_);
lean_dec(v_v_1341_);
v_tag_1385_ = 1;
struct lean_results_1 _res = {v___y_1362_, v_tag_1385_};
return _res;
}
}
else
{
uint8_t v_tag_1386_; 
lean_dec(v___y_1354_);
lean_dec_ref(v_bs_x27_1343_);
lean_dec(v_v_1341_);
v_tag_1386_ = 1;
struct lean_results_1 _res = {v___y_1358_, v_tag_1386_};
return _res;
}
}
else
{
uint8_t v_tag_1387_; 
lean_dec_ref(v_bs_x27_1343_);
lean_dec(v_v_1341_);
v_tag_1387_ = 1;
struct lean_results_1 _res = {v___y_1354_, v_tag_1387_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg___boxed(lean_object* v_a_1388_, lean_object* v_funcMaps_1389_, lean_object* v_sz_1390_, lean_object* v_i_1391_, lean_object* v_bs_1392_, lean_object* v___y_1393_){
_start:
{
size_t v_sz_boxed_1394_; size_t v_i_boxed_1395_; lean_object* v_res_1396_; 
v_sz_boxed_1394_ = lean_unbox_usize(v_sz_1390_);
lean_dec(v_sz_1390_);
v_i_boxed_1395_ = lean_unbox_usize(v_i_1391_);
lean_dec(v_i_1391_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg(v_a_1388_, v_funcMaps_1389_, v_sz_boxed_1394_, v_i_boxed_1395_, v_bs_1392_);
v_res_1396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1396_, 0, _res.v0);
}
lean_dec_ref(v_funcMaps_1389_);
lean_dec_ref(v_a_1388_);
return v_res_1396_;
}
}
static lean_object* _init_l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__2(void){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1399_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__1));
v___x_1400_ = lean_mk_io_user_error(v___x_1399_);
return v___x_1400_;
}
}
static lean_object* _init_l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__4(void){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__3));
v___x_1403_ = lean_mk_io_user_error(v___x_1402_);
return v___x_1403_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols(lean_object* v_profile_1406_, lean_object* v_response_1407_, lean_object* v_funcMaps_1408_){
_start:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___y_1412_; uint8_t v___y_1413_; 
v___x_1410_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(v_response_1407_, v___x_1410_);
v___x_1411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1411_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1411_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
if (v___y_1413_ == 0)
{
lean_object* v___x_1414_; lean_object* v___x_1415_; uint8_t v___x_1416_; 
v___x_1414_ = lean_unsigned_to_nat(0u);
v___x_1415_ = lean_array_get_size(v___y_1412_);
v___x_1416_ = lean_nat_dec_lt(v___x_1414_, v___x_1415_);
if (v___x_1416_ == 0)
{
lean_object* v___x_1417_; uint8_t v_tag_1418_; 
lean_dec(v___y_1412_);
lean_dec(v_profile_1406_);
v___x_1417_ = lean_obj_once(&l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__2, &l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__2_once, _init_l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__2);
v_tag_1418_ = 1;
struct lean_results_1 _res = {v___x_1417_, v_tag_1418_};
return _res;
}
else
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___y_1422_; uint8_t v___y_1423_; 
v___x_1419_ = lean_array_fget(v___y_1412_, v___x_1414_);
lean_dec(v___y_1412_);
v___x_1420_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__0(v___x_1419_, v___x_1420_);
v___x_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1421_, 0, _res.v0);
}
lean_dec(v___x_1419_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1421_);
v___y_1422_ = _res.v0;
v___y_1423_ = _res.v1;
}
if (v___y_1423_ == 0)
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___y_1426_; uint8_t v___y_1427_; 
v___x_1424_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__3(v_profile_1406_, v___x_1424_);
v___x_1425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1425_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1425_);
v___y_1426_ = _res.v0;
v___y_1427_ = _res.v1;
}
if (v___y_1427_ == 0)
{
lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v___x_1431_ = lean_array_get_size(v___y_1422_);
v___x_1432_ = lean_array_get_size(v___y_1426_);
v___x_1433_ = lean_nat_dec_eq(v___x_1431_, v___x_1432_);
if (v___x_1433_ == 0)
{
lean_dec(v___y_1426_);
lean_dec(v___y_1422_);
lean_dec(v_profile_1406_);
goto v___jp_1428_;
}
else
{
lean_object* v___x_1434_; uint8_t v___x_1435_; 
v___x_1434_ = lean_array_get_size(v_funcMaps_1408_);
v___x_1435_ = lean_nat_dec_eq(v___x_1434_, v___x_1432_);
if (v___x_1435_ == 0)
{
lean_dec(v___y_1426_);
lean_dec(v___y_1422_);
lean_dec(v_profile_1406_);
goto v___jp_1428_;
}
else
{
size_t v_sz_1436_; size_t v___x_1437_; lean_object* v___y_1438_; uint8_t v___y_1439_; 
v_sz_1436_ = lean_array_size(v___y_1426_);
v___x_1437_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg(v___y_1422_, v_funcMaps_1408_, v_sz_1436_, v___x_1437_, v___y_1426_);
v___y_1438_ = _res.v0;
v___y_1439_ = _res.v1;
}
lean_dec(v___y_1422_);
if (v___y_1439_ == 0)
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___y_1442_; uint8_t v___y_1443_; 
v___x_1440_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjVal_x3f(v_profile_1406_, v___x_1440_);
v___x_1441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1441_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1441_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; uint8_t v_tag_1450_; 
v___x_1444_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1444_, 0, v___y_1438_);
v___x_1445_ = l_Lean_Json_setObjVal_x21(v_profile_1406_, v___x_1424_, v___x_1444_);
v___x_1446_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__6));
v___x_1447_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1447_, 0, v___x_1435_);
v___x_1448_ = l_Lean_Json_setObjVal_x21(v___y_1442_, v___x_1446_, v___x_1447_);
v___x_1449_ = l_Lean_Json_setObjVal_x21(v___x_1445_, v___x_1440_, v___x_1448_);
v_tag_1450_ = 0;
struct lean_results_1 _res = {v___x_1449_, v_tag_1450_};
return _res;
}
else
{
lean_dec(v___y_1438_);
lean_dec(v_profile_1406_);
struct lean_results_1 _res = {v___y_1442_, v___y_1443_};
return _res;
}
}
else
{
uint8_t v_tag_1451_; 
lean_dec(v_profile_1406_);
v_tag_1451_ = 1;
struct lean_results_1 _res = {v___y_1438_, v_tag_1451_};
return _res;
}
}
}
v___jp_1428_:
{
lean_object* v___x_1429_; uint8_t v_tag_1430_; 
v___x_1429_ = lean_obj_once(&l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__4, &l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__4_once, _init_l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___closed__4);
v_tag_1430_ = 1;
struct lean_results_1 _res = {v___x_1429_, v_tag_1430_};
return _res;
}
}
else
{
uint8_t v_tag_1452_; 
lean_dec(v___y_1422_);
lean_dec(v_profile_1406_);
v_tag_1452_ = 1;
struct lean_results_1 _res = {v___y_1426_, v_tag_1452_};
return _res;
}
}
else
{
uint8_t v_tag_1453_; 
lean_dec(v_profile_1406_);
v_tag_1453_ = 1;
struct lean_results_1 _res = {v___y_1422_, v_tag_1453_};
return _res;
}
}
}
else
{
uint8_t v_tag_1454_; 
lean_dec(v_profile_1406_);
v_tag_1454_ = 1;
struct lean_results_1 _res = {v___y_1412_, v_tag_1454_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols___boxed(lean_object* v_profile_1455_, lean_object* v_response_1456_, lean_object* v_funcMaps_1457_, lean_object* v_a_1458_){
_start:
{
lean_object* v_res_1459_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols(v_profile_1455_, v_response_1456_, v_funcMaps_1457_);
v_res_1459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1459_, 0, _res.v0);
}
lean_dec_ref(v_funcMaps_1457_);
lean_dec(v_response_1456_);
return v_res_1459_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3(lean_object* v_a_1460_, lean_object* v_funcMaps_1461_, lean_object* v_as_1462_, size_t v_sz_1463_, size_t v_i_1464_, lean_object* v_bs_1465_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___redArg(v_a_1460_, v_funcMaps_1461_, v_sz_1463_, v_i_1464_, v_bs_1465_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3___boxed(lean_object* v_a_1469_, lean_object* v_funcMaps_1470_, lean_object* v_as_1471_, lean_object* v_sz_1472_, lean_object* v_i_1473_, lean_object* v_bs_1474_, lean_object* v___y_1475_){
_start:
{
size_t v_sz_boxed_1476_; size_t v_i_boxed_1477_; lean_object* v_res_1478_; 
v_sz_boxed_1476_ = lean_unbox_usize(v_sz_1472_);
lean_dec(v_sz_1472_);
v_i_boxed_1477_ = lean_unbox_usize(v_i_1473_);
lean_dec(v_i_1473_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lake_CLI_Samply_0__Lake_Samply_applySymbols_spec__3(v_a_1469_, v_funcMaps_1470_, v_as_1471_, v_sz_boxed_1476_, v_i_boxed_1477_, v_bs_1474_);
v_res_1478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1478_, 0, _res.v0);
}
lean_dec_ref(v_as_1471_);
lean_dec_ref(v_funcMaps_1470_);
lean_dec_ref(v_a_1469_);
return v_res_1478_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_CLI_Samply_0__Lake_Samply_killSafe(lean_object* v_cfg_1479_, lean_object* v_proc_1480_){
_start:
{
uint8_t v___x_1485_; lean_object* v___x_1486_; 
v___x_1485_ = 1;
v___x_1486_ = lean_io_process_child_kill(v_cfg_1479_, v_proc_1480_, v___x_1485_);
if (lean_ptr_tag(v___x_1486_) == 0)
{
lean_object* v___y_1487_; uint8_t v___y_1488_; 
lean_dec_ref_known(v___x_1486_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v_cfg_1479_, v_proc_1480_);
v___y_1487_ = _res.v0;
v___y_1488_ = _res.v1;
}
lean_dec(v___y_1487_);
if (v___y_1488_ == 0)
{
lean_object* v___x_1489_; uint8_t v_tag_1490_; 
v___x_1489_ = lean_box(0);
v_tag_1490_ = 0;
struct lean_results_1 _res = {v___x_1489_, v_tag_1490_};
return _res;
}
else
{
goto v___jp_1482_;
}
}
else
{
lean_dec_ref_known(v___x_1486_, 1);
goto v___jp_1482_;
}
v___jp_1482_:
{
lean_object* v___x_1483_; uint8_t v_tag_1484_; 
v___x_1483_ = lean_box(0);
v_tag_1484_ = 0;
struct lean_results_1 _res = {v___x_1483_, v_tag_1484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_killSafe___boxed(lean_object* v_cfg_1491_, lean_object* v_proc_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v_res_1494_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_killSafe(v_cfg_1491_, v_proc_1492_);
v_res_1494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1494_, 0, _res.v0);
}
lean_dec_ref(v_proc_1492_);
lean_dec_ref(v_cfg_1491_);
return v_res_1494_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0(lean_object* v_as_1496_, lean_object* v_j_1497_){
_start:
{
lean_object* v___x_1498_; uint8_t v___x_1499_; 
v___x_1498_ = lean_array_get_size(v_as_1496_);
v___x_1499_ = lean_nat_dec_lt(v_j_1497_, v___x_1498_);
if (v___x_1499_ == 0)
{
lean_object* v___x_1500_; 
lean_dec(v_j_1497_);
v___x_1500_ = lean_box(0);
return v___x_1500_;
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1502_; uint8_t v___x_1503_; 
v___x_1501_ = lean_array_fget_borrowed(v_as_1496_, v_j_1497_);
v___x_1502_ = ((lean_object*)(l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0___closed__0));
v___x_1503_ = lean_string_dec_eq(v___x_1501_, v___x_1502_);
if (v___x_1503_ == 0)
{
lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1504_ = lean_unsigned_to_nat(1u);
v___x_1505_ = lean_nat_add(v_j_1497_, v___x_1504_);
lean_dec(v_j_1497_);
v_j_1497_ = v___x_1505_;
goto _start;
}
else
{
lean_object* v___x_1507_; 
v___x_1507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1507_, 0, v_j_1497_);
return v___x_1507_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0___boxed(lean_object* v_as_1508_, lean_object* v_j_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0(v_as_1508_, v_j_1509_);
lean_dec_ref(v_as_1508_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash(lean_object* v_args_1513_){
_start:
{
lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1514_ = lean_unsigned_to_nat(0u);
v___x_1515_ = l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0(v_args_1513_, v___x_1514_);
if (!lean_is_scalar(v___x_1515_))
{
lean_object* v_val_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; 
v_val_1518_ = lean_ctor_get(v___x_1515_, 0);
lean_inc_n(v_val_1518_, 2);
lean_dec_ref_known(v___x_1515_, 1);
v___x_1519_ = l_Array_extract___redArg(v_args_1513_, v___x_1514_, v_val_1518_);
v___x_1520_ = lean_unsigned_to_nat(1u);
v___x_1521_ = lean_nat_add(v_val_1518_, v___x_1520_);
lean_dec(v_val_1518_);
v___x_1522_ = lean_array_get_size(v_args_1513_);
v___x_1523_ = l_Array_extract___redArg(v_args_1513_, v___x_1521_, v___x_1522_);
lean_dec_ref(v_args_1513_);
v___x_1524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1519_);
lean_ctor_set(v___x_1524_, 1, v___x_1523_);
return v___x_1524_;
}
else
{
lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1516_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash___closed__0));
v___x_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1517_, 0, v_args_1513_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
return v___x_1517_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___redArg(lean_object* v_f_1525_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_io_create_tempdir();
if (lean_ptr_tag(v___x_1527_) == 0)
{
lean_object* v_a_1528_; lean_object* v_r_1529_; 
v_a_1528_ = lean_ctor_get(v___x_1527_, 0);
lean_inc_n(v_a_1528_, 2);
lean_dec_ref_known(v___x_1527_, 1);
v_r_1529_ = lean_apply_2(v_f_1525_, v_a_1528_, lean_box(0));
if (lean_ptr_tag(v_r_1529_) == 0)
{
lean_object* v_a_1530_; lean_object* v___y_1531_; uint8_t v___y_1532_; 
v_a_1530_ = lean_ctor_get(v_r_1529_, 0);
lean_inc(v_a_1530_);
lean_dec_ref_known(v_r_1529_, 1);
{
struct lean_results_1 _res = l_IO_FS_removeDirAll(v_a_1528_);
v___y_1531_ = _res.v0;
v___y_1532_ = _res.v1;
}
lean_dec(v_a_1528_);
if (v___y_1532_ == 0)
{
uint8_t v_tag_1533_; 
lean_dec(v___y_1531_);
v_tag_1533_ = 0;
struct lean_results_1 _res = {v_a_1530_, v_tag_1533_};
return _res;
}
else
{
uint8_t v_tag_1534_; 
lean_dec(v_a_1530_);
v_tag_1534_ = 1;
struct lean_results_1 _res = {v___y_1531_, v_tag_1534_};
return _res;
}
}
else
{
lean_object* v_a_1535_; lean_object* v___y_1536_; uint8_t v___y_1537_; 
v_a_1535_ = lean_ctor_get(v_r_1529_, 0);
lean_inc(v_a_1535_);
lean_dec_ref_known(v_r_1529_, 1);
{
struct lean_results_1 _res = l_IO_FS_removeDirAll(v_a_1528_);
v___y_1536_ = _res.v0;
v___y_1537_ = _res.v1;
}
lean_dec(v_a_1528_);
if (v___y_1537_ == 0)
{
uint8_t v_tag_1538_; 
lean_dec(v___y_1536_);
v_tag_1538_ = 1;
struct lean_results_1 _res = {v_a_1535_, v_tag_1538_};
return _res;
}
else
{
uint8_t v_tag_1539_; 
lean_dec(v_a_1535_);
v_tag_1539_ = 1;
struct lean_results_1 _res = {v___y_1536_, v_tag_1539_};
return _res;
}
}
}
else
{
lean_object* v_a_1540_; uint8_t v_tag_1541_; 
lean_dec_ref(v_f_1525_);
v_a_1540_ = lean_ctor_get(v___x_1527_, 0);
lean_inc(v_a_1540_);
lean_dec_ref_known(v___x_1527_, 1);
v_tag_1541_ = 1;
struct lean_results_1 _res = {v_a_1540_, v_tag_1541_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___redArg___boxed(lean_object* v_f_1542_, lean_object* v___y_1543_){
_start:
{
lean_object* v_res_1544_; 
{
struct lean_results_1 _res = l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___redArg(v_f_1542_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
return v_res_1544_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1(lean_object* v_00_u03b1_1545_, lean_object* v_f_1546_){
_start:
{
return l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___redArg(v_f_1546_);
}
}
LEAN_EXPORT lean_object* l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___boxed(lean_object* v_00_u03b1_1550_, lean_object* v_f_1551_, lean_object* v___y_1552_){
_start:
{
lean_object* v_res_1553_; 
{
struct lean_results_1 _res = l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1(v_00_u03b1_1550_, v_f_1551_);
v_res_1553_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1553_, 0, _res.v0);
}
return v_res_1553_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Samply_run___lam__0(lean_object* v___y_1554_, lean_object* v_____r_1555_){
_start:
{
lean_object* v___x_1557_; uint8_t v_tag_1558_; 
v___x_1557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1557_, 0, v___y_1554_);
v_tag_1558_ = 0;
struct lean_results_1 _res = {v___x_1557_, v_tag_1558_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_Samply_run___lam__0___boxed(lean_object* v___y_1559_, lean_object* v_____r_1560_, lean_object* v___y_1561_){
_start:
{
lean_object* v_res_1562_; 
{
struct lean_results_1 _res = l_Lake_Samply_run___lam__0(v___y_1559_, v_____r_1560_);
v_res_1562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1562_, 0, _res.v0);
}
return v_res_1562_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00IO_eprintln___at___00Lake_Samply_run_spec__0_spec__0(lean_object* v_s_1563_){
_start:
{
lean_object* v___x_1565_; lean_object* v_putStr_1566_; lean_object* v___x_1567_; 
v___x_1565_ = lean_get_stderr();
v_putStr_1566_ = lean_ctor_get(v___x_1565_, 4);
lean_inc_ref(v_putStr_1566_);
lean_dec_ref(v___x_1565_);
v___x_1567_ = lean_apply_2(v_putStr_1566_, v_s_1563_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1567_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1567_);
lean_dec_ref(v___x_1567_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00IO_eprintln___at___00Lake_Samply_run_spec__0_spec__0___boxed(lean_object* v_s_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v_res_1570_; 
{
struct lean_results_1 _res = l_IO_eprint___at___00IO_eprintln___at___00Lake_Samply_run_spec__0_spec__0(v_s_1568_);
v_res_1570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1570_, 0, _res.v0);
}
return v_res_1570_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00Lake_Samply_run_spec__0(lean_object* v_s_1571_){
_start:
{
uint32_t v___x_1573_; lean_object* v___x_1574_; 
v___x_1573_ = 10;
v___x_1574_ = lean_string_push(v_s_1571_, v___x_1573_);
return l_IO_eprint___at___00IO_eprintln___at___00Lake_Samply_run_spec__0_spec__0(v___x_1574_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00Lake_Samply_run_spec__0___boxed(lean_object* v_s_1577_, lean_object* v_a_1578_){
_start:
{
lean_object* v_res_1579_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v_s_1577_);
v_res_1579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1579_, 0, _res.v0);
}
return v_res_1579_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1585_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__2));
v___x_1586_ = lean_unsigned_to_nat(4u);
v___x_1587_ = lean_mk_empty_array_with_capacity(v___x_1586_);
v___x_1588_ = lean_array_push(v___x_1587_, v___x_1585_);
return v___x_1588_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__6(void){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1589_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__3));
v___x_1590_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__5, &l_Lake_Samply_run___lam__1___closed__5_once, _init_l_Lake_Samply_run___lam__1___closed__5);
v___x_1591_ = lean_array_push(v___x_1590_, v___x_1589_);
return v___x_1591_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__7(void){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1592_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__4));
v___x_1593_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__6, &l_Lake_Samply_run___lam__1___closed__6_once, _init_l_Lake_Samply_run___lam__1___closed__6);
v___x_1594_ = lean_array_push(v___x_1593_, v___x_1592_);
return v___x_1594_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__8(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1595_ = ((lean_object*)(l_Array_findIdx_x3f_loop___at___00__private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash_spec__0___closed__0));
v___x_1596_ = lean_unsigned_to_nat(2u);
v___x_1597_ = lean_mk_empty_array_with_capacity(v___x_1596_);
v___x_1598_ = lean_array_push(v___x_1597_, v___x_1595_);
return v___x_1598_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__20(void){
_start:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1611_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__19));
v___x_1612_ = lean_unsigned_to_nat(2u);
v___x_1613_ = lean_mk_empty_array_with_capacity(v___x_1612_);
v___x_1614_ = lean_array_push(v___x_1613_, v___x_1611_);
return v___x_1614_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__31(void){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1625_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__22));
v___x_1626_ = lean_unsigned_to_nat(9u);
v___x_1627_ = lean_mk_empty_array_with_capacity(v___x_1626_);
v___x_1628_ = lean_array_push(v___x_1627_, v___x_1625_);
return v___x_1628_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__32(void){
_start:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1629_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__23));
v___x_1630_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__31, &l_Lake_Samply_run___lam__1___closed__31_once, _init_l_Lake_Samply_run___lam__1___closed__31);
v___x_1631_ = lean_array_push(v___x_1630_, v___x_1629_);
return v___x_1631_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__33(void){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1632_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__24));
v___x_1633_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__32, &l_Lake_Samply_run___lam__1___closed__32_once, _init_l_Lake_Samply_run___lam__1___closed__32);
v___x_1634_ = lean_array_push(v___x_1633_, v___x_1632_);
return v___x_1634_;
}
}
static lean_object* _init_l_Lake_Samply_run___lam__1___closed__34(void){
_start:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; 
v___x_1635_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__25));
v___x_1636_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__33, &l_Lake_Samply_run___lam__1___closed__33_once, _init_l_Lake_Samply_run___lam__1___closed__33);
v___x_1637_ = lean_array_push(v___x_1636_, v___x_1635_);
return v___x_1637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Samply_run___lam__1(lean_object* v_passthrough_1650_, lean_object* v_binary_1651_, lean_object* v___x_1652_, lean_object* v_env_1653_, uint8_t v_raw_1654_, lean_object* v_port_1655_, lean_object* v___x_1656_, uint8_t v_serve_1657_, lean_object* v_outputPath_1658_, lean_object* v_tmpDir_1659_){
_start:
{
lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v_a_1664_; lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___y_1680_; 
v___x_1677_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__0));
lean_inc_ref(v_tmpDir_1659_);
v___x_1678_ = l_System_FilePath_join(v_tmpDir_1659_, v___x_1677_);
if (!lean_is_scalar(v_outputPath_1658_))
{
lean_object* v_val_1868_; 
v_val_1868_ = lean_ctor_get(v_outputPath_1658_, 0);
lean_inc(v_val_1868_);
lean_dec_ref_known(v_outputPath_1658_, 1);
v___y_1680_ = v_val_1868_;
goto v___jp_1679_;
}
else
{
if (v_raw_1654_ == 0)
{
lean_object* v___x_1866_; 
v___x_1866_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__45));
v___y_1680_ = v___x_1866_;
goto v___jp_1679_;
}
else
{
lean_object* v___x_1867_; 
v___x_1867_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__46));
v___y_1680_ = v___x_1867_;
goto v___jp_1679_;
}
}
v___jp_1661_:
{
lean_object* v___y_1665_; uint8_t v___y_1666_; uint8_t v_tag_1667_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_killSafe(v___y_1663_, v___y_1662_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
lean_dec_ref(v___y_1662_);
lean_dec(v___y_1665_);
v_tag_1667_ = 1;
struct lean_results_1 _res = {v_a_1664_, v_tag_1667_};
return _res;
}
v___jp_1668_:
{
lean_object* v_a_1672_; lean_object* v___y_1673_; uint8_t v___y_1674_; lean_object* v_a_1675_; uint8_t v_tag_1676_; 
v_a_1672_ = lean_ctor_get(v___y_1671_, 0);
lean_inc(v_a_1672_);
lean_dec_ref(v___y_1671_);
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_killSafe(v___y_1670_, v___y_1669_);
v___y_1673_ = _res.v0;
v___y_1674_ = _res.v1;
}
lean_dec_ref(v___y_1669_);
lean_dec(v___y_1673_);
v_a_1675_ = lean_ctor_get(v_a_1672_, 0);
lean_inc(v_a_1675_);
lean_dec(v_a_1672_);
v_tag_1676_ = 0;
struct lean_results_1 _res = {v_a_1675_, v_tag_1676_};
return _res;
}
v___jp_1679_:
{
lean_object* v___x_1681_; lean_object* v_fst_1682_; lean_object* v_snd_1683_; lean_object* v___x_1684_; lean_object* v___y_1685_; uint8_t v___y_1686_; 
v___x_1681_ = l___private_Lake_CLI_Samply_0__Lake_Samply_splitOnDash(v_passthrough_1650_);
v_fst_1682_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_fst_1682_);
v_snd_1683_ = lean_ctor_get(v___x_1681_, 1);
lean_inc(v_snd_1683_);
lean_dec_ref(v___x_1681_);
v___x_1684_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__1));
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1684_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
if (v___y_1686_ == 0)
{
lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; uint8_t v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
lean_dec(v___y_1685_);
v___x_1687_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__0));
v___x_1688_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__7, &l_Lake_Samply_run___lam__1___closed__7_once, _init_l_Lake_Samply_run___lam__1___closed__7);
lean_inc_ref(v___x_1678_);
v___x_1689_ = lean_array_push(v___x_1688_, v___x_1678_);
v___x_1690_ = l_Array_append___redArg(v___x_1689_, v_fst_1682_);
lean_dec(v_fst_1682_);
v___x_1691_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__8, &l_Lake_Samply_run___lam__1___closed__8_once, _init_l_Lake_Samply_run___lam__1___closed__8);
v___x_1692_ = lean_array_push(v___x_1691_, v_binary_1651_);
v___x_1693_ = l_Array_append___redArg(v___x_1690_, v___x_1692_);
lean_dec_ref(v___x_1692_);
v___x_1694_ = l_Array_append___redArg(v___x_1693_, v_snd_1683_);
lean_dec(v_snd_1683_);
v___x_1695_ = lean_box(0);
v___x_1696_ = 1;
v___x_1697_ = 0;
v___x_1698_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1698_, 0, v___x_1687_);
lean_ctor_set(v___x_1698_, 1, v___x_1652_);
lean_ctor_set(v___x_1698_, 2, v___x_1694_);
lean_ctor_set(v___x_1698_, 3, v___x_1695_);
lean_ctor_set(v___x_1698_, 4, v_env_1653_);
lean_ctor_set_uint8(v___x_1698_, sizeof(void*)*5, v___x_1696_);
lean_ctor_set_uint8(v___x_1698_, sizeof(void*)*5 + 1, v___x_1697_);
v___x_1699_ = lean_io_process_spawn(v___x_1698_);
if (lean_ptr_tag(v___x_1699_) == 0)
{
lean_object* v_a_1700_; lean_object* v___y_1701_; uint8_t v___y_1702_; 
v_a_1700_ = lean_ctor_get(v___x_1699_, 0);
lean_inc(v_a_1700_);
lean_dec_ref_known(v___x_1699_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_1687_, v_a_1700_);
v___y_1701_ = _res.v0;
v___y_1702_ = _res.v1;
}
lean_dec(v_a_1700_);
if (v___y_1702_ == 0)
{
uint32_t v___x_1703_; uint32_t v___x_1704_; uint8_t v___x_1705_; 
v___x_1703_ = 0;
v___x_1704_ = lean_unbox_uint32(v___y_1701_);
v___x_1705_ = lean_uint32_dec_eq(v___x_1704_, v___x_1703_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1706_; uint32_t v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; uint8_t v_tag_1714_; 
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___x_1706_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__9));
v___x_1707_ = lean_unbox_uint32(v___y_1701_);
lean_dec(v___y_1701_);
v___x_1708_ = lean_uint32_to_nat(v___x_1707_);
v___x_1709_ = l_Nat_reprFast(v___x_1708_);
lean_dec(v___x_1708_);
v___x_1710_ = lean_string_append(v___x_1706_, v___x_1709_);
lean_dec_ref(v___x_1709_);
v___x_1711_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__10));
v___x_1712_ = lean_string_append(v___x_1710_, v___x_1711_);
v___x_1713_ = lean_mk_io_user_error(v___x_1712_);
v_tag_1714_ = 1;
struct lean_results_1 _res = {v___x_1713_, v_tag_1714_};
return _res;
}
else
{
lean_dec(v___y_1701_);
if (v_raw_1654_ == 0)
{
lean_object* v___x_1715_; lean_object* v___y_1716_; uint8_t v___y_1717_; 
v___x_1715_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__11));
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1715_);
v___y_1716_ = _res.v0;
v___y_1717_ = _res.v1;
}
if (v___y_1717_ == 0)
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___y_1721_; uint8_t v___y_1722_; 
lean_dec(v___y_1716_);
v___x_1718_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__12));
lean_inc_ref(v_tmpDir_1659_);
v___x_1719_ = l_System_FilePath_join(v_tmpDir_1659_, v___x_1718_);
v___x_1720_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lake_CLI_Samply_0__Lake_Samply_shellQuote_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_1719_, v___x_1720_);
v___y_1721_ = _res.v0;
v___y_1722_ = _res.v1;
}
if (v___y_1722_ == 0)
{
lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
lean_dec(v___y_1721_);
v___x_1723_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__13));
v___x_1724_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__1));
v___x_1725_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__14));
v___x_1726_ = l_Nat_reprFast(v_port_1655_);
v___x_1727_ = lean_string_append(v___x_1725_, v___x_1726_);
v___x_1728_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__15));
v___x_1729_ = lean_string_append(v___x_1727_, v___x_1728_);
lean_inc_ref(v___x_1678_);
v___x_1730_ = l___private_Lake_CLI_Samply_0__Lake_Samply_shellQuote(v___x_1678_);
v___x_1731_ = lean_string_append(v___x_1729_, v___x_1730_);
lean_dec_ref(v___x_1730_);
v___x_1732_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__16));
v___x_1733_ = lean_string_append(v___x_1731_, v___x_1732_);
lean_inc_ref(v___x_1719_);
v___x_1734_ = l___private_Lake_CLI_Samply_0__Lake_Samply_shellQuote(v___x_1719_);
v___x_1735_ = lean_string_append(v___x_1733_, v___x_1734_);
lean_dec_ref(v___x_1734_);
v___x_1736_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__17));
v___x_1737_ = lean_string_append(v___x_1735_, v___x_1736_);
v___x_1738_ = lean_obj_once(&l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4, &l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4_once, _init_l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__4);
v___x_1739_ = lean_array_push(v___x_1738_, v___x_1737_);
v___x_1740_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd___closed__5));
v___x_1741_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1741_, 0, v___x_1723_);
lean_ctor_set(v___x_1741_, 1, v___x_1724_);
lean_ctor_set(v___x_1741_, 2, v___x_1739_);
lean_ctor_set(v___x_1741_, 3, v___x_1695_);
lean_ctor_set(v___x_1741_, 4, v___x_1740_);
lean_ctor_set_uint8(v___x_1741_, sizeof(void*)*5, v___x_1696_);
lean_ctor_set_uint8(v___x_1741_, sizeof(void*)*5 + 1, v___x_1697_);
v___x_1742_ = lean_io_process_spawn(v___x_1741_);
if (lean_ptr_tag(v___x_1742_) == 0)
{
lean_object* v_a_1743_; lean_object* v___x_1745_; uint8_t v_isShared_1746_; uint8_t v_isSharedCheck_1848_; 
v_a_1743_ = lean_ctor_get(v___x_1742_, 0);
v_isSharedCheck_1848_ = !lean_is_exclusive(v___x_1742_);
if (v_isSharedCheck_1848_ == 0)
{
v___x_1745_ = v___x_1742_;
v_isShared_1746_ = v_isSharedCheck_1848_;
goto v_resetjp_1744_;
}
else
{
lean_inc(v_a_1743_);
lean_dec(v___x_1742_);
v___x_1745_ = lean_box(0);
v_isShared_1746_ = v_isSharedCheck_1848_;
goto v_resetjp_1744_;
}
v_resetjp_1744_:
{
lean_object* v___x_1747_; lean_object* v___y_1748_; uint8_t v___y_1749_; 
v___x_1747_ = lean_unsigned_to_nat(30000u);
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_waitForServer(v___x_1723_, v___x_1719_, v_a_1743_, v_port_1655_, v___x_1747_);
v___y_1748_ = _res.v0;
v___y_1749_ = _res.v1;
}
lean_dec_ref(v___x_1719_);
if (v___y_1749_ == 0)
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___y_1756_; uint8_t v___y_1757_; 
v___x_1750_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__0));
v___x_1751_ = lean_string_append(v___x_1750_, v___x_1726_);
lean_dec_ref(v___x_1726_);
v___x_1752_ = ((lean_object*)(l___private_Lake_CLI_Samply_0__Lake_Samply_extractToken___closed__1));
v___x_1753_ = lean_string_append(v___x_1751_, v___x_1752_);
v___x_1754_ = lean_string_append(v___x_1753_, v___y_1748_);
lean_dec(v___y_1748_);
v___x_1755_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__18));
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1755_);
v___y_1756_ = _res.v0;
v___y_1757_ = _res.v1;
}
if (v___y_1757_ == 0)
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___y_1761_; uint8_t v___y_1762_; 
lean_dec(v___y_1756_);
v___x_1758_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__20, &l_Lake_Samply_run___lam__1___closed__20_once, _init_l_Lake_Samply_run___lam__1___closed__20);
lean_inc_ref(v___x_1678_);
v___x_1759_ = lean_array_push(v___x_1758_, v___x_1678_);
lean_inc_ref(v___x_1656_);
v___x_1760_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1760_, 0, v___x_1687_);
lean_ctor_set(v___x_1760_, 1, v___x_1656_);
lean_ctor_set(v___x_1760_, 2, v___x_1759_);
lean_ctor_set(v___x_1760_, 3, v___x_1695_);
lean_ctor_set(v___x_1760_, 4, v___x_1740_);
lean_ctor_set_uint8(v___x_1760_, sizeof(void*)*5, v___x_1696_);
lean_ctor_set_uint8(v___x_1760_, sizeof(void*)*5 + 1, v___x_1697_);
{
struct lean_results_1 _res = l_IO_Process_run(v___x_1760_, v___x_1695_);
v___y_1761_ = _res.v0;
v___y_1762_ = _res.v1;
}
if (v___y_1762_ == 0)
{
lean_object* v___x_1763_; lean_object* v___y_1764_; uint8_t v___y_1765_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_1761_);
v___x_1763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1763_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1763_);
v___y_1764_ = _res.v0;
v___y_1765_ = _res.v1;
}
if (v___y_1765_ == 0)
{
lean_object* v___y_1766_; uint8_t v___y_1767_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest(v___y_1764_);
v___y_1766_ = _res.v0;
v___y_1767_ = _res.v1;
}
if (v___y_1767_ == 0)
{
lean_object* v_fst_1768_; lean_object* v_snd_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1786_; 
v_fst_1768_ = lean_ctor_get(v___y_1766_, 0);
lean_inc(v_fst_1768_);
v_snd_1769_ = lean_ctor_get(v___y_1766_, 1);
lean_inc(v_snd_1769_);
lean_dec(v___y_1766_);
v___x_1770_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__21));
v___x_1771_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__26));
lean_inc_ref(v___x_1754_);
v___x_1772_ = lean_string_append(v___x_1754_, v___x_1771_);
v___x_1773_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__27));
v___x_1774_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__28));
v___x_1775_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__29));
v___x_1776_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__30));
v___x_1777_ = lean_obj_once(&l_Lake_Samply_run___lam__1___closed__34, &l_Lake_Samply_run___lam__1___closed__34_once, _init_l_Lake_Samply_run___lam__1___closed__34);
v___x_1778_ = lean_array_push(v___x_1777_, v___x_1772_);
v___x_1779_ = lean_array_push(v___x_1778_, v___x_1773_);
v___x_1780_ = lean_array_push(v___x_1779_, v___x_1774_);
v___x_1781_ = lean_array_push(v___x_1780_, v___x_1775_);
v___x_1782_ = lean_array_push(v___x_1781_, v___x_1776_);
v___x_1783_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1783_, 0, v___x_1687_);
lean_ctor_set(v___x_1783_, 1, v___x_1770_);
lean_ctor_set(v___x_1783_, 2, v___x_1782_);
lean_ctor_set(v___x_1783_, 3, v___x_1695_);
lean_ctor_set(v___x_1783_, 4, v___x_1740_);
lean_ctor_set_uint8(v___x_1783_, sizeof(void*)*5, v___x_1696_);
lean_ctor_set_uint8(v___x_1783_, sizeof(void*)*5 + 1, v___x_1697_);
v___x_1784_ = l_Lean_Json_compress(v_fst_1768_);
if (v_isShared_1746_ == 0)
{
lean_ctor_set_tag(v___x_1745_, 1);
lean_ctor_set(v___x_1745_, 0, v___x_1784_);
v___x_1786_ = v___x_1745_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v___x_1784_);
v___x_1786_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
lean_object* v___y_1787_; uint8_t v___y_1788_; 
{
struct lean_results_1 _res = l_IO_Process_run(v___x_1783_, v___x_1786_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
lean_object* v___x_1789_; lean_object* v___y_1790_; uint8_t v___y_1791_; 
{
struct lean_results_1 _res = l_Lean_Json_parse(v___y_1787_);
v___x_1789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1789_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lake_CLI_Samply_0__Lake_Samply_buildSymbolicationRequest_spec__1___redArg(v___x_1789_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
lean_object* v___y_1792_; uint8_t v___y_1793_; 
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_applySymbols(v___y_1764_, v___y_1790_, v_snd_1769_);
v___y_1792_ = _res.v0;
v___y_1793_ = _res.v1;
}
lean_dec(v_snd_1769_);
lean_dec(v___y_1790_);
if (v___y_1793_ == 0)
{
lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___y_1797_; uint8_t v___y_1798_; 
v___x_1794_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__35));
lean_inc_ref(v_tmpDir_1659_);
v___x_1795_ = l_System_FilePath_join(v_tmpDir_1659_, v___x_1794_);
v___x_1796_ = l_Lean_Json_compress(v___y_1792_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v___x_1795_, v___x_1796_);
v___y_1797_ = _res.v0;
v___y_1798_ = _res.v1;
}
lean_dec_ref(v___x_1796_);
if (v___y_1798_ == 0)
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___y_1803_; uint8_t v___y_1804_; 
lean_dec(v___y_1797_);
v___x_1799_ = lean_unsigned_to_nat(1u);
v___x_1800_ = lean_mk_empty_array_with_capacity(v___x_1799_);
v___x_1801_ = lean_array_push(v___x_1800_, v___x_1795_);
v___x_1802_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1802_, 0, v___x_1687_);
lean_ctor_set(v___x_1802_, 1, v___x_1656_);
lean_ctor_set(v___x_1802_, 2, v___x_1801_);
lean_ctor_set(v___x_1802_, 3, v___x_1695_);
lean_ctor_set(v___x_1802_, 4, v___x_1740_);
lean_ctor_set_uint8(v___x_1802_, sizeof(void*)*5, v___x_1696_);
lean_ctor_set_uint8(v___x_1802_, sizeof(void*)*5 + 1, v___x_1697_);
{
struct lean_results_1 _res = l_IO_Process_run(v___x_1802_, v___x_1695_);
v___y_1803_ = _res.v0;
v___y_1804_ = _res.v1;
}
if (v___y_1804_ == 0)
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; 
lean_dec(v___y_1803_);
v___x_1805_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__36));
v___x_1806_ = l_System_FilePath_join(v_tmpDir_1659_, v___x_1805_);
v___x_1807_ = lean_io_rename(v___x_1806_, v___x_1678_);
lean_dec_ref(v___x_1806_);
if (lean_ptr_tag(v___x_1807_) == 0)
{
lean_object* v___y_1808_; uint8_t v___y_1809_; 
lean_dec_ref_known(v___x_1807_, 1);
{
struct lean_results_1 _res = l_Lake_copyFile(v___x_1678_, v___y_1680_);
v___y_1808_ = _res.v0;
v___y_1809_ = _res.v1;
}
lean_dec_ref(v___x_1678_);
if (v___y_1809_ == 0)
{
lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___y_1812_; uint8_t v___y_1813_; 
lean_dec(v___y_1808_);
v___x_1810_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__37));
v___x_1811_ = lean_string_append(v___x_1810_, v___y_1680_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1811_);
v___y_1812_ = _res.v0;
v___y_1813_ = _res.v1;
}
if (v___y_1813_ == 0)
{
lean_dec(v___y_1812_);
if (v_serve_1657_ == 0)
{
lean_object* v___x_1814_; lean_object* v___x_1815_; 
lean_dec_ref(v___x_1754_);
v___x_1814_ = lean_box(0);
{
struct lean_results_1 _res = l_Lake_Samply_run___lam__0(v___y_1680_, v___x_1814_);
v___x_1815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1815_, 0, _res.v0);
}
v___y_1669_ = v_a_1743_;
v___y_1670_ = v___x_1723_;
v___y_1671_ = v___x_1815_;
goto v___jp_1668_;
}
else
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___y_1819_; uint8_t v___y_1820_; 
v___x_1816_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__38));
v___x_1817_ = lean_string_append(v___x_1816_, v___x_1754_);
v___x_1818_ = lean_string_append(v___x_1817_, v___x_1752_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1818_);
v___y_1819_ = _res.v0;
v___y_1820_ = _res.v1;
}
if (v___y_1820_ == 0)
{
lean_object* v___x_1821_; lean_object* v___y_1822_; uint8_t v___y_1823_; 
lean_dec(v___y_1819_);
v___x_1821_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__39));
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1821_);
v___y_1822_ = _res.v0;
v___y_1823_ = _res.v1;
}
if (v___y_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___y_1829_; uint8_t v___y_1830_; 
lean_dec(v___y_1822_);
v___x_1824_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__40));
v___x_1825_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__41));
v___x_1826_ = lean_string_append(v___x_1754_, v___x_1825_);
v___x_1827_ = l_Lake_uriEncode(v___x_1826_, v___x_1720_);
lean_dec_ref(v___x_1826_);
v___x_1828_ = lean_string_append(v___x_1824_, v___x_1827_);
lean_dec_ref(v___x_1827_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1828_);
v___y_1829_ = _res.v0;
v___y_1830_ = _res.v1;
}
if (v___y_1830_ == 0)
{
lean_object* v___x_1831_; lean_object* v___y_1832_; uint8_t v___y_1833_; 
lean_dec(v___y_1829_);
v___x_1831_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__42));
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1831_);
v___y_1832_ = _res.v0;
v___y_1833_ = _res.v1;
}
if (v___y_1833_ == 0)
{
lean_object* v___y_1834_; uint8_t v___y_1835_; 
lean_dec(v___y_1832_);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_1723_, v_a_1743_);
v___y_1834_ = _res.v0;
v___y_1835_ = _res.v1;
}
if (v___y_1835_ == 0)
{
uint32_t v___x_1836_; uint8_t v___x_1837_; 
v___x_1836_ = lean_unbox_uint32(v___y_1834_);
v___x_1837_ = lean_uint32_dec_eq(v___x_1836_, v___x_1703_);
if (v___x_1837_ == 0)
{
lean_object* v___x_1838_; uint32_t v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
lean_dec_ref(v___y_1680_);
v___x_1838_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__43));
v___x_1839_ = lean_unbox_uint32(v___y_1834_);
lean_dec(v___y_1834_);
v___x_1840_ = lean_uint32_to_nat(v___x_1839_);
v___x_1841_ = l_Nat_reprFast(v___x_1840_);
lean_dec(v___x_1840_);
v___x_1842_ = lean_string_append(v___x_1838_, v___x_1841_);
lean_dec_ref(v___x_1841_);
v___x_1843_ = lean_mk_io_user_error(v___x_1842_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___x_1843_;
goto v___jp_1661_;
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_dec(v___y_1834_);
v___x_1844_ = lean_box(0);
{
struct lean_results_1 _res = l_Lake_Samply_run___lam__0(v___y_1680_, v___x_1844_);
v___x_1845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1845_, 0, _res.v0);
}
v___y_1669_ = v_a_1743_;
v___y_1670_ = v___x_1723_;
v___y_1671_ = v___x_1845_;
goto v___jp_1668_;
}
}
else
{
lean_dec_ref(v___y_1680_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1834_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___y_1680_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1832_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___y_1680_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1829_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1822_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1819_;
goto v___jp_1661_;
}
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1812_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1808_;
goto v___jp_1661_;
}
}
else
{
lean_object* v_a_1846_; 
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
v_a_1846_ = lean_ctor_get(v___x_1807_, 0);
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1807_, 1);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v_a_1846_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1803_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1795_);
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1797_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1792_;
goto v___jp_1661_;
}
}
else
{
lean_dec(v_snd_1769_);
lean_dec(v___y_1764_);
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1790_;
goto v___jp_1661_;
}
}
else
{
lean_dec(v_snd_1769_);
lean_dec(v___y_1764_);
lean_dec_ref(v___x_1754_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1787_;
goto v___jp_1661_;
}
}
}
else
{
lean_dec(v___y_1764_);
lean_dec_ref(v___x_1754_);
lean_del_object(v___x_1745_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1766_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_del_object(v___x_1745_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1764_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_del_object(v___x_1745_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1761_;
goto v___jp_1661_;
}
}
else
{
lean_dec_ref(v___x_1754_);
lean_del_object(v___x_1745_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1756_;
goto v___jp_1661_;
}
}
else
{
lean_del_object(v___x_1745_);
lean_dec_ref(v___x_1726_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v___y_1662_ = v_a_1743_;
v___y_1663_ = v___x_1723_;
v_a_1664_ = v___y_1748_;
goto v___jp_1661_;
}
}
}
else
{
lean_object* v_a_1849_; uint8_t v_tag_1850_; 
lean_dec_ref(v___x_1726_);
lean_dec_ref(v___x_1719_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v_a_1849_ = lean_ctor_get(v___x_1742_, 0);
lean_inc(v_a_1849_);
lean_dec_ref_known(v___x_1742_, 1);
v_tag_1850_ = 1;
struct lean_results_1 _res = {v_a_1849_, v_tag_1850_};
return _res;
}
}
else
{
uint8_t v_tag_1851_; 
lean_dec_ref(v___x_1719_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v_tag_1851_ = 1;
struct lean_results_1 _res = {v___y_1721_, v_tag_1851_};
return _res;
}
}
else
{
uint8_t v_tag_1852_; 
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v_tag_1852_ = 1;
struct lean_results_1 _res = {v___y_1716_, v_tag_1852_};
return _res;
}
}
else
{
lean_object* v___y_1853_; uint8_t v___y_1854_; 
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
{
struct lean_results_1 _res = l_Lake_copyFile(v___x_1678_, v___y_1680_);
v___y_1853_ = _res.v0;
v___y_1854_ = _res.v1;
}
lean_dec_ref(v___x_1678_);
if (v___y_1854_ == 0)
{
lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___y_1857_; uint8_t v___y_1858_; 
lean_dec(v___y_1853_);
v___x_1855_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__44));
v___x_1856_ = lean_string_append(v___x_1855_, v___y_1680_);
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_Samply_run_spec__0(v___x_1856_);
v___y_1857_ = _res.v0;
v___y_1858_ = _res.v1;
}
if (v___y_1858_ == 0)
{
uint8_t v_tag_1859_; 
lean_dec(v___y_1857_);
v_tag_1859_ = 0;
struct lean_results_1 _res = {v___y_1680_, v_tag_1859_};
return _res;
}
else
{
uint8_t v_tag_1860_; 
lean_dec_ref(v___y_1680_);
v_tag_1860_ = 1;
struct lean_results_1 _res = {v___y_1857_, v_tag_1860_};
return _res;
}
}
else
{
uint8_t v_tag_1861_; 
lean_dec_ref(v___y_1680_);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1853_, v_tag_1861_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1862_; 
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v_tag_1862_ = 1;
struct lean_results_1 _res = {v___y_1701_, v_tag_1862_};
return _res;
}
}
else
{
lean_object* v_a_1863_; uint8_t v_tag_1864_; 
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
v_a_1863_ = lean_ctor_get(v___x_1699_, 0);
lean_inc(v_a_1863_);
lean_dec_ref_known(v___x_1699_, 1);
v_tag_1864_ = 1;
struct lean_results_1 _res = {v_a_1863_, v_tag_1864_};
return _res;
}
}
else
{
uint8_t v_tag_1865_; 
lean_dec(v_snd_1683_);
lean_dec(v_fst_1682_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v___x_1678_);
lean_dec_ref(v_tmpDir_1659_);
lean_dec_ref(v___x_1656_);
lean_dec_ref(v_env_1653_);
lean_dec_ref(v___x_1652_);
lean_dec_ref(v_binary_1651_);
v_tag_1865_ = 1;
struct lean_results_1 _res = {v___y_1685_, v_tag_1865_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Samply_run___lam__1___boxed(lean_object* v_passthrough_1869_, lean_object* v_binary_1870_, lean_object* v___x_1871_, lean_object* v_env_1872_, lean_object* v_raw_1873_, lean_object* v_port_1874_, lean_object* v___x_1875_, lean_object* v_serve_1876_, lean_object* v_outputPath_1877_, lean_object* v_tmpDir_1878_, lean_object* v___y_1879_){
_start:
{
uint8_t v_raw_boxed_1880_; uint8_t v_serve_boxed_1881_; lean_object* v_res_1882_; 
v_raw_boxed_1880_ = lean_unbox(v_raw_1873_);
v_serve_boxed_1881_ = lean_unbox(v_serve_1876_);
{
struct lean_results_1 _res = l_Lake_Samply_run___lam__1(v_passthrough_1869_, v_binary_1870_, v___x_1871_, v_env_1872_, v_raw_boxed_1880_, v_port_1874_, v___x_1875_, v_serve_boxed_1881_, v_outputPath_1877_, v_tmpDir_1878_);
v_res_1882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1882_, 0, _res.v0);
}
lean_dec(v_port_1874_);
return v_res_1882_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Samply_run(lean_object* v_binary_1888_, lean_object* v_passthrough_1889_, lean_object* v_outputPath_1890_, lean_object* v_port_1891_, uint8_t v_raw_1892_, uint8_t v_serve_1893_, lean_object* v_env_1894_){
_start:
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___y_1898_; uint8_t v___y_1899_; 
v___x_1896_ = ((lean_object*)(l_Lake_Samply_run___closed__0));
v___x_1897_ = ((lean_object*)(l_Lake_Samply_run___closed__1));
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd(v___x_1896_, v___x_1897_);
v___y_1898_ = _res.v0;
v___y_1899_ = _res.v1;
}
if (v___y_1899_ == 0)
{
lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___f_1903_; lean_object* v___x_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; 
lean_dec(v___y_1898_);
v___x_1900_ = ((lean_object*)(l_Lake_Samply_run___closed__2));
v___x_1901_ = lean_box(v_raw_1892_);
v___x_1902_ = lean_box(v_serve_1893_);
v___f_1903_ = lean_alloc_closure((void*)(l_Lake_Samply_run___lam__1___boxed), 11, 9);
lean_closure_set(v___f_1903_, 0, v_passthrough_1889_);
lean_closure_set(v___f_1903_, 1, v_binary_1888_);
lean_closure_set(v___f_1903_, 2, v___x_1896_);
lean_closure_set(v___f_1903_, 3, v_env_1894_);
lean_closure_set(v___f_1903_, 4, v___x_1901_);
lean_closure_set(v___f_1903_, 5, v_port_1891_);
lean_closure_set(v___f_1903_, 6, v___x_1900_);
lean_closure_set(v___f_1903_, 7, v___x_1902_);
lean_closure_set(v___f_1903_, 8, v_outputPath_1890_);
v___x_1904_ = ((lean_object*)(l_Lake_Samply_run___closed__3));
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd(v___x_1900_, v___x_1904_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
if (v___y_1906_ == 0)
{
lean_dec(v___y_1905_);
if (v_raw_1892_ == 0)
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___y_1909_; uint8_t v___y_1910_; 
v___x_1907_ = ((lean_object*)(l_Lake_Samply_run___lam__1___closed__21));
v___x_1908_ = ((lean_object*)(l_Lake_Samply_run___closed__4));
{
struct lean_results_1 _res = l___private_Lake_CLI_Samply_0__Lake_Samply_requireCmd(v___x_1907_, v___x_1908_);
v___y_1909_ = _res.v0;
v___y_1910_ = _res.v1;
}
if (v___y_1910_ == 0)
{
lean_dec(v___y_1909_);
return l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___redArg(v___f_1903_);
}
else
{
uint8_t v_tag_1913_; 
lean_dec_ref(v___f_1903_);
v_tag_1913_ = 1;
struct lean_results_1 _res = {v___y_1909_, v_tag_1913_};
return _res;
}
}
else
{
return l_IO_FS_withTempDir___at___00Lake_Samply_run_spec__1___redArg(v___f_1903_);
}
}
else
{
uint8_t v_tag_1916_; 
lean_dec_ref(v___f_1903_);
v_tag_1916_ = 1;
struct lean_results_1 _res = {v___y_1905_, v_tag_1916_};
return _res;
}
}
else
{
uint8_t v_tag_1917_; 
lean_dec_ref(v_env_1894_);
lean_dec(v_port_1891_);
lean_dec(v_outputPath_1890_);
lean_dec_ref(v_passthrough_1889_);
lean_dec_ref(v_binary_1888_);
v_tag_1917_ = 1;
struct lean_results_1 _res = {v___y_1898_, v_tag_1917_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Samply_run___boxed(lean_object* v_binary_1918_, lean_object* v_passthrough_1919_, lean_object* v_outputPath_1920_, lean_object* v_port_1921_, lean_object* v_raw_1922_, lean_object* v_serve_1923_, lean_object* v_env_1924_, lean_object* v_a_1925_){
_start:
{
uint8_t v_raw_boxed_1926_; uint8_t v_serve_boxed_1927_; lean_object* v_res_1928_; 
v_raw_boxed_1926_ = lean_unbox(v_raw_1922_);
v_serve_boxed_1927_ = lean_unbox(v_serve_1923_);
{
struct lean_results_1 _res = l_Lake_Samply_run(v_binary_1918_, v_passthrough_1919_, v_outputPath_1920_, v_port_1921_, v_raw_boxed_1926_, v_serve_boxed_1927_, v_env_1924_);
v_res_1928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1928_, 0, _res.v0);
}
return v_res_1928_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Json(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_NameDemangling(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Url(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Extra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Uri(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_CLI_Samply(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_NameDemangling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Url(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Uri(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_CLI_Samply(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Lean_Data_Json(uint8_t builtin);
lean_object* initialize_Lean_Compiler_NameDemangling(uint8_t builtin);
lean_object* initialize_Lake_Util_IO(uint8_t builtin);
lean_object* initialize_Lake_Util_Url(uint8_t builtin);
lean_object* initialize_Init_Data_String_Extra(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_System_Uri(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_CLI_Samply(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Json(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_NameDemangling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Url(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Uri(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_CLI_Samply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_CLI_Samply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_CLI_Samply(builtin);
}
#ifdef __cplusplus
}
#endif
