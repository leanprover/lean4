// Lean compiler output
// Module: Lean.Server.Completion.ImportCompletion
// Imports: public import Lean.Util.LakePath public import Lean.Data.Lsp public import Lean.Parser.Module meta import Lean.Parser.Module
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_Name_quickLt___boxed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_NameTrie_matchingToArray___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_System_FilePath_isDir(lean_object*);
lean_object* lean_io_read_dir(lean_object*);
lean_object* l_IO_FS_DirEntry_path(lean_object*);
lean_object* l_System_FilePath_extension(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_PrefixTreeNode_empty___redArg();
lean_object* l_Lean_NameTrie_insert___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
uint8_t l_Lean_Syntax_isMissing(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_determineLakePath();
lean_object* lean_io_process_spawn(lean_object*);
struct lean_results_1 l_IO_FS_Handle_readToEnd(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
struct lean_results_1 l_Lean_getSrcSearchPath();
lean_object* l_Lean_FileMap_lspPosToUtf8Pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_NameTrie_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie___closed__0;
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportNameCompletionRequest_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportNameCompletionRequest_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0_value;
static const lean_string_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1_value;
static const lean_string_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Module"};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2_value;
static const lean_string_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "header"};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__3 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__3_value;
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4_value_aux_0),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4_value_aux_1),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4_value_aux_2),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__3_value),LEAN_SCALAR_PTR_LITERAL(40, 173, 92, 3, 94, 219, 131, 202)}};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4_value;
static const lean_string_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "prelude"};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__5 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__5_value;
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6_value_aux_0),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6_value_aux_1),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6_value_aux_2),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__5_value),LEAN_SCALAR_PTR_LITERAL(182, 6, 18, 235, 50, 88, 101, 248)}};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6_value;
static const lean_string_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "moduleTk"};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__7 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__7_value;
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8_value_aux_0),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8_value_aux_1),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8_value_aux_2),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__7_value),LEAN_SCALAR_PTR_LITERAL(198, 239, 28, 252, 21, 233, 71, 221)}};
static const lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8_value;
LEAN_EXPORT uint8_t l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__0(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__3;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__5(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Server.Completion.ImportCompletion"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "Lean.Lsp.ImportCompletion.computePartialImportCompletions"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__6_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2_value_aux_0),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2_value_aux_1),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__1_value),LEAN_SCALAR_PTR_LITERAL(177, 219, 158, 40, 50, 143, 61, 44)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4_value_aux_0),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4_value_aux_1),((lean_object*)&l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__3_value),LEAN_SCALAR_PTR_LITERAL(198, 166, 14, 39, 152, 190, 236, 172)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0_value;
static const lean_closure_object l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_quickLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__1 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computePartialImportCompletions(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Lsp_ImportCompletion_isImportCompletionRequest(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_isImportCompletionRequest___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___boxed(lean_object*);
static const lean_ctor_object l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__0 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__0_value;
static const lean_string_object l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "available-imports"};
static const lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__1 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__1_value;
static const lean_array_object l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__1_value)}};
static const lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__2 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__2_value;
static const lean_array_object l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__3 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__3_value;
static const lean_string_object l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "invalid output from `lake available-imports`:\n"};
static const lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__4 = (const lean_object*)&l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake();
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath();
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_ImportCompletion_collectAvailableImports();
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImports___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_addCompletionItemData(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2(uint8_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "import "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1(uint8_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_find(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_find___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_ImportCompletion_computeCompletions(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computeCompletions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie_spec__0(lean_object* v_as_1_, size_t v_sz_2_, size_t v_i_3_, lean_object* v_b_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_usize_dec_lt(v_i_3_, v_sz_2_);
if (v___x_5_ == 0)
{
return v_b_4_;
}
else
{
lean_object* v_a_6_; lean_object* v___x_7_; size_t v___x_8_; size_t v___x_9_; 
v_a_6_ = lean_array_uget_borrowed(v_as_1_, v_i_3_);
lean_inc(v_a_6_);
v___x_7_ = l_Lean_NameTrie_insert___redArg(v_b_4_, v_a_6_, v_a_6_);
v___x_8_ = ((size_t)1ULL);
v___x_9_ = lean_usize_add(v_i_3_, v___x_8_);
v_i_3_ = v___x_9_;
v_b_4_ = v___x_7_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie_spec__0___boxed(lean_object* v_as_11_, lean_object* v_sz_12_, lean_object* v_i_13_, lean_object* v_b_14_){
_start:
{
size_t v_sz_boxed_15_; size_t v_i_boxed_16_; lean_object* v_res_17_; 
v_sz_boxed_15_ = lean_unbox_usize(v_sz_12_);
lean_dec(v_sz_12_);
v_i_boxed_16_ = lean_unbox_usize(v_i_13_);
lean_dec(v_i_13_);
v_res_17_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie_spec__0(v_as_11_, v_sz_boxed_15_, v_i_boxed_16_, v_b_14_);
lean_dec_ref(v_as_11_);
return v_res_17_;
}
}
static lean_object* _init_l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie___closed__0(void){
_start:
{
lean_object* v_importTrie_18_; 
v_importTrie_18_ = l_Lean_PrefixTreeNode_empty___redArg();
return v_importTrie_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie(lean_object* v_imports_19_){
_start:
{
lean_object* v_importTrie_20_; size_t v_sz_21_; size_t v___x_22_; lean_object* v___x_23_; 
v_importTrie_20_ = lean_obj_once(&l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie___closed__0, &l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie___closed__0_once, _init_l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie___closed__0);
v_sz_21_ = lean_array_size(v_imports_19_);
v___x_22_ = ((size_t)0ULL);
v___x_23_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie_spec__0(v_imports_19_, v_sz_21_, v___x_22_, v_importTrie_20_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie___boxed(lean_object* v_imports_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie(v_imports_24_);
lean_dec_ref(v_imports_24_);
return v_res_25_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportNameCompletionRequest_spec__0(lean_object* v_completionPos_26_, lean_object* v_as_27_, size_t v_i_28_, size_t v_stop_29_){
_start:
{
uint8_t v___x_34_; 
v___x_34_ = lean_usize_dec_eq(v_i_28_, v_stop_29_);
if (v___x_34_ == 0)
{
lean_object* v___x_35_; uint8_t v___x_36_; lean_object* v_importStx_37_; lean_object* v_importCmd_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v_allTk_x3f_41_; lean_object* v___x_42_; lean_object* v_importId_43_; lean_object* v___y_45_; 
v___x_35_ = lean_unsigned_to_nat(2u);
v___x_36_ = 1;
v_importStx_37_ = lean_array_uget_borrowed(v_as_27_, v_i_28_);
v_importCmd_38_ = l_Lean_Syntax_getArg(v_importStx_37_, v___x_35_);
v___x_39_ = lean_unsigned_to_nat(3u);
v___x_40_ = l_Lean_Syntax_getArg(v_importStx_37_, v___x_39_);
v_allTk_x3f_41_ = l_Lean_Syntax_getOptional_x3f(v___x_40_);
lean_dec(v___x_40_);
v___x_42_ = lean_unsigned_to_nat(4u);
v_importId_43_ = l_Lean_Syntax_getArg(v_importStx_37_, v___x_42_);
if (!lean_is_scalar(v_allTk_x3f_41_))
{
lean_object* v_val_53_; lean_object* v___x_54_; 
v_val_53_ = lean_ctor_get(v_allTk_x3f_41_, 0);
lean_inc(v_val_53_);
lean_dec_ref_known(v_allTk_x3f_41_, 1);
v___x_54_ = l_Lean_Syntax_getTailPos_x3f(v_val_53_, v___x_34_);
lean_dec(v_val_53_);
if (!lean_is_scalar(v___x_54_))
{
lean_dec(v_importCmd_38_);
v___y_45_ = v___x_54_;
goto v___jp_44_;
}
else
{
goto v___jp_51_;
}
}
else
{
goto v___jp_51_;
}
v___jp_44_:
{
uint8_t v___x_46_; 
v___x_46_ = l_Lean_Syntax_isMissing(v_importId_43_);
lean_dec(v_importId_43_);
if (v___x_46_ == 0)
{
lean_dec(v___y_45_);
goto v___jp_30_;
}
else
{
if (!lean_is_scalar(v___y_45_))
{
lean_object* v_val_47_; lean_object* v___x_48_; lean_object* v___x_49_; uint8_t v_decide_50_; 
v_val_47_ = lean_ctor_get(v___y_45_, 0);
lean_inc(v_val_47_);
lean_dec_ref_known(v___y_45_, 1);
v___x_48_ = lean_unsigned_to_nat(1u);
v___x_49_ = lean_nat_add(v_val_47_, v___x_48_);
lean_dec(v_val_47_);
v_decide_50_ = lean_nat_dec_eq(v_completionPos_26_, v___x_49_);
lean_dec(v___x_49_);
if (v_decide_50_ == 0)
{
goto v___jp_30_;
}
else
{
return v___x_36_;
}
}
else
{
goto v___jp_30_;
}
}
}
v___jp_51_:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Syntax_getTailPos_x3f(v_importCmd_38_, v___x_34_);
lean_dec(v_importCmd_38_);
v___y_45_ = v___x_52_;
goto v___jp_44_;
}
}
else
{
uint8_t v___x_55_; 
v___x_55_ = 0;
return v___x_55_;
}
v___jp_30_:
{
size_t v___x_31_; size_t v___x_32_; 
v___x_31_ = ((size_t)1ULL);
v___x_32_ = lean_usize_add(v_i_28_, v___x_31_);
v_i_28_ = v___x_32_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportNameCompletionRequest_spec__0___boxed(lean_object* v_completionPos_56_, lean_object* v_as_57_, lean_object* v_i_58_, lean_object* v_stop_59_){
_start:
{
size_t v_i_boxed_60_; size_t v_stop_boxed_61_; uint8_t v_res_62_; lean_object* v_r_63_; 
v_i_boxed_60_ = lean_unbox_usize(v_i_58_);
lean_dec(v_i_58_);
v_stop_boxed_61_ = lean_unbox_usize(v_stop_59_);
lean_dec(v_stop_59_);
v_res_62_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportNameCompletionRequest_spec__0(v_completionPos_56_, v_as_57_, v_i_boxed_60_, v_stop_boxed_61_);
lean_dec_ref(v_as_57_);
lean_dec(v_completionPos_56_);
v_r_63_ = lean_box(v_res_62_);
return v_r_63_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest(lean_object* v_headerStx_85_, lean_object* v_completionPos_86_){
_start:
{
lean_object* v___x_87_; uint8_t v___x_88_; 
v___x_87_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4));
lean_inc(v_headerStx_85_);
v___x_88_ = l_Lean_Syntax_isOfKind(v_headerStx_85_, v___x_87_);
if (v___x_88_ == 0)
{
lean_dec(v_headerStx_85_);
return v___x_88_;
}
else
{
lean_object* v___x_89_; lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_89_ = lean_unsigned_to_nat(0u);
v___x_107_ = l_Lean_Syntax_getArg(v_headerStx_85_, v___x_89_);
v___x_108_ = l_Lean_Syntax_isNone(v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_109_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_107_);
v___x_110_ = l_Lean_Syntax_matchesNull(v___x_107_, v___x_109_);
if (v___x_110_ == 0)
{
lean_dec(v___x_107_);
lean_dec(v_headerStx_85_);
return v___x_110_;
}
else
{
lean_object* v___x_111_; lean_object* v___x_112_; uint8_t v___x_113_; 
v___x_111_ = l_Lean_Syntax_getArg(v___x_107_, v___x_89_);
lean_dec(v___x_107_);
v___x_112_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8));
v___x_113_ = l_Lean_Syntax_isOfKind(v___x_111_, v___x_112_);
if (v___x_113_ == 0)
{
lean_dec(v_headerStx_85_);
return v___x_113_;
}
else
{
goto v___jp_99_;
}
}
}
else
{
lean_dec(v___x_107_);
goto v___jp_99_;
}
v___jp_90_:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v_importsStx_93_; lean_object* v___x_94_; uint8_t v___x_95_; 
v___x_91_ = lean_unsigned_to_nat(2u);
v___x_92_ = l_Lean_Syntax_getArg(v_headerStx_85_, v___x_91_);
lean_dec(v_headerStx_85_);
v_importsStx_93_ = l_Lean_Syntax_getArgs(v___x_92_);
lean_dec(v___x_92_);
v___x_94_ = lean_array_get_size(v_importsStx_93_);
v___x_95_ = lean_nat_dec_lt(v___x_89_, v___x_94_);
if (v___x_95_ == 0)
{
lean_dec_ref(v_importsStx_93_);
return v___x_95_;
}
else
{
if (v___x_95_ == 0)
{
lean_dec_ref(v_importsStx_93_);
return v___x_95_;
}
else
{
size_t v___x_96_; size_t v___x_97_; uint8_t v___x_98_; 
v___x_96_ = ((size_t)0ULL);
v___x_97_ = lean_usize_of_nat(v___x_94_);
v___x_98_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportNameCompletionRequest_spec__0(v_completionPos_86_, v_importsStx_93_, v___x_96_, v___x_97_);
lean_dec_ref(v_importsStx_93_);
return v___x_98_;
}
}
}
v___jp_99_:
{
lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_100_ = lean_unsigned_to_nat(1u);
v___x_101_ = l_Lean_Syntax_getArg(v_headerStx_85_, v___x_100_);
v___x_102_ = l_Lean_Syntax_isNone(v___x_101_);
if (v___x_102_ == 0)
{
uint8_t v___x_103_; 
lean_inc(v___x_101_);
v___x_103_ = l_Lean_Syntax_matchesNull(v___x_101_, v___x_100_);
if (v___x_103_ == 0)
{
lean_dec(v___x_101_);
lean_dec(v_headerStx_85_);
return v___x_103_;
}
else
{
lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_104_ = l_Lean_Syntax_getArg(v___x_101_, v___x_89_);
lean_dec(v___x_101_);
v___x_105_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6));
v___x_106_ = l_Lean_Syntax_isOfKind(v___x_104_, v___x_105_);
if (v___x_106_ == 0)
{
lean_dec(v_headerStx_85_);
return v___x_106_;
}
else
{
goto v___jp_90_;
}
}
}
else
{
lean_dec(v___x_101_);
goto v___jp_90_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___boxed(lean_object* v_headerStx_114_, lean_object* v_completionPos_115_){
_start:
{
uint8_t v_res_116_; lean_object* v_r_117_; 
v_res_116_ = l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest(v_headerStx_114_, v_completionPos_115_);
lean_dec(v_completionPos_115_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__0(lean_object* v_msg_118_){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = lean_unsigned_to_nat(0u);
v___x_120_ = lean_panic_fn_borrowed(v___x_119_, v_msg_118_);
return v___x_120_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__3(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_124_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__2));
v___x_125_ = lean_unsigned_to_nat(14u);
v___x_126_ = lean_unsigned_to_nat(22u);
v___x_127_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__1));
v___x_128_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__0));
v___x_129_ = l_mkPanicMessageWithDecl(v___x_128_, v___x_127_, v___x_126_, v___x_125_, v___x_124_);
return v___x_129_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1(lean_object* v_completionPos_130_, lean_object* v_as_131_, size_t v_i_132_, size_t v_stop_133_){
_start:
{
uint8_t v___x_138_; 
v___x_138_ = lean_usize_dec_eq(v_i_132_, v_stop_133_);
if (v___x_138_ == 0)
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = lean_array_uget_borrowed(v_as_131_, v_i_132_);
v___x_140_ = l_Lean_Syntax_getPos_x3f(v___x_139_, v___x_138_);
if (!lean_is_scalar(v___x_140_))
{
lean_object* v_val_141_; lean_object* v___x_142_; 
v_val_141_ = lean_ctor_get(v___x_140_, 0);
lean_inc(v_val_141_);
lean_dec_ref_known(v___x_140_, 1);
v___x_142_ = l_Lean_Syntax_getTailPos_x3f(v___x_139_, v___x_138_);
if (!lean_is_scalar(v___x_142_))
{
uint8_t v___x_143_; lean_object* v___y_145_; 
v___x_143_ = lean_nat_dec_le(v_val_141_, v_completionPos_130_);
lean_dec(v_val_141_);
if (v___x_143_ == 0)
{
lean_dec_ref_known(v___x_142_, 1);
goto v___jp_134_;
}
else
{
if (!lean_is_scalar(v___x_142_))
{
lean_object* v_val_149_; 
v_val_149_ = lean_ctor_get(v___x_142_, 0);
lean_inc(v_val_149_);
lean_dec_ref_known(v___x_142_, 1);
v___y_145_ = v_val_149_;
goto v___jp_144_;
}
else
{
lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_147_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___closed__3);
v___x_148_ = l_panic___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__0(v___x_147_);
v___y_145_ = v___x_148_;
goto v___jp_144_;
}
}
v___jp_144_:
{
uint8_t v___x_146_; 
v___x_146_ = lean_nat_dec_le(v_completionPos_130_, v___y_145_);
lean_dec(v___y_145_);
if (v___x_146_ == 0)
{
goto v___jp_134_;
}
else
{
return v___x_143_;
}
}
}
else
{
lean_dec(v_val_141_);
goto v___jp_134_;
}
}
else
{
goto v___jp_134_;
}
}
else
{
uint8_t v___x_150_; 
v___x_150_ = 0;
return v___x_150_;
}
v___jp_134_:
{
size_t v___x_135_; size_t v___x_136_; 
v___x_135_ = ((size_t)1ULL);
v___x_136_ = lean_usize_add(v_i_132_, v___x_135_);
v_i_132_ = v___x_136_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1___boxed(lean_object* v_completionPos_151_, lean_object* v_as_152_, lean_object* v_i_153_, lean_object* v_stop_154_){
_start:
{
size_t v_i_boxed_155_; size_t v_stop_boxed_156_; uint8_t v_res_157_; lean_object* v_r_158_; 
v_i_boxed_155_ = lean_unbox_usize(v_i_153_);
lean_dec(v_i_153_);
v_stop_boxed_156_ = lean_unbox_usize(v_stop_154_);
lean_dec(v_stop_154_);
v_res_157_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1(v_completionPos_151_, v_as_152_, v_i_boxed_155_, v_stop_boxed_156_);
lean_dec_ref(v_as_152_);
lean_dec(v_completionPos_151_);
v_r_158_ = lean_box(v_res_157_);
return v_r_158_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__2(lean_object* v_completionPos_159_, lean_object* v_as_160_, size_t v_i_161_, size_t v_stop_162_){
_start:
{
uint8_t v___x_167_; 
v___x_167_ = lean_usize_dec_eq(v_i_161_, v_stop_162_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_168_ = lean_unsigned_to_nat(0u);
v___x_169_ = lean_array_uget_borrowed(v_as_160_, v_i_161_);
v___x_170_ = l_Lean_Syntax_getArgs(v___x_169_);
v___x_171_ = lean_array_get_size(v___x_170_);
v___x_172_ = lean_nat_dec_lt(v___x_168_, v___x_171_);
if (v___x_172_ == 0)
{
lean_dec_ref(v___x_170_);
goto v___jp_163_;
}
else
{
if (v___x_172_ == 0)
{
lean_dec_ref(v___x_170_);
goto v___jp_163_;
}
else
{
size_t v___x_173_; size_t v___x_174_; uint8_t v___x_175_; 
v___x_173_ = ((size_t)0ULL);
v___x_174_ = lean_usize_of_nat(v___x_171_);
v___x_175_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__1(v_completionPos_159_, v___x_170_, v___x_173_, v___x_174_);
lean_dec_ref(v___x_170_);
if (v___x_175_ == 0)
{
goto v___jp_163_;
}
else
{
return v___x_175_;
}
}
}
}
else
{
uint8_t v___x_176_; 
v___x_176_ = 0;
return v___x_176_;
}
v___jp_163_:
{
size_t v___x_164_; size_t v___x_165_; 
v___x_164_ = ((size_t)1ULL);
v___x_165_ = lean_usize_add(v_i_161_, v___x_164_);
v_i_161_ = v___x_165_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__2___boxed(lean_object* v_completionPos_177_, lean_object* v_as_178_, lean_object* v_i_179_, lean_object* v_stop_180_){
_start:
{
size_t v_i_boxed_181_; size_t v_stop_boxed_182_; uint8_t v_res_183_; lean_object* v_r_184_; 
v_i_boxed_181_ = lean_unbox_usize(v_i_179_);
lean_dec(v_i_179_);
v_stop_boxed_182_ = lean_unbox_usize(v_stop_180_);
lean_dec(v_stop_180_);
v_res_183_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__2(v_completionPos_177_, v_as_178_, v_i_boxed_181_, v_stop_boxed_182_);
lean_dec_ref(v_as_178_);
lean_dec(v_completionPos_177_);
v_r_184_ = lean_box(v_res_183_);
return v_r_184_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest(lean_object* v_headerStx_185_, lean_object* v_completionPos_186_){
_start:
{
lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4));
lean_inc(v_headerStx_185_);
v___x_188_ = l_Lean_Syntax_isOfKind(v_headerStx_185_, v___x_187_);
if (v___x_188_ == 0)
{
lean_dec(v_headerStx_185_);
return v___x_188_;
}
else
{
lean_object* v___x_189_; lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_189_ = lean_unsigned_to_nat(0u);
v___x_208_ = l_Lean_Syntax_getArg(v_headerStx_185_, v___x_189_);
v___x_209_ = l_Lean_Syntax_isNone(v___x_208_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; uint8_t v___x_211_; 
v___x_210_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_208_);
v___x_211_ = l_Lean_Syntax_matchesNull(v___x_208_, v___x_210_);
if (v___x_211_ == 0)
{
lean_dec(v___x_208_);
lean_dec(v_headerStx_185_);
return v___x_211_;
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; uint8_t v___x_214_; 
v___x_212_ = l_Lean_Syntax_getArg(v___x_208_, v___x_189_);
lean_dec(v___x_208_);
v___x_213_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8));
v___x_214_ = l_Lean_Syntax_isOfKind(v___x_212_, v___x_213_);
if (v___x_214_ == 0)
{
lean_dec(v_headerStx_185_);
return v___x_214_;
}
else
{
goto v___jp_200_;
}
}
}
else
{
lean_dec(v___x_208_);
goto v___jp_200_;
}
v___jp_190_:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v_importsStx_193_; lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_191_ = lean_unsigned_to_nat(2u);
v___x_192_ = l_Lean_Syntax_getArg(v_headerStx_185_, v___x_191_);
lean_dec(v_headerStx_185_);
v_importsStx_193_ = l_Lean_Syntax_getArgs(v___x_192_);
lean_dec(v___x_192_);
v___x_194_ = lean_array_get_size(v_importsStx_193_);
v___x_195_ = lean_nat_dec_lt(v___x_189_, v___x_194_);
if (v___x_195_ == 0)
{
lean_dec_ref(v_importsStx_193_);
return v___x_188_;
}
else
{
if (v___x_195_ == 0)
{
lean_dec_ref(v_importsStx_193_);
return v___x_188_;
}
else
{
size_t v___x_196_; size_t v___x_197_; uint8_t v___x_198_; 
v___x_196_ = ((size_t)0ULL);
v___x_197_ = lean_usize_of_nat(v___x_194_);
v___x_198_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest_spec__2(v_completionPos_186_, v_importsStx_193_, v___x_196_, v___x_197_);
lean_dec_ref(v_importsStx_193_);
if (v___x_198_ == 0)
{
return v___x_188_;
}
else
{
uint8_t v___x_199_; 
v___x_199_ = 0;
return v___x_199_;
}
}
}
}
v___jp_200_:
{
lean_object* v___x_201_; lean_object* v___x_202_; uint8_t v___x_203_; 
v___x_201_ = lean_unsigned_to_nat(1u);
v___x_202_ = l_Lean_Syntax_getArg(v_headerStx_185_, v___x_201_);
v___x_203_ = l_Lean_Syntax_isNone(v___x_202_);
if (v___x_203_ == 0)
{
uint8_t v___x_204_; 
lean_inc(v___x_202_);
v___x_204_ = l_Lean_Syntax_matchesNull(v___x_202_, v___x_201_);
if (v___x_204_ == 0)
{
lean_dec(v___x_202_);
lean_dec(v_headerStx_185_);
return v___x_204_;
}
else
{
lean_object* v___x_205_; lean_object* v___x_206_; uint8_t v___x_207_; 
v___x_205_ = l_Lean_Syntax_getArg(v___x_202_, v___x_189_);
lean_dec(v___x_202_);
v___x_206_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6));
v___x_207_ = l_Lean_Syntax_isOfKind(v___x_205_, v___x_206_);
if (v___x_207_ == 0)
{
lean_dec(v_headerStx_185_);
return v___x_207_;
}
else
{
goto v___jp_190_;
}
}
}
else
{
lean_dec(v___x_202_);
goto v___jp_190_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest___boxed(lean_object* v_headerStx_215_, lean_object* v_completionPos_216_){
_start:
{
uint8_t v_res_217_; lean_object* v_r_218_; 
v_res_217_ = l_Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest(v_headerStx_215_, v_completionPos_216_);
lean_dec(v_completionPos_216_);
v_r_218_ = lean_box(v_res_217_);
return v_r_218_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(lean_object* v_msg_219_){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_220_ = lean_box(0);
v___x_221_ = lean_panic_fn_borrowed(v___x_220_, v_msg_219_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg(lean_object* v_as_222_, size_t v_lo_223_, size_t v_hi_224_, size_t v_i_225_, size_t v_k_226_){
_start:
{
lean_object* v___y_228_; uint8_t v___x_240_; 
v___x_240_ = lean_usize_dec_lt(v_k_226_, v_hi_224_);
if (v___x_240_ == 0)
{
uint8_t v___x_241_; 
v___x_241_ = lean_usize_dec_eq(v_lo_223_, v_hi_224_);
if (v___x_241_ == 0)
{
lean_object* v_as_242_; uint8_t v___x_243_; 
v_as_242_ = lean_array_uswap(v_as_222_, v_i_225_, v_hi_224_);
v___x_243_ = lean_usize_dec_le(v_hi_224_, v_i_225_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; size_t v___x_245_; size_t v___x_246_; 
v___x_244_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg(v_as_242_, v_lo_223_, v_i_225_, v_lo_223_, v_lo_223_);
v___x_245_ = ((size_t)1ULL);
v___x_246_ = lean_usize_add(v_i_225_, v___x_245_);
v_as_222_ = v___x_244_;
v_lo_223_ = v___x_246_;
v_i_225_ = v___x_246_;
v_k_226_ = v___x_246_;
goto _start;
}
else
{
return v_as_242_;
}
}
else
{
return v_as_222_;
}
}
else
{
uint8_t v___x_248_; 
v___x_248_ = lean_usize_dec_eq(v_k_226_, v_lo_223_);
if (v___x_248_ == 0)
{
v___y_228_ = v_as_222_;
goto v___jp_227_;
}
else
{
size_t v___x_249_; size_t v___x_250_; size_t v___x_251_; size_t v_mid_252_; lean_object* v___y_254_; lean_object* v___y_260_; lean_object* v___x_265_; lean_object* v___x_266_; uint8_t v___x_267_; 
v___x_249_ = lean_usize_sub(v_hi_224_, v_lo_223_);
v___x_250_ = ((size_t)1ULL);
v___x_251_ = lean_usize_shift_right(v___x_249_, v___x_250_);
v_mid_252_ = lean_usize_add(v_lo_223_, v___x_251_);
v___x_265_ = lean_array_uget_borrowed(v_as_222_, v_mid_252_);
v___x_266_ = lean_array_uget_borrowed(v_as_222_, v_lo_223_);
v___x_267_ = l_Lean_Name_quickLt(v___x_265_, v___x_266_);
if (v___x_267_ == 0)
{
v___y_260_ = v_as_222_;
goto v___jp_259_;
}
else
{
lean_object* v___x_268_; 
v___x_268_ = lean_array_uswap(v_as_222_, v_lo_223_, v_mid_252_);
v___y_260_ = v___x_268_;
goto v___jp_259_;
}
v___jp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_255_ = lean_array_uget_borrowed(v___y_254_, v_mid_252_);
v___x_256_ = lean_array_uget_borrowed(v___y_254_, v_hi_224_);
v___x_257_ = l_Lean_Name_quickLt(v___x_255_, v___x_256_);
if (v___x_257_ == 0)
{
v___y_228_ = v___y_254_;
goto v___jp_227_;
}
else
{
lean_object* v___x_258_; 
v___x_258_ = lean_array_uswap(v___y_254_, v_mid_252_, v_hi_224_);
v___y_228_ = v___x_258_;
goto v___jp_227_;
}
}
v___jp_259_:
{
lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_261_ = lean_array_uget_borrowed(v___y_260_, v_hi_224_);
v___x_262_ = lean_array_uget_borrowed(v___y_260_, v_lo_223_);
v___x_263_ = l_Lean_Name_quickLt(v___x_261_, v___x_262_);
if (v___x_263_ == 0)
{
v___y_254_ = v___y_260_;
goto v___jp_253_;
}
else
{
lean_object* v___x_264_; 
v___x_264_ = lean_array_uswap(v___y_260_, v_lo_223_, v_hi_224_);
v___y_254_ = v___x_264_;
goto v___jp_253_;
}
}
}
}
v___jp_227_:
{
lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_229_ = lean_array_uget_borrowed(v___y_228_, v_k_226_);
v___x_230_ = lean_array_uget_borrowed(v___y_228_, v_hi_224_);
v___x_231_ = l_Lean_Name_quickLt(v___x_229_, v___x_230_);
if (v___x_231_ == 0)
{
size_t v___x_232_; size_t v___x_233_; 
v___x_232_ = ((size_t)1ULL);
v___x_233_ = lean_usize_add(v_k_226_, v___x_232_);
v_as_222_ = v___y_228_;
v_k_226_ = v___x_233_;
goto _start;
}
else
{
lean_object* v___x_235_; size_t v___x_236_; size_t v___x_237_; size_t v___x_238_; 
v___x_235_ = lean_array_uswap(v___y_228_, v_i_225_, v_k_226_);
v___x_236_ = ((size_t)1ULL);
v___x_237_ = lean_usize_add(v_i_225_, v___x_236_);
v___x_238_ = lean_usize_add(v_k_226_, v___x_236_);
v_as_222_ = v___x_235_;
v_i_225_ = v___x_237_;
v_k_226_ = v___x_238_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg___boxed(lean_object* v_as_269_, lean_object* v_lo_270_, lean_object* v_hi_271_, lean_object* v_i_272_, lean_object* v_k_273_){
_start:
{
size_t v_lo_boxed_274_; size_t v_hi_boxed_275_; size_t v_i_boxed_276_; size_t v_k_boxed_277_; lean_object* v_res_278_; 
v_lo_boxed_274_ = lean_unbox_usize(v_lo_270_);
lean_dec(v_lo_270_);
v_hi_boxed_275_ = lean_unbox_usize(v_hi_271_);
lean_dec(v_hi_271_);
v_i_boxed_276_ = lean_unbox_usize(v_i_272_);
lean_dec(v_i_272_);
v_k_boxed_277_ = lean_unbox_usize(v_k_273_);
lean_dec(v_k_273_);
v_res_278_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg(v_as_269_, v_lo_boxed_274_, v_hi_boxed_275_, v_i_boxed_276_, v_k_boxed_277_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__5(uint8_t v___x_279_, lean_object* v_snd_280_, lean_object* v_as_281_, size_t v_i_282_, size_t v_stop_283_, lean_object* v_b_284_){
_start:
{
lean_object* v___y_286_; uint8_t v___x_290_; 
v___x_290_ = lean_usize_dec_eq(v_i_282_, v_stop_283_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_291_ = lean_array_uget_borrowed(v_as_281_, v_i_282_);
lean_inc(v___x_291_);
v___x_292_ = l_Lean_Name_toString(v___x_291_, v___x_279_);
v___x_293_ = lean_string_utf8_byte_size(v___x_292_);
v___x_294_ = lean_string_utf8_byte_size(v_snd_280_);
v___x_295_ = lean_nat_dec_le(v___x_294_, v___x_293_);
if (v___x_295_ == 0)
{
lean_dec_ref(v___x_292_);
v___y_286_ = v_b_284_;
goto v___jp_285_;
}
else
{
lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_297_ = lean_string_memcmp(v___x_292_, v_snd_280_, v___x_296_, v___x_296_, v___x_294_);
lean_dec_ref(v___x_292_);
if (v___x_297_ == 0)
{
v___y_286_ = v_b_284_;
goto v___jp_285_;
}
else
{
lean_object* v___x_298_; 
lean_inc(v___x_291_);
v___x_298_ = lean_array_push(v_b_284_, v___x_291_);
v___y_286_ = v___x_298_;
goto v___jp_285_;
}
}
}
else
{
return v_b_284_;
}
v___jp_285_:
{
size_t v___x_287_; size_t v___x_288_; 
v___x_287_ = ((size_t)1ULL);
v___x_288_ = lean_usize_add(v_i_282_, v___x_287_);
v_i_282_ = v___x_288_;
v_b_284_ = v___y_286_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__5___boxed(lean_object* v___x_299_, lean_object* v_snd_300_, lean_object* v_as_301_, lean_object* v_i_302_, lean_object* v_stop_303_, lean_object* v_b_304_){
_start:
{
uint8_t v___x_2651__boxed_305_; size_t v_i_boxed_306_; size_t v_stop_boxed_307_; lean_object* v_res_308_; 
v___x_2651__boxed_305_ = lean_unbox(v___x_299_);
v_i_boxed_306_ = lean_unbox_usize(v_i_302_);
lean_dec(v_i_302_);
v_stop_boxed_307_ = lean_unbox_usize(v_stop_303_);
lean_dec(v_stop_303_);
v_res_308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__5(v___x_2651__boxed_305_, v_snd_300_, v_as_301_, v_i_boxed_306_, v_stop_boxed_307_, v_b_304_);
lean_dec_ref(v_as_301_);
lean_dec_ref(v_snd_300_);
return v_res_308_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3(void){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_312_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__2));
v___x_313_ = lean_unsigned_to_nat(10u);
v___x_314_ = lean_unsigned_to_nat(60u);
v___x_315_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__1));
v___x_316_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__0));
v___x_317_ = l_mkPanicMessageWithDecl(v___x_316_, v___x_315_, v___x_314_, v___x_313_, v___x_312_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0(lean_object* v_a_321_, lean_object* v___x_322_, lean_object* v___x_323_, lean_object* v_completionPos_324_, lean_object* v___x_325_, lean_object* v___x_326_, lean_object* v___x_327_, lean_object* v___x_328_, lean_object* v_x_329_){
_start:
{
lean_object* v___x_386_; uint8_t v___x_387_; 
v___x_386_ = l_Lean_Syntax_getArg(v_a_321_, v___x_325_);
v___x_387_ = l_Lean_Syntax_isNone(v___x_386_);
if (v___x_387_ == 0)
{
uint8_t v___x_388_; 
lean_inc(v___x_386_);
v___x_388_ = l_Lean_Syntax_matchesNull(v___x_386_, v___x_325_);
if (v___x_388_ == 0)
{
lean_object* v___x_389_; lean_object* v___x_390_; 
lean_dec(v___x_386_);
lean_dec_ref(v___x_328_);
lean_dec_ref(v___x_327_);
lean_dec_ref(v___x_326_);
v___x_389_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3);
v___x_390_ = l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(v___x_389_);
return v___x_390_;
}
else
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; uint8_t v___x_394_; 
v___x_391_ = l_Lean_Syntax_getArg(v___x_386_, v___x_323_);
lean_dec(v___x_386_);
v___x_392_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__6));
lean_inc_ref(v___x_328_);
lean_inc_ref(v___x_327_);
lean_inc_ref(v___x_326_);
v___x_393_ = l_Lean_Name_mkStr4(v___x_326_, v___x_327_, v___x_328_, v___x_392_);
v___x_394_ = l_Lean_Syntax_isOfKind(v___x_391_, v___x_393_);
lean_dec(v___x_393_);
if (v___x_394_ == 0)
{
lean_object* v___x_395_; lean_object* v___x_396_; 
lean_dec_ref(v___x_328_);
lean_dec_ref(v___x_327_);
lean_dec_ref(v___x_326_);
v___x_395_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3);
v___x_396_ = l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(v___x_395_);
return v___x_396_;
}
else
{
goto v___jp_373_;
}
}
}
else
{
lean_dec(v___x_386_);
goto v___jp_373_;
}
v___jp_330_:
{
lean_object* v___x_331_; lean_object* v_importId_332_; lean_object* v___x_333_; lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_331_ = lean_unsigned_to_nat(4u);
v_importId_332_ = l_Lean_Syntax_getArg(v_a_321_, v___x_331_);
v___x_333_ = lean_unsigned_to_nat(5u);
v___x_334_ = l_Lean_Syntax_getArg(v_a_321_, v___x_333_);
v___x_335_ = l_Lean_Syntax_isNone(v___x_334_);
if (v___x_335_ == 0)
{
uint8_t v___x_336_; 
lean_inc(v___x_334_);
v___x_336_ = l_Lean_Syntax_matchesNull(v___x_334_, v___x_322_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; lean_object* v___x_338_; 
lean_dec(v___x_334_);
lean_dec(v_importId_332_);
v___x_337_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3);
v___x_338_ = l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(v___x_337_);
return v___x_338_;
}
else
{
lean_object* v_trailingDotTk_x3f_339_; lean_object* v___x_340_; 
v_trailingDotTk_x3f_339_ = l_Lean_Syntax_getArg(v___x_334_, v___x_323_);
lean_dec(v___x_334_);
v___x_340_ = l_Lean_Syntax_getTailPos_x3f(v_trailingDotTk_x3f_339_, v___x_335_);
lean_dec(v_trailingDotTk_x3f_339_);
if (!lean_is_scalar(v___x_340_))
{
lean_object* v_val_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_354_; 
v_val_342_ = lean_ctor_get(v___x_340_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_354_ == 0)
{
v___x_344_ = v___x_340_;
v_isShared_345_ = v_isSharedCheck_354_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_val_342_);
lean_dec(v___x_340_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_354_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
uint8_t v_decide_346_; 
v_decide_346_ = lean_nat_dec_eq(v_val_342_, v_completionPos_324_);
lean_dec(v_val_342_);
if (v_decide_346_ == 0)
{
lean_object* v___x_347_; 
lean_del_object(v___x_344_);
lean_dec(v_importId_332_);
v___x_347_ = lean_box(0);
return v___x_347_;
}
else
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_352_; 
v___x_348_ = l_Lean_TSyntax_getId(v_importId_332_);
lean_dec(v_importId_332_);
v___x_349_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__4));
v___x_350_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_348_);
lean_ctor_set(v___x_350_, 1, v___x_349_);
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 0, v___x_350_);
v___x_352_ = v___x_344_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v___x_350_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
}
}
else
{
lean_object* v___x_341_; 
lean_dec(v_importId_332_);
v___x_341_ = lean_box(0);
return v___x_341_;
}
}
}
else
{
uint8_t v___x_355_; lean_object* v___x_356_; 
lean_dec(v___x_334_);
v___x_355_ = 0;
v___x_356_ = l_Lean_Syntax_getTailPos_x3f(v_importId_332_, v___x_355_);
if (!lean_is_scalar(v___x_356_))
{
lean_object* v_val_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_372_; 
v_val_358_ = lean_ctor_get(v___x_356_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_372_ == 0)
{
v___x_360_ = v___x_356_;
v_isShared_361_ = v_isSharedCheck_372_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_val_358_);
lean_dec(v___x_356_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_372_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
uint8_t v_decide_362_; 
v_decide_362_ = lean_nat_dec_eq(v_val_358_, v_completionPos_324_);
lean_dec(v_val_358_);
if (v_decide_362_ == 0)
{
lean_object* v___x_363_; 
lean_del_object(v___x_360_);
lean_dec(v_importId_332_);
v___x_363_ = lean_box(0);
return v___x_363_;
}
else
{
lean_object* v___x_364_; 
v___x_364_ = l_Lean_TSyntax_getId(v_importId_332_);
lean_dec(v_importId_332_);
if (lean_obj_tag(v___x_364_) == 1)
{
lean_object* v_pre_365_; lean_object* v_str_366_; lean_object* v___x_367_; lean_object* v___x_369_; 
v_pre_365_ = lean_ctor_get(v___x_364_, 0);
lean_inc(v_pre_365_);
v_str_366_ = lean_ctor_get(v___x_364_, 1);
lean_inc_ref(v_str_366_);
lean_dec_ref_known(v___x_364_, 2);
v___x_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_367_, 0, v_pre_365_);
lean_ctor_set(v___x_367_, 1, v_str_366_);
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 0, v___x_367_);
v___x_369_ = v___x_360_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v___x_367_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
return v___x_369_;
}
}
else
{
lean_object* v___x_371_; 
lean_dec(v___x_364_);
lean_del_object(v___x_360_);
v___x_371_ = lean_box(0);
return v___x_371_;
}
}
}
}
else
{
lean_object* v___x_357_; 
lean_dec(v_importId_332_);
v___x_357_ = lean_box(0);
return v___x_357_;
}
}
}
v___jp_373_:
{
lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_374_ = lean_unsigned_to_nat(3u);
v___x_375_ = l_Lean_Syntax_getArg(v_a_321_, v___x_374_);
v___x_376_ = l_Lean_Syntax_isNone(v___x_375_);
if (v___x_376_ == 0)
{
uint8_t v___x_377_; 
lean_inc(v___x_375_);
v___x_377_ = l_Lean_Syntax_matchesNull(v___x_375_, v___x_325_);
if (v___x_377_ == 0)
{
lean_object* v___x_378_; lean_object* v___x_379_; 
lean_dec(v___x_375_);
lean_dec_ref(v___x_328_);
lean_dec_ref(v___x_327_);
lean_dec_ref(v___x_326_);
v___x_378_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3);
v___x_379_ = l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(v___x_378_);
return v___x_379_;
}
else
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_380_ = l_Lean_Syntax_getArg(v___x_375_, v___x_323_);
lean_dec(v___x_375_);
v___x_381_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__5));
v___x_382_ = l_Lean_Name_mkStr4(v___x_326_, v___x_327_, v___x_328_, v___x_381_);
v___x_383_ = l_Lean_Syntax_isOfKind(v___x_380_, v___x_382_);
lean_dec(v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3);
v___x_385_ = l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(v___x_384_);
return v___x_385_;
}
else
{
goto v___jp_330_;
}
}
}
else
{
lean_dec(v___x_375_);
lean_dec_ref(v___x_328_);
lean_dec_ref(v___x_327_);
lean_dec_ref(v___x_326_);
goto v___jp_330_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___boxed(lean_object* v_a_397_, lean_object* v___x_398_, lean_object* v___x_399_, lean_object* v_completionPos_400_, lean_object* v___x_401_, lean_object* v___x_402_, lean_object* v___x_403_, lean_object* v___x_404_, lean_object* v_x_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0(v_a_397_, v___x_398_, v___x_399_, v_completionPos_400_, v___x_401_, v___x_402_, v___x_403_, v___x_404_, v_x_405_);
lean_dec(v___x_401_);
lean_dec(v_completionPos_400_);
lean_dec(v___x_399_);
lean_dec(v___x_398_);
lean_dec(v_a_397_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3(lean_object* v_completionPos_422_, lean_object* v_as_423_, size_t v_sz_424_, size_t v_i_425_, lean_object* v_b_426_){
_start:
{
uint8_t v___x_427_; 
v___x_427_ = lean_usize_dec_lt(v_i_425_, v_sz_424_);
if (v___x_427_ == 0)
{
lean_inc_ref(v_b_426_);
return v_b_426_;
}
else
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___y_431_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v_a_441_; uint8_t v___x_442_; 
v___x_428_ = lean_box(0);
v___x_429_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__0));
v___x_437_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__0));
v___x_438_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__1));
v___x_439_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__2));
v___x_440_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__2));
v_a_441_ = lean_array_uget_borrowed(v_as_423_, v_i_425_);
lean_inc(v_a_441_);
v___x_442_ = l_Lean_Syntax_isOfKind(v_a_441_, v___x_440_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_443_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3);
v___x_444_ = l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(v___x_443_);
v___y_431_ = v___x_444_;
goto v___jp_430_;
}
else
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_445_ = lean_unsigned_to_nat(2u);
v___x_446_ = lean_unsigned_to_nat(0u);
v___x_447_ = lean_unsigned_to_nat(1u);
v___x_448_ = l_Lean_Syntax_getArg(v_a_441_, v___x_446_);
v___x_449_ = l_Lean_Syntax_isNone(v___x_448_);
if (v___x_449_ == 0)
{
uint8_t v___x_450_; 
lean_inc(v___x_448_);
v___x_450_ = l_Lean_Syntax_matchesNull(v___x_448_, v___x_447_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; lean_object* v___x_452_; 
lean_dec(v___x_448_);
v___x_451_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3);
v___x_452_ = l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(v___x_451_);
v___y_431_ = v___x_452_;
goto v___jp_430_;
}
else
{
lean_object* v___x_453_; lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_453_ = l_Lean_Syntax_getArg(v___x_448_, v___x_446_);
lean_dec(v___x_448_);
v___x_454_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__4));
v___x_455_ = l_Lean_Syntax_isOfKind(v___x_453_, v___x_454_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; lean_object* v___x_457_; 
v___x_456_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__3);
v___x_457_ = l_panic___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__2(v___x_456_);
v___y_431_ = v___x_457_;
goto v___jp_430_;
}
else
{
lean_object* v___x_458_; 
v___x_458_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0(v_a_441_, v___x_445_, v___x_446_, v_completionPos_422_, v___x_447_, v___x_437_, v___x_438_, v___x_439_, v___x_428_);
v___y_431_ = v___x_458_;
goto v___jp_430_;
}
}
}
else
{
lean_object* v___x_459_; 
lean_dec(v___x_448_);
v___x_459_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0(v_a_441_, v___x_445_, v___x_446_, v_completionPos_422_, v___x_447_, v___x_437_, v___x_438_, v___x_439_, v___x_428_);
v___y_431_ = v___x_459_;
goto v___jp_430_;
}
}
v___jp_430_:
{
if (!lean_is_scalar(v___y_431_))
{
lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_435_, 0, v___y_431_);
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v___x_428_);
return v___x_436_;
}
else
{
size_t v___x_432_; size_t v___x_433_; 
v___x_432_ = ((size_t)1ULL);
v___x_433_ = lean_usize_add(v_i_425_, v___x_432_);
v_i_425_ = v___x_433_;
v_b_426_ = v___x_429_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___boxed(lean_object* v_completionPos_460_, lean_object* v_as_461_, lean_object* v_sz_462_, lean_object* v_i_463_, lean_object* v_b_464_){
_start:
{
size_t v_sz_boxed_465_; size_t v_i_boxed_466_; lean_object* v_res_467_; 
v_sz_boxed_465_ = lean_unbox_usize(v_sz_462_);
lean_dec(v_sz_462_);
v_i_boxed_466_ = lean_unbox_usize(v_i_463_);
lean_dec(v_i_463_);
v_res_467_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3(v_completionPos_460_, v_as_461_, v_sz_boxed_465_, v_i_boxed_466_, v_b_464_);
lean_dec_ref(v_b_464_);
lean_dec_ref(v_as_461_);
lean_dec(v_completionPos_460_);
return v_res_467_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__4(lean_object* v_fst_468_, size_t v_sz_469_, size_t v_i_470_, lean_object* v_bs_471_){
_start:
{
uint8_t v___x_472_; 
v___x_472_ = lean_usize_dec_lt(v_i_470_, v_sz_469_);
if (v___x_472_ == 0)
{
return v_bs_471_;
}
else
{
lean_object* v_v_473_; lean_object* v___x_474_; lean_object* v_bs_x27_475_; lean_object* v___x_476_; lean_object* v___x_477_; size_t v___x_478_; size_t v___x_479_; lean_object* v___x_480_; 
v_v_473_ = lean_array_uget(v_bs_471_, v_i_470_);
v___x_474_ = lean_unsigned_to_nat(0u);
v_bs_x27_475_ = lean_array_uset(v_bs_471_, v_i_470_, v___x_474_);
v___x_476_ = lean_box(0);
v___x_477_ = l_Lean_Name_replacePrefix(v_v_473_, v_fst_468_, v___x_476_);
v___x_478_ = ((size_t)1ULL);
v___x_479_ = lean_usize_add(v_i_470_, v___x_478_);
v___x_480_ = lean_array_uset(v_bs_x27_475_, v_i_470_, v___x_477_);
v_i_470_ = v___x_479_;
v_bs_471_ = v___x_480_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__4___boxed(lean_object* v_fst_482_, lean_object* v_sz_483_, lean_object* v_i_484_, lean_object* v_bs_485_){
_start:
{
size_t v_sz_boxed_486_; size_t v_i_boxed_487_; lean_object* v_res_488_; 
v_sz_boxed_486_ = lean_unbox_usize(v_sz_483_);
lean_dec(v_sz_483_);
v_i_boxed_487_ = lean_unbox_usize(v_i_484_);
lean_dec(v_i_484_);
v_res_488_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__4(v_fst_482_, v_sz_boxed_486_, v_i_boxed_487_, v_bs_485_);
lean_dec(v_fst_482_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__1(lean_object* v_as_489_, size_t v_i_490_, size_t v_stop_491_, lean_object* v_b_492_){
_start:
{
lean_object* v___y_494_; uint8_t v___x_498_; 
v___x_498_ = lean_usize_dec_eq(v_i_490_, v_stop_491_);
if (v___x_498_ == 0)
{
lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_499_ = lean_array_uget_borrowed(v_as_489_, v_i_490_);
v___x_500_ = l_Lean_Name_isAnonymous(v___x_499_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; 
lean_inc(v___x_499_);
v___x_501_ = lean_array_push(v_b_492_, v___x_499_);
v___y_494_ = v___x_501_;
goto v___jp_493_;
}
else
{
v___y_494_ = v_b_492_;
goto v___jp_493_;
}
}
else
{
return v_b_492_;
}
v___jp_493_:
{
size_t v___x_495_; size_t v___x_496_; 
v___x_495_ = ((size_t)1ULL);
v___x_496_ = lean_usize_add(v_i_490_, v___x_495_);
v_i_490_ = v___x_496_;
v_b_492_ = v___y_494_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__1___boxed(lean_object* v_as_502_, lean_object* v_i_503_, lean_object* v_stop_504_, lean_object* v_b_505_){
_start:
{
size_t v_i_boxed_506_; size_t v_stop_boxed_507_; lean_object* v_res_508_; 
v_i_boxed_506_ = lean_unbox_usize(v_i_503_);
lean_dec(v_i_503_);
v_stop_boxed_507_ = lean_unbox_usize(v_stop_504_);
lean_dec(v_stop_504_);
v_res_508_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__1(v_as_502_, v_i_boxed_506_, v_stop_boxed_507_, v_b_505_);
lean_dec_ref(v_as_502_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computePartialImportCompletions(lean_object* v_headerStx_512_, lean_object* v_completionPos_513_, lean_object* v_availableImports_514_){
_start:
{
lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___x_537_; uint8_t v___x_538_; 
v___x_537_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__4));
lean_inc(v_headerStx_512_);
v___x_538_ = l_Lean_Syntax_isOfKind(v_headerStx_512_, v___x_537_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; 
lean_dec_ref(v_availableImports_514_);
lean_dec(v_headerStx_512_);
v___x_539_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
return v___x_539_;
}
else
{
lean_object* v___x_540_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_559_; lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_540_ = lean_unsigned_to_nat(0u);
v___x_590_ = l_Lean_Syntax_getArg(v_headerStx_512_, v___x_540_);
v___x_591_ = l_Lean_Syntax_isNone(v___x_590_);
if (v___x_591_ == 0)
{
lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_592_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_590_);
v___x_593_ = l_Lean_Syntax_matchesNull(v___x_590_, v___x_592_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; 
lean_dec(v___x_590_);
lean_dec_ref(v_availableImports_514_);
lean_dec(v_headerStx_512_);
v___x_594_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
return v___x_594_;
}
else
{
lean_object* v___x_595_; lean_object* v___x_596_; uint8_t v___x_597_; 
v___x_595_ = l_Lean_Syntax_getArg(v___x_590_, v___x_540_);
lean_dec(v___x_590_);
v___x_596_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__8));
v___x_597_ = l_Lean_Syntax_isOfKind(v___x_595_, v___x_596_);
if (v___x_597_ == 0)
{
lean_object* v___x_598_; 
lean_dec_ref(v_availableImports_514_);
lean_dec(v_headerStx_512_);
v___x_598_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
return v___x_598_;
}
else
{
goto v___jp_580_;
}
}
}
else
{
lean_dec(v___x_590_);
goto v___jp_580_;
}
v___jp_541_:
{
lean_object* v___x_544_; uint8_t v___x_545_; 
v___x_544_ = lean_array_get_size(v___y_543_);
v___x_545_ = lean_nat_dec_eq(v___x_544_, v___x_540_);
if (v___x_545_ == 0)
{
lean_object* v___x_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v___x_546_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__1));
v___x_547_ = lean_nat_sub(v___x_544_, v___y_542_);
v___x_548_ = lean_nat_dec_le(v___x_540_, v___x_547_);
if (v___x_548_ == 0)
{
lean_inc(v___x_547_);
v___y_531_ = v___x_546_;
v___y_532_ = v___x_544_;
v___y_533_ = v___y_543_;
v___y_534_ = v___x_547_;
v___y_535_ = v___x_547_;
goto v___jp_530_;
}
else
{
v___y_531_ = v___x_546_;
v___y_532_ = v___x_544_;
v___y_533_ = v___y_543_;
v___y_534_ = v___x_547_;
v___y_535_ = v___x_540_;
goto v___jp_530_;
}
}
else
{
return v___y_543_;
}
}
v___jp_549_:
{
lean_object* v___x_552_; lean_object* v___x_553_; uint8_t v___x_554_; 
v___x_552_ = lean_array_get_size(v___y_551_);
v___x_553_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
v___x_554_ = lean_nat_dec_lt(v___x_540_, v___x_552_);
if (v___x_554_ == 0)
{
lean_dec_ref(v___y_551_);
v___y_542_ = v___y_550_;
v___y_543_ = v___x_553_;
goto v___jp_541_;
}
else
{
size_t v___x_555_; size_t v___x_556_; lean_object* v___x_557_; 
v___x_555_ = ((size_t)0ULL);
v___x_556_ = lean_usize_of_nat(v___x_552_);
v___x_557_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__1(v___y_551_, v___x_555_, v___x_556_, v___x_553_);
lean_dec_ref(v___y_551_);
v___y_542_ = v___y_550_;
v___y_543_ = v___x_557_;
goto v___jp_541_;
}
}
v___jp_558_:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v_importsStx_562_; lean_object* v___x_563_; size_t v_sz_564_; size_t v___x_565_; lean_object* v___x_566_; lean_object* v_fst_567_; 
v___x_560_ = lean_unsigned_to_nat(2u);
v___x_561_ = l_Lean_Syntax_getArg(v_headerStx_512_, v___x_560_);
lean_dec(v_headerStx_512_);
v_importsStx_562_ = l_Lean_Syntax_getArgs(v___x_561_);
lean_dec(v___x_561_);
v___x_563_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___closed__0));
v_sz_564_ = lean_array_size(v_importsStx_562_);
v___x_565_ = ((size_t)0ULL);
v___x_566_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3(v_completionPos_513_, v_importsStx_562_, v_sz_564_, v___x_565_, v___x_563_);
lean_dec_ref(v_importsStx_562_);
v_fst_567_ = lean_ctor_get(v___x_566_, 0);
lean_inc(v_fst_567_);
lean_dec_ref(v___x_566_);
if (!lean_is_scalar(v_fst_567_))
{
lean_object* v_val_568_; 
v_val_568_ = lean_ctor_get(v_fst_567_, 0);
lean_inc(v_val_568_);
lean_dec_ref_known(v_fst_567_, 1);
if (lean_obj_tag(v_val_568_) == 1)
{
lean_object* v_val_569_; lean_object* v_fst_570_; lean_object* v_snd_571_; lean_object* v___x_572_; size_t v_sz_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; uint8_t v___x_577_; 
v_val_569_ = lean_ctor_get(v_val_568_, 0);
lean_inc(v_val_569_);
lean_dec_ref_known(v_val_568_, 1);
v_fst_570_ = lean_ctor_get(v_val_569_, 0);
lean_inc(v_fst_570_);
v_snd_571_ = lean_ctor_get(v_val_569_, 1);
lean_inc(v_snd_571_);
lean_dec(v_val_569_);
v___x_572_ = l_Lean_NameTrie_matchingToArray___redArg(v_availableImports_514_, v_fst_570_);
v_sz_573_ = lean_array_size(v___x_572_);
v___x_574_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__4(v_fst_570_, v_sz_573_, v___x_565_, v___x_572_);
lean_dec(v_fst_570_);
v___x_575_ = lean_array_get_size(v___x_574_);
v___x_576_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
v___x_577_ = lean_nat_dec_lt(v___x_540_, v___x_575_);
if (v___x_577_ == 0)
{
lean_dec_ref(v___x_574_);
lean_dec(v_snd_571_);
v___y_550_ = v___y_559_;
v___y_551_ = v___x_576_;
goto v___jp_549_;
}
else
{
size_t v___x_578_; lean_object* v___x_579_; 
v___x_578_ = lean_usize_of_nat(v___x_575_);
v___x_579_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__5(v___x_538_, v_snd_571_, v___x_574_, v___x_565_, v___x_578_, v___x_576_);
lean_dec_ref(v___x_574_);
lean_dec(v_snd_571_);
v___y_550_ = v___y_559_;
v___y_551_ = v___x_579_;
goto v___jp_549_;
}
}
else
{
lean_dec(v_val_568_);
lean_dec_ref(v_availableImports_514_);
goto v___jp_515_;
}
}
else
{
lean_dec_ref(v_availableImports_514_);
goto v___jp_515_;
}
}
v___jp_580_:
{
lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_581_ = lean_unsigned_to_nat(1u);
v___x_582_ = l_Lean_Syntax_getArg(v_headerStx_512_, v___x_581_);
v___x_583_ = l_Lean_Syntax_isNone(v___x_582_);
if (v___x_583_ == 0)
{
uint8_t v___x_584_; 
lean_inc(v___x_582_);
v___x_584_ = l_Lean_Syntax_matchesNull(v___x_582_, v___x_581_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; 
lean_dec(v___x_582_);
lean_dec_ref(v_availableImports_514_);
lean_dec(v_headerStx_512_);
v___x_585_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
return v___x_585_;
}
else
{
lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_586_ = l_Lean_Syntax_getArg(v___x_582_, v___x_540_);
lean_dec(v___x_582_);
v___x_587_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest___closed__6));
v___x_588_ = l_Lean_Syntax_isOfKind(v___x_586_, v___x_587_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; 
lean_dec_ref(v_availableImports_514_);
lean_dec(v_headerStx_512_);
v___x_589_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
return v___x_589_;
}
else
{
v___y_559_ = v___x_581_;
goto v___jp_558_;
}
}
}
else
{
lean_dec(v___x_582_);
v___y_559_ = v___x_581_;
goto v___jp_558_;
}
}
}
v___jp_515_:
{
lean_object* v___x_516_; 
v___x_516_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
return v___x_516_;
}
v___jp_517_:
{
size_t v___x_523_; lean_object* v___x_524_; uint8_t v___x_525_; 
v___x_523_ = lean_usize_of_nat(v___y_519_);
v___x_524_ = lean_usize_to_nat(v___x_523_);
v___x_525_ = lean_nat_dec_eq(v___x_524_, v___y_519_);
lean_dec(v___x_524_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; 
lean_inc_ref(v___y_518_);
v___x_526_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_518_, v___y_519_, v___y_520_, v___y_521_, v___y_522_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_522_);
lean_dec(v___y_519_);
return v___x_526_;
}
else
{
size_t v_lo_527_; size_t v_hi_528_; lean_object* v___x_529_; 
lean_dec(v___y_519_);
v_lo_527_ = lean_usize_of_nat(v___y_521_);
lean_dec(v___y_521_);
v_hi_528_ = lean_usize_of_nat(v___y_522_);
lean_dec(v___y_522_);
v___x_529_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg(v___y_520_, v_lo_527_, v_hi_528_, v_lo_527_, v_lo_527_);
return v___x_529_;
}
}
v___jp_530_:
{
uint8_t v___x_536_; 
v___x_536_ = lean_nat_dec_le(v___y_535_, v___y_534_);
if (v___x_536_ == 0)
{
lean_dec(v___y_534_);
lean_inc(v___y_535_);
v___y_518_ = v___y_531_;
v___y_519_ = v___y_532_;
v___y_520_ = v___y_533_;
v___y_521_ = v___y_535_;
v___y_522_ = v___y_535_;
goto v___jp_517_;
}
else
{
v___y_518_ = v___y_531_;
v___y_519_ = v___y_532_;
v___y_520_ = v___y_533_;
v___y_521_ = v___y_535_;
v___y_522_ = v___y_534_;
goto v___jp_517_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___boxed(lean_object* v_headerStx_599_, lean_object* v_completionPos_600_, lean_object* v_availableImports_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Lean_Lsp_ImportCompletion_computePartialImportCompletions(v_headerStx_599_, v_completionPos_600_, v_availableImports_601_);
lean_dec(v_completionPos_600_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0(lean_object* v_n_603_, lean_object* v_as_604_, size_t v_lo_605_, size_t v_hi_606_, size_t v_i_607_, size_t v_k_608_, lean_object* v_hli_609_, lean_object* v_hik_610_, lean_object* v_hkh_611_, lean_object* v_hhn_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg(v_as_604_, v_lo_605_, v_hi_606_, v_i_607_, v_k_608_);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___boxed(lean_object* v_n_614_, lean_object* v_as_615_, lean_object* v_lo_616_, lean_object* v_hi_617_, lean_object* v_i_618_, lean_object* v_k_619_, lean_object* v_hli_620_, lean_object* v_hik_621_, lean_object* v_hkh_622_, lean_object* v_hhn_623_){
_start:
{
size_t v_lo_boxed_624_; size_t v_hi_boxed_625_; size_t v_i_boxed_626_; size_t v_k_boxed_627_; lean_object* v_res_628_; 
v_lo_boxed_624_ = lean_unbox_usize(v_lo_616_);
lean_dec(v_lo_616_);
v_hi_boxed_625_ = lean_unbox_usize(v_hi_617_);
lean_dec(v_hi_617_);
v_i_boxed_626_ = lean_unbox_usize(v_i_618_);
lean_dec(v_i_618_);
v_k_boxed_627_ = lean_unbox_usize(v_k_619_);
lean_dec(v_k_619_);
v_res_628_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0(v_n_614_, v_as_615_, v_lo_boxed_624_, v_hi_boxed_625_, v_i_boxed_626_, v_k_boxed_627_, v_hli_620_, v_hik_621_, v_hkh_622_, v_hhn_623_);
lean_dec(v_n_614_);
return v_res_628_;
}
}
LEAN_EXPORT uint8_t l_Lean_Lsp_ImportCompletion_isImportCompletionRequest(lean_object* v_text_629_, lean_object* v_headerStx_630_, lean_object* v_params_631_){
_start:
{
lean_object* v_position_632_; lean_object* v_completionPos_633_; lean_object* v___y_635_; uint8_t v___x_640_; lean_object* v___y_642_; lean_object* v___x_645_; 
v_position_632_ = lean_ctor_get(v_params_631_, 1);
lean_inc_ref(v_position_632_);
lean_dec_ref(v_params_631_);
v_completionPos_633_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_629_, v_position_632_);
v___x_640_ = 0;
v___x_645_ = l_Lean_Syntax_getPos_x3f(v_headerStx_630_, v___x_640_);
if (!lean_is_scalar(v___x_645_))
{
lean_object* v_val_647_; 
v_val_647_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_val_647_);
lean_dec_ref_known(v___x_645_, 1);
v___y_642_ = v_val_647_;
goto v___jp_641_;
}
else
{
lean_object* v___x_646_; 
v___x_646_ = lean_unsigned_to_nat(0u);
v___y_642_ = v___x_646_;
goto v___jp_641_;
}
v___jp_634_:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; uint8_t v___x_639_; 
v___x_636_ = lean_unsigned_to_nat(1u);
v___x_637_ = lean_nat_add(v___y_635_, v___x_636_);
lean_dec(v___y_635_);
v___x_638_ = lean_nat_add(v___x_637_, v___x_636_);
lean_dec(v___x_637_);
v___x_639_ = lean_nat_dec_le(v_completionPos_633_, v___x_638_);
lean_dec(v___x_638_);
lean_dec(v_completionPos_633_);
return v___x_639_;
}
v___jp_641_:
{
lean_object* v___x_643_; 
v___x_643_ = l_Lean_Syntax_getTailPos_x3f(v_headerStx_630_, v___x_640_);
if (!lean_is_scalar(v___x_643_))
{
lean_object* v_val_644_; 
lean_dec(v___y_642_);
v_val_644_ = lean_ctor_get(v___x_643_, 0);
lean_inc(v_val_644_);
lean_dec_ref_known(v___x_643_, 1);
v___y_635_ = v_val_644_;
goto v___jp_634_;
}
else
{
v___y_635_ = v___y_642_;
goto v___jp_634_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_isImportCompletionRequest___boxed(lean_object* v_text_648_, lean_object* v_headerStx_649_, lean_object* v_params_650_){
_start:
{
uint8_t v_res_651_; lean_object* v_r_652_; 
v_res_651_ = l_Lean_Lsp_ImportCompletion_isImportCompletionRequest(v_text_648_, v_headerStx_649_, v_params_650_);
lean_dec(v_headerStx_649_);
lean_dec_ref(v_text_648_);
v_r_652_ = lean_box(v_res_651_);
return v_r_652_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0(size_t v_sz_653_, size_t v_i_654_, lean_object* v_bs_655_){
_start:
{
uint8_t v___x_656_; 
v___x_656_ = lean_usize_dec_lt(v_i_654_, v_sz_653_);
if (v___x_656_ == 0)
{
uint8_t v_tag_657_; 
v_tag_657_ = 1;
struct lean_results_1 _res = {v_bs_655_, v_tag_657_};
return _res;
}
else
{
lean_object* v_v_658_; lean_object* v___y_659_; uint8_t v___y_660_; 
v_v_658_ = lean_array_uget_borrowed(v_bs_655_, v_i_654_);
lean_inc(v_v_658_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_v_658_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
uint8_t v_tag_661_; 
lean_dec_ref(v_bs_655_);
v_tag_661_ = 0;
struct lean_results_1 _res = {v___y_659_, v_tag_661_};
return _res;
}
else
{
lean_object* v___x_662_; lean_object* v_bs_x27_663_; size_t v___x_664_; size_t v___x_665_; lean_object* v___x_666_; 
v___x_662_ = lean_unsigned_to_nat(0u);
v_bs_x27_663_ = lean_array_uset(v_bs_655_, v_i_654_, v___x_662_);
v___x_664_ = ((size_t)1ULL);
v___x_665_ = lean_usize_add(v_i_654_, v___x_664_);
v___x_666_ = lean_array_uset(v_bs_x27_663_, v_i_654_, v___y_659_);
v_i_654_ = v___x_665_;
v_bs_655_ = v___x_666_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0___boxed(lean_object* v_sz_669_, lean_object* v_i_670_, lean_object* v_bs_671_){
_start:
{
size_t v_sz_boxed_672_; size_t v_i_boxed_673_; lean_object* v_res_674_; 
v_sz_boxed_672_ = lean_unbox_usize(v_sz_669_);
lean_dec(v_sz_669_);
v_i_boxed_673_ = lean_unbox_usize(v_i_670_);
lean_dec(v_i_670_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0(v_sz_boxed_672_, v_i_boxed_673_, v_bs_671_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0(lean_object* v_x_677_){
_start:
{
if (lean_obj_tag(v_x_677_) == 4)
{
lean_object* v_elems_678_; size_t v_sz_679_; size_t v___x_680_; 
v_elems_678_ = lean_ctor_get(v_x_677_, 0);
lean_inc_ref(v_elems_678_);
lean_dec_ref_known(v_x_677_, 1);
v_sz_679_ = lean_array_size(v_elems_678_);
v___x_680_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0(v_sz_679_, v___x_680_, v_elems_678_);
}
else
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v_tag_689_; 
v___x_683_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__0));
v___x_684_ = lean_unsigned_to_nat(80u);
v___x_685_ = l_Lean_Json_pretty(v_x_677_, v___x_684_);
v___x_686_ = lean_string_append(v___x_683_, v___x_685_);
lean_dec_ref(v___x_685_);
v___x_687_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__1));
v___x_688_ = lean_string_append(v___x_686_, v___x_687_);
v_tag_689_ = 0;
struct lean_results_1 _res = {v___x_688_, v_tag_689_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___boxed(lean_object* v_x_690_){
_start:
{
lean_object* v_res_691_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0(v_x_690_);
v_res_691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_691_, 0, _res.v0);
}
return v_res_691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake(){
_start:
{
lean_object* v___y_704_; uint8_t v___y_705_; 
{
struct lean_results_1 _res = l_Lean_determineLakePath();
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; uint8_t v___x_711_; uint8_t v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_706_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__0));
v___x_707_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__2));
v___x_708_ = lean_box(0);
v___x_709_ = lean_unsigned_to_nat(0u);
v___x_710_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__3));
v___x_711_ = 1;
v___x_712_ = 0;
v___x_713_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_713_, 0, v___x_706_);
lean_ctor_set(v___x_713_, 1, v___y_704_);
lean_ctor_set(v___x_713_, 2, v___x_707_);
lean_ctor_set(v___x_713_, 3, v___x_708_);
lean_ctor_set(v___x_713_, 4, v___x_710_);
lean_ctor_set_uint8(v___x_713_, sizeof(void*)*5, v___x_711_);
lean_ctor_set_uint8(v___x_713_, sizeof(void*)*5 + 1, v___x_712_);
v___x_714_ = lean_io_process_spawn(v___x_713_);
if (lean_ptr_tag(v___x_714_) == 0)
{
lean_object* v_a_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_750_; 
v_a_715_ = lean_ctor_get(v___x_714_, 0);
v_isSharedCheck_750_ = !lean_is_exclusive(v___x_714_);
if (v_isSharedCheck_750_ == 0)
{
v___x_717_ = v___x_714_;
v_isShared_718_ = v_isSharedCheck_750_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_a_715_);
lean_dec(v___x_714_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_750_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v_stdout_719_; lean_object* v___y_720_; uint8_t v___y_721_; 
v_stdout_719_ = lean_ctor_get(v_a_715_, 1);
{
struct lean_results_1 _res = l_IO_FS_Handle_readToEnd(v_stdout_719_);
v___y_720_ = _res.v0;
v___y_721_ = _res.v1;
}
if (v___y_721_ == 0)
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v_str_725_; lean_object* v_startInclusive_726_; lean_object* v_endExclusive_727_; lean_object* v___x_728_; lean_object* v___y_729_; uint8_t v___y_730_; 
v___x_722_ = lean_string_utf8_byte_size(v___y_720_);
v___x_723_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_723_, 0, v___y_720_);
lean_ctor_set(v___x_723_, 1, v___x_709_);
lean_ctor_set(v___x_723_, 2, v___x_722_);
v___x_724_ = l_String_Slice_trimAscii(v___x_723_);
v_str_725_ = lean_ctor_get(v___x_724_, 0);
lean_inc_ref(v_str_725_);
v_startInclusive_726_ = lean_ctor_get(v___x_724_, 1);
lean_inc(v_startInclusive_726_);
v_endExclusive_727_ = lean_ctor_get(v___x_724_, 2);
lean_inc(v_endExclusive_727_);
lean_dec_ref(v___x_724_);
v___x_728_ = lean_string_utf8_extract_fast(v_str_725_, v_startInclusive_726_, v_endExclusive_727_);
lean_dec(v_endExclusive_727_);
lean_dec(v_startInclusive_726_);
lean_dec_ref(v_str_725_);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_706_, v_a_715_);
v___y_729_ = _res.v0;
v___y_730_ = _res.v1;
}
lean_dec(v_a_715_);
if (v___y_730_ == 0)
{
uint32_t v___x_736_; uint32_t v___x_737_; uint8_t v___x_738_; 
v___x_736_ = 0;
v___x_737_ = lean_unbox_uint32(v___y_729_);
lean_dec(v___y_729_);
v___x_738_ = lean_uint32_dec_eq(v___x_737_, v___x_736_);
if (v___x_738_ == 0)
{
uint8_t v_tag_739_; 
lean_dec_ref(v___x_728_);
lean_del_object(v___x_717_);
v_tag_739_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_739_};
return _res;
}
else
{
lean_object* v___y_740_; uint8_t v___y_741_; 
lean_inc_ref(v___x_728_);
{
struct lean_results_1 _res = l_Lean_Json_parse(v___x_728_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
if (v___y_741_ == 0)
{
lean_dec(v___y_740_);
lean_del_object(v___x_717_);
goto v___jp_731_;
}
else
{
lean_object* v___y_742_; uint8_t v___y_743_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0(v___y_740_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
if (v___y_743_ == 1)
{
lean_object* v___x_745_; 
lean_dec_ref(v___x_728_);
if (v_isShared_718_ == 0)
{
lean_ctor_set_tag(v___x_717_, 1);
lean_ctor_set(v___x_717_, 0, v___y_742_);
v___x_745_ = v___x_717_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___y_742_);
v___x_745_ = v_reuseFailAlloc_747_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
uint8_t v_tag_746_; 
v_tag_746_ = 0;
struct lean_results_1 _res = {v___x_745_, v_tag_746_};
return _res;
}
}
else
{
lean_dec(v___y_742_);
lean_del_object(v___x_717_);
goto v___jp_731_;
}
}
}
v___jp_731_:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; uint8_t v_tag_735_; 
v___x_732_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__4));
v___x_733_ = lean_string_append(v___x_732_, v___x_728_);
lean_dec_ref(v___x_728_);
v___x_734_ = lean_mk_io_user_error(v___x_733_);
v_tag_735_ = 1;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
}
else
{
uint8_t v_tag_748_; 
lean_dec_ref(v___x_728_);
lean_del_object(v___x_717_);
v_tag_748_ = 1;
struct lean_results_1 _res = {v___y_729_, v_tag_748_};
return _res;
}
}
else
{
uint8_t v_tag_749_; 
lean_del_object(v___x_717_);
lean_dec(v_a_715_);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_720_, v_tag_749_};
return _res;
}
}
}
else
{
lean_object* v_a_751_; uint8_t v_tag_752_; 
v_a_751_ = lean_ctor_get(v___x_714_, 0);
lean_inc(v_a_751_);
lean_dec_ref_known(v___x_714_, 1);
v_tag_752_ = 1;
struct lean_results_1 _res = {v_a_751_, v_tag_752_};
return _res;
}
}
else
{
uint8_t v_tag_753_; 
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_753_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___boxed(lean_object* v_a_754_){
_start:
{
lean_object* v_res_755_; 
{
struct lean_results_1 _res = l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake();
v_res_755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_755_, 0, _res.v0);
}
return v_res_755_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0(lean_object* v_x_756_, lean_object* v_x_757_){
_start:
{
if (!lean_is_scalar(v_x_756_))
{
if (!lean_is_scalar(v_x_757_))
{
lean_object* v_val_761_; lean_object* v_val_762_; uint8_t v___x_763_; 
v_val_761_ = lean_ctor_get(v_x_756_, 0);
v_val_762_ = lean_ctor_get(v_x_757_, 0);
v___x_763_ = lean_string_dec_eq(v_val_761_, v_val_762_);
return v___x_763_;
}
else
{
uint8_t v___x_760_; 
v___x_760_ = 0;
return v___x_760_;
}
}
else
{
if (!lean_is_scalar(v_x_757_))
{
uint8_t v___x_759_; 
v___x_759_ = 0;
return v___x_759_;
}
else
{
uint8_t v___x_758_; 
v___x_758_ = 1;
return v___x_758_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0___boxed(lean_object* v_x_764_, lean_object* v_x_765_){
_start:
{
uint8_t v_res_766_; lean_object* v_r_767_; 
v_res_766_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0(v_x_764_, v_x_765_);
lean_dec(v_x_765_);
lean_dec(v_x_764_);
v_r_767_ = lean_box(v_res_766_);
return v_r_767_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0(lean_object* v___x_768_, lean_object* v_f_769_, lean_object* v_x_770_, lean_object* v___y_771_){
_start:
{
lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_773_ = l_Lean_Name_append(v___x_768_, v_x_770_);
v___x_774_ = lean_apply_3(v_f_769_, v___x_773_, v___y_771_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_774_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_774_);
lean_dec_ref(v___x_774_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0___boxed(lean_object* v___x_775_, lean_object* v_f_776_, lean_object* v_x_777_, lean_object* v___y_778_, lean_object* v___y_779_){
_start:
{
lean_object* v_res_780_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0(v___x_775_, v_f_776_, v_x_777_, v___y_778_);
v_res_780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_780_, 0, _res.v0);
}
return v_res_780_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1(lean_object* v_f_784_, lean_object* v_as_785_, size_t v_sz_786_, size_t v_i_787_, lean_object* v_b_788_, lean_object* v___y_789_){
_start:
{
lean_object* v_a_792_; lean_object* v_snd_793_; uint8_t v___x_798_; 
v___x_798_ = lean_usize_dec_lt(v_i_787_, v_sz_786_);
if (v___x_798_ == 0)
{
lean_object* v___x_799_; uint8_t v_tag_800_; 
lean_dec_ref(v_f_784_);
v___x_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_799_, 0, v_b_788_);
lean_ctor_set(v___x_799_, 1, v___y_789_);
v_tag_800_ = 0;
struct lean_results_1 _res = {v___x_799_, v_tag_800_};
return _res;
}
else
{
lean_object* v___x_801_; lean_object* v_a_802_; lean_object* v___x_803_; uint8_t v___x_804_; 
v___x_801_ = lean_box(0);
v_a_802_ = lean_array_uget_borrowed(v_as_785_, v_i_787_);
lean_inc(v_a_802_);
v___x_803_ = l_IO_FS_DirEntry_path(v_a_802_);
v___x_804_ = l_System_FilePath_isDir(v___x_803_);
if (v___x_804_ == 0)
{
lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_805_ = l_System_FilePath_extension(v___x_803_);
v___x_806_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__1));
v___x_807_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0(v___x_805_, v___x_806_);
lean_dec(v___x_805_);
if (v___x_807_ == 0)
{
v_a_792_ = v___x_801_;
v_snd_793_ = v___y_789_;
goto v___jp_791_;
}
else
{
lean_object* v_fileName_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
v_fileName_808_ = lean_ctor_get(v_a_802_, 1);
v___x_809_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__4));
lean_inc_ref(v_fileName_808_);
v___x_810_ = l_System_FilePath_withExtension(v_fileName_808_, v___x_809_);
v___x_811_ = lean_box(0);
v___x_812_ = l_Lean_Name_str___override(v___x_811_, v___x_810_);
lean_inc_ref(v_f_784_);
v___x_813_ = lean_apply_3(v_f_784_, v___x_812_, v___y_789_, lean_box(0));
if (lean_ptr_tag(v___x_813_) == 0)
{
lean_object* v_a_814_; lean_object* v_snd_815_; 
v_a_814_ = lean_ctor_get(v___x_813_, 0);
lean_inc(v_a_814_);
lean_dec_ref_known(v___x_813_, 1);
v_snd_815_ = lean_ctor_get(v_a_814_, 1);
lean_inc(v_snd_815_);
lean_dec(v_a_814_);
v_a_792_ = v___x_801_;
v_snd_793_ = v_snd_815_;
goto v___jp_791_;
}
else
{
lean_dec_ref(v_f_784_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_813_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_813_);
lean_dec_ref(v___x_813_);
return _res;
}
}
}
else
{
lean_object* v_fileName_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___f_819_; lean_object* v___y_820_; uint8_t v___y_821_; 
v_fileName_816_ = lean_ctor_get(v_a_802_, 1);
v___x_817_ = lean_box(0);
lean_inc_ref(v_fileName_816_);
v___x_818_ = l_Lean_Name_str___override(v___x_817_, v_fileName_816_);
lean_inc_ref(v_f_784_);
v___f_819_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0___boxed), 5, 2);
lean_closure_set(v___f_819_, 0, v___x_818_);
lean_closure_set(v___f_819_, 1, v_f_784_);
{
struct lean_results_1 _res = l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(v___x_803_, v___f_819_, v___y_789_);
v___y_820_ = _res.v0;
v___y_821_ = _res.v1;
}
lean_dec_ref(v___x_803_);
if (v___y_821_ == 0)
{
lean_object* v_snd_822_; 
v_snd_822_ = lean_ctor_get(v___y_820_, 1);
lean_inc(v_snd_822_);
lean_dec(v___y_820_);
v_a_792_ = v___x_801_;
v_snd_793_ = v_snd_822_;
goto v___jp_791_;
}
else
{
lean_dec_ref(v_f_784_);
struct lean_results_1 _res = {v___y_820_, v___y_821_};
return _res;
}
}
}
v___jp_791_:
{
size_t v___x_794_; size_t v___x_795_; 
v___x_794_ = ((size_t)1ULL);
v___x_795_ = lean_usize_add(v_i_787_, v___x_794_);
v_i_787_ = v___x_795_;
v_b_788_ = v_a_792_;
v___y_789_ = v_snd_793_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(lean_object* v_dir_823_, lean_object* v_f_824_, lean_object* v___y_825_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = lean_io_read_dir(v_dir_823_);
if (lean_ptr_tag(v___x_827_) == 0)
{
lean_object* v_a_828_; lean_object* v___x_829_; size_t v_sz_830_; size_t v___x_831_; lean_object* v___y_832_; uint8_t v___y_833_; 
v_a_828_ = lean_ctor_get(v___x_827_, 0);
lean_inc(v_a_828_);
lean_dec_ref_known(v___x_827_, 1);
v___x_829_ = lean_box(0);
v_sz_830_ = lean_array_size(v_a_828_);
v___x_831_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1(v_f_824_, v_a_828_, v_sz_830_, v___x_831_, v___x_829_, v___y_825_);
v___y_832_ = _res.v0;
v___y_833_ = _res.v1;
}
lean_dec(v_a_828_);
if (v___y_833_ == 0)
{
lean_object* v_snd_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_842_; 
v_snd_834_ = lean_ctor_get(v___y_832_, 1);
v_isSharedCheck_842_ = !lean_is_exclusive(v___y_832_);
if (v_isSharedCheck_842_ == 0)
{
lean_object* v_unused_843_; 
v_unused_843_ = lean_ctor_get(v___y_832_, 0);
lean_dec(v_unused_843_);
v___x_836_ = v___y_832_;
v_isShared_837_ = v_isSharedCheck_842_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_snd_834_);
lean_dec(v___y_832_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_842_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_839_; 
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 0, v___x_829_);
v___x_839_ = v___x_836_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v___x_829_);
lean_ctor_set(v_reuseFailAlloc_841_, 1, v_snd_834_);
v___x_839_ = v_reuseFailAlloc_841_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
uint8_t v_tag_840_; 
v_tag_840_ = 0;
struct lean_results_1 _res = {v___x_839_, v_tag_840_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_832_, v___y_833_};
return _res;
}
}
else
{
lean_object* v_a_844_; uint8_t v_tag_845_; 
lean_dec_ref(v___y_825_);
lean_dec_ref(v_f_824_);
v_a_844_ = lean_ctor_get(v___x_827_, 0);
lean_inc(v_a_844_);
lean_dec_ref_known(v___x_827_, 1);
v_tag_845_ = 1;
struct lean_results_1 _res = {v_a_844_, v_tag_845_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0___boxed(lean_object* v_dir_846_, lean_object* v_f_847_, lean_object* v___y_848_, lean_object* v___y_849_){
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(v_dir_846_, v_f_847_, v___y_848_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec_ref(v_dir_846_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___boxed(lean_object* v_f_851_, lean_object* v_as_852_, lean_object* v_sz_853_, lean_object* v_i_854_, lean_object* v_b_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
size_t v_sz_boxed_858_; size_t v_i_boxed_859_; lean_object* v_res_860_; 
v_sz_boxed_858_ = lean_unbox_usize(v_sz_853_);
lean_dec(v_sz_853_);
v_i_boxed_859_ = lean_unbox_usize(v_i_854_);
lean_dec(v_i_854_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1(v_f_851_, v_as_852_, v_sz_boxed_858_, v_i_boxed_859_, v_b_855_, v___y_856_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec_ref(v_as_852_);
return v_res_860_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0(lean_object* v___x_861_, lean_object* v_mod_862_, lean_object* v___y_863_){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v_tag_867_; 
v___x_865_ = lean_array_push(v___y_863_, v_mod_862_);
v___x_866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_866_, 0, v___x_861_);
lean_ctor_set(v___x_866_, 1, v___x_865_);
v_tag_867_ = 0;
struct lean_results_1 _res = {v___x_866_, v_tag_867_};
return _res;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0___boxed(lean_object* v___x_868_, lean_object* v_mod_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v_res_872_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0(v___x_868_, v_mod_869_, v___y_870_);
v_res_872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_872_, 0, _res.v0);
}
return v_res_872_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(lean_object* v_as_x27_875_, lean_object* v_b_876_, lean_object* v___y_877_){
_start:
{
if (!lean_is_scalar(v_as_x27_875_))
{
lean_object* v_head_881_; lean_object* v_tail_882_; lean_object* v___x_883_; lean_object* v___f_884_; uint8_t v___x_885_; 
v_head_881_ = lean_ctor_get(v_as_x27_875_, 0);
v_tail_882_ = lean_ctor_get(v_as_x27_875_, 1);
v___x_883_ = lean_box(0);
v___f_884_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___closed__0));
v___x_885_ = l_System_FilePath_isDir(v_head_881_);
if (v___x_885_ == 0)
{
v_as_x27_875_ = v_tail_882_;
v_b_876_ = v___x_883_;
goto _start;
}
else
{
lean_object* v___y_888_; uint8_t v___y_889_; 
{
struct lean_results_1 _res = l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(v_head_881_, v___f_884_, v___y_877_);
v___y_888_ = _res.v0;
v___y_889_ = _res.v1;
}
if (v___y_889_ == 0)
{
lean_object* v_snd_890_; 
v_snd_890_ = lean_ctor_get(v___y_888_, 1);
lean_inc(v_snd_890_);
lean_dec(v___y_888_);
v_as_x27_875_ = v_tail_882_;
v_b_876_ = v___x_883_;
v___y_877_ = v_snd_890_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_888_, v___y_889_};
return _res;
}
}
}
else
{
lean_object* v___x_879_; uint8_t v_tag_880_; 
v___x_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_879_, 0, v_b_876_);
lean_ctor_set(v___x_879_, 1, v___y_877_);
v_tag_880_ = 0;
struct lean_results_1 _res = {v___x_879_, v_tag_880_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___boxed(lean_object* v_as_x27_893_, lean_object* v_b_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
lean_object* v_res_897_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(v_as_x27_893_, v_b_894_, v___y_895_);
v_res_897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_897_, 0, _res.v0);
}
lean_dec(v_as_x27_893_);
return v_res_897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath(){
_start:
{
lean_object* v___x_899_; lean_object* v___y_900_; uint8_t v___y_901_; 
v___x_899_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
{
struct lean_results_1 _res = l_Lean_getSrcSearchPath();
v___y_900_ = _res.v0;
v___y_901_ = _res.v1;
}
if (v___y_901_ == 0)
{
lean_object* v___x_902_; lean_object* v___y_903_; uint8_t v___y_904_; 
v___x_902_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(v___y_900_, v___x_902_, v___x_899_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
lean_dec(v___y_900_);
if (v___y_904_ == 0)
{
lean_object* v_snd_905_; uint8_t v_tag_906_; 
v_snd_905_ = lean_ctor_get(v___y_903_, 1);
lean_inc(v_snd_905_);
lean_dec(v___y_903_);
v_tag_906_ = 0;
struct lean_results_1 _res = {v_snd_905_, v_tag_906_};
return _res;
}
else
{
uint8_t v_tag_907_; 
v_tag_907_ = 1;
struct lean_results_1 _res = {v___y_903_, v_tag_907_};
return _res;
}
}
else
{
uint8_t v_tag_908_; 
v_tag_908_ = 1;
struct lean_results_1 _res = {v___y_900_, v_tag_908_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath___boxed(lean_object* v_a_909_){
_start:
{
lean_object* v_res_910_; 
{
struct lean_results_1 _res = l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath();
v_res_910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_910_, 0, _res.v0);
}
return v_res_910_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1(lean_object* v_as_911_, lean_object* v_as_x27_912_, lean_object* v_b_913_, lean_object* v_a_914_, lean_object* v___y_915_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(v_as_x27_912_, v_b_913_, v___y_915_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___boxed(lean_object* v_as_919_, lean_object* v_as_x27_920_, lean_object* v_b_921_, lean_object* v_a_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v_res_925_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1(v_as_919_, v_as_x27_920_, v_b_921_, v_a_922_, v___y_923_);
v_res_925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_925_, 0, _res.v0);
}
lean_dec(v_as_x27_920_);
lean_dec(v_as_919_);
return v_res_925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_ImportCompletion_collectAvailableImports(){
_start:
{
lean_object* v___y_927_; uint8_t v___y_928_; 
{
struct lean_results_1 _res = l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake();
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (v___y_928_ == 0)
{
if (!lean_is_scalar(v___y_927_))
{
lean_object* v_val_931_; uint8_t v_tag_932_; 
v_val_931_ = lean_ctor_get(v___y_927_, 0);
lean_inc(v_val_931_);
lean_dec_ref_known(v___y_927_, 1);
v_tag_932_ = 0;
struct lean_results_1 _res = {v_val_931_, v_tag_932_};
return _res;
}
else
{
return l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath();
}
}
else
{
uint8_t v_tag_933_; 
v_tag_933_ = 1;
struct lean_results_1 _res = {v___y_927_, v_tag_933_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImports___boxed(lean_object* v_a_934_){
_start:
{
lean_object* v_res_935_; 
{
struct lean_results_1 _res = l_Lean_Lsp_ImportCompletion_collectAvailableImports();
v_res_935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_935_, 0, _res.v0);
}
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0(lean_object* v_uri_936_, lean_object* v_pos_937_, size_t v_sz_938_, size_t v_i_939_, lean_object* v_bs_940_){
_start:
{
uint8_t v___x_941_; 
v___x_941_ = lean_usize_dec_lt(v_i_939_, v_sz_938_);
if (v___x_941_ == 0)
{
lean_dec_ref(v_pos_937_);
lean_dec_ref(v_uri_936_);
return v_bs_940_;
}
else
{
lean_object* v_v_942_; lean_object* v_label_943_; lean_object* v_detail_x3f_944_; lean_object* v_documentation_x3f_945_; lean_object* v_kind_x3f_946_; lean_object* v_textEdit_x3f_947_; lean_object* v_sortText_x3f_948_; lean_object* v_tags_x3f_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_976_; 
v_v_942_ = lean_array_uget(v_bs_940_, v_i_939_);
v_label_943_ = lean_ctor_get(v_v_942_, 0);
v_detail_x3f_944_ = lean_ctor_get(v_v_942_, 1);
v_documentation_x3f_945_ = lean_ctor_get(v_v_942_, 2);
v_kind_x3f_946_ = lean_ctor_get(v_v_942_, 3);
v_textEdit_x3f_947_ = lean_ctor_get(v_v_942_, 4);
v_sortText_x3f_948_ = lean_ctor_get(v_v_942_, 5);
v_tags_x3f_949_ = lean_ctor_get(v_v_942_, 7);
v_isSharedCheck_976_ = !lean_is_exclusive(v_v_942_);
if (v_isSharedCheck_976_ == 0)
{
lean_object* v_unused_977_; 
v_unused_977_ = lean_ctor_get(v_v_942_, 6);
lean_dec(v_unused_977_);
v___x_951_ = v_v_942_;
v_isShared_952_ = v_isSharedCheck_976_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_tags_x3f_949_);
lean_inc(v_sortText_x3f_948_);
lean_inc(v_textEdit_x3f_947_);
lean_inc(v_kind_x3f_946_);
lean_inc(v_documentation_x3f_945_);
lean_inc(v_detail_x3f_944_);
lean_inc(v_label_943_);
lean_dec(v_v_942_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_976_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v_line_953_; lean_object* v_character_954_; lean_object* v___x_955_; lean_object* v_bs_x27_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v_arr_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_970_; 
v_line_953_ = lean_ctor_get(v_pos_937_, 0);
v_character_954_ = lean_ctor_get(v_pos_937_, 1);
v___x_955_ = lean_unsigned_to_nat(0u);
v_bs_x27_956_ = lean_array_uset(v_bs_940_, v_i_939_, v___x_955_);
lean_inc_ref(v_uri_936_);
v___x_957_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_957_, 0, v_uri_936_);
lean_inc(v_line_953_);
v___x_958_ = l_Lean_JsonNumber_fromNat(v_line_953_);
v___x_959_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
lean_inc(v_character_954_);
v___x_960_ = l_Lean_JsonNumber_fromNat(v_character_954_);
v___x_961_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_961_, 0, v___x_960_);
v___x_962_ = lean_unsigned_to_nat(3u);
v___x_963_ = lean_mk_empty_array_with_capacity(v___x_962_);
v___x_964_ = lean_array_push(v___x_963_, v___x_957_);
v___x_965_ = lean_array_push(v___x_964_, v___x_959_);
v_arr_966_ = lean_array_push(v___x_965_, v___x_961_);
v___x_967_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_967_, 0, v_arr_966_);
v___x_968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_968_, 0, v___x_967_);
if (v_isShared_952_ == 0)
{
lean_ctor_set(v___x_951_, 6, v___x_968_);
v___x_970_ = v___x_951_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v_label_943_);
lean_ctor_set(v_reuseFailAlloc_975_, 1, v_detail_x3f_944_);
lean_ctor_set(v_reuseFailAlloc_975_, 2, v_documentation_x3f_945_);
lean_ctor_set(v_reuseFailAlloc_975_, 3, v_kind_x3f_946_);
lean_ctor_set(v_reuseFailAlloc_975_, 4, v_textEdit_x3f_947_);
lean_ctor_set(v_reuseFailAlloc_975_, 5, v_sortText_x3f_948_);
lean_ctor_set(v_reuseFailAlloc_975_, 6, v___x_968_);
lean_ctor_set(v_reuseFailAlloc_975_, 7, v_tags_x3f_949_);
v___x_970_ = v_reuseFailAlloc_975_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
size_t v___x_971_; size_t v___x_972_; lean_object* v___x_973_; 
v___x_971_ = ((size_t)1ULL);
v___x_972_ = lean_usize_add(v_i_939_, v___x_971_);
v___x_973_ = lean_array_uset(v_bs_x27_956_, v_i_939_, v___x_970_);
v_i_939_ = v___x_972_;
v_bs_940_ = v___x_973_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0___boxed(lean_object* v_uri_978_, lean_object* v_pos_979_, lean_object* v_sz_980_, lean_object* v_i_981_, lean_object* v_bs_982_){
_start:
{
size_t v_sz_boxed_983_; size_t v_i_boxed_984_; lean_object* v_res_985_; 
v_sz_boxed_983_ = lean_unbox_usize(v_sz_980_);
lean_dec(v_sz_980_);
v_i_boxed_984_ = lean_unbox_usize(v_i_981_);
lean_dec(v_i_981_);
v_res_985_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0(v_uri_978_, v_pos_979_, v_sz_boxed_983_, v_i_boxed_984_, v_bs_982_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_addCompletionItemData(lean_object* v_uri_986_, lean_object* v_pos_987_, lean_object* v_completionList_988_){
_start:
{
uint8_t v_isIncomplete_989_; lean_object* v_items_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1000_; 
v_isIncomplete_989_ = lean_ctor_get_uint8(v_completionList_988_, sizeof(void*)*1);
v_items_990_ = lean_ctor_get(v_completionList_988_, 0);
v_isSharedCheck_1000_ = !lean_is_exclusive(v_completionList_988_);
if (v_isSharedCheck_1000_ == 0)
{
v___x_992_ = v_completionList_988_;
v_isShared_993_ = v_isSharedCheck_1000_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_items_990_);
lean_dec(v_completionList_988_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1000_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
size_t v_sz_994_; size_t v___x_995_; lean_object* v___x_996_; lean_object* v___x_998_; 
v_sz_994_ = lean_array_size(v_items_990_);
v___x_995_ = ((size_t)0ULL);
v___x_996_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0(v_uri_986_, v_pos_987_, v_sz_994_, v___x_995_, v_items_990_);
if (v_isShared_993_ == 0)
{
lean_ctor_set(v___x_992_, 0, v___x_996_);
v___x_998_ = v___x_992_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v___x_996_);
lean_ctor_set_uint8(v_reuseFailAlloc_999_, sizeof(void*)*1, v_isIncomplete_989_);
v___x_998_ = v_reuseFailAlloc_999_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
return v___x_998_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0(size_t v_sz_1001_, size_t v_i_1002_, lean_object* v_bs_1003_){
_start:
{
uint8_t v___x_1004_; 
v___x_1004_ = lean_usize_dec_lt(v_i_1002_, v_sz_1001_);
if (v___x_1004_ == 0)
{
return v_bs_1003_;
}
else
{
lean_object* v_v_1005_; lean_object* v___x_1006_; lean_object* v_bs_x27_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; size_t v___x_1011_; size_t v___x_1012_; lean_object* v___x_1013_; 
v_v_1005_ = lean_array_uget(v_bs_1003_, v_i_1002_);
v___x_1006_ = lean_unsigned_to_nat(0u);
v_bs_x27_1007_ = lean_array_uset(v_bs_1003_, v_i_1002_, v___x_1006_);
v___x_1008_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1005_, v___x_1004_);
v___x_1009_ = lean_box(0);
v___x_1010_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1008_);
lean_ctor_set(v___x_1010_, 1, v___x_1009_);
lean_ctor_set(v___x_1010_, 2, v___x_1009_);
lean_ctor_set(v___x_1010_, 3, v___x_1009_);
lean_ctor_set(v___x_1010_, 4, v___x_1009_);
lean_ctor_set(v___x_1010_, 5, v___x_1009_);
lean_ctor_set(v___x_1010_, 6, v___x_1009_);
lean_ctor_set(v___x_1010_, 7, v___x_1009_);
v___x_1011_ = ((size_t)1ULL);
v___x_1012_ = lean_usize_add(v_i_1002_, v___x_1011_);
v___x_1013_ = lean_array_uset(v_bs_x27_1007_, v_i_1002_, v___x_1010_);
v_i_1002_ = v___x_1012_;
v_bs_1003_ = v___x_1013_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0___boxed(lean_object* v_sz_1015_, lean_object* v_i_1016_, lean_object* v_bs_1017_){
_start:
{
size_t v_sz_boxed_1018_; size_t v_i_boxed_1019_; lean_object* v_res_1020_; 
v_sz_boxed_1018_ = lean_unbox_usize(v_sz_1015_);
lean_dec(v_sz_1015_);
v_i_boxed_1019_ = lean_unbox_usize(v_i_1016_);
lean_dec(v_i_1016_);
v_res_1020_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0(v_sz_boxed_1018_, v_i_boxed_1019_, v_bs_1017_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2(uint8_t v___x_1021_, size_t v_sz_1022_, size_t v_i_1023_, lean_object* v_bs_1024_){
_start:
{
uint8_t v___x_1025_; 
v___x_1025_ = lean_usize_dec_lt(v_i_1023_, v_sz_1022_);
if (v___x_1025_ == 0)
{
return v_bs_1024_;
}
else
{
lean_object* v_v_1026_; lean_object* v___x_1027_; lean_object* v_bs_x27_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; size_t v___x_1032_; size_t v___x_1033_; lean_object* v___x_1034_; 
v_v_1026_ = lean_array_uget(v_bs_1024_, v_i_1023_);
v___x_1027_ = lean_unsigned_to_nat(0u);
v_bs_x27_1028_ = lean_array_uset(v_bs_1024_, v_i_1023_, v___x_1027_);
v___x_1029_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1026_, v___x_1021_);
v___x_1030_ = lean_box(0);
v___x_1031_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1029_);
lean_ctor_set(v___x_1031_, 1, v___x_1030_);
lean_ctor_set(v___x_1031_, 2, v___x_1030_);
lean_ctor_set(v___x_1031_, 3, v___x_1030_);
lean_ctor_set(v___x_1031_, 4, v___x_1030_);
lean_ctor_set(v___x_1031_, 5, v___x_1030_);
lean_ctor_set(v___x_1031_, 6, v___x_1030_);
lean_ctor_set(v___x_1031_, 7, v___x_1030_);
v___x_1032_ = ((size_t)1ULL);
v___x_1033_ = lean_usize_add(v_i_1023_, v___x_1032_);
v___x_1034_ = lean_array_uset(v_bs_x27_1028_, v_i_1023_, v___x_1031_);
v_i_1023_ = v___x_1033_;
v_bs_1024_ = v___x_1034_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2___boxed(lean_object* v___x_1036_, lean_object* v_sz_1037_, lean_object* v_i_1038_, lean_object* v_bs_1039_){
_start:
{
uint8_t v___x_390__boxed_1040_; size_t v_sz_boxed_1041_; size_t v_i_boxed_1042_; lean_object* v_res_1043_; 
v___x_390__boxed_1040_ = lean_unbox(v___x_1036_);
v_sz_boxed_1041_ = lean_unbox_usize(v_sz_1037_);
lean_dec(v_sz_1037_);
v_i_boxed_1042_ = lean_unbox_usize(v_i_1038_);
lean_dec(v_i_1038_);
v_res_1043_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2(v___x_390__boxed_1040_, v_sz_boxed_1041_, v_i_boxed_1042_, v_bs_1039_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1(uint8_t v___x_1045_, size_t v_sz_1046_, size_t v_i_1047_, lean_object* v_bs_1048_){
_start:
{
uint8_t v___x_1049_; 
v___x_1049_ = lean_usize_dec_lt(v_i_1047_, v_sz_1046_);
if (v___x_1049_ == 0)
{
return v_bs_1048_;
}
else
{
lean_object* v_v_1050_; lean_object* v___x_1051_; lean_object* v_bs_x27_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; size_t v___x_1058_; size_t v___x_1059_; lean_object* v___x_1060_; 
v_v_1050_ = lean_array_uget(v_bs_1048_, v_i_1047_);
v___x_1051_ = lean_unsigned_to_nat(0u);
v_bs_x27_1052_ = lean_array_uset(v_bs_1048_, v_i_1047_, v___x_1051_);
v___x_1053_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1___closed__0));
v___x_1054_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1050_, v___x_1045_);
v___x_1055_ = lean_string_append(v___x_1053_, v___x_1054_);
lean_dec_ref(v___x_1054_);
v___x_1056_ = lean_box(0);
v___x_1057_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1057_, 0, v___x_1055_);
lean_ctor_set(v___x_1057_, 1, v___x_1056_);
lean_ctor_set(v___x_1057_, 2, v___x_1056_);
lean_ctor_set(v___x_1057_, 3, v___x_1056_);
lean_ctor_set(v___x_1057_, 4, v___x_1056_);
lean_ctor_set(v___x_1057_, 5, v___x_1056_);
lean_ctor_set(v___x_1057_, 6, v___x_1056_);
lean_ctor_set(v___x_1057_, 7, v___x_1056_);
v___x_1058_ = ((size_t)1ULL);
v___x_1059_ = lean_usize_add(v_i_1047_, v___x_1058_);
v___x_1060_ = lean_array_uset(v_bs_x27_1052_, v_i_1047_, v___x_1057_);
v_i_1047_ = v___x_1059_;
v_bs_1048_ = v___x_1060_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1___boxed(lean_object* v___x_1062_, lean_object* v_sz_1063_, lean_object* v_i_1064_, lean_object* v_bs_1065_){
_start:
{
uint8_t v___x_413__boxed_1066_; size_t v_sz_boxed_1067_; size_t v_i_boxed_1068_; lean_object* v_res_1069_; 
v___x_413__boxed_1066_ = lean_unbox(v___x_1062_);
v_sz_boxed_1067_ = lean_unbox_usize(v_sz_1063_);
lean_dec(v_sz_1063_);
v_i_boxed_1068_ = lean_unbox_usize(v_i_1064_);
lean_dec(v_i_1064_);
v_res_1069_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1(v___x_413__boxed_1066_, v_sz_boxed_1067_, v_i_boxed_1068_, v_bs_1065_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_find(lean_object* v_uri_1070_, lean_object* v_pos_1071_, lean_object* v_text_1072_, lean_object* v_headerStx_1073_, lean_object* v_availableImports_1074_){
_start:
{
lean_object* v_availableImports_1075_; lean_object* v_completionPos_1076_; uint8_t v___x_1077_; 
v_availableImports_1075_ = l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie(v_availableImports_1074_);
lean_inc_ref(v_pos_1071_);
v_completionPos_1076_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1072_, v_pos_1071_);
lean_inc(v_headerStx_1073_);
v___x_1077_ = l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest(v_headerStx_1073_, v_completionPos_1076_);
if (v___x_1077_ == 0)
{
uint8_t v___x_1078_; 
lean_inc(v_headerStx_1073_);
v___x_1078_ = l_Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest(v_headerStx_1073_, v_completionPos_1076_);
if (v___x_1078_ == 0)
{
lean_object* v_completionNames_1079_; size_t v_sz_1080_; size_t v___x_1081_; lean_object* v_completions_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v_completionNames_1079_ = l_Lean_Lsp_ImportCompletion_computePartialImportCompletions(v_headerStx_1073_, v_completionPos_1076_, v_availableImports_1075_);
lean_dec(v_completionPos_1076_);
v_sz_1080_ = lean_array_size(v_completionNames_1079_);
v___x_1081_ = ((size_t)0ULL);
v_completions_1082_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0(v_sz_1080_, v___x_1081_, v_completionNames_1079_);
v___x_1083_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1083_, 0, v_completions_1082_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*1, v___x_1078_);
v___x_1084_ = l_Lean_Lsp_ImportCompletion_addCompletionItemData(v_uri_1070_, v_pos_1071_, v___x_1083_);
return v___x_1084_;
}
else
{
lean_object* v___x_1085_; size_t v_sz_1086_; size_t v___x_1087_; lean_object* v_allAvailableFullImportCompletions_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
lean_dec(v_completionPos_1076_);
lean_dec(v_headerStx_1073_);
v___x_1085_ = l_Lean_NameTrie_toArray___redArg(v_availableImports_1075_);
v_sz_1086_ = lean_array_size(v___x_1085_);
v___x_1087_ = ((size_t)0ULL);
v_allAvailableFullImportCompletions_1088_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1(v___x_1078_, v_sz_1086_, v___x_1087_, v___x_1085_);
v___x_1089_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1089_, 0, v_allAvailableFullImportCompletions_1088_);
lean_ctor_set_uint8(v___x_1089_, sizeof(void*)*1, v___x_1077_);
v___x_1090_ = l_Lean_Lsp_ImportCompletion_addCompletionItemData(v_uri_1070_, v_pos_1071_, v___x_1089_);
return v___x_1090_;
}
}
else
{
lean_object* v___x_1091_; size_t v_sz_1092_; size_t v___x_1093_; lean_object* v_allAvailableImportNameCompletions_1094_; uint8_t v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
lean_dec(v_completionPos_1076_);
lean_dec(v_headerStx_1073_);
v___x_1091_ = l_Lean_NameTrie_toArray___redArg(v_availableImports_1075_);
v_sz_1092_ = lean_array_size(v___x_1091_);
v___x_1093_ = ((size_t)0ULL);
v_allAvailableImportNameCompletions_1094_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2(v___x_1077_, v_sz_1092_, v___x_1093_, v___x_1091_);
v___x_1095_ = 0;
v___x_1096_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1096_, 0, v_allAvailableImportNameCompletions_1094_);
lean_ctor_set_uint8(v___x_1096_, sizeof(void*)*1, v___x_1095_);
v___x_1097_ = l_Lean_Lsp_ImportCompletion_addCompletionItemData(v_uri_1070_, v_pos_1071_, v___x_1096_);
return v___x_1097_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_find___boxed(lean_object* v_uri_1098_, lean_object* v_pos_1099_, lean_object* v_text_1100_, lean_object* v_headerStx_1101_, lean_object* v_availableImports_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_Lean_Lsp_ImportCompletion_find(v_uri_1098_, v_pos_1099_, v_text_1100_, v_headerStx_1101_, v_availableImports_1102_);
lean_dec_ref(v_availableImports_1102_);
lean_dec_ref(v_text_1100_);
return v_res_1103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Lsp_ImportCompletion_computeCompletions(lean_object* v_uri_1104_, lean_object* v_pos_1105_, lean_object* v_text_1106_, lean_object* v_headerStx_1107_){
_start:
{
lean_object* v___y_1109_; uint8_t v___y_1110_; 
{
struct lean_results_1 _res = l_Lean_Lsp_ImportCompletion_collectAvailableImports();
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
if (v___y_1110_ == 0)
{
lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v_tag_1113_; 
lean_inc_ref(v_pos_1105_);
lean_inc_ref(v_uri_1104_);
v___x_1111_ = l_Lean_Lsp_ImportCompletion_find(v_uri_1104_, v_pos_1105_, v_text_1106_, v_headerStx_1107_, v___y_1109_);
lean_dec(v___y_1109_);
v___x_1112_ = l_Lean_Lsp_ImportCompletion_addCompletionItemData(v_uri_1104_, v_pos_1105_, v___x_1111_);
v_tag_1113_ = 0;
struct lean_results_1 _res = {v___x_1112_, v_tag_1113_};
return _res;
}
else
{
uint8_t v_tag_1114_; 
lean_dec(v_headerStx_1107_);
lean_dec_ref(v_pos_1105_);
lean_dec_ref(v_uri_1104_);
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1114_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computeCompletions___boxed(lean_object* v_uri_1115_, lean_object* v_pos_1116_, lean_object* v_text_1117_, lean_object* v_headerStx_1118_, lean_object* v_a_1119_){
_start:
{
lean_object* v_res_1120_; 
{
struct lean_results_1 _res = l_Lean_Lsp_ImportCompletion_computeCompletions(v_uri_1115_, v_pos_1116_, v_text_1117_, v_headerStx_1118_);
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
lean_dec_ref(v_text_1117_);
return v_res_1120_;
}
}
lean_object* runtime_initialize_Lean_Util_LakePath(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Module(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Completion_ImportCompletion(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_LakePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Module(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Completion_ImportCompletion(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_LakePath(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp(uint8_t builtin);
lean_object* initialize_Lean_Parser_Module(uint8_t builtin);
lean_object* initialize_Lean_Parser_Module(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Completion_ImportCompletion(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_LakePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_ImportCompletion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Completion_ImportCompletion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Completion_ImportCompletion(builtin);
}
#ifdef __cplusplus
}
#endif
