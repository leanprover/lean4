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
lean_object* l_Lean_determineLakePath();
lean_object* lean_io_process_spawn(lean_object*);
lean_object* l_IO_FS_Handle_readToEnd(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_Process_Child_wait(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* l_Lean_getSrcSearchPath();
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake();
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath();
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImports();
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
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computeCompletions(lean_object*, lean_object*, lean_object*, lean_object*);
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
v___y_532_ = v___y_543_;
v___y_533_ = v___x_544_;
v___y_534_ = v___x_547_;
v___y_535_ = v___x_547_;
goto v___jp_530_;
}
else
{
v___y_531_ = v___x_546_;
v___y_532_ = v___y_543_;
v___y_533_ = v___x_544_;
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
v___x_523_ = lean_usize_of_nat(v___y_521_);
v___x_524_ = lean_usize_to_nat(v___x_523_);
v___x_525_ = lean_nat_dec_eq(v___x_524_, v___y_521_);
lean_dec(v___x_524_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; 
lean_inc_ref(v___y_518_);
v___x_526_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_518_, v___y_521_, v___y_519_, v___y_520_, v___y_522_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_522_);
lean_dec(v___y_521_);
return v___x_526_;
}
else
{
size_t v_lo_527_; size_t v_hi_528_; lean_object* v___x_529_; 
lean_dec(v___y_521_);
v_lo_527_ = lean_usize_of_nat(v___y_520_);
lean_dec(v___y_520_);
v_hi_528_ = lean_usize_of_nat(v___y_522_);
lean_dec(v___y_522_);
v___x_529_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__0___redArg(v___y_519_, v_lo_527_, v_hi_528_, v_lo_527_, v_lo_527_);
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
v___y_520_ = v___y_535_;
v___y_521_ = v___y_533_;
v___y_522_ = v___y_535_;
goto v___jp_517_;
}
else
{
v___y_518_ = v___y_531_;
v___y_519_ = v___y_532_;
v___y_520_ = v___y_535_;
v___y_521_ = v___y_533_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0(size_t v_sz_653_, size_t v_i_654_, lean_object* v_bs_655_){
_start:
{
uint8_t v___x_656_; 
v___x_656_ = lean_usize_dec_lt(v_i_654_, v_sz_653_);
if (v___x_656_ == 0)
{
lean_object* v___x_657_; 
v___x_657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_657_, 0, v_bs_655_);
return v___x_657_;
}
else
{
lean_object* v_v_658_; lean_object* v___x_659_; 
v_v_658_ = lean_array_uget_borrowed(v_bs_655_, v_i_654_);
lean_inc(v_v_658_);
v___x_659_ = l_Lean_Name_fromJson_x3f(v_v_658_);
if (lean_ptr_tag(v___x_659_) == 0)
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_667_; 
lean_dec_ref(v_bs_655_);
v_a_660_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_667_ == 0)
{
v___x_662_ = v___x_659_;
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_659_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_665_; 
if (v_isShared_663_ == 0)
{
v___x_665_ = v___x_662_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_a_660_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
else
{
lean_object* v_a_668_; lean_object* v___x_669_; lean_object* v_bs_x27_670_; size_t v___x_671_; size_t v___x_672_; lean_object* v___x_673_; 
v_a_668_ = lean_ctor_get(v___x_659_, 0);
lean_inc(v_a_668_);
lean_dec_ref_known(v___x_659_, 1);
v___x_669_ = lean_unsigned_to_nat(0u);
v_bs_x27_670_ = lean_array_uset(v_bs_655_, v_i_654_, v___x_669_);
v___x_671_ = ((size_t)1ULL);
v___x_672_ = lean_usize_add(v_i_654_, v___x_671_);
v___x_673_ = lean_array_uset(v_bs_x27_670_, v_i_654_, v_a_668_);
v_i_654_ = v___x_672_;
v_bs_655_ = v___x_673_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0___boxed(lean_object* v_sz_675_, lean_object* v_i_676_, lean_object* v_bs_677_){
_start:
{
size_t v_sz_boxed_678_; size_t v_i_boxed_679_; lean_object* v_res_680_; 
v_sz_boxed_678_ = lean_unbox_usize(v_sz_675_);
lean_dec(v_sz_675_);
v_i_boxed_679_ = lean_unbox_usize(v_i_676_);
lean_dec(v_i_676_);
v_res_680_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0(v_sz_boxed_678_, v_i_boxed_679_, v_bs_677_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0(lean_object* v_x_683_){
_start:
{
if (lean_obj_tag(v_x_683_) == 4)
{
lean_object* v_elems_684_; size_t v_sz_685_; size_t v___x_686_; lean_object* v___x_687_; 
v_elems_684_ = lean_ctor_get(v_x_683_, 0);
lean_inc_ref(v_elems_684_);
lean_dec_ref_known(v_x_683_, 1);
v_sz_685_ = lean_array_size(v_elems_684_);
v___x_686_ = ((size_t)0ULL);
v___x_687_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0_spec__0(v_sz_685_, v___x_686_, v_elems_684_);
return v___x_687_;
}
else
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_688_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__0));
v___x_689_ = lean_unsigned_to_nat(80u);
v___x_690_ = l_Lean_Json_pretty(v_x_683_, v___x_689_);
v___x_691_ = lean_string_append(v___x_688_, v___x_690_);
lean_dec_ref(v___x_690_);
v___x_692_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0___closed__1));
v___x_693_ = lean_string_append(v___x_691_, v___x_692_);
v___x_694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
return v___x_694_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake(){
_start:
{
lean_object* v___x_707_; 
v___x_707_ = l_Lean_determineLakePath();
if (lean_ptr_tag(v___x_707_) == 0)
{
lean_object* v_a_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; uint8_t v___x_714_; uint8_t v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v_a_708_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_a_708_);
lean_dec_ref_known(v___x_707_, 1);
v___x_709_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__0));
v___x_710_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__2));
v___x_711_ = lean_box(0);
v___x_712_ = lean_unsigned_to_nat(0u);
v___x_713_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__3));
v___x_714_ = 1;
v___x_715_ = 0;
v___x_716_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_716_, 0, v___x_709_);
lean_ctor_set(v___x_716_, 1, v_a_708_);
lean_ctor_set(v___x_716_, 2, v___x_710_);
lean_ctor_set(v___x_716_, 3, v___x_711_);
lean_ctor_set(v___x_716_, 4, v___x_713_);
lean_ctor_set_uint8(v___x_716_, sizeof(void*)*5, v___x_714_);
lean_ctor_set_uint8(v___x_716_, sizeof(void*)*5 + 1, v___x_715_);
v___x_717_ = lean_io_process_spawn(v___x_716_);
if (lean_ptr_tag(v___x_717_) == 0)
{
lean_object* v_a_718_; lean_object* v_stdout_719_; lean_object* v___x_720_; 
v_a_718_ = lean_ctor_get(v___x_717_, 0);
lean_inc(v_a_718_);
lean_dec_ref_known(v___x_717_, 1);
v_stdout_719_ = lean_ctor_get(v_a_718_, 1);
v___x_720_ = l_IO_FS_Handle_readToEnd(v_stdout_719_);
if (lean_ptr_tag(v___x_720_) == 0)
{
lean_object* v_a_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_773_; 
v_a_721_ = lean_ctor_get(v___x_720_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_720_);
if (v_isSharedCheck_773_ == 0)
{
v___x_723_ = v___x_720_;
v_isShared_724_ = v_isSharedCheck_773_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_a_721_);
lean_dec(v___x_720_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_773_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v_str_728_; lean_object* v_startInclusive_729_; lean_object* v_endExclusive_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_725_ = lean_string_utf8_byte_size(v_a_721_);
v___x_726_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_726_, 0, v_a_721_);
lean_ctor_set(v___x_726_, 1, v___x_712_);
lean_ctor_set(v___x_726_, 2, v___x_725_);
v___x_727_ = l_String_Slice_trimAscii(v___x_726_);
v_str_728_ = lean_ctor_get(v___x_727_, 0);
lean_inc_ref(v_str_728_);
v_startInclusive_729_ = lean_ctor_get(v___x_727_, 1);
lean_inc(v_startInclusive_729_);
v_endExclusive_730_ = lean_ctor_get(v___x_727_, 2);
lean_inc(v_endExclusive_730_);
lean_dec_ref(v___x_727_);
v___x_731_ = lean_string_utf8_extract_fast(v_str_728_, v_startInclusive_729_, v_endExclusive_730_);
lean_dec(v_endExclusive_730_);
lean_dec(v_startInclusive_729_);
lean_dec_ref(v_str_728_);
v___x_732_ = l_IO_Process_Child_wait(v___x_709_, v_a_718_);
lean_dec(v_a_718_);
if (lean_ptr_tag(v___x_732_) == 0)
{
lean_object* v_a_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_764_; 
v_a_733_ = lean_ctor_get(v___x_732_, 0);
v_isSharedCheck_764_ = !lean_is_exclusive(v___x_732_);
if (v_isSharedCheck_764_ == 0)
{
v___x_735_ = v___x_732_;
v_isShared_736_ = v_isSharedCheck_764_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_a_733_);
lean_dec(v___x_732_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_764_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
uint32_t v___x_744_; uint32_t v___x_745_; uint8_t v___x_746_; 
v___x_744_ = 0;
v___x_745_ = lean_unbox_uint32(v_a_733_);
lean_dec(v_a_733_);
v___x_746_ = lean_uint32_dec_eq(v___x_745_, v___x_744_);
if (v___x_746_ == 0)
{
lean_object* v___x_748_; 
lean_del_object(v___x_735_);
lean_dec_ref(v___x_731_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 0, v___x_711_);
v___x_748_ = v___x_723_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_711_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
else
{
lean_object* v___x_750_; 
lean_inc_ref(v___x_731_);
v___x_750_ = l_Lean_Json_parse(v___x_731_);
if (lean_ptr_tag(v___x_750_) == 0)
{
lean_dec_ref_known(v___x_750_, 1);
lean_del_object(v___x_723_);
goto v___jp_737_;
}
else
{
lean_object* v_a_751_; lean_object* v___x_752_; 
v_a_751_ = lean_ctor_get(v___x_750_, 0);
lean_inc(v_a_751_);
lean_dec_ref_known(v___x_750_, 1);
v___x_752_ = l_Lean_Array_fromJson_x3f___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake_spec__0(v_a_751_);
if (lean_ptr_tag(v___x_752_) == 1)
{
lean_object* v_a_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_763_; 
lean_del_object(v___x_735_);
lean_dec_ref(v___x_731_);
v_a_753_ = lean_ctor_get(v___x_752_, 0);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_752_);
if (v_isSharedCheck_763_ == 0)
{
v___x_755_ = v___x_752_;
v_isShared_756_ = v_isSharedCheck_763_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_a_753_);
lean_dec(v___x_752_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_763_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v___x_758_; 
if (v_isShared_756_ == 0)
{
v___x_758_ = v___x_755_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_a_753_);
v___x_758_ = v_reuseFailAlloc_762_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
lean_object* v___x_760_; 
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 0, v___x_758_);
v___x_760_ = v___x_723_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_758_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
else
{
lean_dec_ref(v___x_752_);
lean_del_object(v___x_723_);
goto v___jp_737_;
}
}
}
v___jp_737_:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_742_; 
v___x_738_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___closed__4));
v___x_739_ = lean_string_append(v___x_738_, v___x_731_);
lean_dec_ref(v___x_731_);
v___x_740_ = lean_mk_io_user_error(v___x_739_);
if (v_isShared_736_ == 0)
{
lean_ctor_set_tag(v___x_735_, 1);
lean_ctor_set(v___x_735_, 0, v___x_740_);
v___x_742_ = v___x_735_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v___x_740_);
v___x_742_ = v_reuseFailAlloc_743_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
return v___x_742_;
}
}
}
}
else
{
lean_object* v_a_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_772_; 
lean_dec_ref(v___x_731_);
lean_del_object(v___x_723_);
v_a_765_ = lean_ctor_get(v___x_732_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v___x_732_);
if (v_isSharedCheck_772_ == 0)
{
v___x_767_ = v___x_732_;
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_a_765_);
lean_dec(v___x_732_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___x_770_; 
if (v_isShared_768_ == 0)
{
v___x_770_ = v___x_767_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_a_765_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
}
else
{
lean_object* v_a_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_781_; 
lean_dec(v_a_718_);
v_a_774_ = lean_ctor_get(v___x_720_, 0);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_720_);
if (v_isSharedCheck_781_ == 0)
{
v___x_776_ = v___x_720_;
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_a_774_);
lean_dec(v___x_720_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_779_; 
if (v_isShared_777_ == 0)
{
v___x_779_ = v___x_776_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_a_774_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
}
}
else
{
lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_789_; 
v_a_782_ = lean_ctor_get(v___x_717_, 0);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_717_);
if (v_isSharedCheck_789_ == 0)
{
v___x_784_ = v___x_717_;
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_dec(v___x_717_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_787_; 
if (v_isShared_785_ == 0)
{
v___x_787_ = v___x_784_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_a_782_);
v___x_787_ = v_reuseFailAlloc_788_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
return v___x_787_;
}
}
}
}
else
{
lean_object* v_a_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_797_; 
v_a_790_ = lean_ctor_get(v___x_707_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v___x_707_);
if (v_isSharedCheck_797_ == 0)
{
v___x_792_ = v___x_707_;
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_a_790_);
lean_dec(v___x_707_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_795_; 
if (v_isShared_793_ == 0)
{
v___x_795_ = v___x_792_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_a_790_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake___boxed(lean_object* v_a_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake();
return v_res_799_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0(lean_object* v_x_800_, lean_object* v_x_801_){
_start:
{
if (!lean_is_scalar(v_x_800_))
{
if (!lean_is_scalar(v_x_801_))
{
lean_object* v_val_805_; lean_object* v_val_806_; uint8_t v___x_807_; 
v_val_805_ = lean_ctor_get(v_x_800_, 0);
v_val_806_ = lean_ctor_get(v_x_801_, 0);
v___x_807_ = lean_string_dec_eq(v_val_805_, v_val_806_);
return v___x_807_;
}
else
{
uint8_t v___x_804_; 
v___x_804_ = 0;
return v___x_804_;
}
}
else
{
if (!lean_is_scalar(v_x_801_))
{
uint8_t v___x_803_; 
v___x_803_ = 0;
return v___x_803_;
}
else
{
uint8_t v___x_802_; 
v___x_802_ = 1;
return v___x_802_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0___boxed(lean_object* v_x_808_, lean_object* v_x_809_){
_start:
{
uint8_t v_res_810_; lean_object* v_r_811_; 
v_res_810_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0(v_x_808_, v_x_809_);
lean_dec(v_x_809_);
lean_dec(v_x_808_);
v_r_811_ = lean_box(v_res_810_);
return v_r_811_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0(lean_object* v___x_812_, lean_object* v_f_813_, lean_object* v_x_814_, lean_object* v___y_815_){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_817_ = l_Lean_Name_append(v___x_812_, v_x_814_);
v___x_818_ = lean_apply_3(v_f_813_, v___x_817_, v___y_815_, lean_box(0));
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0___boxed(lean_object* v___x_819_, lean_object* v_f_820_, lean_object* v_x_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
lean_object* v_res_824_; 
v_res_824_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0(v___x_819_, v_f_820_, v_x_821_, v___y_822_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1(lean_object* v_f_828_, lean_object* v_as_829_, size_t v_sz_830_, size_t v_i_831_, lean_object* v_b_832_, lean_object* v___y_833_){
_start:
{
lean_object* v_a_836_; lean_object* v_snd_837_; uint8_t v___x_841_; 
v___x_841_ = lean_usize_dec_lt(v_i_831_, v_sz_830_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; lean_object* v___x_843_; 
lean_dec_ref(v_f_828_);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v_b_832_);
lean_ctor_set(v___x_842_, 1, v___y_833_);
v___x_843_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_843_, 0, v___x_842_);
return v___x_843_;
}
else
{
lean_object* v___x_844_; lean_object* v_a_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_844_ = lean_box(0);
v_a_845_ = lean_array_uget_borrowed(v_as_829_, v_i_831_);
lean_inc(v_a_845_);
v___x_846_ = l_IO_FS_DirEntry_path(v_a_845_);
v___x_847_ = l_System_FilePath_isDir(v___x_846_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_848_ = l_System_FilePath_extension(v___x_846_);
v___x_849_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___closed__1));
v___x_850_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__0(v___x_848_, v___x_849_);
lean_dec(v___x_848_);
if (v___x_850_ == 0)
{
v_a_836_ = v___x_844_;
v_snd_837_ = v___y_833_;
goto v___jp_835_;
}
else
{
lean_object* v_fileName_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v_fileName_851_ = lean_ctor_get(v_a_845_, 1);
v___x_852_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Lsp_ImportCompletion_computePartialImportCompletions_spec__3___lam__0___closed__4));
lean_inc_ref(v_fileName_851_);
v___x_853_ = l_System_FilePath_withExtension(v_fileName_851_, v___x_852_);
v___x_854_ = lean_box(0);
v___x_855_ = l_Lean_Name_str___override(v___x_854_, v___x_853_);
lean_inc_ref(v_f_828_);
v___x_856_ = lean_apply_3(v_f_828_, v___x_855_, v___y_833_, lean_box(0));
if (lean_ptr_tag(v___x_856_) == 0)
{
lean_object* v_a_857_; lean_object* v_snd_858_; 
v_a_857_ = lean_ctor_get(v___x_856_, 0);
lean_inc(v_a_857_);
lean_dec_ref_known(v___x_856_, 1);
v_snd_858_ = lean_ctor_get(v_a_857_, 1);
lean_inc(v_snd_858_);
lean_dec(v_a_857_);
v_a_836_ = v___x_844_;
v_snd_837_ = v_snd_858_;
goto v___jp_835_;
}
else
{
lean_dec_ref(v_f_828_);
return v___x_856_;
}
}
}
else
{
lean_object* v_fileName_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___f_862_; lean_object* v___x_863_; 
v_fileName_859_ = lean_ctor_get(v_a_845_, 1);
v___x_860_ = lean_box(0);
lean_inc_ref(v_fileName_859_);
v___x_861_ = l_Lean_Name_str___override(v___x_860_, v_fileName_859_);
lean_inc_ref(v_f_828_);
v___f_862_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___lam__0___boxed), 5, 2);
lean_closure_set(v___f_862_, 0, v___x_861_);
lean_closure_set(v___f_862_, 1, v_f_828_);
v___x_863_ = l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(v___x_846_, v___f_862_, v___y_833_);
lean_dec_ref(v___x_846_);
if (lean_ptr_tag(v___x_863_) == 0)
{
lean_object* v_a_864_; lean_object* v_snd_865_; 
v_a_864_ = lean_ctor_get(v___x_863_, 0);
lean_inc(v_a_864_);
lean_dec_ref_known(v___x_863_, 1);
v_snd_865_ = lean_ctor_get(v_a_864_, 1);
lean_inc(v_snd_865_);
lean_dec(v_a_864_);
v_a_836_ = v___x_844_;
v_snd_837_ = v_snd_865_;
goto v___jp_835_;
}
else
{
lean_dec_ref(v_f_828_);
return v___x_863_;
}
}
}
v___jp_835_:
{
size_t v___x_838_; size_t v___x_839_; 
v___x_838_ = ((size_t)1ULL);
v___x_839_ = lean_usize_add(v_i_831_, v___x_838_);
v_i_831_ = v___x_839_;
v_b_832_ = v_a_836_;
v___y_833_ = v_snd_837_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(lean_object* v_dir_866_, lean_object* v_f_867_, lean_object* v___y_868_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = lean_io_read_dir(v_dir_866_);
if (lean_ptr_tag(v___x_870_) == 0)
{
lean_object* v_a_871_; lean_object* v___x_872_; size_t v_sz_873_; size_t v___x_874_; lean_object* v___x_875_; 
v_a_871_ = lean_ctor_get(v___x_870_, 0);
lean_inc(v_a_871_);
lean_dec_ref_known(v___x_870_, 1);
v___x_872_ = lean_box(0);
v_sz_873_ = lean_array_size(v_a_871_);
v___x_874_ = ((size_t)0ULL);
v___x_875_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1(v_f_867_, v_a_871_, v_sz_873_, v___x_874_, v___x_872_, v___y_868_);
lean_dec(v_a_871_);
if (lean_ptr_tag(v___x_875_) == 0)
{
lean_object* v_a_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_892_; 
v_a_876_ = lean_ctor_get(v___x_875_, 0);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_875_);
if (v_isSharedCheck_892_ == 0)
{
v___x_878_ = v___x_875_;
v_isShared_879_ = v_isSharedCheck_892_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_a_876_);
lean_dec(v___x_875_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_892_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v_snd_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_890_; 
v_snd_880_ = lean_ctor_get(v_a_876_, 1);
v_isSharedCheck_890_ = !lean_is_exclusive(v_a_876_);
if (v_isSharedCheck_890_ == 0)
{
lean_object* v_unused_891_; 
v_unused_891_ = lean_ctor_get(v_a_876_, 0);
lean_dec(v_unused_891_);
v___x_882_ = v_a_876_;
v_isShared_883_ = v_isSharedCheck_890_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_snd_880_);
lean_dec(v_a_876_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_890_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_885_; 
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 0, v___x_872_);
v___x_885_ = v___x_882_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_889_, 1, v_snd_880_);
v___x_885_ = v_reuseFailAlloc_889_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_887_; 
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 0, v___x_885_);
v___x_887_ = v___x_878_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_885_);
v___x_887_ = v_reuseFailAlloc_888_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
return v___x_887_;
}
}
}
}
}
else
{
return v___x_875_;
}
}
else
{
lean_object* v_a_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_900_; 
lean_dec_ref(v___y_868_);
lean_dec_ref(v_f_867_);
v_a_893_ = lean_ctor_get(v___x_870_, 0);
v_isSharedCheck_900_ = !lean_is_exclusive(v___x_870_);
if (v_isSharedCheck_900_ == 0)
{
v___x_895_ = v___x_870_;
v_isShared_896_ = v_isSharedCheck_900_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_a_893_);
lean_dec(v___x_870_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_900_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_898_; 
if (v_isShared_896_ == 0)
{
v___x_898_ = v___x_895_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_a_893_);
v___x_898_ = v_reuseFailAlloc_899_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
return v___x_898_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0___boxed(lean_object* v_dir_901_, lean_object* v_f_902_, lean_object* v___y_903_, lean_object* v___y_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(v_dir_901_, v_f_902_, v___y_903_);
lean_dec_ref(v_dir_901_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1___boxed(lean_object* v_f_906_, lean_object* v_as_907_, lean_object* v_sz_908_, lean_object* v_i_909_, lean_object* v_b_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
size_t v_sz_boxed_913_; size_t v_i_boxed_914_; lean_object* v_res_915_; 
v_sz_boxed_913_ = lean_unbox_usize(v_sz_908_);
lean_dec(v_sz_908_);
v_i_boxed_914_ = lean_unbox_usize(v_i_909_);
lean_dec(v_i_909_);
v_res_915_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0_spec__1(v_f_906_, v_as_907_, v_sz_boxed_913_, v_i_boxed_914_, v_b_910_, v___y_911_);
lean_dec_ref(v_as_907_);
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0(lean_object* v___x_916_, lean_object* v_mod_917_, lean_object* v___y_918_){
_start:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_920_ = lean_array_push(v___y_918_, v_mod_917_);
v___x_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_916_);
lean_ctor_set(v___x_921_, 1, v___x_920_);
v___x_922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_922_, 0, v___x_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0___boxed(lean_object* v___x_923_, lean_object* v_mod_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
lean_object* v_res_927_; 
v_res_927_ = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___lam__0(v___x_923_, v_mod_924_, v___y_925_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(lean_object* v_as_x27_930_, lean_object* v_b_931_, lean_object* v___y_932_){
_start:
{
if (!lean_is_scalar(v_as_x27_930_))
{
lean_object* v_head_936_; lean_object* v_tail_937_; lean_object* v___x_938_; lean_object* v___f_939_; uint8_t v___x_940_; 
v_head_936_ = lean_ctor_get(v_as_x27_930_, 0);
v_tail_937_ = lean_ctor_get(v_as_x27_930_, 1);
v___x_938_ = lean_box(0);
v___f_939_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___closed__0));
v___x_940_ = l_System_FilePath_isDir(v_head_936_);
if (v___x_940_ == 0)
{
v_as_x27_930_ = v_tail_937_;
v_b_931_ = v___x_938_;
goto _start;
}
else
{
lean_object* v___x_942_; 
v___x_942_ = l_Lean_forEachModuleInDir___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__0(v_head_936_, v___f_939_, v___y_932_);
if (lean_ptr_tag(v___x_942_) == 0)
{
lean_object* v_a_943_; lean_object* v_snd_944_; 
v_a_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc(v_a_943_);
lean_dec_ref_known(v___x_942_, 1);
v_snd_944_ = lean_ctor_get(v_a_943_, 1);
lean_inc(v_snd_944_);
lean_dec(v_a_943_);
v_as_x27_930_ = v_tail_937_;
v_b_931_ = v___x_938_;
v___y_932_ = v_snd_944_;
goto _start;
}
else
{
return v___x_942_;
}
}
}
else
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v_b_931_);
lean_ctor_set(v___x_934_, 1, v___y_932_);
v___x_935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
return v___x_935_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg___boxed(lean_object* v_as_x27_946_, lean_object* v_b_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(v_as_x27_946_, v_b_947_, v___y_948_);
lean_dec(v_as_x27_946_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath(){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = ((lean_object*)(l_Lean_Lsp_ImportCompletion_computePartialImportCompletions___closed__0));
v___x_953_ = l_Lean_getSrcSearchPath();
if (lean_ptr_tag(v___x_953_) == 0)
{
lean_object* v_a_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
v_a_954_ = lean_ctor_get(v___x_953_, 0);
lean_inc(v_a_954_);
lean_dec_ref_known(v___x_953_, 1);
v___x_955_ = lean_box(0);
v___x_956_ = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(v_a_954_, v___x_955_, v___x_952_);
lean_dec(v_a_954_);
if (lean_ptr_tag(v___x_956_) == 0)
{
lean_object* v_a_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_965_; 
v_a_957_ = lean_ctor_get(v___x_956_, 0);
v_isSharedCheck_965_ = !lean_is_exclusive(v___x_956_);
if (v_isSharedCheck_965_ == 0)
{
v___x_959_ = v___x_956_;
v_isShared_960_ = v_isSharedCheck_965_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_a_957_);
lean_dec(v___x_956_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_965_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v_snd_961_; lean_object* v___x_963_; 
v_snd_961_ = lean_ctor_get(v_a_957_, 1);
lean_inc(v_snd_961_);
lean_dec(v_a_957_);
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 0, v_snd_961_);
v___x_963_ = v___x_959_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_snd_961_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
return v___x_963_;
}
}
}
else
{
lean_object* v_a_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_973_; 
v_a_966_ = lean_ctor_get(v___x_956_, 0);
v_isSharedCheck_973_ = !lean_is_exclusive(v___x_956_);
if (v_isSharedCheck_973_ == 0)
{
v___x_968_ = v___x_956_;
v_isShared_969_ = v_isSharedCheck_973_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_a_966_);
lean_dec(v___x_956_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_973_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
lean_object* v___x_971_; 
if (v_isShared_969_ == 0)
{
v___x_971_ = v___x_968_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v_a_966_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
}
}
else
{
lean_object* v_a_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_981_; 
v_a_974_ = lean_ctor_get(v___x_953_, 0);
v_isSharedCheck_981_ = !lean_is_exclusive(v___x_953_);
if (v_isSharedCheck_981_ == 0)
{
v___x_976_ = v___x_953_;
v_isShared_977_ = v_isSharedCheck_981_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_a_974_);
lean_dec(v___x_953_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_981_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v___x_979_; 
if (v_isShared_977_ == 0)
{
v___x_979_ = v___x_976_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v_a_974_);
v___x_979_ = v_reuseFailAlloc_980_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
return v___x_979_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath___boxed(lean_object* v_a_982_){
_start:
{
lean_object* v_res_983_; 
v_res_983_ = l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath();
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1(lean_object* v_as_984_, lean_object* v_as_x27_985_, lean_object* v_b_986_, lean_object* v_a_987_, lean_object* v___y_988_){
_start:
{
lean_object* v___x_990_; 
v___x_990_ = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___redArg(v_as_x27_985_, v_b_986_, v___y_988_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1___boxed(lean_object* v_as_991_, lean_object* v_as_x27_992_, lean_object* v_b_993_, lean_object* v_a_994_, lean_object* v___y_995_, lean_object* v___y_996_){
_start:
{
lean_object* v_res_997_; 
v_res_997_ = l_List_forIn_x27_loop___at___00Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath_spec__1(v_as_991_, v_as_x27_992_, v_b_993_, v_a_994_, v___y_995_);
lean_dec(v_as_x27_992_);
lean_dec(v_as_991_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImports(){
_start:
{
lean_object* v___x_999_; 
v___x_999_ = l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromLake();
if (lean_ptr_tag(v___x_999_) == 0)
{
lean_object* v_a_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1009_; 
v_a_1000_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1009_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1009_ == 0)
{
v___x_1002_ = v___x_999_;
v_isShared_1003_ = v_isSharedCheck_1009_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_a_1000_);
lean_dec(v___x_999_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1009_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
if (!lean_is_scalar(v_a_1000_))
{
lean_object* v_val_1005_; lean_object* v___x_1007_; 
v_val_1005_ = lean_ctor_get(v_a_1000_, 0);
lean_inc(v_val_1005_);
lean_dec_ref_known(v_a_1000_, 1);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 0, v_val_1005_);
v___x_1007_ = v___x_1002_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v_val_1005_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
else
{
lean_object* v___x_1004_; 
lean_del_object(v___x_1002_);
v___x_1004_ = l_Lean_Lsp_ImportCompletion_collectAvailableImportsFromSrcSearchPath();
return v___x_1004_;
}
}
}
else
{
lean_object* v_a_1010_; lean_object* v___x_1012_; uint8_t v_isShared_1013_; uint8_t v_isSharedCheck_1017_; 
v_a_1010_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1017_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1017_ == 0)
{
v___x_1012_ = v___x_999_;
v_isShared_1013_ = v_isSharedCheck_1017_;
goto v_resetjp_1011_;
}
else
{
lean_inc(v_a_1010_);
lean_dec(v___x_999_);
v___x_1012_ = lean_box(0);
v_isShared_1013_ = v_isSharedCheck_1017_;
goto v_resetjp_1011_;
}
v_resetjp_1011_:
{
lean_object* v___x_1015_; 
if (v_isShared_1013_ == 0)
{
v___x_1015_ = v___x_1012_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_a_1010_);
v___x_1015_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
return v___x_1015_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_collectAvailableImports___boxed(lean_object* v_a_1018_){
_start:
{
lean_object* v_res_1019_; 
v_res_1019_ = l_Lean_Lsp_ImportCompletion_collectAvailableImports();
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0(lean_object* v_uri_1020_, lean_object* v_pos_1021_, size_t v_sz_1022_, size_t v_i_1023_, lean_object* v_bs_1024_){
_start:
{
uint8_t v___x_1025_; 
v___x_1025_ = lean_usize_dec_lt(v_i_1023_, v_sz_1022_);
if (v___x_1025_ == 0)
{
lean_dec_ref(v_pos_1021_);
lean_dec_ref(v_uri_1020_);
return v_bs_1024_;
}
else
{
lean_object* v_v_1026_; lean_object* v_label_1027_; lean_object* v_detail_x3f_1028_; lean_object* v_documentation_x3f_1029_; lean_object* v_kind_x3f_1030_; lean_object* v_textEdit_x3f_1031_; lean_object* v_sortText_x3f_1032_; lean_object* v_tags_x3f_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1060_; 
v_v_1026_ = lean_array_uget(v_bs_1024_, v_i_1023_);
v_label_1027_ = lean_ctor_get(v_v_1026_, 0);
v_detail_x3f_1028_ = lean_ctor_get(v_v_1026_, 1);
v_documentation_x3f_1029_ = lean_ctor_get(v_v_1026_, 2);
v_kind_x3f_1030_ = lean_ctor_get(v_v_1026_, 3);
v_textEdit_x3f_1031_ = lean_ctor_get(v_v_1026_, 4);
v_sortText_x3f_1032_ = lean_ctor_get(v_v_1026_, 5);
v_tags_x3f_1033_ = lean_ctor_get(v_v_1026_, 7);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_v_1026_);
if (v_isSharedCheck_1060_ == 0)
{
lean_object* v_unused_1061_; 
v_unused_1061_ = lean_ctor_get(v_v_1026_, 6);
lean_dec(v_unused_1061_);
v___x_1035_ = v_v_1026_;
v_isShared_1036_ = v_isSharedCheck_1060_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_tags_x3f_1033_);
lean_inc(v_sortText_x3f_1032_);
lean_inc(v_textEdit_x3f_1031_);
lean_inc(v_kind_x3f_1030_);
lean_inc(v_documentation_x3f_1029_);
lean_inc(v_detail_x3f_1028_);
lean_inc(v_label_1027_);
lean_dec(v_v_1026_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1060_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v_line_1037_; lean_object* v_character_1038_; lean_object* v___x_1039_; lean_object* v_bs_x27_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v_arr_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1054_; 
v_line_1037_ = lean_ctor_get(v_pos_1021_, 0);
v_character_1038_ = lean_ctor_get(v_pos_1021_, 1);
v___x_1039_ = lean_unsigned_to_nat(0u);
v_bs_x27_1040_ = lean_array_uset(v_bs_1024_, v_i_1023_, v___x_1039_);
lean_inc_ref(v_uri_1020_);
v___x_1041_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1041_, 0, v_uri_1020_);
lean_inc(v_line_1037_);
v___x_1042_ = l_Lean_JsonNumber_fromNat(v_line_1037_);
v___x_1043_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1042_);
lean_inc(v_character_1038_);
v___x_1044_ = l_Lean_JsonNumber_fromNat(v_character_1038_);
v___x_1045_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1044_);
v___x_1046_ = lean_unsigned_to_nat(3u);
v___x_1047_ = lean_mk_empty_array_with_capacity(v___x_1046_);
v___x_1048_ = lean_array_push(v___x_1047_, v___x_1041_);
v___x_1049_ = lean_array_push(v___x_1048_, v___x_1043_);
v_arr_1050_ = lean_array_push(v___x_1049_, v___x_1045_);
v___x_1051_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1051_, 0, v_arr_1050_);
v___x_1052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1051_);
if (v_isShared_1036_ == 0)
{
lean_ctor_set(v___x_1035_, 6, v___x_1052_);
v___x_1054_ = v___x_1035_;
goto v_reusejp_1053_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v_label_1027_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v_detail_x3f_1028_);
lean_ctor_set(v_reuseFailAlloc_1059_, 2, v_documentation_x3f_1029_);
lean_ctor_set(v_reuseFailAlloc_1059_, 3, v_kind_x3f_1030_);
lean_ctor_set(v_reuseFailAlloc_1059_, 4, v_textEdit_x3f_1031_);
lean_ctor_set(v_reuseFailAlloc_1059_, 5, v_sortText_x3f_1032_);
lean_ctor_set(v_reuseFailAlloc_1059_, 6, v___x_1052_);
lean_ctor_set(v_reuseFailAlloc_1059_, 7, v_tags_x3f_1033_);
v___x_1054_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1053_;
}
v_reusejp_1053_:
{
size_t v___x_1055_; size_t v___x_1056_; lean_object* v___x_1057_; 
v___x_1055_ = ((size_t)1ULL);
v___x_1056_ = lean_usize_add(v_i_1023_, v___x_1055_);
v___x_1057_ = lean_array_uset(v_bs_x27_1040_, v_i_1023_, v___x_1054_);
v_i_1023_ = v___x_1056_;
v_bs_1024_ = v___x_1057_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0___boxed(lean_object* v_uri_1062_, lean_object* v_pos_1063_, lean_object* v_sz_1064_, lean_object* v_i_1065_, lean_object* v_bs_1066_){
_start:
{
size_t v_sz_boxed_1067_; size_t v_i_boxed_1068_; lean_object* v_res_1069_; 
v_sz_boxed_1067_ = lean_unbox_usize(v_sz_1064_);
lean_dec(v_sz_1064_);
v_i_boxed_1068_ = lean_unbox_usize(v_i_1065_);
lean_dec(v_i_1065_);
v_res_1069_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0(v_uri_1062_, v_pos_1063_, v_sz_boxed_1067_, v_i_boxed_1068_, v_bs_1066_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_addCompletionItemData(lean_object* v_uri_1070_, lean_object* v_pos_1071_, lean_object* v_completionList_1072_){
_start:
{
uint8_t v_isIncomplete_1073_; lean_object* v_items_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1084_; 
v_isIncomplete_1073_ = lean_ctor_get_uint8(v_completionList_1072_, sizeof(void*)*1);
v_items_1074_ = lean_ctor_get(v_completionList_1072_, 0);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_completionList_1072_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1076_ = v_completionList_1072_;
v_isShared_1077_ = v_isSharedCheck_1084_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_items_1074_);
lean_dec(v_completionList_1072_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1084_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
size_t v_sz_1078_; size_t v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1082_; 
v_sz_1078_ = lean_array_size(v_items_1074_);
v___x_1079_ = ((size_t)0ULL);
v___x_1080_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_addCompletionItemData_spec__0(v_uri_1070_, v_pos_1071_, v_sz_1078_, v___x_1079_, v_items_1074_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 0, v___x_1080_);
v___x_1082_ = v___x_1076_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v___x_1080_);
lean_ctor_set_uint8(v_reuseFailAlloc_1083_, sizeof(void*)*1, v_isIncomplete_1073_);
v___x_1082_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
return v___x_1082_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0(size_t v_sz_1085_, size_t v_i_1086_, lean_object* v_bs_1087_){
_start:
{
uint8_t v___x_1088_; 
v___x_1088_ = lean_usize_dec_lt(v_i_1086_, v_sz_1085_);
if (v___x_1088_ == 0)
{
return v_bs_1087_;
}
else
{
lean_object* v_v_1089_; lean_object* v___x_1090_; lean_object* v_bs_x27_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; size_t v___x_1095_; size_t v___x_1096_; lean_object* v___x_1097_; 
v_v_1089_ = lean_array_uget(v_bs_1087_, v_i_1086_);
v___x_1090_ = lean_unsigned_to_nat(0u);
v_bs_x27_1091_ = lean_array_uset(v_bs_1087_, v_i_1086_, v___x_1090_);
v___x_1092_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1089_, v___x_1088_);
v___x_1093_ = lean_box(0);
v___x_1094_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1092_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
lean_ctor_set(v___x_1094_, 2, v___x_1093_);
lean_ctor_set(v___x_1094_, 3, v___x_1093_);
lean_ctor_set(v___x_1094_, 4, v___x_1093_);
lean_ctor_set(v___x_1094_, 5, v___x_1093_);
lean_ctor_set(v___x_1094_, 6, v___x_1093_);
lean_ctor_set(v___x_1094_, 7, v___x_1093_);
v___x_1095_ = ((size_t)1ULL);
v___x_1096_ = lean_usize_add(v_i_1086_, v___x_1095_);
v___x_1097_ = lean_array_uset(v_bs_x27_1091_, v_i_1086_, v___x_1094_);
v_i_1086_ = v___x_1096_;
v_bs_1087_ = v___x_1097_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0___boxed(lean_object* v_sz_1099_, lean_object* v_i_1100_, lean_object* v_bs_1101_){
_start:
{
size_t v_sz_boxed_1102_; size_t v_i_boxed_1103_; lean_object* v_res_1104_; 
v_sz_boxed_1102_ = lean_unbox_usize(v_sz_1099_);
lean_dec(v_sz_1099_);
v_i_boxed_1103_ = lean_unbox_usize(v_i_1100_);
lean_dec(v_i_1100_);
v_res_1104_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0(v_sz_boxed_1102_, v_i_boxed_1103_, v_bs_1101_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2(uint8_t v___x_1105_, size_t v_sz_1106_, size_t v_i_1107_, lean_object* v_bs_1108_){
_start:
{
uint8_t v___x_1109_; 
v___x_1109_ = lean_usize_dec_lt(v_i_1107_, v_sz_1106_);
if (v___x_1109_ == 0)
{
return v_bs_1108_;
}
else
{
lean_object* v_v_1110_; lean_object* v___x_1111_; lean_object* v_bs_x27_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; size_t v___x_1116_; size_t v___x_1117_; lean_object* v___x_1118_; 
v_v_1110_ = lean_array_uget(v_bs_1108_, v_i_1107_);
v___x_1111_ = lean_unsigned_to_nat(0u);
v_bs_x27_1112_ = lean_array_uset(v_bs_1108_, v_i_1107_, v___x_1111_);
v___x_1113_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1110_, v___x_1105_);
v___x_1114_ = lean_box(0);
v___x_1115_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1113_);
lean_ctor_set(v___x_1115_, 1, v___x_1114_);
lean_ctor_set(v___x_1115_, 2, v___x_1114_);
lean_ctor_set(v___x_1115_, 3, v___x_1114_);
lean_ctor_set(v___x_1115_, 4, v___x_1114_);
lean_ctor_set(v___x_1115_, 5, v___x_1114_);
lean_ctor_set(v___x_1115_, 6, v___x_1114_);
lean_ctor_set(v___x_1115_, 7, v___x_1114_);
v___x_1116_ = ((size_t)1ULL);
v___x_1117_ = lean_usize_add(v_i_1107_, v___x_1116_);
v___x_1118_ = lean_array_uset(v_bs_x27_1112_, v_i_1107_, v___x_1115_);
v_i_1107_ = v___x_1117_;
v_bs_1108_ = v___x_1118_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2___boxed(lean_object* v___x_1120_, lean_object* v_sz_1121_, lean_object* v_i_1122_, lean_object* v_bs_1123_){
_start:
{
uint8_t v___x_390__boxed_1124_; size_t v_sz_boxed_1125_; size_t v_i_boxed_1126_; lean_object* v_res_1127_; 
v___x_390__boxed_1124_ = lean_unbox(v___x_1120_);
v_sz_boxed_1125_ = lean_unbox_usize(v_sz_1121_);
lean_dec(v_sz_1121_);
v_i_boxed_1126_ = lean_unbox_usize(v_i_1122_);
lean_dec(v_i_1122_);
v_res_1127_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2(v___x_390__boxed_1124_, v_sz_boxed_1125_, v_i_boxed_1126_, v_bs_1123_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1(uint8_t v___x_1129_, size_t v_sz_1130_, size_t v_i_1131_, lean_object* v_bs_1132_){
_start:
{
uint8_t v___x_1133_; 
v___x_1133_ = lean_usize_dec_lt(v_i_1131_, v_sz_1130_);
if (v___x_1133_ == 0)
{
return v_bs_1132_;
}
else
{
lean_object* v_v_1134_; lean_object* v___x_1135_; lean_object* v_bs_x27_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; size_t v___x_1142_; size_t v___x_1143_; lean_object* v___x_1144_; 
v_v_1134_ = lean_array_uget(v_bs_1132_, v_i_1131_);
v___x_1135_ = lean_unsigned_to_nat(0u);
v_bs_x27_1136_ = lean_array_uset(v_bs_1132_, v_i_1131_, v___x_1135_);
v___x_1137_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1___closed__0));
v___x_1138_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1134_, v___x_1129_);
v___x_1139_ = lean_string_append(v___x_1137_, v___x_1138_);
lean_dec_ref(v___x_1138_);
v___x_1140_ = lean_box(0);
v___x_1141_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1139_);
lean_ctor_set(v___x_1141_, 1, v___x_1140_);
lean_ctor_set(v___x_1141_, 2, v___x_1140_);
lean_ctor_set(v___x_1141_, 3, v___x_1140_);
lean_ctor_set(v___x_1141_, 4, v___x_1140_);
lean_ctor_set(v___x_1141_, 5, v___x_1140_);
lean_ctor_set(v___x_1141_, 6, v___x_1140_);
lean_ctor_set(v___x_1141_, 7, v___x_1140_);
v___x_1142_ = ((size_t)1ULL);
v___x_1143_ = lean_usize_add(v_i_1131_, v___x_1142_);
v___x_1144_ = lean_array_uset(v_bs_x27_1136_, v_i_1131_, v___x_1141_);
v_i_1131_ = v___x_1143_;
v_bs_1132_ = v___x_1144_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1___boxed(lean_object* v___x_1146_, lean_object* v_sz_1147_, lean_object* v_i_1148_, lean_object* v_bs_1149_){
_start:
{
uint8_t v___x_413__boxed_1150_; size_t v_sz_boxed_1151_; size_t v_i_boxed_1152_; lean_object* v_res_1153_; 
v___x_413__boxed_1150_ = lean_unbox(v___x_1146_);
v_sz_boxed_1151_ = lean_unbox_usize(v_sz_1147_);
lean_dec(v_sz_1147_);
v_i_boxed_1152_ = lean_unbox_usize(v_i_1148_);
lean_dec(v_i_1148_);
v_res_1153_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1(v___x_413__boxed_1150_, v_sz_boxed_1151_, v_i_boxed_1152_, v_bs_1149_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_find(lean_object* v_uri_1154_, lean_object* v_pos_1155_, lean_object* v_text_1156_, lean_object* v_headerStx_1157_, lean_object* v_availableImports_1158_){
_start:
{
lean_object* v_availableImports_1159_; lean_object* v_completionPos_1160_; uint8_t v___x_1161_; 
v_availableImports_1159_ = l_Lean_Lsp_ImportCompletion_AvailableImports_toImportTrie(v_availableImports_1158_);
lean_inc_ref(v_pos_1155_);
v_completionPos_1160_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1156_, v_pos_1155_);
lean_inc(v_headerStx_1157_);
v___x_1161_ = l_Lean_Lsp_ImportCompletion_isImportNameCompletionRequest(v_headerStx_1157_, v_completionPos_1160_);
if (v___x_1161_ == 0)
{
uint8_t v___x_1162_; 
lean_inc(v_headerStx_1157_);
v___x_1162_ = l_Lean_Lsp_ImportCompletion_isImportCmdCompletionRequest(v_headerStx_1157_, v_completionPos_1160_);
if (v___x_1162_ == 0)
{
lean_object* v_completionNames_1163_; size_t v_sz_1164_; size_t v___x_1165_; lean_object* v_completions_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v_completionNames_1163_ = l_Lean_Lsp_ImportCompletion_computePartialImportCompletions(v_headerStx_1157_, v_completionPos_1160_, v_availableImports_1159_);
lean_dec(v_completionPos_1160_);
v_sz_1164_ = lean_array_size(v_completionNames_1163_);
v___x_1165_ = ((size_t)0ULL);
v_completions_1166_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__0(v_sz_1164_, v___x_1165_, v_completionNames_1163_);
v___x_1167_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1167_, 0, v_completions_1166_);
lean_ctor_set_uint8(v___x_1167_, sizeof(void*)*1, v___x_1162_);
v___x_1168_ = l_Lean_Lsp_ImportCompletion_addCompletionItemData(v_uri_1154_, v_pos_1155_, v___x_1167_);
return v___x_1168_;
}
else
{
lean_object* v___x_1169_; size_t v_sz_1170_; size_t v___x_1171_; lean_object* v_allAvailableFullImportCompletions_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; 
lean_dec(v_completionPos_1160_);
lean_dec(v_headerStx_1157_);
v___x_1169_ = l_Lean_NameTrie_toArray___redArg(v_availableImports_1159_);
v_sz_1170_ = lean_array_size(v___x_1169_);
v___x_1171_ = ((size_t)0ULL);
v_allAvailableFullImportCompletions_1172_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__1(v___x_1162_, v_sz_1170_, v___x_1171_, v___x_1169_);
v___x_1173_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1173_, 0, v_allAvailableFullImportCompletions_1172_);
lean_ctor_set_uint8(v___x_1173_, sizeof(void*)*1, v___x_1161_);
v___x_1174_ = l_Lean_Lsp_ImportCompletion_addCompletionItemData(v_uri_1154_, v_pos_1155_, v___x_1173_);
return v___x_1174_;
}
}
else
{
lean_object* v___x_1175_; size_t v_sz_1176_; size_t v___x_1177_; lean_object* v_allAvailableImportNameCompletions_1178_; uint8_t v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
lean_dec(v_completionPos_1160_);
lean_dec(v_headerStx_1157_);
v___x_1175_ = l_Lean_NameTrie_toArray___redArg(v_availableImports_1159_);
v_sz_1176_ = lean_array_size(v___x_1175_);
v___x_1177_ = ((size_t)0ULL);
v_allAvailableImportNameCompletions_1178_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Lsp_ImportCompletion_find_spec__2(v___x_1161_, v_sz_1176_, v___x_1177_, v___x_1175_);
v___x_1179_ = 0;
v___x_1180_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1180_, 0, v_allAvailableImportNameCompletions_1178_);
lean_ctor_set_uint8(v___x_1180_, sizeof(void*)*1, v___x_1179_);
v___x_1181_ = l_Lean_Lsp_ImportCompletion_addCompletionItemData(v_uri_1154_, v_pos_1155_, v___x_1180_);
return v___x_1181_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_find___boxed(lean_object* v_uri_1182_, lean_object* v_pos_1183_, lean_object* v_text_1184_, lean_object* v_headerStx_1185_, lean_object* v_availableImports_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l_Lean_Lsp_ImportCompletion_find(v_uri_1182_, v_pos_1183_, v_text_1184_, v_headerStx_1185_, v_availableImports_1186_);
lean_dec_ref(v_availableImports_1186_);
lean_dec_ref(v_text_1184_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computeCompletions(lean_object* v_uri_1188_, lean_object* v_pos_1189_, lean_object* v_text_1190_, lean_object* v_headerStx_1191_){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Lean_Lsp_ImportCompletion_collectAvailableImports();
if (lean_ptr_tag(v___x_1193_) == 0)
{
lean_object* v_a_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1203_; 
v_a_1194_ = lean_ctor_get(v___x_1193_, 0);
v_isSharedCheck_1203_ = !lean_is_exclusive(v___x_1193_);
if (v_isSharedCheck_1203_ == 0)
{
v___x_1196_ = v___x_1193_;
v_isShared_1197_ = v_isSharedCheck_1203_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_a_1194_);
lean_dec(v___x_1193_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1203_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1201_; 
lean_inc_ref(v_pos_1189_);
lean_inc_ref(v_uri_1188_);
v___x_1198_ = l_Lean_Lsp_ImportCompletion_find(v_uri_1188_, v_pos_1189_, v_text_1190_, v_headerStx_1191_, v_a_1194_);
lean_dec(v_a_1194_);
v___x_1199_ = l_Lean_Lsp_ImportCompletion_addCompletionItemData(v_uri_1188_, v_pos_1189_, v___x_1198_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v___x_1199_);
v___x_1201_ = v___x_1196_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v___x_1199_);
v___x_1201_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
return v___x_1201_;
}
}
}
else
{
lean_object* v_a_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1211_; 
lean_dec(v_headerStx_1191_);
lean_dec_ref(v_pos_1189_);
lean_dec_ref(v_uri_1188_);
v_a_1204_ = lean_ctor_get(v___x_1193_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1193_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1206_ = v___x_1193_;
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_a_1204_);
lean_dec(v___x_1193_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1211_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v___x_1209_; 
if (v_isShared_1207_ == 0)
{
v___x_1209_ = v___x_1206_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_a_1204_);
v___x_1209_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
return v___x_1209_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Lsp_ImportCompletion_computeCompletions___boxed(lean_object* v_uri_1212_, lean_object* v_pos_1213_, lean_object* v_text_1214_, lean_object* v_headerStx_1215_, lean_object* v_a_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l_Lean_Lsp_ImportCompletion_computeCompletions(v_uri_1212_, v_pos_1213_, v_text_1214_, v_headerStx_1215_);
lean_dec_ref(v_text_1214_);
return v_res_1217_;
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
