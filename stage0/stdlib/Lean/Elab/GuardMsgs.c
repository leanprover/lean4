// Lean compiler output
// Module: Lean.Elab.GuardMsgs
// Imports: public import Lean.Elab.Notation public import Lean.Server.CodeActions.Attr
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* l_String_Slice_slice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_MessageLog_append(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t l_Lean_Message_isTrace(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_array_size(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_drop___redArg(lean_object*, lean_object*);
lean_object* l_Subarray_take___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Subarray_split___redArg(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Message_isTrace___boxed(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Syntax_setArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_FileWorker_EditableDocument_versionedIdentifier(lean_object*);
lean_object* l_Lean_FileMap_utf8RangeToLspRange(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_WorkspaceEdit_ofTextEdit(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_String_decidableLT___boxed(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_CodeAction_insertBuiltin(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Diff_Action_linePrefix(uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_elabCommandTopLevel(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageLog_empty;
lean_object* l_Lean_Language_SnapshotTask_get___redArg(lean_object*);
lean_object* l_Lean_Language_SnapshotTree_getAll(lean_object*);
lean_object* l_Lean_MessageLog_toList(lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_intercalate(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__0_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "guard_msgs"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__0_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__0_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__1_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "diff"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__1_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__1_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__2_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__0_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(149, 116, 183, 228, 179, 151, 45, 148)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__2_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__2_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__1_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(183, 103, 150, 225, 110, 223, 115, 232)}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__2_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__2_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__3_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "When true, show a diff between expected and actual messages if they don't match. "};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__3_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__3_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__4_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__3_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__4_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__4_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__0_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(172, 38, 186, 54, 247, 153, 194, 0)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__1_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(202, 100, 105, 248, 32, 123, 59, 131)}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_guard__msgs_diff;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@ "};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__1 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__1_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "..."};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__2 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__2_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__3 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__3_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "info:"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__4 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__4_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "warning:"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__5 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__5_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "error:"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__6 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__6_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "trace:"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__7 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__7_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9_value;
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":\n"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__10 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__10_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "guardMsgsFilterAction"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 4, 244, 232, 164, 150, 223, 103)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "token"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "check"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__3_value),LEAN_SCALAR_PTR_LITERAL(148, 15, 254, 184, 37, 99, 251, 84)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "drop"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__6_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__5_value),LEAN_SCALAR_PTR_LITERAL(134, 195, 191, 35, 155, 125, 225, 61)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__6_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pass"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__7_value),LEAN_SCALAR_PTR_LITERAL(130, 109, 187, 122, 38, 7, 169, 2)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "guardMsgsFilterSeverity"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 215, 239, 32, 31, 172, 250, 25)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(94, 247, 236, 102, 6, 79, 161, 127)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "info"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(177, 63, 183, 36, 16, 73, 158, 237)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "warning"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(255, 92, 21, 183, 34, 222, 2, 74)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(127, 232, 111, 183, 142, 221, 154, 104)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__9_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(125, 222, 92, 133, 213, 211, 83, 105)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__11_value;
static const lean_closure_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Message_isTrace___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__12_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "guardMsgsSpecElt"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 108, 205, 157, 13, 129, 29, 60)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "guardMsgsFilter"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(20, 187, 182, 29, 56, 60, 165, 253)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "guardMsgsWhitespace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__5_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(8, 106, 1, 198, 8, 55, 77, 8)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "guardMsgsOrdering"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__7_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(85, 53, 236, 42, 85, 133, 64, 61)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__7_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "guardMsgsPositions"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__8_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__9_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(41, 241, 109, 166, 211, 83, 245, 15)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__9_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "guardMsgsSubstring"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__10_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__11_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(23, 68, 193, 70, 193, 109, 117, 133)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__11_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__12_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(97, 134, 219, 90, 90, 45, 96, 32)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__14 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__14_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(234, 149, 90, 50, 108, 230, 18, 172)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "guardMsgsPositionsArg"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__16 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__16_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__17_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__16_value),LEAN_SCALAR_PTR_LITERAL(72, 235, 102, 225, 139, 166, 36, 119)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__17 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__17_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "guardMsgsOrderingArg"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__18 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__18_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__19_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__18_value),LEAN_SCALAR_PTR_LITERAL(126, 165, 201, 178, 250, 91, 17, 12)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__19 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__19_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__20 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__20_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__20_value),LEAN_SCALAR_PTR_LITERAL(255, 187, 8, 190, 181, 123, 198, 7)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "sorted"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__22 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__22_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__23_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__22_value),LEAN_SCALAR_PTR_LITERAL(242, 25, 158, 210, 170, 109, 109, 131)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__23 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__23_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "guardMsgsWhitespaceArg"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__24 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__24_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__25_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(133, 245, 235, 68, 150, 72, 242, 178)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__25 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__25_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "normalized"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__26 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__26_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__27_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__26_value),LEAN_SCALAR_PTR_LITERAL(204, 250, 226, 34, 169, 84, 107, 235)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__27 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__27_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lax"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__28 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__28_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 149, 26, 37, 31, 104, 89, 130)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__29_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__28_value),LEAN_SCALAR_PTR_LITERAL(205, 87, 76, 243, 164, 59, 221, 133)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__29 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__29_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__1_value)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__2_value)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__3_value)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "guardMsgsSpec"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__6_value),LEAN_SCALAR_PTR_LITERAL(172, 228, 141, 39, 164, 16, 16, 29)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__7_value;
static const lean_array_object l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__0_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__0_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_ = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__0_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__1_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__1_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_ = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__1_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__2_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "GuardMsgs"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__2_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_ = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__2_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__3_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "GuardMsgFailure"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__3_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_ = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__3_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__0_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__1_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__2_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(48, 139, 31, 76, 158, 95, 94, 217)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value_aux_3),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__3_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(83, 21, 237, 121, 74, 154, 128, 4)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_ = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_ = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_GuardMsgs_instTypeNameGuardMsgFailure = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__4_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\t\n"};
static const lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__0 = (const lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__1 = (const lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__1_value;
static lean_once_cell_t l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2;
static lean_once_cell_t l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3;
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "⏎\n"};
static const lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__1 = (const lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2;
static lean_once_cell_t l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3;
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " \n"};
static const lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__0 = (const lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__1 = (const lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__1_value;
static lean_once_cell_t l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2;
static lean_once_cell_t l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3;
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 3, .m_data = "⏎⏎\n"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = "\t⏎\n"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ⏎\n"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_removeTrailingWhitespaceMarker(lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___boxed(lean_object*);
static const lean_ctor_object l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1;
static lean_once_cell_t l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2;
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__0_value;
static const lean_array_object l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_decidableLT___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___boxed(lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unexpected doc string"};
static const lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__0 = (const lean_object*)&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__0_value;
static lean_once_cell_t l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1;
static const lean_string_object l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__2 = (const lean_object*)&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__2_value;
static const lean_string_object l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__3 = (const lean_object*)&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__3_value;
static const lean_string_object l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "commentBody"};
static const lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__4 = (const lean_object*)&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0 = (const lean_object*)&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0_value;
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0;
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Diff_0__Lean_Diff_matchPrefix_go___at___00Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14_spec__18(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0 = (const lean_object*)&l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0;
static lean_once_cell_t l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1;
LEAN_EXPORT lean_object* l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__0 = (const lean_object*)&l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__0_value;
static const lean_ctor_object l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__1 = (const lean_object*)&l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__1_value;
static const lean_ctor_object l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__0_value),((lean_object*)&l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__1_value)}};
static const lean_object* l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__2 = (const lean_object*)&l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "guardMsgsCmd"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(80, 121, 62, 112, 73, 11, 102, 99)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 65, .m_data = "❌️ Docstring on `#guard_msgs` does not match generated message:\n\n"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "---\n"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7_value_aux_0),((lean_object*)&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7_value_aux_1),((lean_object*)&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__3_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__6_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "elabGuardMsgs"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__0_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__1_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__2_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(48, 139, 31, 76, 158, 95, 94, 217)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 103, 231, 132, 249, 141, 167, 146)}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(137) << 1) | 1)),((lean_object*)(((size_t)(42) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(168) << 1) | 1)),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__0_value),((lean_object*)(((size_t)(42) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__1_value),((lean_object*)(((size_t)(31) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(137) << 1) | 1)),((lean_object*)(((size_t)(46) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(137) << 1) | 1)),((lean_object*)(((size_t)(59) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__3_value),((lean_object*)(((size_t)(46) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__4_value),((lean_object*)(((size_t)(59) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__1_value),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__8_value)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "/--\n"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\n-/\n"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "/-- "};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " -/\n"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Update #guard_msgs with generated message"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "quickfix"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*10 + 0, .m_other = 10, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__0_value),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__4_value;
static const lean_array_object l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1_value)}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354____boxed(lean_object*);
static const lean_string_object l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PANIC"};
static const lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__0 = (const lean_object*)&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__0_value;
static const lean_ctor_object l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1 = (const lean_object*)&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1_value;
static lean_once_cell_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2;
static lean_once_cell_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3;
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "guardPanicCmd"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 189, 140, 114, 132, 102, 231, 43)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Expected a PANIC but none was found"};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__2_value)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__3_value)}};
static const lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "elabGuardPanic"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__0_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__1_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__2_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(48, 139, 31, 76, 158, 95, 94, 217)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 172, 183, 87, 120, 30, 187, 134)}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_38_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__2_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
v___x_39_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__4_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
v___x_40_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0(v___x_38_, v___x_39_, v___x_40_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4____boxed(lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_();
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(lean_object* v_line_47_, lean_object* v_pos_48_){
_start:
{
lean_object* v_line_49_; lean_object* v_column_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v_line_49_ = lean_ctor_get(v_pos_48_, 0);
v_column_50_ = lean_ctor_get(v_pos_48_, 1);
v___x_51_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__0));
v___x_52_ = lean_nat_sub(v_line_49_, v_line_47_);
v___x_53_ = l_Nat_reprFast(v___x_52_);
lean_dec(v___x_52_);
v___x_54_ = lean_string_append(v___x_51_, v___x_53_);
lean_dec_ref(v___x_53_);
v___x_55_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__1));
v___x_56_ = lean_string_append(v___x_54_, v___x_55_);
v___x_57_ = l_Nat_reprFast(v_column_50_);
v___x_58_ = lean_string_append(v___x_56_, v___x_57_);
lean_dec_ref(v___x_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___boxed(lean_object* v_line_59_, lean_object* v_pos_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(v_line_59_, v_pos_60_);
lean_dec_ref(v_pos_60_);
lean_dec(v_line_59_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString(lean_object* v_msg_73_, lean_object* v_reportPos_x3f_74_){
_start:
{
lean_object* v___y_77_; lean_object* v___y_81_; uint32_t v___y_82_; lean_object* v___y_86_; lean_object* v_str_89_; lean_object* v_pos_98_; lean_object* v_endPos_99_; uint8_t v_severity_100_; lean_object* v_caption_101_; lean_object* v_data_102_; lean_object* v___y_104_; lean_object* v___y_105_; lean_object* v___y_106_; lean_object* v_str_117_; lean_object* v_str_129_; lean_object* v___y_140_; lean_object* v_str_144_; lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v_pos_98_ = lean_ctor_get(v_msg_73_, 1);
lean_inc_ref(v_pos_98_);
v_endPos_99_ = lean_ctor_get(v_msg_73_, 2);
lean_inc(v_endPos_99_);
v_severity_100_ = lean_ctor_get_uint8(v_msg_73_, sizeof(void*)*5 + 1);
v_caption_101_ = lean_ctor_get(v_msg_73_, 3);
v_data_102_ = lean_ctor_get(v_msg_73_, 4);
lean_inc(v_data_102_);
v___x_151_ = l_Lean_MessageData_toString(v_data_102_);
v___x_152_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_153_ = lean_string_dec_eq(v_caption_101_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_154_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__10));
lean_inc_ref(v_caption_101_);
v___x_155_ = lean_string_append(v_caption_101_, v___x_154_);
v___x_156_ = lean_string_append(v___x_155_, v___x_151_);
lean_dec_ref(v___x_151_);
v_str_144_ = v___x_156_;
goto v___jp_143_;
}
else
{
v_str_144_ = v___x_151_;
goto v___jp_143_;
}
v___jp_76_:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_79_ = lean_string_append(v___y_77_, v___x_78_);
return v___x_79_;
}
v___jp_80_:
{
uint32_t v___x_83_; uint8_t v___x_84_; 
v___x_83_ = 10;
v___x_84_ = lean_uint32_dec_eq(v___y_82_, v___x_83_);
if (v___x_84_ == 0)
{
v___y_77_ = v___y_81_;
goto v___jp_76_;
}
else
{
return v___y_81_;
}
}
v___jp_85_:
{
uint32_t v___x_87_; 
v___x_87_ = 65;
v___y_81_ = v___y_86_;
v___y_82_ = v___x_87_;
goto v___jp_80_;
}
v___jp_88_:
{
lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_90_ = lean_string_utf8_byte_size(v_str_89_);
v___x_91_ = lean_unsigned_to_nat(0u);
v___x_92_ = lean_nat_dec_eq(v___x_90_, v___x_91_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; lean_object* v___x_94_; 
lean_inc_ref(v_str_89_);
v___x_93_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_93_, 0, v_str_89_);
lean_ctor_set(v___x_93_, 1, v___x_91_);
lean_ctor_set(v___x_93_, 2, v___x_90_);
v___x_94_ = l_String_Slice_Pos_prev_x3f(v___x_93_, v___x_90_);
lean_dec_ref_known(v___x_93_, 3);
if (!lean_is_scalar(v___x_94_))
{
lean_object* v_val_95_; uint8_t v_decide_96_; 
v_val_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_val_95_);
lean_dec_ref_known(v___x_94_, 1);
v_decide_96_ = lean_nat_dec_eq(v_val_95_, v___x_90_);
if (v_decide_96_ == 0)
{
uint32_t v___x_97_; 
v___x_97_ = lean_string_utf8_get_fast(v_str_89_, v_val_95_);
lean_dec(v_val_95_);
v___y_81_ = v_str_89_;
v___y_82_ = v___x_97_;
goto v___jp_80_;
}
else
{
lean_dec(v_val_95_);
v___y_86_ = v_str_89_;
goto v___jp_85_;
}
}
else
{
v___y_86_ = v_str_89_;
goto v___jp_85_;
}
}
else
{
v___y_77_ = v_str_89_;
goto v___jp_76_;
}
}
v___jp_103_:
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_107_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__1));
v___x_108_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(v___y_105_, v_pos_98_);
lean_dec_ref(v_pos_98_);
v___x_109_ = lean_string_append(v___x_107_, v___x_108_);
lean_dec_ref(v___x_108_);
v___x_110_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__2));
v___x_111_ = lean_string_append(v___x_109_, v___x_110_);
v___x_112_ = lean_string_append(v___x_111_, v___y_106_);
lean_dec_ref(v___y_106_);
v___x_113_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_114_ = lean_string_append(v___x_112_, v___x_113_);
v___x_115_ = lean_string_append(v___x_114_, v___y_104_);
lean_dec_ref(v___y_104_);
v_str_89_ = v___x_115_;
goto v___jp_88_;
}
v___jp_116_:
{
if (lean_obj_tag(v_reportPos_x3f_74_) == 1)
{
if (!lean_is_scalar(v_endPos_99_))
{
lean_object* v_val_120_; lean_object* v_val_121_; lean_object* v_line_122_; lean_object* v_column_123_; lean_object* v_line_124_; uint8_t v___x_125_; 
v_val_120_ = lean_ctor_get(v_endPos_99_, 0);
lean_inc(v_val_120_);
lean_dec_ref_known(v_endPos_99_, 1);
v_val_121_ = lean_ctor_get(v_reportPos_x3f_74_, 0);
v_line_122_ = lean_ctor_get(v_val_120_, 0);
v_column_123_ = lean_ctor_get(v_val_120_, 1);
v_line_124_ = lean_ctor_get(v_pos_98_, 0);
v___x_125_ = lean_nat_dec_eq(v_line_122_, v_line_124_);
if (v___x_125_ == 0)
{
lean_object* v___x_126_; 
v___x_126_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(v_val_121_, v_val_120_);
lean_dec(v_val_120_);
v___y_104_ = v_str_117_;
v___y_105_ = v_val_121_;
v___y_106_ = v___x_126_;
goto v___jp_103_;
}
else
{
lean_object* v___x_127_; 
lean_inc(v_column_123_);
lean_dec(v_val_120_);
v___x_127_ = l_Nat_reprFast(v_column_123_);
lean_dec(v_column_123_);
v___y_104_ = v_str_117_;
v___y_105_ = v_val_121_;
v___y_106_ = v___x_127_;
goto v___jp_103_;
}
}
else
{
lean_object* v_val_118_; lean_object* v___x_119_; 
v_val_118_ = lean_ctor_get(v_reportPos_x3f_74_, 0);
v___x_119_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__3));
v___y_104_ = v_str_117_;
v___y_105_ = v_val_118_;
v___y_106_ = v___x_119_;
goto v___jp_103_;
}
}
else
{
lean_dec(v_endPos_99_);
lean_dec_ref(v_pos_98_);
v_str_89_ = v_str_117_;
goto v___jp_88_;
}
}
v___jp_128_:
{
uint8_t v___x_130_; 
v___x_130_ = l_Lean_Message_isTrace(v_msg_73_);
lean_dec_ref(v_msg_73_);
if (v___x_130_ == 0)
{
switch(v_severity_100_)
{
case 0:
{
lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_131_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__4));
v___x_132_ = lean_string_append(v___x_131_, v_str_129_);
lean_dec_ref(v_str_129_);
v_str_117_ = v___x_132_;
goto v___jp_116_;
}
case 1:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__5));
v___x_134_ = lean_string_append(v___x_133_, v_str_129_);
lean_dec_ref(v_str_129_);
v_str_117_ = v___x_134_;
goto v___jp_116_;
}
case 2:
{
lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_135_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__6));
v___x_136_ = lean_string_append(v___x_135_, v_str_129_);
lean_dec_ref(v_str_129_);
v_str_117_ = v___x_136_;
goto v___jp_116_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__7));
v___x_138_ = lean_string_append(v___x_137_, v_str_129_);
lean_dec_ref(v_str_129_);
v_str_117_ = v___x_138_;
goto v___jp_116_;
}
}
v___jp_139_:
{
lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_141_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8));
v___x_142_ = lean_string_append(v___x_141_, v___y_140_);
lean_dec_ref(v___y_140_);
v_str_129_ = v___x_142_;
goto v___jp_128_;
}
v___jp_143_:
{
lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_145_ = lean_string_utf8_byte_size(v_str_144_);
v___x_146_ = lean_unsigned_to_nat(1u);
v___x_147_ = lean_nat_dec_le(v___x_146_, v___x_145_);
if (v___x_147_ == 0)
{
v___y_140_ = v_str_144_;
goto v___jp_139_;
}
else
{
lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_148_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_149_ = lean_unsigned_to_nat(0u);
v___x_150_ = lean_string_memcmp(v_str_144_, v___x_148_, v___x_149_, v___x_149_, v___x_146_);
if (v___x_150_ == 0)
{
v___y_140_ = v_str_144_;
goto v___jp_139_;
}
else
{
v_str_129_ = v_str_144_;
goto v___jp_128_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___boxed(lean_object* v_msg_157_, lean_object* v_reportPos_x3f_158_, lean_object* v_a_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString(v_msg_157_, v_reportPos_x3f_158_);
lean_dec(v_reportPos_x3f_158_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorIdx___impl(uint8_t v_x_161_){
_start:
{
lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_162_ = lean_box(v_x_161_);
v___x_163_ = lean_obj_tag_nat(v___x_162_);
lean_dec(v___x_162_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorIdx___impl___boxed(lean_object* v_x_164_){
_start:
{
uint8_t v_x_4__boxed_165_; lean_object* v_res_166_; 
v_x_4__boxed_165_ = lean_unbox(v_x_164_);
v_res_166_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorIdx___impl(v_x_4__boxed_165_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___redArg(lean_object* v_k_167_){
_start:
{
lean_inc(v_k_167_);
return v_k_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___redArg___boxed(lean_object* v_k_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___redArg(v_k_168_);
lean_dec(v_k_168_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim(lean_object* v_motive_170_, lean_object* v_ctorIdx_171_, uint8_t v_t_172_, lean_object* v_h_173_, lean_object* v_k_174_){
_start:
{
lean_inc(v_k_174_);
return v_k_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___boxed(lean_object* v_motive_175_, lean_object* v_ctorIdx_176_, lean_object* v_t_177_, lean_object* v_h_178_, lean_object* v_k_179_){
_start:
{
uint8_t v_t_boxed_180_; lean_object* v_res_181_; 
v_t_boxed_180_ = lean_unbox(v_t_177_);
v_res_181_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim(v_motive_175_, v_ctorIdx_176_, v_t_boxed_180_, v_h_178_, v_k_179_);
lean_dec(v_k_179_);
lean_dec(v_ctorIdx_176_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___redArg(lean_object* v_check_182_){
_start:
{
lean_inc(v_check_182_);
return v_check_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___redArg___boxed(lean_object* v_check_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___redArg(v_check_183_);
lean_dec(v_check_183_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim(lean_object* v_motive_185_, uint8_t v_t_186_, lean_object* v_h_187_, lean_object* v_check_188_){
_start:
{
lean_inc(v_check_188_);
return v_check_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___boxed(lean_object* v_motive_189_, lean_object* v_t_190_, lean_object* v_h_191_, lean_object* v_check_192_){
_start:
{
uint8_t v_t_boxed_193_; lean_object* v_res_194_; 
v_t_boxed_193_ = lean_unbox(v_t_190_);
v_res_194_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim(v_motive_189_, v_t_boxed_193_, v_h_191_, v_check_192_);
lean_dec(v_check_192_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___redArg(lean_object* v_drop_195_){
_start:
{
lean_inc(v_drop_195_);
return v_drop_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___redArg___boxed(lean_object* v_drop_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___redArg(v_drop_196_);
lean_dec(v_drop_196_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim(lean_object* v_motive_198_, uint8_t v_t_199_, lean_object* v_h_200_, lean_object* v_drop_201_){
_start:
{
lean_inc(v_drop_201_);
return v_drop_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___boxed(lean_object* v_motive_202_, lean_object* v_t_203_, lean_object* v_h_204_, lean_object* v_drop_205_){
_start:
{
uint8_t v_t_boxed_206_; lean_object* v_res_207_; 
v_t_boxed_206_ = lean_unbox(v_t_203_);
v_res_207_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim(v_motive_202_, v_t_boxed_206_, v_h_204_, v_drop_205_);
lean_dec(v_drop_205_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___redArg(lean_object* v_pass_208_){
_start:
{
lean_inc(v_pass_208_);
return v_pass_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___redArg___boxed(lean_object* v_pass_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___redArg(v_pass_209_);
lean_dec(v_pass_209_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim(lean_object* v_motive_211_, uint8_t v_t_212_, lean_object* v_h_213_, lean_object* v_pass_214_){
_start:
{
lean_inc(v_pass_214_);
return v_pass_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___boxed(lean_object* v_motive_215_, lean_object* v_t_216_, lean_object* v_h_217_, lean_object* v_pass_218_){
_start:
{
uint8_t v_t_boxed_219_; lean_object* v_res_220_; 
v_t_boxed_219_ = lean_unbox(v_t_216_);
v_res_220_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim(v_motive_215_, v_t_boxed_219_, v_h_217_, v_pass_218_);
lean_dec(v_pass_218_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorIdx___impl(uint8_t v_x_221_){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_222_ = lean_box(v_x_221_);
v___x_223_ = lean_obj_tag_nat(v___x_222_);
lean_dec(v___x_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorIdx___impl___boxed(lean_object* v_x_224_){
_start:
{
uint8_t v_x_4__boxed_225_; lean_object* v_res_226_; 
v_x_4__boxed_225_ = lean_unbox(v_x_224_);
v_res_226_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorIdx___impl(v_x_4__boxed_225_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___redArg(lean_object* v_k_227_){
_start:
{
lean_inc(v_k_227_);
return v_k_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___redArg___boxed(lean_object* v_k_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___redArg(v_k_228_);
lean_dec(v_k_228_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim(lean_object* v_motive_230_, lean_object* v_ctorIdx_231_, uint8_t v_t_232_, lean_object* v_h_233_, lean_object* v_k_234_){
_start:
{
lean_inc(v_k_234_);
return v_k_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___boxed(lean_object* v_motive_235_, lean_object* v_ctorIdx_236_, lean_object* v_t_237_, lean_object* v_h_238_, lean_object* v_k_239_){
_start:
{
uint8_t v_t_boxed_240_; lean_object* v_res_241_; 
v_t_boxed_240_ = lean_unbox(v_t_237_);
v_res_241_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim(v_motive_235_, v_ctorIdx_236_, v_t_boxed_240_, v_h_238_, v_k_239_);
lean_dec(v_k_239_);
lean_dec(v_ctorIdx_236_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___redArg(lean_object* v_exact_242_){
_start:
{
lean_inc(v_exact_242_);
return v_exact_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___redArg___boxed(lean_object* v_exact_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___redArg(v_exact_243_);
lean_dec(v_exact_243_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim(lean_object* v_motive_245_, uint8_t v_t_246_, lean_object* v_h_247_, lean_object* v_exact_248_){
_start:
{
lean_inc(v_exact_248_);
return v_exact_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___boxed(lean_object* v_motive_249_, lean_object* v_t_250_, lean_object* v_h_251_, lean_object* v_exact_252_){
_start:
{
uint8_t v_t_boxed_253_; lean_object* v_res_254_; 
v_t_boxed_253_ = lean_unbox(v_t_250_);
v_res_254_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim(v_motive_249_, v_t_boxed_253_, v_h_251_, v_exact_252_);
lean_dec(v_exact_252_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___redArg(lean_object* v_normalized_255_){
_start:
{
lean_inc(v_normalized_255_);
return v_normalized_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___redArg___boxed(lean_object* v_normalized_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___redArg(v_normalized_256_);
lean_dec(v_normalized_256_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim(lean_object* v_motive_258_, uint8_t v_t_259_, lean_object* v_h_260_, lean_object* v_normalized_261_){
_start:
{
lean_inc(v_normalized_261_);
return v_normalized_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___boxed(lean_object* v_motive_262_, lean_object* v_t_263_, lean_object* v_h_264_, lean_object* v_normalized_265_){
_start:
{
uint8_t v_t_boxed_266_; lean_object* v_res_267_; 
v_t_boxed_266_ = lean_unbox(v_t_263_);
v_res_267_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim(v_motive_262_, v_t_boxed_266_, v_h_264_, v_normalized_265_);
lean_dec(v_normalized_265_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___redArg(lean_object* v_lax_268_){
_start:
{
lean_inc(v_lax_268_);
return v_lax_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___redArg___boxed(lean_object* v_lax_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___redArg(v_lax_269_);
lean_dec(v_lax_269_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim(lean_object* v_motive_271_, uint8_t v_t_272_, lean_object* v_h_273_, lean_object* v_lax_274_){
_start:
{
lean_inc(v_lax_274_);
return v_lax_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___boxed(lean_object* v_motive_275_, lean_object* v_t_276_, lean_object* v_h_277_, lean_object* v_lax_278_){
_start:
{
uint8_t v_t_boxed_279_; lean_object* v_res_280_; 
v_t_boxed_279_ = lean_unbox(v_t_276_);
v_res_280_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim(v_motive_275_, v_t_boxed_279_, v_h_277_, v_lax_278_);
lean_dec(v_lax_278_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorIdx___impl(uint8_t v_x_281_){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_box(v_x_281_);
v___x_283_ = lean_obj_tag_nat(v___x_282_);
lean_dec(v___x_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorIdx___impl___boxed(lean_object* v_x_284_){
_start:
{
uint8_t v_x_4__boxed_285_; lean_object* v_res_286_; 
v_x_4__boxed_285_ = lean_unbox(v_x_284_);
v_res_286_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorIdx___impl(v_x_4__boxed_285_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___redArg(lean_object* v_k_287_){
_start:
{
lean_inc(v_k_287_);
return v_k_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___redArg___boxed(lean_object* v_k_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___redArg(v_k_288_);
lean_dec(v_k_288_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim(lean_object* v_motive_290_, lean_object* v_ctorIdx_291_, uint8_t v_t_292_, lean_object* v_h_293_, lean_object* v_k_294_){
_start:
{
lean_inc(v_k_294_);
return v_k_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___boxed(lean_object* v_motive_295_, lean_object* v_ctorIdx_296_, lean_object* v_t_297_, lean_object* v_h_298_, lean_object* v_k_299_){
_start:
{
uint8_t v_t_boxed_300_; lean_object* v_res_301_; 
v_t_boxed_300_ = lean_unbox(v_t_297_);
v_res_301_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim(v_motive_295_, v_ctorIdx_296_, v_t_boxed_300_, v_h_298_, v_k_299_);
lean_dec(v_k_299_);
lean_dec(v_ctorIdx_296_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___redArg(lean_object* v_exact_302_){
_start:
{
lean_inc(v_exact_302_);
return v_exact_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___redArg___boxed(lean_object* v_exact_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___redArg(v_exact_303_);
lean_dec(v_exact_303_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim(lean_object* v_motive_305_, uint8_t v_t_306_, lean_object* v_h_307_, lean_object* v_exact_308_){
_start:
{
lean_inc(v_exact_308_);
return v_exact_308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___boxed(lean_object* v_motive_309_, lean_object* v_t_310_, lean_object* v_h_311_, lean_object* v_exact_312_){
_start:
{
uint8_t v_t_boxed_313_; lean_object* v_res_314_; 
v_t_boxed_313_ = lean_unbox(v_t_310_);
v_res_314_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim(v_motive_309_, v_t_boxed_313_, v_h_311_, v_exact_312_);
lean_dec(v_exact_312_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___redArg(lean_object* v_sorted_315_){
_start:
{
lean_inc(v_sorted_315_);
return v_sorted_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___redArg___boxed(lean_object* v_sorted_316_){
_start:
{
lean_object* v_res_317_; 
v_res_317_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___redArg(v_sorted_316_);
lean_dec(v_sorted_316_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim(lean_object* v_motive_318_, uint8_t v_t_319_, lean_object* v_h_320_, lean_object* v_sorted_321_){
_start:
{
lean_inc(v_sorted_321_);
return v_sorted_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___boxed(lean_object* v_motive_322_, lean_object* v_t_323_, lean_object* v_h_324_, lean_object* v_sorted_325_){
_start:
{
uint8_t v_t_boxed_326_; lean_object* v_res_327_; 
v_t_boxed_326_ = lean_unbox(v_t_323_);
v_res_327_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim(v_motive_322_, v_t_boxed_326_, v_h_324_, v_sorted_325_);
lean_dec(v_sorted_325_);
return v_res_327_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_328_ = lean_box(0);
v___x_329_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
lean_ctor_set(v___x_330_, 1, v___x_328_);
return v___x_330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg(){
_start:
{
lean_object* v___x_332_; uint8_t v_tag_333_; 
v___x_332_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0);
v_tag_333_ = 1;
struct lean_results_1 _res = {v___x_332_, v_tag_333_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___boxed(lean_object* v___y_334_){
_start:
{
lean_object* v_res_335_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
return v_res_335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0(lean_object* v_00_u03b1_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___boxed(lean_object* v_00_u03b1_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v_res_346_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0(v_00_u03b1_342_, v___y_343_, v___y_344_);
v_res_346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_346_, 0, _res.v0);
}
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
return v_res_346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction(lean_object* v_action_x3f_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
if (lean_obj_tag(v_action_x3f_364_) == 1)
{
lean_object* v_val_368_; lean_object* v___x_369_; uint8_t v___x_370_; 
v_val_368_ = lean_ctor_get(v_action_x3f_364_, 0);
lean_inc_n(v_val_368_, 2);
lean_dec_ref_known(v_action_x3f_364_, 1);
v___x_369_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__1));
v___x_370_ = l_Lean_Syntax_isOfKind(v_val_368_, v___x_369_);
if (v___x_370_ == 0)
{
lean_dec(v_val_368_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
else
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_373_ = lean_unsigned_to_nat(0u);
v___x_374_ = l_Lean_Syntax_getArg(v_val_368_, v___x_373_);
lean_dec(v_val_368_);
v___x_375_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__4));
lean_inc(v___x_374_);
v___x_376_ = l_Lean_Syntax_isOfKind(v___x_374_, v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_377_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__6));
lean_inc(v___x_374_);
v___x_378_ = l_Lean_Syntax_isOfKind(v___x_374_, v___x_377_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; uint8_t v___x_380_; 
v___x_379_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__8));
v___x_380_ = l_Lean_Syntax_isOfKind(v___x_374_, v___x_379_);
if (v___x_380_ == 0)
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
else
{
uint8_t v___x_383_; uint8_t v_tag_384_; lean_object* v___x_385_; 
v___x_383_ = 2;
v_tag_384_ = 0;
v___x_385_ = lean_box(v___x_383_);
struct lean_results_1 _res = {v___x_385_, v_tag_384_};
return _res;
}
}
else
{
uint8_t v___x_386_; uint8_t v_tag_387_; lean_object* v___x_388_; 
lean_dec(v___x_374_);
v___x_386_ = 1;
v_tag_387_ = 0;
v___x_388_ = lean_box(v___x_386_);
struct lean_results_1 _res = {v___x_388_, v_tag_387_};
return _res;
}
}
else
{
uint8_t v___x_389_; uint8_t v_tag_390_; lean_object* v___x_391_; 
lean_dec(v___x_374_);
v___x_389_ = 0;
v_tag_390_ = 0;
v___x_391_ = lean_box(v___x_389_);
struct lean_results_1 _res = {v___x_391_, v_tag_390_};
return _res;
}
}
}
else
{
uint8_t v___x_392_; uint8_t v_tag_393_; lean_object* v___x_394_; 
lean_dec(v_action_x3f_364_);
v___x_392_ = 0;
v_tag_393_ = 0;
v___x_394_ = lean_box(v___x_392_);
struct lean_results_1 _res = {v___x_394_, v_tag_393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___boxed(lean_object* v_action_x3f_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction(v_action_x3f_395_, v_a_396_, v_a_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
return v_res_399_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0(uint8_t v___x_400_, lean_object* v_x_401_){
_start:
{
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0___boxed(lean_object* v___x_402_, lean_object* v_x_403_){
_start:
{
uint8_t v___x_492__boxed_404_; uint8_t v_res_405_; lean_object* v_r_406_; 
v___x_492__boxed_404_ = lean_unbox(v___x_402_);
v_res_405_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0(v___x_492__boxed_404_, v_x_403_);
lean_dec_ref(v_x_403_);
v_r_406_ = lean_box(v_res_405_);
return v_r_406_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1(uint8_t v___x_407_, lean_object* v_msg_408_){
_start:
{
uint8_t v___x_409_; 
v___x_409_ = l_Lean_Message_isTrace(v_msg_408_);
if (v___x_409_ == 0)
{
uint8_t v_severity_410_; uint8_t v___x_411_; uint8_t v___x_412_; 
v_severity_410_ = lean_ctor_get_uint8(v_msg_408_, sizeof(void*)*5 + 1);
v___x_411_ = 2;
v___x_412_ = l_Lean_instBEqMessageSeverity_beq(v_severity_410_, v___x_411_);
return v___x_412_;
}
else
{
return v___x_407_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1___boxed(lean_object* v___x_413_, lean_object* v_msg_414_){
_start:
{
uint8_t v___x_498__boxed_415_; uint8_t v_res_416_; lean_object* v_r_417_; 
v___x_498__boxed_415_ = lean_unbox(v___x_413_);
v_res_416_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1(v___x_498__boxed_415_, v_msg_414_);
lean_dec_ref(v_msg_414_);
v_r_417_ = lean_box(v_res_416_);
return v_r_417_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2(uint8_t v___x_418_, lean_object* v_msg_419_){
_start:
{
uint8_t v___x_420_; 
v___x_420_ = l_Lean_Message_isTrace(v_msg_419_);
if (v___x_420_ == 0)
{
uint8_t v_severity_421_; uint8_t v___x_422_; uint8_t v___x_423_; 
v_severity_421_ = lean_ctor_get_uint8(v_msg_419_, sizeof(void*)*5 + 1);
v___x_422_ = 1;
v___x_423_ = l_Lean_instBEqMessageSeverity_beq(v_severity_421_, v___x_422_);
return v___x_423_;
}
else
{
return v___x_418_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2___boxed(lean_object* v___x_424_, lean_object* v_msg_425_){
_start:
{
uint8_t v___x_507__boxed_426_; uint8_t v_res_427_; lean_object* v_r_428_; 
v___x_507__boxed_426_ = lean_unbox(v___x_424_);
v_res_427_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2(v___x_507__boxed_426_, v_msg_425_);
lean_dec_ref(v_msg_425_);
v_r_428_ = lean_box(v_res_427_);
return v_r_428_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3(uint8_t v___x_429_, lean_object* v_msg_430_){
_start:
{
uint8_t v___x_431_; 
v___x_431_ = l_Lean_Message_isTrace(v_msg_430_);
if (v___x_431_ == 0)
{
uint8_t v_severity_432_; uint8_t v___x_433_; uint8_t v___x_434_; 
v_severity_432_ = lean_ctor_get_uint8(v_msg_430_, sizeof(void*)*5 + 1);
v___x_433_ = 0;
v___x_434_ = l_Lean_instBEqMessageSeverity_beq(v_severity_432_, v___x_433_);
return v___x_434_;
}
else
{
return v___x_429_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3___boxed(lean_object* v___x_435_, lean_object* v_msg_436_){
_start:
{
uint8_t v___x_516__boxed_437_; uint8_t v_res_438_; lean_object* v_r_439_; 
v___x_516__boxed_437_ = lean_unbox(v___x_435_);
v_res_438_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3(v___x_516__boxed_437_, v_msg_436_);
lean_dec_ref(v_msg_436_);
v_r_439_ = lean_box(v_res_438_);
return v_r_439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(lean_object* v_x_465_){
_start:
{
lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_467_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__1));
lean_inc(v_x_465_);
v___x_468_ = l_Lean_Syntax_isOfKind(v_x_465_, v___x_467_);
if (v___x_468_ == 0)
{
lean_dec(v_x_465_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
else
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_471_ = lean_unsigned_to_nat(0u);
v___x_472_ = l_Lean_Syntax_getArg(v_x_465_, v___x_471_);
lean_dec(v_x_465_);
v___x_473_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__3));
lean_inc(v___x_472_);
v___x_474_ = l_Lean_Syntax_isOfKind(v___x_472_, v___x_473_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; uint8_t v___x_476_; 
v___x_475_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__5));
lean_inc(v___x_472_);
v___x_476_ = l_Lean_Syntax_isOfKind(v___x_472_, v___x_475_);
if (v___x_476_ == 0)
{
lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_477_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__7));
lean_inc(v___x_472_);
v___x_478_ = l_Lean_Syntax_isOfKind(v___x_472_, v___x_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; uint8_t v___x_480_; 
v___x_479_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__9));
lean_inc(v___x_472_);
v___x_480_ = l_Lean_Syntax_isOfKind(v___x_472_, v___x_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; uint8_t v___x_482_; 
v___x_481_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__11));
v___x_482_ = l_Lean_Syntax_isOfKind(v___x_472_, v___x_481_);
if (v___x_482_ == 0)
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
else
{
lean_object* v___x_485_; lean_object* v___f_486_; uint8_t v_tag_487_; 
v___x_485_ = lean_box(v___x_482_);
v___f_486_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_486_, 0, v___x_485_);
v_tag_487_ = 0;
struct lean_results_1 _res = {v___f_486_, v_tag_487_};
return _res;
}
}
else
{
lean_object* v___x_488_; lean_object* v___f_489_; uint8_t v_tag_490_; 
lean_dec(v___x_472_);
v___x_488_ = lean_box(v___x_478_);
v___f_489_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_489_, 0, v___x_488_);
v_tag_490_ = 0;
struct lean_results_1 _res = {v___f_489_, v_tag_490_};
return _res;
}
}
else
{
lean_object* v___x_491_; lean_object* v___f_492_; uint8_t v_tag_493_; 
lean_dec(v___x_472_);
v___x_491_ = lean_box(v___x_476_);
v___f_492_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_492_, 0, v___x_491_);
v_tag_493_ = 0;
struct lean_results_1 _res = {v___f_492_, v_tag_493_};
return _res;
}
}
else
{
lean_object* v___x_494_; lean_object* v___f_495_; uint8_t v_tag_496_; 
lean_dec(v___x_472_);
v___x_494_ = lean_box(v___x_474_);
v___f_495_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3___boxed), 2, 1);
lean_closure_set(v___f_495_, 0, v___x_494_);
v_tag_496_ = 0;
struct lean_results_1 _res = {v___f_495_, v_tag_496_};
return _res;
}
}
else
{
lean_object* v___f_497_; uint8_t v_tag_498_; 
lean_dec(v___x_472_);
v___f_497_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__12));
v_tag_498_ = 0;
struct lean_results_1 _res = {v___f_497_, v_tag_498_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___boxed(lean_object* v_x_499_, lean_object* v_a_500_){
_start:
{
lean_object* v_res_501_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(v_x_499_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
return v_res_501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity(lean_object* v_x_502_, lean_object* v_a_503_, lean_object* v_a_504_){
_start:
{
return l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(v_x_502_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___boxed(lean_object* v_x_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
lean_object* v_res_512_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity(v_x_508_, v_a_509_, v_a_510_);
v_res_512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_512_, 0, _res.v0);
}
lean_dec(v_a_510_);
lean_dec_ref(v_a_509_);
return v_res_512_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0(lean_object* v_x_513_){
_start:
{
uint8_t v___x_514_; 
v___x_514_ = 0;
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0___boxed(lean_object* v_x_515_){
_start:
{
uint8_t v_res_516_; lean_object* v_r_517_; 
v_res_516_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0(v_x_515_);
lean_dec_ref(v_x_515_);
v_r_517_ = lean_box(v_res_516_);
return v_r_517_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1(lean_object* v_snd_518_, lean_object* v___y_519_){
_start:
{
if (!lean_is_scalar(v_snd_518_))
{
lean_object* v_val_521_; lean_object* v___x_522_; uint8_t v___x_523_; 
v_val_521_ = lean_ctor_get(v_snd_518_, 0);
lean_inc(v_val_521_);
lean_dec_ref_known(v_snd_518_, 1);
v___x_522_ = lean_apply_1(v_val_521_, v___y_519_);
v___x_523_ = lean_unbox(v___x_522_);
return v___x_523_;
}
else
{
uint8_t v___x_520_; 
lean_dec_ref(v___y_519_);
v___x_520_ = 0;
return v___x_520_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1___boxed(lean_object* v_snd_524_, lean_object* v___y_525_){
_start:
{
uint8_t v_res_526_; lean_object* v_r_527_; 
v_res_526_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1(v_snd_524_, v___y_525_);
v_r_527_ = lean_box(v_res_526_);
return v_r_527_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0(lean_object* v_a_528_, lean_object* v_snd_529_, uint8_t v_a_530_, lean_object* v___y_531_){
_start:
{
lean_object* v___x_532_; uint8_t v___x_533_; 
lean_inc_ref(v___y_531_);
v___x_532_ = lean_apply_1(v_a_528_, v___y_531_);
v___x_533_ = lean_unbox(v___x_532_);
if (v___x_533_ == 0)
{
if (!lean_is_scalar(v_snd_529_))
{
lean_object* v_val_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v_val_535_ = lean_ctor_get(v_snd_529_, 0);
lean_inc(v_val_535_);
lean_dec_ref_known(v_snd_529_, 1);
v___x_536_ = lean_apply_1(v_val_535_, v___y_531_);
v___x_537_ = lean_unbox(v___x_536_);
return v___x_537_;
}
else
{
uint8_t v___x_534_; 
lean_dec_ref(v___y_531_);
v___x_534_ = 2;
return v___x_534_;
}
}
else
{
lean_dec_ref(v___y_531_);
lean_dec(v_snd_529_);
return v_a_530_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0___boxed(lean_object* v_a_538_, lean_object* v_snd_539_, lean_object* v_a_540_, lean_object* v___y_541_){
_start:
{
uint8_t v_a_4750__boxed_542_; uint8_t v_res_543_; lean_object* v_r_544_; 
v_a_4750__boxed_542_ = lean_unbox(v_a_540_);
v_res_543_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0(v_a_538_, v_snd_539_, v_a_4750__boxed_542_, v___y_541_);
v_r_544_ = lean_box(v_res_543_);
return v_r_544_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0(lean_object* v_as_605_, size_t v_sz_606_, size_t v_i_607_, lean_object* v_b_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
lean_object* v_a_613_; uint8_t v___x_618_; 
v___x_618_ = lean_usize_dec_lt(v_i_607_, v_sz_606_);
if (v___x_618_ == 0)
{
uint8_t v_tag_619_; 
v_tag_619_ = 0;
struct lean_results_1 _res = {v_b_608_, v_tag_619_};
return _res;
}
else
{
lean_object* v_snd_620_; lean_object* v_snd_621_; lean_object* v_snd_622_; lean_object* v_fst_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_856_; 
v_snd_620_ = lean_ctor_get(v_b_608_, 1);
lean_inc(v_snd_620_);
v_snd_621_ = lean_ctor_get(v_snd_620_, 1);
lean_inc(v_snd_621_);
v_snd_622_ = lean_ctor_get(v_snd_621_, 1);
lean_inc(v_snd_622_);
v_fst_623_ = lean_ctor_get(v_b_608_, 0);
v_isSharedCheck_856_ = !lean_is_exclusive(v_b_608_);
if (v_isSharedCheck_856_ == 0)
{
lean_object* v_unused_857_; 
v_unused_857_ = lean_ctor_get(v_b_608_, 1);
lean_dec(v_unused_857_);
v___x_625_ = v_b_608_;
v_isShared_626_ = v_isSharedCheck_856_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_fst_623_);
lean_dec(v_b_608_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_856_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v_fst_627_; lean_object* v___x_629_; uint8_t v_isShared_630_; uint8_t v_isSharedCheck_854_; 
v_fst_627_ = lean_ctor_get(v_snd_620_, 0);
v_isSharedCheck_854_ = !lean_is_exclusive(v_snd_620_);
if (v_isSharedCheck_854_ == 0)
{
lean_object* v_unused_855_; 
v_unused_855_ = lean_ctor_get(v_snd_620_, 1);
lean_dec(v_unused_855_);
v___x_629_ = v_snd_620_;
v_isShared_630_ = v_isSharedCheck_854_;
goto v_resetjp_628_;
}
else
{
lean_inc(v_fst_627_);
lean_dec(v_snd_620_);
v___x_629_ = lean_box(0);
v_isShared_630_ = v_isSharedCheck_854_;
goto v_resetjp_628_;
}
v_resetjp_628_:
{
lean_object* v_fst_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_852_; 
v_fst_631_ = lean_ctor_get(v_snd_621_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v_snd_621_);
if (v_isSharedCheck_852_ == 0)
{
lean_object* v_unused_853_; 
v_unused_853_ = lean_ctor_get(v_snd_621_, 1);
lean_dec(v_unused_853_);
v___x_633_ = v_snd_621_;
v_isShared_634_ = v_isSharedCheck_852_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_fst_631_);
lean_dec(v_snd_621_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_852_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v_fst_635_; lean_object* v_snd_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_851_; 
v_fst_635_ = lean_ctor_get(v_snd_622_, 0);
v_snd_636_ = lean_ctor_get(v_snd_622_, 1);
v_isSharedCheck_851_ = !lean_is_exclusive(v_snd_622_);
if (v_isSharedCheck_851_ == 0)
{
v___x_638_ = v_snd_622_;
v_isShared_639_ = v_isSharedCheck_851_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_snd_636_);
lean_inc(v_fst_635_);
lean_dec(v_snd_622_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_851_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v_a_640_; lean_object* v___x_641_; uint8_t v___x_642_; 
v_a_640_ = lean_array_uget_borrowed(v_as_605_, v_i_607_);
v___x_641_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1));
lean_inc(v_a_640_);
v___x_642_ = l_Lean_Syntax_isOfKind(v_a_640_, v___x_641_);
if (v___x_642_ == 0)
{
lean_object* v___y_643_; uint8_t v___y_644_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_643_ = _res.v0;
v___y_644_ = _res.v1;
}
if (v___y_644_ == 0)
{
lean_object* v___x_646_; 
lean_dec(v___y_643_);
if (v_isShared_639_ == 0)
{
v___x_646_ = v___x_638_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_fst_635_);
lean_ctor_set(v_reuseFailAlloc_656_, 1, v_snd_636_);
v___x_646_ = v_reuseFailAlloc_656_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
lean_object* v___x_648_; 
if (v_isShared_634_ == 0)
{
lean_ctor_set(v___x_633_, 1, v___x_646_);
v___x_648_ = v___x_633_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_fst_631_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v___x_646_);
v___x_648_ = v_reuseFailAlloc_655_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
lean_object* v___x_650_; 
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 1, v___x_648_);
v___x_650_ = v___x_629_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_fst_627_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v___x_648_);
v___x_650_ = v_reuseFailAlloc_654_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
lean_object* v___x_652_; 
if (v_isShared_626_ == 0)
{
lean_ctor_set(v___x_625_, 1, v___x_650_);
v___x_652_ = v___x_625_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_fst_623_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v___x_650_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
v_a_613_ = v___x_652_;
goto v___jp_612_;
}
}
}
}
}
else
{
uint8_t v_tag_657_; 
lean_del_object(v___x_638_);
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_del_object(v___x_633_);
lean_dec(v_fst_631_);
lean_del_object(v___x_629_);
lean_dec(v_fst_627_);
lean_del_object(v___x_625_);
lean_dec(v_fst_623_);
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_643_, v_tag_657_};
return _res;
}
}
else
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v_action_x3f_661_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_658_ = lean_unsigned_to_nat(0u);
v___x_659_ = l_Lean_Syntax_getArg(v_a_640_, v___x_658_);
v___x_686_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__3));
lean_inc(v___x_659_);
v___x_687_ = l_Lean_Syntax_isOfKind(v___x_659_, v___x_686_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; uint8_t v___x_689_; 
lean_del_object(v___x_638_);
lean_del_object(v___x_633_);
lean_del_object(v___x_629_);
lean_del_object(v___x_625_);
v___x_688_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__5));
lean_inc(v___x_659_);
v___x_689_ = l_Lean_Syntax_isOfKind(v___x_659_, v___x_688_);
if (v___x_689_ == 0)
{
lean_object* v___x_690_; uint8_t v_reportPositions_691_; 
v___x_690_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__7));
lean_inc(v___x_659_);
v_reportPositions_691_ = l_Lean_Syntax_isOfKind(v___x_659_, v___x_690_);
if (v_reportPositions_691_ == 0)
{
lean_object* v___x_692_; uint8_t v___x_693_; 
v___x_692_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__9));
lean_inc(v___x_659_);
v___x_693_ = l_Lean_Syntax_isOfKind(v___x_659_, v___x_692_);
if (v___x_693_ == 0)
{
lean_object* v___x_694_; uint8_t v___x_695_; 
v___x_694_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__11));
lean_inc(v___x_659_);
v___x_695_ = l_Lean_Syntax_isOfKind(v___x_659_, v___x_694_);
if (v___x_695_ == 0)
{
lean_object* v___y_696_; uint8_t v___y_697_; 
lean_dec(v___x_659_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_696_ = _res.v0;
v___y_697_ = _res.v1;
}
if (v___y_697_ == 0)
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
lean_dec(v___y_696_);
v___x_698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_698_, 0, v_fst_635_);
lean_ctor_set(v___x_698_, 1, v_snd_636_);
v___x_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_699_, 0, v_fst_631_);
lean_ctor_set(v___x_699_, 1, v___x_698_);
v___x_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_700_, 0, v_fst_627_);
lean_ctor_set(v___x_700_, 1, v___x_699_);
v___x_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_701_, 0, v_fst_623_);
lean_ctor_set(v___x_701_, 1, v___x_700_);
v_a_613_ = v___x_701_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_702_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_702_ = 1;
struct lean_results_1 _res = {v___y_696_, v_tag_702_};
return _res;
}
}
else
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; uint8_t v___x_706_; 
v___x_703_ = lean_unsigned_to_nat(2u);
v___x_704_ = l_Lean_Syntax_getArg(v___x_659_, v___x_703_);
lean_dec(v___x_659_);
v___x_705_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13));
lean_inc(v___x_704_);
v___x_706_ = l_Lean_Syntax_isOfKind(v___x_704_, v___x_705_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; uint8_t v___x_708_; 
v___x_707_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15));
v___x_708_ = l_Lean_Syntax_isOfKind(v___x_704_, v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___y_709_; uint8_t v___y_710_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
if (v___y_710_ == 0)
{
lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
lean_dec(v___y_709_);
v___x_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_711_, 0, v_fst_635_);
lean_ctor_set(v___x_711_, 1, v_snd_636_);
v___x_712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_712_, 0, v_fst_631_);
lean_ctor_set(v___x_712_, 1, v___x_711_);
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v_fst_627_);
lean_ctor_set(v___x_713_, 1, v___x_712_);
v___x_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_714_, 0, v_fst_623_);
lean_ctor_set(v___x_714_, 1, v___x_713_);
v_a_613_ = v___x_714_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_715_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_715_ = 1;
struct lean_results_1 _res = {v___y_709_, v_tag_715_};
return _res;
}
}
else
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
lean_dec(v_fst_635_);
v___x_716_ = lean_box(v_reportPositions_691_);
v___x_717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_716_);
lean_ctor_set(v___x_717_, 1, v_snd_636_);
v___x_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_718_, 0, v_fst_631_);
lean_ctor_set(v___x_718_, 1, v___x_717_);
v___x_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_719_, 0, v_fst_627_);
lean_ctor_set(v___x_719_, 1, v___x_718_);
v___x_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_720_, 0, v_fst_623_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
v_a_613_ = v___x_720_;
goto v___jp_612_;
}
}
else
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
lean_dec(v___x_704_);
lean_dec(v_fst_635_);
v___x_721_ = lean_box(v___x_642_);
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
lean_ctor_set(v___x_722_, 1, v_snd_636_);
v___x_723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_723_, 0, v_fst_631_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
v___x_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_724_, 0, v_fst_627_);
lean_ctor_set(v___x_724_, 1, v___x_723_);
v___x_725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_725_, 0, v_fst_623_);
lean_ctor_set(v___x_725_, 1, v___x_724_);
v_a_613_ = v___x_725_;
goto v___jp_612_;
}
}
}
else
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; uint8_t v___x_729_; 
v___x_726_ = lean_unsigned_to_nat(2u);
v___x_727_ = l_Lean_Syntax_getArg(v___x_659_, v___x_726_);
lean_dec(v___x_659_);
v___x_728_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__17));
lean_inc(v___x_727_);
v___x_729_ = l_Lean_Syntax_isOfKind(v___x_727_, v___x_728_);
if (v___x_729_ == 0)
{
lean_object* v___y_730_; uint8_t v___y_731_; 
lean_dec(v___x_727_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
lean_dec(v___y_730_);
v___x_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_732_, 0, v_fst_635_);
lean_ctor_set(v___x_732_, 1, v_snd_636_);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v_fst_631_);
lean_ctor_set(v___x_733_, 1, v___x_732_);
v___x_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_734_, 0, v_fst_627_);
lean_ctor_set(v___x_734_, 1, v___x_733_);
v___x_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_735_, 0, v_fst_623_);
lean_ctor_set(v___x_735_, 1, v___x_734_);
v_a_613_ = v___x_735_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_736_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_736_ = 1;
struct lean_results_1 _res = {v___y_730_, v_tag_736_};
return _res;
}
}
else
{
lean_object* v___x_737_; lean_object* v___x_738_; uint8_t v___x_739_; 
v___x_737_ = l_Lean_Syntax_getArg(v___x_727_, v___x_658_);
lean_dec(v___x_727_);
v___x_738_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13));
lean_inc(v___x_737_);
v___x_739_ = l_Lean_Syntax_isOfKind(v___x_737_, v___x_738_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; uint8_t v___x_741_; 
v___x_740_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15));
v___x_741_ = l_Lean_Syntax_isOfKind(v___x_737_, v___x_740_);
if (v___x_741_ == 0)
{
lean_object* v___y_742_; uint8_t v___y_743_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
if (v___y_743_ == 0)
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; 
lean_dec(v___y_742_);
v___x_744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_744_, 0, v_fst_635_);
lean_ctor_set(v___x_744_, 1, v_snd_636_);
v___x_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_745_, 0, v_fst_631_);
lean_ctor_set(v___x_745_, 1, v___x_744_);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v_fst_627_);
lean_ctor_set(v___x_746_, 1, v___x_745_);
v___x_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_747_, 0, v_fst_623_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
v_a_613_ = v___x_747_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_748_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_748_ = 1;
struct lean_results_1 _res = {v___y_742_, v_tag_748_};
return _res;
}
}
else
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
lean_dec(v_fst_631_);
v___x_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_749_, 0, v_fst_635_);
lean_ctor_set(v___x_749_, 1, v_snd_636_);
v___x_750_ = lean_box(v_reportPositions_691_);
v___x_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_751_, 0, v___x_750_);
lean_ctor_set(v___x_751_, 1, v___x_749_);
v___x_752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_752_, 0, v_fst_627_);
lean_ctor_set(v___x_752_, 1, v___x_751_);
v___x_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_753_, 0, v_fst_623_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
v_a_613_ = v___x_753_;
goto v___jp_612_;
}
}
else
{
lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
lean_dec(v___x_737_);
lean_dec(v_fst_631_);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v_fst_635_);
lean_ctor_set(v___x_754_, 1, v_snd_636_);
v___x_755_ = lean_box(v___x_642_);
v___x_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
lean_ctor_set(v___x_756_, 1, v___x_754_);
v___x_757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_757_, 0, v_fst_627_);
lean_ctor_set(v___x_757_, 1, v___x_756_);
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v_fst_623_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
v_a_613_ = v___x_758_;
goto v___jp_612_;
}
}
}
}
else
{
lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_759_ = lean_unsigned_to_nat(2u);
v___x_760_ = l_Lean_Syntax_getArg(v___x_659_, v___x_759_);
lean_dec(v___x_659_);
v___x_761_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__19));
lean_inc(v___x_760_);
v___x_762_ = l_Lean_Syntax_isOfKind(v___x_760_, v___x_761_);
if (v___x_762_ == 0)
{
lean_object* v___y_763_; uint8_t v___y_764_; 
lean_dec(v___x_760_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_763_ = _res.v0;
v___y_764_ = _res.v1;
}
if (v___y_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
lean_dec(v___y_763_);
v___x_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_765_, 0, v_fst_635_);
lean_ctor_set(v___x_765_, 1, v_snd_636_);
v___x_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_766_, 0, v_fst_631_);
lean_ctor_set(v___x_766_, 1, v___x_765_);
v___x_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_767_, 0, v_fst_627_);
lean_ctor_set(v___x_767_, 1, v___x_766_);
v___x_768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_768_, 0, v_fst_623_);
lean_ctor_set(v___x_768_, 1, v___x_767_);
v_a_613_ = v___x_768_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_769_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_769_ = 1;
struct lean_results_1 _res = {v___y_763_, v_tag_769_};
return _res;
}
}
else
{
lean_object* v___x_770_; lean_object* v___x_771_; uint8_t v___x_772_; 
v___x_770_ = l_Lean_Syntax_getArg(v___x_760_, v___x_658_);
lean_dec(v___x_760_);
v___x_771_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21));
lean_inc(v___x_770_);
v___x_772_ = l_Lean_Syntax_isOfKind(v___x_770_, v___x_771_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_773_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__23));
v___x_774_ = l_Lean_Syntax_isOfKind(v___x_770_, v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___y_775_; uint8_t v___y_776_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_775_ = _res.v0;
v___y_776_ = _res.v1;
}
if (v___y_776_ == 0)
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
lean_dec(v___y_775_);
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v_fst_635_);
lean_ctor_set(v___x_777_, 1, v_snd_636_);
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v_fst_631_);
lean_ctor_set(v___x_778_, 1, v___x_777_);
v___x_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_779_, 0, v_fst_627_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
v___x_780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_780_, 0, v_fst_623_);
lean_ctor_set(v___x_780_, 1, v___x_779_);
v_a_613_ = v___x_780_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_781_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_781_ = 1;
struct lean_results_1 _res = {v___y_775_, v_tag_781_};
return _res;
}
}
else
{
uint8_t v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
lean_dec(v_fst_627_);
v___x_782_ = 1;
v___x_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_783_, 0, v_fst_635_);
lean_ctor_set(v___x_783_, 1, v_snd_636_);
v___x_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_784_, 0, v_fst_631_);
lean_ctor_set(v___x_784_, 1, v___x_783_);
v___x_785_ = lean_box(v___x_782_);
v___x_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_786_, 0, v___x_785_);
lean_ctor_set(v___x_786_, 1, v___x_784_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v_fst_623_);
lean_ctor_set(v___x_787_, 1, v___x_786_);
v_a_613_ = v___x_787_;
goto v___jp_612_;
}
}
else
{
uint8_t v_ordering_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
lean_dec(v___x_770_);
lean_dec(v_fst_627_);
v_ordering_788_ = 0;
v___x_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_789_, 0, v_fst_635_);
lean_ctor_set(v___x_789_, 1, v_snd_636_);
v___x_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_790_, 0, v_fst_631_);
lean_ctor_set(v___x_790_, 1, v___x_789_);
v___x_791_ = lean_box(v_ordering_788_);
v___x_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_792_, 0, v___x_791_);
lean_ctor_set(v___x_792_, 1, v___x_790_);
v___x_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_793_, 0, v_fst_623_);
lean_ctor_set(v___x_793_, 1, v___x_792_);
v_a_613_ = v___x_793_;
goto v___jp_612_;
}
}
}
}
else
{
lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_794_ = lean_unsigned_to_nat(2u);
v___x_795_ = l_Lean_Syntax_getArg(v___x_659_, v___x_794_);
lean_dec(v___x_659_);
v___x_796_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__25));
lean_inc(v___x_795_);
v___x_797_ = l_Lean_Syntax_isOfKind(v___x_795_, v___x_796_);
if (v___x_797_ == 0)
{
lean_object* v___y_798_; uint8_t v___y_799_; 
lean_dec(v___x_795_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_798_ = _res.v0;
v___y_799_ = _res.v1;
}
if (v___y_799_ == 0)
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
lean_dec(v___y_798_);
v___x_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_800_, 0, v_fst_635_);
lean_ctor_set(v___x_800_, 1, v_snd_636_);
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v_fst_631_);
lean_ctor_set(v___x_801_, 1, v___x_800_);
v___x_802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_802_, 0, v_fst_627_);
lean_ctor_set(v___x_802_, 1, v___x_801_);
v___x_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_803_, 0, v_fst_623_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
v_a_613_ = v___x_803_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_804_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_804_ = 1;
struct lean_results_1 _res = {v___y_798_, v_tag_804_};
return _res;
}
}
else
{
lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_805_ = l_Lean_Syntax_getArg(v___x_795_, v___x_658_);
lean_dec(v___x_795_);
v___x_806_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21));
lean_inc(v___x_805_);
v___x_807_ = l_Lean_Syntax_isOfKind(v___x_805_, v___x_806_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; uint8_t v___x_809_; 
v___x_808_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__27));
lean_inc(v___x_805_);
v___x_809_ = l_Lean_Syntax_isOfKind(v___x_805_, v___x_808_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_810_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__29));
v___x_811_ = l_Lean_Syntax_isOfKind(v___x_805_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___y_812_; uint8_t v___y_813_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_812_ = _res.v0;
v___y_813_ = _res.v1;
}
if (v___y_813_ == 0)
{
lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
lean_dec(v___y_812_);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v_fst_635_);
lean_ctor_set(v___x_814_, 1, v_snd_636_);
v___x_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_815_, 0, v_fst_631_);
lean_ctor_set(v___x_815_, 1, v___x_814_);
v___x_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_816_, 0, v_fst_627_);
lean_ctor_set(v___x_816_, 1, v___x_815_);
v___x_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_817_, 0, v_fst_623_);
lean_ctor_set(v___x_817_, 1, v___x_816_);
v_a_613_ = v___x_817_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_818_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_818_ = 1;
struct lean_results_1 _res = {v___y_812_, v_tag_818_};
return _res;
}
}
else
{
uint8_t v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; 
lean_dec(v_fst_623_);
v___x_819_ = 2;
v___x_820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_820_, 0, v_fst_635_);
lean_ctor_set(v___x_820_, 1, v_snd_636_);
v___x_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_821_, 0, v_fst_631_);
lean_ctor_set(v___x_821_, 1, v___x_820_);
v___x_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_822_, 0, v_fst_627_);
lean_ctor_set(v___x_822_, 1, v___x_821_);
v___x_823_ = lean_box(v___x_819_);
v___x_824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v___x_822_);
v_a_613_ = v___x_824_;
goto v___jp_612_;
}
}
else
{
uint8_t v_whitespace_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
lean_dec(v___x_805_);
lean_dec(v_fst_623_);
v_whitespace_825_ = 1;
v___x_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_826_, 0, v_fst_635_);
lean_ctor_set(v___x_826_, 1, v_snd_636_);
v___x_827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_827_, 0, v_fst_631_);
lean_ctor_set(v___x_827_, 1, v___x_826_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v_fst_627_);
lean_ctor_set(v___x_828_, 1, v___x_827_);
v___x_829_ = lean_box(v_whitespace_825_);
v___x_830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
lean_ctor_set(v___x_830_, 1, v___x_828_);
v_a_613_ = v___x_830_;
goto v___jp_612_;
}
}
else
{
uint8_t v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
lean_dec(v___x_805_);
lean_dec(v_fst_623_);
v___x_831_ = 0;
v___x_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_832_, 0, v_fst_635_);
lean_ctor_set(v___x_832_, 1, v_snd_636_);
v___x_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_833_, 0, v_fst_631_);
lean_ctor_set(v___x_833_, 1, v___x_832_);
v___x_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_834_, 0, v_fst_627_);
lean_ctor_set(v___x_834_, 1, v___x_833_);
v___x_835_ = lean_box(v___x_831_);
v___x_836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
lean_ctor_set(v___x_836_, 1, v___x_834_);
v_a_613_ = v___x_836_;
goto v___jp_612_;
}
}
}
}
else
{
lean_object* v___x_837_; uint8_t v___x_838_; 
v___x_837_ = l_Lean_Syntax_getArg(v___x_659_, v___x_658_);
v___x_838_ = l_Lean_Syntax_isNone(v___x_837_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; uint8_t v___x_840_; 
v___x_839_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_837_);
v___x_840_ = l_Lean_Syntax_matchesNull(v___x_837_, v___x_839_);
if (v___x_840_ == 0)
{
lean_object* v___y_841_; uint8_t v___y_842_; 
lean_dec(v___x_837_);
lean_dec(v___x_659_);
lean_del_object(v___x_638_);
lean_del_object(v___x_633_);
lean_del_object(v___x_629_);
lean_del_object(v___x_625_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_841_ = _res.v0;
v___y_842_ = _res.v1;
}
if (v___y_842_ == 0)
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
lean_dec(v___y_841_);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v_fst_635_);
lean_ctor_set(v___x_843_, 1, v_snd_636_);
v___x_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_844_, 0, v_fst_631_);
lean_ctor_set(v___x_844_, 1, v___x_843_);
v___x_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_845_, 0, v_fst_627_);
lean_ctor_set(v___x_845_, 1, v___x_844_);
v___x_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_846_, 0, v_fst_623_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
v_a_613_ = v___x_846_;
goto v___jp_612_;
}
else
{
uint8_t v_tag_847_; 
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_dec(v_fst_631_);
lean_dec(v_fst_627_);
lean_dec(v_fst_623_);
v_tag_847_ = 1;
struct lean_results_1 _res = {v___y_841_, v_tag_847_};
return _res;
}
}
else
{
lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_848_ = l_Lean_Syntax_getArg(v___x_837_, v___x_658_);
lean_dec(v___x_837_);
v___x_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
v_action_x3f_661_ = v___x_849_;
v___y_662_ = v___y_609_;
v___y_663_ = v___y_610_;
goto v___jp_660_;
}
}
else
{
lean_object* v___x_850_; 
lean_dec(v___x_837_);
v___x_850_ = lean_box(0);
v_action_x3f_661_ = v___x_850_;
v___y_662_ = v___y_609_;
v___y_663_ = v___y_610_;
goto v___jp_660_;
}
}
v___jp_660_:
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___y_666_; uint8_t v___y_667_; 
v___x_664_ = lean_unsigned_to_nat(1u);
v___x_665_ = l_Lean_Syntax_getArg(v___x_659_, v___x_664_);
lean_dec(v___x_659_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction(v_action_x3f_661_, v___y_662_, v___y_663_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
if (v___y_667_ == 0)
{
lean_object* v___y_668_; uint8_t v___y_669_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(v___x_665_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
if (v___y_669_ == 0)
{
lean_object* v___f_670_; lean_object* v___x_671_; lean_object* v___x_673_; 
v___f_670_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0___boxed), 4, 3);
lean_closure_set(v___f_670_, 0, v___y_668_);
lean_closure_set(v___f_670_, 1, v_snd_636_);
lean_closure_set(v___f_670_, 2, v___y_666_);
v___x_671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_671_, 0, v___f_670_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 1, v___x_671_);
v___x_673_ = v___x_638_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_fst_635_);
lean_ctor_set(v_reuseFailAlloc_683_, 1, v___x_671_);
v___x_673_ = v_reuseFailAlloc_683_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
lean_object* v___x_675_; 
if (v_isShared_634_ == 0)
{
lean_ctor_set(v___x_633_, 1, v___x_673_);
v___x_675_ = v___x_633_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_fst_631_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v___x_673_);
v___x_675_ = v_reuseFailAlloc_682_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
lean_object* v___x_677_; 
if (v_isShared_630_ == 0)
{
lean_ctor_set(v___x_629_, 1, v___x_675_);
v___x_677_ = v___x_629_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_fst_627_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v___x_675_);
v___x_677_ = v_reuseFailAlloc_681_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
lean_object* v___x_679_; 
if (v_isShared_626_ == 0)
{
lean_ctor_set(v___x_625_, 1, v___x_677_);
v___x_679_ = v___x_625_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_fst_623_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v___x_677_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
v_a_613_ = v___x_679_;
goto v___jp_612_;
}
}
}
}
}
else
{
uint8_t v_tag_684_; 
lean_dec(v___y_666_);
lean_del_object(v___x_638_);
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_del_object(v___x_633_);
lean_dec(v_fst_631_);
lean_del_object(v___x_629_);
lean_dec(v_fst_627_);
lean_del_object(v___x_625_);
lean_dec(v_fst_623_);
v_tag_684_ = 1;
struct lean_results_1 _res = {v___y_668_, v_tag_684_};
return _res;
}
}
else
{
uint8_t v_tag_685_; 
lean_dec(v___x_665_);
lean_del_object(v___x_638_);
lean_dec(v_snd_636_);
lean_dec(v_fst_635_);
lean_del_object(v___x_633_);
lean_dec(v_fst_631_);
lean_del_object(v___x_629_);
lean_dec(v_fst_627_);
lean_del_object(v___x_625_);
lean_dec(v_fst_623_);
v_tag_685_ = 1;
struct lean_results_1 _res = {v___y_666_, v_tag_685_};
return _res;
}
}
}
}
}
}
}
}
v___jp_612_:
{
size_t v___x_614_; size_t v___x_615_; 
v___x_614_ = ((size_t)1ULL);
v___x_615_ = lean_usize_add(v_i_607_, v___x_614_);
v_i_607_ = v___x_615_;
v_b_608_ = v_a_613_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___boxed(lean_object* v_as_858_, lean_object* v_sz_859_, lean_object* v_i_860_, lean_object* v_b_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_){
_start:
{
size_t v_sz_boxed_865_; size_t v_i_boxed_866_; lean_object* v_res_867_; 
v_sz_boxed_865_ = lean_unbox_usize(v_sz_859_);
lean_dec(v_sz_859_);
v_i_boxed_866_ = lean_unbox_usize(v_i_860_);
lean_dec(v_i_860_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0(v_as_858_, v_sz_boxed_865_, v_i_boxed_866_, v_b_861_, v___y_862_, v___y_863_);
v_res_867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_867_, 0, _res.v0);
}
lean_dec(v___y_863_);
lean_dec_ref(v___y_862_);
lean_dec_ref(v_as_858_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1(size_t v_sz_868_, size_t v_i_869_, lean_object* v_bs_870_){
_start:
{
uint8_t v___x_871_; 
v___x_871_ = lean_usize_dec_lt(v_i_869_, v_sz_868_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; 
v___x_872_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_872_, 0, v_bs_870_);
return v___x_872_;
}
else
{
lean_object* v_v_873_; lean_object* v___x_874_; uint8_t v___x_875_; 
v_v_873_ = lean_array_uget(v_bs_870_, v_i_869_);
v___x_874_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1));
lean_inc(v_v_873_);
v___x_875_ = l_Lean_Syntax_isOfKind(v_v_873_, v___x_874_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; 
lean_dec(v_v_873_);
lean_dec_ref(v_bs_870_);
v___x_876_ = lean_box(0);
return v___x_876_;
}
else
{
lean_object* v___x_877_; lean_object* v_bs_x27_878_; size_t v___x_879_; size_t v___x_880_; lean_object* v___x_881_; 
v___x_877_ = lean_unsigned_to_nat(0u);
v_bs_x27_878_ = lean_array_uset(v_bs_870_, v_i_869_, v___x_877_);
v___x_879_ = ((size_t)1ULL);
v___x_880_ = lean_usize_add(v_i_869_, v___x_879_);
v___x_881_ = lean_array_uset(v_bs_x27_878_, v_i_869_, v_v_873_);
v_i_869_ = v___x_880_;
v_bs_870_ = v___x_881_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1___boxed(lean_object* v_sz_883_, lean_object* v_i_884_, lean_object* v_bs_885_){
_start:
{
size_t v_sz_boxed_886_; size_t v_i_boxed_887_; lean_object* v_res_888_; 
v_sz_boxed_886_ = lean_unbox_usize(v_sz_883_);
lean_dec(v_sz_883_);
v_i_boxed_887_ = lean_unbox_usize(v_i_884_);
lean_dec(v_i_884_);
v_res_888_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1(v_sz_boxed_886_, v_i_boxed_887_, v_bs_885_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2(uint8_t v___x_889_, lean_object* v_as_890_, size_t v_i_891_, size_t v_stop_892_, lean_object* v_b_893_){
_start:
{
lean_object* v___y_895_; uint8_t v___x_899_; 
v___x_899_ = lean_usize_dec_eq(v_i_891_, v_stop_892_);
if (v___x_899_ == 0)
{
lean_object* v_fst_900_; uint8_t v___x_901_; 
v_fst_900_ = lean_ctor_get(v_b_893_, 0);
v___x_901_ = lean_unbox(v_fst_900_);
if (v___x_901_ == 0)
{
lean_object* v_snd_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_910_; 
v_snd_902_ = lean_ctor_get(v_b_893_, 1);
v_isSharedCheck_910_ = !lean_is_exclusive(v_b_893_);
if (v_isSharedCheck_910_ == 0)
{
lean_object* v_unused_911_; 
v_unused_911_ = lean_ctor_get(v_b_893_, 0);
lean_dec(v_unused_911_);
v___x_904_ = v_b_893_;
v_isShared_905_ = v_isSharedCheck_910_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_snd_902_);
lean_dec(v_b_893_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_910_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_906_; lean_object* v___x_908_; 
v___x_906_ = lean_box(v___x_889_);
if (v_isShared_905_ == 0)
{
lean_ctor_set(v___x_904_, 0, v___x_906_);
v___x_908_ = v___x_904_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v_snd_902_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
v___y_895_ = v___x_908_;
goto v___jp_894_;
}
}
}
else
{
lean_object* v_snd_912_; lean_object* v___x_914_; uint8_t v_isShared_915_; uint8_t v_isSharedCheck_922_; 
v_snd_912_ = lean_ctor_get(v_b_893_, 1);
v_isSharedCheck_922_ = !lean_is_exclusive(v_b_893_);
if (v_isSharedCheck_922_ == 0)
{
lean_object* v_unused_923_; 
v_unused_923_ = lean_ctor_get(v_b_893_, 0);
lean_dec(v_unused_923_);
v___x_914_ = v_b_893_;
v_isShared_915_ = v_isSharedCheck_922_;
goto v_resetjp_913_;
}
else
{
lean_inc(v_snd_912_);
lean_dec(v_b_893_);
v___x_914_ = lean_box(0);
v_isShared_915_ = v_isSharedCheck_922_;
goto v_resetjp_913_;
}
v_resetjp_913_:
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_920_; 
v___x_916_ = lean_array_uget_borrowed(v_as_890_, v_i_891_);
lean_inc(v___x_916_);
v___x_917_ = lean_array_push(v_snd_912_, v___x_916_);
v___x_918_ = lean_box(v___x_899_);
if (v_isShared_915_ == 0)
{
lean_ctor_set(v___x_914_, 1, v___x_917_);
lean_ctor_set(v___x_914_, 0, v___x_918_);
v___x_920_ = v___x_914_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_918_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v___x_917_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
v___y_895_ = v___x_920_;
goto v___jp_894_;
}
}
}
}
else
{
return v_b_893_;
}
v___jp_894_:
{
size_t v___x_896_; size_t v___x_897_; 
v___x_896_ = ((size_t)1ULL);
v___x_897_ = lean_usize_add(v_i_891_, v___x_896_);
v_i_891_ = v___x_897_;
v_b_893_ = v___y_895_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2___boxed(lean_object* v___x_924_, lean_object* v_as_925_, lean_object* v_i_926_, lean_object* v_stop_927_, lean_object* v_b_928_){
_start:
{
uint8_t v___x_5508__boxed_929_; size_t v_i_boxed_930_; size_t v_stop_boxed_931_; lean_object* v_res_932_; 
v___x_5508__boxed_929_ = lean_unbox(v___x_924_);
v_i_boxed_930_ = lean_unbox_usize(v_i_926_);
lean_dec(v_i_926_);
v_stop_boxed_931_ = lean_unbox_usize(v_stop_927_);
lean_dec(v_stop_927_);
v_res_932_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2(v___x_5508__boxed_929_, v_as_925_, v_i_boxed_930_, v_stop_boxed_931_, v_b_928_);
lean_dec_ref(v_as_925_);
return v_res_932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(lean_object* v_spec_x3f_961_, lean_object* v_a_962_, lean_object* v_a_963_){
_start:
{
lean_object* v_elts_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_992_; lean_object* v_cfg_1000_; 
v_cfg_1000_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__5));
if (lean_obj_tag(v_spec_x3f_961_) == 1)
{
lean_object* v_val_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
v_val_1001_ = lean_ctor_get(v_spec_x3f_961_, 0);
lean_inc_n(v_val_1001_, 2);
lean_dec_ref_known(v_spec_x3f_961_, 1);
v___x_1002_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__7));
v___x_1003_ = l_Lean_Syntax_isOfKind(v_val_1001_, v___x_1002_);
if (v___x_1003_ == 0)
{
lean_object* v___y_1004_; uint8_t v___y_1005_; uint8_t v_tag_1006_; 
lean_dec(v_val_1001_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_1004_ = _res.v0;
v___y_1005_ = _res.v1;
}
v_tag_1006_ = 1;
struct lean_results_1 _res = {v___y_1004_, v_tag_1006_};
return _res;
}
else
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; uint8_t v___x_1013_; 
v___x_1007_ = lean_unsigned_to_nat(1u);
v___x_1008_ = l_Lean_Syntax_getArg(v_val_1001_, v___x_1007_);
lean_dec(v_val_1001_);
v___x_1009_ = l_Lean_Syntax_getArgs(v___x_1008_);
lean_dec(v___x_1008_);
v___x_1010_ = lean_unsigned_to_nat(0u);
v___x_1011_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__8));
v___x_1012_ = lean_array_get_size(v___x_1009_);
v___x_1013_ = lean_nat_dec_lt(v___x_1010_, v___x_1012_);
if (v___x_1013_ == 0)
{
lean_dec_ref(v___x_1009_);
v___y_992_ = v___x_1011_;
goto v___jp_991_;
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1015_; size_t v___x_1016_; size_t v___x_1017_; lean_object* v___x_1018_; lean_object* v_snd_1019_; 
v___x_1014_ = lean_box(v___x_1013_);
v___x_1015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1014_);
lean_ctor_set(v___x_1015_, 1, v___x_1011_);
v___x_1016_ = ((size_t)0ULL);
v___x_1017_ = lean_usize_of_nat(v___x_1012_);
v___x_1018_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2(v___x_1003_, v___x_1009_, v___x_1016_, v___x_1017_, v___x_1015_);
lean_dec_ref(v___x_1009_);
v_snd_1019_ = lean_ctor_get(v___x_1018_, 1);
lean_inc(v_snd_1019_);
lean_dec_ref(v___x_1018_);
v___y_992_ = v_snd_1019_;
goto v___jp_991_;
}
}
}
else
{
uint8_t v_tag_1020_; 
lean_dec(v_spec_x3f_961_);
v_tag_1020_ = 0;
struct lean_results_1 _res = {v_cfg_1000_, v_tag_1020_};
return _res;
}
v___jp_965_:
{
lean_object* v___x_969_; lean_object* v___x_970_; size_t v_sz_971_; size_t v___x_972_; lean_object* v___y_973_; uint8_t v___y_974_; 
v___x_969_ = l_Array_reverse___redArg(v_elts_966_);
v___x_970_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__4));
v_sz_971_ = lean_array_size(v___x_969_);
v___x_972_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0(v___x_969_, v_sz_971_, v___x_972_, v___x_970_, v___y_967_, v___y_968_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
lean_dec_ref(v___x_969_);
if (v___y_974_ == 0)
{
lean_object* v_snd_975_; lean_object* v_snd_976_; lean_object* v_snd_977_; lean_object* v_fst_978_; lean_object* v_fst_979_; lean_object* v_fst_980_; lean_object* v_fst_981_; lean_object* v_snd_982_; lean_object* v___y_983_; lean_object* v___x_984_; uint8_t v___x_985_; uint8_t v___x_986_; uint8_t v___x_987_; uint8_t v___x_988_; uint8_t v_tag_989_; 
v_snd_975_ = lean_ctor_get(v___y_973_, 1);
lean_inc(v_snd_975_);
v_snd_976_ = lean_ctor_get(v_snd_975_, 1);
lean_inc(v_snd_976_);
v_snd_977_ = lean_ctor_get(v_snd_976_, 1);
lean_inc(v_snd_977_);
v_fst_978_ = lean_ctor_get(v___y_973_, 0);
lean_inc(v_fst_978_);
lean_dec(v___y_973_);
v_fst_979_ = lean_ctor_get(v_snd_975_, 0);
lean_inc(v_fst_979_);
lean_dec(v_snd_975_);
v_fst_980_ = lean_ctor_get(v_snd_976_, 0);
lean_inc(v_fst_980_);
lean_dec(v_snd_976_);
v_fst_981_ = lean_ctor_get(v_snd_977_, 0);
lean_inc(v_fst_981_);
v_snd_982_ = lean_ctor_get(v_snd_977_, 1);
lean_inc(v_snd_982_);
lean_dec(v_snd_977_);
v___y_983_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1___boxed), 2, 1);
lean_closure_set(v___y_983_, 0, v_snd_982_);
v___x_984_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_984_, 0, v___y_983_);
v___x_985_ = lean_unbox(v_fst_978_);
lean_dec(v_fst_978_);
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*1, v___x_985_);
v___x_986_ = lean_unbox(v_fst_979_);
lean_dec(v_fst_979_);
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*1 + 1, v___x_986_);
v___x_987_ = lean_unbox(v_fst_980_);
lean_dec(v_fst_980_);
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*1 + 2, v___x_987_);
v___x_988_ = lean_unbox(v_fst_981_);
lean_dec(v_fst_981_);
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*1 + 3, v___x_988_);
v_tag_989_ = 0;
struct lean_results_1 _res = {v___x_984_, v_tag_989_};
return _res;
}
else
{
uint8_t v_tag_990_; 
v_tag_990_ = 1;
struct lean_results_1 _res = {v___y_973_, v_tag_990_};
return _res;
}
}
v___jp_991_:
{
size_t v_sz_993_; size_t v___x_994_; lean_object* v___x_995_; 
v_sz_993_ = lean_array_size(v___y_992_);
v___x_994_ = ((size_t)0ULL);
v___x_995_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1(v_sz_993_, v___x_994_, v___y_992_);
if (!lean_is_scalar(v___x_995_))
{
lean_object* v_val_999_; 
v_val_999_ = lean_ctor_get(v___x_995_, 0);
lean_inc(v_val_999_);
lean_dec_ref_known(v___x_995_, 1);
v_elts_966_ = v_val_999_;
v___y_967_ = v_a_962_;
v___y_968_ = v_a_963_;
goto v___jp_965_;
}
else
{
lean_object* v___y_996_; uint8_t v___y_997_; uint8_t v_tag_998_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v___y_996_ = _res.v0;
v___y_997_ = _res.v1;
}
v_tag_998_ = 1;
struct lean_results_1 _res = {v___y_996_, v_tag_998_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___boxed(lean_object* v_spec_x3f_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_){
_start:
{
lean_object* v_res_1025_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(v_spec_x3f_1021_, v_a_1022_, v_a_1023_);
v_res_1025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1025_, 0, _res.v0);
}
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(lean_object* v_s_1038_, lean_object* v_replacement_1039_, lean_object* v_a_1040_, lean_object* v_b_1041_){
_start:
{
lean_object* v_it_1043_; lean_object* v_startPos_1044_; lean_object* v_endPos_1045_; lean_object* v_it_1054_; 
switch(lean_obj_tag(v_a_1040_))
{
case 0:
{
lean_object* v_pos_1060_; lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1072_; 
v_pos_1060_ = lean_ctor_get(v_a_1040_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_a_1040_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1062_ = v_a_1040_;
v_isShared_1063_ = v_isSharedCheck_1072_;
goto v_resetjp_1061_;
}
else
{
lean_inc(v_pos_1060_);
lean_dec(v_a_1040_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1072_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v_startInclusive_1064_; lean_object* v_endExclusive_1065_; lean_object* v___x_1066_; uint8_t v_decide_1067_; 
v_startInclusive_1064_ = lean_ctor_get(v_s_1038_, 1);
v_endExclusive_1065_ = lean_ctor_get(v_s_1038_, 2);
v___x_1066_ = lean_nat_sub(v_endExclusive_1065_, v_startInclusive_1064_);
v_decide_1067_ = lean_nat_dec_eq(v_pos_1060_, v___x_1066_);
lean_dec(v___x_1066_);
if (v_decide_1067_ == 0)
{
lean_object* v___x_1069_; 
if (v_isShared_1063_ == 0)
{
lean_ctor_set_tag(v___x_1062_, 1);
v___x_1069_ = v___x_1062_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_pos_1060_);
v___x_1069_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
v_it_1054_ = v___x_1069_;
goto v___jp_1053_;
}
}
else
{
lean_object* v___x_1071_; 
lean_del_object(v___x_1062_);
lean_dec(v_pos_1060_);
v___x_1071_ = lean_box(3);
v_it_1054_ = v___x_1071_;
goto v___jp_1053_;
}
}
}
case 1:
{
lean_object* v_pos_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1085_; 
v_pos_1073_ = lean_ctor_get(v_a_1040_, 0);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_a_1040_);
if (v_isSharedCheck_1085_ == 0)
{
v___x_1075_ = v_a_1040_;
v_isShared_1076_ = v_isSharedCheck_1085_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_pos_1073_);
lean_dec(v_a_1040_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1085_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v_str_1077_; lean_object* v_startInclusive_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1083_; 
v_str_1077_ = lean_ctor_get(v_s_1038_, 0);
v_startInclusive_1078_ = lean_ctor_get(v_s_1038_, 1);
v___x_1079_ = lean_nat_add(v_startInclusive_1078_, v_pos_1073_);
v___x_1080_ = lean_string_utf8_next_fast(v_str_1077_, v___x_1079_);
lean_dec(v___x_1079_);
v___x_1081_ = lean_nat_sub(v___x_1080_, v_startInclusive_1078_);
lean_inc(v___x_1081_);
if (v_isShared_1076_ == 0)
{
lean_ctor_set_tag(v___x_1075_, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1081_);
v___x_1083_ = v___x_1075_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1081_);
v___x_1083_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
v_it_1043_ = v___x_1083_;
v_startPos_1044_ = v_pos_1073_;
v_endPos_1045_ = v___x_1081_;
goto v___jp_1042_;
}
}
}
case 2:
{
lean_object* v_needle_1086_; lean_object* v_table_1087_; lean_object* v_stackPos_1088_; lean_object* v_needlePos_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1148_; 
v_needle_1086_ = lean_ctor_get(v_a_1040_, 0);
v_table_1087_ = lean_ctor_get(v_a_1040_, 1);
v_stackPos_1088_ = lean_ctor_get(v_a_1040_, 2);
v_needlePos_1089_ = lean_ctor_get(v_a_1040_, 3);
v_isSharedCheck_1148_ = !lean_is_exclusive(v_a_1040_);
if (v_isSharedCheck_1148_ == 0)
{
v___x_1091_ = v_a_1040_;
v_isShared_1092_ = v_isSharedCheck_1148_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_needlePos_1089_);
lean_inc(v_stackPos_1088_);
lean_inc(v_table_1087_);
lean_inc(v_needle_1086_);
lean_dec(v_a_1040_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1148_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v_str_1093_; lean_object* v_startInclusive_1094_; lean_object* v_endExclusive_1095_; lean_object* v_str_1096_; lean_object* v_startInclusive_1097_; lean_object* v_endExclusive_1098_; lean_object* v_basePos_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v_str_1093_ = lean_ctor_get(v_needle_1086_, 0);
v_startInclusive_1094_ = lean_ctor_get(v_needle_1086_, 1);
v_endExclusive_1095_ = lean_ctor_get(v_needle_1086_, 2);
v_str_1096_ = lean_ctor_get(v_s_1038_, 0);
v_startInclusive_1097_ = lean_ctor_get(v_s_1038_, 1);
v_endExclusive_1098_ = lean_ctor_get(v_s_1038_, 2);
v_basePos_1099_ = lean_nat_sub(v_stackPos_1088_, v_needlePos_1089_);
v___x_1100_ = lean_nat_sub(v_endExclusive_1095_, v_startInclusive_1094_);
v___x_1101_ = lean_nat_add(v_basePos_1099_, v___x_1100_);
v___x_1102_ = lean_nat_sub(v_endExclusive_1098_, v_startInclusive_1097_);
v___x_1103_ = lean_nat_dec_le(v___x_1101_, v___x_1102_);
lean_dec(v___x_1101_);
if (v___x_1103_ == 0)
{
uint8_t v___x_1104_; 
lean_dec(v___x_1100_);
lean_del_object(v___x_1091_);
lean_dec(v_needlePos_1089_);
lean_dec(v_stackPos_1088_);
lean_dec_ref(v_table_1087_);
lean_dec_ref(v_needle_1086_);
v___x_1104_ = lean_nat_dec_lt(v_basePos_1099_, v___x_1102_);
if (v___x_1104_ == 0)
{
lean_dec(v___x_1102_);
lean_dec(v_basePos_1099_);
lean_dec_ref(v_s_1038_);
return v_b_1041_;
}
else
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1105_ = l_String_Slice_pos_x21(v_s_1038_, v_basePos_1099_);
lean_dec(v_basePos_1099_);
v___x_1106_ = lean_box(3);
v_it_1043_ = v___x_1106_;
v_startPos_1044_ = v___x_1105_;
v_endPos_1045_ = v___x_1102_;
goto v___jp_1042_;
}
}
else
{
lean_object* v___x_1107_; uint8_t v_stackByte_1108_; lean_object* v___x_1109_; uint8_t v_patByte_1110_; uint8_t v___x_1111_; 
lean_dec(v___x_1102_);
v___x_1107_ = lean_nat_add(v_startInclusive_1097_, v_stackPos_1088_);
v_stackByte_1108_ = lean_string_get_byte_fast(v_str_1096_, v___x_1107_);
v___x_1109_ = lean_nat_add(v_startInclusive_1094_, v_needlePos_1089_);
v_patByte_1110_ = lean_string_get_byte_fast(v_str_1093_, v___x_1109_);
v___x_1111_ = lean_uint8_dec_eq(v_stackByte_1108_, v_patByte_1110_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; uint8_t v_decide_1113_; 
lean_dec(v___x_1100_);
v___x_1112_ = lean_unsigned_to_nat(0u);
v_decide_1113_ = lean_nat_dec_eq(v_needlePos_1089_, v___x_1112_);
if (v_decide_1113_ == 0)
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v_newNeedlePos_1116_; uint8_t v___x_1117_; 
v___x_1114_ = lean_unsigned_to_nat(1u);
v___x_1115_ = lean_nat_sub(v_needlePos_1089_, v___x_1114_);
lean_dec(v_needlePos_1089_);
v_newNeedlePos_1116_ = lean_array_fget_borrowed(v_table_1087_, v___x_1115_);
lean_dec(v___x_1115_);
v___x_1117_ = lean_nat_dec_eq(v_newNeedlePos_1116_, v___x_1112_);
if (v___x_1117_ == 0)
{
lean_object* v_oldBasePos_1118_; lean_object* v___x_1119_; lean_object* v_newBasePos_1120_; lean_object* v___x_1122_; 
lean_inc(v_newNeedlePos_1116_);
v_oldBasePos_1118_ = l_String_Slice_pos_x21(v_s_1038_, v_basePos_1099_);
lean_dec(v_basePos_1099_);
v___x_1119_ = lean_nat_sub(v_stackPos_1088_, v_newNeedlePos_1116_);
v_newBasePos_1120_ = l_String_Slice_pos_x21(v_s_1038_, v___x_1119_);
lean_dec(v___x_1119_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 3, v_newNeedlePos_1116_);
v___x_1122_ = v___x_1091_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v_needle_1086_);
lean_ctor_set(v_reuseFailAlloc_1123_, 1, v_table_1087_);
lean_ctor_set(v_reuseFailAlloc_1123_, 2, v_stackPos_1088_);
lean_ctor_set(v_reuseFailAlloc_1123_, 3, v_newNeedlePos_1116_);
v___x_1122_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
v_it_1043_ = v___x_1122_;
v_startPos_1044_ = v_oldBasePos_1118_;
v_endPos_1045_ = v_newBasePos_1120_;
goto v___jp_1042_;
}
}
else
{
lean_object* v_basePos_1124_; lean_object* v_nextStackPos_1125_; lean_object* v___x_1127_; 
v_basePos_1124_ = l_String_Slice_pos_x21(v_s_1038_, v_basePos_1099_);
lean_dec(v_basePos_1099_);
v_nextStackPos_1125_ = l_String_Slice_posGE___redArg(v_s_1038_, v_stackPos_1088_);
lean_inc(v_nextStackPos_1125_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 3, v___x_1112_);
lean_ctor_set(v___x_1091_, 2, v_nextStackPos_1125_);
v___x_1127_ = v___x_1091_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v_needle_1086_);
lean_ctor_set(v_reuseFailAlloc_1128_, 1, v_table_1087_);
lean_ctor_set(v_reuseFailAlloc_1128_, 2, v_nextStackPos_1125_);
lean_ctor_set(v_reuseFailAlloc_1128_, 3, v___x_1112_);
v___x_1127_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
v_it_1043_ = v___x_1127_;
v_startPos_1044_ = v_basePos_1124_;
v_endPos_1045_ = v_nextStackPos_1125_;
goto v___jp_1042_;
}
}
}
else
{
lean_object* v_basePos_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v_nextStackPos_1132_; lean_object* v___x_1134_; 
lean_dec(v_basePos_1099_);
lean_dec(v_needlePos_1089_);
v_basePos_1129_ = l_String_Slice_pos_x21(v_s_1038_, v_stackPos_1088_);
v___x_1130_ = lean_unsigned_to_nat(1u);
v___x_1131_ = lean_nat_add(v_stackPos_1088_, v___x_1130_);
lean_dec(v_stackPos_1088_);
v_nextStackPos_1132_ = l_String_Slice_posGE___redArg(v_s_1038_, v___x_1131_);
lean_inc(v_nextStackPos_1132_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 3, v___x_1112_);
lean_ctor_set(v___x_1091_, 2, v_nextStackPos_1132_);
v___x_1134_ = v___x_1091_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_needle_1086_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v_table_1087_);
lean_ctor_set(v_reuseFailAlloc_1135_, 2, v_nextStackPos_1132_);
lean_ctor_set(v_reuseFailAlloc_1135_, 3, v___x_1112_);
v___x_1134_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
v_it_1043_ = v___x_1134_;
v_startPos_1044_ = v_basePos_1129_;
v_endPos_1045_ = v_nextStackPos_1132_;
goto v___jp_1042_;
}
}
}
else
{
lean_object* v___x_1136_; lean_object* v_nextStackPos_1137_; lean_object* v_nextNeedlePos_1138_; uint8_t v_decide_1139_; 
lean_dec(v_basePos_1099_);
v___x_1136_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1137_ = lean_nat_add(v_stackPos_1088_, v___x_1136_);
lean_dec(v_stackPos_1088_);
v_nextNeedlePos_1138_ = lean_nat_add(v_needlePos_1089_, v___x_1136_);
lean_dec(v_needlePos_1089_);
v_decide_1139_ = lean_nat_dec_eq(v_nextNeedlePos_1138_, v___x_1100_);
lean_dec(v___x_1100_);
if (v_decide_1139_ == 0)
{
lean_object* v___x_1141_; 
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 3, v_nextNeedlePos_1138_);
lean_ctor_set(v___x_1091_, 2, v_nextStackPos_1137_);
v___x_1141_ = v___x_1091_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v_needle_1086_);
lean_ctor_set(v_reuseFailAlloc_1143_, 1, v_table_1087_);
lean_ctor_set(v_reuseFailAlloc_1143_, 2, v_nextStackPos_1137_);
lean_ctor_set(v_reuseFailAlloc_1143_, 3, v_nextNeedlePos_1138_);
v___x_1141_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
v_a_1040_ = v___x_1141_;
goto _start;
}
}
else
{
lean_object* v___x_1144_; lean_object* v___x_1146_; 
lean_dec(v_nextNeedlePos_1138_);
v___x_1144_ = lean_unsigned_to_nat(0u);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 3, v___x_1144_);
lean_ctor_set(v___x_1091_, 2, v_nextStackPos_1137_);
v___x_1146_ = v___x_1091_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v_needle_1086_);
lean_ctor_set(v_reuseFailAlloc_1147_, 1, v_table_1087_);
lean_ctor_set(v_reuseFailAlloc_1147_, 2, v_nextStackPos_1137_);
lean_ctor_set(v_reuseFailAlloc_1147_, 3, v___x_1144_);
v___x_1146_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
v_it_1054_ = v___x_1146_;
goto v___jp_1053_;
}
}
}
}
}
}
case 3:
{
lean_dec_ref(v_s_1038_);
return v_b_1041_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1042_:
{
lean_object* v___x_1046_; lean_object* v_str_1047_; lean_object* v_startInclusive_1048_; lean_object* v_endExclusive_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; 
lean_inc_ref(v_s_1038_);
v___x_1046_ = l_String_Slice_slice_x21(v_s_1038_, v_startPos_1044_, v_endPos_1045_);
lean_dec(v_endPos_1045_);
lean_dec(v_startPos_1044_);
v_str_1047_ = lean_ctor_get(v___x_1046_, 0);
lean_inc_ref(v_str_1047_);
v_startInclusive_1048_ = lean_ctor_get(v___x_1046_, 1);
lean_inc(v_startInclusive_1048_);
v_endExclusive_1049_ = lean_ctor_get(v___x_1046_, 2);
lean_inc(v_endExclusive_1049_);
lean_dec_ref(v___x_1046_);
v___x_1050_ = lean_string_utf8_extract_fast(v_str_1047_, v_startInclusive_1048_, v_endExclusive_1049_);
lean_dec(v_endExclusive_1049_);
lean_dec(v_startInclusive_1048_);
lean_dec_ref(v_str_1047_);
v___x_1051_ = lean_string_append(v_b_1041_, v___x_1050_);
lean_dec_ref(v___x_1050_);
v_a_1040_ = v_it_1043_;
v_b_1041_ = v___x_1051_;
goto _start;
}
v___jp_1053_:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1055_ = lean_unsigned_to_nat(0u);
v___x_1056_ = lean_string_utf8_byte_size(v_replacement_1039_);
v___x_1057_ = lean_string_utf8_extract_fast(v_replacement_1039_, v___x_1055_, v___x_1056_);
v___x_1058_ = lean_string_append(v_b_1041_, v___x_1057_);
lean_dec_ref(v___x_1057_);
v_a_1040_ = v_it_1054_;
v_b_1041_ = v___x_1058_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg___boxed(lean_object* v_s_1149_, lean_object* v_replacement_1150_, lean_object* v_a_1151_, lean_object* v_b_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1149_, v_replacement_1150_, v_a_1151_, v_b_1152_);
lean_dec_ref(v_replacement_1150_);
return v_res_1153_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1159_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__1));
v___x_1160_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1159_);
return v___x_1160_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1161_ = lean_unsigned_to_nat(0u);
v___x_1162_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2);
v___x_1163_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__1));
v___x_1164_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
lean_ctor_set(v___x_1164_, 1, v___x_1162_);
lean_ctor_set(v___x_1164_, 2, v___x_1161_);
lean_ctor_set(v___x_1164_, 3, v___x_1161_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(lean_object* v_s_1165_, lean_object* v_replacement_1166_){
_start:
{
lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1167_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1168_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3);
v___x_1169_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1165_, v_replacement_1166_, v___x_1168_, v___x_1167_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___boxed(lean_object* v_s_1170_, lean_object* v_replacement_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(v_s_1170_, v_replacement_1171_);
lean_dec_ref(v_replacement_1171_);
return v_res_1172_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1178_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__1));
v___x_1179_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1178_);
return v___x_1179_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1180_ = lean_unsigned_to_nat(0u);
v___x_1181_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2);
v___x_1182_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__1));
v___x_1183_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
lean_ctor_set(v___x_1183_, 1, v___x_1181_);
lean_ctor_set(v___x_1183_, 2, v___x_1180_);
lean_ctor_set(v___x_1183_, 3, v___x_1180_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(lean_object* v_s_1184_, lean_object* v_replacement_1185_){
_start:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1186_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1187_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3);
v___x_1188_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1184_, v_replacement_1185_, v___x_1187_, v___x_1186_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___boxed(lean_object* v_s_1189_, lean_object* v_replacement_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(v_s_1189_, v_replacement_1190_);
lean_dec_ref(v_replacement_1190_);
return v_res_1191_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__1));
v___x_1198_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1197_);
return v___x_1198_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1199_ = lean_unsigned_to_nat(0u);
v___x_1200_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2);
v___x_1201_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__1));
v___x_1202_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1201_);
lean_ctor_set(v___x_1202_, 1, v___x_1200_);
lean_ctor_set(v___x_1202_, 2, v___x_1199_);
lean_ctor_set(v___x_1202_, 3, v___x_1199_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(lean_object* v_s_1203_, lean_object* v_replacement_1204_){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1205_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1206_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3);
v___x_1207_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1203_, v_replacement_1204_, v___x_1206_, v___x_1205_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___boxed(lean_object* v_s_1208_, lean_object* v_replacement_1209_){
_start:
{
lean_object* v_res_1210_; 
v_res_1210_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(v_s_1208_, v_replacement_1209_);
lean_dec_ref(v_replacement_1209_);
return v_res_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace(lean_object* v_s_1214_){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1215_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__0));
v___x_1216_ = lean_unsigned_to_nat(0u);
v___x_1217_ = lean_string_utf8_byte_size(v_s_1214_);
v___x_1218_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1218_, 0, v_s_1214_);
lean_ctor_set(v___x_1218_, 1, v___x_1216_);
lean_ctor_set(v___x_1218_, 2, v___x_1217_);
v___x_1219_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(v___x_1218_, v___x_1215_);
v___x_1220_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__1));
v___x_1221_ = lean_string_utf8_byte_size(v___x_1219_);
v___x_1222_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1222_, 0, v___x_1219_);
lean_ctor_set(v___x_1222_, 1, v___x_1216_);
lean_ctor_set(v___x_1222_, 2, v___x_1221_);
v___x_1223_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(v___x_1222_, v___x_1220_);
v___x_1224_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__2));
v___x_1225_ = lean_string_utf8_byte_size(v___x_1223_);
v___x_1226_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1226_, 0, v___x_1223_);
lean_ctor_set(v___x_1226_, 1, v___x_1216_);
lean_ctor_set(v___x_1226_, 2, v___x_1225_);
v___x_1227_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(v___x_1226_, v___x_1224_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0(lean_object* v_s_1228_, lean_object* v_pattern_1229_, lean_object* v_replacement_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(v_s_1228_, v_replacement_1230_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___boxed(lean_object* v_s_1232_, lean_object* v_pattern_1233_, lean_object* v_replacement_1234_){
_start:
{
lean_object* v_res_1235_; 
v_res_1235_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0(v_s_1232_, v_pattern_1233_, v_replacement_1234_);
lean_dec_ref(v_replacement_1234_);
lean_dec_ref(v_pattern_1233_);
return v_res_1235_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1(lean_object* v_s_1236_, lean_object* v_pattern_1237_, lean_object* v_replacement_1238_){
_start:
{
lean_object* v___x_1239_; 
v___x_1239_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(v_s_1236_, v_replacement_1238_);
return v___x_1239_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___boxed(lean_object* v_s_1240_, lean_object* v_pattern_1241_, lean_object* v_replacement_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1(v_s_1240_, v_pattern_1241_, v_replacement_1242_);
lean_dec_ref(v_replacement_1242_);
lean_dec_ref(v_pattern_1241_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2(lean_object* v_s_1244_, lean_object* v_pattern_1245_, lean_object* v_replacement_1246_){
_start:
{
lean_object* v___x_1247_; 
v___x_1247_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(v_s_1244_, v_replacement_1246_);
return v___x_1247_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___boxed(lean_object* v_s_1248_, lean_object* v_pattern_1249_, lean_object* v_replacement_1250_){
_start:
{
lean_object* v_res_1251_; 
v_res_1251_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2(v_s_1248_, v_pattern_1249_, v_replacement_1250_);
lean_dec_ref(v_replacement_1250_);
lean_dec_ref(v_pattern_1249_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0(lean_object* v_s_1252_, lean_object* v_replacement_1253_, lean_object* v_inst_1254_, lean_object* v_R_1255_, lean_object* v_a_1256_, lean_object* v_b_1257_, lean_object* v_c_1258_){
_start:
{
lean_object* v___x_1259_; 
v___x_1259_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1252_, v_replacement_1253_, v_a_1256_, v_b_1257_);
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___boxed(lean_object* v_s_1260_, lean_object* v_replacement_1261_, lean_object* v_inst_1262_, lean_object* v_R_1263_, lean_object* v_a_1264_, lean_object* v_b_1265_, lean_object* v_c_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0(v_s_1260_, v_replacement_1261_, v_inst_1262_, v_R_1263_, v_a_1264_, v_b_1265_, v_c_1266_);
lean_dec_ref(v_replacement_1261_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_removeTrailingWhitespaceMarker(lean_object* v_s_1268_){
_start:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
v___x_1269_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_1270_ = lean_unsigned_to_nat(0u);
v___x_1271_ = lean_string_utf8_byte_size(v_s_1268_);
v___x_1272_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1272_, 0, v_s_1268_);
lean_ctor_set(v___x_1272_, 1, v___x_1270_);
lean_ctor_set(v___x_1272_, 2, v___x_1271_);
v___x_1273_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(v___x_1272_, v___x_1269_);
return v___x_1273_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg(){
_start:
{
lean_object* v___x_1277_; 
v___x_1277_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg___closed__0));
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg___boxed(lean_object* v___dummy_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg();
return v_res_1279_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1280_; 
v___x_1280_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg();
return v___x_1280_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1(lean_object* v_s_1281_){
_start:
{
lean_object* v___x_1282_; 
v___x_1282_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___boxed(lean_object* v_s_1283_){
_start:
{
lean_object* v_res_1284_; 
v_res_1284_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1(v_s_1283_);
lean_dec_ref(v_s_1283_);
return v_res_1284_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1289_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__0));
v___x_1290_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1289_);
return v___x_1290_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1291_ = lean_unsigned_to_nat(0u);
v___x_1292_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1);
v___x_1293_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__0));
v___x_1294_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
lean_ctor_set(v___x_1294_, 1, v___x_1292_);
lean_ctor_set(v___x_1294_, 2, v___x_1291_);
lean_ctor_set(v___x_1294_, 3, v___x_1291_);
return v___x_1294_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(lean_object* v_s_1295_, lean_object* v_replacement_1296_){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1297_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1298_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2);
v___x_1299_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1295_, v_replacement_1296_, v___x_1298_, v___x_1297_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___boxed(lean_object* v_s_1300_, lean_object* v_replacement_1301_){
_start:
{
lean_object* v_res_1302_; 
v_res_1302_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(v_s_1300_, v_replacement_1301_);
lean_dec_ref(v_replacement_1301_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(lean_object* v_s_1303_, lean_object* v___x_1304_, lean_object* v___x_1305_, lean_object* v_a_1306_, lean_object* v_b_1307_){
_start:
{
lean_object* v_it_1309_; lean_object* v_startInclusive_1310_; lean_object* v_endExclusive_1311_; 
if (!lean_is_scalar(v_a_1306_))
{
lean_object* v_currPos_1319_; lean_object* v_searcher_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1348_; 
v_currPos_1319_ = lean_ctor_get(v_a_1306_, 0);
v_searcher_1320_ = lean_ctor_get(v_a_1306_, 1);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_a_1306_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1322_ = v_a_1306_;
v_isShared_1323_ = v_isSharedCheck_1348_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_searcher_1320_);
lean_inc(v_currPos_1319_);
lean_dec(v_a_1306_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1348_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
uint8_t v_decide_1334_; 
v_decide_1334_ = lean_nat_dec_eq(v_searcher_1320_, v___x_1305_);
if (v_decide_1334_ == 0)
{
uint32_t v___x_1335_; uint32_t v___x_1336_; uint8_t v___x_1337_; 
v___x_1335_ = lean_string_utf8_get_fast(v_s_1303_, v_searcher_1320_);
v___x_1336_ = 32;
v___x_1337_ = lean_uint32_dec_eq(v___x_1335_, v___x_1336_);
if (v___x_1337_ == 0)
{
uint32_t v___x_1338_; uint8_t v___x_1339_; 
v___x_1338_ = 9;
v___x_1339_ = lean_uint32_dec_eq(v___x_1335_, v___x_1338_);
if (v___x_1339_ == 0)
{
uint32_t v___x_1340_; uint8_t v___x_1341_; 
v___x_1340_ = 13;
v___x_1341_ = lean_uint32_dec_eq(v___x_1335_, v___x_1340_);
if (v___x_1341_ == 0)
{
uint32_t v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = 10;
v___x_1343_ = lean_uint32_dec_eq(v___x_1335_, v___x_1342_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; lean_object* v___x_1345_; 
lean_del_object(v___x_1322_);
v___x_1344_ = lean_string_utf8_next_fast(v_s_1303_, v_searcher_1320_);
lean_dec(v_searcher_1320_);
v___x_1345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1345_, 0, v_currPos_1319_);
lean_ctor_set(v___x_1345_, 1, v___x_1344_);
v_a_1306_ = v___x_1345_;
goto _start;
}
else
{
goto v___jp_1324_;
}
}
else
{
goto v___jp_1324_;
}
}
else
{
goto v___jp_1324_;
}
}
else
{
goto v___jp_1324_;
}
}
else
{
lean_object* v___x_1347_; 
lean_del_object(v___x_1322_);
lean_dec(v_searcher_1320_);
v___x_1347_ = lean_box(1);
lean_inc(v___x_1305_);
v_it_1309_ = v___x_1347_;
v_startInclusive_1310_ = v_currPos_1319_;
v_endExclusive_1311_ = v___x_1305_;
goto v___jp_1308_;
}
v___jp_1324_:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v_slice_1328_; lean_object* v_nextIt_1330_; 
v___x_1325_ = lean_string_utf8_next_fast(v_s_1303_, v_searcher_1320_);
v___x_1326_ = lean_nat_sub(v___x_1325_, v_searcher_1320_);
v___x_1327_ = lean_nat_add(v_searcher_1320_, v___x_1326_);
lean_dec(v___x_1326_);
v_slice_1328_ = l_String_Slice_subslice_x21(v___x_1304_, v_currPos_1319_, v_searcher_1320_);
lean_inc(v___x_1327_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 1, v___x_1327_);
lean_ctor_set(v___x_1322_, 0, v___x_1327_);
v_nextIt_1330_ = v___x_1322_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v___x_1327_);
lean_ctor_set(v_reuseFailAlloc_1333_, 1, v___x_1327_);
v_nextIt_1330_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
lean_object* v_startInclusive_1331_; lean_object* v_endExclusive_1332_; 
v_startInclusive_1331_ = lean_ctor_get(v_slice_1328_, 0);
lean_inc(v_startInclusive_1331_);
v_endExclusive_1332_ = lean_ctor_get(v_slice_1328_, 1);
lean_inc(v_endExclusive_1332_);
lean_dec_ref(v_slice_1328_);
v_it_1309_ = v_nextIt_1330_;
v_startInclusive_1310_ = v_startInclusive_1331_;
v_endExclusive_1311_ = v_endExclusive_1332_;
goto v___jp_1308_;
}
}
}
}
else
{
lean_dec(v___x_1305_);
lean_dec_ref(v_s_1303_);
return v_b_1307_;
}
v___jp_1308_:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; uint8_t v___x_1314_; 
v___x_1312_ = lean_nat_sub(v_endExclusive_1311_, v_startInclusive_1310_);
v___x_1313_ = lean_unsigned_to_nat(0u);
v___x_1314_ = lean_nat_dec_eq(v___x_1312_, v___x_1313_);
lean_dec(v___x_1312_);
if (v___x_1314_ == 0)
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
lean_inc_ref(v_s_1303_);
v___x_1315_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1315_, 0, v_s_1303_);
lean_ctor_set(v___x_1315_, 1, v_startInclusive_1310_);
lean_ctor_set(v___x_1315_, 2, v_endExclusive_1311_);
v___x_1316_ = lean_array_push(v_b_1307_, v___x_1315_);
v_a_1306_ = v_it_1309_;
v_b_1307_ = v___x_1316_;
goto _start;
}
else
{
lean_dec(v_endExclusive_1311_);
lean_dec(v_startInclusive_1310_);
v_a_1306_ = v_it_1309_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg___boxed(lean_object* v_s_1349_, lean_object* v___x_1350_, lean_object* v___x_1351_, lean_object* v_a_1352_, lean_object* v_b_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(v_s_1349_, v___x_1350_, v___x_1351_, v_a_1352_, v_b_1353_);
lean_dec_ref(v___x_1350_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(uint8_t v_mode_1361_, lean_object* v_s_1362_){
_start:
{
switch(v_mode_1361_)
{
case 0:
{
return v_s_1362_;
}
case 1:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1363_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8));
v___x_1364_ = lean_unsigned_to_nat(0u);
v___x_1365_ = lean_string_utf8_byte_size(v_s_1362_);
v___x_1366_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1366_, 0, v_s_1362_);
lean_ctor_set(v___x_1366_, 1, v___x_1364_);
lean_ctor_set(v___x_1366_, 2, v___x_1365_);
v___x_1367_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(v___x_1366_, v___x_1363_);
return v___x_1367_;
}
case 2:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1368_ = lean_unsigned_to_nat(0u);
v___x_1369_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__0));
v___x_1370_ = lean_string_utf8_byte_size(v_s_1362_);
lean_inc_ref(v_s_1362_);
v___x_1371_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1371_, 0, v_s_1362_);
lean_ctor_set(v___x_1371_, 1, v___x_1368_);
lean_ctor_set(v___x_1371_, 2, v___x_1370_);
v___x_1372_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0);
v___x_1373_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__1));
v___x_1374_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(v_s_1362_, v___x_1371_, v___x_1370_, v___x_1372_, v___x_1373_);
lean_dec_ref_known(v___x_1371_, 3);
v___x_1375_ = lean_array_to_list(v___x_1374_);
v___x_1376_ = l_String_Slice_intercalate(v___x_1369_, v___x_1375_);
lean_dec(v___x_1375_);
return v___x_1376_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___boxed(lean_object* v_mode_1377_, lean_object* v_s_1378_){
_start:
{
uint8_t v_mode_boxed_1379_; lean_object* v_res_1380_; 
v_mode_boxed_1379_ = lean_unbox(v_mode_1377_);
v_res_1380_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v_mode_boxed_1379_, v_s_1378_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0(lean_object* v_s_1381_, lean_object* v_pattern_1382_, lean_object* v_replacement_1383_){
_start:
{
lean_object* v___x_1384_; 
v___x_1384_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(v_s_1381_, v_replacement_1383_);
return v___x_1384_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___boxed(lean_object* v_s_1385_, lean_object* v_pattern_1386_, lean_object* v_replacement_1387_){
_start:
{
lean_object* v_res_1388_; 
v_res_1388_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0(v_s_1385_, v_pattern_1386_, v_replacement_1387_);
lean_dec_ref(v_replacement_1387_);
lean_dec_ref(v_pattern_1386_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2(lean_object* v_s_1389_, lean_object* v___x_1390_, lean_object* v___x_1391_, lean_object* v_inst_1392_, lean_object* v_R_1393_, lean_object* v_a_1394_, lean_object* v_b_1395_){
_start:
{
lean_object* v___x_1396_; 
v___x_1396_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(v_s_1389_, v___x_1390_, v___x_1391_, v_a_1394_, v_b_1395_);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___boxed(lean_object* v_s_1397_, lean_object* v___x_1398_, lean_object* v___x_1399_, lean_object* v_inst_1400_, lean_object* v_R_1401_, lean_object* v_a_1402_, lean_object* v_b_1403_){
_start:
{
lean_object* v_res_1404_; 
v_res_1404_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2(v_s_1397_, v___x_1398_, v___x_1399_, v_inst_1400_, v_R_1401_, v_a_1402_, v_b_1403_);
lean_dec_ref(v___x_1398_);
return v_res_1404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(lean_object* v_as_1405_, size_t v_lo_1406_, size_t v_hi_1407_, size_t v_i_1408_, size_t v_k_1409_){
_start:
{
lean_object* v___y_1411_; uint8_t v___x_1423_; 
v___x_1423_ = lean_usize_dec_lt(v_k_1409_, v_hi_1407_);
if (v___x_1423_ == 0)
{
uint8_t v___x_1424_; 
v___x_1424_ = lean_usize_dec_eq(v_lo_1406_, v_hi_1407_);
if (v___x_1424_ == 0)
{
lean_object* v_as_1425_; uint8_t v___x_1426_; 
v_as_1425_ = lean_array_uswap(v_as_1405_, v_i_1408_, v_hi_1407_);
v___x_1426_ = lean_usize_dec_le(v_hi_1407_, v_i_1408_);
if (v___x_1426_ == 0)
{
lean_object* v___x_1427_; size_t v___x_1428_; size_t v___x_1429_; 
v___x_1427_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_as_1425_, v_lo_1406_, v_i_1408_, v_lo_1406_, v_lo_1406_);
v___x_1428_ = ((size_t)1ULL);
v___x_1429_ = lean_usize_add(v_i_1408_, v___x_1428_);
v_as_1405_ = v___x_1427_;
v_lo_1406_ = v___x_1429_;
v_i_1408_ = v___x_1429_;
v_k_1409_ = v___x_1429_;
goto _start;
}
else
{
return v_as_1425_;
}
}
else
{
return v_as_1405_;
}
}
else
{
uint8_t v___x_1431_; 
v___x_1431_ = lean_usize_dec_eq(v_k_1409_, v_lo_1406_);
if (v___x_1431_ == 0)
{
v___y_1411_ = v_as_1405_;
goto v___jp_1410_;
}
else
{
size_t v___x_1432_; size_t v___x_1433_; size_t v___x_1434_; size_t v_mid_1435_; lean_object* v___y_1437_; lean_object* v___y_1443_; lean_object* v___x_1448_; lean_object* v___x_1449_; uint8_t v___x_1450_; 
v___x_1432_ = lean_usize_sub(v_hi_1407_, v_lo_1406_);
v___x_1433_ = ((size_t)1ULL);
v___x_1434_ = lean_usize_shift_right(v___x_1432_, v___x_1433_);
v_mid_1435_ = lean_usize_add(v_lo_1406_, v___x_1434_);
v___x_1448_ = lean_array_uget_borrowed(v_as_1405_, v_mid_1435_);
v___x_1449_ = lean_array_uget_borrowed(v_as_1405_, v_lo_1406_);
v___x_1450_ = lean_string_dec_lt(v___x_1448_, v___x_1449_);
if (v___x_1450_ == 0)
{
v___y_1443_ = v_as_1405_;
goto v___jp_1442_;
}
else
{
lean_object* v___x_1451_; 
v___x_1451_ = lean_array_uswap(v_as_1405_, v_lo_1406_, v_mid_1435_);
v___y_1443_ = v___x_1451_;
goto v___jp_1442_;
}
v___jp_1436_:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; uint8_t v___x_1440_; 
v___x_1438_ = lean_array_uget_borrowed(v___y_1437_, v_mid_1435_);
v___x_1439_ = lean_array_uget_borrowed(v___y_1437_, v_hi_1407_);
v___x_1440_ = lean_string_dec_lt(v___x_1438_, v___x_1439_);
if (v___x_1440_ == 0)
{
v___y_1411_ = v___y_1437_;
goto v___jp_1410_;
}
else
{
lean_object* v___x_1441_; 
v___x_1441_ = lean_array_uswap(v___y_1437_, v_mid_1435_, v_hi_1407_);
v___y_1411_ = v___x_1441_;
goto v___jp_1410_;
}
}
v___jp_1442_:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; uint8_t v___x_1446_; 
v___x_1444_ = lean_array_uget_borrowed(v___y_1443_, v_hi_1407_);
v___x_1445_ = lean_array_uget_borrowed(v___y_1443_, v_lo_1406_);
v___x_1446_ = lean_string_dec_lt(v___x_1444_, v___x_1445_);
if (v___x_1446_ == 0)
{
v___y_1437_ = v___y_1443_;
goto v___jp_1436_;
}
else
{
lean_object* v___x_1447_; 
v___x_1447_ = lean_array_uswap(v___y_1443_, v_lo_1406_, v_hi_1407_);
v___y_1437_ = v___x_1447_;
goto v___jp_1436_;
}
}
}
}
v___jp_1410_:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; uint8_t v___x_1414_; 
v___x_1412_ = lean_array_uget_borrowed(v___y_1411_, v_k_1409_);
v___x_1413_ = lean_array_uget_borrowed(v___y_1411_, v_hi_1407_);
v___x_1414_ = lean_string_dec_lt(v___x_1412_, v___x_1413_);
if (v___x_1414_ == 0)
{
size_t v___x_1415_; size_t v___x_1416_; 
v___x_1415_ = ((size_t)1ULL);
v___x_1416_ = lean_usize_add(v_k_1409_, v___x_1415_);
v_as_1405_ = v___y_1411_;
v_k_1409_ = v___x_1416_;
goto _start;
}
else
{
lean_object* v___x_1418_; size_t v___x_1419_; size_t v___x_1420_; size_t v___x_1421_; 
v___x_1418_ = lean_array_uswap(v___y_1411_, v_i_1408_, v_k_1409_);
v___x_1419_ = ((size_t)1ULL);
v___x_1420_ = lean_usize_add(v_i_1408_, v___x_1419_);
v___x_1421_ = lean_usize_add(v_k_1409_, v___x_1419_);
v_as_1405_ = v___x_1418_;
v_i_1408_ = v___x_1420_;
v_k_1409_ = v___x_1421_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg___boxed(lean_object* v_as_1452_, lean_object* v_lo_1453_, lean_object* v_hi_1454_, lean_object* v_i_1455_, lean_object* v_k_1456_){
_start:
{
size_t v_lo_boxed_1457_; size_t v_hi_boxed_1458_; size_t v_i_boxed_1459_; size_t v_k_boxed_1460_; lean_object* v_res_1461_; 
v_lo_boxed_1457_ = lean_unbox_usize(v_lo_1453_);
lean_dec(v_lo_1453_);
v_hi_boxed_1458_ = lean_unbox_usize(v_hi_1454_);
lean_dec(v_hi_1454_);
v_i_boxed_1459_ = lean_unbox_usize(v_i_1455_);
lean_dec(v_i_1455_);
v_k_boxed_1460_ = lean_unbox_usize(v_k_1456_);
lean_dec(v_k_1456_);
v_res_1461_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_as_1452_, v_lo_boxed_1457_, v_hi_boxed_1458_, v_i_boxed_1459_, v_k_boxed_1460_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(uint8_t v_mode_1463_, lean_object* v_msgs_1464_){
_start:
{
if (v_mode_1463_ == 0)
{
return v_msgs_1464_;
}
else
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v___x_1468_; 
v___x_1465_ = lean_array_mk(v_msgs_1464_);
v___x_1466_ = lean_array_get_size(v___x_1465_);
v___x_1467_ = lean_unsigned_to_nat(0u);
v___x_1468_ = lean_nat_dec_eq(v___x_1466_, v___x_1467_);
if (v___x_1468_ == 0)
{
lean_object* v___f_1469_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___y_1485_; uint8_t v___x_1487_; 
v___f_1469_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___closed__0));
v___x_1482_ = lean_unsigned_to_nat(1u);
v___x_1483_ = lean_nat_sub(v___x_1466_, v___x_1482_);
v___x_1487_ = lean_nat_dec_le(v___x_1467_, v___x_1483_);
if (v___x_1487_ == 0)
{
lean_inc(v___x_1483_);
v___y_1485_ = v___x_1483_;
goto v___jp_1484_;
}
else
{
v___y_1485_ = v___x_1467_;
goto v___jp_1484_;
}
v___jp_1470_:
{
size_t v___x_1473_; lean_object* v___x_1474_; uint8_t v___x_1475_; 
v___x_1473_ = lean_usize_of_nat(v___x_1466_);
v___x_1474_ = lean_usize_to_nat(v___x_1473_);
v___x_1475_ = lean_nat_dec_eq(v___x_1474_, v___x_1466_);
lean_dec(v___x_1474_);
if (v___x_1475_ == 0)
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1469_, v___x_1466_, v___x_1465_, v___y_1471_, v___y_1472_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1472_);
v___x_1477_ = lean_array_to_list(v___x_1476_);
return v___x_1477_;
}
else
{
size_t v_lo_1478_; size_t v_hi_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; 
v_lo_1478_ = lean_usize_of_nat(v___y_1471_);
lean_dec(v___y_1471_);
v_hi_1479_ = lean_usize_of_nat(v___y_1472_);
lean_dec(v___y_1472_);
v___x_1480_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v___x_1465_, v_lo_1478_, v_hi_1479_, v_lo_1478_, v_lo_1478_);
v___x_1481_ = lean_array_to_list(v___x_1480_);
return v___x_1481_;
}
}
v___jp_1484_:
{
uint8_t v___x_1486_; 
v___x_1486_ = lean_nat_dec_le(v___y_1485_, v___x_1483_);
if (v___x_1486_ == 0)
{
lean_dec(v___x_1483_);
lean_inc(v___y_1485_);
v___y_1471_ = v___y_1485_;
v___y_1472_ = v___y_1485_;
goto v___jp_1470_;
}
else
{
v___y_1471_ = v___y_1485_;
v___y_1472_ = v___x_1483_;
goto v___jp_1470_;
}
}
}
else
{
lean_object* v___x_1488_; 
v___x_1488_ = lean_array_to_list(v___x_1465_);
return v___x_1488_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___boxed(lean_object* v_mode_1489_, lean_object* v_msgs_1490_){
_start:
{
uint8_t v_mode_boxed_1491_; lean_object* v_res_1492_; 
v_mode_boxed_1491_ = lean_unbox(v_mode_1489_);
v_res_1492_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(v_mode_boxed_1491_, v_msgs_1490_);
return v_res_1492_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0(lean_object* v_n_1493_, lean_object* v_as_1494_, size_t v_lo_1495_, size_t v_hi_1496_, size_t v_i_1497_, size_t v_k_1498_, lean_object* v_hli_1499_, lean_object* v_hik_1500_, lean_object* v_hkh_1501_, lean_object* v_hhn_1502_){
_start:
{
lean_object* v___x_1503_; 
v___x_1503_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_as_1494_, v_lo_1495_, v_hi_1496_, v_i_1497_, v_k_1498_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___boxed(lean_object* v_n_1504_, lean_object* v_as_1505_, lean_object* v_lo_1506_, lean_object* v_hi_1507_, lean_object* v_i_1508_, lean_object* v_k_1509_, lean_object* v_hli_1510_, lean_object* v_hik_1511_, lean_object* v_hkh_1512_, lean_object* v_hhn_1513_){
_start:
{
size_t v_lo_boxed_1514_; size_t v_hi_boxed_1515_; size_t v_i_boxed_1516_; size_t v_k_boxed_1517_; lean_object* v_res_1518_; 
v_lo_boxed_1514_ = lean_unbox_usize(v_lo_1506_);
lean_dec(v_lo_1506_);
v_hi_boxed_1515_ = lean_unbox_usize(v_hi_1507_);
lean_dec(v_hi_1507_);
v_i_boxed_1516_ = lean_unbox_usize(v_i_1508_);
lean_dec(v_i_1508_);
v_k_boxed_1517_ = lean_unbox_usize(v_k_1509_);
lean_dec(v_k_1509_);
v_res_1518_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0(v_n_1504_, v_as_1505_, v_lo_boxed_1514_, v_hi_boxed_1515_, v_i_boxed_1516_, v_k_boxed_1517_, v_hli_1510_, v_hik_1511_, v_hkh_1512_, v_hhn_1513_);
lean_dec(v_n_1504_);
return v_res_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(lean_object* v_as_1519_, size_t v_i_1520_, size_t v_stop_1521_, lean_object* v_b_1522_){
_start:
{
uint8_t v___x_1523_; 
v___x_1523_ = lean_usize_dec_eq(v_i_1520_, v_stop_1521_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; lean_object* v_diagnostics_1525_; lean_object* v_msgLog_1526_; lean_object* v___x_1527_; size_t v___x_1528_; size_t v___x_1529_; 
v___x_1524_ = lean_array_uget_borrowed(v_as_1519_, v_i_1520_);
v_diagnostics_1525_ = lean_ctor_get(v___x_1524_, 1);
v_msgLog_1526_ = lean_ctor_get(v_diagnostics_1525_, 0);
lean_inc_ref(v_msgLog_1526_);
v___x_1527_ = l_Lean_MessageLog_append(v_b_1522_, v_msgLog_1526_);
v___x_1528_ = ((size_t)1ULL);
v___x_1529_ = lean_usize_add(v_i_1520_, v___x_1528_);
v_i_1520_ = v___x_1529_;
v_b_1522_ = v___x_1527_;
goto _start;
}
else
{
return v_b_1522_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0___boxed(lean_object* v_as_1531_, lean_object* v_i_1532_, lean_object* v_stop_1533_, lean_object* v_b_1534_){
_start:
{
size_t v_i_boxed_1535_; size_t v_stop_boxed_1536_; lean_object* v_res_1537_; 
v_i_boxed_1535_ = lean_unbox_usize(v_i_1532_);
lean_dec(v_i_1532_);
v_stop_boxed_1536_ = lean_unbox_usize(v_stop_1533_);
lean_dec(v_stop_1533_);
v_res_1537_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(v_as_1531_, v_i_boxed_1535_, v_stop_boxed_1536_, v_b_1534_);
lean_dec_ref(v_as_1531_);
return v_res_1537_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(lean_object* v_as_1538_, size_t v_i_1539_, size_t v_stop_1540_, lean_object* v_b_1541_){
_start:
{
lean_object* v___y_1543_; uint8_t v___x_1547_; 
v___x_1547_ = lean_usize_dec_eq(v_i_1539_, v_stop_1540_);
if (v___x_1547_ == 0)
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; 
v___x_1548_ = lean_array_uget_borrowed(v_as_1538_, v_i_1539_);
v___x_1549_ = l_Lean_MessageLog_empty;
lean_inc(v___x_1548_);
v___x_1550_ = l_Lean_Language_SnapshotTask_get___redArg(v___x_1548_);
v___x_1551_ = l_Lean_Language_SnapshotTree_getAll(v___x_1550_);
v___x_1552_ = lean_unsigned_to_nat(0u);
v___x_1553_ = lean_array_get_size(v___x_1551_);
v___x_1554_ = lean_nat_dec_lt(v___x_1552_, v___x_1553_);
if (v___x_1554_ == 0)
{
lean_object* v___x_1555_; 
lean_dec_ref(v___x_1551_);
v___x_1555_ = l_Lean_MessageLog_append(v_b_1541_, v___x_1549_);
v___y_1543_ = v___x_1555_;
goto v___jp_1542_;
}
else
{
size_t v___x_1556_; size_t v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1556_ = ((size_t)0ULL);
v___x_1557_ = lean_usize_of_nat(v___x_1553_);
v___x_1558_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(v___x_1551_, v___x_1556_, v___x_1557_, v___x_1549_);
lean_dec_ref(v___x_1551_);
v___x_1559_ = l_Lean_MessageLog_append(v_b_1541_, v___x_1558_);
v___y_1543_ = v___x_1559_;
goto v___jp_1542_;
}
}
else
{
return v_b_1541_;
}
v___jp_1542_:
{
size_t v___x_1544_; size_t v___x_1545_; 
v___x_1544_ = ((size_t)1ULL);
v___x_1545_ = lean_usize_add(v_i_1539_, v___x_1544_);
v_i_1539_ = v___x_1545_;
v_b_1541_ = v___y_1543_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1___boxed(lean_object* v_as_1560_, lean_object* v_i_1561_, lean_object* v_stop_1562_, lean_object* v_b_1563_){
_start:
{
size_t v_i_boxed_1564_; size_t v_stop_boxed_1565_; lean_object* v_res_1566_; 
v_i_boxed_1564_ = lean_unbox_usize(v_i_1561_);
lean_dec(v_i_1561_);
v_stop_boxed_1565_ = lean_unbox_usize(v_stop_1562_);
lean_dec(v_stop_1562_);
v_res_1566_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(v_as_1560_, v_i_boxed_1564_, v_stop_boxed_1565_, v_b_1563_);
lean_dec_ref(v_as_1560_);
return v_res_1566_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(lean_object* v_cmd_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_){
_start:
{
lean_object* v_fileName_1573_; lean_object* v_fileMap_1574_; lean_object* v_currRecDepth_1575_; lean_object* v_cmdPos_1576_; lean_object* v_macroStack_1577_; lean_object* v_quotContext_x3f_1578_; lean_object* v_currMacroScope_1579_; lean_object* v_ref_1580_; lean_object* v_cancelTk_x3f_1581_; uint8_t v_suppressElabErrors_1582_; uint8_t v_checkDeprecated_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___y_1586_; uint8_t v___y_1587_; 
v_fileName_1573_ = lean_ctor_get(v_a_1570_, 0);
v_fileMap_1574_ = lean_ctor_get(v_a_1570_, 1);
v_currRecDepth_1575_ = lean_ctor_get(v_a_1570_, 2);
v_cmdPos_1576_ = lean_ctor_get(v_a_1570_, 3);
v_macroStack_1577_ = lean_ctor_get(v_a_1570_, 4);
v_quotContext_x3f_1578_ = lean_ctor_get(v_a_1570_, 5);
v_currMacroScope_1579_ = lean_ctor_get(v_a_1570_, 6);
v_ref_1580_ = lean_ctor_get(v_a_1570_, 7);
v_cancelTk_x3f_1581_ = lean_ctor_get(v_a_1570_, 9);
v_suppressElabErrors_1582_ = lean_ctor_get_uint8(v_a_1570_, sizeof(void*)*10);
v_checkDeprecated_1583_ = lean_ctor_get_uint8(v_a_1570_, sizeof(void*)*10 + 1);
v___x_1584_ = lean_box(0);
lean_inc(v_cancelTk_x3f_1581_);
lean_inc(v_ref_1580_);
lean_inc(v_currMacroScope_1579_);
lean_inc(v_quotContext_x3f_1578_);
lean_inc(v_macroStack_1577_);
lean_inc(v_cmdPos_1576_);
lean_inc(v_currRecDepth_1575_);
lean_inc_ref(v_fileMap_1574_);
lean_inc_ref(v_fileName_1573_);
v___x_1585_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1585_, 0, v_fileName_1573_);
lean_ctor_set(v___x_1585_, 1, v_fileMap_1574_);
lean_ctor_set(v___x_1585_, 2, v_currRecDepth_1575_);
lean_ctor_set(v___x_1585_, 3, v_cmdPos_1576_);
lean_ctor_set(v___x_1585_, 4, v_macroStack_1577_);
lean_ctor_set(v___x_1585_, 5, v_quotContext_x3f_1578_);
lean_ctor_set(v___x_1585_, 6, v_currMacroScope_1579_);
lean_ctor_set(v___x_1585_, 7, v_ref_1580_);
lean_ctor_set(v___x_1585_, 8, v___x_1584_);
lean_ctor_set(v___x_1585_, 9, v_cancelTk_x3f_1581_);
lean_ctor_set_uint8(v___x_1585_, sizeof(void*)*10, v_suppressElabErrors_1582_);
lean_ctor_set_uint8(v___x_1585_, sizeof(void*)*10 + 1, v_checkDeprecated_1583_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCommandTopLevel(v_cmd_1569_, v___x_1585_, v_a_1571_);
v___y_1586_ = _res.v0;
v___y_1587_ = _res.v1;
}
lean_dec_ref_known(v___x_1585_, 10);
if (v___y_1587_ == 0)
{
lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v_messages_1590_; lean_object* v___y_1592_; lean_object* v_snapshotTasks_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; uint8_t v___x_1622_; 
lean_dec(v___y_1586_);
v___x_1588_ = lean_st_ref_get(v_a_1571_);
v___x_1589_ = lean_st_ref_get(v_a_1571_);
v_messages_1590_ = lean_ctor_get(v___x_1588_, 1);
lean_inc_ref(v_messages_1590_);
lean_dec(v___x_1588_);
v_snapshotTasks_1618_ = lean_ctor_get(v___x_1589_, 10);
lean_inc_ref(v_snapshotTasks_1618_);
lean_dec(v___x_1589_);
v___x_1619_ = l_Lean_MessageLog_empty;
v___x_1620_ = lean_unsigned_to_nat(0u);
v___x_1621_ = lean_array_get_size(v_snapshotTasks_1618_);
v___x_1622_ = lean_nat_dec_lt(v___x_1620_, v___x_1621_);
if (v___x_1622_ == 0)
{
lean_dec_ref(v_snapshotTasks_1618_);
v___y_1592_ = v___x_1619_;
goto v___jp_1591_;
}
else
{
size_t v___x_1623_; size_t v___x_1624_; lean_object* v___x_1625_; 
v___x_1623_ = ((size_t)0ULL);
v___x_1624_ = lean_usize_of_nat(v___x_1621_);
v___x_1625_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(v_snapshotTasks_1618_, v___x_1623_, v___x_1624_, v___x_1619_);
lean_dec_ref(v_snapshotTasks_1618_);
v___y_1592_ = v___x_1625_;
goto v___jp_1591_;
}
v___jp_1591_:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v_env_1595_; lean_object* v_messages_1596_; lean_object* v_scopes_1597_; lean_object* v_usedQuotCtxts_1598_; lean_object* v_nextMacroScope_1599_; lean_object* v_maxRecDepth_1600_; lean_object* v_ngen_1601_; lean_object* v_auxDeclNGen_1602_; lean_object* v_infoState_1603_; lean_object* v_traceState_1604_; lean_object* v_prevLinterStates_1605_; lean_object* v_codeQualityEntryTasks_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1616_; 
v___x_1593_ = l_Lean_MessageLog_append(v_messages_1590_, v___y_1592_);
v___x_1594_ = lean_st_ref_take(v_a_1571_);
v_env_1595_ = lean_ctor_get(v___x_1594_, 0);
v_messages_1596_ = lean_ctor_get(v___x_1594_, 1);
v_scopes_1597_ = lean_ctor_get(v___x_1594_, 2);
v_usedQuotCtxts_1598_ = lean_ctor_get(v___x_1594_, 3);
v_nextMacroScope_1599_ = lean_ctor_get(v___x_1594_, 4);
v_maxRecDepth_1600_ = lean_ctor_get(v___x_1594_, 5);
v_ngen_1601_ = lean_ctor_get(v___x_1594_, 6);
v_auxDeclNGen_1602_ = lean_ctor_get(v___x_1594_, 7);
v_infoState_1603_ = lean_ctor_get(v___x_1594_, 8);
v_traceState_1604_ = lean_ctor_get(v___x_1594_, 9);
v_prevLinterStates_1605_ = lean_ctor_get(v___x_1594_, 11);
v_codeQualityEntryTasks_1606_ = lean_ctor_get(v___x_1594_, 12);
v_isSharedCheck_1616_ = !lean_is_exclusive(v___x_1594_);
if (v_isSharedCheck_1616_ == 0)
{
lean_object* v_unused_1617_; 
v_unused_1617_ = lean_ctor_get(v___x_1594_, 10);
lean_dec(v_unused_1617_);
v___x_1608_ = v___x_1594_;
v_isShared_1609_ = v_isSharedCheck_1616_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1606_);
lean_inc(v_prevLinterStates_1605_);
lean_inc(v_traceState_1604_);
lean_inc(v_infoState_1603_);
lean_inc(v_auxDeclNGen_1602_);
lean_inc(v_ngen_1601_);
lean_inc(v_maxRecDepth_1600_);
lean_inc(v_nextMacroScope_1599_);
lean_inc(v_usedQuotCtxts_1598_);
lean_inc(v_scopes_1597_);
lean_inc(v_messages_1596_);
lean_inc(v_env_1595_);
lean_dec(v___x_1594_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1616_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1610_; lean_object* v___x_1612_; 
v___x_1610_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___closed__0));
if (v_isShared_1609_ == 0)
{
lean_ctor_set(v___x_1608_, 10, v___x_1610_);
v___x_1612_ = v___x_1608_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_env_1595_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v_messages_1596_);
lean_ctor_set(v_reuseFailAlloc_1615_, 2, v_scopes_1597_);
lean_ctor_set(v_reuseFailAlloc_1615_, 3, v_usedQuotCtxts_1598_);
lean_ctor_set(v_reuseFailAlloc_1615_, 4, v_nextMacroScope_1599_);
lean_ctor_set(v_reuseFailAlloc_1615_, 5, v_maxRecDepth_1600_);
lean_ctor_set(v_reuseFailAlloc_1615_, 6, v_ngen_1601_);
lean_ctor_set(v_reuseFailAlloc_1615_, 7, v_auxDeclNGen_1602_);
lean_ctor_set(v_reuseFailAlloc_1615_, 8, v_infoState_1603_);
lean_ctor_set(v_reuseFailAlloc_1615_, 9, v_traceState_1604_);
lean_ctor_set(v_reuseFailAlloc_1615_, 10, v___x_1610_);
lean_ctor_set(v_reuseFailAlloc_1615_, 11, v_prevLinterStates_1605_);
lean_ctor_set(v_reuseFailAlloc_1615_, 12, v_codeQualityEntryTasks_1606_);
v___x_1612_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1613_; uint8_t v_tag_1614_; 
v___x_1613_ = lean_st_ref_put(v_a_1571_, v___x_1612_);
v_tag_1614_ = 0;
struct lean_results_1 _res = {v___x_1593_, v_tag_1614_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1626_; 
v_tag_1626_ = 1;
struct lean_results_1 _res = {v___y_1586_, v_tag_1626_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___boxed(lean_object* v_cmd_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_){
_start:
{
lean_object* v_res_1631_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v_cmd_1627_, v_a_1628_, v_a_1629_);
v_res_1631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1631_, 0, _res.v0);
}
lean_dec(v_a_1629_);
lean_dec_ref(v_a_1628_);
return v_res_1631_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(lean_object* v_opts_1632_, lean_object* v_opt_1633_){
_start:
{
lean_object* v_name_1634_; lean_object* v_defValue_1635_; lean_object* v_map_1636_; lean_object* v___x_1637_; 
v_name_1634_ = lean_ctor_get(v_opt_1633_, 0);
v_defValue_1635_ = lean_ctor_get(v_opt_1633_, 1);
v_map_1636_ = lean_ctor_get(v_opts_1632_, 0);
v___x_1637_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1636_, v_name_1634_);
if (!lean_is_scalar(v___x_1637_))
{
lean_object* v_val_1639_; 
v_val_1639_ = lean_ctor_get(v___x_1637_, 0);
lean_inc(v_val_1639_);
lean_dec_ref_known(v___x_1637_, 1);
if (lean_obj_tag(v_val_1639_) == 1)
{
uint8_t v_v_1640_; 
v_v_1640_ = lean_ctor_get_uint8(v_val_1639_, 0);
lean_dec_ref_known(v_val_1639_, 0);
return v_v_1640_;
}
else
{
uint8_t v___x_1641_; 
lean_dec(v_val_1639_);
v___x_1641_ = lean_unbox(v_defValue_1635_);
return v___x_1641_;
}
}
else
{
uint8_t v___x_1638_; 
v___x_1638_ = lean_unbox(v_defValue_1635_);
return v___x_1638_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4___boxed(lean_object* v_opts_1642_, lean_object* v_opt_1643_){
_start:
{
uint8_t v_res_1644_; lean_object* v_r_1645_; 
v_res_1644_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_1642_, v_opt_1643_);
lean_dec_ref(v_opt_1643_);
lean_dec_ref(v_opts_1642_);
v_r_1645_ = lean_box(v_res_1644_);
return v_r_1645_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg(){
_start:
{
lean_object* v___x_1649_; 
v___x_1649_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___closed__0));
return v___x_1649_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___boxed(lean_object* v___dummy_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg();
return v_res_1651_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1652_; 
v___x_1652_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg();
return v___x_1652_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5(lean_object* v_s_1653_){
_start:
{
lean_object* v___x_1654_; 
v___x_1654_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___boxed(lean_object* v_s_1655_){
_start:
{
lean_object* v_res_1656_; 
v_res_1656_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5(v_s_1655_);
lean_dec_ref(v_s_1655_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46(lean_object* v_x_1664_, lean_object* v_x_1665_){
_start:
{
if (!lean_is_scalar(v_x_1665_))
{
lean_object* v_head_1666_; lean_object* v_tail_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1689_; 
v_head_1666_ = lean_ctor_get(v_x_1665_, 0);
v_tail_1667_ = lean_ctor_get(v_x_1665_, 1);
v_isSharedCheck_1689_ = !lean_is_exclusive(v_x_1665_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1669_ = v_x_1665_;
v_isShared_1670_ = v_isSharedCheck_1689_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_tail_1667_);
lean_inc(v_head_1666_);
lean_dec(v_x_1665_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1689_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v_before_1671_; lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1687_; 
v_before_1671_ = lean_ctor_get(v_head_1666_, 0);
v_isSharedCheck_1687_ = !lean_is_exclusive(v_head_1666_);
if (v_isSharedCheck_1687_ == 0)
{
lean_object* v_unused_1688_; 
v_unused_1688_ = lean_ctor_get(v_head_1666_, 1);
lean_dec(v_unused_1688_);
v___x_1673_ = v_head_1666_;
v_isShared_1674_ = v_isSharedCheck_1687_;
goto v_resetjp_1672_;
}
else
{
lean_inc(v_before_1671_);
lean_dec(v_head_1666_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1687_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1675_; lean_object* v___x_1677_; 
v___x_1675_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0));
if (v_isShared_1674_ == 0)
{
lean_ctor_set_tag(v___x_1673_, 8);
lean_ctor_set(v___x_1673_, 1, v___x_1675_);
lean_ctor_set(v___x_1673_, 0, v_x_1664_);
v___x_1677_ = v___x_1673_;
goto v_reusejp_1676_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v_x_1664_);
lean_ctor_set(v_reuseFailAlloc_1686_, 1, v___x_1675_);
v___x_1677_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1676_;
}
v_reusejp_1676_:
{
lean_object* v___x_1678_; lean_object* v___x_1680_; 
v___x_1678_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3));
if (v_isShared_1670_ == 0)
{
lean_ctor_set_tag(v___x_1669_, 8);
lean_ctor_set(v___x_1669_, 1, v___x_1678_);
lean_ctor_set(v___x_1669_, 0, v___x_1677_);
v___x_1680_ = v___x_1669_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v___x_1677_);
lean_ctor_set(v_reuseFailAlloc_1685_, 1, v___x_1678_);
v___x_1680_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1681_ = l_Lean_MessageData_ofSyntax(v_before_1671_);
v___x_1682_ = l_Lean_indentD(v___x_1681_);
v___x_1683_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1680_);
lean_ctor_set(v___x_1683_, 1, v___x_1682_);
v_x_1664_ = v___x_1683_;
v_x_1665_ = v_tail_1667_;
goto _start;
}
}
}
}
}
else
{
return v_x_1664_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(lean_object* v_msgData_1695_, lean_object* v_macroStack_1696_, lean_object* v___y_1697_){
_start:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v_scopes_1701_; lean_object* v___x_1702_; lean_object* v_opts_1703_; lean_object* v___x_1704_; uint8_t v___x_1705_; 
v___x_1699_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1700_ = lean_st_ref_get(v___y_1697_);
v_scopes_1701_ = lean_ctor_get(v___x_1700_, 2);
lean_inc(v_scopes_1701_);
lean_dec(v___x_1700_);
v___x_1702_ = l_List_head_x21___redArg(v___x_1699_, v_scopes_1701_);
lean_dec(v_scopes_1701_);
v_opts_1703_ = lean_ctor_get(v___x_1702_, 1);
lean_inc_ref(v_opts_1703_);
lean_dec(v___x_1702_);
v___x_1704_ = l_Lean_Elab_pp_macroStack;
v___x_1705_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_1703_, v___x_1704_);
lean_dec_ref(v_opts_1703_);
if (v___x_1705_ == 0)
{
uint8_t v_tag_1706_; 
lean_dec(v_macroStack_1696_);
v_tag_1706_ = 0;
struct lean_results_1 _res = {v_msgData_1695_, v_tag_1706_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1696_))
{
lean_object* v_head_1708_; lean_object* v_after_1709_; lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1724_; 
v_head_1708_ = lean_ctor_get(v_macroStack_1696_, 0);
lean_inc(v_head_1708_);
v_after_1709_ = lean_ctor_get(v_head_1708_, 1);
v_isSharedCheck_1724_ = !lean_is_exclusive(v_head_1708_);
if (v_isSharedCheck_1724_ == 0)
{
lean_object* v_unused_1725_; 
v_unused_1725_ = lean_ctor_get(v_head_1708_, 0);
lean_dec(v_unused_1725_);
v___x_1711_ = v_head_1708_;
v_isShared_1712_ = v_isSharedCheck_1724_;
goto v_resetjp_1710_;
}
else
{
lean_inc(v_after_1709_);
lean_dec(v_head_1708_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1724_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v___x_1713_; lean_object* v___x_1715_; 
v___x_1713_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0));
if (v_isShared_1712_ == 0)
{
lean_ctor_set_tag(v___x_1711_, 8);
lean_ctor_set(v___x_1711_, 1, v___x_1713_);
lean_ctor_set(v___x_1711_, 0, v_msgData_1695_);
v___x_1715_ = v___x_1711_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_msgData_1695_);
lean_ctor_set(v_reuseFailAlloc_1723_, 1, v___x_1713_);
v___x_1715_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v_msgData_1720_; lean_object* v___x_1721_; uint8_t v_tag_1722_; 
v___x_1716_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2));
v___x_1717_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1717_, 0, v___x_1715_);
lean_ctor_set(v___x_1717_, 1, v___x_1716_);
v___x_1718_ = l_Lean_MessageData_ofSyntax(v_after_1709_);
v___x_1719_ = l_Lean_indentD(v___x_1718_);
v_msgData_1720_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1720_, 0, v___x_1717_);
lean_ctor_set(v_msgData_1720_, 1, v___x_1719_);
v___x_1721_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46(v_msgData_1720_, v_macroStack_1696_);
v_tag_1722_ = 0;
struct lean_results_1 _res = {v___x_1721_, v_tag_1722_};
return _res;
}
}
}
else
{
uint8_t v_tag_1707_; 
v_tag_1707_ = 0;
struct lean_results_1 _res = {v_msgData_1695_, v_tag_1707_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___boxed(lean_object* v_msgData_1726_, lean_object* v_macroStack_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
lean_object* v_res_1730_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v_msgData_1726_, v_macroStack_1727_, v___y_1728_);
v_res_1730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1730_, 0, _res.v0);
}
lean_dec(v___y_1728_);
return v_res_1730_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1731_; 
v___x_1731_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1731_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; 
v___x_1732_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0);
v___x_1733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1732_);
return v___x_1733_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1734_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1);
v___x_1735_ = lean_unsigned_to_nat(0u);
v___x_1736_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1735_);
lean_ctor_set(v___x_1736_, 1, v___x_1735_);
lean_ctor_set(v___x_1736_, 2, v___x_1735_);
lean_ctor_set(v___x_1736_, 3, v___x_1735_);
lean_ctor_set(v___x_1736_, 4, v___x_1734_);
lean_ctor_set(v___x_1736_, 5, v___x_1734_);
lean_ctor_set(v___x_1736_, 6, v___x_1734_);
lean_ctor_set(v___x_1736_, 7, v___x_1734_);
lean_ctor_set(v___x_1736_, 8, v___x_1734_);
lean_ctor_set(v___x_1736_, 9, v___x_1734_);
lean_ctor_set(v___x_1736_, 10, v___x_1734_);
return v___x_1736_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
v___x_1737_ = lean_unsigned_to_nat(32u);
v___x_1738_ = lean_mk_empty_array_with_capacity(v___x_1737_);
v___x_1739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1738_);
return v___x_1739_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___x_1740_ = ((size_t)5ULL);
v___x_1741_ = lean_unsigned_to_nat(0u);
v___x_1742_ = lean_unsigned_to_nat(32u);
v___x_1743_ = lean_mk_empty_array_with_capacity(v___x_1742_);
v___x_1744_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3);
v___x_1745_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1745_, 0, v___x_1744_);
lean_ctor_set(v___x_1745_, 1, v___x_1743_);
lean_ctor_set(v___x_1745_, 2, v___x_1741_);
lean_ctor_set(v___x_1745_, 3, v___x_1741_);
lean_ctor_set_usize(v___x_1745_, 4, v___x_1740_);
return v___x_1745_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1746_ = lean_box(1);
v___x_1747_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4);
v___x_1748_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1);
v___x_1749_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1748_);
lean_ctor_set(v___x_1749_, 1, v___x_1747_);
lean_ctor_set(v___x_1749_, 2, v___x_1746_);
return v___x_1749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(lean_object* v_msgData_1750_, lean_object* v___y_1751_){
_start:
{
lean_object* v___x_1753_; lean_object* v_env_1754_; uint8_t v___x_1755_; lean_object* v_env_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v_scopes_1759_; lean_object* v___x_1760_; lean_object* v_opts_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; uint8_t v_tag_1766_; 
v___x_1753_ = lean_st_ref_get(v___y_1751_);
v_env_1754_ = lean_ctor_get(v___x_1753_, 0);
lean_inc_ref(v_env_1754_);
lean_dec(v___x_1753_);
v___x_1755_ = 0;
v_env_1756_ = l_Lean_Environment_setRecordingDeps(v_env_1754_, v___x_1755_);
v___x_1757_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1758_ = lean_st_ref_get(v___y_1751_);
v_scopes_1759_ = lean_ctor_get(v___x_1758_, 2);
lean_inc(v_scopes_1759_);
lean_dec(v___x_1758_);
v___x_1760_ = l_List_head_x21___redArg(v___x_1757_, v_scopes_1759_);
lean_dec(v_scopes_1759_);
v_opts_1761_ = lean_ctor_get(v___x_1760_, 1);
lean_inc_ref(v_opts_1761_);
lean_dec(v___x_1760_);
v___x_1762_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2);
v___x_1763_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5);
v___x_1764_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1764_, 0, v_env_1756_);
lean_ctor_set(v___x_1764_, 1, v___x_1762_);
lean_ctor_set(v___x_1764_, 2, v___x_1763_);
lean_ctor_set(v___x_1764_, 3, v_opts_1761_);
v___x_1765_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1764_);
lean_ctor_set(v___x_1765_, 1, v_msgData_1750_);
v_tag_1766_ = 0;
struct lean_results_1 _res = {v___x_1765_, v_tag_1766_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_msgData_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_){
_start:
{
lean_object* v_res_1770_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msgData_1767_, v___y_1768_);
v_res_1770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1770_, 0, _res.v0);
}
lean_dec(v___y_1768_);
return v_res_1770_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(lean_object* v_msg_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_){
_start:
{
lean_object* v___y_1775_; uint8_t v___y_1776_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1772_);
v___y_1775_ = _res.v0;
v___y_1776_ = _res.v1;
}
if (v___y_1776_ == 0)
{
lean_object* v_macroStack_1777_; lean_object* v___x_1778_; lean_object* v___y_1779_; uint8_t v___y_1780_; lean_object* v___y_1781_; uint8_t v___y_1782_; lean_object* v___x_1783_; uint8_t v_tag_1784_; 
v_macroStack_1777_ = lean_ctor_get(v___y_1772_, 4);
v___x_1778_ = l_Lean_Elab_getBetterRef(v___y_1775_, v_macroStack_1777_);
lean_dec(v___y_1775_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msg_1771_, v___y_1773_);
v___y_1779_ = _res.v0;
v___y_1780_ = _res.v1;
}
lean_inc(v_macroStack_1777_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v___y_1779_, v_macroStack_1777_, v___y_1773_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
v___x_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1783_, 0, v___x_1778_);
lean_ctor_set(v___x_1783_, 1, v___y_1781_);
v_tag_1784_ = 1;
struct lean_results_1 _res = {v___x_1783_, v_tag_1784_};
return _res;
}
else
{
uint8_t v_tag_1785_; 
lean_dec_ref(v_msg_1771_);
v_tag_1785_ = 1;
struct lean_results_1 _res = {v___y_1775_, v_tag_1785_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg___boxed(lean_object* v_msg_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_){
_start:
{
lean_object* v_res_1790_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_1786_, v___y_1787_, v___y_1788_);
v_res_1790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1790_, 0, _res.v0);
}
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
return v_res_1790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(lean_object* v_ref_1791_, lean_object* v_msg_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
lean_object* v___y_1796_; uint8_t v___y_1797_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1793_);
v___y_1796_ = _res.v0;
v___y_1797_ = _res.v1;
}
if (v___y_1797_ == 0)
{
lean_object* v_fileName_1798_; lean_object* v_fileMap_1799_; lean_object* v_currRecDepth_1800_; lean_object* v_cmdPos_1801_; lean_object* v_macroStack_1802_; lean_object* v_quotContext_x3f_1803_; lean_object* v_currMacroScope_1804_; lean_object* v_snap_x3f_1805_; lean_object* v_cancelTk_x3f_1806_; uint8_t v_suppressElabErrors_1807_; uint8_t v_checkDeprecated_1808_; lean_object* v_ref_1809_; lean_object* v___x_1810_; lean_object* v___y_1811_; uint8_t v___y_1812_; 
v_fileName_1798_ = lean_ctor_get(v___y_1793_, 0);
v_fileMap_1799_ = lean_ctor_get(v___y_1793_, 1);
v_currRecDepth_1800_ = lean_ctor_get(v___y_1793_, 2);
v_cmdPos_1801_ = lean_ctor_get(v___y_1793_, 3);
v_macroStack_1802_ = lean_ctor_get(v___y_1793_, 4);
v_quotContext_x3f_1803_ = lean_ctor_get(v___y_1793_, 5);
v_currMacroScope_1804_ = lean_ctor_get(v___y_1793_, 6);
v_snap_x3f_1805_ = lean_ctor_get(v___y_1793_, 8);
v_cancelTk_x3f_1806_ = lean_ctor_get(v___y_1793_, 9);
v_suppressElabErrors_1807_ = lean_ctor_get_uint8(v___y_1793_, sizeof(void*)*10);
v_checkDeprecated_1808_ = lean_ctor_get_uint8(v___y_1793_, sizeof(void*)*10 + 1);
v_ref_1809_ = l_Lean_replaceRef(v_ref_1791_, v___y_1796_);
lean_dec(v___y_1796_);
lean_inc(v_cancelTk_x3f_1806_);
lean_inc(v_snap_x3f_1805_);
lean_inc(v_currMacroScope_1804_);
lean_inc(v_quotContext_x3f_1803_);
lean_inc(v_macroStack_1802_);
lean_inc(v_cmdPos_1801_);
lean_inc(v_currRecDepth_1800_);
lean_inc_ref(v_fileMap_1799_);
lean_inc_ref(v_fileName_1798_);
v___x_1810_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1810_, 0, v_fileName_1798_);
lean_ctor_set(v___x_1810_, 1, v_fileMap_1799_);
lean_ctor_set(v___x_1810_, 2, v_currRecDepth_1800_);
lean_ctor_set(v___x_1810_, 3, v_cmdPos_1801_);
lean_ctor_set(v___x_1810_, 4, v_macroStack_1802_);
lean_ctor_set(v___x_1810_, 5, v_quotContext_x3f_1803_);
lean_ctor_set(v___x_1810_, 6, v_currMacroScope_1804_);
lean_ctor_set(v___x_1810_, 7, v_ref_1809_);
lean_ctor_set(v___x_1810_, 8, v_snap_x3f_1805_);
lean_ctor_set(v___x_1810_, 9, v_cancelTk_x3f_1806_);
lean_ctor_set_uint8(v___x_1810_, sizeof(void*)*10, v_suppressElabErrors_1807_);
lean_ctor_set_uint8(v___x_1810_, sizeof(void*)*10 + 1, v_checkDeprecated_1808_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_1792_, v___x_1810_, v___y_1794_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
lean_dec_ref_known(v___x_1810_, 10);
struct lean_results_1 _res = {v___y_1811_, v___y_1812_};
return _res;
}
else
{
uint8_t v_tag_1813_; 
lean_dec_ref(v_msg_1792_);
v_tag_1813_ = 1;
struct lean_results_1 _res = {v___y_1796_, v_tag_1813_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg___boxed(lean_object* v_ref_1814_, lean_object* v_msg_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_){
_start:
{
lean_object* v_res_1819_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_ref_1814_, v_msg_1815_, v___y_1816_, v___y_1817_);
v_res_1819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1819_, 0, _res.v0);
}
lean_dec(v___y_1817_);
lean_dec_ref(v___y_1816_);
lean_dec(v_ref_1814_);
return v_res_1819_;
}
}
static lean_object* _init_l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1(void){
_start:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1821_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__0));
v___x_1822_ = l_Lean_stringToMessageData(v___x_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(lean_object* v_stx_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
lean_object* v___x_1837_; lean_object* v___x_1838_; 
v___x_1837_ = lean_unsigned_to_nat(1u);
v___x_1838_ = l_Lean_Syntax_getArg(v_stx_1826_, v___x_1837_);
if (lean_obj_tag(v___x_1838_) == 1)
{
lean_object* v_kind_1839_; 
v_kind_1839_ = lean_ctor_get(v___x_1838_, 1);
lean_inc(v_kind_1839_);
if (lean_obj_tag(v_kind_1839_) == 1)
{
lean_object* v_pre_1840_; 
v_pre_1840_ = lean_ctor_get(v_kind_1839_, 0);
lean_inc(v_pre_1840_);
if (lean_obj_tag(v_pre_1840_) == 1)
{
lean_object* v_pre_1841_; 
v_pre_1841_ = lean_ctor_get(v_pre_1840_, 0);
lean_inc(v_pre_1841_);
if (lean_obj_tag(v_pre_1841_) == 1)
{
lean_object* v_pre_1842_; 
v_pre_1842_ = lean_ctor_get(v_pre_1841_, 0);
lean_inc(v_pre_1842_);
if (lean_obj_tag(v_pre_1842_) == 1)
{
lean_object* v_pre_1843_; 
v_pre_1843_ = lean_ctor_get(v_pre_1842_, 0);
if (lean_obj_tag(v_pre_1843_) == 0)
{
lean_object* v_args_1844_; lean_object* v_str_1845_; lean_object* v_str_1846_; lean_object* v_str_1847_; lean_object* v_str_1848_; lean_object* v___x_1849_; uint8_t v___x_1850_; 
v_args_1844_ = lean_ctor_get(v___x_1838_, 2);
lean_inc_ref(v_args_1844_);
lean_dec_ref_known(v___x_1838_, 3);
v_str_1845_ = lean_ctor_get(v_kind_1839_, 1);
lean_inc_ref(v_str_1845_);
lean_dec_ref_known(v_kind_1839_, 2);
v_str_1846_ = lean_ctor_get(v_pre_1840_, 1);
lean_inc_ref(v_str_1846_);
lean_dec_ref_known(v_pre_1840_, 2);
v_str_1847_ = lean_ctor_get(v_pre_1841_, 1);
lean_inc_ref(v_str_1847_);
lean_dec_ref_known(v_pre_1841_, 2);
v_str_1848_ = lean_ctor_get(v_pre_1842_, 1);
lean_inc_ref(v_str_1848_);
lean_dec_ref_known(v_pre_1842_, 2);
v___x_1849_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
v___x_1850_ = lean_string_dec_eq(v_str_1848_, v___x_1849_);
lean_dec_ref(v_str_1848_);
if (v___x_1850_ == 0)
{
lean_dec_ref(v_str_1847_);
lean_dec_ref(v_str_1846_);
lean_dec_ref(v_str_1845_);
lean_dec_ref(v_args_1844_);
goto v___jp_1830_;
}
else
{
lean_object* v___x_1851_; uint8_t v___x_1852_; 
v___x_1851_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__2));
v___x_1852_ = lean_string_dec_eq(v_str_1847_, v___x_1851_);
lean_dec_ref(v_str_1847_);
if (v___x_1852_ == 0)
{
lean_dec_ref(v_str_1846_);
lean_dec_ref(v_str_1845_);
lean_dec_ref(v_args_1844_);
goto v___jp_1830_;
}
else
{
lean_object* v___x_1853_; uint8_t v___x_1854_; 
v___x_1853_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__3));
v___x_1854_ = lean_string_dec_eq(v_str_1846_, v___x_1853_);
lean_dec_ref(v_str_1846_);
if (v___x_1854_ == 0)
{
lean_dec_ref(v_str_1845_);
lean_dec_ref(v_args_1844_);
goto v___jp_1830_;
}
else
{
lean_object* v___x_1855_; uint8_t v___x_1856_; 
v___x_1855_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__4));
v___x_1856_ = lean_string_dec_eq(v_str_1845_, v___x_1855_);
lean_dec_ref(v_str_1845_);
if (v___x_1856_ == 0)
{
lean_dec_ref(v_args_1844_);
goto v___jp_1830_;
}
else
{
lean_object* v___x_1857_; lean_object* v___x_1858_; uint8_t v___x_1859_; 
v___x_1857_ = lean_array_get_size(v_args_1844_);
v___x_1858_ = lean_unsigned_to_nat(2u);
v___x_1859_ = lean_nat_dec_eq(v___x_1857_, v___x_1858_);
if (v___x_1859_ == 0)
{
lean_dec_ref(v_args_1844_);
goto v___jp_1830_;
}
else
{
lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1860_ = lean_unsigned_to_nat(0u);
v___x_1861_ = lean_array_fget(v_args_1844_, v___x_1860_);
lean_dec_ref(v_args_1844_);
if (lean_obj_tag(v___x_1861_) == 2)
{
lean_object* v_val_1862_; uint8_t v_tag_1863_; 
lean_dec(v_stx_1826_);
v_val_1862_ = lean_ctor_get(v___x_1861_, 1);
lean_inc_ref(v_val_1862_);
lean_dec_ref_known(v___x_1861_, 2);
v_tag_1863_ = 0;
struct lean_results_1 _res = {v_val_1862_, v_tag_1863_};
return _res;
}
else
{
lean_dec(v___x_1861_);
goto v___jp_1830_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1842_, 2);
lean_dec_ref_known(v_pre_1841_, 2);
lean_dec_ref_known(v_pre_1840_, 2);
lean_dec_ref_known(v_kind_1839_, 2);
lean_dec_ref_known(v___x_1838_, 3);
goto v___jp_1830_;
}
}
else
{
lean_dec_ref_known(v_pre_1841_, 2);
lean_dec(v_pre_1842_);
lean_dec_ref_known(v_pre_1840_, 2);
lean_dec_ref_known(v_kind_1839_, 2);
lean_dec_ref_known(v___x_1838_, 3);
goto v___jp_1830_;
}
}
else
{
lean_dec(v_pre_1841_);
lean_dec_ref_known(v_pre_1840_, 2);
lean_dec_ref_known(v_kind_1839_, 2);
lean_dec_ref_known(v___x_1838_, 3);
goto v___jp_1830_;
}
}
else
{
lean_dec(v_pre_1840_);
lean_dec_ref_known(v_kind_1839_, 2);
lean_dec_ref_known(v___x_1838_, 3);
goto v___jp_1830_;
}
}
else
{
lean_dec_ref_known(v___x_1838_, 3);
lean_dec(v_kind_1839_);
goto v___jp_1830_;
}
}
else
{
lean_dec(v___x_1838_);
goto v___jp_1830_;
}
v___jp_1830_:
{
lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___y_1835_; uint8_t v___y_1836_; 
v___x_1831_ = lean_obj_once(&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1, &l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1_once, _init_l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1);
lean_inc(v_stx_1826_);
v___x_1832_ = l_Lean_MessageData_ofSyntax(v_stx_1826_);
v___x_1833_ = l_Lean_indentD(v___x_1832_);
v___x_1834_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1834_, 0, v___x_1831_);
lean_ctor_set(v___x_1834_, 1, v___x_1833_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_stx_1826_, v___x_1834_, v___y_1827_, v___y_1828_);
v___y_1835_ = _res.v0;
v___y_1836_ = _res.v1;
}
lean_dec(v_stx_1826_);
struct lean_results_1 _res = {v___y_1835_, v___y_1836_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___boxed(lean_object* v_stx_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
lean_object* v_res_1868_; 
{
struct lean_results_1 _res = l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(v_stx_1864_, v___y_1865_, v___y_1866_);
v_res_1868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1868_, 0, _res.v0);
}
lean_dec(v___y_1866_);
lean_dec_ref(v___y_1865_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(lean_object* v_as_1869_, size_t v_sz_1870_, size_t v_i_1871_, lean_object* v_b_1872_){
_start:
{
lean_object* v_a_1874_; uint8_t v___x_1878_; 
v___x_1878_ = lean_usize_dec_lt(v_i_1871_, v_sz_1870_);
if (v___x_1878_ == 0)
{
return v_b_1872_;
}
else
{
lean_object* v_a_1879_; lean_object* v_fst_1880_; lean_object* v_snd_1881_; lean_object* v_out_1882_; uint8_t v___x_1883_; 
v_a_1879_ = lean_array_uget_borrowed(v_as_1869_, v_i_1871_);
v_fst_1880_ = lean_ctor_get(v_a_1879_, 0);
v_snd_1881_ = lean_ctor_get(v_a_1879_, 1);
v_out_1882_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1883_ = lean_string_dec_eq(v_snd_1881_, v_out_1882_);
if (v___x_1883_ == 0)
{
uint8_t v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1884_ = lean_unbox(v_fst_1880_);
v___x_1885_ = l_Lean_Diff_Action_linePrefix(v___x_1884_);
v___x_1886_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8));
v___x_1887_ = lean_string_append(v___x_1885_, v___x_1886_);
v___x_1888_ = lean_string_append(v___x_1887_, v_snd_1881_);
v___x_1889_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_1890_ = lean_string_append(v___x_1888_, v___x_1889_);
v___x_1891_ = lean_string_append(v_b_1872_, v___x_1890_);
lean_dec_ref(v___x_1890_);
v_a_1874_ = v___x_1891_;
goto v___jp_1873_;
}
else
{
uint8_t v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; 
v___x_1892_ = lean_unbox(v_fst_1880_);
v___x_1893_ = l_Lean_Diff_Action_linePrefix(v___x_1892_);
v___x_1894_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_1895_ = lean_string_append(v___x_1893_, v___x_1894_);
v___x_1896_ = lean_string_append(v_b_1872_, v___x_1895_);
lean_dec_ref(v___x_1895_);
v_a_1874_ = v___x_1896_;
goto v___jp_1873_;
}
}
v___jp_1873_:
{
size_t v___x_1875_; size_t v___x_1876_; 
v___x_1875_ = ((size_t)1ULL);
v___x_1876_ = lean_usize_add(v_i_1871_, v___x_1875_);
v_i_1871_ = v___x_1876_;
v_b_1872_ = v_a_1874_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19___boxed(lean_object* v_as_1897_, lean_object* v_sz_1898_, lean_object* v_i_1899_, lean_object* v_b_1900_){
_start:
{
size_t v_sz_boxed_1901_; size_t v_i_boxed_1902_; lean_object* v_res_1903_; 
v_sz_boxed_1901_ = lean_unbox_usize(v_sz_1898_);
lean_dec(v_sz_1898_);
v_i_boxed_1902_ = lean_unbox_usize(v_i_1899_);
lean_dec(v_i_1899_);
v_res_1903_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(v_as_1897_, v_sz_boxed_1901_, v_i_boxed_1902_, v_b_1900_);
lean_dec_ref(v_as_1897_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(lean_object* v_lines_1904_){
_start:
{
lean_object* v_out_1905_; size_t v_sz_1906_; size_t v___x_1907_; lean_object* v___x_1908_; 
v_out_1905_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v_sz_1906_ = lean_array_size(v_lines_1904_);
v___x_1907_ = ((size_t)0ULL);
v___x_1908_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(v_lines_1904_, v_sz_1906_, v___x_1907_, v_out_1905_);
return v___x_1908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8___boxed(lean_object* v_lines_1909_){
_start:
{
lean_object* v_res_1910_; 
v_res_1910_ = l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(v_lines_1909_);
lean_dec_ref(v_lines_1909_);
return v_res_1910_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(lean_object* v_filterFn_1911_, lean_object* v_as_x27_1912_, lean_object* v_b_1913_){
_start:
{
if (!lean_is_scalar(v_as_x27_1912_))
{
lean_object* v_head_1916_; uint8_t v_isSilent_1917_; 
v_head_1916_ = lean_ctor_get(v_as_x27_1912_, 0);
v_isSilent_1917_ = lean_ctor_get_uint8(v_head_1916_, sizeof(void*)*5 + 2);
if (v_isSilent_1917_ == 0)
{
lean_object* v_tail_1918_; lean_object* v_fst_1919_; lean_object* v_snd_1920_; lean_object* v___x_1922_; uint8_t v_isShared_1923_; uint8_t v_isSharedCheck_1943_; 
v_tail_1918_ = lean_ctor_get(v_as_x27_1912_, 1);
v_fst_1919_ = lean_ctor_get(v_b_1913_, 0);
v_snd_1920_ = lean_ctor_get(v_b_1913_, 1);
v_isSharedCheck_1943_ = !lean_is_exclusive(v_b_1913_);
if (v_isSharedCheck_1943_ == 0)
{
v___x_1922_ = v_b_1913_;
v_isShared_1923_ = v_isSharedCheck_1943_;
goto v_resetjp_1921_;
}
else
{
lean_inc(v_snd_1920_);
lean_inc(v_fst_1919_);
lean_dec(v_b_1913_);
v___x_1922_ = lean_box(0);
v_isShared_1923_ = v_isSharedCheck_1943_;
goto v_resetjp_1921_;
}
v_resetjp_1921_:
{
lean_object* v___x_1924_; uint8_t v___x_1925_; 
lean_inc_ref(v_filterFn_1911_);
lean_inc(v_head_1916_);
v___x_1924_ = lean_apply_1(v_filterFn_1911_, v_head_1916_);
v___x_1925_ = lean_unbox(v___x_1924_);
switch(v___x_1925_)
{
case 0:
{
lean_object* v___x_1926_; lean_object* v___x_1928_; 
lean_inc(v_head_1916_);
v___x_1926_ = l_Lean_MessageLog_add(v_head_1916_, v_fst_1919_);
if (v_isShared_1923_ == 0)
{
lean_ctor_set(v___x_1922_, 0, v___x_1926_);
v___x_1928_ = v___x_1922_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v___x_1926_);
lean_ctor_set(v_reuseFailAlloc_1931_, 1, v_snd_1920_);
v___x_1928_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
v_as_x27_1912_ = v_tail_1918_;
v_b_1913_ = v___x_1928_;
goto _start;
}
}
case 1:
{
lean_object* v___x_1933_; 
if (v_isShared_1923_ == 0)
{
v___x_1933_ = v___x_1922_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_fst_1919_);
lean_ctor_set(v_reuseFailAlloc_1936_, 1, v_snd_1920_);
v___x_1933_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
v_as_x27_1912_ = v_tail_1918_;
v_b_1913_ = v___x_1933_;
goto _start;
}
}
case 2:
{
lean_object* v___x_1937_; lean_object* v___x_1939_; 
lean_inc(v_head_1916_);
v___x_1937_ = l_Lean_MessageLog_add(v_head_1916_, v_snd_1920_);
if (v_isShared_1923_ == 0)
{
lean_ctor_set(v___x_1922_, 1, v___x_1937_);
v___x_1939_ = v___x_1922_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v_fst_1919_);
lean_ctor_set(v_reuseFailAlloc_1942_, 1, v___x_1937_);
v___x_1939_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
v_as_x27_1912_ = v_tail_1918_;
v_b_1913_ = v___x_1939_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_tail_1944_; lean_object* v_fst_1945_; lean_object* v_snd_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1955_; 
v_tail_1944_ = lean_ctor_get(v_as_x27_1912_, 1);
v_fst_1945_ = lean_ctor_get(v_b_1913_, 0);
v_snd_1946_ = lean_ctor_get(v_b_1913_, 1);
v_isSharedCheck_1955_ = !lean_is_exclusive(v_b_1913_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1948_ = v_b_1913_;
v_isShared_1949_ = v_isSharedCheck_1955_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_snd_1946_);
lean_inc(v_fst_1945_);
lean_dec(v_b_1913_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1955_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1951_; 
if (v_isShared_1949_ == 0)
{
v___x_1951_ = v___x_1948_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_fst_1945_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v_snd_1946_);
v___x_1951_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
v_as_x27_1912_ = v_tail_1944_;
v_b_1913_ = v___x_1951_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_1915_; 
lean_dec_ref(v_filterFn_1911_);
v_tag_1915_ = 0;
struct lean_results_1 _res = {v_b_1913_, v_tag_1915_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg___boxed(lean_object* v_filterFn_1956_, lean_object* v_as_x27_1957_, lean_object* v_b_1958_, lean_object* v___y_1959_){
_start:
{
lean_object* v_res_1960_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_1956_, v_as_x27_1957_, v_b_1958_);
v_res_1960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1960_, 0, _res.v0);
}
lean_dec(v_as_x27_1957_);
return v_res_1960_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(lean_object* v_s_1961_, lean_object* v_a_1962_, uint8_t v_b_1963_){
_start:
{
uint8_t v___x_1964_; 
v___x_1964_ = 0;
switch(lean_obj_tag(v_a_1962_))
{
case 0:
{
lean_object* v_pos_1965_; lean_object* v_startInclusive_1966_; lean_object* v_endExclusive_1967_; lean_object* v___x_1968_; uint8_t v_decide_1969_; 
v_pos_1965_ = lean_ctor_get(v_a_1962_, 0);
lean_inc(v_pos_1965_);
lean_dec_ref_known(v_a_1962_, 1);
v_startInclusive_1966_ = lean_ctor_get(v_s_1961_, 1);
v_endExclusive_1967_ = lean_ctor_get(v_s_1961_, 2);
v___x_1968_ = lean_nat_sub(v_endExclusive_1967_, v_startInclusive_1966_);
v_decide_1969_ = lean_nat_dec_eq(v_pos_1965_, v___x_1968_);
lean_dec(v___x_1968_);
lean_dec(v_pos_1965_);
if (v_decide_1969_ == 0)
{
uint8_t v___x_1970_; 
v___x_1970_ = 1;
return v___x_1970_;
}
else
{
return v_decide_1969_;
}
}
case 1:
{
lean_object* v_pos_1971_; lean_object* v___x_1973_; uint8_t v_isShared_1974_; uint8_t v_isSharedCheck_1984_; 
v_pos_1971_ = lean_ctor_get(v_a_1962_, 0);
v_isSharedCheck_1984_ = !lean_is_exclusive(v_a_1962_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1973_ = v_a_1962_;
v_isShared_1974_ = v_isSharedCheck_1984_;
goto v_resetjp_1972_;
}
else
{
lean_inc(v_pos_1971_);
lean_dec(v_a_1962_);
v___x_1973_ = lean_box(0);
v_isShared_1974_ = v_isSharedCheck_1984_;
goto v_resetjp_1972_;
}
v_resetjp_1972_:
{
lean_object* v_str_1975_; lean_object* v_startInclusive_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1981_; 
v_str_1975_ = lean_ctor_get(v_s_1961_, 0);
v_startInclusive_1976_ = lean_ctor_get(v_s_1961_, 1);
v___x_1977_ = lean_nat_add(v_startInclusive_1976_, v_pos_1971_);
lean_dec(v_pos_1971_);
v___x_1978_ = lean_string_utf8_next_fast(v_str_1975_, v___x_1977_);
lean_dec(v___x_1977_);
v___x_1979_ = lean_nat_sub(v___x_1978_, v_startInclusive_1976_);
if (v_isShared_1974_ == 0)
{
lean_ctor_set_tag(v___x_1973_, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1979_);
v___x_1981_ = v___x_1973_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v___x_1979_);
v___x_1981_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
v_a_1962_ = v___x_1981_;
v_b_1963_ = v___x_1964_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_1985_; lean_object* v_table_1986_; lean_object* v_stackPos_1987_; lean_object* v_needlePos_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_2041_; 
v_needle_1985_ = lean_ctor_get(v_a_1962_, 0);
v_table_1986_ = lean_ctor_get(v_a_1962_, 1);
v_stackPos_1987_ = lean_ctor_get(v_a_1962_, 2);
v_needlePos_1988_ = lean_ctor_get(v_a_1962_, 3);
v_isSharedCheck_2041_ = !lean_is_exclusive(v_a_1962_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_1990_ = v_a_1962_;
v_isShared_1991_ = v_isSharedCheck_2041_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_needlePos_1988_);
lean_inc(v_stackPos_1987_);
lean_inc(v_table_1986_);
lean_inc(v_needle_1985_);
lean_dec(v_a_1962_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_2041_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v_str_1992_; lean_object* v_startInclusive_1993_; lean_object* v_endExclusive_1994_; lean_object* v_str_1995_; lean_object* v_startInclusive_1996_; lean_object* v_endExclusive_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; uint8_t v___x_2002_; 
v_str_1992_ = lean_ctor_get(v_needle_1985_, 0);
v_startInclusive_1993_ = lean_ctor_get(v_needle_1985_, 1);
v_endExclusive_1994_ = lean_ctor_get(v_needle_1985_, 2);
v_str_1995_ = lean_ctor_get(v_s_1961_, 0);
v_startInclusive_1996_ = lean_ctor_get(v_s_1961_, 1);
v_endExclusive_1997_ = lean_ctor_get(v_s_1961_, 2);
v___x_1998_ = lean_nat_sub(v_stackPos_1987_, v_needlePos_1988_);
v___x_1999_ = lean_nat_sub(v_endExclusive_1994_, v_startInclusive_1993_);
v___x_2000_ = lean_nat_add(v___x_1998_, v___x_1999_);
v___x_2001_ = lean_nat_sub(v_endExclusive_1997_, v_startInclusive_1996_);
v___x_2002_ = lean_nat_dec_le(v___x_2000_, v___x_2001_);
lean_dec(v___x_2000_);
if (v___x_2002_ == 0)
{
uint8_t v___x_2003_; 
lean_dec(v___x_1999_);
lean_del_object(v___x_1990_);
lean_dec(v_needlePos_1988_);
lean_dec(v_stackPos_1987_);
lean_dec_ref(v_table_1986_);
lean_dec_ref(v_needle_1985_);
v___x_2003_ = lean_nat_dec_lt(v___x_1998_, v___x_2001_);
lean_dec(v___x_2001_);
lean_dec(v___x_1998_);
if (v___x_2003_ == 0)
{
return v_b_1963_;
}
else
{
lean_object* v___x_2004_; 
v___x_2004_ = lean_box(3);
v_a_1962_ = v___x_2004_;
v_b_1963_ = v___x_1964_;
goto _start;
}
}
else
{
lean_object* v___x_2006_; uint8_t v_stackByte_2007_; lean_object* v___x_2008_; uint8_t v_patByte_2009_; uint8_t v___x_2010_; 
lean_dec(v___x_2001_);
lean_dec(v___x_1998_);
v___x_2006_ = lean_nat_add(v_startInclusive_1996_, v_stackPos_1987_);
v_stackByte_2007_ = lean_string_get_byte_fast(v_str_1995_, v___x_2006_);
v___x_2008_ = lean_nat_add(v_startInclusive_1993_, v_needlePos_1988_);
v_patByte_2009_ = lean_string_get_byte_fast(v_str_1992_, v___x_2008_);
v___x_2010_ = lean_uint8_dec_eq(v_stackByte_2007_, v_patByte_2009_);
if (v___x_2010_ == 0)
{
lean_object* v___x_2011_; uint8_t v_decide_2012_; 
lean_dec(v___x_1999_);
v___x_2011_ = lean_unsigned_to_nat(0u);
v_decide_2012_ = lean_nat_dec_eq(v_needlePos_1988_, v___x_2011_);
if (v_decide_2012_ == 0)
{
lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v_newNeedlePos_2015_; uint8_t v___x_2016_; 
v___x_2013_ = lean_unsigned_to_nat(1u);
v___x_2014_ = lean_nat_sub(v_needlePos_1988_, v___x_2013_);
lean_dec(v_needlePos_1988_);
v_newNeedlePos_2015_ = lean_array_fget_borrowed(v_table_1986_, v___x_2014_);
lean_dec(v___x_2014_);
v___x_2016_ = lean_nat_dec_eq(v_newNeedlePos_2015_, v___x_2011_);
if (v___x_2016_ == 0)
{
lean_object* v___x_2018_; 
lean_inc(v_newNeedlePos_2015_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 3, v_newNeedlePos_2015_);
v___x_2018_ = v___x_1990_;
goto v_reusejp_2017_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v_needle_1985_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v_table_1986_);
lean_ctor_set(v_reuseFailAlloc_2020_, 2, v_stackPos_1987_);
lean_ctor_set(v_reuseFailAlloc_2020_, 3, v_newNeedlePos_2015_);
v___x_2018_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2017_;
}
v_reusejp_2017_:
{
v_a_1962_ = v___x_2018_;
v_b_1963_ = v___x_1964_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_2021_; lean_object* v___x_2023_; 
v_nextStackPos_2021_ = l_String_Slice_posGE___redArg(v_s_1961_, v_stackPos_1987_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 3, v___x_2011_);
lean_ctor_set(v___x_1990_, 2, v_nextStackPos_2021_);
v___x_2023_ = v___x_1990_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v_needle_1985_);
lean_ctor_set(v_reuseFailAlloc_2025_, 1, v_table_1986_);
lean_ctor_set(v_reuseFailAlloc_2025_, 2, v_nextStackPos_2021_);
lean_ctor_set(v_reuseFailAlloc_2025_, 3, v___x_2011_);
v___x_2023_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
v_a_1962_ = v___x_2023_;
v_b_1963_ = v___x_1964_;
goto _start;
}
}
}
else
{
lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v_nextStackPos_2028_; lean_object* v___x_2030_; 
lean_dec(v_needlePos_1988_);
v___x_2026_ = lean_unsigned_to_nat(1u);
v___x_2027_ = lean_nat_add(v_stackPos_1987_, v___x_2026_);
lean_dec(v_stackPos_1987_);
v_nextStackPos_2028_ = l_String_Slice_posGE___redArg(v_s_1961_, v___x_2027_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 3, v___x_2011_);
lean_ctor_set(v___x_1990_, 2, v_nextStackPos_2028_);
v___x_2030_ = v___x_1990_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v_needle_1985_);
lean_ctor_set(v_reuseFailAlloc_2032_, 1, v_table_1986_);
lean_ctor_set(v_reuseFailAlloc_2032_, 2, v_nextStackPos_2028_);
lean_ctor_set(v_reuseFailAlloc_2032_, 3, v___x_2011_);
v___x_2030_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
v_a_1962_ = v___x_2030_;
v_b_1963_ = v___x_1964_;
goto _start;
}
}
}
else
{
lean_object* v___x_2033_; lean_object* v_nextNeedlePos_2034_; uint8_t v_decide_2035_; 
v___x_2033_ = lean_unsigned_to_nat(1u);
v_nextNeedlePos_2034_ = lean_nat_add(v_needlePos_1988_, v___x_2033_);
lean_dec(v_needlePos_1988_);
v_decide_2035_ = lean_nat_dec_eq(v_nextNeedlePos_2034_, v___x_1999_);
lean_dec(v___x_1999_);
if (v_decide_2035_ == 0)
{
lean_object* v_nextStackPos_2036_; lean_object* v___x_2038_; 
v_nextStackPos_2036_ = lean_nat_add(v_stackPos_1987_, v___x_2033_);
lean_dec(v_stackPos_1987_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 3, v_nextNeedlePos_2034_);
lean_ctor_set(v___x_1990_, 2, v_nextStackPos_2036_);
v___x_2038_ = v___x_1990_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_needle_1985_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v_table_1986_);
lean_ctor_set(v_reuseFailAlloc_2040_, 2, v_nextStackPos_2036_);
lean_ctor_set(v_reuseFailAlloc_2040_, 3, v_nextNeedlePos_2034_);
v___x_2038_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
v_a_1962_ = v___x_2038_;
goto _start;
}
}
else
{
lean_dec(v_nextNeedlePos_2034_);
lean_del_object(v___x_1990_);
lean_dec(v_stackPos_1987_);
lean_dec_ref(v_table_1986_);
lean_dec_ref(v_needle_1985_);
return v_decide_2035_;
}
}
}
}
}
case 3:
{
return v_b_1963_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg___boxed(lean_object* v_s_2042_, lean_object* v_a_2043_, lean_object* v_b_2044_){
_start:
{
uint8_t v_b_boxed_2045_; uint8_t v_res_2046_; lean_object* v_r_2047_; 
v_b_boxed_2045_ = lean_unbox(v_b_2044_);
v_res_2046_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_2042_, v_a_2043_, v_b_boxed_2045_);
lean_dec_ref(v_s_2042_);
v_r_2047_ = lean_box(v_res_2046_);
return v_r_2047_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(lean_object* v___x_2050_, lean_object* v_s_2051_){
_start:
{
lean_object* v___y_2053_; lean_object* v___x_2056_; lean_object* v___x_2057_; uint8_t v___x_2058_; 
v___x_2056_ = lean_unsigned_to_nat(0u);
v___x_2057_ = lean_string_utf8_byte_size(v___x_2050_);
v___x_2058_ = lean_nat_dec_eq(v___x_2057_, v___x_2056_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2059_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2050_);
lean_ctor_set(v___x_2059_, 1, v___x_2056_);
lean_ctor_set(v___x_2059_, 2, v___x_2057_);
v___x_2060_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_2059_);
v___x_2061_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2059_);
lean_ctor_set(v___x_2061_, 1, v___x_2060_);
lean_ctor_set(v___x_2061_, 2, v___x_2056_);
lean_ctor_set(v___x_2061_, 3, v___x_2056_);
v___y_2053_ = v___x_2061_;
goto v___jp_2052_;
}
else
{
lean_object* v___x_2062_; 
lean_dec_ref(v___x_2050_);
v___x_2062_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0));
v___y_2053_ = v___x_2062_;
goto v___jp_2052_;
}
v___jp_2052_:
{
uint8_t v___x_2054_; uint8_t v___x_2055_; 
v___x_2054_ = 0;
v___x_2055_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_2051_, v___y_2053_, v___x_2054_);
return v___x_2055_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___boxed(lean_object* v___x_2063_, lean_object* v_s_2064_){
_start:
{
uint8_t v_res_2065_; lean_object* v_r_2066_; 
v_res_2065_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(v___x_2063_, v_s_2064_);
lean_dec_ref(v_s_2064_);
v_r_2066_ = lean_box(v_res_2065_);
return v_r_2066_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0(uint8_t v_suppressElabErrors_2067_, lean_object* v_x_2068_){
_start:
{
if (lean_obj_tag(v_x_2068_) == 1)
{
lean_object* v_pre_2069_; 
v_pre_2069_ = lean_ctor_get(v_x_2068_, 0);
if (lean_obj_tag(v_pre_2069_) == 0)
{
lean_object* v_str_2070_; lean_object* v___x_2071_; uint8_t v___x_2072_; 
v_str_2070_ = lean_ctor_get(v_x_2068_, 1);
v___x_2071_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__2));
v___x_2072_ = lean_string_dec_eq(v_str_2070_, v___x_2071_);
if (v___x_2072_ == 0)
{
return v___x_2072_;
}
else
{
return v_suppressElabErrors_2067_;
}
}
else
{
uint8_t v___x_2073_; 
v___x_2073_ = 0;
return v___x_2073_;
}
}
else
{
uint8_t v___x_2074_; 
v___x_2074_ = 0;
return v___x_2074_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0___boxed(lean_object* v_suppressElabErrors_2075_, lean_object* v_x_2076_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2077_; uint8_t v_res_2078_; lean_object* v_r_2079_; 
v_suppressElabErrors_boxed_2077_ = lean_unbox(v_suppressElabErrors_2075_);
v_res_2078_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0(v_suppressElabErrors_boxed_2077_, v_x_2076_);
lean_dec(v_x_2076_);
v_r_2079_ = lean_box(v_res_2078_);
return v_r_2079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(lean_object* v_ref_2080_, lean_object* v_msgData_2081_, uint8_t v_severity_2082_, uint8_t v_isSilent_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_){
_start:
{
uint8_t v___y_2088_; lean_object* v___y_2089_; uint8_t v___y_2090_; lean_object* v___y_2091_; lean_object* v___y_2092_; lean_object* v___y_2093_; lean_object* v___y_2094_; lean_object* v___y_2095_; uint8_t v___y_2133_; lean_object* v___y_2134_; uint8_t v___y_2135_; lean_object* v___y_2136_; uint8_t v___y_2153_; uint8_t v___y_2154_; lean_object* v___y_2155_; lean_object* v___y_2156_; uint8_t v___y_2160_; uint8_t v___y_2161_; uint8_t v___x_2169_; uint8_t v___y_2171_; uint8_t v___x_2181_; 
v___x_2169_ = 2;
v___x_2181_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2082_, v___x_2169_);
if (v___x_2181_ == 0)
{
v___y_2171_ = v___x_2181_;
goto v___jp_2170_;
}
else
{
uint8_t v___x_2182_; 
lean_inc_ref(v_msgData_2081_);
v___x_2182_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2081_);
if (v___x_2182_ == 0)
{
v___y_2171_ = v___x_2182_;
goto v___jp_2170_;
}
else
{
lean_object* v___x_2183_; uint8_t v_tag_2184_; 
lean_dec_ref(v_msgData_2081_);
v___x_2183_ = lean_box(0);
v_tag_2184_ = 0;
struct lean_results_1 _res = {v___x_2183_, v_tag_2184_};
return _res;
}
}
v___jp_2087_:
{
lean_object* v___y_2096_; uint8_t v___y_2097_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_2095_);
v___y_2096_ = _res.v0;
v___y_2097_ = _res.v1;
}
if (v___y_2097_ == 0)
{
lean_object* v_currNamespace_2098_; lean_object* v___y_2099_; uint8_t v___y_2100_; 
v_currNamespace_2098_ = lean_ctor_get(v___y_2096_, 2);
lean_inc(v_currNamespace_2098_);
lean_dec(v___y_2096_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_2095_);
v___y_2099_ = _res.v0;
v___y_2100_ = _res.v1;
}
if (v___y_2100_ == 0)
{
lean_object* v_openDecls_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v_env_2106_; lean_object* v_messages_2107_; lean_object* v_scopes_2108_; lean_object* v_usedQuotCtxts_2109_; lean_object* v_nextMacroScope_2110_; lean_object* v_maxRecDepth_2111_; lean_object* v_ngen_2112_; lean_object* v_auxDeclNGen_2113_; lean_object* v_infoState_2114_; lean_object* v_traceState_2115_; lean_object* v_snapshotTasks_2116_; lean_object* v_prevLinterStates_2117_; lean_object* v_codeQualityEntryTasks_2118_; lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2129_; 
v_openDecls_2101_ = lean_ctor_get(v___y_2099_, 3);
lean_inc(v_openDecls_2101_);
lean_dec(v___y_2099_);
v___x_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2102_, 0, v_currNamespace_2098_);
lean_ctor_set(v___x_2102_, 1, v_openDecls_2101_);
v___x_2103_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2103_, 0, v___x_2102_);
lean_ctor_set(v___x_2103_, 1, v___y_2091_);
lean_inc_ref(v___y_2093_);
lean_inc_ref(v___y_2089_);
v___x_2104_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2104_, 0, v___y_2089_);
lean_ctor_set(v___x_2104_, 1, v___y_2092_);
lean_ctor_set(v___x_2104_, 2, v___y_2094_);
lean_ctor_set(v___x_2104_, 3, v___y_2093_);
lean_ctor_set(v___x_2104_, 4, v___x_2103_);
lean_ctor_set_uint8(v___x_2104_, sizeof(void*)*5, v___y_2090_);
lean_ctor_set_uint8(v___x_2104_, sizeof(void*)*5 + 1, v___y_2088_);
lean_ctor_set_uint8(v___x_2104_, sizeof(void*)*5 + 2, v_isSilent_2083_);
v___x_2105_ = lean_st_ref_take(v___y_2095_);
v_env_2106_ = lean_ctor_get(v___x_2105_, 0);
v_messages_2107_ = lean_ctor_get(v___x_2105_, 1);
v_scopes_2108_ = lean_ctor_get(v___x_2105_, 2);
v_usedQuotCtxts_2109_ = lean_ctor_get(v___x_2105_, 3);
v_nextMacroScope_2110_ = lean_ctor_get(v___x_2105_, 4);
v_maxRecDepth_2111_ = lean_ctor_get(v___x_2105_, 5);
v_ngen_2112_ = lean_ctor_get(v___x_2105_, 6);
v_auxDeclNGen_2113_ = lean_ctor_get(v___x_2105_, 7);
v_infoState_2114_ = lean_ctor_get(v___x_2105_, 8);
v_traceState_2115_ = lean_ctor_get(v___x_2105_, 9);
v_snapshotTasks_2116_ = lean_ctor_get(v___x_2105_, 10);
v_prevLinterStates_2117_ = lean_ctor_get(v___x_2105_, 11);
v_codeQualityEntryTasks_2118_ = lean_ctor_get(v___x_2105_, 12);
v_isSharedCheck_2129_ = !lean_is_exclusive(v___x_2105_);
if (v_isSharedCheck_2129_ == 0)
{
v___x_2120_ = v___x_2105_;
v_isShared_2121_ = v_isSharedCheck_2129_;
goto v_resetjp_2119_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2118_);
lean_inc(v_prevLinterStates_2117_);
lean_inc(v_snapshotTasks_2116_);
lean_inc(v_traceState_2115_);
lean_inc(v_infoState_2114_);
lean_inc(v_auxDeclNGen_2113_);
lean_inc(v_ngen_2112_);
lean_inc(v_maxRecDepth_2111_);
lean_inc(v_nextMacroScope_2110_);
lean_inc(v_usedQuotCtxts_2109_);
lean_inc(v_scopes_2108_);
lean_inc(v_messages_2107_);
lean_inc(v_env_2106_);
lean_dec(v___x_2105_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2129_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2125_; 
v___x_2122_ = lean_box(0);
v___x_2123_ = l_Lean_MessageLog_add(v___x_2104_, v_messages_2107_);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 1, v___x_2123_);
v___x_2125_ = v___x_2120_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_env_2106_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v___x_2123_);
lean_ctor_set(v_reuseFailAlloc_2128_, 2, v_scopes_2108_);
lean_ctor_set(v_reuseFailAlloc_2128_, 3, v_usedQuotCtxts_2109_);
lean_ctor_set(v_reuseFailAlloc_2128_, 4, v_nextMacroScope_2110_);
lean_ctor_set(v_reuseFailAlloc_2128_, 5, v_maxRecDepth_2111_);
lean_ctor_set(v_reuseFailAlloc_2128_, 6, v_ngen_2112_);
lean_ctor_set(v_reuseFailAlloc_2128_, 7, v_auxDeclNGen_2113_);
lean_ctor_set(v_reuseFailAlloc_2128_, 8, v_infoState_2114_);
lean_ctor_set(v_reuseFailAlloc_2128_, 9, v_traceState_2115_);
lean_ctor_set(v_reuseFailAlloc_2128_, 10, v_snapshotTasks_2116_);
lean_ctor_set(v_reuseFailAlloc_2128_, 11, v_prevLinterStates_2117_);
lean_ctor_set(v_reuseFailAlloc_2128_, 12, v_codeQualityEntryTasks_2118_);
v___x_2125_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
lean_object* v___x_2126_; uint8_t v_tag_2127_; 
v___x_2126_ = lean_st_ref_put(v___y_2095_, v___x_2125_);
v_tag_2127_ = 0;
struct lean_results_1 _res = {v___x_2122_, v_tag_2127_};
return _res;
}
}
}
else
{
uint8_t v_tag_2130_; 
lean_dec(v_currNamespace_2098_);
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2092_);
lean_dec_ref(v___y_2091_);
v_tag_2130_ = 1;
struct lean_results_1 _res = {v___y_2099_, v_tag_2130_};
return _res;
}
}
else
{
uint8_t v_tag_2131_; 
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2092_);
lean_dec_ref(v___y_2091_);
v_tag_2131_ = 1;
struct lean_results_1 _res = {v___y_2096_, v_tag_2131_};
return _res;
}
}
v___jp_2132_:
{
lean_object* v_fileName_2137_; lean_object* v_fileMap_2138_; uint8_t v_suppressElabErrors_2139_; lean_object* v___x_2140_; lean_object* v___f_2141_; lean_object* v___x_2142_; lean_object* v___y_2143_; uint8_t v___y_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v_fileName_2137_ = lean_ctor_get(v___y_2084_, 0);
v_fileMap_2138_ = lean_ctor_get(v___y_2084_, 1);
v_suppressElabErrors_2139_ = lean_ctor_get_uint8(v___y_2084_, sizeof(void*)*10);
v___x_2140_ = lean_box(v_suppressElabErrors_2139_);
v___f_2141_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2141_, 0, v___x_2140_);
v___x_2142_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2081_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v___x_2142_, v___y_2085_);
v___y_2143_ = _res.v0;
v___y_2144_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_2138_, 2);
v___x_2145_ = l_Lean_FileMap_toPosition(v_fileMap_2138_, v___y_2134_);
lean_dec(v___y_2134_);
v___x_2146_ = l_Lean_FileMap_toPosition(v_fileMap_2138_, v___y_2136_);
lean_dec(v___y_2136_);
v___x_2147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2147_, 0, v___x_2146_);
v___x_2148_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
if (v_suppressElabErrors_2139_ == 0)
{
lean_dec_ref(v___f_2141_);
v___y_2088_ = v___y_2133_;
v___y_2089_ = v_fileName_2137_;
v___y_2090_ = v___y_2135_;
v___y_2091_ = v___y_2143_;
v___y_2092_ = v___x_2145_;
v___y_2093_ = v___x_2148_;
v___y_2094_ = v___x_2147_;
v___y_2095_ = v___y_2085_;
goto v___jp_2087_;
}
else
{
uint8_t v___x_2149_; 
lean_inc(v___y_2143_);
v___x_2149_ = l_Lean_MessageData_hasTag(v___f_2141_, v___y_2143_);
if (v___x_2149_ == 0)
{
lean_object* v___x_2150_; uint8_t v_tag_2151_; 
lean_dec_ref_known(v___x_2147_, 1);
lean_dec_ref(v___x_2145_);
lean_dec(v___y_2143_);
v___x_2150_ = lean_box(0);
v_tag_2151_ = 0;
struct lean_results_1 _res = {v___x_2150_, v_tag_2151_};
return _res;
}
else
{
v___y_2088_ = v___y_2133_;
v___y_2089_ = v_fileName_2137_;
v___y_2090_ = v___y_2135_;
v___y_2091_ = v___y_2143_;
v___y_2092_ = v___x_2145_;
v___y_2093_ = v___x_2148_;
v___y_2094_ = v___x_2147_;
v___y_2095_ = v___y_2085_;
goto v___jp_2087_;
}
}
}
v___jp_2152_:
{
lean_object* v___x_2157_; 
v___x_2157_ = l_Lean_Syntax_getTailPos_x3f(v___y_2155_, v___y_2154_);
lean_dec(v___y_2155_);
if (!lean_is_scalar(v___x_2157_))
{
lean_object* v_val_2158_; 
v_val_2158_ = lean_ctor_get(v___x_2157_, 0);
lean_inc(v_val_2158_);
lean_dec_ref_known(v___x_2157_, 1);
v___y_2133_ = v___y_2153_;
v___y_2134_ = v___y_2156_;
v___y_2135_ = v___y_2154_;
v___y_2136_ = v_val_2158_;
goto v___jp_2132_;
}
else
{
lean_inc(v___y_2156_);
v___y_2133_ = v___y_2153_;
v___y_2134_ = v___y_2156_;
v___y_2135_ = v___y_2154_;
v___y_2136_ = v___y_2156_;
goto v___jp_2132_;
}
}
v___jp_2159_:
{
lean_object* v___y_2162_; uint8_t v___y_2163_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2084_);
v___y_2162_ = _res.v0;
v___y_2163_ = _res.v1;
}
if (v___y_2163_ == 0)
{
lean_object* v_ref_2164_; lean_object* v___x_2165_; 
v_ref_2164_ = l_Lean_replaceRef(v_ref_2080_, v___y_2162_);
lean_dec(v___y_2162_);
v___x_2165_ = l_Lean_Syntax_getPos_x3f(v_ref_2164_, v___y_2160_);
if (!lean_is_scalar(v___x_2165_))
{
lean_object* v_val_2167_; 
v_val_2167_ = lean_ctor_get(v___x_2165_, 0);
lean_inc(v_val_2167_);
lean_dec_ref_known(v___x_2165_, 1);
v___y_2153_ = v___y_2161_;
v___y_2154_ = v___y_2160_;
v___y_2155_ = v_ref_2164_;
v___y_2156_ = v_val_2167_;
goto v___jp_2152_;
}
else
{
lean_object* v___x_2166_; 
v___x_2166_ = lean_unsigned_to_nat(0u);
v___y_2153_ = v___y_2161_;
v___y_2154_ = v___y_2160_;
v___y_2155_ = v_ref_2164_;
v___y_2156_ = v___x_2166_;
goto v___jp_2152_;
}
}
else
{
uint8_t v_tag_2168_; 
lean_dec_ref(v_msgData_2081_);
v_tag_2168_ = 1;
struct lean_results_1 _res = {v___y_2162_, v_tag_2168_};
return _res;
}
}
v___jp_2170_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v_scopes_2174_; lean_object* v___x_2175_; lean_object* v_opts_2176_; uint8_t v___x_2177_; uint8_t v___x_2178_; 
v___x_2172_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2173_ = lean_st_ref_get(v___y_2085_);
v_scopes_2174_ = lean_ctor_get(v___x_2173_, 2);
lean_inc(v_scopes_2174_);
lean_dec(v___x_2173_);
v___x_2175_ = l_List_head_x21___redArg(v___x_2172_, v_scopes_2174_);
lean_dec(v_scopes_2174_);
v_opts_2176_ = lean_ctor_get(v___x_2175_, 1);
lean_inc_ref(v_opts_2176_);
lean_dec(v___x_2175_);
v___x_2177_ = 1;
v___x_2178_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2082_, v___x_2177_);
if (v___x_2178_ == 0)
{
lean_dec_ref(v_opts_2176_);
v___y_2160_ = v___y_2171_;
v___y_2161_ = v_severity_2082_;
goto v___jp_2159_;
}
else
{
lean_object* v___x_2179_; uint8_t v___x_2180_; 
v___x_2179_ = l_Lean_warningAsError;
v___x_2180_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_2176_, v___x_2179_);
lean_dec_ref(v_opts_2176_);
if (v___x_2180_ == 0)
{
v___y_2160_ = v___y_2171_;
v___y_2161_ = v_severity_2082_;
goto v___jp_2159_;
}
else
{
v___y_2160_ = v___y_2171_;
v___y_2161_ = v___x_2169_;
goto v___jp_2159_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___boxed(lean_object* v_ref_2185_, lean_object* v_msgData_2186_, lean_object* v_severity_2187_, lean_object* v_isSilent_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
uint8_t v_severity_boxed_2192_; uint8_t v_isSilent_boxed_2193_; lean_object* v_res_2194_; 
v_severity_boxed_2192_ = lean_unbox(v_severity_2187_);
v_isSilent_boxed_2193_ = lean_unbox(v_isSilent_2188_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v_ref_2185_, v_msgData_2186_, v_severity_boxed_2192_, v_isSilent_boxed_2193_, v___y_2189_, v___y_2190_);
v_res_2194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2194_, 0, _res.v0);
}
lean_dec(v___y_2190_);
lean_dec_ref(v___y_2189_);
lean_dec(v_ref_2185_);
return v_res_2194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(lean_object* v_ref_2195_, lean_object* v_msgData_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
uint8_t v___x_2200_; uint8_t v___x_2201_; 
v___x_2200_ = 2;
v___x_2201_ = 0;
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v_ref_2195_, v_msgData_2196_, v___x_2200_, v___x_2201_, v___y_2197_, v___y_2198_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2___boxed(lean_object* v_ref_2204_, lean_object* v_msgData_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_){
_start:
{
lean_object* v_res_2209_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(v_ref_2204_, v_msgData_2205_, v___y_2206_, v___y_2207_);
v_res_2209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2209_, 0, _res.v0);
}
lean_dec(v___y_2207_);
lean_dec_ref(v___y_2206_);
lean_dec(v_ref_2204_);
return v_res_2209_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(lean_object* v___x_2210_, lean_object* v___x_2211_, lean_object* v___x_2212_, lean_object* v_a_2213_, lean_object* v_b_2214_){
_start:
{
lean_object* v_it_2216_; lean_object* v_startInclusive_2217_; lean_object* v_endExclusive_2218_; 
if (!lean_is_scalar(v_a_2213_))
{
lean_object* v_currPos_2223_; lean_object* v_searcher_2224_; lean_object* v___x_2226_; uint8_t v_isShared_2227_; uint8_t v_isSharedCheck_2253_; 
v_currPos_2223_ = lean_ctor_get(v_a_2213_, 0);
v_searcher_2224_ = lean_ctor_get(v_a_2213_, 1);
v_isSharedCheck_2253_ = !lean_is_exclusive(v_a_2213_);
if (v_isSharedCheck_2253_ == 0)
{
v___x_2226_ = v_a_2213_;
v_isShared_2227_ = v_isSharedCheck_2253_;
goto v_resetjp_2225_;
}
else
{
lean_inc(v_searcher_2224_);
lean_inc(v_currPos_2223_);
lean_dec(v_a_2213_);
v___x_2226_ = lean_box(0);
v_isShared_2227_ = v_isSharedCheck_2253_;
goto v_resetjp_2225_;
}
v_resetjp_2225_:
{
lean_object* v_str_2228_; lean_object* v_startInclusive_2229_; lean_object* v_endExclusive_2230_; lean_object* v___x_2231_; uint8_t v_decide_2232_; 
v_str_2228_ = lean_ctor_get(v___x_2211_, 0);
v_startInclusive_2229_ = lean_ctor_get(v___x_2211_, 1);
v_endExclusive_2230_ = lean_ctor_get(v___x_2211_, 2);
v___x_2231_ = lean_nat_sub(v_endExclusive_2230_, v_startInclusive_2229_);
v_decide_2232_ = lean_nat_dec_eq(v_searcher_2224_, v___x_2231_);
lean_dec(v___x_2231_);
if (v_decide_2232_ == 0)
{
uint32_t v___x_2233_; lean_object* v___x_2234_; uint32_t v___x_2235_; uint8_t v___x_2236_; 
v___x_2233_ = 10;
v___x_2234_ = lean_nat_add(v_startInclusive_2229_, v_searcher_2224_);
v___x_2235_ = lean_string_utf8_get_fast(v_str_2228_, v___x_2234_);
v___x_2236_ = lean_uint32_dec_eq(v___x_2235_, v___x_2233_);
if (v___x_2236_ == 0)
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2240_; 
lean_dec(v_searcher_2224_);
v___x_2237_ = lean_string_utf8_next_fast(v_str_2228_, v___x_2234_);
lean_dec(v___x_2234_);
v___x_2238_ = lean_nat_sub(v___x_2237_, v_startInclusive_2229_);
if (v_isShared_2227_ == 0)
{
lean_ctor_set(v___x_2226_, 1, v___x_2238_);
v___x_2240_ = v___x_2226_;
goto v_reusejp_2239_;
}
else
{
lean_object* v_reuseFailAlloc_2242_; 
v_reuseFailAlloc_2242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2242_, 0, v_currPos_2223_);
lean_ctor_set(v_reuseFailAlloc_2242_, 1, v___x_2238_);
v___x_2240_ = v_reuseFailAlloc_2242_;
goto v_reusejp_2239_;
}
v_reusejp_2239_:
{
v_a_2213_ = v___x_2240_;
goto _start;
}
}
else
{
lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v_slice_2246_; lean_object* v_nextIt_2248_; 
v___x_2243_ = lean_string_utf8_next_fast(v_str_2228_, v___x_2234_);
v___x_2244_ = lean_nat_sub(v___x_2243_, v___x_2234_);
lean_dec(v___x_2234_);
v___x_2245_ = lean_nat_add(v_searcher_2224_, v___x_2244_);
lean_dec(v___x_2244_);
v_slice_2246_ = l_String_Slice_subslice_x21(v___x_2211_, v_currPos_2223_, v_searcher_2224_);
lean_inc(v___x_2245_);
if (v_isShared_2227_ == 0)
{
lean_ctor_set(v___x_2226_, 1, v___x_2245_);
lean_ctor_set(v___x_2226_, 0, v___x_2245_);
v_nextIt_2248_ = v___x_2226_;
goto v_reusejp_2247_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v___x_2245_);
lean_ctor_set(v_reuseFailAlloc_2251_, 1, v___x_2245_);
v_nextIt_2248_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2247_;
}
v_reusejp_2247_:
{
lean_object* v_startInclusive_2249_; lean_object* v_endExclusive_2250_; 
v_startInclusive_2249_ = lean_ctor_get(v_slice_2246_, 0);
lean_inc(v_startInclusive_2249_);
v_endExclusive_2250_ = lean_ctor_get(v_slice_2246_, 1);
lean_inc(v_endExclusive_2250_);
lean_dec_ref(v_slice_2246_);
v_it_2216_ = v_nextIt_2248_;
v_startInclusive_2217_ = v_startInclusive_2249_;
v_endExclusive_2218_ = v_endExclusive_2250_;
goto v___jp_2215_;
}
}
}
else
{
lean_object* v___x_2252_; 
lean_del_object(v___x_2226_);
lean_dec(v_searcher_2224_);
v___x_2252_ = lean_box(1);
lean_inc(v___x_2212_);
v_it_2216_ = v___x_2252_;
v_startInclusive_2217_ = v_currPos_2223_;
v_endExclusive_2218_ = v___x_2212_;
goto v___jp_2215_;
}
}
}
else
{
lean_dec(v___x_2212_);
lean_dec_ref(v___x_2210_);
return v_b_2214_;
}
v___jp_2215_:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
lean_inc_ref(v___x_2210_);
v___x_2219_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2210_);
lean_ctor_set(v___x_2219_, 1, v_startInclusive_2217_);
lean_ctor_set(v___x_2219_, 2, v_endExclusive_2218_);
v___x_2220_ = l_String_Slice_toString(v___x_2219_);
lean_dec_ref_known(v___x_2219_, 3);
v___x_2221_ = lean_array_push(v_b_2214_, v___x_2220_);
v_a_2213_ = v_it_2216_;
v_b_2214_ = v___x_2221_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg___boxed(lean_object* v___x_2254_, lean_object* v___x_2255_, lean_object* v___x_2256_, lean_object* v_a_2257_, lean_object* v_b_2258_){
_start:
{
lean_object* v_res_2259_; 
v_res_2259_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2254_, v___x_2255_, v___x_2256_, v_a_2257_, v_b_2258_);
lean_dec_ref(v___x_2255_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(lean_object* v___x_2260_, lean_object* v___x_2261_, lean_object* v___x_2262_, lean_object* v_a_2263_, lean_object* v_b_2264_){
_start:
{
lean_object* v_it_2266_; lean_object* v_startInclusive_2267_; lean_object* v_endExclusive_2268_; 
if (!lean_is_scalar(v_a_2263_))
{
lean_object* v_currPos_2273_; lean_object* v_searcher_2274_; lean_object* v___x_2276_; uint8_t v_isShared_2277_; uint8_t v_isSharedCheck_2303_; 
v_currPos_2273_ = lean_ctor_get(v_a_2263_, 0);
v_searcher_2274_ = lean_ctor_get(v_a_2263_, 1);
v_isSharedCheck_2303_ = !lean_is_exclusive(v_a_2263_);
if (v_isSharedCheck_2303_ == 0)
{
v___x_2276_ = v_a_2263_;
v_isShared_2277_ = v_isSharedCheck_2303_;
goto v_resetjp_2275_;
}
else
{
lean_inc(v_searcher_2274_);
lean_inc(v_currPos_2273_);
lean_dec(v_a_2263_);
v___x_2276_ = lean_box(0);
v_isShared_2277_ = v_isSharedCheck_2303_;
goto v_resetjp_2275_;
}
v_resetjp_2275_:
{
lean_object* v_str_2278_; lean_object* v_startInclusive_2279_; lean_object* v_endExclusive_2280_; lean_object* v___x_2281_; uint8_t v_decide_2282_; 
v_str_2278_ = lean_ctor_get(v___x_2261_, 0);
v_startInclusive_2279_ = lean_ctor_get(v___x_2261_, 1);
v_endExclusive_2280_ = lean_ctor_get(v___x_2261_, 2);
v___x_2281_ = lean_nat_sub(v_endExclusive_2280_, v_startInclusive_2279_);
v_decide_2282_ = lean_nat_dec_eq(v_searcher_2274_, v___x_2281_);
lean_dec(v___x_2281_);
if (v_decide_2282_ == 0)
{
lean_object* v___x_2283_; uint32_t v___x_2284_; uint32_t v___x_2285_; uint8_t v___x_2286_; 
v___x_2283_ = lean_nat_add(v_startInclusive_2279_, v_searcher_2274_);
v___x_2284_ = lean_string_utf8_get_fast(v_str_2278_, v___x_2283_);
v___x_2285_ = 10;
v___x_2286_ = lean_uint32_dec_eq(v___x_2284_, v___x_2285_);
if (v___x_2286_ == 0)
{
lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2290_; 
lean_dec(v_searcher_2274_);
v___x_2287_ = lean_string_utf8_next_fast(v_str_2278_, v___x_2283_);
lean_dec(v___x_2283_);
v___x_2288_ = lean_nat_sub(v___x_2287_, v_startInclusive_2279_);
if (v_isShared_2277_ == 0)
{
lean_ctor_set(v___x_2276_, 1, v___x_2288_);
v___x_2290_ = v___x_2276_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v_currPos_2273_);
lean_ctor_set(v_reuseFailAlloc_2292_, 1, v___x_2288_);
v___x_2290_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
lean_object* v___x_2291_; 
v___x_2291_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2260_, v___x_2261_, v___x_2262_, v___x_2290_, v_b_2264_);
return v___x_2291_;
}
}
else
{
lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v_slice_2296_; lean_object* v_nextIt_2298_; 
v___x_2293_ = lean_string_utf8_next_fast(v_str_2278_, v___x_2283_);
v___x_2294_ = lean_nat_sub(v___x_2293_, v___x_2283_);
lean_dec(v___x_2283_);
v___x_2295_ = lean_nat_add(v_searcher_2274_, v___x_2294_);
lean_dec(v___x_2294_);
v_slice_2296_ = l_String_Slice_subslice_x21(v___x_2261_, v_currPos_2273_, v_searcher_2274_);
lean_inc(v___x_2295_);
if (v_isShared_2277_ == 0)
{
lean_ctor_set(v___x_2276_, 1, v___x_2295_);
lean_ctor_set(v___x_2276_, 0, v___x_2295_);
v_nextIt_2298_ = v___x_2276_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v___x_2295_);
lean_ctor_set(v_reuseFailAlloc_2301_, 1, v___x_2295_);
v_nextIt_2298_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
lean_object* v_startInclusive_2299_; lean_object* v_endExclusive_2300_; 
v_startInclusive_2299_ = lean_ctor_get(v_slice_2296_, 0);
lean_inc(v_startInclusive_2299_);
v_endExclusive_2300_ = lean_ctor_get(v_slice_2296_, 1);
lean_inc(v_endExclusive_2300_);
lean_dec_ref(v_slice_2296_);
v_it_2266_ = v_nextIt_2298_;
v_startInclusive_2267_ = v_startInclusive_2299_;
v_endExclusive_2268_ = v_endExclusive_2300_;
goto v___jp_2265_;
}
}
}
else
{
lean_object* v___x_2302_; 
lean_del_object(v___x_2276_);
lean_dec(v_searcher_2274_);
v___x_2302_ = lean_box(1);
lean_inc(v___x_2262_);
v_it_2266_ = v___x_2302_;
v_startInclusive_2267_ = v_currPos_2273_;
v_endExclusive_2268_ = v___x_2262_;
goto v___jp_2265_;
}
}
}
else
{
lean_dec(v___x_2262_);
lean_dec_ref(v___x_2260_);
return v_b_2264_;
}
v___jp_2265_:
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
lean_inc_ref(v___x_2260_);
v___x_2269_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2260_);
lean_ctor_set(v___x_2269_, 1, v_startInclusive_2267_);
lean_ctor_set(v___x_2269_, 2, v_endExclusive_2268_);
v___x_2270_ = l_String_Slice_toString(v___x_2269_);
lean_dec_ref_known(v___x_2269_, 3);
v___x_2271_ = lean_array_push(v_b_2264_, v___x_2270_);
v___x_2272_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2260_, v___x_2261_, v___x_2262_, v_it_2266_, v___x_2271_);
return v___x_2272_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg___boxed(lean_object* v___x_2304_, lean_object* v___x_2305_, lean_object* v___x_2306_, lean_object* v_a_2307_, lean_object* v_b_2308_){
_start:
{
lean_object* v_res_2309_; 
v_res_2309_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___x_2304_, v___x_2305_, v___x_2306_, v_a_2307_, v_b_2308_);
lean_dec_ref(v___x_2305_);
return v_res_2309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(lean_object* v_t_2310_, lean_object* v___y_2311_){
_start:
{
lean_object* v___x_2313_; lean_object* v_infoState_2314_; uint8_t v_enabled_2315_; 
v___x_2313_ = lean_st_ref_get(v___y_2311_);
v_infoState_2314_ = lean_ctor_get(v___x_2313_, 8);
lean_inc_ref(v_infoState_2314_);
lean_dec(v___x_2313_);
v_enabled_2315_ = lean_ctor_get_uint8(v_infoState_2314_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2314_);
if (v_enabled_2315_ == 0)
{
lean_object* v___x_2316_; uint8_t v_tag_2317_; 
lean_dec_ref(v_t_2310_);
v___x_2316_ = lean_box(0);
v_tag_2317_ = 0;
struct lean_results_1 _res = {v___x_2316_, v_tag_2317_};
return _res;
}
else
{
lean_object* v___x_2318_; lean_object* v_infoState_2319_; lean_object* v_env_2320_; lean_object* v_messages_2321_; lean_object* v_scopes_2322_; lean_object* v_usedQuotCtxts_2323_; lean_object* v_nextMacroScope_2324_; lean_object* v_maxRecDepth_2325_; lean_object* v_ngen_2326_; lean_object* v_auxDeclNGen_2327_; lean_object* v_traceState_2328_; lean_object* v_snapshotTasks_2329_; lean_object* v_prevLinterStates_2330_; lean_object* v_codeQualityEntryTasks_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2353_; 
v___x_2318_ = lean_st_ref_take(v___y_2311_);
v_infoState_2319_ = lean_ctor_get(v___x_2318_, 8);
v_env_2320_ = lean_ctor_get(v___x_2318_, 0);
v_messages_2321_ = lean_ctor_get(v___x_2318_, 1);
v_scopes_2322_ = lean_ctor_get(v___x_2318_, 2);
v_usedQuotCtxts_2323_ = lean_ctor_get(v___x_2318_, 3);
v_nextMacroScope_2324_ = lean_ctor_get(v___x_2318_, 4);
v_maxRecDepth_2325_ = lean_ctor_get(v___x_2318_, 5);
v_ngen_2326_ = lean_ctor_get(v___x_2318_, 6);
v_auxDeclNGen_2327_ = lean_ctor_get(v___x_2318_, 7);
v_traceState_2328_ = lean_ctor_get(v___x_2318_, 9);
v_snapshotTasks_2329_ = lean_ctor_get(v___x_2318_, 10);
v_prevLinterStates_2330_ = lean_ctor_get(v___x_2318_, 11);
v_codeQualityEntryTasks_2331_ = lean_ctor_get(v___x_2318_, 12);
v_isSharedCheck_2353_ = !lean_is_exclusive(v___x_2318_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2333_ = v___x_2318_;
v_isShared_2334_ = v_isSharedCheck_2353_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2331_);
lean_inc(v_prevLinterStates_2330_);
lean_inc(v_snapshotTasks_2329_);
lean_inc(v_traceState_2328_);
lean_inc(v_infoState_2319_);
lean_inc(v_auxDeclNGen_2327_);
lean_inc(v_ngen_2326_);
lean_inc(v_maxRecDepth_2325_);
lean_inc(v_nextMacroScope_2324_);
lean_inc(v_usedQuotCtxts_2323_);
lean_inc(v_scopes_2322_);
lean_inc(v_messages_2321_);
lean_inc(v_env_2320_);
lean_dec(v___x_2318_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2353_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
uint8_t v_enabled_2335_; lean_object* v_assignment_2336_; lean_object* v_lazyAssignment_2337_; lean_object* v_trees_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2352_; 
v_enabled_2335_ = lean_ctor_get_uint8(v_infoState_2319_, sizeof(void*)*3);
v_assignment_2336_ = lean_ctor_get(v_infoState_2319_, 0);
v_lazyAssignment_2337_ = lean_ctor_get(v_infoState_2319_, 1);
v_trees_2338_ = lean_ctor_get(v_infoState_2319_, 2);
v_isSharedCheck_2352_ = !lean_is_exclusive(v_infoState_2319_);
if (v_isSharedCheck_2352_ == 0)
{
v___x_2340_ = v_infoState_2319_;
v_isShared_2341_ = v_isSharedCheck_2352_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_trees_2338_);
lean_inc(v_lazyAssignment_2337_);
lean_inc(v_assignment_2336_);
lean_dec(v_infoState_2319_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2352_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2345_; 
v___x_2342_ = lean_box(0);
v___x_2343_ = l_Lean_PersistentArray_push___redArg(v_trees_2338_, v_t_2310_);
if (v_isShared_2341_ == 0)
{
lean_ctor_set(v___x_2340_, 2, v___x_2343_);
v___x_2345_ = v___x_2340_;
goto v_reusejp_2344_;
}
else
{
lean_object* v_reuseFailAlloc_2351_; 
v_reuseFailAlloc_2351_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2351_, 0, v_assignment_2336_);
lean_ctor_set(v_reuseFailAlloc_2351_, 1, v_lazyAssignment_2337_);
lean_ctor_set(v_reuseFailAlloc_2351_, 2, v___x_2343_);
lean_ctor_set_uint8(v_reuseFailAlloc_2351_, sizeof(void*)*3, v_enabled_2335_);
v___x_2345_ = v_reuseFailAlloc_2351_;
goto v_reusejp_2344_;
}
v_reusejp_2344_:
{
lean_object* v___x_2347_; 
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 8, v___x_2345_);
v___x_2347_ = v___x_2333_;
goto v_reusejp_2346_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_env_2320_);
lean_ctor_set(v_reuseFailAlloc_2350_, 1, v_messages_2321_);
lean_ctor_set(v_reuseFailAlloc_2350_, 2, v_scopes_2322_);
lean_ctor_set(v_reuseFailAlloc_2350_, 3, v_usedQuotCtxts_2323_);
lean_ctor_set(v_reuseFailAlloc_2350_, 4, v_nextMacroScope_2324_);
lean_ctor_set(v_reuseFailAlloc_2350_, 5, v_maxRecDepth_2325_);
lean_ctor_set(v_reuseFailAlloc_2350_, 6, v_ngen_2326_);
lean_ctor_set(v_reuseFailAlloc_2350_, 7, v_auxDeclNGen_2327_);
lean_ctor_set(v_reuseFailAlloc_2350_, 8, v___x_2345_);
lean_ctor_set(v_reuseFailAlloc_2350_, 9, v_traceState_2328_);
lean_ctor_set(v_reuseFailAlloc_2350_, 10, v_snapshotTasks_2329_);
lean_ctor_set(v_reuseFailAlloc_2350_, 11, v_prevLinterStates_2330_);
lean_ctor_set(v_reuseFailAlloc_2350_, 12, v_codeQualityEntryTasks_2331_);
v___x_2347_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2346_;
}
v_reusejp_2346_:
{
lean_object* v___x_2348_; uint8_t v_tag_2349_; 
v___x_2348_ = lean_st_ref_put(v___y_2311_, v___x_2347_);
v_tag_2349_ = 0;
struct lean_results_1 _res = {v___x_2342_, v_tag_2349_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg___boxed(lean_object* v_t_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
lean_object* v_res_2357_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v_t_2354_, v___y_2355_);
v_res_2357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2357_, 0, _res.v0);
}
lean_dec(v___y_2355_);
return v_res_2357_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; 
v___x_2358_ = lean_unsigned_to_nat(32u);
v___x_2359_ = lean_mk_empty_array_with_capacity(v___x_2358_);
v___x_2360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2360_, 0, v___x_2359_);
return v___x_2360_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1(void){
_start:
{
size_t v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2361_ = ((size_t)5ULL);
v___x_2362_ = lean_unsigned_to_nat(0u);
v___x_2363_ = lean_unsigned_to_nat(32u);
v___x_2364_ = lean_mk_empty_array_with_capacity(v___x_2363_);
v___x_2365_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0);
v___x_2366_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
lean_ctor_set(v___x_2366_, 1, v___x_2364_);
lean_ctor_set(v___x_2366_, 2, v___x_2362_);
lean_ctor_set(v___x_2366_, 3, v___x_2362_);
lean_ctor_set_usize(v___x_2366_, 4, v___x_2361_);
return v___x_2366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(lean_object* v_t_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_){
_start:
{
lean_object* v___x_2371_; lean_object* v_infoState_2372_; uint8_t v_enabled_2373_; 
v___x_2371_ = lean_st_ref_get(v___y_2369_);
v_infoState_2372_ = lean_ctor_get(v___x_2371_, 8);
lean_inc_ref(v_infoState_2372_);
lean_dec(v___x_2371_);
v_enabled_2373_ = lean_ctor_get_uint8(v_infoState_2372_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2372_);
if (v_enabled_2373_ == 0)
{
lean_object* v___x_2374_; uint8_t v_tag_2375_; 
lean_dec_ref(v_t_2367_);
v___x_2374_ = lean_box(0);
v_tag_2375_ = 0;
struct lean_results_1 _res = {v___x_2374_, v_tag_2375_};
return _res;
}
else
{
lean_object* v___x_2376_; lean_object* v___x_2377_; 
v___x_2376_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1);
v___x_2377_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2377_, 0, v_t_2367_);
lean_ctor_set(v___x_2377_, 1, v___x_2376_);
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v___x_2377_, v___y_2369_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___boxed(lean_object* v_t_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_){
_start:
{
lean_object* v_res_2384_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(v_t_2380_, v___y_2381_, v___y_2382_);
v_res_2384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2384_, 0, _res.v0);
}
lean_dec(v___y_2382_);
lean_dec_ref(v___y_2381_);
return v_res_2384_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(lean_object* v___x_2385_, lean_object* v_edited_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_){
_start:
{
lean_object* v_fst_2389_; lean_object* v_snd_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2414_; 
v_fst_2389_ = lean_ctor_get(v_a_2388_, 0);
v_snd_2390_ = lean_ctor_get(v_a_2388_, 1);
v_isSharedCheck_2414_ = !lean_is_exclusive(v_a_2388_);
if (v_isSharedCheck_2414_ == 0)
{
v___x_2392_ = v_a_2388_;
v_isShared_2393_ = v_isSharedCheck_2414_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_snd_2390_);
lean_inc(v_fst_2389_);
lean_dec(v_a_2388_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2414_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
uint8_t v___x_2394_; 
v___x_2394_ = lean_nat_dec_lt(v_snd_2390_, v___x_2385_);
if (v___x_2394_ == 0)
{
lean_object* v___x_2396_; 
if (v_isShared_2393_ == 0)
{
v___x_2396_ = v___x_2392_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v_fst_2389_);
lean_ctor_set(v_reuseFailAlloc_2397_, 1, v_snd_2390_);
v___x_2396_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
return v___x_2396_;
}
}
else
{
lean_object* v___x_2398_; lean_object* v___x_2399_; uint8_t v___x_2400_; 
v___x_2398_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_2399_ = lean_array_get_borrowed(v___x_2398_, v_edited_2386_, v_snd_2390_);
v___x_2400_ = lean_string_dec_eq(v___x_2399_, v_a_2387_);
if (v___x_2400_ == 0)
{
uint8_t v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2404_; 
v___x_2401_ = 0;
v___x_2402_ = lean_box(v___x_2401_);
lean_inc(v___x_2399_);
if (v_isShared_2393_ == 0)
{
lean_ctor_set(v___x_2392_, 1, v___x_2399_);
lean_ctor_set(v___x_2392_, 0, v___x_2402_);
v___x_2404_ = v___x_2392_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2410_; 
v_reuseFailAlloc_2410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2410_, 0, v___x_2402_);
lean_ctor_set(v_reuseFailAlloc_2410_, 1, v___x_2399_);
v___x_2404_ = v_reuseFailAlloc_2410_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; 
v___x_2405_ = lean_array_push(v_fst_2389_, v___x_2404_);
v___x_2406_ = lean_unsigned_to_nat(1u);
v___x_2407_ = lean_nat_add(v_snd_2390_, v___x_2406_);
lean_dec(v_snd_2390_);
v___x_2408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2405_);
lean_ctor_set(v___x_2408_, 1, v___x_2407_);
v_a_2388_ = v___x_2408_;
goto _start;
}
}
else
{
lean_object* v___x_2412_; 
if (v_isShared_2393_ == 0)
{
v___x_2412_ = v___x_2392_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v_fst_2389_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v_snd_2390_);
v___x_2412_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
return v___x_2412_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg___boxed(lean_object* v___x_2415_, lean_object* v_edited_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2415_, v_edited_2416_, v_a_2417_, v_a_2418_);
lean_dec_ref(v_a_2417_);
lean_dec_ref(v_edited_2416_);
lean_dec(v___x_2415_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(lean_object* v___x_2420_, lean_object* v_original_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_){
_start:
{
lean_object* v_fst_2424_; lean_object* v_snd_2425_; lean_object* v___x_2427_; uint8_t v_isShared_2428_; uint8_t v_isSharedCheck_2449_; 
v_fst_2424_ = lean_ctor_get(v_a_2423_, 0);
v_snd_2425_ = lean_ctor_get(v_a_2423_, 1);
v_isSharedCheck_2449_ = !lean_is_exclusive(v_a_2423_);
if (v_isSharedCheck_2449_ == 0)
{
v___x_2427_ = v_a_2423_;
v_isShared_2428_ = v_isSharedCheck_2449_;
goto v_resetjp_2426_;
}
else
{
lean_inc(v_snd_2425_);
lean_inc(v_fst_2424_);
lean_dec(v_a_2423_);
v___x_2427_ = lean_box(0);
v_isShared_2428_ = v_isSharedCheck_2449_;
goto v_resetjp_2426_;
}
v_resetjp_2426_:
{
uint8_t v___x_2429_; 
v___x_2429_ = lean_nat_dec_lt(v_snd_2425_, v___x_2420_);
if (v___x_2429_ == 0)
{
lean_object* v___x_2431_; 
if (v_isShared_2428_ == 0)
{
v___x_2431_ = v___x_2427_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v_fst_2424_);
lean_ctor_set(v_reuseFailAlloc_2432_, 1, v_snd_2425_);
v___x_2431_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
return v___x_2431_;
}
}
else
{
lean_object* v___x_2433_; lean_object* v___x_2434_; uint8_t v___x_2435_; 
v___x_2433_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_2434_ = lean_array_get_borrowed(v___x_2433_, v_original_2421_, v_snd_2425_);
v___x_2435_ = lean_string_dec_eq(v___x_2434_, v_a_2422_);
if (v___x_2435_ == 0)
{
uint8_t v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2439_; 
v___x_2436_ = 1;
v___x_2437_ = lean_box(v___x_2436_);
lean_inc(v___x_2434_);
if (v_isShared_2428_ == 0)
{
lean_ctor_set(v___x_2427_, 1, v___x_2434_);
lean_ctor_set(v___x_2427_, 0, v___x_2437_);
v___x_2439_ = v___x_2427_;
goto v_reusejp_2438_;
}
else
{
lean_object* v_reuseFailAlloc_2445_; 
v_reuseFailAlloc_2445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2445_, 0, v___x_2437_);
lean_ctor_set(v_reuseFailAlloc_2445_, 1, v___x_2434_);
v___x_2439_ = v_reuseFailAlloc_2445_;
goto v_reusejp_2438_;
}
v_reusejp_2438_:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; 
v___x_2440_ = lean_array_push(v_fst_2424_, v___x_2439_);
v___x_2441_ = lean_unsigned_to_nat(1u);
v___x_2442_ = lean_nat_add(v_snd_2425_, v___x_2441_);
lean_dec(v_snd_2425_);
v___x_2443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2440_);
lean_ctor_set(v___x_2443_, 1, v___x_2442_);
v_a_2423_ = v___x_2443_;
goto _start;
}
}
else
{
lean_object* v___x_2447_; 
if (v_isShared_2428_ == 0)
{
v___x_2447_ = v___x_2427_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v_fst_2424_);
lean_ctor_set(v_reuseFailAlloc_2448_, 1, v_snd_2425_);
v___x_2447_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
return v___x_2447_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg___boxed(lean_object* v___x_2450_, lean_object* v_original_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_){
_start:
{
lean_object* v_res_2454_; 
v_res_2454_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2450_, v_original_2451_, v_a_2452_, v_a_2453_);
lean_dec_ref(v_a_2452_);
lean_dec_ref(v_original_2451_);
lean_dec(v___x_2450_);
return v_res_2454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(lean_object* v___x_2455_, lean_object* v_original_2456_, lean_object* v___x_2457_, lean_object* v_edited_2458_, lean_object* v_as_2459_, size_t v_sz_2460_, size_t v_i_2461_, lean_object* v_b_2462_){
_start:
{
uint8_t v___x_2463_; 
v___x_2463_ = lean_usize_dec_lt(v_i_2461_, v_sz_2460_);
if (v___x_2463_ == 0)
{
return v_b_2462_;
}
else
{
lean_object* v_snd_2464_; lean_object* v_fst_2465_; lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2512_; 
v_snd_2464_ = lean_ctor_get(v_b_2462_, 1);
v_fst_2465_ = lean_ctor_get(v_b_2462_, 0);
v_isSharedCheck_2512_ = !lean_is_exclusive(v_b_2462_);
if (v_isSharedCheck_2512_ == 0)
{
v___x_2467_ = v_b_2462_;
v_isShared_2468_ = v_isSharedCheck_2512_;
goto v_resetjp_2466_;
}
else
{
lean_inc(v_snd_2464_);
lean_inc(v_fst_2465_);
lean_dec(v_b_2462_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2512_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
lean_object* v_fst_2469_; lean_object* v_snd_2470_; lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2511_; 
v_fst_2469_ = lean_ctor_get(v_snd_2464_, 0);
v_snd_2470_ = lean_ctor_get(v_snd_2464_, 1);
v_isSharedCheck_2511_ = !lean_is_exclusive(v_snd_2464_);
if (v_isSharedCheck_2511_ == 0)
{
v___x_2472_ = v_snd_2464_;
v_isShared_2473_ = v_isSharedCheck_2511_;
goto v_resetjp_2471_;
}
else
{
lean_inc(v_snd_2470_);
lean_inc(v_fst_2469_);
lean_dec(v_snd_2464_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2511_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v_a_2474_; lean_object* v___x_2476_; 
v_a_2474_ = lean_array_uget_borrowed(v_as_2459_, v_i_2461_);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 1, v_fst_2469_);
lean_ctor_set(v___x_2472_, 0, v_fst_2465_);
v___x_2476_ = v___x_2472_;
goto v_reusejp_2475_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v_fst_2465_);
lean_ctor_set(v_reuseFailAlloc_2510_, 1, v_fst_2469_);
v___x_2476_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2475_;
}
v_reusejp_2475_:
{
lean_object* v___x_2477_; lean_object* v_fst_2478_; lean_object* v_snd_2479_; lean_object* v___x_2481_; uint8_t v_isShared_2482_; uint8_t v_isSharedCheck_2509_; 
v___x_2477_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2455_, v_original_2456_, v_a_2474_, v___x_2476_);
v_fst_2478_ = lean_ctor_get(v___x_2477_, 0);
v_snd_2479_ = lean_ctor_get(v___x_2477_, 1);
v_isSharedCheck_2509_ = !lean_is_exclusive(v___x_2477_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2481_ = v___x_2477_;
v_isShared_2482_ = v_isSharedCheck_2509_;
goto v_resetjp_2480_;
}
else
{
lean_inc(v_snd_2479_);
lean_inc(v_fst_2478_);
lean_dec(v___x_2477_);
v___x_2481_ = lean_box(0);
v_isShared_2482_ = v_isSharedCheck_2509_;
goto v_resetjp_2480_;
}
v_resetjp_2480_:
{
lean_object* v___x_2484_; 
if (v_isShared_2482_ == 0)
{
lean_ctor_set(v___x_2481_, 1, v_snd_2470_);
v___x_2484_ = v___x_2481_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v_fst_2478_);
lean_ctor_set(v_reuseFailAlloc_2508_, 1, v_snd_2470_);
v___x_2484_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
lean_object* v___x_2485_; lean_object* v_fst_2486_; lean_object* v_snd_2487_; lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2507_; 
v___x_2485_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2457_, v_edited_2458_, v_a_2474_, v___x_2484_);
v_fst_2486_ = lean_ctor_get(v___x_2485_, 0);
v_snd_2487_ = lean_ctor_get(v___x_2485_, 1);
v_isSharedCheck_2507_ = !lean_is_exclusive(v___x_2485_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2489_ = v___x_2485_;
v_isShared_2490_ = v_isSharedCheck_2507_;
goto v_resetjp_2488_;
}
else
{
lean_inc(v_snd_2487_);
lean_inc(v_fst_2486_);
lean_dec(v___x_2485_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2507_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
uint8_t v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2494_; 
v___x_2491_ = 2;
v___x_2492_ = lean_box(v___x_2491_);
lean_inc(v_a_2474_);
if (v_isShared_2490_ == 0)
{
lean_ctor_set(v___x_2489_, 1, v_a_2474_);
lean_ctor_set(v___x_2489_, 0, v___x_2492_);
v___x_2494_ = v___x_2489_;
goto v_reusejp_2493_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v___x_2492_);
lean_ctor_set(v_reuseFailAlloc_2506_, 1, v_a_2474_);
v___x_2494_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2493_;
}
v_reusejp_2493_:
{
lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2500_; 
v___x_2495_ = lean_array_push(v_fst_2486_, v___x_2494_);
v___x_2496_ = lean_unsigned_to_nat(1u);
v___x_2497_ = lean_nat_add(v_snd_2479_, v___x_2496_);
lean_dec(v_snd_2479_);
v___x_2498_ = lean_nat_add(v_snd_2487_, v___x_2496_);
lean_dec(v_snd_2487_);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 1, v___x_2498_);
lean_ctor_set(v___x_2467_, 0, v___x_2497_);
v___x_2500_ = v___x_2467_;
goto v_reusejp_2499_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2497_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v___x_2498_);
v___x_2500_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2499_;
}
v_reusejp_2499_:
{
lean_object* v___x_2501_; size_t v___x_2502_; size_t v___x_2503_; 
v___x_2501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2495_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
v___x_2502_ = ((size_t)1ULL);
v___x_2503_ = lean_usize_add(v_i_2461_, v___x_2502_);
v_i_2461_ = v___x_2503_;
v_b_2462_ = v___x_2501_;
goto _start;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24___boxed(lean_object* v___x_2513_, lean_object* v_original_2514_, lean_object* v___x_2515_, lean_object* v_edited_2516_, lean_object* v_as_2517_, lean_object* v_sz_2518_, lean_object* v_i_2519_, lean_object* v_b_2520_){
_start:
{
size_t v_sz_boxed_2521_; size_t v_i_boxed_2522_; lean_object* v_res_2523_; 
v_sz_boxed_2521_ = lean_unbox_usize(v_sz_2518_);
lean_dec(v_sz_2518_);
v_i_boxed_2522_ = lean_unbox_usize(v_i_2519_);
lean_dec(v_i_2519_);
v_res_2523_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(v___x_2513_, v_original_2514_, v___x_2515_, v_edited_2516_, v_as_2517_, v_sz_boxed_2521_, v_i_boxed_2522_, v_b_2520_);
lean_dec_ref(v_as_2517_);
lean_dec_ref(v_edited_2516_);
lean_dec(v___x_2515_);
lean_dec_ref(v_original_2514_);
lean_dec(v___x_2513_);
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(lean_object* v___x_2524_, lean_object* v_edited_2525_, lean_object* v___x_2526_, lean_object* v_original_2527_, lean_object* v_as_2528_, size_t v_sz_2529_, size_t v_i_2530_, lean_object* v_b_2531_){
_start:
{
uint8_t v___x_2532_; 
v___x_2532_ = lean_usize_dec_lt(v_i_2530_, v_sz_2529_);
if (v___x_2532_ == 0)
{
return v_b_2531_;
}
else
{
lean_object* v_snd_2533_; lean_object* v_fst_2534_; lean_object* v___x_2536_; uint8_t v_isShared_2537_; uint8_t v_isSharedCheck_2581_; 
v_snd_2533_ = lean_ctor_get(v_b_2531_, 1);
v_fst_2534_ = lean_ctor_get(v_b_2531_, 0);
v_isSharedCheck_2581_ = !lean_is_exclusive(v_b_2531_);
if (v_isSharedCheck_2581_ == 0)
{
v___x_2536_ = v_b_2531_;
v_isShared_2537_ = v_isSharedCheck_2581_;
goto v_resetjp_2535_;
}
else
{
lean_inc(v_snd_2533_);
lean_inc(v_fst_2534_);
lean_dec(v_b_2531_);
v___x_2536_ = lean_box(0);
v_isShared_2537_ = v_isSharedCheck_2581_;
goto v_resetjp_2535_;
}
v_resetjp_2535_:
{
lean_object* v_fst_2538_; lean_object* v_snd_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2580_; 
v_fst_2538_ = lean_ctor_get(v_snd_2533_, 0);
v_snd_2539_ = lean_ctor_get(v_snd_2533_, 1);
v_isSharedCheck_2580_ = !lean_is_exclusive(v_snd_2533_);
if (v_isSharedCheck_2580_ == 0)
{
v___x_2541_ = v_snd_2533_;
v_isShared_2542_ = v_isSharedCheck_2580_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_snd_2539_);
lean_inc(v_fst_2538_);
lean_dec(v_snd_2533_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2580_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v_a_2543_; lean_object* v___x_2545_; 
v_a_2543_ = lean_array_uget_borrowed(v_as_2528_, v_i_2530_);
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 1, v_fst_2538_);
lean_ctor_set(v___x_2541_, 0, v_fst_2534_);
v___x_2545_ = v___x_2541_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v_fst_2534_);
lean_ctor_set(v_reuseFailAlloc_2579_, 1, v_fst_2538_);
v___x_2545_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
lean_object* v___x_2546_; lean_object* v_fst_2547_; lean_object* v_snd_2548_; lean_object* v___x_2550_; uint8_t v_isShared_2551_; uint8_t v_isSharedCheck_2578_; 
v___x_2546_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2526_, v_original_2527_, v_a_2543_, v___x_2545_);
v_fst_2547_ = lean_ctor_get(v___x_2546_, 0);
v_snd_2548_ = lean_ctor_get(v___x_2546_, 1);
v_isSharedCheck_2578_ = !lean_is_exclusive(v___x_2546_);
if (v_isSharedCheck_2578_ == 0)
{
v___x_2550_ = v___x_2546_;
v_isShared_2551_ = v_isSharedCheck_2578_;
goto v_resetjp_2549_;
}
else
{
lean_inc(v_snd_2548_);
lean_inc(v_fst_2547_);
lean_dec(v___x_2546_);
v___x_2550_ = lean_box(0);
v_isShared_2551_ = v_isSharedCheck_2578_;
goto v_resetjp_2549_;
}
v_resetjp_2549_:
{
lean_object* v___x_2553_; 
if (v_isShared_2551_ == 0)
{
lean_ctor_set(v___x_2550_, 1, v_snd_2539_);
v___x_2553_ = v___x_2550_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v_fst_2547_);
lean_ctor_set(v_reuseFailAlloc_2577_, 1, v_snd_2539_);
v___x_2553_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
lean_object* v___x_2554_; lean_object* v_fst_2555_; lean_object* v_snd_2556_; lean_object* v___x_2558_; uint8_t v_isShared_2559_; uint8_t v_isSharedCheck_2576_; 
v___x_2554_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2524_, v_edited_2525_, v_a_2543_, v___x_2553_);
v_fst_2555_ = lean_ctor_get(v___x_2554_, 0);
v_snd_2556_ = lean_ctor_get(v___x_2554_, 1);
v_isSharedCheck_2576_ = !lean_is_exclusive(v___x_2554_);
if (v_isSharedCheck_2576_ == 0)
{
v___x_2558_ = v___x_2554_;
v_isShared_2559_ = v_isSharedCheck_2576_;
goto v_resetjp_2557_;
}
else
{
lean_inc(v_snd_2556_);
lean_inc(v_fst_2555_);
lean_dec(v___x_2554_);
v___x_2558_ = lean_box(0);
v_isShared_2559_ = v_isSharedCheck_2576_;
goto v_resetjp_2557_;
}
v_resetjp_2557_:
{
uint8_t v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2563_; 
v___x_2560_ = 2;
v___x_2561_ = lean_box(v___x_2560_);
lean_inc(v_a_2543_);
if (v_isShared_2559_ == 0)
{
lean_ctor_set(v___x_2558_, 1, v_a_2543_);
lean_ctor_set(v___x_2558_, 0, v___x_2561_);
v___x_2563_ = v___x_2558_;
goto v_reusejp_2562_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v___x_2561_);
lean_ctor_set(v_reuseFailAlloc_2575_, 1, v_a_2543_);
v___x_2563_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2562_;
}
v_reusejp_2562_:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2569_; 
v___x_2564_ = lean_array_push(v_fst_2555_, v___x_2563_);
v___x_2565_ = lean_unsigned_to_nat(1u);
v___x_2566_ = lean_nat_add(v_snd_2548_, v___x_2565_);
lean_dec(v_snd_2548_);
v___x_2567_ = lean_nat_add(v_snd_2556_, v___x_2565_);
lean_dec(v_snd_2556_);
if (v_isShared_2537_ == 0)
{
lean_ctor_set(v___x_2536_, 1, v___x_2567_);
lean_ctor_set(v___x_2536_, 0, v___x_2566_);
v___x_2569_ = v___x_2536_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v___x_2566_);
lean_ctor_set(v_reuseFailAlloc_2574_, 1, v___x_2567_);
v___x_2569_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
lean_object* v___x_2570_; size_t v___x_2571_; size_t v___x_2572_; lean_object* v___x_2573_; 
v___x_2570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2570_, 0, v___x_2564_);
lean_ctor_set(v___x_2570_, 1, v___x_2569_);
v___x_2571_ = ((size_t)1ULL);
v___x_2572_ = lean_usize_add(v_i_2530_, v___x_2571_);
v___x_2573_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(v___x_2526_, v_original_2527_, v___x_2524_, v_edited_2525_, v_as_2528_, v_sz_2529_, v___x_2572_, v___x_2570_);
return v___x_2573_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13___boxed(lean_object* v___x_2582_, lean_object* v_edited_2583_, lean_object* v___x_2584_, lean_object* v_original_2585_, lean_object* v_as_2586_, lean_object* v_sz_2587_, lean_object* v_i_2588_, lean_object* v_b_2589_){
_start:
{
size_t v_sz_boxed_2590_; size_t v_i_boxed_2591_; lean_object* v_res_2592_; 
v_sz_boxed_2590_ = lean_unbox_usize(v_sz_2587_);
lean_dec(v_sz_2587_);
v_i_boxed_2591_ = lean_unbox_usize(v_i_2588_);
lean_dec(v_i_2588_);
v_res_2592_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(v___x_2582_, v_edited_2583_, v___x_2584_, v_original_2585_, v_as_2586_, v_sz_boxed_2590_, v_i_boxed_2591_, v_b_2589_);
lean_dec_ref(v_as_2586_);
lean_dec_ref(v_original_2585_);
lean_dec(v___x_2584_);
lean_dec_ref(v_edited_2583_);
lean_dec(v___x_2582_);
return v_res_2592_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(lean_object* v___x_2593_, lean_object* v_original_2594_, lean_object* v_a_2595_){
_start:
{
lean_object* v_fst_2596_; lean_object* v_snd_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2616_; 
v_fst_2596_ = lean_ctor_get(v_a_2595_, 0);
v_snd_2597_ = lean_ctor_get(v_a_2595_, 1);
v_isSharedCheck_2616_ = !lean_is_exclusive(v_a_2595_);
if (v_isSharedCheck_2616_ == 0)
{
v___x_2599_ = v_a_2595_;
v_isShared_2600_ = v_isSharedCheck_2616_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_snd_2597_);
lean_inc(v_fst_2596_);
lean_dec(v_a_2595_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2616_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
uint8_t v___x_2601_; 
v___x_2601_ = lean_nat_dec_lt(v_snd_2597_, v___x_2593_);
if (v___x_2601_ == 0)
{
lean_object* v___x_2603_; 
if (v_isShared_2600_ == 0)
{
v___x_2603_ = v___x_2599_;
goto v_reusejp_2602_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v_fst_2596_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v_snd_2597_);
v___x_2603_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2602_;
}
v_reusejp_2602_:
{
return v___x_2603_;
}
}
else
{
uint8_t v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2609_; 
v___x_2605_ = 1;
v___x_2606_ = lean_array_fget_borrowed(v_original_2594_, v_snd_2597_);
v___x_2607_ = lean_box(v___x_2605_);
lean_inc(v___x_2606_);
if (v_isShared_2600_ == 0)
{
lean_ctor_set(v___x_2599_, 1, v___x_2606_);
lean_ctor_set(v___x_2599_, 0, v___x_2607_);
v___x_2609_ = v___x_2599_;
goto v_reusejp_2608_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v___x_2607_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v___x_2606_);
v___x_2609_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2608_;
}
v_reusejp_2608_:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; 
v___x_2610_ = lean_array_push(v_fst_2596_, v___x_2609_);
v___x_2611_ = lean_unsigned_to_nat(1u);
v___x_2612_ = lean_nat_add(v_snd_2597_, v___x_2611_);
lean_dec(v_snd_2597_);
v___x_2613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2613_, 0, v___x_2610_);
lean_ctor_set(v___x_2613_, 1, v___x_2612_);
v_a_2595_ = v___x_2613_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg___boxed(lean_object* v___x_2617_, lean_object* v_original_2618_, lean_object* v_a_2619_){
_start:
{
lean_object* v_res_2620_; 
v_res_2620_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_2617_, v_original_2618_, v_a_2619_);
lean_dec_ref(v_original_2618_);
lean_dec(v___x_2617_);
return v_res_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(size_t v_sz_2621_, size_t v_i_2622_, lean_object* v_bs_2623_){
_start:
{
uint8_t v___x_2624_; 
v___x_2624_ = lean_usize_dec_lt(v_i_2622_, v_sz_2621_);
if (v___x_2624_ == 0)
{
return v_bs_2623_;
}
else
{
lean_object* v_v_2625_; lean_object* v___x_2626_; lean_object* v_bs_x27_2627_; uint8_t v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; size_t v___x_2631_; size_t v___x_2632_; lean_object* v___x_2633_; 
v_v_2625_ = lean_array_uget(v_bs_2623_, v_i_2622_);
v___x_2626_ = lean_unsigned_to_nat(0u);
v_bs_x27_2627_ = lean_array_uset(v_bs_2623_, v_i_2622_, v___x_2626_);
v___x_2628_ = 0;
v___x_2629_ = lean_box(v___x_2628_);
v___x_2630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2629_);
lean_ctor_set(v___x_2630_, 1, v_v_2625_);
v___x_2631_ = ((size_t)1ULL);
v___x_2632_ = lean_usize_add(v_i_2622_, v___x_2631_);
v___x_2633_ = lean_array_uset(v_bs_x27_2627_, v_i_2622_, v___x_2630_);
v_i_2622_ = v___x_2632_;
v_bs_2623_ = v___x_2633_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17___boxed(lean_object* v_sz_2635_, lean_object* v_i_2636_, lean_object* v_bs_2637_){
_start:
{
size_t v_sz_boxed_2638_; size_t v_i_boxed_2639_; lean_object* v_res_2640_; 
v_sz_boxed_2638_ = lean_unbox_usize(v_sz_2635_);
lean_dec(v_sz_2635_);
v_i_boxed_2639_ = lean_unbox_usize(v_i_2636_);
lean_dec(v_i_2636_);
v_res_2640_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(v_sz_boxed_2638_, v_i_boxed_2639_, v_bs_2637_);
return v_res_2640_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(lean_object* v___x_2641_, lean_object* v_edited_2642_, lean_object* v_a_2643_){
_start:
{
lean_object* v_fst_2644_; lean_object* v_snd_2645_; lean_object* v___x_2647_; uint8_t v_isShared_2648_; uint8_t v_isSharedCheck_2664_; 
v_fst_2644_ = lean_ctor_get(v_a_2643_, 0);
v_snd_2645_ = lean_ctor_get(v_a_2643_, 1);
v_isSharedCheck_2664_ = !lean_is_exclusive(v_a_2643_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2647_ = v_a_2643_;
v_isShared_2648_ = v_isSharedCheck_2664_;
goto v_resetjp_2646_;
}
else
{
lean_inc(v_snd_2645_);
lean_inc(v_fst_2644_);
lean_dec(v_a_2643_);
v___x_2647_ = lean_box(0);
v_isShared_2648_ = v_isSharedCheck_2664_;
goto v_resetjp_2646_;
}
v_resetjp_2646_:
{
uint8_t v___x_2649_; 
v___x_2649_ = lean_nat_dec_lt(v_snd_2645_, v___x_2641_);
if (v___x_2649_ == 0)
{
lean_object* v___x_2651_; 
if (v_isShared_2648_ == 0)
{
v___x_2651_ = v___x_2647_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v_fst_2644_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v_snd_2645_);
v___x_2651_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
return v___x_2651_;
}
}
else
{
uint8_t v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2657_; 
v___x_2653_ = 0;
v___x_2654_ = lean_array_fget_borrowed(v_edited_2642_, v_snd_2645_);
v___x_2655_ = lean_box(v___x_2653_);
lean_inc(v___x_2654_);
if (v_isShared_2648_ == 0)
{
lean_ctor_set(v___x_2647_, 1, v___x_2654_);
lean_ctor_set(v___x_2647_, 0, v___x_2655_);
v___x_2657_ = v___x_2647_;
goto v_reusejp_2656_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v___x_2655_);
lean_ctor_set(v_reuseFailAlloc_2663_, 1, v___x_2654_);
v___x_2657_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2656_;
}
v_reusejp_2656_:
{
lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; 
v___x_2658_ = lean_array_push(v_fst_2644_, v___x_2657_);
v___x_2659_ = lean_unsigned_to_nat(1u);
v___x_2660_ = lean_nat_add(v_snd_2645_, v___x_2659_);
lean_dec(v_snd_2645_);
v___x_2661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2661_, 0, v___x_2658_);
lean_ctor_set(v___x_2661_, 1, v___x_2660_);
v_a_2643_ = v___x_2661_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg___boxed(lean_object* v___x_2665_, lean_object* v_edited_2666_, lean_object* v_a_2667_){
_start:
{
lean_object* v_res_2668_; 
v_res_2668_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_2665_, v_edited_2666_, v_a_2667_);
lean_dec_ref(v_edited_2666_);
lean_dec(v___x_2665_);
return v_res_2668_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(lean_object* v_x_2669_, lean_object* v_x_2670_){
_start:
{
if (!lean_is_scalar(v_x_2670_))
{
lean_object* v_key_2671_; lean_object* v_value_2672_; lean_object* v_tail_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; 
v_key_2671_ = lean_ctor_get(v_x_2670_, 0);
v_value_2672_ = lean_ctor_get(v_x_2670_, 1);
v_tail_2673_ = lean_ctor_get(v_x_2670_, 2);
v___x_2674_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_x_2669_, v_tail_2673_);
lean_inc(v_value_2672_);
lean_inc(v_key_2671_);
v___x_2675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2675_, 0, v_key_2671_);
lean_ctor_set(v___x_2675_, 1, v_value_2672_);
v___x_2676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2675_);
lean_ctor_set(v___x_2676_, 1, v___x_2674_);
return v___x_2676_;
}
else
{
lean_inc(v_x_2669_);
return v_x_2669_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17___boxed(lean_object* v_x_2677_, lean_object* v_x_2678_){
_start:
{
lean_object* v_res_2679_; 
v_res_2679_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_x_2677_, v_x_2678_);
lean_dec(v_x_2678_);
lean_dec(v_x_2677_);
return v_res_2679_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(lean_object* v_as_2680_, size_t v_i_2681_, size_t v_stop_2682_, lean_object* v_b_2683_){
_start:
{
uint8_t v___x_2684_; 
v___x_2684_ = lean_usize_dec_eq(v_i_2681_, v_stop_2682_);
if (v___x_2684_ == 0)
{
size_t v___x_2685_; size_t v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; 
v___x_2685_ = ((size_t)1ULL);
v___x_2686_ = lean_usize_sub(v_i_2681_, v___x_2685_);
v___x_2687_ = lean_array_uget_borrowed(v_as_2680_, v___x_2686_);
v___x_2688_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_b_2683_, v___x_2687_);
lean_dec(v_b_2683_);
v_i_2681_ = v___x_2686_;
v_b_2683_ = v___x_2688_;
goto _start;
}
else
{
return v_b_2683_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18___boxed(lean_object* v_as_2690_, lean_object* v_i_2691_, lean_object* v_stop_2692_, lean_object* v_b_2693_){
_start:
{
size_t v_i_boxed_2694_; size_t v_stop_boxed_2695_; lean_object* v_res_2696_; 
v_i_boxed_2694_ = lean_unbox_usize(v_i_2691_);
lean_dec(v_i_2691_);
v_stop_boxed_2695_ = lean_unbox_usize(v_stop_2692_);
lean_dec(v_stop_2692_);
v_res_2696_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(v_as_2690_, v_i_boxed_2694_, v_stop_boxed_2695_, v_b_2693_);
lean_dec_ref(v_as_2690_);
return v_res_2696_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Diff_0__Lean_Diff_matchPrefix_go___at___00Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14_spec__18(lean_object* v_left_2697_, lean_object* v_right_2698_, lean_object* v_pref_2699_){
_start:
{
lean_object* v_start_2700_; lean_object* v_stop_2701_; lean_object* v_i_2702_; lean_object* v___x_2708_; uint8_t v___x_2709_; 
v_start_2700_ = lean_ctor_get(v_left_2697_, 1);
v_stop_2701_ = lean_ctor_get(v_left_2697_, 2);
v_i_2702_ = lean_array_get_size(v_pref_2699_);
v___x_2708_ = lean_nat_sub(v_stop_2701_, v_start_2700_);
v___x_2709_ = lean_nat_dec_lt(v_i_2702_, v___x_2708_);
lean_dec(v___x_2708_);
if (v___x_2709_ == 0)
{
goto v___jp_2703_;
}
else
{
lean_object* v_start_2710_; lean_object* v_stop_2711_; lean_object* v___x_2712_; uint8_t v___x_2713_; 
v_start_2710_ = lean_ctor_get(v_right_2698_, 1);
v_stop_2711_ = lean_ctor_get(v_right_2698_, 2);
v___x_2712_ = lean_nat_sub(v_stop_2711_, v_start_2710_);
v___x_2713_ = lean_nat_dec_lt(v_i_2702_, v___x_2712_);
lean_dec(v___x_2712_);
if (v___x_2713_ == 0)
{
goto v___jp_2703_;
}
else
{
lean_object* v___x_2714_; lean_object* v___x_2715_; uint8_t v___x_2716_; 
v___x_2714_ = l_Subarray_get___redArg(v_left_2697_, v_i_2702_);
v___x_2715_ = l_Subarray_get___redArg(v_right_2698_, v_i_2702_);
v___x_2716_ = lean_string_dec_eq(v___x_2714_, v___x_2715_);
lean_dec(v___x_2715_);
if (v___x_2716_ == 0)
{
lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; 
lean_dec(v___x_2714_);
v___x_2717_ = l_Subarray_drop___redArg(v_left_2697_, v_i_2702_);
v___x_2718_ = l_Subarray_drop___redArg(v_right_2698_, v_i_2702_);
v___x_2719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2719_, 0, v___x_2717_);
lean_ctor_set(v___x_2719_, 1, v___x_2718_);
v___x_2720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2720_, 0, v_pref_2699_);
lean_ctor_set(v___x_2720_, 1, v___x_2719_);
return v___x_2720_;
}
else
{
lean_object* v___x_2721_; 
v___x_2721_ = lean_array_push(v_pref_2699_, v___x_2714_);
v_pref_2699_ = v___x_2721_;
goto _start;
}
}
}
v___jp_2703_:
{
lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2704_ = l_Subarray_drop___redArg(v_left_2697_, v_i_2702_);
v___x_2705_ = l_Subarray_drop___redArg(v_right_2698_, v_i_2702_);
v___x_2706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2706_, 0, v___x_2704_);
lean_ctor_set(v___x_2706_, 1, v___x_2705_);
v___x_2707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2707_, 0, v_pref_2699_);
lean_ctor_set(v___x_2707_, 1, v___x_2706_);
return v___x_2707_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14(lean_object* v_left_2725_, lean_object* v_right_2726_){
_start:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; 
v___x_2727_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_2728_ = l___private_Lean_Util_Diff_0__Lean_Diff_matchPrefix_go___at___00Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14_spec__18(v_left_2725_, v_right_2726_, v___x_2727_);
return v___x_2728_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(lean_object* v_a_2729_, lean_object* v_b_2730_, lean_object* v_x_2731_){
_start:
{
if (!lean_is_scalar(v_x_2731_))
{
lean_object* v_key_2732_; lean_object* v_value_2733_; lean_object* v_tail_2734_; lean_object* v___x_2736_; uint8_t v_isShared_2737_; uint8_t v_isSharedCheck_2746_; 
v_key_2732_ = lean_ctor_get(v_x_2731_, 0);
v_value_2733_ = lean_ctor_get(v_x_2731_, 1);
v_tail_2734_ = lean_ctor_get(v_x_2731_, 2);
v_isSharedCheck_2746_ = !lean_is_exclusive(v_x_2731_);
if (v_isSharedCheck_2746_ == 0)
{
v___x_2736_ = v_x_2731_;
v_isShared_2737_ = v_isSharedCheck_2746_;
goto v_resetjp_2735_;
}
else
{
lean_inc(v_tail_2734_);
lean_inc(v_value_2733_);
lean_inc(v_key_2732_);
lean_dec(v_x_2731_);
v___x_2736_ = lean_box(0);
v_isShared_2737_ = v_isSharedCheck_2746_;
goto v_resetjp_2735_;
}
v_resetjp_2735_:
{
uint8_t v___x_2738_; 
v___x_2738_ = lean_string_dec_eq(v_key_2732_, v_a_2729_);
if (v___x_2738_ == 0)
{
lean_object* v___x_2739_; lean_object* v___x_2741_; 
v___x_2739_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_2729_, v_b_2730_, v_tail_2734_);
if (v_isShared_2737_ == 0)
{
lean_ctor_set(v___x_2736_, 2, v___x_2739_);
v___x_2741_ = v___x_2736_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2742_; 
v_reuseFailAlloc_2742_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2742_, 0, v_key_2732_);
lean_ctor_set(v_reuseFailAlloc_2742_, 1, v_value_2733_);
lean_ctor_set(v_reuseFailAlloc_2742_, 2, v___x_2739_);
v___x_2741_ = v_reuseFailAlloc_2742_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
return v___x_2741_;
}
}
else
{
lean_object* v___x_2744_; 
lean_dec(v_value_2733_);
lean_dec(v_key_2732_);
if (v_isShared_2737_ == 0)
{
lean_ctor_set(v___x_2736_, 1, v_b_2730_);
lean_ctor_set(v___x_2736_, 0, v_a_2729_);
v___x_2744_ = v___x_2736_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2745_; 
v_reuseFailAlloc_2745_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2745_, 0, v_a_2729_);
lean_ctor_set(v_reuseFailAlloc_2745_, 1, v_b_2730_);
lean_ctor_set(v_reuseFailAlloc_2745_, 2, v_tail_2734_);
v___x_2744_ = v_reuseFailAlloc_2745_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
return v___x_2744_;
}
}
}
}
else
{
lean_dec(v_b_2730_);
lean_dec_ref(v_a_2729_);
return v_x_2731_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(lean_object* v_x_2747_, lean_object* v_x_2748_){
_start:
{
if (!lean_is_scalar(v_x_2748_))
{
lean_object* v_key_2749_; lean_object* v_value_2750_; lean_object* v_tail_2751_; lean_object* v___x_2753_; uint8_t v_isShared_2754_; uint8_t v_isSharedCheck_2774_; 
v_key_2749_ = lean_ctor_get(v_x_2748_, 0);
v_value_2750_ = lean_ctor_get(v_x_2748_, 1);
v_tail_2751_ = lean_ctor_get(v_x_2748_, 2);
v_isSharedCheck_2774_ = !lean_is_exclusive(v_x_2748_);
if (v_isSharedCheck_2774_ == 0)
{
v___x_2753_ = v_x_2748_;
v_isShared_2754_ = v_isSharedCheck_2774_;
goto v_resetjp_2752_;
}
else
{
lean_inc(v_tail_2751_);
lean_inc(v_value_2750_);
lean_inc(v_key_2749_);
lean_dec(v_x_2748_);
v___x_2753_ = lean_box(0);
v_isShared_2754_ = v_isSharedCheck_2774_;
goto v_resetjp_2752_;
}
v_resetjp_2752_:
{
lean_object* v___x_2755_; uint64_t v___x_2756_; uint64_t v___x_2757_; uint64_t v___x_2758_; uint64_t v_fold_2759_; uint64_t v___x_2760_; uint64_t v___x_2761_; uint64_t v___x_2762_; size_t v___x_2763_; size_t v___x_2764_; size_t v___x_2765_; size_t v___x_2766_; size_t v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2770_; 
v___x_2755_ = lean_array_get_size(v_x_2747_);
v___x_2756_ = lean_string_hash(v_key_2749_);
v___x_2757_ = 32ULL;
v___x_2758_ = lean_uint64_shift_right(v___x_2756_, v___x_2757_);
v_fold_2759_ = lean_uint64_xor(v___x_2756_, v___x_2758_);
v___x_2760_ = 16ULL;
v___x_2761_ = lean_uint64_shift_right(v_fold_2759_, v___x_2760_);
v___x_2762_ = lean_uint64_xor(v_fold_2759_, v___x_2761_);
v___x_2763_ = lean_uint64_to_usize(v___x_2762_);
v___x_2764_ = lean_usize_of_nat(v___x_2755_);
v___x_2765_ = ((size_t)1ULL);
v___x_2766_ = lean_usize_sub(v___x_2764_, v___x_2765_);
v___x_2767_ = lean_usize_land(v___x_2763_, v___x_2766_);
v___x_2768_ = lean_array_uget_borrowed(v_x_2747_, v___x_2767_);
lean_inc(v___x_2768_);
if (v_isShared_2754_ == 0)
{
lean_ctor_set(v___x_2753_, 2, v___x_2768_);
v___x_2770_ = v___x_2753_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v_key_2749_);
lean_ctor_set(v_reuseFailAlloc_2773_, 1, v_value_2750_);
lean_ctor_set(v_reuseFailAlloc_2773_, 2, v___x_2768_);
v___x_2770_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
lean_object* v___x_2771_; 
v___x_2771_ = lean_array_uset(v_x_2747_, v___x_2767_, v___x_2770_);
v_x_2747_ = v___x_2771_;
v_x_2748_ = v_tail_2751_;
goto _start;
}
}
}
else
{
return v_x_2747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(lean_object* v_i_2775_, lean_object* v_source_2776_, lean_object* v_target_2777_){
_start:
{
lean_object* v___x_2778_; uint8_t v___x_2779_; 
v___x_2778_ = lean_array_get_size(v_source_2776_);
v___x_2779_ = lean_nat_dec_lt(v_i_2775_, v___x_2778_);
if (v___x_2779_ == 0)
{
lean_dec_ref(v_source_2776_);
lean_dec(v_i_2775_);
return v_target_2777_;
}
else
{
lean_object* v_xs_2780_; lean_object* v_es_2781_; lean_object* v___x_2782_; lean_object* v_source_2783_; lean_object* v_target_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; 
v_xs_2780_ = lean_ensure_exclusive_array(v_source_2776_);
v_es_2781_ = lean_array_fget_borrowed(v_xs_2780_, v_i_2775_);
v___x_2782_ = lean_box(0);
v_source_2783_ = lean_array_fset_exclusive_no_dec(v_xs_2780_, v_i_2775_, v___x_2782_);
v_target_2784_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(v_target_2777_, v_es_2781_);
v___x_2785_ = lean_unsigned_to_nat(1u);
v___x_2786_ = lean_nat_add(v_i_2775_, v___x_2785_);
lean_dec(v_i_2775_);
v_i_2775_ = v___x_2786_;
v_source_2776_ = v_source_2783_;
v_target_2777_ = v_target_2784_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(lean_object* v_data_2788_){
_start:
{
lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v_nbuckets_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; 
v___x_2789_ = lean_array_get_size(v_data_2788_);
v___x_2790_ = lean_unsigned_to_nat(2u);
v_nbuckets_2791_ = lean_nat_mul(v___x_2789_, v___x_2790_);
v___x_2792_ = lean_unsigned_to_nat(0u);
v___x_2793_ = lean_box(0);
v___x_2794_ = lean_mk_array(v_nbuckets_2791_, v___x_2793_);
v___x_2795_ = lean_array_propagate_mark(v_data_2788_, v___x_2794_);
v___x_2796_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(v___x_2792_, v_data_2788_, v___x_2795_);
return v___x_2796_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(lean_object* v_a_2797_, lean_object* v_x_2798_){
_start:
{
if (!lean_is_scalar(v_x_2798_))
{
lean_object* v_key_2800_; lean_object* v_tail_2801_; uint8_t v___x_2802_; 
v_key_2800_ = lean_ctor_get(v_x_2798_, 0);
v_tail_2801_ = lean_ctor_get(v_x_2798_, 2);
v___x_2802_ = lean_string_dec_eq(v_key_2800_, v_a_2797_);
if (v___x_2802_ == 0)
{
v_x_2798_ = v_tail_2801_;
goto _start;
}
else
{
return v___x_2802_;
}
}
else
{
uint8_t v___x_2799_; 
v___x_2799_ = 0;
return v___x_2799_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg___boxed(lean_object* v_a_2804_, lean_object* v_x_2805_){
_start:
{
uint8_t v_res_2806_; lean_object* v_r_2807_; 
v_res_2806_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_2804_, v_x_2805_);
lean_dec(v_x_2805_);
lean_dec_ref(v_a_2804_);
v_r_2807_ = lean_box(v_res_2806_);
return v_r_2807_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(lean_object* v_m_2808_, lean_object* v_a_2809_, lean_object* v_b_2810_){
_start:
{
lean_object* v_size_2811_; lean_object* v_buckets_2812_; lean_object* v___x_2814_; uint8_t v_isShared_2815_; uint8_t v_isSharedCheck_2855_; 
v_size_2811_ = lean_ctor_get(v_m_2808_, 0);
v_buckets_2812_ = lean_ctor_get(v_m_2808_, 1);
v_isSharedCheck_2855_ = !lean_is_exclusive(v_m_2808_);
if (v_isSharedCheck_2855_ == 0)
{
v___x_2814_ = v_m_2808_;
v_isShared_2815_ = v_isSharedCheck_2855_;
goto v_resetjp_2813_;
}
else
{
lean_inc(v_buckets_2812_);
lean_inc(v_size_2811_);
lean_dec(v_m_2808_);
v___x_2814_ = lean_box(0);
v_isShared_2815_ = v_isSharedCheck_2855_;
goto v_resetjp_2813_;
}
v_resetjp_2813_:
{
lean_object* v___x_2816_; uint64_t v___x_2817_; uint64_t v___x_2818_; uint64_t v___x_2819_; uint64_t v_fold_2820_; uint64_t v___x_2821_; uint64_t v___x_2822_; uint64_t v___x_2823_; size_t v___x_2824_; size_t v___x_2825_; size_t v___x_2826_; size_t v___x_2827_; size_t v___x_2828_; lean_object* v_bkt_2829_; uint8_t v___x_2830_; 
v___x_2816_ = lean_array_get_size(v_buckets_2812_);
v___x_2817_ = lean_string_hash(v_a_2809_);
v___x_2818_ = 32ULL;
v___x_2819_ = lean_uint64_shift_right(v___x_2817_, v___x_2818_);
v_fold_2820_ = lean_uint64_xor(v___x_2817_, v___x_2819_);
v___x_2821_ = 16ULL;
v___x_2822_ = lean_uint64_shift_right(v_fold_2820_, v___x_2821_);
v___x_2823_ = lean_uint64_xor(v_fold_2820_, v___x_2822_);
v___x_2824_ = lean_uint64_to_usize(v___x_2823_);
v___x_2825_ = lean_usize_of_nat(v___x_2816_);
v___x_2826_ = ((size_t)1ULL);
v___x_2827_ = lean_usize_sub(v___x_2825_, v___x_2826_);
v___x_2828_ = lean_usize_land(v___x_2824_, v___x_2827_);
v_bkt_2829_ = lean_array_uget_borrowed(v_buckets_2812_, v___x_2828_);
v___x_2830_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_2809_, v_bkt_2829_);
if (v___x_2830_ == 0)
{
lean_object* v___x_2831_; lean_object* v_size_x27_2832_; lean_object* v___x_2833_; lean_object* v_buckets_x27_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; uint8_t v___x_2840_; 
v___x_2831_ = lean_unsigned_to_nat(1u);
v_size_x27_2832_ = lean_nat_add(v_size_2811_, v___x_2831_);
lean_dec(v_size_2811_);
lean_inc(v_bkt_2829_);
v___x_2833_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2833_, 0, v_a_2809_);
lean_ctor_set(v___x_2833_, 1, v_b_2810_);
lean_ctor_set(v___x_2833_, 2, v_bkt_2829_);
v_buckets_x27_2834_ = lean_array_uset(v_buckets_2812_, v___x_2828_, v___x_2833_);
v___x_2835_ = lean_unsigned_to_nat(4u);
v___x_2836_ = lean_nat_mul(v_size_x27_2832_, v___x_2835_);
v___x_2837_ = lean_unsigned_to_nat(3u);
v___x_2838_ = lean_nat_div(v___x_2836_, v___x_2837_);
lean_dec(v___x_2836_);
v___x_2839_ = lean_array_get_size(v_buckets_x27_2834_);
v___x_2840_ = lean_nat_dec_le(v___x_2838_, v___x_2839_);
lean_dec(v___x_2838_);
if (v___x_2840_ == 0)
{
lean_object* v_val_2841_; lean_object* v___x_2843_; 
v_val_2841_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(v_buckets_x27_2834_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 1, v_val_2841_);
lean_ctor_set(v___x_2814_, 0, v_size_x27_2832_);
v___x_2843_ = v___x_2814_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v_size_x27_2832_);
lean_ctor_set(v_reuseFailAlloc_2844_, 1, v_val_2841_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
return v___x_2843_;
}
}
else
{
lean_object* v___x_2846_; 
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 1, v_buckets_x27_2834_);
lean_ctor_set(v___x_2814_, 0, v_size_x27_2832_);
v___x_2846_ = v___x_2814_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v_size_x27_2832_);
lean_ctor_set(v_reuseFailAlloc_2847_, 1, v_buckets_x27_2834_);
v___x_2846_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
return v___x_2846_;
}
}
}
else
{
lean_object* v___x_2848_; lean_object* v_buckets_x27_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2853_; 
lean_inc(v_bkt_2829_);
v___x_2848_ = lean_box(0);
v_buckets_x27_2849_ = lean_array_uset(v_buckets_2812_, v___x_2828_, v___x_2848_);
v___x_2850_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_2809_, v_b_2810_, v_bkt_2829_);
v___x_2851_ = lean_array_uset(v_buckets_x27_2849_, v___x_2828_, v___x_2850_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 1, v___x_2851_);
v___x_2853_ = v___x_2814_;
goto v_reusejp_2852_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v_size_2811_);
lean_ctor_set(v_reuseFailAlloc_2854_, 1, v___x_2851_);
v___x_2853_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2852_;
}
v_reusejp_2852_:
{
return v___x_2853_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(lean_object* v_a_2856_, lean_object* v_x_2857_){
_start:
{
if (!lean_is_scalar(v_x_2857_))
{
lean_object* v_key_2859_; lean_object* v_value_2860_; lean_object* v_tail_2861_; uint8_t v___x_2862_; 
v_key_2859_ = lean_ctor_get(v_x_2857_, 0);
v_value_2860_ = lean_ctor_get(v_x_2857_, 1);
v_tail_2861_ = lean_ctor_get(v_x_2857_, 2);
v___x_2862_ = lean_string_dec_eq(v_key_2859_, v_a_2856_);
if (v___x_2862_ == 0)
{
v_x_2857_ = v_tail_2861_;
goto _start;
}
else
{
lean_object* v___x_2864_; 
lean_inc(v_value_2860_);
v___x_2864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2864_, 0, v_value_2860_);
return v___x_2864_;
}
}
else
{
lean_object* v___x_2858_; 
v___x_2858_ = lean_box(0);
return v___x_2858_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg___boxed(lean_object* v_a_2865_, lean_object* v_x_2866_){
_start:
{
lean_object* v_res_2867_; 
v_res_2867_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_2865_, v_x_2866_);
lean_dec(v_x_2866_);
lean_dec_ref(v_a_2865_);
return v_res_2867_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(lean_object* v_m_2868_, lean_object* v_a_2869_){
_start:
{
lean_object* v_buckets_2870_; lean_object* v___x_2871_; uint64_t v___x_2872_; uint64_t v___x_2873_; uint64_t v___x_2874_; uint64_t v_fold_2875_; uint64_t v___x_2876_; uint64_t v___x_2877_; uint64_t v___x_2878_; size_t v___x_2879_; size_t v___x_2880_; size_t v___x_2881_; size_t v___x_2882_; size_t v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; 
v_buckets_2870_ = lean_ctor_get(v_m_2868_, 1);
v___x_2871_ = lean_array_get_size(v_buckets_2870_);
v___x_2872_ = lean_string_hash(v_a_2869_);
v___x_2873_ = 32ULL;
v___x_2874_ = lean_uint64_shift_right(v___x_2872_, v___x_2873_);
v_fold_2875_ = lean_uint64_xor(v___x_2872_, v___x_2874_);
v___x_2876_ = 16ULL;
v___x_2877_ = lean_uint64_shift_right(v_fold_2875_, v___x_2876_);
v___x_2878_ = lean_uint64_xor(v_fold_2875_, v___x_2877_);
v___x_2879_ = lean_uint64_to_usize(v___x_2878_);
v___x_2880_ = lean_usize_of_nat(v___x_2871_);
v___x_2881_ = ((size_t)1ULL);
v___x_2882_ = lean_usize_sub(v___x_2880_, v___x_2881_);
v___x_2883_ = lean_usize_land(v___x_2879_, v___x_2882_);
v___x_2884_ = lean_array_uget_borrowed(v_buckets_2870_, v___x_2883_);
v___x_2885_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_2869_, v___x_2884_);
return v___x_2885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg___boxed(lean_object* v_m_2886_, lean_object* v_a_2887_){
_start:
{
lean_object* v_res_2888_; 
v_res_2888_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_m_2886_, v_a_2887_);
lean_dec_ref(v_a_2887_);
lean_dec_ref(v_m_2886_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(lean_object* v_histogram_2889_, lean_object* v_index_2890_, lean_object* v_val_2891_){
_start:
{
lean_object* v___x_2892_; 
v___x_2892_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_histogram_2889_, v_val_2891_);
if (!lean_is_scalar(v___x_2892_))
{
lean_object* v_val_2899_; lean_object* v___x_2901_; uint8_t v_isShared_2902_; uint8_t v_isSharedCheck_2920_; 
v_val_2899_ = lean_ctor_get(v___x_2892_, 0);
v_isSharedCheck_2920_ = !lean_is_exclusive(v___x_2892_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2901_ = v___x_2892_;
v_isShared_2902_ = v_isSharedCheck_2920_;
goto v_resetjp_2900_;
}
else
{
lean_inc(v_val_2899_);
lean_dec(v___x_2892_);
v___x_2901_ = lean_box(0);
v_isShared_2902_ = v_isSharedCheck_2920_;
goto v_resetjp_2900_;
}
v_resetjp_2900_:
{
lean_object* v_leftCount_2903_; lean_object* v_rightCount_2904_; lean_object* v_rightIndex_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2918_; 
v_leftCount_2903_ = lean_ctor_get(v_val_2899_, 0);
v_rightCount_2904_ = lean_ctor_get(v_val_2899_, 2);
v_rightIndex_2905_ = lean_ctor_get(v_val_2899_, 3);
v_isSharedCheck_2918_ = !lean_is_exclusive(v_val_2899_);
if (v_isSharedCheck_2918_ == 0)
{
lean_object* v_unused_2919_; 
v_unused_2919_ = lean_ctor_get(v_val_2899_, 1);
lean_dec(v_unused_2919_);
v___x_2907_ = v_val_2899_;
v_isShared_2908_ = v_isSharedCheck_2918_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_rightIndex_2905_);
lean_inc(v_rightCount_2904_);
lean_inc(v_leftCount_2903_);
lean_dec(v_val_2899_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2918_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2912_; 
v___x_2909_ = lean_unsigned_to_nat(1u);
v___x_2910_ = lean_nat_add(v_leftCount_2903_, v___x_2909_);
lean_dec(v_leftCount_2903_);
if (v_isShared_2902_ == 0)
{
lean_ctor_set(v___x_2901_, 0, v_index_2890_);
v___x_2912_ = v___x_2901_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v_index_2890_);
v___x_2912_ = v_reuseFailAlloc_2917_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
lean_object* v___x_2914_; 
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 1, v___x_2912_);
lean_ctor_set(v___x_2907_, 0, v___x_2910_);
v___x_2914_ = v___x_2907_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2916_; 
v_reuseFailAlloc_2916_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2916_, 0, v___x_2910_);
lean_ctor_set(v_reuseFailAlloc_2916_, 1, v___x_2912_);
lean_ctor_set(v_reuseFailAlloc_2916_, 2, v_rightCount_2904_);
lean_ctor_set(v_reuseFailAlloc_2916_, 3, v_rightIndex_2905_);
v___x_2914_ = v_reuseFailAlloc_2916_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
lean_object* v___x_2915_; 
v___x_2915_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_2889_, v_val_2891_, v___x_2914_);
return v___x_2915_;
}
}
}
}
}
else
{
lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; 
v___x_2893_ = lean_unsigned_to_nat(1u);
v___x_2894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2894_, 0, v_index_2890_);
v___x_2895_ = lean_unsigned_to_nat(0u);
v___x_2896_ = lean_box(0);
v___x_2897_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2897_, 0, v___x_2893_);
lean_ctor_set(v___x_2897_, 1, v___x_2894_);
lean_ctor_set(v___x_2897_, 2, v___x_2895_);
lean_ctor_set(v___x_2897_, 3, v___x_2896_);
v___x_2898_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_2889_, v_val_2891_, v___x_2897_);
return v___x_2898_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(lean_object* v_upperBound_2921_, lean_object* v_fst_2922_, lean_object* v___x_2923_, lean_object* v_fst_2924_, lean_object* v_a_2925_, lean_object* v_b_2926_){
_start:
{
uint8_t v___x_2927_; 
v___x_2927_ = lean_nat_dec_lt(v_a_2925_, v_upperBound_2921_);
if (v___x_2927_ == 0)
{
lean_dec(v_a_2925_);
return v_b_2926_;
}
else
{
lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2928_ = l_Subarray_get___redArg(v_fst_2924_, v_a_2925_);
lean_inc(v_a_2925_);
v___x_2929_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(v_b_2926_, v_a_2925_, v___x_2928_);
v___x_2930_ = lean_unsigned_to_nat(1u);
v___x_2931_ = lean_nat_add(v_a_2925_, v___x_2930_);
lean_dec(v_a_2925_);
v_a_2925_ = v___x_2931_;
v_b_2926_ = v___x_2929_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg___boxed(lean_object* v_upperBound_2933_, lean_object* v_fst_2934_, lean_object* v___x_2935_, lean_object* v_fst_2936_, lean_object* v_a_2937_, lean_object* v_b_2938_){
_start:
{
lean_object* v_res_2939_; 
v_res_2939_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v_upperBound_2933_, v_fst_2934_, v___x_2935_, v_fst_2936_, v_a_2937_, v_b_2938_);
lean_dec_ref(v_fst_2936_);
lean_dec(v___x_2935_);
lean_dec_ref(v_fst_2934_);
lean_dec(v_upperBound_2933_);
return v_res_2939_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(lean_object* v_as_x27_2940_, lean_object* v_b_2941_){
_start:
{
if (!lean_is_scalar(v_as_x27_2940_))
{
lean_object* v_head_2942_; lean_object* v_snd_2943_; lean_object* v_leftIndex_2944_; 
v_head_2942_ = lean_ctor_get(v_as_x27_2940_, 0);
v_snd_2943_ = lean_ctor_get(v_head_2942_, 1);
v_leftIndex_2944_ = lean_ctor_get(v_snd_2943_, 1);
if (lean_obj_tag(v_leftIndex_2944_) == 1)
{
lean_object* v_rightIndex_2945_; 
v_rightIndex_2945_ = lean_ctor_get(v_snd_2943_, 3);
if (lean_obj_tag(v_rightIndex_2945_) == 1)
{
if (!lean_is_scalar(v_b_2941_))
{
lean_object* v_val_2958_; lean_object* v_tail_2959_; lean_object* v_fst_2960_; lean_object* v_leftCount_2961_; lean_object* v_rightCount_2962_; lean_object* v_val_2963_; lean_object* v_val_2964_; lean_object* v_fst_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_2986_; 
v_val_2958_ = lean_ctor_get(v_b_2941_, 0);
lean_inc(v_val_2958_);
v_tail_2959_ = lean_ctor_get(v_as_x27_2940_, 1);
v_fst_2960_ = lean_ctor_get(v_head_2942_, 0);
v_leftCount_2961_ = lean_ctor_get(v_snd_2943_, 0);
v_rightCount_2962_ = lean_ctor_get(v_snd_2943_, 2);
v_val_2963_ = lean_ctor_get(v_leftIndex_2944_, 0);
v_val_2964_ = lean_ctor_get(v_rightIndex_2945_, 0);
v_fst_2965_ = lean_ctor_get(v_val_2958_, 0);
v_isSharedCheck_2986_ = !lean_is_exclusive(v_val_2958_);
if (v_isSharedCheck_2986_ == 0)
{
lean_object* v_unused_2987_; 
v_unused_2987_ = lean_ctor_get(v_val_2958_, 1);
lean_dec(v_unused_2987_);
v___x_2967_ = v_val_2958_;
v_isShared_2968_ = v_isSharedCheck_2986_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_fst_2965_);
lean_dec(v_val_2958_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_2986_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v___x_2969_; uint8_t v___x_2970_; 
v___x_2969_ = lean_nat_add(v_leftCount_2961_, v_rightCount_2962_);
v___x_2970_ = lean_nat_dec_lt(v___x_2969_, v_fst_2965_);
lean_dec(v_fst_2965_);
if (v___x_2970_ == 0)
{
lean_dec(v___x_2969_);
lean_del_object(v___x_2967_);
v_as_x27_2940_ = v_tail_2959_;
goto _start;
}
else
{
lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_2984_; 
v_isSharedCheck_2984_ = !lean_is_exclusive(v_b_2941_);
if (v_isSharedCheck_2984_ == 0)
{
lean_object* v_unused_2985_; 
v_unused_2985_ = lean_ctor_get(v_b_2941_, 0);
lean_dec(v_unused_2985_);
v___x_2973_ = v_b_2941_;
v_isShared_2974_ = v_isSharedCheck_2984_;
goto v_resetjp_2972_;
}
else
{
lean_dec(v_b_2941_);
v___x_2973_ = lean_box(0);
v_isShared_2974_ = v_isSharedCheck_2984_;
goto v_resetjp_2972_;
}
v_resetjp_2972_:
{
lean_object* v___x_2976_; 
lean_inc(v_val_2964_);
lean_inc(v_val_2963_);
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 1, v_val_2964_);
lean_ctor_set(v___x_2967_, 0, v_val_2963_);
v___x_2976_ = v___x_2967_;
goto v_reusejp_2975_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v_val_2963_);
lean_ctor_set(v_reuseFailAlloc_2983_, 1, v_val_2964_);
v___x_2976_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2975_;
}
v_reusejp_2975_:
{
lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2980_; 
lean_inc(v_fst_2960_);
v___x_2977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2977_, 0, v_fst_2960_);
lean_ctor_set(v___x_2977_, 1, v___x_2976_);
v___x_2978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2978_, 0, v___x_2969_);
lean_ctor_set(v___x_2978_, 1, v___x_2977_);
if (v_isShared_2974_ == 0)
{
lean_ctor_set(v___x_2973_, 0, v___x_2978_);
v___x_2980_ = v___x_2973_;
goto v_reusejp_2979_;
}
else
{
lean_object* v_reuseFailAlloc_2982_; 
v_reuseFailAlloc_2982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2982_, 0, v___x_2978_);
v___x_2980_ = v_reuseFailAlloc_2982_;
goto v_reusejp_2979_;
}
v_reusejp_2979_:
{
v_as_x27_2940_ = v_tail_2959_;
v_b_2941_ = v___x_2980_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_tail_2946_; lean_object* v_fst_2947_; lean_object* v_leftCount_2948_; lean_object* v_rightCount_2949_; lean_object* v_val_2950_; lean_object* v_val_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; 
v_tail_2946_ = lean_ctor_get(v_as_x27_2940_, 1);
v_fst_2947_ = lean_ctor_get(v_head_2942_, 0);
v_leftCount_2948_ = lean_ctor_get(v_snd_2943_, 0);
v_rightCount_2949_ = lean_ctor_get(v_snd_2943_, 2);
v_val_2950_ = lean_ctor_get(v_leftIndex_2944_, 0);
v_val_2951_ = lean_ctor_get(v_rightIndex_2945_, 0);
v___x_2952_ = lean_nat_add(v_leftCount_2948_, v_rightCount_2949_);
lean_inc(v_val_2951_);
lean_inc(v_val_2950_);
v___x_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2953_, 0, v_val_2950_);
lean_ctor_set(v___x_2953_, 1, v_val_2951_);
lean_inc(v_fst_2947_);
v___x_2954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2954_, 0, v_fst_2947_);
lean_ctor_set(v___x_2954_, 1, v___x_2953_);
v___x_2955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2952_);
lean_ctor_set(v___x_2955_, 1, v___x_2954_);
v___x_2956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2956_, 0, v___x_2955_);
v_as_x27_2940_ = v_tail_2946_;
v_b_2941_ = v___x_2956_;
goto _start;
}
}
else
{
lean_object* v_tail_2988_; 
v_tail_2988_ = lean_ctor_get(v_as_x27_2940_, 1);
v_as_x27_2940_ = v_tail_2988_;
goto _start;
}
}
else
{
lean_object* v_tail_2990_; 
v_tail_2990_ = lean_ctor_get(v_as_x27_2940_, 1);
v_as_x27_2940_ = v_tail_2990_;
goto _start;
}
}
else
{
return v_b_2941_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg___boxed(lean_object* v_as_x27_2992_, lean_object* v_b_2993_){
_start:
{
lean_object* v_res_2994_; 
v_res_2994_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v_as_x27_2992_, v_b_2993_);
lean_dec(v_as_x27_2992_);
return v_res_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(lean_object* v_histogram_2995_, lean_object* v_index_2996_, lean_object* v_val_2997_){
_start:
{
lean_object* v___x_2998_; 
v___x_2998_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_histogram_2995_, v_val_2997_);
if (!lean_is_scalar(v___x_2998_))
{
lean_object* v_val_3005_; lean_object* v___x_3007_; uint8_t v_isShared_3008_; uint8_t v_isSharedCheck_3026_; 
v_val_3005_ = lean_ctor_get(v___x_2998_, 0);
v_isSharedCheck_3026_ = !lean_is_exclusive(v___x_2998_);
if (v_isSharedCheck_3026_ == 0)
{
v___x_3007_ = v___x_2998_;
v_isShared_3008_ = v_isSharedCheck_3026_;
goto v_resetjp_3006_;
}
else
{
lean_inc(v_val_3005_);
lean_dec(v___x_2998_);
v___x_3007_ = lean_box(0);
v_isShared_3008_ = v_isSharedCheck_3026_;
goto v_resetjp_3006_;
}
v_resetjp_3006_:
{
lean_object* v_leftCount_3009_; lean_object* v_leftIndex_3010_; lean_object* v___x_3012_; uint8_t v_isShared_3013_; uint8_t v_isSharedCheck_3023_; 
v_leftCount_3009_ = lean_ctor_get(v_val_3005_, 0);
v_leftIndex_3010_ = lean_ctor_get(v_val_3005_, 1);
v_isSharedCheck_3023_ = !lean_is_exclusive(v_val_3005_);
if (v_isSharedCheck_3023_ == 0)
{
lean_object* v_unused_3024_; lean_object* v_unused_3025_; 
v_unused_3024_ = lean_ctor_get(v_val_3005_, 3);
lean_dec(v_unused_3024_);
v_unused_3025_ = lean_ctor_get(v_val_3005_, 2);
lean_dec(v_unused_3025_);
v___x_3012_ = v_val_3005_;
v_isShared_3013_ = v_isSharedCheck_3023_;
goto v_resetjp_3011_;
}
else
{
lean_inc(v_leftIndex_3010_);
lean_inc(v_leftCount_3009_);
lean_dec(v_val_3005_);
v___x_3012_ = lean_box(0);
v_isShared_3013_ = v_isSharedCheck_3023_;
goto v_resetjp_3011_;
}
v_resetjp_3011_:
{
lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3017_; 
v___x_3014_ = lean_unsigned_to_nat(1u);
v___x_3015_ = lean_nat_add(v_leftCount_3009_, v___x_3014_);
if (v_isShared_3008_ == 0)
{
lean_ctor_set(v___x_3007_, 0, v_index_2996_);
v___x_3017_ = v___x_3007_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_index_2996_);
v___x_3017_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
lean_object* v___x_3019_; 
if (v_isShared_3013_ == 0)
{
lean_ctor_set(v___x_3012_, 3, v___x_3017_);
lean_ctor_set(v___x_3012_, 2, v___x_3015_);
v___x_3019_ = v___x_3012_;
goto v_reusejp_3018_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v_leftCount_3009_);
lean_ctor_set(v_reuseFailAlloc_3021_, 1, v_leftIndex_3010_);
lean_ctor_set(v_reuseFailAlloc_3021_, 2, v___x_3015_);
lean_ctor_set(v_reuseFailAlloc_3021_, 3, v___x_3017_);
v___x_3019_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3018_;
}
v_reusejp_3018_:
{
lean_object* v___x_3020_; 
v___x_3020_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_2995_, v_val_2997_, v___x_3019_);
return v___x_3020_;
}
}
}
}
}
else
{
lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; 
v___x_2999_ = lean_unsigned_to_nat(0u);
v___x_3000_ = lean_box(0);
v___x_3001_ = lean_unsigned_to_nat(1u);
v___x_3002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3002_, 0, v_index_2996_);
v___x_3003_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3003_, 0, v___x_2999_);
lean_ctor_set(v___x_3003_, 1, v___x_3000_);
lean_ctor_set(v___x_3003_, 2, v___x_3001_);
lean_ctor_set(v___x_3003_, 3, v___x_3002_);
v___x_3004_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_2995_, v_val_2997_, v___x_3003_);
return v___x_3004_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(lean_object* v_upperBound_3027_, lean_object* v___x_3028_, lean_object* v_fst_3029_, lean_object* v___x_3030_, lean_object* v_a_3031_, lean_object* v_b_3032_){
_start:
{
uint8_t v___x_3033_; 
v___x_3033_ = lean_nat_dec_lt(v_a_3031_, v_upperBound_3027_);
if (v___x_3033_ == 0)
{
lean_dec(v_a_3031_);
return v_b_3032_;
}
else
{
lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; 
v___x_3034_ = l_Subarray_get___redArg(v_fst_3029_, v_a_3031_);
lean_inc(v_a_3031_);
v___x_3035_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(v_b_3032_, v_a_3031_, v___x_3034_);
v___x_3036_ = lean_unsigned_to_nat(1u);
v___x_3037_ = lean_nat_add(v_a_3031_, v___x_3036_);
lean_dec(v_a_3031_);
v_a_3031_ = v___x_3037_;
v_b_3032_ = v___x_3035_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg___boxed(lean_object* v_upperBound_3039_, lean_object* v___x_3040_, lean_object* v_fst_3041_, lean_object* v___x_3042_, lean_object* v_a_3043_, lean_object* v_b_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v_upperBound_3039_, v___x_3040_, v_fst_3041_, v___x_3042_, v_a_3043_, v_b_3044_);
lean_dec(v___x_3042_);
lean_dec_ref(v_fst_3041_);
lean_dec(v___x_3040_);
lean_dec(v_upperBound_3039_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(lean_object* v_a_3046_, lean_object* v_b_3047_){
_start:
{
lean_object* v_array_3048_; lean_object* v_start_3049_; lean_object* v_stop_3050_; lean_object* v___x_3052_; uint8_t v_isShared_3053_; uint8_t v_isSharedCheck_3063_; 
v_array_3048_ = lean_ctor_get(v_a_3046_, 0);
v_start_3049_ = lean_ctor_get(v_a_3046_, 1);
v_stop_3050_ = lean_ctor_get(v_a_3046_, 2);
v_isSharedCheck_3063_ = !lean_is_exclusive(v_a_3046_);
if (v_isSharedCheck_3063_ == 0)
{
v___x_3052_ = v_a_3046_;
v_isShared_3053_ = v_isSharedCheck_3063_;
goto v_resetjp_3051_;
}
else
{
lean_inc(v_stop_3050_);
lean_inc(v_start_3049_);
lean_inc(v_array_3048_);
lean_dec(v_a_3046_);
v___x_3052_ = lean_box(0);
v_isShared_3053_ = v_isSharedCheck_3063_;
goto v_resetjp_3051_;
}
v_resetjp_3051_:
{
uint8_t v___x_3054_; 
v___x_3054_ = lean_nat_dec_lt(v_start_3049_, v_stop_3050_);
if (v___x_3054_ == 0)
{
lean_del_object(v___x_3052_);
lean_dec(v_stop_3050_);
lean_dec(v_start_3049_);
lean_dec_ref(v_array_3048_);
return v_b_3047_;
}
else
{
lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3058_; 
v___x_3055_ = lean_unsigned_to_nat(1u);
v___x_3056_ = lean_nat_add(v_start_3049_, v___x_3055_);
lean_inc_ref(v_array_3048_);
if (v_isShared_3053_ == 0)
{
lean_ctor_set(v___x_3052_, 1, v___x_3056_);
v___x_3058_ = v___x_3052_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v_array_3048_);
lean_ctor_set(v_reuseFailAlloc_3062_, 1, v___x_3056_);
lean_ctor_set(v_reuseFailAlloc_3062_, 2, v_stop_3050_);
v___x_3058_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
lean_object* v___x_3059_; lean_object* v___x_3060_; 
v___x_3059_ = lean_array_fget(v_array_3048_, v_start_3049_);
lean_dec(v_start_3049_);
lean_dec_ref(v_array_3048_);
v___x_3060_ = lean_array_push(v_b_3047_, v___x_3059_);
v_a_3046_ = v___x_3058_;
v_b_3047_ = v___x_3060_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20(lean_object* v_left_3064_, lean_object* v_right_3065_, lean_object* v_i_3066_){
_start:
{
lean_object* v_start_3067_; lean_object* v_stop_3068_; lean_object* v___x_3069_; uint8_t v___x_3083_; 
v_start_3067_ = lean_ctor_get(v_left_3064_, 1);
v_stop_3068_ = lean_ctor_get(v_left_3064_, 2);
v___x_3069_ = lean_nat_sub(v_stop_3068_, v_start_3067_);
v___x_3083_ = lean_nat_dec_lt(v_i_3066_, v___x_3069_);
if (v___x_3083_ == 0)
{
goto v___jp_3070_;
}
else
{
lean_object* v_start_3084_; lean_object* v_stop_3085_; lean_object* v___x_3086_; uint8_t v___x_3087_; 
v_start_3084_ = lean_ctor_get(v_right_3065_, 1);
v_stop_3085_ = lean_ctor_get(v_right_3065_, 2);
v___x_3086_ = lean_nat_sub(v_stop_3085_, v_start_3084_);
v___x_3087_ = lean_nat_dec_lt(v_i_3066_, v___x_3086_);
if (v___x_3087_ == 0)
{
lean_dec(v___x_3086_);
goto v___jp_3070_;
}
else
{
lean_object* v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; uint8_t v___x_3095_; 
v___x_3088_ = lean_nat_sub(v___x_3069_, v_i_3066_);
lean_dec(v___x_3069_);
v___x_3089_ = lean_unsigned_to_nat(1u);
v___x_3090_ = lean_nat_sub(v___x_3088_, v___x_3089_);
v___x_3091_ = l_Subarray_get___redArg(v_left_3064_, v___x_3090_);
lean_dec(v___x_3090_);
v___x_3092_ = lean_nat_sub(v___x_3086_, v_i_3066_);
lean_dec(v___x_3086_);
v___x_3093_ = lean_nat_sub(v___x_3092_, v___x_3089_);
v___x_3094_ = l_Subarray_get___redArg(v_right_3065_, v___x_3093_);
lean_dec(v___x_3093_);
v___x_3095_ = lean_string_dec_eq(v___x_3091_, v___x_3094_);
lean_dec(v___x_3094_);
lean_dec(v___x_3091_);
if (v___x_3095_ == 0)
{
lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; 
lean_dec(v_i_3066_);
lean_inc_ref(v_left_3064_);
v___x_3096_ = l_Subarray_take___redArg(v_left_3064_, v___x_3088_);
v___x_3097_ = l_Subarray_take___redArg(v_right_3065_, v___x_3092_);
lean_dec(v___x_3092_);
v___x_3098_ = l_Subarray_drop___redArg(v_left_3064_, v___x_3088_);
lean_dec(v___x_3088_);
v___x_3099_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_3100_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v___x_3098_, v___x_3099_);
v___x_3101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3101_, 0, v___x_3097_);
lean_ctor_set(v___x_3101_, 1, v___x_3100_);
v___x_3102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3102_, 0, v___x_3096_);
lean_ctor_set(v___x_3102_, 1, v___x_3101_);
return v___x_3102_;
}
else
{
lean_object* v___x_3103_; 
lean_dec(v___x_3092_);
lean_dec(v___x_3088_);
v___x_3103_ = lean_nat_add(v_i_3066_, v___x_3089_);
lean_dec(v_i_3066_);
v_i_3066_ = v___x_3103_;
goto _start;
}
}
}
v___jp_3070_:
{
lean_object* v_start_3071_; lean_object* v_stop_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; 
v_start_3071_ = lean_ctor_get(v_right_3065_, 1);
v_stop_3072_ = lean_ctor_get(v_right_3065_, 2);
v___x_3073_ = lean_nat_sub(v___x_3069_, v_i_3066_);
lean_dec(v___x_3069_);
lean_inc_ref(v_left_3064_);
v___x_3074_ = l_Subarray_take___redArg(v_left_3064_, v___x_3073_);
v___x_3075_ = lean_nat_sub(v_stop_3072_, v_start_3071_);
v___x_3076_ = lean_nat_sub(v___x_3075_, v_i_3066_);
lean_dec(v_i_3066_);
lean_dec(v___x_3075_);
v___x_3077_ = l_Subarray_take___redArg(v_right_3065_, v___x_3076_);
lean_dec(v___x_3076_);
v___x_3078_ = l_Subarray_drop___redArg(v_left_3064_, v___x_3073_);
lean_dec(v___x_3073_);
v___x_3079_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_3080_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v___x_3078_, v___x_3079_);
v___x_3081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3077_);
lean_ctor_set(v___x_3081_, 1, v___x_3080_);
v___x_3082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3082_, 0, v___x_3074_);
lean_ctor_set(v___x_3082_, 1, v___x_3081_);
return v___x_3082_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15(lean_object* v_left_3105_, lean_object* v_right_3106_){
_start:
{
lean_object* v___x_3107_; lean_object* v___x_3108_; 
v___x_3107_ = lean_unsigned_to_nat(0u);
v___x_3108_ = l___private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20(v_left_3105_, v_right_3106_, v___x_3107_);
return v___x_3108_;
}
}
static lean_object* _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0(void){
_start:
{
lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; 
v___x_3109_ = lean_box(0);
v___x_3110_ = lean_unsigned_to_nat(16u);
v___x_3111_ = lean_mk_array(v___x_3110_, v___x_3109_);
return v___x_3111_;
}
}
static lean_object* _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1(void){
_start:
{
lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v_hist_3114_; 
v___x_3112_ = lean_obj_once(&l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0, &l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0_once, _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0);
v___x_3113_ = lean_unsigned_to_nat(0u);
v_hist_3114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_hist_3114_, 0, v___x_3113_);
lean_ctor_set(v_hist_3114_, 1, v___x_3112_);
return v_hist_3114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(lean_object* v_left_3115_, lean_object* v_right_3116_){
_start:
{
lean_object* v___x_3117_; lean_object* v_snd_3118_; lean_object* v_fst_3119_; lean_object* v_fst_3120_; lean_object* v_snd_3121_; lean_object* v___x_3122_; lean_object* v_snd_3123_; lean_object* v_fst_3124_; lean_object* v_fst_3125_; lean_object* v_snd_3126_; lean_object* v_start_3127_; lean_object* v_stop_3128_; lean_object* v___x_3129_; lean_object* v_hist_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v_start_3133_; lean_object* v_stop_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v_buckets_3137_; lean_object* v___x_3138_; lean_object* v___y_3140_; lean_object* v___x_3166_; lean_object* v___x_3167_; uint8_t v___x_3168_; 
v___x_3117_ = l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14(v_left_3115_, v_right_3116_);
v_snd_3118_ = lean_ctor_get(v___x_3117_, 1);
lean_inc(v_snd_3118_);
v_fst_3119_ = lean_ctor_get(v___x_3117_, 0);
lean_inc(v_fst_3119_);
lean_dec_ref(v___x_3117_);
v_fst_3120_ = lean_ctor_get(v_snd_3118_, 0);
lean_inc(v_fst_3120_);
v_snd_3121_ = lean_ctor_get(v_snd_3118_, 1);
lean_inc(v_snd_3121_);
lean_dec(v_snd_3118_);
v___x_3122_ = l_Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15(v_fst_3120_, v_snd_3121_);
v_snd_3123_ = lean_ctor_get(v___x_3122_, 1);
lean_inc(v_snd_3123_);
v_fst_3124_ = lean_ctor_get(v___x_3122_, 0);
lean_inc(v_fst_3124_);
lean_dec_ref(v___x_3122_);
v_fst_3125_ = lean_ctor_get(v_snd_3123_, 0);
lean_inc(v_fst_3125_);
v_snd_3126_ = lean_ctor_get(v_snd_3123_, 1);
lean_inc(v_snd_3126_);
lean_dec(v_snd_3123_);
v_start_3127_ = lean_ctor_get(v_fst_3124_, 1);
v_stop_3128_ = lean_ctor_get(v_fst_3124_, 2);
v___x_3129_ = lean_unsigned_to_nat(0u);
v_hist_3130_ = lean_obj_once(&l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1, &l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1_once, _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1);
v___x_3131_ = lean_nat_sub(v_stop_3128_, v_start_3127_);
v___x_3132_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v___x_3131_, v_fst_3125_, v___x_3131_, v_fst_3124_, v___x_3129_, v_hist_3130_);
v_start_3133_ = lean_ctor_get(v_fst_3125_, 1);
v_stop_3134_ = lean_ctor_get(v_fst_3125_, 2);
v___x_3135_ = lean_nat_sub(v_stop_3134_, v_start_3133_);
v___x_3136_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v___x_3135_, v___x_3135_, v_fst_3125_, v___x_3131_, v___x_3129_, v___x_3132_);
lean_dec(v___x_3131_);
lean_dec(v___x_3135_);
v_buckets_3137_ = lean_ctor_get(v___x_3136_, 1);
lean_inc_ref(v_buckets_3137_);
lean_dec_ref(v___x_3136_);
v___x_3138_ = lean_box(0);
v___x_3166_ = lean_box(0);
v___x_3167_ = lean_array_get_size(v_buckets_3137_);
v___x_3168_ = lean_nat_dec_lt(v___x_3129_, v___x_3167_);
if (v___x_3168_ == 0)
{
lean_dec_ref(v_buckets_3137_);
v___y_3140_ = v___x_3166_;
goto v___jp_3139_;
}
else
{
size_t v___x_3169_; size_t v___x_3170_; lean_object* v___x_3171_; 
v___x_3169_ = lean_usize_of_nat(v___x_3167_);
v___x_3170_ = ((size_t)0ULL);
v___x_3171_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(v_buckets_3137_, v___x_3169_, v___x_3170_, v___x_3166_);
lean_dec_ref(v_buckets_3137_);
v___y_3140_ = v___x_3171_;
goto v___jp_3139_;
}
v___jp_3139_:
{
lean_object* v___x_3141_; 
v___x_3141_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v___y_3140_, v___x_3138_);
lean_dec(v___y_3140_);
if (lean_obj_tag(v___x_3141_) == 1)
{
lean_object* v_val_3142_; lean_object* v_snd_3143_; lean_object* v_snd_3144_; lean_object* v_fst_3145_; lean_object* v_fst_3146_; lean_object* v_snd_3147_; lean_object* v___x_3148_; lean_object* v_fst_3149_; lean_object* v_snd_3150_; lean_object* v___x_3151_; lean_object* v_fst_3152_; lean_object* v_snd_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; 
v_val_3142_ = lean_ctor_get(v___x_3141_, 0);
lean_inc(v_val_3142_);
lean_dec_ref_known(v___x_3141_, 1);
v_snd_3143_ = lean_ctor_get(v_val_3142_, 1);
lean_inc(v_snd_3143_);
lean_dec(v_val_3142_);
v_snd_3144_ = lean_ctor_get(v_snd_3143_, 1);
lean_inc(v_snd_3144_);
v_fst_3145_ = lean_ctor_get(v_snd_3143_, 0);
lean_inc(v_fst_3145_);
lean_dec(v_snd_3143_);
v_fst_3146_ = lean_ctor_get(v_snd_3144_, 0);
lean_inc(v_fst_3146_);
v_snd_3147_ = lean_ctor_get(v_snd_3144_, 1);
lean_inc(v_snd_3147_);
lean_dec(v_snd_3144_);
v___x_3148_ = l_Subarray_split___redArg(v_fst_3124_, v_fst_3146_);
lean_dec(v_fst_3146_);
v_fst_3149_ = lean_ctor_get(v___x_3148_, 0);
lean_inc(v_fst_3149_);
v_snd_3150_ = lean_ctor_get(v___x_3148_, 1);
lean_inc(v_snd_3150_);
lean_dec_ref(v___x_3148_);
v___x_3151_ = l_Subarray_split___redArg(v_fst_3125_, v_snd_3147_);
lean_dec(v_snd_3147_);
v_fst_3152_ = lean_ctor_get(v___x_3151_, 0);
lean_inc(v_fst_3152_);
v_snd_3153_ = lean_ctor_get(v___x_3151_, 1);
lean_inc(v_snd_3153_);
lean_dec_ref(v___x_3151_);
v___x_3154_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v_fst_3149_, v_fst_3152_);
v___x_3155_ = l_Array_append___redArg(v_fst_3119_, v___x_3154_);
lean_dec_ref(v___x_3154_);
v___x_3156_ = lean_unsigned_to_nat(1u);
v___x_3157_ = lean_mk_empty_array_with_capacity(v___x_3156_);
v___x_3158_ = lean_array_push(v___x_3157_, v_fst_3145_);
v___x_3159_ = l_Array_append___redArg(v___x_3155_, v___x_3158_);
lean_dec_ref(v___x_3158_);
v___x_3160_ = l_Subarray_drop___redArg(v_snd_3150_, v___x_3156_);
v___x_3161_ = l_Subarray_drop___redArg(v_snd_3153_, v___x_3156_);
v___x_3162_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v___x_3160_, v___x_3161_);
v___x_3163_ = l_Array_append___redArg(v___x_3159_, v___x_3162_);
lean_dec_ref(v___x_3162_);
v___x_3164_ = l_Array_append___redArg(v___x_3163_, v_snd_3126_);
lean_dec(v_snd_3126_);
return v___x_3164_;
}
else
{
lean_object* v___x_3165_; 
lean_dec(v___x_3141_);
lean_dec(v_fst_3125_);
lean_dec(v_fst_3124_);
v___x_3165_ = l_Array_append___redArg(v_fst_3119_, v_snd_3126_);
lean_dec(v_snd_3126_);
return v___x_3165_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(size_t v_sz_3172_, size_t v_i_3173_, lean_object* v_bs_3174_){
_start:
{
uint8_t v___x_3175_; 
v___x_3175_ = lean_usize_dec_lt(v_i_3173_, v_sz_3172_);
if (v___x_3175_ == 0)
{
return v_bs_3174_;
}
else
{
lean_object* v_v_3176_; lean_object* v___x_3177_; lean_object* v_bs_x27_3178_; uint8_t v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; size_t v___x_3182_; size_t v___x_3183_; lean_object* v___x_3184_; 
v_v_3176_ = lean_array_uget(v_bs_3174_, v_i_3173_);
v___x_3177_ = lean_unsigned_to_nat(0u);
v_bs_x27_3178_ = lean_array_uset(v_bs_3174_, v_i_3173_, v___x_3177_);
v___x_3179_ = 1;
v___x_3180_ = lean_box(v___x_3179_);
v___x_3181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3180_);
lean_ctor_set(v___x_3181_, 1, v_v_3176_);
v___x_3182_ = ((size_t)1ULL);
v___x_3183_ = lean_usize_add(v_i_3173_, v___x_3182_);
v___x_3184_ = lean_array_uset(v_bs_x27_3178_, v_i_3173_, v___x_3181_);
v_i_3173_ = v___x_3183_;
v_bs_3174_ = v___x_3184_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16___boxed(lean_object* v_sz_3186_, lean_object* v_i_3187_, lean_object* v_bs_3188_){
_start:
{
size_t v_sz_boxed_3189_; size_t v_i_boxed_3190_; lean_object* v_res_3191_; 
v_sz_boxed_3189_ = lean_unbox_usize(v_sz_3186_);
lean_dec(v_sz_3186_);
v_i_boxed_3190_ = lean_unbox_usize(v_i_3187_);
lean_dec(v_i_3187_);
v_res_3191_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(v_sz_boxed_3189_, v_i_boxed_3190_, v_bs_3188_);
return v_res_3191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7(lean_object* v_original_3199_, lean_object* v_edited_3200_){
_start:
{
lean_object* v_i_3201_; lean_object* v___x_3202_; uint8_t v___x_3203_; 
v_i_3201_ = lean_unsigned_to_nat(0u);
v___x_3202_ = lean_array_get_size(v_original_3199_);
v___x_3203_ = lean_nat_dec_lt(v_i_3201_, v___x_3202_);
if (v___x_3203_ == 0)
{
size_t v_sz_3204_; size_t v___x_3205_; lean_object* v___x_3206_; 
lean_dec_ref(v_original_3199_);
v_sz_3204_ = lean_array_size(v_edited_3200_);
v___x_3205_ = ((size_t)0ULL);
v___x_3206_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(v_sz_3204_, v___x_3205_, v_edited_3200_);
return v___x_3206_;
}
else
{
lean_object* v___x_3207_; uint8_t v___x_3208_; 
v___x_3207_ = lean_array_get_size(v_edited_3200_);
v___x_3208_ = lean_nat_dec_lt(v_i_3201_, v___x_3207_);
if (v___x_3208_ == 0)
{
size_t v_sz_3209_; size_t v___x_3210_; lean_object* v___x_3211_; 
lean_dec_ref(v_edited_3200_);
v_sz_3209_ = lean_array_size(v_original_3199_);
v___x_3210_ = ((size_t)0ULL);
v___x_3211_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(v_sz_3209_, v___x_3210_, v_original_3199_);
return v___x_3211_;
}
else
{
lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v_ds_3214_; lean_object* v___x_3215_; size_t v_sz_3216_; size_t v___x_3217_; lean_object* v___x_3218_; lean_object* v_snd_3219_; lean_object* v_fst_3220_; lean_object* v_fst_3221_; lean_object* v_snd_3222_; lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3241_; 
lean_inc_ref(v_original_3199_);
v___x_3212_ = l_Array_toSubarray___redArg(v_original_3199_, v_i_3201_, v___x_3202_);
lean_inc_ref(v_edited_3200_);
v___x_3213_ = l_Array_toSubarray___redArg(v_edited_3200_, v_i_3201_, v___x_3207_);
v_ds_3214_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v___x_3212_, v___x_3213_);
v___x_3215_ = ((lean_object*)(l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__2));
v_sz_3216_ = lean_array_size(v_ds_3214_);
v___x_3217_ = ((size_t)0ULL);
v___x_3218_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(v___x_3207_, v_edited_3200_, v___x_3202_, v_original_3199_, v_ds_3214_, v_sz_3216_, v___x_3217_, v___x_3215_);
lean_dec_ref(v_ds_3214_);
v_snd_3219_ = lean_ctor_get(v___x_3218_, 1);
lean_inc(v_snd_3219_);
v_fst_3220_ = lean_ctor_get(v___x_3218_, 0);
lean_inc(v_fst_3220_);
lean_dec_ref(v___x_3218_);
v_fst_3221_ = lean_ctor_get(v_snd_3219_, 0);
v_snd_3222_ = lean_ctor_get(v_snd_3219_, 1);
v_isSharedCheck_3241_ = !lean_is_exclusive(v_snd_3219_);
if (v_isSharedCheck_3241_ == 0)
{
v___x_3224_ = v_snd_3219_;
v_isShared_3225_ = v_isSharedCheck_3241_;
goto v_resetjp_3223_;
}
else
{
lean_inc(v_snd_3222_);
lean_inc(v_fst_3221_);
lean_dec(v_snd_3219_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3241_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
lean_object* v___x_3227_; 
if (v_isShared_3225_ == 0)
{
lean_ctor_set(v___x_3224_, 1, v_fst_3221_);
lean_ctor_set(v___x_3224_, 0, v_fst_3220_);
v___x_3227_ = v___x_3224_;
goto v_reusejp_3226_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v_fst_3220_);
lean_ctor_set(v_reuseFailAlloc_3240_, 1, v_fst_3221_);
v___x_3227_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3226_;
}
v_reusejp_3226_:
{
lean_object* v___x_3228_; lean_object* v_fst_3229_; lean_object* v___x_3231_; uint8_t v_isShared_3232_; uint8_t v_isSharedCheck_3238_; 
v___x_3228_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_3202_, v_original_3199_, v___x_3227_);
lean_dec_ref(v_original_3199_);
v_fst_3229_ = lean_ctor_get(v___x_3228_, 0);
v_isSharedCheck_3238_ = !lean_is_exclusive(v___x_3228_);
if (v_isSharedCheck_3238_ == 0)
{
lean_object* v_unused_3239_; 
v_unused_3239_ = lean_ctor_get(v___x_3228_, 1);
lean_dec(v_unused_3239_);
v___x_3231_ = v___x_3228_;
v_isShared_3232_ = v_isSharedCheck_3238_;
goto v_resetjp_3230_;
}
else
{
lean_inc(v_fst_3229_);
lean_dec(v___x_3228_);
v___x_3231_ = lean_box(0);
v_isShared_3232_ = v_isSharedCheck_3238_;
goto v_resetjp_3230_;
}
v_resetjp_3230_:
{
lean_object* v___x_3234_; 
if (v_isShared_3232_ == 0)
{
lean_ctor_set(v___x_3231_, 1, v_snd_3222_);
v___x_3234_ = v___x_3231_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3237_; 
v_reuseFailAlloc_3237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3237_, 0, v_fst_3229_);
lean_ctor_set(v_reuseFailAlloc_3237_, 1, v_snd_3222_);
v___x_3234_ = v_reuseFailAlloc_3237_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
lean_object* v___x_3235_; lean_object* v_fst_3236_; 
v___x_3235_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_3207_, v_edited_3200_, v___x_3234_);
lean_dec_ref(v_edited_3200_);
v_fst_3236_ = lean_ctor_get(v___x_3235_, 0);
lean_inc(v_fst_3236_);
lean_dec_ref(v___x_3235_);
return v_fst_3236_;
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(lean_object* v___y_3242_, lean_object* v_x_3243_, lean_object* v_x_3244_){
_start:
{
if (!lean_is_scalar(v_x_3243_))
{
lean_object* v_head_3248_; lean_object* v_tail_3249_; lean_object* v___x_3251_; uint8_t v_isShared_3252_; uint8_t v_isSharedCheck_3259_; 
v_head_3248_ = lean_ctor_get(v_x_3243_, 0);
v_tail_3249_ = lean_ctor_get(v_x_3243_, 1);
v_isSharedCheck_3259_ = !lean_is_exclusive(v_x_3243_);
if (v_isSharedCheck_3259_ == 0)
{
v___x_3251_ = v_x_3243_;
v_isShared_3252_ = v_isSharedCheck_3259_;
goto v_resetjp_3250_;
}
else
{
lean_inc(v_tail_3249_);
lean_inc(v_head_3248_);
lean_dec(v_x_3243_);
v___x_3251_ = lean_box(0);
v_isShared_3252_ = v_isSharedCheck_3259_;
goto v_resetjp_3250_;
}
v_resetjp_3250_:
{
lean_object* v___x_3253_; lean_object* v___x_3255_; 
v___x_3253_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString(v_head_3248_, v___y_3242_);
if (v_isShared_3252_ == 0)
{
lean_ctor_set(v___x_3251_, 1, v_x_3244_);
lean_ctor_set(v___x_3251_, 0, v___x_3253_);
v___x_3255_ = v___x_3251_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3253_);
lean_ctor_set(v_reuseFailAlloc_3258_, 1, v_x_3244_);
v___x_3255_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
v_x_3243_ = v_tail_3249_;
v_x_3244_ = v___x_3255_;
goto _start;
}
}
}
else
{
lean_object* v___x_3246_; uint8_t v_tag_3247_; 
v___x_3246_ = l_List_reverse___redArg(v_x_3244_);
v_tag_3247_ = 0;
struct lean_results_1 _res = {v___x_3246_, v_tag_3247_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg___boxed(lean_object* v___y_3260_, lean_object* v_x_3261_, lean_object* v_x_3262_, lean_object* v___y_3263_){
_start:
{
lean_object* v_res_3264_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3260_, v_x_3261_, v_x_3262_);
v_res_3264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3264_, 0, _res.v0);
}
lean_dec(v___y_3260_);
return v_res_3264_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3(void){
_start:
{
lean_object* v___x_3270_; lean_object* v___x_3271_; 
v___x_3270_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__2));
v___x_3271_ = l_Lean_stringToMessageData(v___x_3270_);
return v___x_3271_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5(void){
_start:
{
lean_object* v___x_3273_; lean_object* v___x_3274_; 
v___x_3273_ = l_Lean_MessageLog_empty;
v___x_3274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3274_, 0, v___x_3273_);
lean_ctor_set(v___x_3274_, 1, v___x_3273_);
return v___x_3274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs(lean_object* v_x_3281_, lean_object* v_a_3282_, lean_object* v_a_3283_){
_start:
{
lean_object* v___x_3285_; uint8_t v___x_3286_; 
v___x_3285_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1));
lean_inc(v_x_3281_);
v___x_3286_ = l_Lean_Syntax_isOfKind(v_x_3281_, v___x_3285_);
if (v___x_3286_ == 0)
{
lean_dec(v_x_3281_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
else
{
lean_object* v___x_3289_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3313_; lean_object* v___y_3314_; lean_object* v___y_3315_; lean_object* v___y_3316_; lean_object* v___y_3317_; uint8_t v___y_3318_; lean_object* v___y_3383_; lean_object* v___y_3384_; lean_object* v___y_3385_; uint8_t v___y_3386_; uint8_t v___y_3387_; lean_object* v___y_3388_; lean_object* v___y_3389_; lean_object* v___y_3390_; uint8_t v___y_3391_; lean_object* v___y_3392_; lean_object* v___y_3393_; lean_object* v___y_3394_; lean_object* v___y_3424_; lean_object* v___y_3425_; lean_object* v___y_3426_; lean_object* v___y_3427_; lean_object* v___y_3428_; lean_object* v___y_3429_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3477_; lean_object* v___y_3478_; lean_object* v___y_3479_; lean_object* v_dc_x3f_3486_; lean_object* v___y_3487_; lean_object* v___y_3488_; lean_object* v___x_3505_; lean_object* v___x_3506_; uint8_t v___x_3507_; 
v___x_3289_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_3505_ = lean_unsigned_to_nat(0u);
v___x_3506_ = l_Lean_Syntax_getArg(v_x_3281_, v___x_3505_);
v___x_3507_ = l_Lean_Syntax_isNone(v___x_3506_);
if (v___x_3507_ == 0)
{
lean_object* v___x_3508_; uint8_t v___x_3509_; 
v___x_3508_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3506_);
v___x_3509_ = l_Lean_Syntax_matchesNull(v___x_3506_, v___x_3508_);
if (v___x_3509_ == 0)
{
lean_dec(v___x_3506_);
lean_dec(v_x_3281_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
else
{
lean_object* v_dc_x3f_3512_; lean_object* v___x_3513_; uint8_t v___x_3514_; 
v_dc_x3f_3512_ = l_Lean_Syntax_getArg(v___x_3506_, v___x_3505_);
lean_dec(v___x_3506_);
v___x_3513_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7));
lean_inc(v_dc_x3f_3512_);
v___x_3514_ = l_Lean_Syntax_isOfKind(v_dc_x3f_3512_, v___x_3513_);
if (v___x_3514_ == 0)
{
lean_dec(v_dc_x3f_3512_);
lean_dec(v_x_3281_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
else
{
lean_object* v___x_3517_; 
v___x_3517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3517_, 0, v_dc_x3f_3512_);
v_dc_x3f_3486_ = v___x_3517_;
v___y_3487_ = v_a_3282_;
v___y_3488_ = v_a_3283_;
goto v___jp_3485_;
}
}
}
else
{
lean_object* v___x_3518_; 
lean_dec(v___x_3506_);
v___x_3518_ = lean_box(0);
v_dc_x3f_3486_ = v___x_3518_;
v___y_3487_ = v_a_3282_;
v___y_3488_ = v_a_3283_;
goto v___jp_3485_;
}
v___jp_3290_:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___y_3299_; uint8_t v___y_3300_; 
v___x_3296_ = lean_obj_once(&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3, &l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3_once, _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3);
v___x_3297_ = l_Lean_stringToMessageData(v___y_3295_);
v___x_3298_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3298_, 0, v___x_3296_);
lean_ctor_set(v___x_3298_, 1, v___x_3297_);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(v___y_3293_, v___x_3298_, v___y_3292_, v___y_3291_);
v___y_3299_ = _res.v0;
v___y_3300_ = _res.v1;
}
lean_dec(v___y_3293_);
if (v___y_3300_ == 0)
{
lean_object* v___y_3301_; uint8_t v___y_3302_; 
lean_dec(v___y_3299_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_3292_);
v___y_3301_ = _res.v0;
v___y_3302_ = _res.v1;
}
if (v___y_3302_ == 0)
{
lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3303_, 0, v___x_3289_);
lean_ctor_set(v___x_3303_, 1, v___y_3294_);
v___x_3304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3304_, 0, v___y_3301_);
lean_ctor_set(v___x_3304_, 1, v___x_3303_);
v___x_3305_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v___x_3305_, 0, v___x_3304_);
return l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(v___x_3305_, v___y_3292_, v___y_3291_);
}
else
{
uint8_t v_tag_3308_; 
lean_dec_ref(v___y_3294_);
v_tag_3308_ = 1;
struct lean_results_1 _res = {v___y_3301_, v_tag_3308_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3294_);
struct lean_results_1 _res = {v___y_3299_, v___y_3300_};
return _res;
}
}
v___jp_3309_:
{
if (v___y_3318_ == 0)
{
lean_object* v___x_3319_; lean_object* v_env_3320_; lean_object* v_scopes_3321_; lean_object* v_usedQuotCtxts_3322_; lean_object* v_nextMacroScope_3323_; lean_object* v_maxRecDepth_3324_; lean_object* v_ngen_3325_; lean_object* v_auxDeclNGen_3326_; lean_object* v_infoState_3327_; lean_object* v_traceState_3328_; lean_object* v_snapshotTasks_3329_; lean_object* v_prevLinterStates_3330_; lean_object* v_codeQualityEntryTasks_3331_; lean_object* v___x_3333_; uint8_t v_isShared_3334_; uint8_t v_isSharedCheck_3356_; 
lean_dec(v___y_3313_);
v___x_3319_ = lean_st_ref_take(v___y_3310_);
v_env_3320_ = lean_ctor_get(v___x_3319_, 0);
v_scopes_3321_ = lean_ctor_get(v___x_3319_, 2);
v_usedQuotCtxts_3322_ = lean_ctor_get(v___x_3319_, 3);
v_nextMacroScope_3323_ = lean_ctor_get(v___x_3319_, 4);
v_maxRecDepth_3324_ = lean_ctor_get(v___x_3319_, 5);
v_ngen_3325_ = lean_ctor_get(v___x_3319_, 6);
v_auxDeclNGen_3326_ = lean_ctor_get(v___x_3319_, 7);
v_infoState_3327_ = lean_ctor_get(v___x_3319_, 8);
v_traceState_3328_ = lean_ctor_get(v___x_3319_, 9);
v_snapshotTasks_3329_ = lean_ctor_get(v___x_3319_, 10);
v_prevLinterStates_3330_ = lean_ctor_get(v___x_3319_, 11);
v_codeQualityEntryTasks_3331_ = lean_ctor_get(v___x_3319_, 12);
v_isSharedCheck_3356_ = !lean_is_exclusive(v___x_3319_);
if (v_isSharedCheck_3356_ == 0)
{
lean_object* v_unused_3357_; 
v_unused_3357_ = lean_ctor_get(v___x_3319_, 1);
lean_dec(v_unused_3357_);
v___x_3333_ = v___x_3319_;
v_isShared_3334_ = v_isSharedCheck_3356_;
goto v_resetjp_3332_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3331_);
lean_inc(v_prevLinterStates_3330_);
lean_inc(v_snapshotTasks_3329_);
lean_inc(v_traceState_3328_);
lean_inc(v_infoState_3327_);
lean_inc(v_auxDeclNGen_3326_);
lean_inc(v_ngen_3325_);
lean_inc(v_maxRecDepth_3324_);
lean_inc(v_nextMacroScope_3323_);
lean_inc(v_usedQuotCtxts_3322_);
lean_inc(v_scopes_3321_);
lean_inc(v_env_3320_);
lean_dec(v___x_3319_);
v___x_3333_ = lean_box(0);
v_isShared_3334_ = v_isSharedCheck_3356_;
goto v_resetjp_3332_;
}
v_resetjp_3332_:
{
lean_object* v___x_3336_; 
if (v_isShared_3334_ == 0)
{
lean_ctor_set(v___x_3333_, 1, v___y_3316_);
v___x_3336_ = v___x_3333_;
goto v_reusejp_3335_;
}
else
{
lean_object* v_reuseFailAlloc_3355_; 
v_reuseFailAlloc_3355_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3355_, 0, v_env_3320_);
lean_ctor_set(v_reuseFailAlloc_3355_, 1, v___y_3316_);
lean_ctor_set(v_reuseFailAlloc_3355_, 2, v_scopes_3321_);
lean_ctor_set(v_reuseFailAlloc_3355_, 3, v_usedQuotCtxts_3322_);
lean_ctor_set(v_reuseFailAlloc_3355_, 4, v_nextMacroScope_3323_);
lean_ctor_set(v_reuseFailAlloc_3355_, 5, v_maxRecDepth_3324_);
lean_ctor_set(v_reuseFailAlloc_3355_, 6, v_ngen_3325_);
lean_ctor_set(v_reuseFailAlloc_3355_, 7, v_auxDeclNGen_3326_);
lean_ctor_set(v_reuseFailAlloc_3355_, 8, v_infoState_3327_);
lean_ctor_set(v_reuseFailAlloc_3355_, 9, v_traceState_3328_);
lean_ctor_set(v_reuseFailAlloc_3355_, 10, v_snapshotTasks_3329_);
lean_ctor_set(v_reuseFailAlloc_3355_, 11, v_prevLinterStates_3330_);
lean_ctor_set(v_reuseFailAlloc_3355_, 12, v_codeQualityEntryTasks_3331_);
v___x_3336_ = v_reuseFailAlloc_3355_;
goto v_reusejp_3335_;
}
v_reusejp_3335_:
{
lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v_scopes_3340_; lean_object* v___x_3341_; lean_object* v_opts_3342_; lean_object* v___x_3343_; uint8_t v___x_3344_; 
v___x_3337_ = lean_st_ref_put(v___y_3310_, v___x_3336_);
v___x_3338_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3339_ = lean_st_ref_get(v___y_3310_);
v_scopes_3340_ = lean_ctor_get(v___x_3339_, 2);
lean_inc(v_scopes_3340_);
lean_dec(v___x_3339_);
v___x_3341_ = l_List_head_x21___redArg(v___x_3338_, v_scopes_3340_);
lean_dec(v_scopes_3340_);
v_opts_3342_ = lean_ctor_get(v___x_3341_, 1);
lean_inc_ref(v_opts_3342_);
lean_dec(v___x_3341_);
v___x_3343_ = l_Lean_guard__msgs_diff;
v___x_3344_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_3342_, v___x_3343_);
lean_dec_ref(v_opts_3342_);
if (v___x_3344_ == 0)
{
lean_dec(v___y_3315_);
lean_dec_ref(v___y_3311_);
lean_inc_ref(v___y_3317_);
v___y_3291_ = v___y_3310_;
v___y_3292_ = v___y_3312_;
v___y_3293_ = v___y_3314_;
v___y_3294_ = v___y_3317_;
v___y_3295_ = v___y_3317_;
goto v___jp_3290_;
}
else
{
lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; 
v___x_3345_ = lean_string_utf8_byte_size(v___y_3311_);
lean_inc(v___y_3315_);
lean_inc_ref(v___y_3311_);
v___x_3346_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3346_, 0, v___y_3311_);
lean_ctor_set(v___x_3346_, 1, v___y_3315_);
lean_ctor_set(v___x_3346_, 2, v___x_3345_);
v___x_3347_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0);
v___x_3348_ = lean_mk_empty_array_with_capacity(v___y_3315_);
lean_inc_ref(v___x_3348_);
v___x_3349_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___y_3311_, v___x_3346_, v___x_3345_, v___x_3347_, v___x_3348_);
lean_dec_ref_known(v___x_3346_, 3);
v___x_3350_ = lean_string_utf8_byte_size(v___y_3317_);
lean_inc_ref_n(v___y_3317_, 2);
v___x_3351_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3351_, 0, v___y_3317_);
lean_ctor_set(v___x_3351_, 1, v___y_3315_);
lean_ctor_set(v___x_3351_, 2, v___x_3350_);
v___x_3352_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___y_3317_, v___x_3351_, v___x_3350_, v___x_3347_, v___x_3348_);
lean_dec_ref_known(v___x_3351_, 3);
v___x_3353_ = l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7(v___x_3349_, v___x_3352_);
v___x_3354_ = l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(v___x_3353_);
lean_dec_ref(v___x_3353_);
v___y_3291_ = v___y_3310_;
v___y_3292_ = v___y_3312_;
v___y_3293_ = v___y_3314_;
v___y_3294_ = v___y_3317_;
v___y_3295_ = v___x_3354_;
goto v___jp_3290_;
}
}
}
}
else
{
lean_object* v___x_3358_; lean_object* v_env_3359_; lean_object* v_scopes_3360_; lean_object* v_usedQuotCtxts_3361_; lean_object* v_nextMacroScope_3362_; lean_object* v_maxRecDepth_3363_; lean_object* v_ngen_3364_; lean_object* v_auxDeclNGen_3365_; lean_object* v_infoState_3366_; lean_object* v_traceState_3367_; lean_object* v_snapshotTasks_3368_; lean_object* v_prevLinterStates_3369_; lean_object* v_codeQualityEntryTasks_3370_; lean_object* v___x_3372_; uint8_t v_isShared_3373_; uint8_t v_isSharedCheck_3380_; 
lean_dec_ref(v___y_3317_);
lean_dec_ref(v___y_3316_);
lean_dec(v___y_3315_);
lean_dec(v___y_3314_);
lean_dec_ref(v___y_3311_);
v___x_3358_ = lean_st_ref_take(v___y_3310_);
v_env_3359_ = lean_ctor_get(v___x_3358_, 0);
v_scopes_3360_ = lean_ctor_get(v___x_3358_, 2);
v_usedQuotCtxts_3361_ = lean_ctor_get(v___x_3358_, 3);
v_nextMacroScope_3362_ = lean_ctor_get(v___x_3358_, 4);
v_maxRecDepth_3363_ = lean_ctor_get(v___x_3358_, 5);
v_ngen_3364_ = lean_ctor_get(v___x_3358_, 6);
v_auxDeclNGen_3365_ = lean_ctor_get(v___x_3358_, 7);
v_infoState_3366_ = lean_ctor_get(v___x_3358_, 8);
v_traceState_3367_ = lean_ctor_get(v___x_3358_, 9);
v_snapshotTasks_3368_ = lean_ctor_get(v___x_3358_, 10);
v_prevLinterStates_3369_ = lean_ctor_get(v___x_3358_, 11);
v_codeQualityEntryTasks_3370_ = lean_ctor_get(v___x_3358_, 12);
v_isSharedCheck_3380_ = !lean_is_exclusive(v___x_3358_);
if (v_isSharedCheck_3380_ == 0)
{
lean_object* v_unused_3381_; 
v_unused_3381_ = lean_ctor_get(v___x_3358_, 1);
lean_dec(v_unused_3381_);
v___x_3372_ = v___x_3358_;
v_isShared_3373_ = v_isSharedCheck_3380_;
goto v_resetjp_3371_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3370_);
lean_inc(v_prevLinterStates_3369_);
lean_inc(v_snapshotTasks_3368_);
lean_inc(v_traceState_3367_);
lean_inc(v_infoState_3366_);
lean_inc(v_auxDeclNGen_3365_);
lean_inc(v_ngen_3364_);
lean_inc(v_maxRecDepth_3363_);
lean_inc(v_nextMacroScope_3362_);
lean_inc(v_usedQuotCtxts_3361_);
lean_inc(v_scopes_3360_);
lean_inc(v_env_3359_);
lean_dec(v___x_3358_);
v___x_3372_ = lean_box(0);
v_isShared_3373_ = v_isSharedCheck_3380_;
goto v_resetjp_3371_;
}
v_resetjp_3371_:
{
lean_object* v___x_3374_; lean_object* v___x_3376_; 
v___x_3374_ = lean_box(0);
if (v_isShared_3373_ == 0)
{
lean_ctor_set(v___x_3372_, 1, v___y_3313_);
v___x_3376_ = v___x_3372_;
goto v_reusejp_3375_;
}
else
{
lean_object* v_reuseFailAlloc_3379_; 
v_reuseFailAlloc_3379_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3379_, 0, v_env_3359_);
lean_ctor_set(v_reuseFailAlloc_3379_, 1, v___y_3313_);
lean_ctor_set(v_reuseFailAlloc_3379_, 2, v_scopes_3360_);
lean_ctor_set(v_reuseFailAlloc_3379_, 3, v_usedQuotCtxts_3361_);
lean_ctor_set(v_reuseFailAlloc_3379_, 4, v_nextMacroScope_3362_);
lean_ctor_set(v_reuseFailAlloc_3379_, 5, v_maxRecDepth_3363_);
lean_ctor_set(v_reuseFailAlloc_3379_, 6, v_ngen_3364_);
lean_ctor_set(v_reuseFailAlloc_3379_, 7, v_auxDeclNGen_3365_);
lean_ctor_set(v_reuseFailAlloc_3379_, 8, v_infoState_3366_);
lean_ctor_set(v_reuseFailAlloc_3379_, 9, v_traceState_3367_);
lean_ctor_set(v_reuseFailAlloc_3379_, 10, v_snapshotTasks_3368_);
lean_ctor_set(v_reuseFailAlloc_3379_, 11, v_prevLinterStates_3369_);
lean_ctor_set(v_reuseFailAlloc_3379_, 12, v_codeQualityEntryTasks_3370_);
v___x_3376_ = v_reuseFailAlloc_3379_;
goto v_reusejp_3375_;
}
v_reusejp_3375_:
{
lean_object* v___x_3377_; uint8_t v_tag_3378_; 
v___x_3377_ = lean_st_ref_put(v___y_3310_, v___x_3376_);
v_tag_3378_ = 0;
struct lean_results_1 _res = {v___x_3374_, v_tag_3378_};
return _res;
}
}
}
}
v___jp_3382_:
{
lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___y_3397_; uint8_t v___y_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v_str_3405_; lean_object* v_startInclusive_3406_; lean_object* v_endExclusive_3407_; lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3422_; 
v___x_3395_ = l_Lean_MessageLog_toList(v___y_3392_);
lean_dec(v___y_3392_);
v___x_3396_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3394_, v___x_3395_, v___x_3396_);
v___y_3397_ = _res.v0;
v___y_3398_ = _res.v1;
}
lean_dec(v___y_3394_);
v___x_3399_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(v___y_3386_, v___y_3397_);
v___x_3400_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__4));
v___x_3401_ = l_String_intercalate(v___x_3400_, v___x_3399_);
v___x_3402_ = lean_string_utf8_byte_size(v___x_3401_);
lean_inc(v___y_3390_);
v___x_3403_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3403_, 0, v___x_3401_);
lean_ctor_set(v___x_3403_, 1, v___y_3390_);
lean_ctor_set(v___x_3403_, 2, v___x_3402_);
v___x_3404_ = l_String_Slice_trimAscii(v___x_3403_);
v_str_3405_ = lean_ctor_get(v___x_3404_, 0);
v_startInclusive_3406_ = lean_ctor_get(v___x_3404_, 1);
v_endExclusive_3407_ = lean_ctor_get(v___x_3404_, 2);
v_isSharedCheck_3422_ = !lean_is_exclusive(v___x_3404_);
if (v_isSharedCheck_3422_ == 0)
{
v___x_3409_ = v___x_3404_;
v_isShared_3410_ = v_isSharedCheck_3422_;
goto v_resetjp_3408_;
}
else
{
lean_inc(v_endExclusive_3407_);
lean_inc(v_startInclusive_3406_);
lean_inc(v_str_3405_);
lean_dec(v___x_3404_);
v___x_3409_ = lean_box(0);
v_isShared_3410_ = v_isSharedCheck_3422_;
goto v_resetjp_3408_;
}
v_resetjp_3408_:
{
lean_object* v___x_3411_; 
v___x_3411_ = lean_string_utf8_extract_fast(v_str_3405_, v_startInclusive_3406_, v_endExclusive_3407_);
lean_dec(v_endExclusive_3407_);
lean_dec(v_startInclusive_3406_);
lean_dec_ref(v_str_3405_);
if (v___y_3387_ == 0)
{
lean_object* v___x_3412_; lean_object* v___x_3413_; uint8_t v___x_3414_; 
lean_del_object(v___x_3409_);
lean_inc_ref(v___y_3384_);
v___x_3412_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3391_, v___y_3384_);
lean_inc_ref(v___x_3411_);
v___x_3413_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3391_, v___x_3411_);
v___x_3414_ = lean_string_dec_eq(v___x_3412_, v___x_3413_);
lean_dec_ref(v___x_3413_);
lean_dec_ref(v___x_3412_);
v___y_3310_ = v___y_3383_;
v___y_3311_ = v___y_3384_;
v___y_3312_ = v___y_3385_;
v___y_3313_ = v___y_3389_;
v___y_3314_ = v___y_3388_;
v___y_3315_ = v___y_3390_;
v___y_3316_ = v___y_3393_;
v___y_3317_ = v___x_3411_;
v___y_3318_ = v___x_3414_;
goto v___jp_3309_;
}
else
{
lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3419_; 
lean_inc_ref(v___x_3411_);
v___x_3415_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3391_, v___x_3411_);
lean_inc_ref(v___y_3384_);
v___x_3416_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3391_, v___y_3384_);
v___x_3417_ = lean_string_utf8_byte_size(v___x_3415_);
lean_inc(v___y_3390_);
if (v_isShared_3410_ == 0)
{
lean_ctor_set(v___x_3409_, 2, v___x_3417_);
lean_ctor_set(v___x_3409_, 1, v___y_3390_);
lean_ctor_set(v___x_3409_, 0, v___x_3415_);
v___x_3419_ = v___x_3409_;
goto v_reusejp_3418_;
}
else
{
lean_object* v_reuseFailAlloc_3421_; 
v_reuseFailAlloc_3421_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3421_, 0, v___x_3415_);
lean_ctor_set(v_reuseFailAlloc_3421_, 1, v___y_3390_);
lean_ctor_set(v_reuseFailAlloc_3421_, 2, v___x_3417_);
v___x_3419_ = v_reuseFailAlloc_3421_;
goto v_reusejp_3418_;
}
v_reusejp_3418_:
{
uint8_t v___x_3420_; 
v___x_3420_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(v___x_3416_, v___x_3419_);
lean_dec_ref(v___x_3419_);
v___y_3310_ = v___y_3383_;
v___y_3311_ = v___y_3384_;
v___y_3312_ = v___y_3385_;
v___y_3313_ = v___y_3389_;
v___y_3314_ = v___y_3388_;
v___y_3315_ = v___y_3390_;
v___y_3316_ = v___y_3393_;
v___y_3317_ = v___x_3411_;
v___y_3318_ = v___x_3420_;
goto v___jp_3309_;
}
}
}
}
v___jp_3423_:
{
lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v_str_3434_; lean_object* v_startInclusive_3435_; lean_object* v_endExclusive_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___y_3439_; uint8_t v___y_3440_; 
v___x_3430_ = lean_unsigned_to_nat(0u);
v___x_3431_ = lean_string_utf8_byte_size(v___y_3429_);
v___x_3432_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3432_, 0, v___y_3429_);
lean_ctor_set(v___x_3432_, 1, v___x_3430_);
lean_ctor_set(v___x_3432_, 2, v___x_3431_);
v___x_3433_ = l_String_Slice_trimAscii(v___x_3432_);
v_str_3434_ = lean_ctor_get(v___x_3433_, 0);
lean_inc_ref(v_str_3434_);
v_startInclusive_3435_ = lean_ctor_get(v___x_3433_, 1);
lean_inc(v_startInclusive_3435_);
v_endExclusive_3436_ = lean_ctor_get(v___x_3433_, 2);
lean_inc(v_endExclusive_3436_);
lean_dec_ref(v___x_3433_);
v___x_3437_ = lean_string_utf8_extract_fast(v_str_3434_, v_startInclusive_3435_, v_endExclusive_3436_);
lean_dec(v_endExclusive_3436_);
lean_dec(v_startInclusive_3435_);
lean_dec_ref(v_str_3434_);
v___x_3438_ = l_Lean_Elab_Tactic_GuardMsgs_removeTrailingWhitespaceMarker(v___x_3437_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(v___y_3424_, v___y_3427_, v___y_3425_);
v___y_3439_ = _res.v0;
v___y_3440_ = _res.v1;
}
if (v___y_3440_ == 0)
{
lean_object* v_filterFn_3441_; uint8_t v_whitespace_3442_; uint8_t v_ordering_3443_; uint8_t v_reportPositions_3444_; uint8_t v_substring_3445_; lean_object* v___y_3446_; uint8_t v___y_3447_; 
v_filterFn_3441_ = lean_ctor_get(v___y_3439_, 0);
lean_inc_ref(v_filterFn_3441_);
v_whitespace_3442_ = lean_ctor_get_uint8(v___y_3439_, sizeof(void*)*1);
v_ordering_3443_ = lean_ctor_get_uint8(v___y_3439_, sizeof(void*)*1 + 1);
v_reportPositions_3444_ = lean_ctor_get_uint8(v___y_3439_, sizeof(void*)*1 + 2);
v_substring_3445_ = lean_ctor_get_uint8(v___y_3439_, sizeof(void*)*1 + 3);
lean_dec(v___y_3439_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v___y_3426_, v___y_3427_, v___y_3425_);
v___y_3446_ = _res.v0;
v___y_3447_ = _res.v1;
}
if (v___y_3447_ == 0)
{
lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___y_3450_; uint8_t v___y_3451_; 
v___x_3448_ = l_Lean_MessageLog_toList(v___y_3446_);
v___x_3449_ = lean_obj_once(&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5, &l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5_once, _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_3441_, v___x_3448_, v___x_3449_);
v___y_3450_ = _res.v0;
v___y_3451_ = _res.v1;
}
lean_dec(v___x_3448_);
if (v_reportPositions_3444_ == 0)
{
lean_object* v_fst_3452_; lean_object* v_snd_3453_; lean_object* v___x_3454_; 
v_fst_3452_ = lean_ctor_get(v___y_3450_, 0);
lean_inc(v_fst_3452_);
v_snd_3453_ = lean_ctor_get(v___y_3450_, 1);
lean_inc(v_snd_3453_);
lean_dec(v___y_3450_);
v___x_3454_ = lean_box(0);
v___y_3383_ = v___y_3425_;
v___y_3384_ = v___x_3438_;
v___y_3385_ = v___y_3427_;
v___y_3386_ = v_ordering_3443_;
v___y_3387_ = v_substring_3445_;
v___y_3388_ = v___y_3428_;
v___y_3389_ = v_snd_3453_;
v___y_3390_ = v___x_3430_;
v___y_3391_ = v_whitespace_3442_;
v___y_3392_ = v_fst_3452_;
v___y_3393_ = v___y_3446_;
v___y_3394_ = v___x_3454_;
goto v___jp_3382_;
}
else
{
lean_object* v_fst_3455_; lean_object* v_snd_3456_; uint8_t v___x_3457_; lean_object* v___x_3458_; 
v_fst_3455_ = lean_ctor_get(v___y_3450_, 0);
lean_inc(v_fst_3455_);
v_snd_3456_ = lean_ctor_get(v___y_3450_, 1);
lean_inc(v_snd_3456_);
lean_dec(v___y_3450_);
v___x_3457_ = 0;
v___x_3458_ = l_Lean_Syntax_getPos_x3f(v___y_3428_, v___x_3457_);
if (!lean_is_scalar(v___x_3458_))
{
lean_object* v_val_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3470_; 
v_val_3460_ = lean_ctor_get(v___x_3458_, 0);
v_isSharedCheck_3470_ = !lean_is_exclusive(v___x_3458_);
if (v_isSharedCheck_3470_ == 0)
{
v___x_3462_ = v___x_3458_;
v_isShared_3463_ = v_isSharedCheck_3470_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_val_3460_);
lean_dec(v___x_3458_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3470_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v_fileMap_3464_; lean_object* v___x_3465_; lean_object* v_line_3466_; lean_object* v___x_3468_; 
v_fileMap_3464_ = lean_ctor_get(v___y_3427_, 1);
lean_inc_ref(v_fileMap_3464_);
v___x_3465_ = l_Lean_FileMap_toPosition(v_fileMap_3464_, v_val_3460_);
lean_dec(v_val_3460_);
v_line_3466_ = lean_ctor_get(v___x_3465_, 0);
lean_inc(v_line_3466_);
lean_dec_ref(v___x_3465_);
if (v_isShared_3463_ == 0)
{
lean_ctor_set(v___x_3462_, 0, v_line_3466_);
v___x_3468_ = v___x_3462_;
goto v_reusejp_3467_;
}
else
{
lean_object* v_reuseFailAlloc_3469_; 
v_reuseFailAlloc_3469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3469_, 0, v_line_3466_);
v___x_3468_ = v_reuseFailAlloc_3469_;
goto v_reusejp_3467_;
}
v_reusejp_3467_:
{
v___y_3383_ = v___y_3425_;
v___y_3384_ = v___x_3438_;
v___y_3385_ = v___y_3427_;
v___y_3386_ = v_ordering_3443_;
v___y_3387_ = v_substring_3445_;
v___y_3388_ = v___y_3428_;
v___y_3389_ = v_snd_3456_;
v___y_3390_ = v___x_3430_;
v___y_3391_ = v_whitespace_3442_;
v___y_3392_ = v_fst_3455_;
v___y_3393_ = v___y_3446_;
v___y_3394_ = v___x_3468_;
goto v___jp_3382_;
}
}
}
else
{
lean_object* v___x_3459_; 
v___x_3459_ = lean_box(0);
v___y_3383_ = v___y_3425_;
v___y_3384_ = v___x_3438_;
v___y_3385_ = v___y_3427_;
v___y_3386_ = v_ordering_3443_;
v___y_3387_ = v_substring_3445_;
v___y_3388_ = v___y_3428_;
v___y_3389_ = v_snd_3456_;
v___y_3390_ = v___x_3430_;
v___y_3391_ = v_whitespace_3442_;
v___y_3392_ = v_fst_3455_;
v___y_3393_ = v___y_3446_;
v___y_3394_ = v___x_3459_;
goto v___jp_3382_;
}
}
}
else
{
uint8_t v_tag_3471_; 
lean_dec_ref(v_filterFn_3441_);
lean_dec_ref(v___x_3438_);
lean_dec(v___y_3428_);
v_tag_3471_ = 1;
struct lean_results_1 _res = {v___y_3446_, v_tag_3471_};
return _res;
}
}
else
{
uint8_t v_tag_3472_; 
lean_dec_ref(v___x_3438_);
lean_dec(v___y_3428_);
lean_dec(v___y_3426_);
v_tag_3472_ = 1;
struct lean_results_1 _res = {v___y_3439_, v_tag_3472_};
return _res;
}
}
v___jp_3473_:
{
if (!lean_is_scalar(v___y_3478_))
{
lean_object* v_val_3481_; lean_object* v___y_3482_; uint8_t v___y_3483_; 
v_val_3481_ = lean_ctor_get(v___y_3478_, 0);
lean_inc(v_val_3481_);
lean_dec_ref_known(v___y_3478_, 1);
{
struct lean_results_1 _res = l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(v_val_3481_, v___y_3476_, v___y_3474_);
v___y_3482_ = _res.v0;
v___y_3483_ = _res.v1;
}
if (v___y_3483_ == 0)
{
v___y_3424_ = v___y_3479_;
v___y_3425_ = v___y_3474_;
v___y_3426_ = v___y_3475_;
v___y_3427_ = v___y_3476_;
v___y_3428_ = v___y_3477_;
v___y_3429_ = v___y_3482_;
goto v___jp_3423_;
}
else
{
uint8_t v_tag_3484_; 
lean_dec(v___y_3479_);
lean_dec(v___y_3477_);
lean_dec(v___y_3475_);
v_tag_3484_ = 1;
struct lean_results_1 _res = {v___y_3482_, v_tag_3484_};
return _res;
}
}
else
{
lean_object* v___x_3480_; 
v___x_3480_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___y_3424_ = v___y_3479_;
v___y_3425_ = v___y_3474_;
v___y_3426_ = v___y_3475_;
v___y_3427_ = v___y_3476_;
v___y_3428_ = v___y_3477_;
v___y_3429_ = v___x_3480_;
goto v___jp_3423_;
}
}
v___jp_3485_:
{
lean_object* v___x_3489_; lean_object* v_tk_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; 
v___x_3489_ = lean_unsigned_to_nat(1u);
v_tk_3490_ = l_Lean_Syntax_getArg(v_x_3281_, v___x_3489_);
v___x_3491_ = lean_unsigned_to_nat(2u);
v___x_3492_ = l_Lean_Syntax_getArg(v_x_3281_, v___x_3491_);
v___x_3493_ = lean_unsigned_to_nat(4u);
v___x_3494_ = l_Lean_Syntax_getArg(v_x_3281_, v___x_3493_);
lean_dec(v_x_3281_);
v___x_3495_ = l_Lean_Syntax_getOptional_x3f(v___x_3492_);
lean_dec(v___x_3492_);
if (!lean_is_scalar(v___x_3495_))
{
lean_object* v_val_3497_; lean_object* v___x_3499_; uint8_t v_isShared_3500_; uint8_t v_isSharedCheck_3504_; 
v_val_3497_ = lean_ctor_get(v___x_3495_, 0);
v_isSharedCheck_3504_ = !lean_is_exclusive(v___x_3495_);
if (v_isSharedCheck_3504_ == 0)
{
v___x_3499_ = v___x_3495_;
v_isShared_3500_ = v_isSharedCheck_3504_;
goto v_resetjp_3498_;
}
else
{
lean_inc(v_val_3497_);
lean_dec(v___x_3495_);
v___x_3499_ = lean_box(0);
v_isShared_3500_ = v_isSharedCheck_3504_;
goto v_resetjp_3498_;
}
v_resetjp_3498_:
{
lean_object* v___x_3502_; 
if (v_isShared_3500_ == 0)
{
v___x_3502_ = v___x_3499_;
goto v_reusejp_3501_;
}
else
{
lean_object* v_reuseFailAlloc_3503_; 
v_reuseFailAlloc_3503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3503_, 0, v_val_3497_);
v___x_3502_ = v_reuseFailAlloc_3503_;
goto v_reusejp_3501_;
}
v_reusejp_3501_:
{
v___y_3474_ = v___y_3488_;
v___y_3475_ = v___x_3494_;
v___y_3476_ = v___y_3487_;
v___y_3477_ = v_tk_3490_;
v___y_3478_ = v_dc_x3f_3486_;
v___y_3479_ = v___x_3502_;
goto v___jp_3473_;
}
}
}
else
{
lean_object* v___x_3496_; 
v___x_3496_ = lean_box(0);
v___y_3474_ = v___y_3488_;
v___y_3475_ = v___x_3494_;
v___y_3476_ = v___y_3487_;
v___y_3477_ = v_tk_3490_;
v___y_3478_ = v_dc_x3f_3486_;
v___y_3479_ = v___x_3496_;
goto v___jp_3473_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___boxed(lean_object* v_x_3519_, lean_object* v_a_3520_, lean_object* v_a_3521_, lean_object* v_a_3522_){
_start:
{
lean_object* v_res_3523_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs(v_x_3519_, v_a_3520_, v_a_3521_);
v_res_3523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3523_, 0, _res.v0);
}
lean_dec(v_a_3521_);
lean_dec_ref(v_a_3520_);
return v_res_3523_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0(lean_object* v_filterFn_3524_, lean_object* v_as_3525_, lean_object* v_as_x27_3526_, lean_object* v_b_3527_, lean_object* v_a_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_3524_, v_as_x27_3526_, v_b_3527_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___boxed(lean_object* v_filterFn_3534_, lean_object* v_as_3535_, lean_object* v_as_x27_3536_, lean_object* v_b_3537_, lean_object* v_a_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_){
_start:
{
lean_object* v_res_3542_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0(v_filterFn_3534_, v_as_3535_, v_as_x27_3536_, v_b_3537_, v_a_3538_, v___y_3539_, v___y_3540_);
v_res_3542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3542_, 0, _res.v0);
}
lean_dec(v___y_3540_);
lean_dec_ref(v___y_3539_);
lean_dec(v_as_x27_3536_);
lean_dec(v_as_3535_);
return v_res_3542_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1(lean_object* v___y_3543_, lean_object* v_x_3544_, lean_object* v_x_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_){
_start:
{
return l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3543_, v_x_3544_, v_x_3545_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___boxed(lean_object* v___y_3551_, lean_object* v_x_3552_, lean_object* v_x_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_){
_start:
{
lean_object* v_res_3557_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1(v___y_3551_, v_x_3552_, v_x_3553_, v___y_3554_, v___y_3555_);
v_res_3557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3557_, 0, _res.v0);
}
lean_dec(v___y_3555_);
lean_dec_ref(v___y_3554_);
lean_dec(v___y_3551_);
return v_res_3557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4(lean_object* v_t_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v_t_3558_, v___y_3560_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___boxed(lean_object* v_t_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_){
_start:
{
lean_object* v_res_3568_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4(v_t_3564_, v___y_3565_, v___y_3566_);
v_res_3568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3568_, 0, _res.v0);
}
lean_dec(v___y_3566_);
lean_dec_ref(v___y_3565_);
return v_res_3568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6(lean_object* v___x_3569_, lean_object* v___x_3570_, lean_object* v___x_3571_, lean_object* v_inst_3572_, lean_object* v_R_3573_, lean_object* v_a_3574_, lean_object* v_b_3575_){
_start:
{
lean_object* v___x_3576_; 
v___x_3576_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___x_3569_, v___x_3570_, v___x_3571_, v_a_3574_, v_b_3575_);
return v___x_3576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___boxed(lean_object* v___x_3577_, lean_object* v___x_3578_, lean_object* v___x_3579_, lean_object* v_inst_3580_, lean_object* v_R_3581_, lean_object* v_a_3582_, lean_object* v_b_3583_){
_start:
{
lean_object* v_res_3584_; 
v_res_3584_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6(v___x_3577_, v___x_3578_, v___x_3579_, v_inst_3580_, v_R_3581_, v_a_3582_, v_b_3583_);
lean_dec_ref(v___x_3578_);
return v_res_3584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5(lean_object* v_msgData_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msgData_3585_, v___y_3587_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_){
_start:
{
lean_object* v_res_3595_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5(v_msgData_3591_, v___y_3592_, v___y_3593_);
v_res_3595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3595_, 0, _res.v0);
}
lean_dec(v___y_3593_);
lean_dec_ref(v___y_3592_);
return v_res_3595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8(lean_object* v___x_3596_, lean_object* v___x_3597_, lean_object* v___x_3598_, lean_object* v_inst_3599_, lean_object* v_R_3600_, lean_object* v_a_3601_, lean_object* v_b_3602_){
_start:
{
lean_object* v___x_3603_; 
v___x_3603_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_3596_, v___x_3597_, v___x_3598_, v_a_3601_, v_b_3602_);
return v___x_3603_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___boxed(lean_object* v___x_3604_, lean_object* v___x_3605_, lean_object* v___x_3606_, lean_object* v_inst_3607_, lean_object* v_R_3608_, lean_object* v_a_3609_, lean_object* v_b_3610_){
_start:
{
lean_object* v_res_3611_; 
v_res_3611_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8(v___x_3604_, v___x_3605_, v___x_3606_, v_inst_3607_, v_R_3608_, v_a_3609_, v_b_3610_);
lean_dec_ref(v___x_3605_);
return v_res_3611_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10(lean_object* v___x_3612_, lean_object* v_original_3613_, lean_object* v_a_3614_, lean_object* v_inst_3615_, lean_object* v_a_3616_){
_start:
{
lean_object* v___x_3617_; 
v___x_3617_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_3612_, v_original_3613_, v_a_3614_, v_a_3616_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___boxed(lean_object* v___x_3618_, lean_object* v_original_3619_, lean_object* v_a_3620_, lean_object* v_inst_3621_, lean_object* v_a_3622_){
_start:
{
lean_object* v_res_3623_; 
v_res_3623_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10(v___x_3618_, v_original_3619_, v_a_3620_, v_inst_3621_, v_a_3622_);
lean_dec_ref(v_a_3620_);
lean_dec_ref(v_original_3619_);
lean_dec(v___x_3618_);
return v_res_3623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11(lean_object* v___x_3624_, lean_object* v_edited_3625_, lean_object* v_a_3626_, lean_object* v_inst_3627_, lean_object* v_a_3628_){
_start:
{
lean_object* v___x_3629_; 
v___x_3629_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_3624_, v_edited_3625_, v_a_3626_, v_a_3628_);
return v___x_3629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___boxed(lean_object* v___x_3630_, lean_object* v_edited_3631_, lean_object* v_a_3632_, lean_object* v_inst_3633_, lean_object* v_a_3634_){
_start:
{
lean_object* v_res_3635_; 
v_res_3635_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11(v___x_3630_, v_edited_3631_, v_a_3632_, v_inst_3633_, v_a_3634_);
lean_dec_ref(v_a_3632_);
lean_dec_ref(v_edited_3631_);
lean_dec(v___x_3630_);
return v_res_3635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14(lean_object* v___x_3636_, lean_object* v_original_3637_, lean_object* v_inst_3638_, lean_object* v_a_3639_){
_start:
{
lean_object* v___x_3640_; 
v___x_3640_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_3636_, v_original_3637_, v_a_3639_);
return v___x_3640_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___boxed(lean_object* v___x_3641_, lean_object* v_original_3642_, lean_object* v_inst_3643_, lean_object* v_a_3644_){
_start:
{
lean_object* v_res_3645_; 
v_res_3645_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14(v___x_3641_, v_original_3642_, v_inst_3643_, v_a_3644_);
lean_dec_ref(v_original_3642_);
lean_dec(v___x_3641_);
return v_res_3645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15(lean_object* v___x_3646_, lean_object* v_edited_3647_, lean_object* v_inst_3648_, lean_object* v_a_3649_){
_start:
{
lean_object* v___x_3650_; 
v___x_3650_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_3646_, v_edited_3647_, v_a_3649_);
return v___x_3650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___boxed(lean_object* v___x_3651_, lean_object* v_edited_3652_, lean_object* v_inst_3653_, lean_object* v_a_3654_){
_start:
{
lean_object* v_res_3655_; 
v_res_3655_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15(v___x_3651_, v_edited_3652_, v_inst_3653_, v_a_3654_);
lean_dec_ref(v_edited_3652_);
lean_dec(v___x_3651_);
return v_res_3655_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21(lean_object* v_s_3656_, lean_object* v_inst_3657_, lean_object* v_R_3658_, lean_object* v_a_3659_, uint8_t v_b_3660_, lean_object* v_c_3661_){
_start:
{
uint8_t v___x_3662_; 
v___x_3662_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_3656_, v_a_3659_, v_b_3660_);
return v___x_3662_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___boxed(lean_object* v_s_3663_, lean_object* v_inst_3664_, lean_object* v_R_3665_, lean_object* v_a_3666_, lean_object* v_b_3667_, lean_object* v_c_3668_){
_start:
{
uint8_t v_b_boxed_3669_; uint8_t v_res_3670_; lean_object* v_r_3671_; 
v_b_boxed_3669_ = lean_unbox(v_b_3667_);
v_res_3670_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21(v_s_3663_, v_inst_3664_, v_R_3665_, v_a_3666_, v_b_boxed_3669_, v_c_3668_);
lean_dec_ref(v_s_3663_);
v_r_3671_ = lean_box(v_res_3670_);
return v_r_3671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23(lean_object* v_00_u03b1_3672_, lean_object* v_ref_3673_, lean_object* v_msg_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_ref_3673_, v_msg_3674_, v___y_3675_, v___y_3676_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___boxed(lean_object* v_00_u03b1_3680_, lean_object* v_ref_3681_, lean_object* v_msg_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_){
_start:
{
lean_object* v_res_3686_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23(v_00_u03b1_3680_, v_ref_3681_, v_msg_3682_, v___y_3683_, v___y_3684_);
v_res_3686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3686_, 0, _res.v0);
}
lean_dec(v___y_3684_);
lean_dec_ref(v___y_3683_);
lean_dec(v_ref_3681_);
return v_res_3686_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16(lean_object* v_as_3687_, lean_object* v_as_x27_3688_, lean_object* v_b_3689_, lean_object* v_a_3690_){
_start:
{
lean_object* v___x_3691_; 
v___x_3691_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v_as_x27_3688_, v_b_3689_);
return v___x_3691_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___boxed(lean_object* v_as_3692_, lean_object* v_as_x27_3693_, lean_object* v_b_3694_, lean_object* v_a_3695_){
_start:
{
lean_object* v_res_3696_; 
v_res_3696_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16(v_as_3692_, v_as_x27_3693_, v_b_3694_, v_a_3695_);
lean_dec(v_as_x27_3693_);
lean_dec(v_as_3692_);
return v_res_3696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19(lean_object* v_lsize_3697_, lean_object* v_rsize_3698_, lean_object* v_histogram_3699_, lean_object* v_index_3700_, lean_object* v_val_3701_){
_start:
{
lean_object* v___x_3702_; 
v___x_3702_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(v_histogram_3699_, v_index_3700_, v_val_3701_);
return v___x_3702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___boxed(lean_object* v_lsize_3703_, lean_object* v_rsize_3704_, lean_object* v_histogram_3705_, lean_object* v_index_3706_, lean_object* v_val_3707_){
_start:
{
lean_object* v_res_3708_; 
v_res_3708_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19(v_lsize_3703_, v_rsize_3704_, v_histogram_3705_, v_index_3706_, v_val_3707_);
lean_dec(v_rsize_3704_);
lean_dec(v_lsize_3703_);
return v_res_3708_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20(lean_object* v_upperBound_3709_, lean_object* v___x_3710_, lean_object* v_fst_3711_, lean_object* v___x_3712_, lean_object* v_inst_3713_, lean_object* v_R_3714_, lean_object* v_a_3715_, lean_object* v_b_3716_, lean_object* v_c_3717_){
_start:
{
lean_object* v___x_3718_; 
v___x_3718_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v_upperBound_3709_, v___x_3710_, v_fst_3711_, v___x_3712_, v_a_3715_, v_b_3716_);
return v___x_3718_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___boxed(lean_object* v_upperBound_3719_, lean_object* v___x_3720_, lean_object* v_fst_3721_, lean_object* v___x_3722_, lean_object* v_inst_3723_, lean_object* v_R_3724_, lean_object* v_a_3725_, lean_object* v_b_3726_, lean_object* v_c_3727_){
_start:
{
lean_object* v_res_3728_; 
v_res_3728_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20(v_upperBound_3719_, v___x_3720_, v_fst_3721_, v___x_3722_, v_inst_3723_, v_R_3724_, v_a_3725_, v_b_3726_, v_c_3727_);
lean_dec(v___x_3722_);
lean_dec_ref(v_fst_3721_);
lean_dec(v___x_3720_);
lean_dec(v_upperBound_3719_);
return v_res_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21(lean_object* v_lsize_3729_, lean_object* v_rsize_3730_, lean_object* v_histogram_3731_, lean_object* v_index_3732_, lean_object* v_val_3733_){
_start:
{
lean_object* v___x_3734_; 
v___x_3734_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(v_histogram_3731_, v_index_3732_, v_val_3733_);
return v___x_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___boxed(lean_object* v_lsize_3735_, lean_object* v_rsize_3736_, lean_object* v_histogram_3737_, lean_object* v_index_3738_, lean_object* v_val_3739_){
_start:
{
lean_object* v_res_3740_; 
v_res_3740_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21(v_lsize_3735_, v_rsize_3736_, v_histogram_3737_, v_index_3738_, v_val_3739_);
lean_dec(v_rsize_3736_);
lean_dec(v_lsize_3735_);
return v_res_3740_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22(lean_object* v_upperBound_3741_, lean_object* v_fst_3742_, lean_object* v___x_3743_, lean_object* v_fst_3744_, lean_object* v_inst_3745_, lean_object* v_R_3746_, lean_object* v_a_3747_, lean_object* v_b_3748_, lean_object* v_c_3749_){
_start:
{
lean_object* v___x_3750_; 
v___x_3750_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v_upperBound_3741_, v_fst_3742_, v___x_3743_, v_fst_3744_, v_a_3747_, v_b_3748_);
return v___x_3750_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___boxed(lean_object* v_upperBound_3751_, lean_object* v_fst_3752_, lean_object* v___x_3753_, lean_object* v_fst_3754_, lean_object* v_inst_3755_, lean_object* v_R_3756_, lean_object* v_a_3757_, lean_object* v_b_3758_, lean_object* v_c_3759_){
_start:
{
lean_object* v_res_3760_; 
v_res_3760_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22(v_upperBound_3751_, v_fst_3752_, v___x_3753_, v_fst_3754_, v_inst_3755_, v_R_3756_, v_a_3757_, v_b_3758_, v_c_3759_);
lean_dec_ref(v_fst_3754_);
lean_dec(v___x_3753_);
lean_dec_ref(v_fst_3752_);
lean_dec(v_upperBound_3751_);
return v_res_3760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35(lean_object* v_00_u03b1_3761_, lean_object* v_msg_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_3762_, v___y_3763_, v___y_3764_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___boxed(lean_object* v_00_u03b1_3768_, lean_object* v_msg_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_){
_start:
{
lean_object* v_res_3773_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35(v_00_u03b1_3768_, v_msg_3769_, v___y_3770_, v___y_3771_);
v_res_3773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3773_, 0, _res.v0);
}
lean_dec(v___y_3771_);
lean_dec_ref(v___y_3770_);
return v_res_3773_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25(lean_object* v_00_u03b2_3774_, lean_object* v_m_3775_, lean_object* v_a_3776_){
_start:
{
lean_object* v___x_3777_; 
v___x_3777_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_m_3775_, v_a_3776_);
return v___x_3777_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___boxed(lean_object* v_00_u03b2_3778_, lean_object* v_m_3779_, lean_object* v_a_3780_){
_start:
{
lean_object* v_res_3781_; 
v_res_3781_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25(v_00_u03b2_3778_, v_m_3779_, v_a_3780_);
lean_dec_ref(v_a_3780_);
lean_dec_ref(v_m_3779_);
return v_res_3781_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26(lean_object* v_00_u03b2_3782_, lean_object* v_m_3783_, lean_object* v_a_3784_, lean_object* v_b_3785_){
_start:
{
lean_object* v___x_3786_; 
v___x_3786_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_m_3783_, v_a_3784_, v_b_3785_);
return v___x_3786_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40(lean_object* v_msgData_3787_, lean_object* v_macroStack_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v_msgData_3787_, v_macroStack_3788_, v___y_3790_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___boxed(lean_object* v_msgData_3794_, lean_object* v_macroStack_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_){
_start:
{
lean_object* v_res_3799_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40(v_msgData_3794_, v_macroStack_3795_, v___y_3796_, v___y_3797_);
v_res_3799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3799_, 0, _res.v0);
}
lean_dec(v___y_3797_);
lean_dec_ref(v___y_3796_);
return v_res_3799_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29(lean_object* v_inst_3800_, lean_object* v_R_3801_, lean_object* v_a_3802_, lean_object* v_b_3803_){
_start:
{
lean_object* v___x_3804_; 
v___x_3804_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v_a_3802_, v_b_3803_);
return v___x_3804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35(lean_object* v_00_u03b2_3805_, lean_object* v_a_3806_, lean_object* v_x_3807_){
_start:
{
lean_object* v___x_3808_; 
v___x_3808_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_3806_, v_x_3807_);
return v___x_3808_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___boxed(lean_object* v_00_u03b2_3809_, lean_object* v_a_3810_, lean_object* v_x_3811_){
_start:
{
lean_object* v_res_3812_; 
v_res_3812_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35(v_00_u03b2_3809_, v_a_3810_, v_x_3811_);
lean_dec(v_x_3811_);
lean_dec_ref(v_a_3810_);
return v_res_3812_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37(lean_object* v_00_u03b2_3813_, lean_object* v_a_3814_, lean_object* v_x_3815_){
_start:
{
uint8_t v___x_3816_; 
v___x_3816_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_3814_, v_x_3815_);
return v___x_3816_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___boxed(lean_object* v_00_u03b2_3817_, lean_object* v_a_3818_, lean_object* v_x_3819_){
_start:
{
uint8_t v_res_3820_; lean_object* v_r_3821_; 
v_res_3820_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37(v_00_u03b2_3817_, v_a_3818_, v_x_3819_);
lean_dec(v_x_3819_);
lean_dec_ref(v_a_3818_);
v_r_3821_ = lean_box(v_res_3820_);
return v_r_3821_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38(lean_object* v_00_u03b2_3822_, lean_object* v_data_3823_){
_start:
{
lean_object* v___x_3824_; 
v___x_3824_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(v_data_3823_);
return v___x_3824_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39(lean_object* v_00_u03b2_3825_, lean_object* v_a_3826_, lean_object* v_b_3827_, lean_object* v_x_3828_){
_start:
{
lean_object* v___x_3829_; 
v___x_3829_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_3826_, v_b_3827_, v_x_3828_);
return v___x_3829_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44(lean_object* v_00_u03b2_3830_, lean_object* v_i_3831_, lean_object* v_source_3832_, lean_object* v_target_3833_){
_start:
{
lean_object* v___x_3834_; 
v___x_3834_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(v_i_3831_, v_source_3832_, v_target_3833_);
return v___x_3834_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46(lean_object* v_00_u03b2_3835_, lean_object* v_x_3836_, lean_object* v_x_3837_){
_start:
{
lean_object* v___x_3838_; 
v___x_3838_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(v_x_3836_, v_x_3837_);
return v___x_3838_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1(){
_start:
{
lean_object* v___x_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; lean_object* v___x_3850_; 
v___x_3847_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_3848_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1));
v___x_3849_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1));
v___x_3850_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3847_, v___x_3848_, v___x_3849_, v___x_3850_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___boxed(lean_object* v_a_3853_){
_start:
{
lean_object* v_res_3854_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1();
v_res_3854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3854_, 0, _res.v0);
}
return v_res_3854_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3(){
_start:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; 
v___x_3881_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1));
v___x_3882_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_3881_, v___x_3882_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___boxed(lean_object* v_a_3885_){
_start:
{
lean_object* v_res_3886_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3();
v_res_3886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3886_, 0, _res.v0);
}
return v_res_3886_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(lean_object* v___y_3887_){
_start:
{
lean_object* v_doc_3889_; uint8_t v_tag_3890_; 
v_doc_3889_ = lean_ctor_get(v___y_3887_, 1);
v_tag_3890_ = 0;
lean_inc_ref(v_doc_3889_);
struct lean_results_1 _res = {v_doc_3889_, v_tag_3890_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1___boxed(lean_object* v___y_3891_, lean_object* v___y_3892_){
_start:
{
lean_object* v_res_3893_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(v___y_3891_);
v_res_3893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3893_, 0, _res.v0);
}
lean_dec_ref(v___y_3891_);
return v_res_3893_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(lean_object* v_s_3894_, lean_object* v_a_3895_, uint8_t v_b_3896_){
_start:
{
lean_object* v_str_3897_; lean_object* v_startInclusive_3898_; lean_object* v_endExclusive_3899_; lean_object* v___x_3900_; uint8_t v_decide_3901_; 
v_str_3897_ = lean_ctor_get(v_s_3894_, 0);
v_startInclusive_3898_ = lean_ctor_get(v_s_3894_, 1);
v_endExclusive_3899_ = lean_ctor_get(v_s_3894_, 2);
v___x_3900_ = lean_nat_sub(v_endExclusive_3899_, v_startInclusive_3898_);
v_decide_3901_ = lean_nat_dec_eq(v_a_3895_, v___x_3900_);
lean_dec(v___x_3900_);
if (v_decide_3901_ == 0)
{
lean_object* v___x_3902_; uint32_t v___x_3903_; uint32_t v___x_3904_; uint8_t v___x_3905_; 
v___x_3902_ = lean_nat_add(v_startInclusive_3898_, v_a_3895_);
lean_dec(v_a_3895_);
v___x_3903_ = lean_string_utf8_get_fast(v_str_3897_, v___x_3902_);
v___x_3904_ = 10;
v___x_3905_ = lean_uint32_dec_eq(v___x_3903_, v___x_3904_);
if (v___x_3905_ == 0)
{
lean_object* v___x_3906_; lean_object* v___x_3907_; 
v___x_3906_ = lean_string_utf8_next_fast(v_str_3897_, v___x_3902_);
lean_dec(v___x_3902_);
v___x_3907_ = lean_nat_sub(v___x_3906_, v_startInclusive_3898_);
v_a_3895_ = v___x_3907_;
v_b_3896_ = v___x_3905_;
goto _start;
}
else
{
lean_dec(v___x_3902_);
return v___x_3905_;
}
}
else
{
lean_dec(v_a_3895_);
return v_b_3896_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg___boxed(lean_object* v_s_3909_, lean_object* v_a_3910_, lean_object* v_b_3911_){
_start:
{
uint8_t v_b_boxed_3912_; uint8_t v_res_3913_; lean_object* v_r_3914_; 
v_b_boxed_3912_ = lean_unbox(v_b_3911_);
v_res_3913_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_3909_, v_a_3910_, v_b_boxed_3912_);
lean_dec_ref(v_s_3909_);
v_r_3914_ = lean_box(v_res_3913_);
return v_r_3914_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(lean_object* v_s_3915_){
_start:
{
lean_object* v_searcher_3916_; uint8_t v___x_3917_; uint8_t v___x_3918_; 
v_searcher_3916_ = lean_unsigned_to_nat(0u);
v___x_3917_ = 0;
v___x_3918_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_3915_, v_searcher_3916_, v___x_3917_);
return v___x_3918_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2___boxed(lean_object* v_s_3919_){
_start:
{
uint8_t v_res_3920_; lean_object* v_r_3921_; 
v_res_3920_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(v_s_3919_);
lean_dec_ref(v_s_3919_);
v_r_3921_ = lean_box(v_res_3920_);
return v_r_3921_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0(lean_object* v___x_3933_, lean_object* v_fst_3934_, uint8_t v___x_3935_, lean_object* v_a_3936_, lean_object* v___x_3937_, lean_object* v___x_3938_, lean_object* v___x_3939_, lean_object* v___x_3940_, lean_object* v___x_3941_, lean_object* v___x_3942_, lean_object* v___x_3943_, lean_object* v___x_3944_, lean_object* v_snd_3945_, lean_object* v___x_3946_){
_start:
{
if (lean_obj_tag(v___x_3933_) == 1)
{
lean_object* v_val_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; 
v_val_3948_ = lean_ctor_get(v___x_3933_, 0);
v___x_3949_ = lean_unsigned_to_nat(0u);
v___x_3950_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__2));
v___x_3951_ = l_Lean_Syntax_setArg(v_fst_3934_, v___x_3949_, v___x_3950_);
v___x_3952_ = l_Lean_Syntax_getPos_x3f(v___x_3951_, v___x_3935_);
lean_dec(v___x_3951_);
if (lean_obj_tag(v___x_3952_) == 1)
{
lean_object* v_val_3953_; lean_object* v___x_3955_; uint8_t v_isShared_3956_; uint8_t v_isSharedCheck_4000_; 
lean_dec_ref(v___x_3946_);
v_val_3953_ = lean_ctor_get(v___x_3952_, 0);
v_isSharedCheck_4000_ = !lean_is_exclusive(v___x_3952_);
if (v_isSharedCheck_4000_ == 0)
{
v___x_3955_ = v___x_3952_;
v_isShared_3956_ = v_isSharedCheck_4000_;
goto v_resetjp_3954_;
}
else
{
lean_inc(v_val_3953_);
lean_dec(v___x_3952_);
v___x_3955_ = lean_box(0);
v_isShared_3956_ = v_isSharedCheck_4000_;
goto v_resetjp_3954_;
}
v_resetjp_3954_:
{
lean_object* v___y_3958_; lean_object* v___x_3982_; lean_object* v___x_3988_; uint8_t v___x_3989_; 
v___x_3982_ = l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace(v_snd_3945_);
v___x_3988_ = lean_string_utf8_byte_size(v___x_3982_);
v___x_3989_ = lean_nat_dec_eq(v___x_3988_, v___x_3949_);
if (v___x_3989_ == 0)
{
lean_object* v___x_3990_; lean_object* v___x_3991_; uint8_t v___x_3992_; 
v___x_3990_ = lean_string_length(v___x_3982_);
v___x_3991_ = lean_unsigned_to_nat(93u);
v___x_3992_ = lean_nat_dec_le(v___x_3990_, v___x_3991_);
if (v___x_3992_ == 0)
{
goto v___jp_3983_;
}
else
{
lean_object* v___x_3993_; uint8_t v___x_3994_; 
lean_inc_ref(v___x_3982_);
v___x_3993_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3993_, 0, v___x_3982_);
lean_ctor_set(v___x_3993_, 1, v___x_3949_);
lean_ctor_set(v___x_3993_, 2, v___x_3988_);
v___x_3994_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(v___x_3993_);
lean_dec_ref_known(v___x_3993_, 3);
if (v___x_3994_ == 0)
{
lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; 
v___x_3995_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__5));
v___x_3996_ = lean_string_append(v___x_3995_, v___x_3982_);
lean_dec_ref(v___x_3982_);
v___x_3997_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__6));
v___x_3998_ = lean_string_append(v___x_3996_, v___x_3997_);
v___y_3958_ = v___x_3998_;
goto v___jp_3957_;
}
else
{
goto v___jp_3983_;
}
}
}
else
{
lean_object* v___x_3999_; 
lean_dec_ref(v___x_3982_);
v___x_3999_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___y_3958_ = v___x_3999_;
goto v___jp_3957_;
}
v___jp_3957_:
{
lean_object* v_toEditableDocumentCore_3959_; lean_object* v_meta_3960_; lean_object* v___x_3962_; uint8_t v_isShared_3963_; uint8_t v_isSharedCheck_3978_; 
v_toEditableDocumentCore_3959_ = lean_ctor_get(v_a_3936_, 0);
lean_inc_ref(v_toEditableDocumentCore_3959_);
v_meta_3960_ = lean_ctor_get(v_toEditableDocumentCore_3959_, 0);
v_isSharedCheck_3978_ = !lean_is_exclusive(v_toEditableDocumentCore_3959_);
if (v_isSharedCheck_3978_ == 0)
{
lean_object* v_unused_3979_; lean_object* v_unused_3980_; lean_object* v_unused_3981_; 
v_unused_3979_ = lean_ctor_get(v_toEditableDocumentCore_3959_, 3);
lean_dec(v_unused_3979_);
v_unused_3980_ = lean_ctor_get(v_toEditableDocumentCore_3959_, 2);
lean_dec(v_unused_3980_);
v_unused_3981_ = lean_ctor_get(v_toEditableDocumentCore_3959_, 1);
lean_dec(v_unused_3981_);
v___x_3962_ = v_toEditableDocumentCore_3959_;
v_isShared_3963_ = v_isSharedCheck_3978_;
goto v_resetjp_3961_;
}
else
{
lean_inc(v_meta_3960_);
lean_dec(v_toEditableDocumentCore_3959_);
v___x_3962_ = lean_box(0);
v_isShared_3963_ = v_isSharedCheck_3978_;
goto v_resetjp_3961_;
}
v_resetjp_3961_:
{
lean_object* v_text_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3970_; 
v_text_3964_ = lean_ctor_get(v_meta_3960_, 3);
lean_inc_ref(v_text_3964_);
lean_dec_ref(v_meta_3960_);
v___x_3965_ = l_Lean_Server_FileWorker_EditableDocument_versionedIdentifier(v_a_3936_);
lean_inc(v_val_3948_);
v___x_3966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3966_, 0, v_val_3948_);
lean_ctor_set(v___x_3966_, 1, v_val_3953_);
v___x_3967_ = l_Lean_FileMap_utf8RangeToLspRange(v_text_3964_, v___x_3966_);
v___x_3968_ = lean_box(0);
lean_inc(v___x_3937_);
if (v_isShared_3963_ == 0)
{
lean_ctor_set(v___x_3962_, 3, v___x_3937_);
lean_ctor_set(v___x_3962_, 2, v___x_3968_);
lean_ctor_set(v___x_3962_, 1, v___y_3958_);
lean_ctor_set(v___x_3962_, 0, v___x_3967_);
v___x_3970_ = v___x_3962_;
goto v_reusejp_3969_;
}
else
{
lean_object* v_reuseFailAlloc_3977_; 
v_reuseFailAlloc_3977_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3977_, 0, v___x_3967_);
lean_ctor_set(v_reuseFailAlloc_3977_, 1, v___y_3958_);
lean_ctor_set(v_reuseFailAlloc_3977_, 2, v___x_3968_);
lean_ctor_set(v_reuseFailAlloc_3977_, 3, v___x_3937_);
v___x_3970_ = v_reuseFailAlloc_3977_;
goto v_reusejp_3969_;
}
v_reusejp_3969_:
{
lean_object* v___x_3971_; lean_object* v___x_3973_; 
v___x_3971_ = l_Lean_Lsp_WorkspaceEdit_ofTextEdit(v___x_3965_, v___x_3970_);
if (v_isShared_3956_ == 0)
{
lean_ctor_set(v___x_3955_, 0, v___x_3971_);
v___x_3973_ = v___x_3955_;
goto v_reusejp_3972_;
}
else
{
lean_object* v_reuseFailAlloc_3976_; 
v_reuseFailAlloc_3976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3976_, 0, v___x_3971_);
v___x_3973_ = v_reuseFailAlloc_3976_;
goto v_reusejp_3972_;
}
v_reusejp_3972_:
{
lean_object* v___x_3974_; uint8_t v_tag_3975_; 
lean_inc(v___x_3937_);
v___x_3974_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3974_, 0, v___x_3937_);
lean_ctor_set(v___x_3974_, 1, v___x_3937_);
lean_ctor_set(v___x_3974_, 2, v___x_3938_);
lean_ctor_set(v___x_3974_, 3, v___x_3939_);
lean_ctor_set(v___x_3974_, 4, v___x_3940_);
lean_ctor_set(v___x_3974_, 5, v___x_3941_);
lean_ctor_set(v___x_3974_, 6, v___x_3942_);
lean_ctor_set(v___x_3974_, 7, v___x_3973_);
lean_ctor_set(v___x_3974_, 8, v___x_3943_);
lean_ctor_set(v___x_3974_, 9, v___x_3944_);
v_tag_3975_ = 0;
struct lean_results_1 _res = {v___x_3974_, v_tag_3975_};
return _res;
}
}
}
}
v___jp_3983_:
{
lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; 
v___x_3984_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__3));
v___x_3985_ = lean_string_append(v___x_3984_, v___x_3982_);
lean_dec_ref(v___x_3982_);
v___x_3986_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__4));
v___x_3987_ = lean_string_append(v___x_3985_, v___x_3986_);
v___y_3958_ = v___x_3987_;
goto v___jp_3957_;
}
}
}
else
{
uint8_t v_tag_4001_; 
lean_dec(v___x_3952_);
lean_dec_ref(v_snd_3945_);
lean_dec(v___x_3944_);
lean_dec(v___x_3943_);
lean_dec(v___x_3942_);
lean_dec(v___x_3941_);
lean_dec(v___x_3940_);
lean_dec(v___x_3939_);
lean_dec_ref(v___x_3938_);
lean_dec(v___x_3937_);
lean_dec_ref(v_a_3936_);
v_tag_4001_ = 0;
struct lean_results_1 _res = {v___x_3946_, v_tag_4001_};
return _res;
}
}
else
{
uint8_t v_tag_4002_; 
lean_dec_ref(v_snd_3945_);
lean_dec(v___x_3944_);
lean_dec(v___x_3943_);
lean_dec(v___x_3942_);
lean_dec(v___x_3941_);
lean_dec(v___x_3940_);
lean_dec(v___x_3939_);
lean_dec_ref(v___x_3938_);
lean_dec(v___x_3937_);
lean_dec_ref(v_a_3936_);
lean_dec(v_fst_3934_);
v_tag_4002_ = 0;
struct lean_results_1 _res = {v___x_3946_, v_tag_4002_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___boxed(lean_object* v___x_4003_, lean_object* v_fst_4004_, lean_object* v___x_4005_, lean_object* v_a_4006_, lean_object* v___x_4007_, lean_object* v___x_4008_, lean_object* v___x_4009_, lean_object* v___x_4010_, lean_object* v___x_4011_, lean_object* v___x_4012_, lean_object* v___x_4013_, lean_object* v___x_4014_, lean_object* v_snd_4015_, lean_object* v___x_4016_, lean_object* v___y_4017_){
_start:
{
uint8_t v___x_3314__boxed_4018_; lean_object* v_res_4019_; 
v___x_3314__boxed_4018_ = lean_unbox(v___x_4005_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0(v___x_4003_, v_fst_4004_, v___x_3314__boxed_4018_, v_a_4006_, v___x_4007_, v___x_4008_, v___x_4009_, v___x_4010_, v___x_4011_, v___x_4012_, v___x_4013_, v___x_4014_, v_snd_4015_, v___x_4016_);
v_res_4019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4019_, 0, _res.v0);
}
lean_dec(v___x_4003_);
return v_res_4019_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(lean_object* v_as_4023_, size_t v_sz_4024_, size_t v_i_4025_, lean_object* v_b_4026_){
_start:
{
lean_object* v_a_4028_; uint8_t v___x_4032_; 
v___x_4032_ = lean_usize_dec_lt(v_i_4025_, v_sz_4024_);
if (v___x_4032_ == 0)
{
lean_inc_ref(v_b_4026_);
return v_b_4026_;
}
else
{
lean_object* v___x_4033_; lean_object* v___x_4034_; lean_object* v_a_4035_; 
v___x_4033_ = lean_box(0);
v___x_4034_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_a_4035_ = lean_array_uget(v_as_4023_, v_i_4025_);
if (lean_obj_tag(v_a_4035_) == 1)
{
lean_object* v_i_4036_; lean_object* v___x_4038_; uint8_t v_isShared_4039_; uint8_t v_isSharedCheck_4070_; 
v_i_4036_ = lean_ctor_get(v_a_4035_, 0);
v_isSharedCheck_4070_ = !lean_is_exclusive(v_a_4035_);
if (v_isSharedCheck_4070_ == 0)
{
lean_object* v_unused_4071_; 
v_unused_4071_ = lean_ctor_get(v_a_4035_, 1);
lean_dec(v_unused_4071_);
v___x_4038_ = v_a_4035_;
v_isShared_4039_ = v_isSharedCheck_4070_;
goto v_resetjp_4037_;
}
else
{
lean_inc(v_i_4036_);
lean_dec(v_a_4035_);
v___x_4038_ = lean_box(0);
v_isShared_4039_ = v_isSharedCheck_4070_;
goto v_resetjp_4037_;
}
v_resetjp_4037_:
{
if (lean_ptr_tag(v_i_4036_) == 10)
{
lean_object* v_i_4040_; lean_object* v___x_4042_; uint8_t v_isShared_4043_; uint8_t v_isSharedCheck_4069_; 
v_i_4040_ = lean_ctor_get(v_i_4036_, 0);
v_isSharedCheck_4069_ = !lean_is_exclusive(v_i_4036_);
if (v_isSharedCheck_4069_ == 0)
{
v___x_4042_ = v_i_4036_;
v_isShared_4043_ = v_isSharedCheck_4069_;
goto v_resetjp_4041_;
}
else
{
lean_inc(v_i_4040_);
lean_dec(v_i_4036_);
v___x_4042_ = lean_box(0);
v_isShared_4043_ = v_isSharedCheck_4069_;
goto v_resetjp_4041_;
}
v_resetjp_4041_:
{
lean_object* v_stx_4044_; lean_object* v_value_4045_; lean_object* v___x_4047_; uint8_t v_isShared_4048_; uint8_t v_isSharedCheck_4068_; 
v_stx_4044_ = lean_ctor_get(v_i_4040_, 0);
v_value_4045_ = lean_ctor_get(v_i_4040_, 1);
v_isSharedCheck_4068_ = !lean_is_exclusive(v_i_4040_);
if (v_isSharedCheck_4068_ == 0)
{
v___x_4047_ = v_i_4040_;
v_isShared_4048_ = v_isSharedCheck_4068_;
goto v_resetjp_4046_;
}
else
{
lean_inc(v_value_4045_);
lean_inc(v_stx_4044_);
lean_dec(v_i_4040_);
v___x_4047_ = lean_box(0);
v_isShared_4048_ = v_isSharedCheck_4068_;
goto v_resetjp_4046_;
}
v_resetjp_4046_:
{
lean_object* v___x_4049_; lean_object* v___x_4050_; 
v___x_4049_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_4050_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_4045_, v___x_4049_);
lean_dec(v_value_4045_);
if (!lean_is_scalar(v___x_4050_))
{
lean_object* v_val_4051_; lean_object* v___x_4053_; uint8_t v_isShared_4054_; uint8_t v_isSharedCheck_4067_; 
v_val_4051_ = lean_ctor_get(v___x_4050_, 0);
v_isSharedCheck_4067_ = !lean_is_exclusive(v___x_4050_);
if (v_isSharedCheck_4067_ == 0)
{
v___x_4053_ = v___x_4050_;
v_isShared_4054_ = v_isSharedCheck_4067_;
goto v_resetjp_4052_;
}
else
{
lean_inc(v_val_4051_);
lean_dec(v___x_4050_);
v___x_4053_ = lean_box(0);
v_isShared_4054_ = v_isSharedCheck_4067_;
goto v_resetjp_4052_;
}
v_resetjp_4052_:
{
lean_object* v___x_4056_; 
if (v_isShared_4048_ == 0)
{
lean_ctor_set(v___x_4047_, 1, v_val_4051_);
v___x_4056_ = v___x_4047_;
goto v_reusejp_4055_;
}
else
{
lean_object* v_reuseFailAlloc_4066_; 
v_reuseFailAlloc_4066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4066_, 0, v_stx_4044_);
lean_ctor_set(v_reuseFailAlloc_4066_, 1, v_val_4051_);
v___x_4056_ = v_reuseFailAlloc_4066_;
goto v_reusejp_4055_;
}
v_reusejp_4055_:
{
lean_object* v___x_4058_; 
if (v_isShared_4054_ == 0)
{
lean_ctor_set(v___x_4053_, 0, v___x_4056_);
v___x_4058_ = v___x_4053_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4065_; 
v_reuseFailAlloc_4065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4065_, 0, v___x_4056_);
v___x_4058_ = v_reuseFailAlloc_4065_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
lean_object* v___x_4060_; 
if (v_isShared_4043_ == 0)
{
lean_ctor_set_tag(v___x_4042_, 1);
lean_ctor_set(v___x_4042_, 0, v___x_4058_);
v___x_4060_ = v___x_4042_;
goto v_reusejp_4059_;
}
else
{
lean_object* v_reuseFailAlloc_4064_; 
v_reuseFailAlloc_4064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4064_, 0, v___x_4058_);
v___x_4060_ = v_reuseFailAlloc_4064_;
goto v_reusejp_4059_;
}
v_reusejp_4059_:
{
lean_object* v___x_4062_; 
if (v_isShared_4039_ == 0)
{
lean_ctor_set_tag(v___x_4038_, 0);
lean_ctor_set(v___x_4038_, 1, v___x_4033_);
lean_ctor_set(v___x_4038_, 0, v___x_4060_);
v___x_4062_ = v___x_4038_;
goto v_reusejp_4061_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v___x_4060_);
lean_ctor_set(v_reuseFailAlloc_4063_, 1, v___x_4033_);
v___x_4062_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4061_;
}
v_reusejp_4061_:
{
return v___x_4062_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_4047_);
lean_dec(v_stx_4044_);
lean_del_object(v___x_4042_);
lean_del_object(v___x_4038_);
v_a_4028_ = v___x_4034_;
goto v___jp_4027_;
}
}
}
}
else
{
lean_del_object(v___x_4038_);
lean_dec_ref(v_i_4036_);
v_a_4028_ = v___x_4034_;
goto v___jp_4027_;
}
}
}
else
{
lean_dec(v_a_4035_);
v_a_4028_ = v___x_4034_;
goto v___jp_4027_;
}
}
v___jp_4027_:
{
size_t v___x_4029_; size_t v___x_4030_; 
v___x_4029_ = ((size_t)1ULL);
v___x_4030_ = lean_usize_add(v_i_4025_, v___x_4029_);
v_i_4025_ = v___x_4030_;
v_b_4026_ = v_a_4028_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___boxed(lean_object* v_as_4072_, lean_object* v_sz_4073_, lean_object* v_i_4074_, lean_object* v_b_4075_){
_start:
{
size_t v_sz_boxed_4076_; size_t v_i_boxed_4077_; lean_object* v_res_4078_; 
v_sz_boxed_4076_ = lean_unbox_usize(v_sz_4073_);
lean_dec(v_sz_4073_);
v_i_boxed_4077_ = lean_unbox_usize(v_i_4074_);
lean_dec(v_i_4074_);
v_res_4078_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(v_as_4072_, v_sz_boxed_4076_, v_i_boxed_4077_, v_b_4075_);
lean_dec_ref(v_b_4075_);
lean_dec_ref(v_as_4072_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(lean_object* v_as_4079_, size_t v_sz_4080_, size_t v_i_4081_, lean_object* v_b_4082_){
_start:
{
lean_object* v_a_4084_; uint8_t v___x_4088_; 
v___x_4088_ = lean_usize_dec_lt(v_i_4081_, v_sz_4080_);
if (v___x_4088_ == 0)
{
lean_inc_ref(v_b_4082_);
return v_b_4082_;
}
else
{
lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v_a_4091_; 
v___x_4089_ = lean_box(0);
v___x_4090_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_a_4091_ = lean_array_uget(v_as_4079_, v_i_4081_);
if (lean_obj_tag(v_a_4091_) == 1)
{
lean_object* v_i_4092_; lean_object* v___x_4094_; uint8_t v_isShared_4095_; uint8_t v_isSharedCheck_4126_; 
v_i_4092_ = lean_ctor_get(v_a_4091_, 0);
v_isSharedCheck_4126_ = !lean_is_exclusive(v_a_4091_);
if (v_isSharedCheck_4126_ == 0)
{
lean_object* v_unused_4127_; 
v_unused_4127_ = lean_ctor_get(v_a_4091_, 1);
lean_dec(v_unused_4127_);
v___x_4094_ = v_a_4091_;
v_isShared_4095_ = v_isSharedCheck_4126_;
goto v_resetjp_4093_;
}
else
{
lean_inc(v_i_4092_);
lean_dec(v_a_4091_);
v___x_4094_ = lean_box(0);
v_isShared_4095_ = v_isSharedCheck_4126_;
goto v_resetjp_4093_;
}
v_resetjp_4093_:
{
if (lean_ptr_tag(v_i_4092_) == 10)
{
lean_object* v_i_4096_; lean_object* v___x_4098_; uint8_t v_isShared_4099_; uint8_t v_isSharedCheck_4125_; 
v_i_4096_ = lean_ctor_get(v_i_4092_, 0);
v_isSharedCheck_4125_ = !lean_is_exclusive(v_i_4092_);
if (v_isSharedCheck_4125_ == 0)
{
v___x_4098_ = v_i_4092_;
v_isShared_4099_ = v_isSharedCheck_4125_;
goto v_resetjp_4097_;
}
else
{
lean_inc(v_i_4096_);
lean_dec(v_i_4092_);
v___x_4098_ = lean_box(0);
v_isShared_4099_ = v_isSharedCheck_4125_;
goto v_resetjp_4097_;
}
v_resetjp_4097_:
{
lean_object* v_stx_4100_; lean_object* v_value_4101_; lean_object* v___x_4103_; uint8_t v_isShared_4104_; uint8_t v_isSharedCheck_4124_; 
v_stx_4100_ = lean_ctor_get(v_i_4096_, 0);
v_value_4101_ = lean_ctor_get(v_i_4096_, 1);
v_isSharedCheck_4124_ = !lean_is_exclusive(v_i_4096_);
if (v_isSharedCheck_4124_ == 0)
{
v___x_4103_ = v_i_4096_;
v_isShared_4104_ = v_isSharedCheck_4124_;
goto v_resetjp_4102_;
}
else
{
lean_inc(v_value_4101_);
lean_inc(v_stx_4100_);
lean_dec(v_i_4096_);
v___x_4103_ = lean_box(0);
v_isShared_4104_ = v_isSharedCheck_4124_;
goto v_resetjp_4102_;
}
v_resetjp_4102_:
{
lean_object* v___x_4105_; lean_object* v___x_4106_; 
v___x_4105_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_4106_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_4101_, v___x_4105_);
lean_dec(v_value_4101_);
if (!lean_is_scalar(v___x_4106_))
{
lean_object* v_val_4107_; lean_object* v___x_4109_; uint8_t v_isShared_4110_; uint8_t v_isSharedCheck_4123_; 
v_val_4107_ = lean_ctor_get(v___x_4106_, 0);
v_isSharedCheck_4123_ = !lean_is_exclusive(v___x_4106_);
if (v_isSharedCheck_4123_ == 0)
{
v___x_4109_ = v___x_4106_;
v_isShared_4110_ = v_isSharedCheck_4123_;
goto v_resetjp_4108_;
}
else
{
lean_inc(v_val_4107_);
lean_dec(v___x_4106_);
v___x_4109_ = lean_box(0);
v_isShared_4110_ = v_isSharedCheck_4123_;
goto v_resetjp_4108_;
}
v_resetjp_4108_:
{
lean_object* v___x_4112_; 
if (v_isShared_4104_ == 0)
{
lean_ctor_set(v___x_4103_, 1, v_val_4107_);
v___x_4112_ = v___x_4103_;
goto v_reusejp_4111_;
}
else
{
lean_object* v_reuseFailAlloc_4122_; 
v_reuseFailAlloc_4122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4122_, 0, v_stx_4100_);
lean_ctor_set(v_reuseFailAlloc_4122_, 1, v_val_4107_);
v___x_4112_ = v_reuseFailAlloc_4122_;
goto v_reusejp_4111_;
}
v_reusejp_4111_:
{
lean_object* v___x_4114_; 
if (v_isShared_4110_ == 0)
{
lean_ctor_set(v___x_4109_, 0, v___x_4112_);
v___x_4114_ = v___x_4109_;
goto v_reusejp_4113_;
}
else
{
lean_object* v_reuseFailAlloc_4121_; 
v_reuseFailAlloc_4121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4121_, 0, v___x_4112_);
v___x_4114_ = v_reuseFailAlloc_4121_;
goto v_reusejp_4113_;
}
v_reusejp_4113_:
{
lean_object* v___x_4116_; 
if (v_isShared_4099_ == 0)
{
lean_ctor_set_tag(v___x_4098_, 1);
lean_ctor_set(v___x_4098_, 0, v___x_4114_);
v___x_4116_ = v___x_4098_;
goto v_reusejp_4115_;
}
else
{
lean_object* v_reuseFailAlloc_4120_; 
v_reuseFailAlloc_4120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4120_, 0, v___x_4114_);
v___x_4116_ = v_reuseFailAlloc_4120_;
goto v_reusejp_4115_;
}
v_reusejp_4115_:
{
lean_object* v___x_4118_; 
if (v_isShared_4095_ == 0)
{
lean_ctor_set_tag(v___x_4094_, 0);
lean_ctor_set(v___x_4094_, 1, v___x_4089_);
lean_ctor_set(v___x_4094_, 0, v___x_4116_);
v___x_4118_ = v___x_4094_;
goto v_reusejp_4117_;
}
else
{
lean_object* v_reuseFailAlloc_4119_; 
v_reuseFailAlloc_4119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4119_, 0, v___x_4116_);
lean_ctor_set(v_reuseFailAlloc_4119_, 1, v___x_4089_);
v___x_4118_ = v_reuseFailAlloc_4119_;
goto v_reusejp_4117_;
}
v_reusejp_4117_:
{
return v___x_4118_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_4103_);
lean_dec(v_stx_4100_);
lean_del_object(v___x_4098_);
lean_del_object(v___x_4094_);
v_a_4084_ = v___x_4090_;
goto v___jp_4083_;
}
}
}
}
else
{
lean_del_object(v___x_4094_);
lean_dec_ref(v_i_4092_);
v_a_4084_ = v___x_4090_;
goto v___jp_4083_;
}
}
}
else
{
lean_dec(v_a_4091_);
v_a_4084_ = v___x_4090_;
goto v___jp_4083_;
}
}
v___jp_4083_:
{
size_t v___x_4085_; size_t v___x_4086_; lean_object* v___x_4087_; 
v___x_4085_ = ((size_t)1ULL);
v___x_4086_ = lean_usize_add(v_i_4081_, v___x_4085_);
v___x_4087_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(v_as_4079_, v_sz_4080_, v___x_4086_, v_a_4084_);
return v___x_4087_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1___boxed(lean_object* v_as_4128_, lean_object* v_sz_4129_, lean_object* v_i_4130_, lean_object* v_b_4131_){
_start:
{
size_t v_sz_boxed_4132_; size_t v_i_boxed_4133_; lean_object* v_res_4134_; 
v_sz_boxed_4132_ = lean_unbox_usize(v_sz_4129_);
lean_dec(v_sz_4129_);
v_i_boxed_4133_ = lean_unbox_usize(v_i_4130_);
lean_dec(v_i_4130_);
v_res_4134_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_as_4128_, v_sz_boxed_4132_, v_i_boxed_4133_, v_b_4131_);
lean_dec_ref(v_b_4131_);
lean_dec_ref(v_as_4128_);
return v_res_4134_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(lean_object* v_x_4135_){
_start:
{
if (lean_ptr_tag(v_x_4135_) == 0)
{
lean_object* v_cs_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; size_t v_sz_4139_; size_t v___x_4140_; lean_object* v___x_4141_; lean_object* v_fst_4142_; 
v_cs_4136_ = lean_ctor_get(v_x_4135_, 0);
v___x_4137_ = lean_box(0);
v___x_4138_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4139_ = lean_array_size(v_cs_4136_);
v___x_4140_ = ((size_t)0ULL);
v___x_4141_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(v_cs_4136_, v_sz_4139_, v___x_4140_, v___x_4138_);
v_fst_4142_ = lean_ctor_get(v___x_4141_, 0);
lean_inc(v_fst_4142_);
lean_dec_ref(v___x_4141_);
if (!lean_is_scalar(v_fst_4142_))
{
lean_object* v_val_4143_; 
v_val_4143_ = lean_ctor_get(v_fst_4142_, 0);
lean_inc(v_val_4143_);
lean_dec_ref_known(v_fst_4142_, 1);
return v_val_4143_;
}
else
{
return v___x_4137_;
}
}
else
{
lean_object* v_vs_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; size_t v_sz_4147_; size_t v___x_4148_; lean_object* v___x_4149_; lean_object* v_fst_4150_; 
v_vs_4144_ = lean_ctor_get(v_x_4135_, 0);
v___x_4145_ = lean_box(0);
v___x_4146_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4147_ = lean_array_size(v_vs_4144_);
v___x_4148_ = ((size_t)0ULL);
v___x_4149_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_vs_4144_, v_sz_4147_, v___x_4148_, v___x_4146_);
v_fst_4150_ = lean_ctor_get(v___x_4149_, 0);
lean_inc(v_fst_4150_);
lean_dec_ref(v___x_4149_);
if (!lean_is_scalar(v_fst_4150_))
{
lean_object* v_val_4151_; 
v_val_4151_ = lean_ctor_get(v_fst_4150_, 0);
lean_inc(v_val_4151_);
lean_dec_ref_known(v_fst_4150_, 1);
return v_val_4151_;
}
else
{
return v___x_4145_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(lean_object* v_as_4152_, size_t v_sz_4153_, size_t v_i_4154_, lean_object* v_b_4155_){
_start:
{
uint8_t v___x_4156_; 
v___x_4156_ = lean_usize_dec_lt(v_i_4154_, v_sz_4153_);
if (v___x_4156_ == 0)
{
lean_inc_ref(v_b_4155_);
return v_b_4155_;
}
else
{
lean_object* v___x_4157_; lean_object* v_a_4158_; lean_object* v___x_4159_; 
v___x_4157_ = lean_box(0);
v_a_4158_ = lean_array_uget_borrowed(v_as_4152_, v_i_4154_);
v___x_4159_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_a_4158_);
if (!lean_is_scalar(v___x_4159_))
{
lean_object* v___x_4164_; lean_object* v___x_4165_; 
v___x_4164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4164_, 0, v___x_4159_);
v___x_4165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4165_, 0, v___x_4164_);
lean_ctor_set(v___x_4165_, 1, v___x_4157_);
return v___x_4165_;
}
else
{
lean_object* v___x_4160_; size_t v___x_4161_; size_t v___x_4162_; 
v___x_4160_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v___x_4161_ = ((size_t)1ULL);
v___x_4162_ = lean_usize_add(v_i_4154_, v___x_4161_);
v_i_4154_ = v___x_4162_;
v_b_4155_ = v___x_4160_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2___boxed(lean_object* v_as_4166_, lean_object* v_sz_4167_, lean_object* v_i_4168_, lean_object* v_b_4169_){
_start:
{
size_t v_sz_boxed_4170_; size_t v_i_boxed_4171_; lean_object* v_res_4172_; 
v_sz_boxed_4170_ = lean_unbox_usize(v_sz_4167_);
lean_dec(v_sz_4167_);
v_i_boxed_4171_ = lean_unbox_usize(v_i_4168_);
lean_dec(v_i_4168_);
v_res_4172_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(v_as_4166_, v_sz_boxed_4170_, v_i_boxed_4171_, v_b_4169_);
lean_dec_ref(v_b_4169_);
lean_dec_ref(v_as_4166_);
return v_res_4172_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0___boxed(lean_object* v_x_4173_){
_start:
{
lean_object* v_res_4174_; 
v_res_4174_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_x_4173_);
lean_dec_ref(v_x_4173_);
return v_res_4174_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(lean_object* v_t_4175_){
_start:
{
lean_object* v_root_4176_; lean_object* v_tail_4177_; lean_object* v___x_4178_; 
v_root_4176_ = lean_ctor_get(v_t_4175_, 0);
v_tail_4177_ = lean_ctor_get(v_t_4175_, 1);
v___x_4178_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_root_4176_);
if (!lean_is_scalar(v___x_4178_))
{
return v___x_4178_;
}
else
{
lean_object* v___x_4179_; size_t v_sz_4180_; size_t v___x_4181_; lean_object* v___x_4182_; lean_object* v_fst_4183_; 
v___x_4179_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4180_ = lean_array_size(v_tail_4177_);
v___x_4181_ = ((size_t)0ULL);
v___x_4182_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_tail_4177_, v_sz_4180_, v___x_4181_, v___x_4179_);
v_fst_4183_ = lean_ctor_get(v___x_4182_, 0);
lean_inc(v_fst_4183_);
lean_dec_ref(v___x_4182_);
if (!lean_is_scalar(v_fst_4183_))
{
lean_object* v_val_4184_; 
v_val_4184_ = lean_ctor_get(v_fst_4183_, 0);
lean_inc(v_val_4184_);
lean_dec_ref_known(v_fst_4183_, 1);
return v_val_4184_;
}
else
{
return v___x_4178_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0___boxed(lean_object* v_t_4185_){
_start:
{
lean_object* v_res_4186_; 
v_res_4186_ = l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(v_t_4185_);
lean_dec_ref(v_t_4185_);
return v_res_4186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(lean_object* v_node_4201_, lean_object* v_a_4202_){
_start:
{
if (lean_ptr_tag(v_node_4201_) == 1)
{
lean_object* v_children_4204_; lean_object* v_res_4205_; 
v_children_4204_ = lean_ctor_get(v_node_4201_, 1);
v_res_4205_ = l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(v_children_4204_);
if (lean_obj_tag(v_res_4205_) == 1)
{
lean_object* v_val_4206_; lean_object* v___x_4208_; uint8_t v_isShared_4209_; uint8_t v_isSharedCheck_4237_; 
v_val_4206_ = lean_ctor_get(v_res_4205_, 0);
v_isSharedCheck_4237_ = !lean_is_exclusive(v_res_4205_);
if (v_isSharedCheck_4237_ == 0)
{
v___x_4208_ = v_res_4205_;
v_isShared_4209_ = v_isSharedCheck_4237_;
goto v_resetjp_4207_;
}
else
{
lean_inc(v_val_4206_);
lean_dec(v_res_4205_);
v___x_4208_ = lean_box(0);
v_isShared_4209_ = v_isSharedCheck_4237_;
goto v_resetjp_4207_;
}
v_resetjp_4207_:
{
lean_object* v_fst_4210_; lean_object* v_snd_4211_; lean_object* v___x_4213_; uint8_t v_isShared_4214_; uint8_t v_isSharedCheck_4236_; 
v_fst_4210_ = lean_ctor_get(v_val_4206_, 0);
v_snd_4211_ = lean_ctor_get(v_val_4206_, 1);
v_isSharedCheck_4236_ = !lean_is_exclusive(v_val_4206_);
if (v_isSharedCheck_4236_ == 0)
{
v___x_4213_ = v_val_4206_;
v_isShared_4214_ = v_isSharedCheck_4236_;
goto v_resetjp_4212_;
}
else
{
lean_inc(v_snd_4211_);
lean_inc(v_fst_4210_);
lean_dec(v_val_4206_);
v___x_4213_ = lean_box(0);
v_isShared_4214_ = v_isSharedCheck_4236_;
goto v_resetjp_4212_;
}
v_resetjp_4212_:
{
lean_object* v___y_4215_; uint8_t v___y_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; lean_object* v___x_4219_; uint8_t v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___y_4225_; lean_object* v___x_4227_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(v_a_4202_);
v___y_4215_ = _res.v0;
v___y_4216_ = _res.v1;
}
v___x_4217_ = lean_box(0);
v___x_4218_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__0));
v___x_4219_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__2));
v___x_4220_ = 1;
v___x_4221_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__3));
v___x_4222_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__4));
v___x_4223_ = l_Lean_Syntax_getPos_x3f(v_fst_4210_, v___x_4220_);
v___x_4224_ = lean_box(v___x_4220_);
v___y_4225_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___boxed), 15, 14);
lean_closure_set(v___y_4225_, 0, v___x_4223_);
lean_closure_set(v___y_4225_, 1, v_fst_4210_);
lean_closure_set(v___y_4225_, 2, v___x_4224_);
lean_closure_set(v___y_4225_, 3, v___y_4215_);
lean_closure_set(v___y_4225_, 4, v___x_4217_);
lean_closure_set(v___y_4225_, 5, v___x_4218_);
lean_closure_set(v___y_4225_, 6, v___x_4219_);
lean_closure_set(v___y_4225_, 7, v___x_4217_);
lean_closure_set(v___y_4225_, 8, v___x_4221_);
lean_closure_set(v___y_4225_, 9, v___x_4217_);
lean_closure_set(v___y_4225_, 10, v___x_4217_);
lean_closure_set(v___y_4225_, 11, v___x_4217_);
lean_closure_set(v___y_4225_, 12, v_snd_4211_);
lean_closure_set(v___y_4225_, 13, v___x_4222_);
if (v_isShared_4209_ == 0)
{
lean_ctor_set(v___x_4208_, 0, v___y_4225_);
v___x_4227_ = v___x_4208_;
goto v_reusejp_4226_;
}
else
{
lean_object* v_reuseFailAlloc_4235_; 
v_reuseFailAlloc_4235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4235_, 0, v___y_4225_);
v___x_4227_ = v_reuseFailAlloc_4235_;
goto v_reusejp_4226_;
}
v_reusejp_4226_:
{
lean_object* v___x_4229_; 
if (v_isShared_4214_ == 0)
{
lean_ctor_set(v___x_4213_, 1, v___x_4227_);
lean_ctor_set(v___x_4213_, 0, v___x_4222_);
v___x_4229_ = v___x_4213_;
goto v_reusejp_4228_;
}
else
{
lean_object* v_reuseFailAlloc_4234_; 
v_reuseFailAlloc_4234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4234_, 0, v___x_4222_);
lean_ctor_set(v_reuseFailAlloc_4234_, 1, v___x_4227_);
v___x_4229_ = v_reuseFailAlloc_4234_;
goto v_reusejp_4228_;
}
v_reusejp_4228_:
{
lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; uint8_t v_tag_4233_; 
v___x_4230_ = lean_unsigned_to_nat(1u);
v___x_4231_ = lean_mk_empty_array_with_capacity(v___x_4230_);
v___x_4232_ = lean_array_push(v___x_4231_, v___x_4229_);
v_tag_4233_ = 0;
struct lean_results_1 _res = {v___x_4232_, v_tag_4233_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_4238_; uint8_t v_tag_4239_; 
lean_dec(v_res_4205_);
v___x_4238_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5));
v_tag_4239_ = 0;
struct lean_results_1 _res = {v___x_4238_, v_tag_4239_};
return _res;
}
}
else
{
lean_object* v___x_4240_; uint8_t v_tag_4241_; 
v___x_4240_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5));
v_tag_4241_ = 0;
struct lean_results_1 _res = {v___x_4240_, v_tag_4241_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___boxed(lean_object* v_node_4242_, lean_object* v_a_4243_, lean_object* v_a_4244_){
_start:
{
lean_object* v_res_4245_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(v_node_4242_, v_a_4243_);
v_res_4245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4245_, 0, _res.v0);
}
lean_dec_ref(v_a_4243_);
lean_dec_ref(v_node_4242_);
return v_res_4245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction(lean_object* v_x_4246_, lean_object* v_x_4247_, lean_object* v_x_4248_, lean_object* v_node_4249_, lean_object* v_a_4250_){
_start:
{
return l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(v_node_4249_, v_a_4250_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed(lean_object* v_x_4254_, lean_object* v_x_4255_, lean_object* v_x_4256_, lean_object* v_node_4257_, lean_object* v_a_4258_, lean_object* v_a_4259_){
_start:
{
lean_object* v_res_4260_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction(v_x_4254_, v_x_4255_, v_x_4256_, v_node_4257_, v_a_4258_);
v_res_4260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4260_, 0, _res.v0);
}
lean_dec_ref(v_a_4258_);
lean_dec_ref(v_node_4257_);
lean_dec_ref(v_x_4256_);
lean_dec_ref(v_x_4255_);
lean_dec_ref(v_x_4254_);
return v_res_4260_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4(lean_object* v_s_4261_, lean_object* v_inst_4262_, lean_object* v_R_4263_, lean_object* v_a_4264_, uint8_t v_b_4265_, lean_object* v_c_4266_){
_start:
{
uint8_t v___x_4267_; 
v___x_4267_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_4261_, v_a_4264_, v_b_4265_);
return v___x_4267_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___boxed(lean_object* v_s_4268_, lean_object* v_inst_4269_, lean_object* v_R_4270_, lean_object* v_a_4271_, lean_object* v_b_4272_, lean_object* v_c_4273_){
_start:
{
uint8_t v_b_boxed_4274_; uint8_t v_res_4275_; lean_object* v_r_4276_; 
v_b_boxed_4274_ = lean_unbox(v_b_4272_);
v_res_4275_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4(v_s_4268_, v_inst_4269_, v_R_4270_, v_a_4271_, v_b_boxed_4274_, v_c_4273_);
lean_dec_ref(v_s_4268_);
v_r_4276_ = lean_box(v_res_4275_);
return v_r_4276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_(){
_start:
{
lean_object* v___x_4282_; lean_object* v___x_4283_; 
v___x_4282_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_));
v___x_4283_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed), 6, 0);
return l_Lean_CodeAction_insertBuiltin(v___x_4282_, v___x_4283_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354____boxed(lean_object* v_a_4286_){
_start:
{
lean_object* v_res_4287_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_();
v_res_4287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4287_, 0, _res.v0);
}
return v_res_4287_;
}
}
static lean_object* _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2(void){
_start:
{
lean_object* v___x_4293_; lean_object* v___x_4294_; 
v___x_4293_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1));
v___x_4294_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_4293_);
return v___x_4294_;
}
}
static lean_object* _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3(void){
_start:
{
lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; 
v___x_4295_ = lean_unsigned_to_nat(0u);
v___x_4296_ = lean_obj_once(&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2, &l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2_once, _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2);
v___x_4297_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1));
v___x_4298_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
lean_ctor_set(v___x_4298_, 1, v___x_4296_);
lean_ctor_set(v___x_4298_, 2, v___x_4295_);
lean_ctor_set(v___x_4298_, 3, v___x_4295_);
return v___x_4298_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(lean_object* v_s_4299_){
_start:
{
lean_object* v___x_4300_; uint8_t v___x_4301_; uint8_t v___x_4302_; 
v___x_4300_ = lean_obj_once(&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3, &l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3_once, _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3);
v___x_4301_ = 0;
v___x_4302_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_4299_, v___x_4300_, v___x_4301_);
return v___x_4302_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___boxed(lean_object* v_s_4303_){
_start:
{
uint8_t v_res_4304_; lean_object* v_r_4305_; 
v_res_4304_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(v_s_4303_);
lean_dec_ref(v_s_4303_);
v_r_4305_ = lean_box(v_res_4304_);
return v_r_4305_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(uint8_t v_foundPanic_4306_, lean_object* v_as_x27_4307_, uint8_t v_b_4308_){
_start:
{
if (!lean_is_scalar(v_as_x27_4307_))
{
lean_object* v_head_4312_; uint8_t v_isSilent_4313_; 
v_head_4312_ = lean_ctor_get(v_as_x27_4307_, 0);
v_isSilent_4313_ = lean_ctor_get_uint8(v_head_4312_, sizeof(void*)*5 + 2);
if (v_isSilent_4313_ == 0)
{
lean_object* v_tail_4314_; lean_object* v_data_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; uint8_t v___x_4320_; 
v_tail_4314_ = lean_ctor_get(v_as_x27_4307_, 1);
v_data_4315_ = lean_ctor_get(v_head_4312_, 4);
lean_inc(v_data_4315_);
v___x_4316_ = l_Lean_MessageData_toString(v_data_4315_);
v___x_4317_ = lean_unsigned_to_nat(0u);
v___x_4318_ = lean_string_utf8_byte_size(v___x_4316_);
v___x_4319_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4319_, 0, v___x_4316_);
lean_ctor_set(v___x_4319_, 1, v___x_4317_);
lean_ctor_set(v___x_4319_, 2, v___x_4318_);
v___x_4320_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(v___x_4319_);
lean_dec_ref_known(v___x_4319_, 3);
if (v___x_4320_ == 0)
{
v_as_x27_4307_ = v_tail_4314_;
goto _start;
}
else
{
uint8_t v_tag_4323_; lean_object* v___x_4324_; 
v_tag_4323_ = 0;
v___x_4324_ = lean_box(v_foundPanic_4306_);
struct lean_results_1 _res = {v___x_4324_, v_tag_4323_};
return _res;
}
}
else
{
lean_object* v_tail_4325_; 
v_tail_4325_ = lean_ctor_get(v_as_x27_4307_, 1);
v_as_x27_4307_ = v_tail_4325_;
goto _start;
}
}
else
{
uint8_t v_tag_4310_; lean_object* v___x_4311_; 
v_tag_4310_ = 0;
v___x_4311_ = lean_box(v_b_4308_);
struct lean_results_1 _res = {v___x_4311_, v_tag_4310_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg___boxed(lean_object* v_foundPanic_4328_, lean_object* v_as_x27_4329_, lean_object* v_b_4330_, lean_object* v___y_4331_){
_start:
{
uint8_t v_foundPanic_boxed_4332_; uint8_t v_b_boxed_4333_; lean_object* v_res_4334_; 
v_foundPanic_boxed_4332_ = lean_unbox(v_foundPanic_4328_);
v_b_boxed_4333_ = lean_unbox(v_b_4330_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_boxed_4332_, v_as_x27_4329_, v_b_boxed_4333_);
v_res_4334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4334_, 0, _res.v0);
}
lean_dec(v_as_x27_4329_);
return v_res_4334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(lean_object* v_msgData_4335_, uint8_t v_severity_4336_, uint8_t v_isSilent_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_){
_start:
{
lean_object* v___y_4341_; uint8_t v___y_4342_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_4338_);
v___y_4341_ = _res.v0;
v___y_4342_ = _res.v1;
}
if (v___y_4342_ == 0)
{
lean_object* v___y_4343_; uint8_t v___y_4344_; 
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v___y_4341_, v_msgData_4335_, v_severity_4336_, v_isSilent_4337_, v___y_4338_, v___y_4339_);
v___y_4343_ = _res.v0;
v___y_4344_ = _res.v1;
}
lean_dec(v___y_4341_);
struct lean_results_1 _res = {v___y_4343_, v___y_4344_};
return _res;
}
else
{
uint8_t v_tag_4345_; 
lean_dec_ref(v_msgData_4335_);
v_tag_4345_ = 1;
struct lean_results_1 _res = {v___y_4341_, v_tag_4345_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2___boxed(lean_object* v_msgData_4346_, lean_object* v_severity_4347_, lean_object* v_isSilent_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_){
_start:
{
uint8_t v_severity_boxed_4352_; uint8_t v_isSilent_boxed_4353_; lean_object* v_res_4354_; 
v_severity_boxed_4352_ = lean_unbox(v_severity_4347_);
v_isSilent_boxed_4353_ = lean_unbox(v_isSilent_4348_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(v_msgData_4346_, v_severity_boxed_4352_, v_isSilent_boxed_4353_, v___y_4349_, v___y_4350_);
v_res_4354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4354_, 0, _res.v0);
}
lean_dec(v___y_4350_);
lean_dec_ref(v___y_4349_);
return v_res_4354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(lean_object* v_msgData_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_){
_start:
{
uint8_t v___x_4359_; uint8_t v___x_4360_; 
v___x_4359_ = 2;
v___x_4360_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(v_msgData_4355_, v___x_4359_, v___x_4360_, v___y_4356_, v___y_4357_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2___boxed(lean_object* v_msgData_4363_, lean_object* v___y_4364_, lean_object* v___y_4365_, lean_object* v___y_4366_){
_start:
{
lean_object* v_res_4367_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(v_msgData_4363_, v___y_4364_, v___y_4365_);
v_res_4367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4367_, 0, _res.v0);
}
lean_dec(v___y_4365_);
lean_dec_ref(v___y_4364_);
return v_res_4367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic(lean_object* v_x_4377_, lean_object* v_a_4378_, lean_object* v_a_4379_){
_start:
{
lean_object* v___x_4381_; uint8_t v_foundPanic_4382_; 
v___x_4381_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1));
lean_inc(v_x_4377_);
v_foundPanic_4382_ = l_Lean_Syntax_isOfKind(v_x_4377_, v___x_4381_);
if (v_foundPanic_4382_ == 0)
{
lean_dec(v_x_4377_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
}
else
{
lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___y_4387_; uint8_t v___y_4388_; 
v___x_4385_ = lean_unsigned_to_nat(2u);
v___x_4386_ = l_Lean_Syntax_getArg(v_x_4377_, v___x_4385_);
lean_dec(v_x_4377_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v___x_4386_, v_a_4378_, v_a_4379_);
v___y_4387_ = _res.v0;
v___y_4388_ = _res.v1;
}
if (v___y_4388_ == 0)
{
uint8_t v___x_4389_; lean_object* v___x_4390_; lean_object* v___y_4391_; uint8_t v___y_4392_; uint8_t v___x_4393_; 
v___x_4389_ = 0;
v___x_4390_ = l_Lean_MessageLog_toList(v___y_4387_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_4382_, v___x_4390_, v___x_4389_);
v___y_4391_ = _res.v0;
v___y_4392_ = _res.v1;
}
lean_dec(v___x_4390_);
v___x_4393_ = lean_unbox(v___y_4391_);
lean_dec(v___y_4391_);
if (v___x_4393_ == 0)
{
lean_object* v___x_4394_; lean_object* v_env_4395_; lean_object* v_scopes_4396_; lean_object* v_usedQuotCtxts_4397_; lean_object* v_nextMacroScope_4398_; lean_object* v_maxRecDepth_4399_; lean_object* v_ngen_4400_; lean_object* v_auxDeclNGen_4401_; lean_object* v_infoState_4402_; lean_object* v_traceState_4403_; lean_object* v_snapshotTasks_4404_; lean_object* v_prevLinterStates_4405_; lean_object* v_codeQualityEntryTasks_4406_; lean_object* v___x_4408_; uint8_t v_isShared_4409_; uint8_t v_isSharedCheck_4417_; 
v___x_4394_ = lean_st_ref_take(v_a_4379_);
v_env_4395_ = lean_ctor_get(v___x_4394_, 0);
v_scopes_4396_ = lean_ctor_get(v___x_4394_, 2);
v_usedQuotCtxts_4397_ = lean_ctor_get(v___x_4394_, 3);
v_nextMacroScope_4398_ = lean_ctor_get(v___x_4394_, 4);
v_maxRecDepth_4399_ = lean_ctor_get(v___x_4394_, 5);
v_ngen_4400_ = lean_ctor_get(v___x_4394_, 6);
v_auxDeclNGen_4401_ = lean_ctor_get(v___x_4394_, 7);
v_infoState_4402_ = lean_ctor_get(v___x_4394_, 8);
v_traceState_4403_ = lean_ctor_get(v___x_4394_, 9);
v_snapshotTasks_4404_ = lean_ctor_get(v___x_4394_, 10);
v_prevLinterStates_4405_ = lean_ctor_get(v___x_4394_, 11);
v_codeQualityEntryTasks_4406_ = lean_ctor_get(v___x_4394_, 12);
v_isSharedCheck_4417_ = !lean_is_exclusive(v___x_4394_);
if (v_isSharedCheck_4417_ == 0)
{
lean_object* v_unused_4418_; 
v_unused_4418_ = lean_ctor_get(v___x_4394_, 1);
lean_dec(v_unused_4418_);
v___x_4408_ = v___x_4394_;
v_isShared_4409_ = v_isSharedCheck_4417_;
goto v_resetjp_4407_;
}
else
{
lean_inc(v_codeQualityEntryTasks_4406_);
lean_inc(v_prevLinterStates_4405_);
lean_inc(v_snapshotTasks_4404_);
lean_inc(v_traceState_4403_);
lean_inc(v_infoState_4402_);
lean_inc(v_auxDeclNGen_4401_);
lean_inc(v_ngen_4400_);
lean_inc(v_maxRecDepth_4399_);
lean_inc(v_nextMacroScope_4398_);
lean_inc(v_usedQuotCtxts_4397_);
lean_inc(v_scopes_4396_);
lean_inc(v_env_4395_);
lean_dec(v___x_4394_);
v___x_4408_ = lean_box(0);
v_isShared_4409_ = v_isSharedCheck_4417_;
goto v_resetjp_4407_;
}
v_resetjp_4407_:
{
lean_object* v___x_4411_; 
if (v_isShared_4409_ == 0)
{
lean_ctor_set(v___x_4408_, 1, v___y_4387_);
v___x_4411_ = v___x_4408_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4416_; 
v_reuseFailAlloc_4416_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_4416_, 0, v_env_4395_);
lean_ctor_set(v_reuseFailAlloc_4416_, 1, v___y_4387_);
lean_ctor_set(v_reuseFailAlloc_4416_, 2, v_scopes_4396_);
lean_ctor_set(v_reuseFailAlloc_4416_, 3, v_usedQuotCtxts_4397_);
lean_ctor_set(v_reuseFailAlloc_4416_, 4, v_nextMacroScope_4398_);
lean_ctor_set(v_reuseFailAlloc_4416_, 5, v_maxRecDepth_4399_);
lean_ctor_set(v_reuseFailAlloc_4416_, 6, v_ngen_4400_);
lean_ctor_set(v_reuseFailAlloc_4416_, 7, v_auxDeclNGen_4401_);
lean_ctor_set(v_reuseFailAlloc_4416_, 8, v_infoState_4402_);
lean_ctor_set(v_reuseFailAlloc_4416_, 9, v_traceState_4403_);
lean_ctor_set(v_reuseFailAlloc_4416_, 10, v_snapshotTasks_4404_);
lean_ctor_set(v_reuseFailAlloc_4416_, 11, v_prevLinterStates_4405_);
lean_ctor_set(v_reuseFailAlloc_4416_, 12, v_codeQualityEntryTasks_4406_);
v___x_4411_ = v_reuseFailAlloc_4416_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
lean_object* v___x_4412_; lean_object* v___x_4413_; 
v___x_4412_ = lean_st_ref_put(v_a_4379_, v___x_4411_);
v___x_4413_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4));
return l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(v___x_4413_, v_a_4378_, v_a_4379_);
}
}
}
else
{
lean_object* v___x_4419_; lean_object* v_env_4420_; lean_object* v_scopes_4421_; lean_object* v_usedQuotCtxts_4422_; lean_object* v_nextMacroScope_4423_; lean_object* v_maxRecDepth_4424_; lean_object* v_ngen_4425_; lean_object* v_auxDeclNGen_4426_; lean_object* v_infoState_4427_; lean_object* v_traceState_4428_; lean_object* v_snapshotTasks_4429_; lean_object* v_prevLinterStates_4430_; lean_object* v_codeQualityEntryTasks_4431_; lean_object* v___x_4433_; uint8_t v_isShared_4434_; uint8_t v_isSharedCheck_4442_; 
lean_dec(v___y_4387_);
v___x_4419_ = lean_st_ref_take(v_a_4379_);
v_env_4420_ = lean_ctor_get(v___x_4419_, 0);
v_scopes_4421_ = lean_ctor_get(v___x_4419_, 2);
v_usedQuotCtxts_4422_ = lean_ctor_get(v___x_4419_, 3);
v_nextMacroScope_4423_ = lean_ctor_get(v___x_4419_, 4);
v_maxRecDepth_4424_ = lean_ctor_get(v___x_4419_, 5);
v_ngen_4425_ = lean_ctor_get(v___x_4419_, 6);
v_auxDeclNGen_4426_ = lean_ctor_get(v___x_4419_, 7);
v_infoState_4427_ = lean_ctor_get(v___x_4419_, 8);
v_traceState_4428_ = lean_ctor_get(v___x_4419_, 9);
v_snapshotTasks_4429_ = lean_ctor_get(v___x_4419_, 10);
v_prevLinterStates_4430_ = lean_ctor_get(v___x_4419_, 11);
v_codeQualityEntryTasks_4431_ = lean_ctor_get(v___x_4419_, 12);
v_isSharedCheck_4442_ = !lean_is_exclusive(v___x_4419_);
if (v_isSharedCheck_4442_ == 0)
{
lean_object* v_unused_4443_; 
v_unused_4443_ = lean_ctor_get(v___x_4419_, 1);
lean_dec(v_unused_4443_);
v___x_4433_ = v___x_4419_;
v_isShared_4434_ = v_isSharedCheck_4442_;
goto v_resetjp_4432_;
}
else
{
lean_inc(v_codeQualityEntryTasks_4431_);
lean_inc(v_prevLinterStates_4430_);
lean_inc(v_snapshotTasks_4429_);
lean_inc(v_traceState_4428_);
lean_inc(v_infoState_4427_);
lean_inc(v_auxDeclNGen_4426_);
lean_inc(v_ngen_4425_);
lean_inc(v_maxRecDepth_4424_);
lean_inc(v_nextMacroScope_4423_);
lean_inc(v_usedQuotCtxts_4422_);
lean_inc(v_scopes_4421_);
lean_inc(v_env_4420_);
lean_dec(v___x_4419_);
v___x_4433_ = lean_box(0);
v_isShared_4434_ = v_isSharedCheck_4442_;
goto v_resetjp_4432_;
}
v_resetjp_4432_:
{
lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4438_; 
v___x_4435_ = lean_box(0);
v___x_4436_ = l_Lean_MessageLog_empty;
if (v_isShared_4434_ == 0)
{
lean_ctor_set(v___x_4433_, 1, v___x_4436_);
v___x_4438_ = v___x_4433_;
goto v_reusejp_4437_;
}
else
{
lean_object* v_reuseFailAlloc_4441_; 
v_reuseFailAlloc_4441_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_4441_, 0, v_env_4420_);
lean_ctor_set(v_reuseFailAlloc_4441_, 1, v___x_4436_);
lean_ctor_set(v_reuseFailAlloc_4441_, 2, v_scopes_4421_);
lean_ctor_set(v_reuseFailAlloc_4441_, 3, v_usedQuotCtxts_4422_);
lean_ctor_set(v_reuseFailAlloc_4441_, 4, v_nextMacroScope_4423_);
lean_ctor_set(v_reuseFailAlloc_4441_, 5, v_maxRecDepth_4424_);
lean_ctor_set(v_reuseFailAlloc_4441_, 6, v_ngen_4425_);
lean_ctor_set(v_reuseFailAlloc_4441_, 7, v_auxDeclNGen_4426_);
lean_ctor_set(v_reuseFailAlloc_4441_, 8, v_infoState_4427_);
lean_ctor_set(v_reuseFailAlloc_4441_, 9, v_traceState_4428_);
lean_ctor_set(v_reuseFailAlloc_4441_, 10, v_snapshotTasks_4429_);
lean_ctor_set(v_reuseFailAlloc_4441_, 11, v_prevLinterStates_4430_);
lean_ctor_set(v_reuseFailAlloc_4441_, 12, v_codeQualityEntryTasks_4431_);
v___x_4438_ = v_reuseFailAlloc_4441_;
goto v_reusejp_4437_;
}
v_reusejp_4437_:
{
lean_object* v___x_4439_; uint8_t v_tag_4440_; 
v___x_4439_ = lean_st_ref_put(v_a_4379_, v___x_4438_);
v_tag_4440_ = 0;
struct lean_results_1 _res = {v___x_4435_, v_tag_4440_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4444_; 
v_tag_4444_ = 1;
struct lean_results_1 _res = {v___y_4387_, v_tag_4444_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___boxed(lean_object* v_x_4445_, lean_object* v_a_4446_, lean_object* v_a_4447_, lean_object* v_a_4448_){
_start:
{
lean_object* v_res_4449_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic(v_x_4445_, v_a_4446_, v_a_4447_);
v_res_4449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4449_, 0, _res.v0);
}
lean_dec(v_a_4447_);
lean_dec_ref(v_a_4446_);
return v_res_4449_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1(uint8_t v_foundPanic_4450_, lean_object* v_as_4451_, lean_object* v_as_x27_4452_, uint8_t v_b_4453_, lean_object* v_a_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_4450_, v_as_x27_4452_, v_b_4453_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___boxed(lean_object* v_foundPanic_4460_, lean_object* v_as_4461_, lean_object* v_as_x27_4462_, lean_object* v_b_4463_, lean_object* v_a_4464_, lean_object* v___y_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_){
_start:
{
uint8_t v_foundPanic_boxed_4468_; uint8_t v_b_boxed_4469_; lean_object* v_res_4470_; 
v_foundPanic_boxed_4468_ = lean_unbox(v_foundPanic_4460_);
v_b_boxed_4469_ = lean_unbox(v_b_4463_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1(v_foundPanic_boxed_4468_, v_as_4461_, v_as_x27_4462_, v_b_boxed_4469_, v_a_4464_, v___y_4465_, v___y_4466_);
v_res_4470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4470_, 0, _res.v0);
}
lean_dec(v___y_4466_);
lean_dec_ref(v___y_4465_);
lean_dec(v_as_x27_4462_);
lean_dec(v_as_4461_);
return v_res_4470_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1(){
_start:
{
lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; 
v___x_4479_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_4480_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1));
v___x_4481_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1));
v___x_4482_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4479_, v___x_4480_, v___x_4481_, v___x_4482_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___boxed(lean_object* v_a_4485_){
_start:
{
lean_object* v_res_4486_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1();
v_res_4486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4486_, 0, _res.v0);
}
return v_res_4486_;
}
}
lean_object* runtime_initialize_Lean_Elab_Notation(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_CodeActions_Attr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_GuardMsgs(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_CodeActions_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_guard__msgs_diff = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_guard__msgs_diff);
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_GuardMsgs(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Notation(uint8_t builtin);
lean_object* initialize_Lean_Server_CodeActions_Attr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_GuardMsgs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_CodeActions_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_GuardMsgs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_GuardMsgs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_GuardMsgs(builtin);
}
#ifdef __cplusplus
}
#endif
