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
lean_object* l_Lean_Elab_Command_getScope___redArg(lean_object*);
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
lean_object* l_Lean_Elab_Command_getRef___redArg(lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_CodeAction_insertBuiltin(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Diff_Action_linePrefix(uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_elabCommandTopLevel(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageLog_empty;
lean_object* l_Lean_Language_SnapshotTask_get___redArg(lean_object*);
lean_object* l_Lean_Language_SnapshotTree_getAll(lean_object*);
lean_object* l_Lean_MessageLog_toList(lean_object*);
lean_object* l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_intercalate(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
lean_object* l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2_value;
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0 = (const lean_object*)&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0_value;
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0;
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1_value)}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_ = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354__value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_();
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "elabGuardPanic"};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__0_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__1_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_GuardMsgs_instImpl___closed__2_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8__value),LEAN_SCALAR_PTR_LITERAL(48, 139, 31, 76, 158, 95, 94, 217)}};
static const lean_ctor_object l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 172, 183, 87, 120, 30, 187, 134)}};
static const lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_19_; 
v_isSharedCheck_19_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_19_ == 0)
{
lean_object* v_unused_20_; 
v_unused_20_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_20_);
v___x_13_ = v___x_11_;
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
else
{
lean_dec(v___x_11_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___x_15_; lean_object* v___x_17_; 
lean_inc(v_defValue_5_);
v___x_15_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_15_, 0, v_name_1_);
lean_ctor_set(v___x_15_, 1, v_defValue_5_);
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 0, v___x_15_);
v___x_17_ = v___x_13_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_18_; 
v_reuseFailAlloc_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_18_, 0, v___x_15_);
v___x_17_ = v_reuseFailAlloc_18_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
return v___x_17_;
}
}
}
else
{
lean_object* v_a_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_28_; 
lean_dec(v_name_1_);
v_a_21_ = lean_ctor_get(v___x_11_, 0);
v_isSharedCheck_28_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_28_ == 0)
{
v___x_23_ = v___x_11_;
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_a_21_);
lean_dec(v___x_11_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
lean_object* v___x_26_; 
if (v_isShared_24_ == 0)
{
v___x_26_ = v___x_23_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_a_21_);
v___x_26_ = v_reuseFailAlloc_27_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
return v___x_26_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_29_, lean_object* v_decl_30_, lean_object* v_ref_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0(v_name_29_, v_decl_30_, v_ref_31_);
lean_dec_ref(v_decl_30_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_51_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__2_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
v___x_52_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__4_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
v___x_53_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__6_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
v___x_54_ = l_Lean_Option_register___at___00__private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4__spec__0(v___x_51_, v___x_52_, v___x_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4____boxed(lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_();
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(lean_object* v_line_59_, lean_object* v_pos_60_){
_start:
{
lean_object* v_line_61_; lean_object* v_column_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v_line_61_ = lean_ctor_get(v_pos_60_, 0);
v_column_62_ = lean_ctor_get(v_pos_60_, 1);
v___x_63_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__0));
v___x_64_ = lean_nat_sub(v_line_61_, v_line_59_);
v___x_65_ = l_Nat_reprFast(v___x_64_);
lean_dec(v___x_64_);
v___x_66_ = lean_string_append(v___x_63_, v___x_65_);
lean_dec_ref(v___x_65_);
v___x_67_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___closed__1));
v___x_68_ = lean_string_append(v___x_66_, v___x_67_);
v___x_69_ = l_Nat_reprFast(v_column_62_);
v___x_70_ = lean_string_append(v___x_68_, v___x_69_);
lean_dec_ref(v___x_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0___boxed(lean_object* v_line_71_, lean_object* v_pos_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(v_line_71_, v_pos_72_);
lean_dec_ref(v_pos_72_);
lean_dec(v_line_71_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString(lean_object* v_msg_85_, lean_object* v_reportPos_x3f_86_){
_start:
{
lean_object* v___y_89_; lean_object* v___y_93_; uint32_t v___y_94_; lean_object* v___y_98_; lean_object* v_str_101_; lean_object* v_pos_110_; lean_object* v_endPos_111_; uint8_t v_severity_112_; lean_object* v_caption_113_; lean_object* v_data_114_; lean_object* v___y_116_; lean_object* v___y_117_; lean_object* v___y_118_; lean_object* v_str_129_; lean_object* v_str_141_; lean_object* v___y_152_; lean_object* v_str_156_; lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v_pos_110_ = lean_ctor_get(v_msg_85_, 1);
lean_inc_ref(v_pos_110_);
v_endPos_111_ = lean_ctor_get(v_msg_85_, 2);
lean_inc(v_endPos_111_);
v_severity_112_ = lean_ctor_get_uint8(v_msg_85_, sizeof(void*)*5 + 1);
v_caption_113_ = lean_ctor_get(v_msg_85_, 3);
v_data_114_ = lean_ctor_get(v_msg_85_, 4);
lean_inc(v_data_114_);
v___x_163_ = l_Lean_MessageData_toString(v_data_114_);
v___x_164_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_165_ = lean_string_dec_eq(v_caption_113_, v___x_164_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_166_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__10));
lean_inc_ref(v_caption_113_);
v___x_167_ = lean_string_append(v_caption_113_, v___x_166_);
v___x_168_ = lean_string_append(v___x_167_, v___x_163_);
lean_dec_ref(v___x_163_);
v_str_156_ = v___x_168_;
goto v___jp_155_;
}
else
{
v_str_156_ = v___x_163_;
goto v___jp_155_;
}
v___jp_88_:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_91_ = lean_string_append(v___y_89_, v___x_90_);
return v___x_91_;
}
v___jp_92_:
{
uint32_t v___x_95_; uint8_t v___x_96_; 
v___x_95_ = 10;
v___x_96_ = lean_uint32_dec_eq(v___y_94_, v___x_95_);
if (v___x_96_ == 0)
{
v___y_89_ = v___y_93_;
goto v___jp_88_;
}
else
{
return v___y_93_;
}
}
v___jp_97_:
{
uint32_t v___x_99_; 
v___x_99_ = 65;
v___y_93_ = v___y_98_;
v___y_94_ = v___x_99_;
goto v___jp_92_;
}
v___jp_100_:
{
lean_object* v___x_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_102_ = lean_string_utf8_byte_size(v_str_101_);
v___x_103_ = lean_unsigned_to_nat(0u);
v___x_104_ = lean_nat_dec_eq(v___x_102_, v___x_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
lean_inc_ref(v_str_101_);
v___x_105_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_105_, 0, v_str_101_);
lean_ctor_set(v___x_105_, 1, v___x_103_);
lean_ctor_set(v___x_105_, 2, v___x_102_);
v___x_106_ = l_String_Slice_Pos_prev_x3f(v___x_105_, v___x_102_);
lean_dec_ref_known(v___x_105_, 3);
if (!lean_is_scalar(v___x_106_))
{
lean_object* v_val_107_; uint8_t v_decide_108_; 
v_val_107_ = lean_ctor_get(v___x_106_, 0);
lean_inc(v_val_107_);
lean_dec_ref_known(v___x_106_, 1);
v_decide_108_ = lean_nat_dec_eq(v_val_107_, v___x_102_);
if (v_decide_108_ == 0)
{
uint32_t v___x_109_; 
v___x_109_ = lean_string_utf8_get_fast(v_str_101_, v_val_107_);
lean_dec(v_val_107_);
v___y_93_ = v_str_101_;
v___y_94_ = v___x_109_;
goto v___jp_92_;
}
else
{
lean_dec(v_val_107_);
v___y_98_ = v_str_101_;
goto v___jp_97_;
}
}
else
{
v___y_98_ = v_str_101_;
goto v___jp_97_;
}
}
else
{
v___y_89_ = v_str_101_;
goto v___jp_88_;
}
}
v___jp_115_:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_119_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__1));
v___x_120_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(v___y_117_, v_pos_110_);
lean_dec_ref(v_pos_110_);
v___x_121_ = lean_string_append(v___x_119_, v___x_120_);
lean_dec_ref(v___x_120_);
v___x_122_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__2));
v___x_123_ = lean_string_append(v___x_121_, v___x_122_);
v___x_124_ = lean_string_append(v___x_123_, v___y_118_);
lean_dec_ref(v___y_118_);
v___x_125_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_126_ = lean_string_append(v___x_124_, v___x_125_);
v___x_127_ = lean_string_append(v___x_126_, v___y_116_);
lean_dec_ref(v___y_116_);
v_str_101_ = v___x_127_;
goto v___jp_100_;
}
v___jp_128_:
{
if (lean_obj_tag(v_reportPos_x3f_86_) == 1)
{
if (!lean_is_scalar(v_endPos_111_))
{
lean_object* v_val_132_; lean_object* v_val_133_; lean_object* v_line_134_; lean_object* v_column_135_; lean_object* v_line_136_; uint8_t v___x_137_; 
v_val_132_ = lean_ctor_get(v_endPos_111_, 0);
lean_inc(v_val_132_);
lean_dec_ref_known(v_endPos_111_, 1);
v_val_133_ = lean_ctor_get(v_reportPos_x3f_86_, 0);
v_line_134_ = lean_ctor_get(v_val_132_, 0);
v_column_135_ = lean_ctor_get(v_val_132_, 1);
v_line_136_ = lean_ctor_get(v_pos_110_, 0);
v___x_137_ = lean_nat_dec_eq(v_line_134_, v_line_136_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; 
v___x_138_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(v_val_133_, v_val_132_);
lean_dec(v_val_132_);
v___y_116_ = v_str_129_;
v___y_117_ = v_val_133_;
v___y_118_ = v___x_138_;
goto v___jp_115_;
}
else
{
lean_object* v___x_139_; 
lean_inc(v_column_135_);
lean_dec(v_val_132_);
v___x_139_ = l_Nat_reprFast(v_column_135_);
lean_dec(v_column_135_);
v___y_116_ = v_str_129_;
v___y_117_ = v_val_133_;
v___y_118_ = v___x_139_;
goto v___jp_115_;
}
}
else
{
lean_object* v_val_130_; lean_object* v___x_131_; 
v_val_130_ = lean_ctor_get(v_reportPos_x3f_86_, 0);
v___x_131_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__3));
v___y_116_ = v_str_129_;
v___y_117_ = v_val_130_;
v___y_118_ = v___x_131_;
goto v___jp_115_;
}
}
else
{
lean_dec(v_endPos_111_);
lean_dec_ref(v_pos_110_);
v_str_101_ = v_str_129_;
goto v___jp_100_;
}
}
v___jp_140_:
{
uint8_t v___x_142_; 
v___x_142_ = l_Lean_Message_isTrace(v_msg_85_);
lean_dec_ref(v_msg_85_);
if (v___x_142_ == 0)
{
switch(v_severity_112_)
{
case 0:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__4));
v___x_144_ = lean_string_append(v___x_143_, v_str_141_);
lean_dec_ref(v_str_141_);
v_str_129_ = v___x_144_;
goto v___jp_128_;
}
case 1:
{
lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_145_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__5));
v___x_146_ = lean_string_append(v___x_145_, v_str_141_);
lean_dec_ref(v_str_141_);
v_str_129_ = v___x_146_;
goto v___jp_128_;
}
case 2:
{
lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_147_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__6));
v___x_148_ = lean_string_append(v___x_147_, v_str_141_);
lean_dec_ref(v_str_141_);
v_str_129_ = v___x_148_;
goto v___jp_128_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__7));
v___x_150_ = lean_string_append(v___x_149_, v_str_141_);
lean_dec_ref(v_str_141_);
v_str_129_ = v___x_150_;
goto v___jp_128_;
}
}
v___jp_151_:
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8));
v___x_154_ = lean_string_append(v___x_153_, v___y_152_);
lean_dec_ref(v___y_152_);
v_str_141_ = v___x_154_;
goto v___jp_140_;
}
v___jp_155_:
{
lean_object* v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_157_ = lean_string_utf8_byte_size(v_str_156_);
v___x_158_ = lean_unsigned_to_nat(1u);
v___x_159_ = lean_nat_dec_le(v___x_158_, v___x_157_);
if (v___x_159_ == 0)
{
v___y_152_ = v_str_156_;
goto v___jp_151_;
}
else
{
lean_object* v___x_160_; lean_object* v___x_161_; uint8_t v___x_162_; 
v___x_160_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_161_ = lean_unsigned_to_nat(0u);
v___x_162_ = lean_string_memcmp(v_str_156_, v___x_160_, v___x_161_, v___x_161_, v___x_158_);
if (v___x_162_ == 0)
{
v___y_152_ = v_str_156_;
goto v___jp_151_;
}
else
{
v_str_141_ = v_str_156_;
goto v___jp_140_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___boxed(lean_object* v_msg_169_, lean_object* v_reportPos_x3f_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString(v_msg_169_, v_reportPos_x3f_170_);
lean_dec(v_reportPos_x3f_170_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorIdx___impl(uint8_t v_x_173_){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_174_ = lean_box(v_x_173_);
v___x_175_ = lean_obj_tag_nat(v___x_174_);
lean_dec(v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorIdx___impl___boxed(lean_object* v_x_176_){
_start:
{
uint8_t v_x_4__boxed_177_; lean_object* v_res_178_; 
v_x_4__boxed_177_ = lean_unbox(v_x_176_);
v_res_178_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorIdx___impl(v_x_4__boxed_177_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___redArg(lean_object* v_k_179_){
_start:
{
lean_inc(v_k_179_);
return v_k_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___redArg___boxed(lean_object* v_k_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___redArg(v_k_180_);
lean_dec(v_k_180_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim(lean_object* v_motive_182_, lean_object* v_ctorIdx_183_, uint8_t v_t_184_, lean_object* v_h_185_, lean_object* v_k_186_){
_start:
{
lean_inc(v_k_186_);
return v_k_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim___boxed(lean_object* v_motive_187_, lean_object* v_ctorIdx_188_, lean_object* v_t_189_, lean_object* v_h_190_, lean_object* v_k_191_){
_start:
{
uint8_t v_t_boxed_192_; lean_object* v_res_193_; 
v_t_boxed_192_ = lean_unbox(v_t_189_);
v_res_193_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_ctorElim(v_motive_187_, v_ctorIdx_188_, v_t_boxed_192_, v_h_190_, v_k_191_);
lean_dec(v_k_191_);
lean_dec(v_ctorIdx_188_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___redArg(lean_object* v_check_194_){
_start:
{
lean_inc(v_check_194_);
return v_check_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___redArg___boxed(lean_object* v_check_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___redArg(v_check_195_);
lean_dec(v_check_195_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim(lean_object* v_motive_197_, uint8_t v_t_198_, lean_object* v_h_199_, lean_object* v_check_200_){
_start:
{
lean_inc(v_check_200_);
return v_check_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim___boxed(lean_object* v_motive_201_, lean_object* v_t_202_, lean_object* v_h_203_, lean_object* v_check_204_){
_start:
{
uint8_t v_t_boxed_205_; lean_object* v_res_206_; 
v_t_boxed_205_ = lean_unbox(v_t_202_);
v_res_206_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_check_elim(v_motive_201_, v_t_boxed_205_, v_h_203_, v_check_204_);
lean_dec(v_check_204_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___redArg(lean_object* v_drop_207_){
_start:
{
lean_inc(v_drop_207_);
return v_drop_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___redArg___boxed(lean_object* v_drop_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___redArg(v_drop_208_);
lean_dec(v_drop_208_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim(lean_object* v_motive_210_, uint8_t v_t_211_, lean_object* v_h_212_, lean_object* v_drop_213_){
_start:
{
lean_inc(v_drop_213_);
return v_drop_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim___boxed(lean_object* v_motive_214_, lean_object* v_t_215_, lean_object* v_h_216_, lean_object* v_drop_217_){
_start:
{
uint8_t v_t_boxed_218_; lean_object* v_res_219_; 
v_t_boxed_218_ = lean_unbox(v_t_215_);
v_res_219_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_drop_elim(v_motive_214_, v_t_boxed_218_, v_h_216_, v_drop_217_);
lean_dec(v_drop_217_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___redArg(lean_object* v_pass_220_){
_start:
{
lean_inc(v_pass_220_);
return v_pass_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___redArg___boxed(lean_object* v_pass_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___redArg(v_pass_221_);
lean_dec(v_pass_221_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim(lean_object* v_motive_223_, uint8_t v_t_224_, lean_object* v_h_225_, lean_object* v_pass_226_){
_start:
{
lean_inc(v_pass_226_);
return v_pass_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim___boxed(lean_object* v_motive_227_, lean_object* v_t_228_, lean_object* v_h_229_, lean_object* v_pass_230_){
_start:
{
uint8_t v_t_boxed_231_; lean_object* v_res_232_; 
v_t_boxed_231_ = lean_unbox(v_t_228_);
v_res_232_ = l_Lean_Elab_Tactic_GuardMsgs_FilterSpec_pass_elim(v_motive_227_, v_t_boxed_231_, v_h_229_, v_pass_230_);
lean_dec(v_pass_230_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorIdx___impl(uint8_t v_x_233_){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = lean_box(v_x_233_);
v___x_235_ = lean_obj_tag_nat(v___x_234_);
lean_dec(v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorIdx___impl___boxed(lean_object* v_x_236_){
_start:
{
uint8_t v_x_4__boxed_237_; lean_object* v_res_238_; 
v_x_4__boxed_237_ = lean_unbox(v_x_236_);
v_res_238_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorIdx___impl(v_x_4__boxed_237_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___redArg(lean_object* v_k_239_){
_start:
{
lean_inc(v_k_239_);
return v_k_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___redArg___boxed(lean_object* v_k_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___redArg(v_k_240_);
lean_dec(v_k_240_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim(lean_object* v_motive_242_, lean_object* v_ctorIdx_243_, uint8_t v_t_244_, lean_object* v_h_245_, lean_object* v_k_246_){
_start:
{
lean_inc(v_k_246_);
return v_k_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim___boxed(lean_object* v_motive_247_, lean_object* v_ctorIdx_248_, lean_object* v_t_249_, lean_object* v_h_250_, lean_object* v_k_251_){
_start:
{
uint8_t v_t_boxed_252_; lean_object* v_res_253_; 
v_t_boxed_252_ = lean_unbox(v_t_249_);
v_res_253_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_ctorElim(v_motive_247_, v_ctorIdx_248_, v_t_boxed_252_, v_h_250_, v_k_251_);
lean_dec(v_k_251_);
lean_dec(v_ctorIdx_248_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___redArg(lean_object* v_exact_254_){
_start:
{
lean_inc(v_exact_254_);
return v_exact_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___redArg___boxed(lean_object* v_exact_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___redArg(v_exact_255_);
lean_dec(v_exact_255_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim(lean_object* v_motive_257_, uint8_t v_t_258_, lean_object* v_h_259_, lean_object* v_exact_260_){
_start:
{
lean_inc(v_exact_260_);
return v_exact_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim___boxed(lean_object* v_motive_261_, lean_object* v_t_262_, lean_object* v_h_263_, lean_object* v_exact_264_){
_start:
{
uint8_t v_t_boxed_265_; lean_object* v_res_266_; 
v_t_boxed_265_ = lean_unbox(v_t_262_);
v_res_266_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_exact_elim(v_motive_261_, v_t_boxed_265_, v_h_263_, v_exact_264_);
lean_dec(v_exact_264_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___redArg(lean_object* v_normalized_267_){
_start:
{
lean_inc(v_normalized_267_);
return v_normalized_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___redArg___boxed(lean_object* v_normalized_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___redArg(v_normalized_268_);
lean_dec(v_normalized_268_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim(lean_object* v_motive_270_, uint8_t v_t_271_, lean_object* v_h_272_, lean_object* v_normalized_273_){
_start:
{
lean_inc(v_normalized_273_);
return v_normalized_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim___boxed(lean_object* v_motive_274_, lean_object* v_t_275_, lean_object* v_h_276_, lean_object* v_normalized_277_){
_start:
{
uint8_t v_t_boxed_278_; lean_object* v_res_279_; 
v_t_boxed_278_ = lean_unbox(v_t_275_);
v_res_279_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_normalized_elim(v_motive_274_, v_t_boxed_278_, v_h_276_, v_normalized_277_);
lean_dec(v_normalized_277_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___redArg(lean_object* v_lax_280_){
_start:
{
lean_inc(v_lax_280_);
return v_lax_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___redArg___boxed(lean_object* v_lax_281_){
_start:
{
lean_object* v_res_282_; 
v_res_282_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___redArg(v_lax_281_);
lean_dec(v_lax_281_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim(lean_object* v_motive_283_, uint8_t v_t_284_, lean_object* v_h_285_, lean_object* v_lax_286_){
_start:
{
lean_inc(v_lax_286_);
return v_lax_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim___boxed(lean_object* v_motive_287_, lean_object* v_t_288_, lean_object* v_h_289_, lean_object* v_lax_290_){
_start:
{
uint8_t v_t_boxed_291_; lean_object* v_res_292_; 
v_t_boxed_291_ = lean_unbox(v_t_288_);
v_res_292_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_lax_elim(v_motive_287_, v_t_boxed_291_, v_h_289_, v_lax_290_);
lean_dec(v_lax_290_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorIdx___impl(uint8_t v_x_293_){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_294_ = lean_box(v_x_293_);
v___x_295_ = lean_obj_tag_nat(v___x_294_);
lean_dec(v___x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorIdx___impl___boxed(lean_object* v_x_296_){
_start:
{
uint8_t v_x_4__boxed_297_; lean_object* v_res_298_; 
v_x_4__boxed_297_ = lean_unbox(v_x_296_);
v_res_298_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorIdx___impl(v_x_4__boxed_297_);
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___redArg(lean_object* v_k_299_){
_start:
{
lean_inc(v_k_299_);
return v_k_299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___redArg___boxed(lean_object* v_k_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___redArg(v_k_300_);
lean_dec(v_k_300_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim(lean_object* v_motive_302_, lean_object* v_ctorIdx_303_, uint8_t v_t_304_, lean_object* v_h_305_, lean_object* v_k_306_){
_start:
{
lean_inc(v_k_306_);
return v_k_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim___boxed(lean_object* v_motive_307_, lean_object* v_ctorIdx_308_, lean_object* v_t_309_, lean_object* v_h_310_, lean_object* v_k_311_){
_start:
{
uint8_t v_t_boxed_312_; lean_object* v_res_313_; 
v_t_boxed_312_ = lean_unbox(v_t_309_);
v_res_313_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_ctorElim(v_motive_307_, v_ctorIdx_308_, v_t_boxed_312_, v_h_310_, v_k_311_);
lean_dec(v_k_311_);
lean_dec(v_ctorIdx_308_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___redArg(lean_object* v_exact_314_){
_start:
{
lean_inc(v_exact_314_);
return v_exact_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___redArg___boxed(lean_object* v_exact_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___redArg(v_exact_315_);
lean_dec(v_exact_315_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim(lean_object* v_motive_317_, uint8_t v_t_318_, lean_object* v_h_319_, lean_object* v_exact_320_){
_start:
{
lean_inc(v_exact_320_);
return v_exact_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim___boxed(lean_object* v_motive_321_, lean_object* v_t_322_, lean_object* v_h_323_, lean_object* v_exact_324_){
_start:
{
uint8_t v_t_boxed_325_; lean_object* v_res_326_; 
v_t_boxed_325_ = lean_unbox(v_t_322_);
v_res_326_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_exact_elim(v_motive_321_, v_t_boxed_325_, v_h_323_, v_exact_324_);
lean_dec(v_exact_324_);
return v_res_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___redArg(lean_object* v_sorted_327_){
_start:
{
lean_inc(v_sorted_327_);
return v_sorted_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___redArg___boxed(lean_object* v_sorted_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___redArg(v_sorted_328_);
lean_dec(v_sorted_328_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim(lean_object* v_motive_330_, uint8_t v_t_331_, lean_object* v_h_332_, lean_object* v_sorted_333_){
_start:
{
lean_inc(v_sorted_333_);
return v_sorted_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim___boxed(lean_object* v_motive_334_, lean_object* v_t_335_, lean_object* v_h_336_, lean_object* v_sorted_337_){
_start:
{
uint8_t v_t_boxed_338_; lean_object* v_res_339_; 
v_t_boxed_338_ = lean_unbox(v_t_335_);
v_res_339_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_sorted_elim(v_motive_334_, v_t_boxed_338_, v_h_336_, v_sorted_337_);
lean_dec(v_sorted_337_);
return v_res_339_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_340_ = lean_box(0);
v___x_341_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_342_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_342_, 0, v___x_341_);
lean_ctor_set(v___x_342_, 1, v___x_340_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg(){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___closed__0);
v___x_345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg___boxed(lean_object* v___y_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0(lean_object* v_00_u03b1_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___boxed(lean_object* v_00_u03b1_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0(v_00_u03b1_353_, v___y_354_, v___y_355_);
lean_dec(v___y_355_);
lean_dec_ref(v___y_354_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction(lean_object* v_action_x3f_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
if (lean_obj_tag(v_action_x3f_375_) == 1)
{
lean_object* v_val_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_410_; 
v_val_379_ = lean_ctor_get(v_action_x3f_375_, 0);
v_isSharedCheck_410_ = !lean_is_exclusive(v_action_x3f_375_);
if (v_isSharedCheck_410_ == 0)
{
v___x_381_ = v_action_x3f_375_;
v_isShared_382_ = v_isSharedCheck_410_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_val_379_);
lean_dec(v_action_x3f_375_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_410_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; uint8_t v___x_384_; 
v___x_383_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__1));
lean_inc(v_val_379_);
v___x_384_ = l_Lean_Syntax_isOfKind(v_val_379_, v___x_383_);
if (v___x_384_ == 0)
{
lean_object* v___x_385_; 
lean_del_object(v___x_381_);
lean_dec(v_val_379_);
v___x_385_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_385_;
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_386_ = lean_unsigned_to_nat(0u);
v___x_387_ = l_Lean_Syntax_getArg(v_val_379_, v___x_386_);
lean_dec(v_val_379_);
v___x_388_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__4));
lean_inc(v___x_387_);
v___x_389_ = l_Lean_Syntax_isOfKind(v___x_387_, v___x_388_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_390_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__6));
lean_inc(v___x_387_);
v___x_391_ = l_Lean_Syntax_isOfKind(v___x_387_, v___x_390_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_392_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___closed__8));
v___x_393_ = l_Lean_Syntax_isOfKind(v___x_387_, v___x_392_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; 
lean_del_object(v___x_381_);
v___x_394_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_394_;
}
else
{
uint8_t v___x_395_; lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_395_ = 2;
v___x_396_ = lean_box(v___x_395_);
if (v_isShared_382_ == 0)
{
lean_ctor_set_tag(v___x_381_, 0);
lean_ctor_set(v___x_381_, 0, v___x_396_);
v___x_398_ = v___x_381_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_396_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
else
{
uint8_t v___x_400_; lean_object* v___x_401_; lean_object* v___x_403_; 
lean_dec(v___x_387_);
v___x_400_ = 1;
v___x_401_ = lean_box(v___x_400_);
if (v_isShared_382_ == 0)
{
lean_ctor_set_tag(v___x_381_, 0);
lean_ctor_set(v___x_381_, 0, v___x_401_);
v___x_403_ = v___x_381_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v___x_401_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
else
{
uint8_t v___x_405_; lean_object* v___x_406_; lean_object* v___x_408_; 
lean_dec(v___x_387_);
v___x_405_ = 0;
v___x_406_ = lean_box(v___x_405_);
if (v_isShared_382_ == 0)
{
lean_ctor_set_tag(v___x_381_, 0);
lean_ctor_set(v___x_381_, 0, v___x_406_);
v___x_408_ = v___x_381_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___x_406_);
v___x_408_ = v_reuseFailAlloc_409_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
return v___x_408_;
}
}
}
}
}
else
{
uint8_t v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
lean_dec(v_action_x3f_375_);
v___x_411_ = 0;
v___x_412_ = lean_box(v___x_411_);
v___x_413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_413_, 0, v___x_412_);
return v___x_413_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction___boxed(lean_object* v_action_x3f_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction(v_action_x3f_414_, v_a_415_, v_a_416_);
lean_dec(v_a_416_);
lean_dec_ref(v_a_415_);
return v_res_418_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0(uint8_t v___x_419_, lean_object* v_x_420_){
_start:
{
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0___boxed(lean_object* v___x_421_, lean_object* v_x_422_){
_start:
{
uint8_t v___x_492__boxed_423_; uint8_t v_res_424_; lean_object* v_r_425_; 
v___x_492__boxed_423_ = lean_unbox(v___x_421_);
v_res_424_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0(v___x_492__boxed_423_, v_x_422_);
lean_dec_ref(v_x_422_);
v_r_425_ = lean_box(v_res_424_);
return v_r_425_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1(uint8_t v___x_426_, lean_object* v_msg_427_){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = l_Lean_Message_isTrace(v_msg_427_);
if (v___x_428_ == 0)
{
uint8_t v_severity_429_; uint8_t v___x_430_; uint8_t v___x_431_; 
v_severity_429_ = lean_ctor_get_uint8(v_msg_427_, sizeof(void*)*5 + 1);
v___x_430_ = 2;
v___x_431_ = l_Lean_instBEqMessageSeverity_beq(v_severity_429_, v___x_430_);
return v___x_431_;
}
else
{
return v___x_426_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1___boxed(lean_object* v___x_432_, lean_object* v_msg_433_){
_start:
{
uint8_t v___x_498__boxed_434_; uint8_t v_res_435_; lean_object* v_r_436_; 
v___x_498__boxed_434_ = lean_unbox(v___x_432_);
v_res_435_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1(v___x_498__boxed_434_, v_msg_433_);
lean_dec_ref(v_msg_433_);
v_r_436_ = lean_box(v_res_435_);
return v_r_436_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2(uint8_t v___x_437_, lean_object* v_msg_438_){
_start:
{
uint8_t v___x_439_; 
v___x_439_ = l_Lean_Message_isTrace(v_msg_438_);
if (v___x_439_ == 0)
{
uint8_t v_severity_440_; uint8_t v___x_441_; uint8_t v___x_442_; 
v_severity_440_ = lean_ctor_get_uint8(v_msg_438_, sizeof(void*)*5 + 1);
v___x_441_ = 1;
v___x_442_ = l_Lean_instBEqMessageSeverity_beq(v_severity_440_, v___x_441_);
return v___x_442_;
}
else
{
return v___x_437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2___boxed(lean_object* v___x_443_, lean_object* v_msg_444_){
_start:
{
uint8_t v___x_507__boxed_445_; uint8_t v_res_446_; lean_object* v_r_447_; 
v___x_507__boxed_445_ = lean_unbox(v___x_443_);
v_res_446_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2(v___x_507__boxed_445_, v_msg_444_);
lean_dec_ref(v_msg_444_);
v_r_447_ = lean_box(v_res_446_);
return v_r_447_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3(uint8_t v___x_448_, lean_object* v_msg_449_){
_start:
{
uint8_t v___x_450_; 
v___x_450_ = l_Lean_Message_isTrace(v_msg_449_);
if (v___x_450_ == 0)
{
uint8_t v_severity_451_; uint8_t v___x_452_; uint8_t v___x_453_; 
v_severity_451_ = lean_ctor_get_uint8(v_msg_449_, sizeof(void*)*5 + 1);
v___x_452_ = 0;
v___x_453_ = l_Lean_instBEqMessageSeverity_beq(v_severity_451_, v___x_452_);
return v___x_453_;
}
else
{
return v___x_448_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3___boxed(lean_object* v___x_454_, lean_object* v_msg_455_){
_start:
{
uint8_t v___x_516__boxed_456_; uint8_t v_res_457_; lean_object* v_r_458_; 
v___x_516__boxed_456_ = lean_unbox(v___x_454_);
v_res_457_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3(v___x_516__boxed_456_, v_msg_455_);
lean_dec_ref(v_msg_455_);
v_r_458_ = lean_box(v_res_457_);
return v_r_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(lean_object* v_x_484_){
_start:
{
lean_object* v___x_486_; uint8_t v___x_487_; 
v___x_486_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__1));
lean_inc(v_x_484_);
v___x_487_ = l_Lean_Syntax_isOfKind(v_x_484_, v___x_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; 
lean_dec(v_x_484_);
v___x_488_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_488_;
}
else
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_489_ = lean_unsigned_to_nat(0u);
v___x_490_ = l_Lean_Syntax_getArg(v_x_484_, v___x_489_);
lean_dec(v_x_484_);
v___x_491_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__3));
lean_inc(v___x_490_);
v___x_492_ = l_Lean_Syntax_isOfKind(v___x_490_, v___x_491_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_493_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__5));
lean_inc(v___x_490_);
v___x_494_ = l_Lean_Syntax_isOfKind(v___x_490_, v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; uint8_t v___x_496_; 
v___x_495_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__7));
lean_inc(v___x_490_);
v___x_496_ = l_Lean_Syntax_isOfKind(v___x_490_, v___x_495_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__9));
lean_inc(v___x_490_);
v___x_498_ = l_Lean_Syntax_isOfKind(v___x_490_, v___x_497_);
if (v___x_498_ == 0)
{
lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_499_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__11));
v___x_500_ = l_Lean_Syntax_isOfKind(v___x_490_, v___x_499_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_501_;
}
else
{
lean_object* v___x_502_; lean_object* v___f_503_; lean_object* v___x_504_; 
v___x_502_ = lean_box(v___x_500_);
v___f_503_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_503_, 0, v___x_502_);
v___x_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_504_, 0, v___f_503_);
return v___x_504_;
}
}
else
{
lean_object* v___x_505_; lean_object* v___f_506_; lean_object* v___x_507_; 
lean_dec(v___x_490_);
v___x_505_ = lean_box(v___x_496_);
v___f_506_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_506_, 0, v___x_505_);
v___x_507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_507_, 0, v___f_506_);
return v___x_507_;
}
}
else
{
lean_object* v___x_508_; lean_object* v___f_509_; lean_object* v___x_510_; 
lean_dec(v___x_490_);
v___x_508_ = lean_box(v___x_494_);
v___f_509_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_509_, 0, v___x_508_);
v___x_510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_510_, 0, v___f_509_);
return v___x_510_;
}
}
else
{
lean_object* v___x_511_; lean_object* v___f_512_; lean_object* v___x_513_; 
lean_dec(v___x_490_);
v___x_511_ = lean_box(v___x_492_);
v___f_512_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___lam__3___boxed), 2, 1);
lean_closure_set(v___f_512_, 0, v___x_511_);
v___x_513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_513_, 0, v___f_512_);
return v___x_513_;
}
}
else
{
lean_object* v___f_514_; lean_object* v___x_515_; 
lean_dec(v___x_490_);
v___f_514_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__12));
v___x_515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_515_, 0, v___f_514_);
return v___x_515_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___boxed(lean_object* v_x_516_, lean_object* v_a_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(v_x_516_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity(lean_object* v_x_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(v_x_519_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___boxed(lean_object* v_x_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity(v_x_524_, v_a_525_, v_a_526_);
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
return v_res_528_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0(lean_object* v_x_529_){
_start:
{
uint8_t v___x_530_; 
v___x_530_ = 0;
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0___boxed(lean_object* v_x_531_){
_start:
{
uint8_t v_res_532_; lean_object* v_r_533_; 
v_res_532_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__0(v_x_531_);
lean_dec_ref(v_x_531_);
v_r_533_ = lean_box(v_res_532_);
return v_r_533_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1(lean_object* v_snd_534_, lean_object* v___y_535_){
_start:
{
if (!lean_is_scalar(v_snd_534_))
{
lean_object* v_val_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v_val_537_ = lean_ctor_get(v_snd_534_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v_snd_534_, 1);
v___x_538_ = lean_apply_1(v_val_537_, v___y_535_);
v___x_539_ = lean_unbox(v___x_538_);
return v___x_539_;
}
else
{
uint8_t v___x_536_; 
lean_dec_ref(v___y_535_);
v___x_536_ = 0;
return v___x_536_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1___boxed(lean_object* v_snd_540_, lean_object* v___y_541_){
_start:
{
uint8_t v_res_542_; lean_object* v_r_543_; 
v_res_542_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1(v_snd_540_, v___y_541_);
v_r_543_ = lean_box(v_res_542_);
return v_r_543_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0(lean_object* v_a_544_, lean_object* v_snd_545_, uint8_t v_a_546_, lean_object* v___y_547_){
_start:
{
lean_object* v___x_548_; uint8_t v___x_549_; 
lean_inc_ref(v___y_547_);
v___x_548_ = lean_apply_1(v_a_544_, v___y_547_);
v___x_549_ = lean_unbox(v___x_548_);
if (v___x_549_ == 0)
{
if (!lean_is_scalar(v_snd_545_))
{
lean_object* v_val_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v_val_551_ = lean_ctor_get(v_snd_545_, 0);
lean_inc(v_val_551_);
lean_dec_ref_known(v_snd_545_, 1);
v___x_552_ = lean_apply_1(v_val_551_, v___y_547_);
v___x_553_ = lean_unbox(v___x_552_);
return v___x_553_;
}
else
{
uint8_t v___x_550_; 
lean_dec_ref(v___y_547_);
v___x_550_ = 2;
return v___x_550_;
}
}
else
{
lean_dec_ref(v___y_547_);
lean_dec(v_snd_545_);
return v_a_546_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0___boxed(lean_object* v_a_554_, lean_object* v_snd_555_, lean_object* v_a_556_, lean_object* v___y_557_){
_start:
{
uint8_t v_a_4750__boxed_558_; uint8_t v_res_559_; lean_object* v_r_560_; 
v_a_4750__boxed_558_ = lean_unbox(v_a_556_);
v_res_559_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0(v_a_554_, v_snd_555_, v_a_4750__boxed_558_, v___y_557_);
v_r_560_ = lean_box(v_res_559_);
return v_r_560_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0(lean_object* v_as_621_, size_t v_sz_622_, size_t v_i_623_, lean_object* v_b_624_, lean_object* v___y_625_, lean_object* v___y_626_){
_start:
{
lean_object* v_a_629_; uint8_t v___x_633_; 
v___x_633_ = lean_usize_dec_lt(v_i_623_, v_sz_622_);
if (v___x_633_ == 0)
{
lean_object* v___x_634_; 
v___x_634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_634_, 0, v_b_624_);
return v___x_634_;
}
else
{
lean_object* v_snd_635_; lean_object* v_snd_636_; lean_object* v_snd_637_; lean_object* v_fst_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_945_; 
v_snd_635_ = lean_ctor_get(v_b_624_, 1);
lean_inc(v_snd_635_);
v_snd_636_ = lean_ctor_get(v_snd_635_, 1);
lean_inc(v_snd_636_);
v_snd_637_ = lean_ctor_get(v_snd_636_, 1);
lean_inc(v_snd_637_);
v_fst_638_ = lean_ctor_get(v_b_624_, 0);
v_isSharedCheck_945_ = !lean_is_exclusive(v_b_624_);
if (v_isSharedCheck_945_ == 0)
{
lean_object* v_unused_946_; 
v_unused_946_ = lean_ctor_get(v_b_624_, 1);
lean_dec(v_unused_946_);
v___x_640_ = v_b_624_;
v_isShared_641_ = v_isSharedCheck_945_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_fst_638_);
lean_dec(v_b_624_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_945_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v_fst_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_943_; 
v_fst_642_ = lean_ctor_get(v_snd_635_, 0);
v_isSharedCheck_943_ = !lean_is_exclusive(v_snd_635_);
if (v_isSharedCheck_943_ == 0)
{
lean_object* v_unused_944_; 
v_unused_944_ = lean_ctor_get(v_snd_635_, 1);
lean_dec(v_unused_944_);
v___x_644_ = v_snd_635_;
v_isShared_645_ = v_isSharedCheck_943_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_fst_642_);
lean_dec(v_snd_635_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_943_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v_fst_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_941_; 
v_fst_646_ = lean_ctor_get(v_snd_636_, 0);
v_isSharedCheck_941_ = !lean_is_exclusive(v_snd_636_);
if (v_isSharedCheck_941_ == 0)
{
lean_object* v_unused_942_; 
v_unused_942_ = lean_ctor_get(v_snd_636_, 1);
lean_dec(v_unused_942_);
v___x_648_ = v_snd_636_;
v_isShared_649_ = v_isSharedCheck_941_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_fst_646_);
lean_dec(v_snd_636_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_941_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v_fst_650_; lean_object* v_snd_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_940_; 
v_fst_650_ = lean_ctor_get(v_snd_637_, 0);
v_snd_651_ = lean_ctor_get(v_snd_637_, 1);
v_isSharedCheck_940_ = !lean_is_exclusive(v_snd_637_);
if (v_isSharedCheck_940_ == 0)
{
v___x_653_ = v_snd_637_;
v_isShared_654_ = v_isSharedCheck_940_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_snd_651_);
lean_inc(v_fst_650_);
lean_dec(v_snd_637_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_940_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v_a_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v_a_655_ = lean_array_uget_borrowed(v_as_621_, v_i_623_);
v___x_656_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1));
lean_inc(v_a_655_);
v___x_657_ = l_Lean_Syntax_isOfKind(v_a_655_, v___x_656_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; 
v___x_658_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_658_) == 0)
{
lean_object* v___x_660_; 
lean_dec_ref_known(v___x_658_, 1);
if (v_isShared_654_ == 0)
{
v___x_660_ = v___x_653_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_fst_650_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_snd_651_);
v___x_660_ = v_reuseFailAlloc_670_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_662_; 
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 1, v___x_660_);
v___x_662_ = v___x_648_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_fst_646_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v___x_660_);
v___x_662_ = v_reuseFailAlloc_669_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_664_; 
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 1, v___x_662_);
v___x_664_ = v___x_644_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v_fst_642_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v___x_662_);
v___x_664_ = v_reuseFailAlloc_668_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
lean_object* v___x_666_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 1, v___x_664_);
v___x_666_ = v___x_640_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v_fst_638_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v___x_664_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
v_a_629_ = v___x_666_;
goto v___jp_628_;
}
}
}
}
}
else
{
lean_object* v_a_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_678_; 
lean_del_object(v___x_653_);
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_del_object(v___x_648_);
lean_dec(v_fst_646_);
lean_del_object(v___x_644_);
lean_dec(v_fst_642_);
lean_del_object(v___x_640_);
lean_dec(v_fst_638_);
v_a_671_ = lean_ctor_get(v___x_658_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v___x_658_);
if (v_isSharedCheck_678_ == 0)
{
v___x_673_ = v___x_658_;
v_isShared_674_ = v_isSharedCheck_678_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_a_671_);
lean_dec(v___x_658_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_678_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v___x_676_; 
if (v_isShared_674_ == 0)
{
v___x_676_ = v___x_673_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_a_671_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v_action_x3f_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_679_ = lean_unsigned_to_nat(0u);
v___x_680_ = l_Lean_Syntax_getArg(v_a_655_, v___x_679_);
v___x_721_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__3));
lean_inc(v___x_680_);
v___x_722_ = l_Lean_Syntax_isOfKind(v___x_680_, v___x_721_);
if (v___x_722_ == 0)
{
lean_object* v___x_723_; uint8_t v___x_724_; 
lean_del_object(v___x_653_);
lean_del_object(v___x_648_);
lean_del_object(v___x_644_);
lean_del_object(v___x_640_);
v___x_723_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__5));
lean_inc(v___x_680_);
v___x_724_ = l_Lean_Syntax_isOfKind(v___x_680_, v___x_723_);
if (v___x_724_ == 0)
{
lean_object* v___x_725_; uint8_t v_reportPositions_726_; 
v___x_725_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__7));
lean_inc(v___x_680_);
v_reportPositions_726_ = l_Lean_Syntax_isOfKind(v___x_680_, v___x_725_);
if (v_reportPositions_726_ == 0)
{
lean_object* v___x_727_; uint8_t v___x_728_; 
v___x_727_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__9));
lean_inc(v___x_680_);
v___x_728_ = l_Lean_Syntax_isOfKind(v___x_680_, v___x_727_);
if (v___x_728_ == 0)
{
lean_object* v___x_729_; uint8_t v___x_730_; 
v___x_729_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__11));
lean_inc(v___x_680_);
v___x_730_ = l_Lean_Syntax_isOfKind(v___x_680_, v___x_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; 
lean_dec(v___x_680_);
v___x_731_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_731_) == 0)
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
lean_dec_ref_known(v___x_731_, 1);
v___x_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_732_, 0, v_fst_650_);
lean_ctor_set(v___x_732_, 1, v_snd_651_);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v_fst_646_);
lean_ctor_set(v___x_733_, 1, v___x_732_);
v___x_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_734_, 0, v_fst_642_);
lean_ctor_set(v___x_734_, 1, v___x_733_);
v___x_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_735_, 0, v_fst_638_);
lean_ctor_set(v___x_735_, 1, v___x_734_);
v_a_629_ = v___x_735_;
goto v___jp_628_;
}
else
{
lean_object* v_a_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_743_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_736_ = lean_ctor_get(v___x_731_, 0);
v_isSharedCheck_743_ = !lean_is_exclusive(v___x_731_);
if (v_isSharedCheck_743_ == 0)
{
v___x_738_ = v___x_731_;
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_a_736_);
lean_dec(v___x_731_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_743_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
lean_object* v___x_741_; 
if (v_isShared_739_ == 0)
{
v___x_741_ = v___x_738_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_a_736_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
return v___x_741_;
}
}
}
}
else
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_744_ = lean_unsigned_to_nat(2u);
v___x_745_ = l_Lean_Syntax_getArg(v___x_680_, v___x_744_);
lean_dec(v___x_680_);
v___x_746_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13));
lean_inc(v___x_745_);
v___x_747_ = l_Lean_Syntax_isOfKind(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; uint8_t v___x_749_; 
v___x_748_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15));
v___x_749_ = l_Lean_Syntax_isOfKind(v___x_745_, v___x_748_);
if (v___x_749_ == 0)
{
lean_object* v___x_750_; 
v___x_750_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_750_) == 0)
{
lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
lean_dec_ref_known(v___x_750_, 1);
v___x_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_751_, 0, v_fst_650_);
lean_ctor_set(v___x_751_, 1, v_snd_651_);
v___x_752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_752_, 0, v_fst_646_);
lean_ctor_set(v___x_752_, 1, v___x_751_);
v___x_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_753_, 0, v_fst_642_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v_fst_638_);
lean_ctor_set(v___x_754_, 1, v___x_753_);
v_a_629_ = v___x_754_;
goto v___jp_628_;
}
else
{
lean_object* v_a_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_762_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_755_ = lean_ctor_get(v___x_750_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_762_ == 0)
{
v___x_757_ = v___x_750_;
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_a_755_);
lean_dec(v___x_750_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_762_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_760_; 
if (v_isShared_758_ == 0)
{
v___x_760_ = v___x_757_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_755_);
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
lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
lean_dec(v_fst_650_);
v___x_763_ = lean_box(v_reportPositions_726_);
v___x_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
lean_ctor_set(v___x_764_, 1, v_snd_651_);
v___x_765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_765_, 0, v_fst_646_);
lean_ctor_set(v___x_765_, 1, v___x_764_);
v___x_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_766_, 0, v_fst_642_);
lean_ctor_set(v___x_766_, 1, v___x_765_);
v___x_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_767_, 0, v_fst_638_);
lean_ctor_set(v___x_767_, 1, v___x_766_);
v_a_629_ = v___x_767_;
goto v___jp_628_;
}
}
else
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
lean_dec(v___x_745_);
lean_dec(v_fst_650_);
v___x_768_ = lean_box(v___x_657_);
v___x_769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_769_, 0, v___x_768_);
lean_ctor_set(v___x_769_, 1, v_snd_651_);
v___x_770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_770_, 0, v_fst_646_);
lean_ctor_set(v___x_770_, 1, v___x_769_);
v___x_771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_771_, 0, v_fst_642_);
lean_ctor_set(v___x_771_, 1, v___x_770_);
v___x_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_772_, 0, v_fst_638_);
lean_ctor_set(v___x_772_, 1, v___x_771_);
v_a_629_ = v___x_772_;
goto v___jp_628_;
}
}
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_773_ = lean_unsigned_to_nat(2u);
v___x_774_ = l_Lean_Syntax_getArg(v___x_680_, v___x_773_);
lean_dec(v___x_680_);
v___x_775_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__17));
lean_inc(v___x_774_);
v___x_776_ = l_Lean_Syntax_isOfKind(v___x_774_, v___x_775_);
if (v___x_776_ == 0)
{
lean_object* v___x_777_; 
lean_dec(v___x_774_);
v___x_777_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_777_) == 0)
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; 
lean_dec_ref_known(v___x_777_, 1);
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v_fst_650_);
lean_ctor_set(v___x_778_, 1, v_snd_651_);
v___x_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_779_, 0, v_fst_646_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
v___x_780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_780_, 0, v_fst_642_);
lean_ctor_set(v___x_780_, 1, v___x_779_);
v___x_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_781_, 0, v_fst_638_);
lean_ctor_set(v___x_781_, 1, v___x_780_);
v_a_629_ = v___x_781_;
goto v___jp_628_;
}
else
{
lean_object* v_a_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_789_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_782_ = lean_ctor_get(v___x_777_, 0);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_777_);
if (v_isSharedCheck_789_ == 0)
{
v___x_784_ = v___x_777_;
v_isShared_785_ = v_isSharedCheck_789_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_a_782_);
lean_dec(v___x_777_);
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
lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; 
v___x_790_ = l_Lean_Syntax_getArg(v___x_774_, v___x_679_);
lean_dec(v___x_774_);
v___x_791_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__13));
lean_inc(v___x_790_);
v___x_792_ = l_Lean_Syntax_isOfKind(v___x_790_, v___x_791_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; uint8_t v___x_794_; 
v___x_793_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__15));
v___x_794_ = l_Lean_Syntax_isOfKind(v___x_790_, v___x_793_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; 
v___x_795_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_795_) == 0)
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
lean_dec_ref_known(v___x_795_, 1);
v___x_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_796_, 0, v_fst_650_);
lean_ctor_set(v___x_796_, 1, v_snd_651_);
v___x_797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_797_, 0, v_fst_646_);
lean_ctor_set(v___x_797_, 1, v___x_796_);
v___x_798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_798_, 0, v_fst_642_);
lean_ctor_set(v___x_798_, 1, v___x_797_);
v___x_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_799_, 0, v_fst_638_);
lean_ctor_set(v___x_799_, 1, v___x_798_);
v_a_629_ = v___x_799_;
goto v___jp_628_;
}
else
{
lean_object* v_a_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_807_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_800_ = lean_ctor_get(v___x_795_, 0);
v_isSharedCheck_807_ = !lean_is_exclusive(v___x_795_);
if (v_isSharedCheck_807_ == 0)
{
v___x_802_ = v___x_795_;
v_isShared_803_ = v_isSharedCheck_807_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_a_800_);
lean_dec(v___x_795_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_807_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v___x_805_; 
if (v_isShared_803_ == 0)
{
v___x_805_ = v___x_802_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_a_800_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
}
else
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
lean_dec(v_fst_646_);
v___x_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_808_, 0, v_fst_650_);
lean_ctor_set(v___x_808_, 1, v_snd_651_);
v___x_809_ = lean_box(v_reportPositions_726_);
v___x_810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
lean_ctor_set(v___x_810_, 1, v___x_808_);
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v_fst_642_);
lean_ctor_set(v___x_811_, 1, v___x_810_);
v___x_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_812_, 0, v_fst_638_);
lean_ctor_set(v___x_812_, 1, v___x_811_);
v_a_629_ = v___x_812_;
goto v___jp_628_;
}
}
else
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
lean_dec(v___x_790_);
lean_dec(v_fst_646_);
v___x_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_813_, 0, v_fst_650_);
lean_ctor_set(v___x_813_, 1, v_snd_651_);
v___x_814_ = lean_box(v___x_657_);
v___x_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
lean_ctor_set(v___x_815_, 1, v___x_813_);
v___x_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_816_, 0, v_fst_642_);
lean_ctor_set(v___x_816_, 1, v___x_815_);
v___x_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_817_, 0, v_fst_638_);
lean_ctor_set(v___x_817_, 1, v___x_816_);
v_a_629_ = v___x_817_;
goto v___jp_628_;
}
}
}
}
else
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_818_ = lean_unsigned_to_nat(2u);
v___x_819_ = l_Lean_Syntax_getArg(v___x_680_, v___x_818_);
lean_dec(v___x_680_);
v___x_820_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__19));
lean_inc(v___x_819_);
v___x_821_ = l_Lean_Syntax_isOfKind(v___x_819_, v___x_820_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; 
lean_dec(v___x_819_);
v___x_822_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_822_) == 0)
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
lean_dec_ref_known(v___x_822_, 1);
v___x_823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_823_, 0, v_fst_650_);
lean_ctor_set(v___x_823_, 1, v_snd_651_);
v___x_824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_824_, 0, v_fst_646_);
lean_ctor_set(v___x_824_, 1, v___x_823_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v_fst_642_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
v___x_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_826_, 0, v_fst_638_);
lean_ctor_set(v___x_826_, 1, v___x_825_);
v_a_629_ = v___x_826_;
goto v___jp_628_;
}
else
{
lean_object* v_a_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_834_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_827_ = lean_ctor_get(v___x_822_, 0);
v_isSharedCheck_834_ = !lean_is_exclusive(v___x_822_);
if (v_isSharedCheck_834_ == 0)
{
v___x_829_ = v___x_822_;
v_isShared_830_ = v_isSharedCheck_834_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_a_827_);
lean_dec(v___x_822_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_834_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v___x_832_; 
if (v_isShared_830_ == 0)
{
v___x_832_ = v___x_829_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v_a_827_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
}
}
else
{
lean_object* v___x_835_; lean_object* v___x_836_; uint8_t v___x_837_; 
v___x_835_ = l_Lean_Syntax_getArg(v___x_819_, v___x_679_);
lean_dec(v___x_819_);
v___x_836_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21));
lean_inc(v___x_835_);
v___x_837_ = l_Lean_Syntax_isOfKind(v___x_835_, v___x_836_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; uint8_t v___x_839_; 
v___x_838_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__23));
v___x_839_ = l_Lean_Syntax_isOfKind(v___x_835_, v___x_838_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; 
v___x_840_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_840_) == 0)
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
lean_dec_ref_known(v___x_840_, 1);
v___x_841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_841_, 0, v_fst_650_);
lean_ctor_set(v___x_841_, 1, v_snd_651_);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v_fst_646_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v_fst_642_);
lean_ctor_set(v___x_843_, 1, v___x_842_);
v___x_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_844_, 0, v_fst_638_);
lean_ctor_set(v___x_844_, 1, v___x_843_);
v_a_629_ = v___x_844_;
goto v___jp_628_;
}
else
{
lean_object* v_a_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_852_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_845_ = lean_ctor_get(v___x_840_, 0);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_852_ == 0)
{
v___x_847_ = v___x_840_;
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_a_845_);
lean_dec(v___x_840_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_852_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_850_; 
if (v_isShared_848_ == 0)
{
v___x_850_ = v___x_847_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_a_845_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
}
else
{
uint8_t v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; 
lean_dec(v_fst_642_);
v___x_853_ = 1;
v___x_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_854_, 0, v_fst_650_);
lean_ctor_set(v___x_854_, 1, v_snd_651_);
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v_fst_646_);
lean_ctor_set(v___x_855_, 1, v___x_854_);
v___x_856_ = lean_box(v___x_853_);
v___x_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_857_, 0, v___x_856_);
lean_ctor_set(v___x_857_, 1, v___x_855_);
v___x_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_858_, 0, v_fst_638_);
lean_ctor_set(v___x_858_, 1, v___x_857_);
v_a_629_ = v___x_858_;
goto v___jp_628_;
}
}
else
{
uint8_t v_ordering_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
lean_dec(v___x_835_);
lean_dec(v_fst_642_);
v_ordering_859_ = 0;
v___x_860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_860_, 0, v_fst_650_);
lean_ctor_set(v___x_860_, 1, v_snd_651_);
v___x_861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_861_, 0, v_fst_646_);
lean_ctor_set(v___x_861_, 1, v___x_860_);
v___x_862_ = lean_box(v_ordering_859_);
v___x_863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_863_, 0, v___x_862_);
lean_ctor_set(v___x_863_, 1, v___x_861_);
v___x_864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_864_, 0, v_fst_638_);
lean_ctor_set(v___x_864_, 1, v___x_863_);
v_a_629_ = v___x_864_;
goto v___jp_628_;
}
}
}
}
else
{
lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; uint8_t v___x_868_; 
v___x_865_ = lean_unsigned_to_nat(2u);
v___x_866_ = l_Lean_Syntax_getArg(v___x_680_, v___x_865_);
lean_dec(v___x_680_);
v___x_867_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__25));
lean_inc(v___x_866_);
v___x_868_ = l_Lean_Syntax_isOfKind(v___x_866_, v___x_867_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; 
lean_dec(v___x_866_);
v___x_869_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_869_) == 0)
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
lean_dec_ref_known(v___x_869_, 1);
v___x_870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_870_, 0, v_fst_650_);
lean_ctor_set(v___x_870_, 1, v_snd_651_);
v___x_871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_871_, 0, v_fst_646_);
lean_ctor_set(v___x_871_, 1, v___x_870_);
v___x_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_872_, 0, v_fst_642_);
lean_ctor_set(v___x_872_, 1, v___x_871_);
v___x_873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_873_, 0, v_fst_638_);
lean_ctor_set(v___x_873_, 1, v___x_872_);
v_a_629_ = v___x_873_;
goto v___jp_628_;
}
else
{
lean_object* v_a_874_; lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_881_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_874_ = lean_ctor_get(v___x_869_, 0);
v_isSharedCheck_881_ = !lean_is_exclusive(v___x_869_);
if (v_isSharedCheck_881_ == 0)
{
v___x_876_ = v___x_869_;
v_isShared_877_ = v_isSharedCheck_881_;
goto v_resetjp_875_;
}
else
{
lean_inc(v_a_874_);
lean_dec(v___x_869_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_881_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
lean_object* v___x_879_; 
if (v_isShared_877_ == 0)
{
v___x_879_ = v___x_876_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_a_874_);
v___x_879_ = v_reuseFailAlloc_880_;
goto v_reusejp_878_;
}
v_reusejp_878_:
{
return v___x_879_;
}
}
}
}
else
{
lean_object* v___x_882_; lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_882_ = l_Lean_Syntax_getArg(v___x_866_, v___x_679_);
lean_dec(v___x_866_);
v___x_883_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__21));
lean_inc(v___x_882_);
v___x_884_ = l_Lean_Syntax_isOfKind(v___x_882_, v___x_883_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; uint8_t v___x_886_; 
v___x_885_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__27));
lean_inc(v___x_882_);
v___x_886_ = l_Lean_Syntax_isOfKind(v___x_882_, v___x_885_);
if (v___x_886_ == 0)
{
lean_object* v___x_887_; uint8_t v___x_888_; 
v___x_887_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__29));
v___x_888_ = l_Lean_Syntax_isOfKind(v___x_882_, v___x_887_);
if (v___x_888_ == 0)
{
lean_object* v___x_889_; 
v___x_889_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_889_) == 0)
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
lean_dec_ref_known(v___x_889_, 1);
v___x_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_890_, 0, v_fst_650_);
lean_ctor_set(v___x_890_, 1, v_snd_651_);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v_fst_646_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v_fst_642_);
lean_ctor_set(v___x_892_, 1, v___x_891_);
v___x_893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_893_, 0, v_fst_638_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
v_a_629_ = v___x_893_;
goto v___jp_628_;
}
else
{
lean_object* v_a_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_901_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_894_ = lean_ctor_get(v___x_889_, 0);
v_isSharedCheck_901_ = !lean_is_exclusive(v___x_889_);
if (v_isSharedCheck_901_ == 0)
{
v___x_896_ = v___x_889_;
v_isShared_897_ = v_isSharedCheck_901_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_a_894_);
lean_dec(v___x_889_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_901_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_899_; 
if (v_isShared_897_ == 0)
{
v___x_899_ = v___x_896_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_a_894_);
v___x_899_ = v_reuseFailAlloc_900_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
return v___x_899_;
}
}
}
}
else
{
uint8_t v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
lean_dec(v_fst_638_);
v___x_902_ = 2;
v___x_903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_903_, 0, v_fst_650_);
lean_ctor_set(v___x_903_, 1, v_snd_651_);
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v_fst_646_);
lean_ctor_set(v___x_904_, 1, v___x_903_);
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v_fst_642_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
v___x_906_ = lean_box(v___x_902_);
v___x_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
lean_ctor_set(v___x_907_, 1, v___x_905_);
v_a_629_ = v___x_907_;
goto v___jp_628_;
}
}
else
{
uint8_t v_whitespace_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
lean_dec(v___x_882_);
lean_dec(v_fst_638_);
v_whitespace_908_ = 1;
v___x_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_909_, 0, v_fst_650_);
lean_ctor_set(v___x_909_, 1, v_snd_651_);
v___x_910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_910_, 0, v_fst_646_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v___x_911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_911_, 0, v_fst_642_);
lean_ctor_set(v___x_911_, 1, v___x_910_);
v___x_912_ = lean_box(v_whitespace_908_);
v___x_913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
lean_ctor_set(v___x_913_, 1, v___x_911_);
v_a_629_ = v___x_913_;
goto v___jp_628_;
}
}
else
{
uint8_t v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; 
lean_dec(v___x_882_);
lean_dec(v_fst_638_);
v___x_914_ = 0;
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v_fst_650_);
lean_ctor_set(v___x_915_, 1, v_snd_651_);
v___x_916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_916_, 0, v_fst_646_);
lean_ctor_set(v___x_916_, 1, v___x_915_);
v___x_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_917_, 0, v_fst_642_);
lean_ctor_set(v___x_917_, 1, v___x_916_);
v___x_918_ = lean_box(v___x_914_);
v___x_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
lean_ctor_set(v___x_919_, 1, v___x_917_);
v_a_629_ = v___x_919_;
goto v___jp_628_;
}
}
}
}
else
{
lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_920_ = l_Lean_Syntax_getArg(v___x_680_, v___x_679_);
v___x_921_ = l_Lean_Syntax_isNone(v___x_920_);
if (v___x_921_ == 0)
{
lean_object* v___x_922_; uint8_t v___x_923_; 
v___x_922_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_920_);
v___x_923_ = l_Lean_Syntax_matchesNull(v___x_920_, v___x_922_);
if (v___x_923_ == 0)
{
lean_object* v___x_924_; 
lean_dec(v___x_920_);
lean_dec(v___x_680_);
lean_del_object(v___x_653_);
lean_del_object(v___x_648_);
lean_del_object(v___x_644_);
lean_del_object(v___x_640_);
v___x_924_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
if (lean_ptr_tag(v___x_924_) == 0)
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
lean_dec_ref_known(v___x_924_, 1);
v___x_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_925_, 0, v_fst_650_);
lean_ctor_set(v___x_925_, 1, v_snd_651_);
v___x_926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_926_, 0, v_fst_646_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
v___x_927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_927_, 0, v_fst_642_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v___x_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_928_, 0, v_fst_638_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
v_a_629_ = v___x_928_;
goto v___jp_628_;
}
else
{
lean_object* v_a_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_936_; 
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_dec(v_fst_646_);
lean_dec(v_fst_642_);
lean_dec(v_fst_638_);
v_a_929_ = lean_ctor_get(v___x_924_, 0);
v_isSharedCheck_936_ = !lean_is_exclusive(v___x_924_);
if (v_isSharedCheck_936_ == 0)
{
v___x_931_ = v___x_924_;
v_isShared_932_ = v_isSharedCheck_936_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_a_929_);
lean_dec(v___x_924_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_936_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_934_; 
if (v_isShared_932_ == 0)
{
v___x_934_ = v___x_931_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_a_929_);
v___x_934_ = v_reuseFailAlloc_935_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
return v___x_934_;
}
}
}
}
else
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = l_Lean_Syntax_getArg(v___x_920_, v___x_679_);
lean_dec(v___x_920_);
v___x_938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
v_action_x3f_682_ = v___x_938_;
v___y_683_ = v___y_625_;
v___y_684_ = v___y_626_;
goto v___jp_681_;
}
}
else
{
lean_object* v___x_939_; 
lean_dec(v___x_920_);
v___x_939_ = lean_box(0);
v_action_x3f_682_ = v___x_939_;
v___y_683_ = v___y_625_;
v___y_684_ = v___y_626_;
goto v___jp_681_;
}
}
v___jp_681_:
{
lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_685_ = lean_unsigned_to_nat(1u);
v___x_686_ = l_Lean_Syntax_getArg(v___x_680_, v___x_685_);
lean_dec(v___x_680_);
v___x_687_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction(v_action_x3f_682_, v___y_683_, v___y_684_);
if (lean_ptr_tag(v___x_687_) == 0)
{
lean_object* v_a_688_; lean_object* v___x_689_; 
v_a_688_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_a_688_);
lean_dec_ref_known(v___x_687_, 1);
v___x_689_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg(v___x_686_);
if (lean_ptr_tag(v___x_689_) == 0)
{
lean_object* v_a_690_; lean_object* v___f_691_; lean_object* v___x_692_; lean_object* v___x_694_; 
v_a_690_ = lean_ctor_get(v___x_689_, 0);
lean_inc(v_a_690_);
lean_dec_ref_known(v___x_689_, 1);
v___f_691_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___lam__0___boxed), 4, 3);
lean_closure_set(v___f_691_, 0, v_a_690_);
lean_closure_set(v___f_691_, 1, v_snd_651_);
lean_closure_set(v___f_691_, 2, v_a_688_);
v___x_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_692_, 0, v___f_691_);
if (v_isShared_654_ == 0)
{
lean_ctor_set(v___x_653_, 1, v___x_692_);
v___x_694_ = v___x_653_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_fst_650_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_692_);
v___x_694_ = v_reuseFailAlloc_704_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_696_; 
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 1, v___x_694_);
v___x_696_ = v___x_648_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_fst_646_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v___x_694_);
v___x_696_ = v_reuseFailAlloc_703_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
lean_object* v___x_698_; 
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 1, v___x_696_);
v___x_698_ = v___x_644_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v_fst_642_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v___x_696_);
v___x_698_ = v_reuseFailAlloc_702_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_object* v___x_700_; 
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 1, v___x_698_);
v___x_700_ = v___x_640_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_fst_638_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v___x_698_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
v_a_629_ = v___x_700_;
goto v___jp_628_;
}
}
}
}
}
else
{
lean_object* v_a_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_712_; 
lean_dec(v_a_688_);
lean_del_object(v___x_653_);
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_del_object(v___x_648_);
lean_dec(v_fst_646_);
lean_del_object(v___x_644_);
lean_dec(v_fst_642_);
lean_del_object(v___x_640_);
lean_dec(v_fst_638_);
v_a_705_ = lean_ctor_get(v___x_689_, 0);
v_isSharedCheck_712_ = !lean_is_exclusive(v___x_689_);
if (v_isSharedCheck_712_ == 0)
{
v___x_707_ = v___x_689_;
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_a_705_);
lean_dec(v___x_689_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_710_; 
if (v_isShared_708_ == 0)
{
v___x_710_ = v___x_707_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v_a_705_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
}
else
{
lean_object* v_a_713_; lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_720_; 
lean_dec(v___x_686_);
lean_del_object(v___x_653_);
lean_dec(v_snd_651_);
lean_dec(v_fst_650_);
lean_del_object(v___x_648_);
lean_dec(v_fst_646_);
lean_del_object(v___x_644_);
lean_dec(v_fst_642_);
lean_del_object(v___x_640_);
lean_dec(v_fst_638_);
v_a_713_ = lean_ctor_get(v___x_687_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v___x_687_);
if (v_isSharedCheck_720_ == 0)
{
v___x_715_ = v___x_687_;
v_isShared_716_ = v_isSharedCheck_720_;
goto v_resetjp_714_;
}
else
{
lean_inc(v_a_713_);
lean_dec(v___x_687_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_720_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
lean_object* v___x_718_; 
if (v_isShared_716_ == 0)
{
v___x_718_ = v___x_715_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v_a_713_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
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
v___jp_628_:
{
size_t v___x_630_; size_t v___x_631_; 
v___x_630_ = ((size_t)1ULL);
v___x_631_ = lean_usize_add(v_i_623_, v___x_630_);
v_i_623_ = v___x_631_;
v_b_624_ = v_a_629_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___boxed(lean_object* v_as_947_, lean_object* v_sz_948_, lean_object* v_i_949_, lean_object* v_b_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
size_t v_sz_boxed_954_; size_t v_i_boxed_955_; lean_object* v_res_956_; 
v_sz_boxed_954_ = lean_unbox_usize(v_sz_948_);
lean_dec(v_sz_948_);
v_i_boxed_955_ = lean_unbox_usize(v_i_949_);
lean_dec(v_i_949_);
v_res_956_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0(v_as_947_, v_sz_boxed_954_, v_i_boxed_955_, v_b_950_, v___y_951_, v___y_952_);
lean_dec(v___y_952_);
lean_dec_ref(v___y_951_);
lean_dec_ref(v_as_947_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1(size_t v_sz_957_, size_t v_i_958_, lean_object* v_bs_959_){
_start:
{
uint8_t v___x_960_; 
v___x_960_ = lean_usize_dec_lt(v_i_958_, v_sz_957_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; 
v___x_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_961_, 0, v_bs_959_);
return v___x_961_;
}
else
{
lean_object* v_v_962_; lean_object* v___x_963_; uint8_t v___x_964_; 
v_v_962_ = lean_array_uget(v_bs_959_, v_i_958_);
v___x_963_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0___closed__1));
lean_inc(v_v_962_);
v___x_964_ = l_Lean_Syntax_isOfKind(v_v_962_, v___x_963_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; 
lean_dec(v_v_962_);
lean_dec_ref(v_bs_959_);
v___x_965_ = lean_box(0);
return v___x_965_;
}
else
{
lean_object* v___x_966_; lean_object* v_bs_x27_967_; size_t v___x_968_; size_t v___x_969_; lean_object* v___x_970_; 
v___x_966_ = lean_unsigned_to_nat(0u);
v_bs_x27_967_ = lean_array_uset(v_bs_959_, v_i_958_, v___x_966_);
v___x_968_ = ((size_t)1ULL);
v___x_969_ = lean_usize_add(v_i_958_, v___x_968_);
v___x_970_ = lean_array_uset(v_bs_x27_967_, v_i_958_, v_v_962_);
v_i_958_ = v___x_969_;
v_bs_959_ = v___x_970_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1___boxed(lean_object* v_sz_972_, lean_object* v_i_973_, lean_object* v_bs_974_){
_start:
{
size_t v_sz_boxed_975_; size_t v_i_boxed_976_; lean_object* v_res_977_; 
v_sz_boxed_975_ = lean_unbox_usize(v_sz_972_);
lean_dec(v_sz_972_);
v_i_boxed_976_ = lean_unbox_usize(v_i_973_);
lean_dec(v_i_973_);
v_res_977_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1(v_sz_boxed_975_, v_i_boxed_976_, v_bs_974_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2(uint8_t v___x_978_, lean_object* v_as_979_, size_t v_i_980_, size_t v_stop_981_, lean_object* v_b_982_){
_start:
{
lean_object* v___y_984_; uint8_t v___x_988_; 
v___x_988_ = lean_usize_dec_eq(v_i_980_, v_stop_981_);
if (v___x_988_ == 0)
{
lean_object* v_fst_989_; uint8_t v___x_990_; 
v_fst_989_ = lean_ctor_get(v_b_982_, 0);
v___x_990_ = lean_unbox(v_fst_989_);
if (v___x_990_ == 0)
{
lean_object* v_snd_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_999_; 
v_snd_991_ = lean_ctor_get(v_b_982_, 1);
v_isSharedCheck_999_ = !lean_is_exclusive(v_b_982_);
if (v_isSharedCheck_999_ == 0)
{
lean_object* v_unused_1000_; 
v_unused_1000_ = lean_ctor_get(v_b_982_, 0);
lean_dec(v_unused_1000_);
v___x_993_ = v_b_982_;
v_isShared_994_ = v_isSharedCheck_999_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_snd_991_);
lean_dec(v_b_982_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_999_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; lean_object* v___x_997_; 
v___x_995_ = lean_box(v___x_978_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 0, v___x_995_);
v___x_997_ = v___x_993_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_998_, 1, v_snd_991_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
v___y_984_ = v___x_997_;
goto v___jp_983_;
}
}
}
else
{
lean_object* v_snd_1001_; lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1011_; 
v_snd_1001_ = lean_ctor_get(v_b_982_, 1);
v_isSharedCheck_1011_ = !lean_is_exclusive(v_b_982_);
if (v_isSharedCheck_1011_ == 0)
{
lean_object* v_unused_1012_; 
v_unused_1012_ = lean_ctor_get(v_b_982_, 0);
lean_dec(v_unused_1012_);
v___x_1003_ = v_b_982_;
v_isShared_1004_ = v_isSharedCheck_1011_;
goto v_resetjp_1002_;
}
else
{
lean_inc(v_snd_1001_);
lean_dec(v_b_982_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1011_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1009_; 
v___x_1005_ = lean_array_uget_borrowed(v_as_979_, v_i_980_);
lean_inc(v___x_1005_);
v___x_1006_ = lean_array_push(v_snd_1001_, v___x_1005_);
v___x_1007_ = lean_box(v___x_988_);
if (v_isShared_1004_ == 0)
{
lean_ctor_set(v___x_1003_, 1, v___x_1006_);
lean_ctor_set(v___x_1003_, 0, v___x_1007_);
v___x_1009_ = v___x_1003_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v___x_1007_);
lean_ctor_set(v_reuseFailAlloc_1010_, 1, v___x_1006_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
v___y_984_ = v___x_1009_;
goto v___jp_983_;
}
}
}
}
else
{
return v_b_982_;
}
v___jp_983_:
{
size_t v___x_985_; size_t v___x_986_; 
v___x_985_ = ((size_t)1ULL);
v___x_986_ = lean_usize_add(v_i_980_, v___x_985_);
v_i_980_ = v___x_986_;
v_b_982_ = v___y_984_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2___boxed(lean_object* v___x_1013_, lean_object* v_as_1014_, lean_object* v_i_1015_, lean_object* v_stop_1016_, lean_object* v_b_1017_){
_start:
{
uint8_t v___x_5625__boxed_1018_; size_t v_i_boxed_1019_; size_t v_stop_boxed_1020_; lean_object* v_res_1021_; 
v___x_5625__boxed_1018_ = lean_unbox(v___x_1013_);
v_i_boxed_1019_ = lean_unbox_usize(v_i_1015_);
lean_dec(v_i_1015_);
v_stop_boxed_1020_ = lean_unbox_usize(v_stop_1016_);
lean_dec(v_stop_1016_);
v_res_1021_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2(v___x_5625__boxed_1018_, v_as_1014_, v_i_boxed_1019_, v_stop_boxed_1020_, v_b_1017_);
lean_dec_ref(v_as_1014_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(lean_object* v_spec_x3f_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_){
_start:
{
lean_object* v_elts_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1094_; lean_object* v_cfg_1108_; 
v_cfg_1108_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__5));
if (lean_obj_tag(v_spec_x3f_1050_) == 1)
{
lean_object* v_val_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v_val_1109_ = lean_ctor_get(v_spec_x3f_1050_, 0);
lean_inc_n(v_val_1109_, 2);
lean_dec_ref_known(v_spec_x3f_1050_, 1);
v___x_1110_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__7));
v___x_1111_ = l_Lean_Syntax_isOfKind(v_val_1109_, v___x_1110_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1120_; 
lean_dec(v_val_1109_);
v___x_1112_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v_a_1113_ = lean_ctor_get(v___x_1112_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1115_ = v___x_1112_;
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1112_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
else
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; uint8_t v___x_1127_; 
v___x_1121_ = lean_unsigned_to_nat(1u);
v___x_1122_ = l_Lean_Syntax_getArg(v_val_1109_, v___x_1121_);
lean_dec(v_val_1109_);
v___x_1123_ = l_Lean_Syntax_getArgs(v___x_1122_);
lean_dec(v___x_1122_);
v___x_1124_ = lean_unsigned_to_nat(0u);
v___x_1125_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__8));
v___x_1126_ = lean_array_get_size(v___x_1123_);
v___x_1127_ = lean_nat_dec_lt(v___x_1124_, v___x_1126_);
if (v___x_1127_ == 0)
{
lean_dec_ref(v___x_1123_);
v___y_1094_ = v___x_1125_;
goto v___jp_1093_;
}
else
{
lean_object* v___x_1128_; lean_object* v___x_1129_; size_t v___x_1130_; size_t v___x_1131_; lean_object* v___x_1132_; lean_object* v_snd_1133_; 
v___x_1128_ = lean_box(v___x_1127_);
v___x_1129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1128_);
lean_ctor_set(v___x_1129_, 1, v___x_1125_);
v___x_1130_ = ((size_t)0ULL);
v___x_1131_ = lean_usize_of_nat(v___x_1126_);
v___x_1132_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__2(v___x_1111_, v___x_1123_, v___x_1130_, v___x_1131_, v___x_1129_);
lean_dec_ref(v___x_1123_);
v_snd_1133_ = lean_ctor_get(v___x_1132_, 1);
lean_inc(v_snd_1133_);
lean_dec_ref(v___x_1132_);
v___y_1094_ = v_snd_1133_;
goto v___jp_1093_;
}
}
}
else
{
lean_object* v___x_1134_; 
lean_dec(v_spec_x3f_1050_);
v___x_1134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1134_, 0, v_cfg_1108_);
return v___x_1134_;
}
v___jp_1054_:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; size_t v_sz_1060_; size_t v___x_1061_; lean_object* v___x_1062_; 
v___x_1058_ = l_Array_reverse___redArg(v_elts_1055_);
v___x_1059_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___closed__4));
v_sz_1060_ = lean_array_size(v___x_1058_);
v___x_1061_ = ((size_t)0ULL);
v___x_1062_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__0(v___x_1058_, v_sz_1060_, v___x_1061_, v___x_1059_, v___y_1056_, v___y_1057_);
lean_dec_ref(v___x_1058_);
if (lean_ptr_tag(v___x_1062_) == 0)
{
lean_object* v_a_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1084_; 
v_a_1063_ = lean_ctor_get(v___x_1062_, 0);
v_isSharedCheck_1084_ = !lean_is_exclusive(v___x_1062_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1065_ = v___x_1062_;
v_isShared_1066_ = v_isSharedCheck_1084_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_a_1063_);
lean_dec(v___x_1062_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1084_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
lean_object* v_snd_1067_; lean_object* v_snd_1068_; lean_object* v_snd_1069_; lean_object* v_fst_1070_; lean_object* v_fst_1071_; lean_object* v_fst_1072_; lean_object* v_fst_1073_; lean_object* v_snd_1074_; lean_object* v___y_1075_; lean_object* v___x_1076_; uint8_t v___x_1077_; uint8_t v___x_1078_; uint8_t v___x_1079_; uint8_t v___x_1080_; lean_object* v___x_1082_; 
v_snd_1067_ = lean_ctor_get(v_a_1063_, 1);
lean_inc(v_snd_1067_);
v_snd_1068_ = lean_ctor_get(v_snd_1067_, 1);
lean_inc(v_snd_1068_);
v_snd_1069_ = lean_ctor_get(v_snd_1068_, 1);
lean_inc(v_snd_1069_);
v_fst_1070_ = lean_ctor_get(v_a_1063_, 0);
lean_inc(v_fst_1070_);
lean_dec(v_a_1063_);
v_fst_1071_ = lean_ctor_get(v_snd_1067_, 0);
lean_inc(v_fst_1071_);
lean_dec(v_snd_1067_);
v_fst_1072_ = lean_ctor_get(v_snd_1068_, 0);
lean_inc(v_fst_1072_);
lean_dec(v_snd_1068_);
v_fst_1073_ = lean_ctor_get(v_snd_1069_, 0);
lean_inc(v_fst_1073_);
v_snd_1074_ = lean_ctor_get(v_snd_1069_, 1);
lean_inc(v_snd_1074_);
lean_dec(v_snd_1069_);
v___y_1075_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___lam__1___boxed), 2, 1);
lean_closure_set(v___y_1075_, 0, v_snd_1074_);
v___x_1076_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_1076_, 0, v___y_1075_);
v___x_1077_ = lean_unbox(v_fst_1070_);
lean_dec(v_fst_1070_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*1, v___x_1077_);
v___x_1078_ = lean_unbox(v_fst_1071_);
lean_dec(v_fst_1071_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*1 + 1, v___x_1078_);
v___x_1079_ = lean_unbox(v_fst_1072_);
lean_dec(v_fst_1072_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*1 + 2, v___x_1079_);
v___x_1080_ = lean_unbox(v_fst_1073_);
lean_dec(v_fst_1073_);
lean_ctor_set_uint8(v___x_1076_, sizeof(void*)*1 + 3, v___x_1080_);
if (v_isShared_1066_ == 0)
{
lean_ctor_set(v___x_1065_, 0, v___x_1076_);
v___x_1082_ = v___x_1065_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v___x_1076_);
v___x_1082_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
return v___x_1082_;
}
}
}
else
{
lean_object* v_a_1085_; lean_object* v___x_1087_; uint8_t v_isShared_1088_; uint8_t v_isSharedCheck_1092_; 
v_a_1085_ = lean_ctor_get(v___x_1062_, 0);
v_isSharedCheck_1092_ = !lean_is_exclusive(v___x_1062_);
if (v_isSharedCheck_1092_ == 0)
{
v___x_1087_ = v___x_1062_;
v_isShared_1088_ = v_isSharedCheck_1092_;
goto v_resetjp_1086_;
}
else
{
lean_inc(v_a_1085_);
lean_dec(v___x_1062_);
v___x_1087_ = lean_box(0);
v_isShared_1088_ = v_isSharedCheck_1092_;
goto v_resetjp_1086_;
}
v_resetjp_1086_:
{
lean_object* v___x_1090_; 
if (v_isShared_1088_ == 0)
{
v___x_1090_ = v___x_1087_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v_a_1085_);
v___x_1090_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
return v___x_1090_;
}
}
}
}
v___jp_1093_:
{
size_t v_sz_1095_; size_t v___x_1096_; lean_object* v___x_1097_; 
v_sz_1095_ = lean_array_size(v___y_1094_);
v___x_1096_ = ((size_t)0ULL);
v___x_1097_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec_spec__1(v_sz_1095_, v___x_1096_, v___y_1094_);
if (!lean_is_scalar(v___x_1097_))
{
lean_object* v_val_1107_; 
v_val_1107_ = lean_ctor_get(v___x_1097_, 0);
lean_inc(v_val_1107_);
lean_dec_ref_known(v___x_1097_, 1);
v_elts_1055_ = v_val_1107_;
v___y_1056_ = v_a_1051_;
v___y_1057_ = v_a_1052_;
goto v___jp_1054_;
}
else
{
lean_object* v___x_1098_; lean_object* v_a_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1106_; 
v___x_1098_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
v_a_1099_ = lean_ctor_get(v___x_1098_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___x_1098_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1101_ = v___x_1098_;
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_a_1099_);
lean_dec(v___x_1098_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1104_; 
if (v_isShared_1102_ == 0)
{
v___x_1104_ = v___x_1101_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_a_1099_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
return v___x_1104_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec___boxed(lean_object* v_spec_x3f_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(v_spec_x3f_1135_, v_a_1136_, v_a_1137_);
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(lean_object* v_s_1152_, lean_object* v_replacement_1153_, lean_object* v_a_1154_, lean_object* v_b_1155_){
_start:
{
lean_object* v_it_1157_; lean_object* v_startPos_1158_; lean_object* v_endPos_1159_; lean_object* v_it_1168_; 
switch(lean_obj_tag(v_a_1154_))
{
case 0:
{
lean_object* v_pos_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1186_; 
v_pos_1174_ = lean_ctor_get(v_a_1154_, 0);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_a_1154_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1176_ = v_a_1154_;
v_isShared_1177_ = v_isSharedCheck_1186_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_pos_1174_);
lean_dec(v_a_1154_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1186_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v_startInclusive_1178_; lean_object* v_endExclusive_1179_; lean_object* v___x_1180_; uint8_t v_decide_1181_; 
v_startInclusive_1178_ = lean_ctor_get(v_s_1152_, 1);
v_endExclusive_1179_ = lean_ctor_get(v_s_1152_, 2);
v___x_1180_ = lean_nat_sub(v_endExclusive_1179_, v_startInclusive_1178_);
v_decide_1181_ = lean_nat_dec_eq(v_pos_1174_, v___x_1180_);
lean_dec(v___x_1180_);
if (v_decide_1181_ == 0)
{
lean_object* v___x_1183_; 
if (v_isShared_1177_ == 0)
{
lean_ctor_set_tag(v___x_1176_, 1);
v___x_1183_ = v___x_1176_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_pos_1174_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
v_it_1168_ = v___x_1183_;
goto v___jp_1167_;
}
}
else
{
lean_object* v___x_1185_; 
lean_del_object(v___x_1176_);
lean_dec(v_pos_1174_);
v___x_1185_ = lean_box(3);
v_it_1168_ = v___x_1185_;
goto v___jp_1167_;
}
}
}
case 1:
{
lean_object* v_pos_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1199_; 
v_pos_1187_ = lean_ctor_get(v_a_1154_, 0);
v_isSharedCheck_1199_ = !lean_is_exclusive(v_a_1154_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1189_ = v_a_1154_;
v_isShared_1190_ = v_isSharedCheck_1199_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_pos_1187_);
lean_dec(v_a_1154_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1199_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v_str_1191_; lean_object* v_startInclusive_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1197_; 
v_str_1191_ = lean_ctor_get(v_s_1152_, 0);
v_startInclusive_1192_ = lean_ctor_get(v_s_1152_, 1);
v___x_1193_ = lean_nat_add(v_startInclusive_1192_, v_pos_1187_);
v___x_1194_ = lean_string_utf8_next_fast(v_str_1191_, v___x_1193_);
lean_dec(v___x_1193_);
v___x_1195_ = lean_nat_sub(v___x_1194_, v_startInclusive_1192_);
lean_inc(v___x_1195_);
if (v_isShared_1190_ == 0)
{
lean_ctor_set_tag(v___x_1189_, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1195_);
v___x_1197_ = v___x_1189_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v___x_1195_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
v_it_1157_ = v___x_1197_;
v_startPos_1158_ = v_pos_1187_;
v_endPos_1159_ = v___x_1195_;
goto v___jp_1156_;
}
}
}
case 2:
{
lean_object* v_needle_1200_; lean_object* v_table_1201_; lean_object* v_stackPos_1202_; lean_object* v_needlePos_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1262_; 
v_needle_1200_ = lean_ctor_get(v_a_1154_, 0);
v_table_1201_ = lean_ctor_get(v_a_1154_, 1);
v_stackPos_1202_ = lean_ctor_get(v_a_1154_, 2);
v_needlePos_1203_ = lean_ctor_get(v_a_1154_, 3);
v_isSharedCheck_1262_ = !lean_is_exclusive(v_a_1154_);
if (v_isSharedCheck_1262_ == 0)
{
v___x_1205_ = v_a_1154_;
v_isShared_1206_ = v_isSharedCheck_1262_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_needlePos_1203_);
lean_inc(v_stackPos_1202_);
lean_inc(v_table_1201_);
lean_inc(v_needle_1200_);
lean_dec(v_a_1154_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1262_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v_str_1207_; lean_object* v_startInclusive_1208_; lean_object* v_endExclusive_1209_; lean_object* v_str_1210_; lean_object* v_startInclusive_1211_; lean_object* v_endExclusive_1212_; lean_object* v_basePos_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; uint8_t v___x_1217_; 
v_str_1207_ = lean_ctor_get(v_needle_1200_, 0);
v_startInclusive_1208_ = lean_ctor_get(v_needle_1200_, 1);
v_endExclusive_1209_ = lean_ctor_get(v_needle_1200_, 2);
v_str_1210_ = lean_ctor_get(v_s_1152_, 0);
v_startInclusive_1211_ = lean_ctor_get(v_s_1152_, 1);
v_endExclusive_1212_ = lean_ctor_get(v_s_1152_, 2);
v_basePos_1213_ = lean_nat_sub(v_stackPos_1202_, v_needlePos_1203_);
v___x_1214_ = lean_nat_sub(v_endExclusive_1209_, v_startInclusive_1208_);
v___x_1215_ = lean_nat_add(v_basePos_1213_, v___x_1214_);
v___x_1216_ = lean_nat_sub(v_endExclusive_1212_, v_startInclusive_1211_);
v___x_1217_ = lean_nat_dec_le(v___x_1215_, v___x_1216_);
lean_dec(v___x_1215_);
if (v___x_1217_ == 0)
{
uint8_t v___x_1218_; 
lean_dec(v___x_1214_);
lean_del_object(v___x_1205_);
lean_dec(v_needlePos_1203_);
lean_dec(v_stackPos_1202_);
lean_dec_ref(v_table_1201_);
lean_dec_ref(v_needle_1200_);
v___x_1218_ = lean_nat_dec_lt(v_basePos_1213_, v___x_1216_);
if (v___x_1218_ == 0)
{
lean_dec(v___x_1216_);
lean_dec(v_basePos_1213_);
lean_dec_ref(v_s_1152_);
return v_b_1155_;
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = l_String_Slice_pos_x21(v_s_1152_, v_basePos_1213_);
lean_dec(v_basePos_1213_);
v___x_1220_ = lean_box(3);
v_it_1157_ = v___x_1220_;
v_startPos_1158_ = v___x_1219_;
v_endPos_1159_ = v___x_1216_;
goto v___jp_1156_;
}
}
else
{
lean_object* v___x_1221_; uint8_t v_stackByte_1222_; lean_object* v___x_1223_; uint8_t v_patByte_1224_; uint8_t v___x_1225_; 
lean_dec(v___x_1216_);
v___x_1221_ = lean_nat_add(v_startInclusive_1211_, v_stackPos_1202_);
v_stackByte_1222_ = lean_string_get_byte_fast(v_str_1210_, v___x_1221_);
v___x_1223_ = lean_nat_add(v_startInclusive_1208_, v_needlePos_1203_);
v_patByte_1224_ = lean_string_get_byte_fast(v_str_1207_, v___x_1223_);
v___x_1225_ = lean_uint8_dec_eq(v_stackByte_1222_, v_patByte_1224_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; uint8_t v_decide_1227_; 
lean_dec(v___x_1214_);
v___x_1226_ = lean_unsigned_to_nat(0u);
v_decide_1227_ = lean_nat_dec_eq(v_needlePos_1203_, v___x_1226_);
if (v_decide_1227_ == 0)
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v_newNeedlePos_1230_; uint8_t v___x_1231_; 
v___x_1228_ = lean_unsigned_to_nat(1u);
v___x_1229_ = lean_nat_sub(v_needlePos_1203_, v___x_1228_);
lean_dec(v_needlePos_1203_);
v_newNeedlePos_1230_ = lean_array_fget_borrowed(v_table_1201_, v___x_1229_);
lean_dec(v___x_1229_);
v___x_1231_ = lean_nat_dec_eq(v_newNeedlePos_1230_, v___x_1226_);
if (v___x_1231_ == 0)
{
lean_object* v_oldBasePos_1232_; lean_object* v___x_1233_; lean_object* v_newBasePos_1234_; lean_object* v___x_1236_; 
lean_inc(v_newNeedlePos_1230_);
v_oldBasePos_1232_ = l_String_Slice_pos_x21(v_s_1152_, v_basePos_1213_);
lean_dec(v_basePos_1213_);
v___x_1233_ = lean_nat_sub(v_stackPos_1202_, v_newNeedlePos_1230_);
v_newBasePos_1234_ = l_String_Slice_pos_x21(v_s_1152_, v___x_1233_);
lean_dec(v___x_1233_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 3, v_newNeedlePos_1230_);
v___x_1236_ = v___x_1205_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_needle_1200_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v_table_1201_);
lean_ctor_set(v_reuseFailAlloc_1237_, 2, v_stackPos_1202_);
lean_ctor_set(v_reuseFailAlloc_1237_, 3, v_newNeedlePos_1230_);
v___x_1236_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
v_it_1157_ = v___x_1236_;
v_startPos_1158_ = v_oldBasePos_1232_;
v_endPos_1159_ = v_newBasePos_1234_;
goto v___jp_1156_;
}
}
else
{
lean_object* v_basePos_1238_; lean_object* v_nextStackPos_1239_; lean_object* v___x_1241_; 
v_basePos_1238_ = l_String_Slice_pos_x21(v_s_1152_, v_basePos_1213_);
lean_dec(v_basePos_1213_);
v_nextStackPos_1239_ = l_String_Slice_posGE___redArg(v_s_1152_, v_stackPos_1202_);
lean_inc(v_nextStackPos_1239_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 3, v___x_1226_);
lean_ctor_set(v___x_1205_, 2, v_nextStackPos_1239_);
v___x_1241_ = v___x_1205_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v_needle_1200_);
lean_ctor_set(v_reuseFailAlloc_1242_, 1, v_table_1201_);
lean_ctor_set(v_reuseFailAlloc_1242_, 2, v_nextStackPos_1239_);
lean_ctor_set(v_reuseFailAlloc_1242_, 3, v___x_1226_);
v___x_1241_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
v_it_1157_ = v___x_1241_;
v_startPos_1158_ = v_basePos_1238_;
v_endPos_1159_ = v_nextStackPos_1239_;
goto v___jp_1156_;
}
}
}
else
{
lean_object* v_basePos_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v_nextStackPos_1246_; lean_object* v___x_1248_; 
lean_dec(v_basePos_1213_);
lean_dec(v_needlePos_1203_);
v_basePos_1243_ = l_String_Slice_pos_x21(v_s_1152_, v_stackPos_1202_);
v___x_1244_ = lean_unsigned_to_nat(1u);
v___x_1245_ = lean_nat_add(v_stackPos_1202_, v___x_1244_);
lean_dec(v_stackPos_1202_);
v_nextStackPos_1246_ = l_String_Slice_posGE___redArg(v_s_1152_, v___x_1245_);
lean_inc(v_nextStackPos_1246_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 3, v___x_1226_);
lean_ctor_set(v___x_1205_, 2, v_nextStackPos_1246_);
v___x_1248_ = v___x_1205_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_needle_1200_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_table_1201_);
lean_ctor_set(v_reuseFailAlloc_1249_, 2, v_nextStackPos_1246_);
lean_ctor_set(v_reuseFailAlloc_1249_, 3, v___x_1226_);
v___x_1248_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
v_it_1157_ = v___x_1248_;
v_startPos_1158_ = v_basePos_1243_;
v_endPos_1159_ = v_nextStackPos_1246_;
goto v___jp_1156_;
}
}
}
else
{
lean_object* v___x_1250_; lean_object* v_nextStackPos_1251_; lean_object* v_nextNeedlePos_1252_; uint8_t v_decide_1253_; 
lean_dec(v_basePos_1213_);
v___x_1250_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1251_ = lean_nat_add(v_stackPos_1202_, v___x_1250_);
lean_dec(v_stackPos_1202_);
v_nextNeedlePos_1252_ = lean_nat_add(v_needlePos_1203_, v___x_1250_);
lean_dec(v_needlePos_1203_);
v_decide_1253_ = lean_nat_dec_eq(v_nextNeedlePos_1252_, v___x_1214_);
lean_dec(v___x_1214_);
if (v_decide_1253_ == 0)
{
lean_object* v___x_1255_; 
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 3, v_nextNeedlePos_1252_);
lean_ctor_set(v___x_1205_, 2, v_nextStackPos_1251_);
v___x_1255_ = v___x_1205_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_needle_1200_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_table_1201_);
lean_ctor_set(v_reuseFailAlloc_1257_, 2, v_nextStackPos_1251_);
lean_ctor_set(v_reuseFailAlloc_1257_, 3, v_nextNeedlePos_1252_);
v___x_1255_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
v_a_1154_ = v___x_1255_;
goto _start;
}
}
else
{
lean_object* v___x_1258_; lean_object* v___x_1260_; 
lean_dec(v_nextNeedlePos_1252_);
v___x_1258_ = lean_unsigned_to_nat(0u);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 3, v___x_1258_);
lean_ctor_set(v___x_1205_, 2, v_nextStackPos_1251_);
v___x_1260_ = v___x_1205_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1261_; 
v_reuseFailAlloc_1261_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1261_, 0, v_needle_1200_);
lean_ctor_set(v_reuseFailAlloc_1261_, 1, v_table_1201_);
lean_ctor_set(v_reuseFailAlloc_1261_, 2, v_nextStackPos_1251_);
lean_ctor_set(v_reuseFailAlloc_1261_, 3, v___x_1258_);
v___x_1260_ = v_reuseFailAlloc_1261_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
v_it_1168_ = v___x_1260_;
goto v___jp_1167_;
}
}
}
}
}
}
case 3:
{
lean_dec_ref(v_s_1152_);
return v_b_1155_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1156_:
{
lean_object* v___x_1160_; lean_object* v_str_1161_; lean_object* v_startInclusive_1162_; lean_object* v_endExclusive_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; 
lean_inc_ref(v_s_1152_);
v___x_1160_ = l_String_Slice_slice_x21(v_s_1152_, v_startPos_1158_, v_endPos_1159_);
lean_dec(v_endPos_1159_);
lean_dec(v_startPos_1158_);
v_str_1161_ = lean_ctor_get(v___x_1160_, 0);
lean_inc_ref(v_str_1161_);
v_startInclusive_1162_ = lean_ctor_get(v___x_1160_, 1);
lean_inc(v_startInclusive_1162_);
v_endExclusive_1163_ = lean_ctor_get(v___x_1160_, 2);
lean_inc(v_endExclusive_1163_);
lean_dec_ref(v___x_1160_);
v___x_1164_ = lean_string_utf8_extract_fast(v_str_1161_, v_startInclusive_1162_, v_endExclusive_1163_);
lean_dec(v_endExclusive_1163_);
lean_dec(v_startInclusive_1162_);
lean_dec_ref(v_str_1161_);
v___x_1165_ = lean_string_append(v_b_1155_, v___x_1164_);
lean_dec_ref(v___x_1164_);
v_a_1154_ = v_it_1157_;
v_b_1155_ = v___x_1165_;
goto _start;
}
v___jp_1167_:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1169_ = lean_unsigned_to_nat(0u);
v___x_1170_ = lean_string_utf8_byte_size(v_replacement_1153_);
v___x_1171_ = lean_string_utf8_extract_fast(v_replacement_1153_, v___x_1169_, v___x_1170_);
v___x_1172_ = lean_string_append(v_b_1155_, v___x_1171_);
lean_dec_ref(v___x_1171_);
v_a_1154_ = v_it_1168_;
v_b_1155_ = v___x_1172_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg___boxed(lean_object* v_s_1263_, lean_object* v_replacement_1264_, lean_object* v_a_1265_, lean_object* v_b_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1263_, v_replacement_1264_, v_a_1265_, v_b_1266_);
lean_dec_ref(v_replacement_1264_);
return v_res_1267_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; 
v___x_1273_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__1));
v___x_1274_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1273_);
return v___x_1274_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1275_ = lean_unsigned_to_nat(0u);
v___x_1276_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__2);
v___x_1277_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__1));
v___x_1278_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1277_);
lean_ctor_set(v___x_1278_, 1, v___x_1276_);
lean_ctor_set(v___x_1278_, 2, v___x_1275_);
lean_ctor_set(v___x_1278_, 3, v___x_1275_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(lean_object* v_s_1279_, lean_object* v_replacement_1280_){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1281_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1282_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___closed__3);
v___x_1283_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1279_, v_replacement_1280_, v___x_1282_, v___x_1281_);
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg___boxed(lean_object* v_s_1284_, lean_object* v_replacement_1285_){
_start:
{
lean_object* v_res_1286_; 
v_res_1286_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(v_s_1284_, v_replacement_1285_);
lean_dec_ref(v_replacement_1285_);
return v_res_1286_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1292_; lean_object* v___x_1293_; 
v___x_1292_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__1));
v___x_1293_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1292_);
return v___x_1293_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1294_ = lean_unsigned_to_nat(0u);
v___x_1295_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__2);
v___x_1296_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__1));
v___x_1297_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1296_);
lean_ctor_set(v___x_1297_, 1, v___x_1295_);
lean_ctor_set(v___x_1297_, 2, v___x_1294_);
lean_ctor_set(v___x_1297_, 3, v___x_1294_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(lean_object* v_s_1298_, lean_object* v_replacement_1299_){
_start:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1300_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1301_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___closed__3);
v___x_1302_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1298_, v_replacement_1299_, v___x_1301_, v___x_1300_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg___boxed(lean_object* v_s_1303_, lean_object* v_replacement_1304_){
_start:
{
lean_object* v_res_1305_; 
v_res_1305_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(v_s_1303_, v_replacement_1304_);
lean_dec_ref(v_replacement_1304_);
return v_res_1305_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1311_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__1));
v___x_1312_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1311_);
return v___x_1312_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1313_ = lean_unsigned_to_nat(0u);
v___x_1314_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__2);
v___x_1315_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__1));
v___x_1316_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1315_);
lean_ctor_set(v___x_1316_, 1, v___x_1314_);
lean_ctor_set(v___x_1316_, 2, v___x_1313_);
lean_ctor_set(v___x_1316_, 3, v___x_1313_);
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(lean_object* v_s_1317_, lean_object* v_replacement_1318_){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1320_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___closed__3);
v___x_1321_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1317_, v_replacement_1318_, v___x_1320_, v___x_1319_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg___boxed(lean_object* v_s_1322_, lean_object* v_replacement_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(v_s_1322_, v_replacement_1323_);
lean_dec_ref(v_replacement_1323_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace(lean_object* v_s_1328_){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1329_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__0));
v___x_1330_ = lean_unsigned_to_nat(0u);
v___x_1331_ = lean_string_utf8_byte_size(v_s_1328_);
v___x_1332_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1332_, 0, v_s_1328_);
lean_ctor_set(v___x_1332_, 1, v___x_1330_);
lean_ctor_set(v___x_1332_, 2, v___x_1331_);
v___x_1333_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(v___x_1332_, v___x_1329_);
v___x_1334_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__1));
v___x_1335_ = lean_string_utf8_byte_size(v___x_1333_);
v___x_1336_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1336_, 0, v___x_1333_);
lean_ctor_set(v___x_1336_, 1, v___x_1330_);
lean_ctor_set(v___x_1336_, 2, v___x_1335_);
v___x_1337_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(v___x_1336_, v___x_1334_);
v___x_1338_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace___closed__2));
v___x_1339_ = lean_string_utf8_byte_size(v___x_1337_);
v___x_1340_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1337_);
lean_ctor_set(v___x_1340_, 1, v___x_1330_);
lean_ctor_set(v___x_1340_, 2, v___x_1339_);
v___x_1341_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(v___x_1340_, v___x_1338_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0(lean_object* v_s_1342_, lean_object* v_pattern_1343_, lean_object* v_replacement_1344_){
_start:
{
lean_object* v___x_1345_; 
v___x_1345_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(v_s_1342_, v_replacement_1344_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___boxed(lean_object* v_s_1346_, lean_object* v_pattern_1347_, lean_object* v_replacement_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0(v_s_1346_, v_pattern_1347_, v_replacement_1348_);
lean_dec_ref(v_replacement_1348_);
lean_dec_ref(v_pattern_1347_);
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1(lean_object* v_s_1350_, lean_object* v_pattern_1351_, lean_object* v_replacement_1352_){
_start:
{
lean_object* v___x_1353_; 
v___x_1353_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___redArg(v_s_1350_, v_replacement_1352_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1___boxed(lean_object* v_s_1354_, lean_object* v_pattern_1355_, lean_object* v_replacement_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__1(v_s_1354_, v_pattern_1355_, v_replacement_1356_);
lean_dec_ref(v_replacement_1356_);
lean_dec_ref(v_pattern_1355_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2(lean_object* v_s_1358_, lean_object* v_pattern_1359_, lean_object* v_replacement_1360_){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___redArg(v_s_1358_, v_replacement_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2___boxed(lean_object* v_s_1362_, lean_object* v_pattern_1363_, lean_object* v_replacement_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__2(v_s_1362_, v_pattern_1363_, v_replacement_1364_);
lean_dec_ref(v_replacement_1364_);
lean_dec_ref(v_pattern_1363_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0(lean_object* v_s_1366_, lean_object* v_replacement_1367_, lean_object* v_inst_1368_, lean_object* v_R_1369_, lean_object* v_a_1370_, lean_object* v_b_1371_, lean_object* v_c_1372_){
_start:
{
lean_object* v___x_1373_; 
v___x_1373_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1366_, v_replacement_1367_, v_a_1370_, v_b_1371_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___boxed(lean_object* v_s_1374_, lean_object* v_replacement_1375_, lean_object* v_inst_1376_, lean_object* v_R_1377_, lean_object* v_a_1378_, lean_object* v_b_1379_, lean_object* v_c_1380_){
_start:
{
lean_object* v_res_1381_; 
v_res_1381_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0(v_s_1374_, v_replacement_1375_, v_inst_1376_, v_R_1377_, v_a_1378_, v_b_1379_, v_c_1380_);
lean_dec_ref(v_replacement_1375_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_removeTrailingWhitespaceMarker(lean_object* v_s_1382_){
_start:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1383_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_1384_ = lean_unsigned_to_nat(0u);
v___x_1385_ = lean_string_utf8_byte_size(v_s_1382_);
v___x_1386_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1386_, 0, v_s_1382_);
lean_ctor_set(v___x_1386_, 1, v___x_1384_);
lean_ctor_set(v___x_1386_, 2, v___x_1385_);
v___x_1387_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0___redArg(v___x_1386_, v___x_1383_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg(){
_start:
{
lean_object* v___x_1391_; 
v___x_1391_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg___closed__0));
return v___x_1391_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg___boxed(lean_object* v___dummy_1392_){
_start:
{
lean_object* v_res_1393_; 
v_res_1393_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg();
return v_res_1393_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___redArg();
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1(lean_object* v_s_1395_){
_start:
{
lean_object* v___x_1396_; 
v___x_1396_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___boxed(lean_object* v_s_1397_){
_start:
{
lean_object* v_res_1398_; 
v_res_1398_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1(v_s_1397_);
lean_dec_ref(v_s_1397_);
return v_res_1398_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; 
v___x_1403_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__0));
v___x_1404_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1403_);
return v___x_1404_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1405_ = lean_unsigned_to_nat(0u);
v___x_1406_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__1);
v___x_1407_ = ((lean_object*)(l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__0));
v___x_1408_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1408_, 0, v___x_1407_);
lean_ctor_set(v___x_1408_, 1, v___x_1406_);
lean_ctor_set(v___x_1408_, 2, v___x_1405_);
lean_ctor_set(v___x_1408_, 3, v___x_1405_);
return v___x_1408_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(lean_object* v_s_1409_, lean_object* v_replacement_1410_){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1411_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_1412_ = lean_obj_once(&l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2, &l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2_once, _init_l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___closed__2);
v___x_1413_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace_spec__0_spec__0___redArg(v_s_1409_, v_replacement_1410_, v___x_1412_, v___x_1411_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg___boxed(lean_object* v_s_1414_, lean_object* v_replacement_1415_){
_start:
{
lean_object* v_res_1416_; 
v_res_1416_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(v_s_1414_, v_replacement_1415_);
lean_dec_ref(v_replacement_1415_);
return v_res_1416_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(lean_object* v_s_1417_, lean_object* v___x_1418_, lean_object* v___x_1419_, lean_object* v_a_1420_, lean_object* v_b_1421_){
_start:
{
lean_object* v_it_1423_; lean_object* v_startInclusive_1424_; lean_object* v_endExclusive_1425_; 
if (!lean_is_scalar(v_a_1420_))
{
lean_object* v_currPos_1433_; lean_object* v_searcher_1434_; lean_object* v___x_1436_; uint8_t v_isShared_1437_; uint8_t v_isSharedCheck_1462_; 
v_currPos_1433_ = lean_ctor_get(v_a_1420_, 0);
v_searcher_1434_ = lean_ctor_get(v_a_1420_, 1);
v_isSharedCheck_1462_ = !lean_is_exclusive(v_a_1420_);
if (v_isSharedCheck_1462_ == 0)
{
v___x_1436_ = v_a_1420_;
v_isShared_1437_ = v_isSharedCheck_1462_;
goto v_resetjp_1435_;
}
else
{
lean_inc(v_searcher_1434_);
lean_inc(v_currPos_1433_);
lean_dec(v_a_1420_);
v___x_1436_ = lean_box(0);
v_isShared_1437_ = v_isSharedCheck_1462_;
goto v_resetjp_1435_;
}
v_resetjp_1435_:
{
uint8_t v_decide_1448_; 
v_decide_1448_ = lean_nat_dec_eq(v_searcher_1434_, v___x_1419_);
if (v_decide_1448_ == 0)
{
uint32_t v___x_1449_; uint32_t v___x_1450_; uint8_t v___x_1451_; 
v___x_1449_ = lean_string_utf8_get_fast(v_s_1417_, v_searcher_1434_);
v___x_1450_ = 32;
v___x_1451_ = lean_uint32_dec_eq(v___x_1449_, v___x_1450_);
if (v___x_1451_ == 0)
{
uint32_t v___x_1452_; uint8_t v___x_1453_; 
v___x_1452_ = 9;
v___x_1453_ = lean_uint32_dec_eq(v___x_1449_, v___x_1452_);
if (v___x_1453_ == 0)
{
uint32_t v___x_1454_; uint8_t v___x_1455_; 
v___x_1454_ = 13;
v___x_1455_ = lean_uint32_dec_eq(v___x_1449_, v___x_1454_);
if (v___x_1455_ == 0)
{
uint32_t v___x_1456_; uint8_t v___x_1457_; 
v___x_1456_ = 10;
v___x_1457_ = lean_uint32_dec_eq(v___x_1449_, v___x_1456_);
if (v___x_1457_ == 0)
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_del_object(v___x_1436_);
v___x_1458_ = lean_string_utf8_next_fast(v_s_1417_, v_searcher_1434_);
lean_dec(v_searcher_1434_);
v___x_1459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1459_, 0, v_currPos_1433_);
lean_ctor_set(v___x_1459_, 1, v___x_1458_);
v_a_1420_ = v___x_1459_;
goto _start;
}
else
{
goto v___jp_1438_;
}
}
else
{
goto v___jp_1438_;
}
}
else
{
goto v___jp_1438_;
}
}
else
{
goto v___jp_1438_;
}
}
else
{
lean_object* v___x_1461_; 
lean_del_object(v___x_1436_);
lean_dec(v_searcher_1434_);
v___x_1461_ = lean_box(1);
lean_inc(v___x_1419_);
v_it_1423_ = v___x_1461_;
v_startInclusive_1424_ = v_currPos_1433_;
v_endExclusive_1425_ = v___x_1419_;
goto v___jp_1422_;
}
v___jp_1438_:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v_slice_1442_; lean_object* v_nextIt_1444_; 
v___x_1439_ = lean_string_utf8_next_fast(v_s_1417_, v_searcher_1434_);
v___x_1440_ = lean_nat_sub(v___x_1439_, v_searcher_1434_);
v___x_1441_ = lean_nat_add(v_searcher_1434_, v___x_1440_);
lean_dec(v___x_1440_);
v_slice_1442_ = l_String_Slice_subslice_x21(v___x_1418_, v_currPos_1433_, v_searcher_1434_);
lean_inc(v___x_1441_);
if (v_isShared_1437_ == 0)
{
lean_ctor_set(v___x_1436_, 1, v___x_1441_);
lean_ctor_set(v___x_1436_, 0, v___x_1441_);
v_nextIt_1444_ = v___x_1436_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v___x_1441_);
lean_ctor_set(v_reuseFailAlloc_1447_, 1, v___x_1441_);
v_nextIt_1444_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
lean_object* v_startInclusive_1445_; lean_object* v_endExclusive_1446_; 
v_startInclusive_1445_ = lean_ctor_get(v_slice_1442_, 0);
lean_inc(v_startInclusive_1445_);
v_endExclusive_1446_ = lean_ctor_get(v_slice_1442_, 1);
lean_inc(v_endExclusive_1446_);
lean_dec_ref(v_slice_1442_);
v_it_1423_ = v_nextIt_1444_;
v_startInclusive_1424_ = v_startInclusive_1445_;
v_endExclusive_1425_ = v_endExclusive_1446_;
goto v___jp_1422_;
}
}
}
}
else
{
lean_dec(v___x_1419_);
lean_dec_ref(v_s_1417_);
return v_b_1421_;
}
v___jp_1422_:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v___x_1426_ = lean_nat_sub(v_endExclusive_1425_, v_startInclusive_1424_);
v___x_1427_ = lean_unsigned_to_nat(0u);
v___x_1428_ = lean_nat_dec_eq(v___x_1426_, v___x_1427_);
lean_dec(v___x_1426_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
lean_inc_ref(v_s_1417_);
v___x_1429_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1429_, 0, v_s_1417_);
lean_ctor_set(v___x_1429_, 1, v_startInclusive_1424_);
lean_ctor_set(v___x_1429_, 2, v_endExclusive_1425_);
v___x_1430_ = lean_array_push(v_b_1421_, v___x_1429_);
v_a_1420_ = v_it_1423_;
v_b_1421_ = v___x_1430_;
goto _start;
}
else
{
lean_dec(v_endExclusive_1425_);
lean_dec(v_startInclusive_1424_);
v_a_1420_ = v_it_1423_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg___boxed(lean_object* v_s_1463_, lean_object* v___x_1464_, lean_object* v___x_1465_, lean_object* v_a_1466_, lean_object* v_b_1467_){
_start:
{
lean_object* v_res_1468_; 
v_res_1468_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(v_s_1463_, v___x_1464_, v___x_1465_, v_a_1466_, v_b_1467_);
lean_dec_ref(v___x_1464_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(uint8_t v_mode_1475_, lean_object* v_s_1476_){
_start:
{
switch(v_mode_1475_)
{
case 0:
{
return v_s_1476_;
}
case 1:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1477_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8));
v___x_1478_ = lean_unsigned_to_nat(0u);
v___x_1479_ = lean_string_utf8_byte_size(v_s_1476_);
v___x_1480_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1480_, 0, v_s_1476_);
lean_ctor_set(v___x_1480_, 1, v___x_1478_);
lean_ctor_set(v___x_1480_, 2, v___x_1479_);
v___x_1481_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(v___x_1480_, v___x_1477_);
return v___x_1481_;
}
case 2:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1482_ = lean_unsigned_to_nat(0u);
v___x_1483_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__0));
v___x_1484_ = lean_string_utf8_byte_size(v_s_1476_);
lean_inc_ref(v_s_1476_);
v___x_1485_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1485_, 0, v_s_1476_);
lean_ctor_set(v___x_1485_, 1, v___x_1482_);
lean_ctor_set(v___x_1485_, 2, v___x_1484_);
v___x_1486_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__1___closed__0);
v___x_1487_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___closed__1));
v___x_1488_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(v_s_1476_, v___x_1485_, v___x_1484_, v___x_1486_, v___x_1487_);
lean_dec_ref_known(v___x_1485_, 3);
v___x_1489_ = lean_array_to_list(v___x_1488_);
v___x_1490_ = l_String_Slice_intercalate(v___x_1483_, v___x_1489_);
lean_dec(v___x_1489_);
return v___x_1490_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply___boxed(lean_object* v_mode_1491_, lean_object* v_s_1492_){
_start:
{
uint8_t v_mode_boxed_1493_; lean_object* v_res_1494_; 
v_mode_boxed_1493_ = lean_unbox(v_mode_1491_);
v_res_1494_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v_mode_boxed_1493_, v_s_1492_);
return v_res_1494_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0(lean_object* v_s_1495_, lean_object* v_pattern_1496_, lean_object* v_replacement_1497_){
_start:
{
lean_object* v___x_1498_; 
v___x_1498_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___redArg(v_s_1495_, v_replacement_1497_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0___boxed(lean_object* v_s_1499_, lean_object* v_pattern_1500_, lean_object* v_replacement_1501_){
_start:
{
lean_object* v_res_1502_; 
v_res_1502_ = l_String_Slice_replace___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__0(v_s_1499_, v_pattern_1500_, v_replacement_1501_);
lean_dec_ref(v_replacement_1501_);
lean_dec_ref(v_pattern_1500_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2(lean_object* v_s_1503_, lean_object* v___x_1504_, lean_object* v___x_1505_, lean_object* v_inst_1506_, lean_object* v_R_1507_, lean_object* v_a_1508_, lean_object* v_b_1509_){
_start:
{
lean_object* v___x_1510_; 
v___x_1510_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___redArg(v_s_1503_, v___x_1504_, v___x_1505_, v_a_1508_, v_b_1509_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2___boxed(lean_object* v_s_1511_, lean_object* v___x_1512_, lean_object* v___x_1513_, lean_object* v_inst_1514_, lean_object* v_R_1515_, lean_object* v_a_1516_, lean_object* v_b_1517_){
_start:
{
lean_object* v_res_1518_; 
v_res_1518_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply_spec__2(v_s_1511_, v___x_1512_, v___x_1513_, v_inst_1514_, v_R_1515_, v_a_1516_, v_b_1517_);
lean_dec_ref(v___x_1512_);
return v_res_1518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(lean_object* v_as_1519_, size_t v_lo_1520_, size_t v_hi_1521_, size_t v_i_1522_, size_t v_k_1523_){
_start:
{
lean_object* v___y_1525_; uint8_t v___x_1537_; 
v___x_1537_ = lean_usize_dec_lt(v_k_1523_, v_hi_1521_);
if (v___x_1537_ == 0)
{
uint8_t v___x_1538_; 
v___x_1538_ = lean_usize_dec_eq(v_lo_1520_, v_hi_1521_);
if (v___x_1538_ == 0)
{
lean_object* v_as_1539_; uint8_t v___x_1540_; 
v_as_1539_ = lean_array_uswap(v_as_1519_, v_i_1522_, v_hi_1521_);
v___x_1540_ = lean_usize_dec_le(v_hi_1521_, v_i_1522_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; size_t v___x_1542_; size_t v___x_1543_; 
v___x_1541_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_as_1539_, v_lo_1520_, v_i_1522_, v_lo_1520_, v_lo_1520_);
v___x_1542_ = ((size_t)1ULL);
v___x_1543_ = lean_usize_add(v_i_1522_, v___x_1542_);
v_as_1519_ = v___x_1541_;
v_lo_1520_ = v___x_1543_;
v_i_1522_ = v___x_1543_;
v_k_1523_ = v___x_1543_;
goto _start;
}
else
{
return v_as_1539_;
}
}
else
{
return v_as_1519_;
}
}
else
{
uint8_t v___x_1545_; 
v___x_1545_ = lean_usize_dec_eq(v_k_1523_, v_lo_1520_);
if (v___x_1545_ == 0)
{
v___y_1525_ = v_as_1519_;
goto v___jp_1524_;
}
else
{
size_t v___x_1546_; size_t v___x_1547_; size_t v___x_1548_; size_t v_mid_1549_; lean_object* v___y_1551_; lean_object* v___y_1557_; lean_object* v___x_1562_; lean_object* v___x_1563_; uint8_t v___x_1564_; 
v___x_1546_ = lean_usize_sub(v_hi_1521_, v_lo_1520_);
v___x_1547_ = ((size_t)1ULL);
v___x_1548_ = lean_usize_shift_right(v___x_1546_, v___x_1547_);
v_mid_1549_ = lean_usize_add(v_lo_1520_, v___x_1548_);
v___x_1562_ = lean_array_uget_borrowed(v_as_1519_, v_mid_1549_);
v___x_1563_ = lean_array_uget_borrowed(v_as_1519_, v_lo_1520_);
v___x_1564_ = lean_string_dec_lt(v___x_1562_, v___x_1563_);
if (v___x_1564_ == 0)
{
v___y_1557_ = v_as_1519_;
goto v___jp_1556_;
}
else
{
lean_object* v___x_1565_; 
v___x_1565_ = lean_array_uswap(v_as_1519_, v_lo_1520_, v_mid_1549_);
v___y_1557_ = v___x_1565_;
goto v___jp_1556_;
}
v___jp_1550_:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; 
v___x_1552_ = lean_array_uget_borrowed(v___y_1551_, v_mid_1549_);
v___x_1553_ = lean_array_uget_borrowed(v___y_1551_, v_hi_1521_);
v___x_1554_ = lean_string_dec_lt(v___x_1552_, v___x_1553_);
if (v___x_1554_ == 0)
{
v___y_1525_ = v___y_1551_;
goto v___jp_1524_;
}
else
{
lean_object* v___x_1555_; 
v___x_1555_ = lean_array_uswap(v___y_1551_, v_mid_1549_, v_hi_1521_);
v___y_1525_ = v___x_1555_;
goto v___jp_1524_;
}
}
v___jp_1556_:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; uint8_t v___x_1560_; 
v___x_1558_ = lean_array_uget_borrowed(v___y_1557_, v_hi_1521_);
v___x_1559_ = lean_array_uget_borrowed(v___y_1557_, v_lo_1520_);
v___x_1560_ = lean_string_dec_lt(v___x_1558_, v___x_1559_);
if (v___x_1560_ == 0)
{
v___y_1551_ = v___y_1557_;
goto v___jp_1550_;
}
else
{
lean_object* v___x_1561_; 
v___x_1561_ = lean_array_uswap(v___y_1557_, v_lo_1520_, v_hi_1521_);
v___y_1551_ = v___x_1561_;
goto v___jp_1550_;
}
}
}
}
v___jp_1524_:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; uint8_t v___x_1528_; 
v___x_1526_ = lean_array_uget_borrowed(v___y_1525_, v_k_1523_);
v___x_1527_ = lean_array_uget_borrowed(v___y_1525_, v_hi_1521_);
v___x_1528_ = lean_string_dec_lt(v___x_1526_, v___x_1527_);
if (v___x_1528_ == 0)
{
size_t v___x_1529_; size_t v___x_1530_; 
v___x_1529_ = ((size_t)1ULL);
v___x_1530_ = lean_usize_add(v_k_1523_, v___x_1529_);
v_as_1519_ = v___y_1525_;
v_k_1523_ = v___x_1530_;
goto _start;
}
else
{
lean_object* v___x_1532_; size_t v___x_1533_; size_t v___x_1534_; size_t v___x_1535_; 
v___x_1532_ = lean_array_uswap(v___y_1525_, v_i_1522_, v_k_1523_);
v___x_1533_ = ((size_t)1ULL);
v___x_1534_ = lean_usize_add(v_i_1522_, v___x_1533_);
v___x_1535_ = lean_usize_add(v_k_1523_, v___x_1533_);
v_as_1519_ = v___x_1532_;
v_i_1522_ = v___x_1534_;
v_k_1523_ = v___x_1535_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg___boxed(lean_object* v_as_1566_, lean_object* v_lo_1567_, lean_object* v_hi_1568_, lean_object* v_i_1569_, lean_object* v_k_1570_){
_start:
{
size_t v_lo_boxed_1571_; size_t v_hi_boxed_1572_; size_t v_i_boxed_1573_; size_t v_k_boxed_1574_; lean_object* v_res_1575_; 
v_lo_boxed_1571_ = lean_unbox_usize(v_lo_1567_);
lean_dec(v_lo_1567_);
v_hi_boxed_1572_ = lean_unbox_usize(v_hi_1568_);
lean_dec(v_hi_1568_);
v_i_boxed_1573_ = lean_unbox_usize(v_i_1569_);
lean_dec(v_i_1569_);
v_k_boxed_1574_ = lean_unbox_usize(v_k_1570_);
lean_dec(v_k_1570_);
v_res_1575_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_as_1566_, v_lo_boxed_1571_, v_hi_boxed_1572_, v_i_boxed_1573_, v_k_boxed_1574_);
return v_res_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(uint8_t v_mode_1577_, lean_object* v_msgs_1578_){
_start:
{
if (v_mode_1577_ == 0)
{
return v_msgs_1578_;
}
else
{
lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; uint8_t v___x_1582_; 
v___x_1579_ = lean_array_mk(v_msgs_1578_);
v___x_1580_ = lean_array_get_size(v___x_1579_);
v___x_1581_ = lean_unsigned_to_nat(0u);
v___x_1582_ = lean_nat_dec_eq(v___x_1580_, v___x_1581_);
if (v___x_1582_ == 0)
{
lean_object* v___f_1583_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___y_1599_; uint8_t v___x_1601_; 
v___f_1583_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___closed__0));
v___x_1596_ = lean_unsigned_to_nat(1u);
v___x_1597_ = lean_nat_sub(v___x_1580_, v___x_1596_);
v___x_1601_ = lean_nat_dec_le(v___x_1581_, v___x_1597_);
if (v___x_1601_ == 0)
{
lean_inc(v___x_1597_);
v___y_1599_ = v___x_1597_;
goto v___jp_1598_;
}
else
{
v___y_1599_ = v___x_1581_;
goto v___jp_1598_;
}
v___jp_1584_:
{
size_t v___x_1587_; lean_object* v___x_1588_; uint8_t v___x_1589_; 
v___x_1587_ = lean_usize_of_nat(v___x_1580_);
v___x_1588_ = lean_usize_to_nat(v___x_1587_);
v___x_1589_ = lean_nat_dec_eq(v___x_1588_, v___x_1580_);
lean_dec(v___x_1588_);
if (v___x_1589_ == 0)
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1583_, v___x_1580_, v___x_1579_, v___y_1585_, v___y_1586_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1586_);
v___x_1591_ = lean_array_to_list(v___x_1590_);
return v___x_1591_;
}
else
{
size_t v_lo_1592_; size_t v_hi_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; 
v_lo_1592_ = lean_usize_of_nat(v___y_1585_);
lean_dec(v___y_1585_);
v_hi_1593_ = lean_usize_of_nat(v___y_1586_);
lean_dec(v___y_1586_);
v___x_1594_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v___x_1579_, v_lo_1592_, v_hi_1593_, v_lo_1592_, v_lo_1592_);
v___x_1595_ = lean_array_to_list(v___x_1594_);
return v___x_1595_;
}
}
v___jp_1598_:
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_nat_dec_le(v___y_1599_, v___x_1597_);
if (v___x_1600_ == 0)
{
lean_dec(v___x_1597_);
lean_inc(v___y_1599_);
v___y_1585_ = v___y_1599_;
v___y_1586_ = v___y_1599_;
goto v___jp_1584_;
}
else
{
v___y_1585_ = v___y_1599_;
v___y_1586_ = v___x_1597_;
goto v___jp_1584_;
}
}
}
else
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_array_to_list(v___x_1579_);
return v___x_1602_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___boxed(lean_object* v_mode_1603_, lean_object* v_msgs_1604_){
_start:
{
uint8_t v_mode_boxed_1605_; lean_object* v_res_1606_; 
v_mode_boxed_1605_ = lean_unbox(v_mode_1603_);
v_res_1606_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(v_mode_boxed_1605_, v_msgs_1604_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0(lean_object* v_n_1607_, lean_object* v_as_1608_, size_t v_lo_1609_, size_t v_hi_1610_, size_t v_i_1611_, size_t v_k_1612_, lean_object* v_hli_1613_, lean_object* v_hik_1614_, lean_object* v_hkh_1615_, lean_object* v_hhn_1616_){
_start:
{
lean_object* v___x_1617_; 
v___x_1617_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_as_1608_, v_lo_1609_, v_hi_1610_, v_i_1611_, v_k_1612_);
return v___x_1617_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___boxed(lean_object* v_n_1618_, lean_object* v_as_1619_, lean_object* v_lo_1620_, lean_object* v_hi_1621_, lean_object* v_i_1622_, lean_object* v_k_1623_, lean_object* v_hli_1624_, lean_object* v_hik_1625_, lean_object* v_hkh_1626_, lean_object* v_hhn_1627_){
_start:
{
size_t v_lo_boxed_1628_; size_t v_hi_boxed_1629_; size_t v_i_boxed_1630_; size_t v_k_boxed_1631_; lean_object* v_res_1632_; 
v_lo_boxed_1628_ = lean_unbox_usize(v_lo_1620_);
lean_dec(v_lo_1620_);
v_hi_boxed_1629_ = lean_unbox_usize(v_hi_1621_);
lean_dec(v_hi_1621_);
v_i_boxed_1630_ = lean_unbox_usize(v_i_1622_);
lean_dec(v_i_1622_);
v_k_boxed_1631_ = lean_unbox_usize(v_k_1623_);
lean_dec(v_k_1623_);
v_res_1632_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0(v_n_1618_, v_as_1619_, v_lo_boxed_1628_, v_hi_boxed_1629_, v_i_boxed_1630_, v_k_boxed_1631_, v_hli_1624_, v_hik_1625_, v_hkh_1626_, v_hhn_1627_);
lean_dec(v_n_1618_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(lean_object* v_as_1633_, size_t v_i_1634_, size_t v_stop_1635_, lean_object* v_b_1636_){
_start:
{
uint8_t v___x_1637_; 
v___x_1637_ = lean_usize_dec_eq(v_i_1634_, v_stop_1635_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; lean_object* v_diagnostics_1639_; lean_object* v_msgLog_1640_; lean_object* v___x_1641_; size_t v___x_1642_; size_t v___x_1643_; 
v___x_1638_ = lean_array_uget_borrowed(v_as_1633_, v_i_1634_);
v_diagnostics_1639_ = lean_ctor_get(v___x_1638_, 1);
v_msgLog_1640_ = lean_ctor_get(v_diagnostics_1639_, 0);
lean_inc_ref(v_msgLog_1640_);
v___x_1641_ = l_Lean_MessageLog_append(v_b_1636_, v_msgLog_1640_);
v___x_1642_ = ((size_t)1ULL);
v___x_1643_ = lean_usize_add(v_i_1634_, v___x_1642_);
v_i_1634_ = v___x_1643_;
v_b_1636_ = v___x_1641_;
goto _start;
}
else
{
return v_b_1636_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0___boxed(lean_object* v_as_1645_, lean_object* v_i_1646_, lean_object* v_stop_1647_, lean_object* v_b_1648_){
_start:
{
size_t v_i_boxed_1649_; size_t v_stop_boxed_1650_; lean_object* v_res_1651_; 
v_i_boxed_1649_ = lean_unbox_usize(v_i_1646_);
lean_dec(v_i_1646_);
v_stop_boxed_1650_ = lean_unbox_usize(v_stop_1647_);
lean_dec(v_stop_1647_);
v_res_1651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(v_as_1645_, v_i_boxed_1649_, v_stop_boxed_1650_, v_b_1648_);
lean_dec_ref(v_as_1645_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(lean_object* v_as_1652_, size_t v_i_1653_, size_t v_stop_1654_, lean_object* v_b_1655_){
_start:
{
lean_object* v___y_1657_; uint8_t v___x_1661_; 
v___x_1661_ = lean_usize_dec_eq(v_i_1653_, v_stop_1654_);
if (v___x_1661_ == 0)
{
lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; uint8_t v___x_1668_; 
v___x_1662_ = lean_array_uget_borrowed(v_as_1652_, v_i_1653_);
v___x_1663_ = l_Lean_MessageLog_empty;
lean_inc(v___x_1662_);
v___x_1664_ = l_Lean_Language_SnapshotTask_get___redArg(v___x_1662_);
v___x_1665_ = l_Lean_Language_SnapshotTree_getAll(v___x_1664_);
v___x_1666_ = lean_unsigned_to_nat(0u);
v___x_1667_ = lean_array_get_size(v___x_1665_);
v___x_1668_ = lean_nat_dec_lt(v___x_1666_, v___x_1667_);
if (v___x_1668_ == 0)
{
lean_object* v___x_1669_; 
lean_dec_ref(v___x_1665_);
v___x_1669_ = l_Lean_MessageLog_append(v_b_1655_, v___x_1663_);
v___y_1657_ = v___x_1669_;
goto v___jp_1656_;
}
else
{
size_t v___x_1670_; size_t v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; 
v___x_1670_ = ((size_t)0ULL);
v___x_1671_ = lean_usize_of_nat(v___x_1667_);
v___x_1672_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(v___x_1665_, v___x_1670_, v___x_1671_, v___x_1663_);
lean_dec_ref(v___x_1665_);
v___x_1673_ = l_Lean_MessageLog_append(v_b_1655_, v___x_1672_);
v___y_1657_ = v___x_1673_;
goto v___jp_1656_;
}
}
else
{
return v_b_1655_;
}
v___jp_1656_:
{
size_t v___x_1658_; size_t v___x_1659_; 
v___x_1658_ = ((size_t)1ULL);
v___x_1659_ = lean_usize_add(v_i_1653_, v___x_1658_);
v_i_1653_ = v___x_1659_;
v_b_1655_ = v___y_1657_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1___boxed(lean_object* v_as_1674_, lean_object* v_i_1675_, lean_object* v_stop_1676_, lean_object* v_b_1677_){
_start:
{
size_t v_i_boxed_1678_; size_t v_stop_boxed_1679_; lean_object* v_res_1680_; 
v_i_boxed_1678_ = lean_unbox_usize(v_i_1675_);
lean_dec(v_i_1675_);
v_stop_boxed_1679_ = lean_unbox_usize(v_stop_1676_);
lean_dec(v_stop_1676_);
v_res_1680_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(v_as_1674_, v_i_boxed_1678_, v_stop_boxed_1679_, v_b_1677_);
lean_dec_ref(v_as_1674_);
return v_res_1680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(lean_object* v_cmd_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_){
_start:
{
lean_object* v_fileName_1687_; lean_object* v_fileMap_1688_; lean_object* v_currRecDepth_1689_; lean_object* v_cmdPos_1690_; lean_object* v_macroStack_1691_; lean_object* v_quotContext_x3f_1692_; lean_object* v_currMacroScope_1693_; lean_object* v_ref_1694_; lean_object* v_cancelTk_x3f_1695_; uint8_t v_suppressElabErrors_1696_; uint8_t v_checkDeprecated_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; 
v_fileName_1687_ = lean_ctor_get(v_a_1684_, 0);
v_fileMap_1688_ = lean_ctor_get(v_a_1684_, 1);
v_currRecDepth_1689_ = lean_ctor_get(v_a_1684_, 2);
v_cmdPos_1690_ = lean_ctor_get(v_a_1684_, 3);
v_macroStack_1691_ = lean_ctor_get(v_a_1684_, 4);
v_quotContext_x3f_1692_ = lean_ctor_get(v_a_1684_, 5);
v_currMacroScope_1693_ = lean_ctor_get(v_a_1684_, 6);
v_ref_1694_ = lean_ctor_get(v_a_1684_, 7);
v_cancelTk_x3f_1695_ = lean_ctor_get(v_a_1684_, 9);
v_suppressElabErrors_1696_ = lean_ctor_get_uint8(v_a_1684_, sizeof(void*)*10);
v_checkDeprecated_1697_ = lean_ctor_get_uint8(v_a_1684_, sizeof(void*)*10 + 1);
v___x_1698_ = lean_box(0);
lean_inc(v_cancelTk_x3f_1695_);
lean_inc(v_ref_1694_);
lean_inc(v_currMacroScope_1693_);
lean_inc(v_quotContext_x3f_1692_);
lean_inc(v_macroStack_1691_);
lean_inc(v_cmdPos_1690_);
lean_inc(v_currRecDepth_1689_);
lean_inc_ref(v_fileMap_1688_);
lean_inc_ref(v_fileName_1687_);
v___x_1699_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1699_, 0, v_fileName_1687_);
lean_ctor_set(v___x_1699_, 1, v_fileMap_1688_);
lean_ctor_set(v___x_1699_, 2, v_currRecDepth_1689_);
lean_ctor_set(v___x_1699_, 3, v_cmdPos_1690_);
lean_ctor_set(v___x_1699_, 4, v_macroStack_1691_);
lean_ctor_set(v___x_1699_, 5, v_quotContext_x3f_1692_);
lean_ctor_set(v___x_1699_, 6, v_currMacroScope_1693_);
lean_ctor_set(v___x_1699_, 7, v_ref_1694_);
lean_ctor_set(v___x_1699_, 8, v___x_1698_);
lean_ctor_set(v___x_1699_, 9, v_cancelTk_x3f_1695_);
lean_ctor_set_uint8(v___x_1699_, sizeof(void*)*10, v_suppressElabErrors_1696_);
lean_ctor_set_uint8(v___x_1699_, sizeof(void*)*10 + 1, v_checkDeprecated_1697_);
v___x_1700_ = l_Lean_Elab_Command_elabCommandTopLevel(v_cmd_1683_, v___x_1699_, v_a_1685_);
lean_dec_ref_known(v___x_1699_, 10);
if (lean_ptr_tag(v___x_1700_) == 0)
{
lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1744_; 
v_isSharedCheck_1744_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1744_ == 0)
{
lean_object* v_unused_1745_; 
v_unused_1745_ = lean_ctor_get(v___x_1700_, 0);
lean_dec(v_unused_1745_);
v___x_1702_ = v___x_1700_;
v_isShared_1703_ = v_isSharedCheck_1744_;
goto v_resetjp_1701_;
}
else
{
lean_dec(v___x_1700_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1744_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v_messages_1706_; lean_object* v___y_1708_; lean_object* v_snapshotTasks_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; uint8_t v___x_1740_; 
v___x_1704_ = lean_st_ref_get(v_a_1685_);
v___x_1705_ = lean_st_ref_get(v_a_1685_);
v_messages_1706_ = lean_ctor_get(v___x_1704_, 1);
lean_inc_ref(v_messages_1706_);
lean_dec(v___x_1704_);
v_snapshotTasks_1736_ = lean_ctor_get(v___x_1705_, 10);
lean_inc_ref(v_snapshotTasks_1736_);
lean_dec(v___x_1705_);
v___x_1737_ = l_Lean_MessageLog_empty;
v___x_1738_ = lean_unsigned_to_nat(0u);
v___x_1739_ = lean_array_get_size(v_snapshotTasks_1736_);
v___x_1740_ = lean_nat_dec_lt(v___x_1738_, v___x_1739_);
if (v___x_1740_ == 0)
{
lean_dec_ref(v_snapshotTasks_1736_);
v___y_1708_ = v___x_1737_;
goto v___jp_1707_;
}
else
{
size_t v___x_1741_; size_t v___x_1742_; lean_object* v___x_1743_; 
v___x_1741_ = ((size_t)0ULL);
v___x_1742_ = lean_usize_of_nat(v___x_1739_);
v___x_1743_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(v_snapshotTasks_1736_, v___x_1741_, v___x_1742_, v___x_1737_);
lean_dec_ref(v_snapshotTasks_1736_);
v___y_1708_ = v___x_1743_;
goto v___jp_1707_;
}
v___jp_1707_:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v_env_1711_; lean_object* v_messages_1712_; lean_object* v_scopes_1713_; lean_object* v_usedQuotCtxts_1714_; lean_object* v_nextMacroScope_1715_; lean_object* v_maxRecDepth_1716_; lean_object* v_ngen_1717_; lean_object* v_auxDeclNGen_1718_; lean_object* v_infoState_1719_; lean_object* v_traceState_1720_; lean_object* v_prevLinterStates_1721_; lean_object* v_codeQualityEntryTasks_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1734_; 
v___x_1709_ = l_Lean_MessageLog_append(v_messages_1706_, v___y_1708_);
v___x_1710_ = lean_st_ref_take(v_a_1685_);
v_env_1711_ = lean_ctor_get(v___x_1710_, 0);
v_messages_1712_ = lean_ctor_get(v___x_1710_, 1);
v_scopes_1713_ = lean_ctor_get(v___x_1710_, 2);
v_usedQuotCtxts_1714_ = lean_ctor_get(v___x_1710_, 3);
v_nextMacroScope_1715_ = lean_ctor_get(v___x_1710_, 4);
v_maxRecDepth_1716_ = lean_ctor_get(v___x_1710_, 5);
v_ngen_1717_ = lean_ctor_get(v___x_1710_, 6);
v_auxDeclNGen_1718_ = lean_ctor_get(v___x_1710_, 7);
v_infoState_1719_ = lean_ctor_get(v___x_1710_, 8);
v_traceState_1720_ = lean_ctor_get(v___x_1710_, 9);
v_prevLinterStates_1721_ = lean_ctor_get(v___x_1710_, 11);
v_codeQualityEntryTasks_1722_ = lean_ctor_get(v___x_1710_, 12);
v_isSharedCheck_1734_ = !lean_is_exclusive(v___x_1710_);
if (v_isSharedCheck_1734_ == 0)
{
lean_object* v_unused_1735_; 
v_unused_1735_ = lean_ctor_get(v___x_1710_, 10);
lean_dec(v_unused_1735_);
v___x_1724_ = v___x_1710_;
v_isShared_1725_ = v_isSharedCheck_1734_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1722_);
lean_inc(v_prevLinterStates_1721_);
lean_inc(v_traceState_1720_);
lean_inc(v_infoState_1719_);
lean_inc(v_auxDeclNGen_1718_);
lean_inc(v_ngen_1717_);
lean_inc(v_maxRecDepth_1716_);
lean_inc(v_nextMacroScope_1715_);
lean_inc(v_usedQuotCtxts_1714_);
lean_inc(v_scopes_1713_);
lean_inc(v_messages_1712_);
lean_inc(v_env_1711_);
lean_dec(v___x_1710_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1734_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1726_; lean_object* v___x_1728_; 
v___x_1726_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___closed__0));
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 10, v___x_1726_);
v___x_1728_ = v___x_1724_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v_env_1711_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v_messages_1712_);
lean_ctor_set(v_reuseFailAlloc_1733_, 2, v_scopes_1713_);
lean_ctor_set(v_reuseFailAlloc_1733_, 3, v_usedQuotCtxts_1714_);
lean_ctor_set(v_reuseFailAlloc_1733_, 4, v_nextMacroScope_1715_);
lean_ctor_set(v_reuseFailAlloc_1733_, 5, v_maxRecDepth_1716_);
lean_ctor_set(v_reuseFailAlloc_1733_, 6, v_ngen_1717_);
lean_ctor_set(v_reuseFailAlloc_1733_, 7, v_auxDeclNGen_1718_);
lean_ctor_set(v_reuseFailAlloc_1733_, 8, v_infoState_1719_);
lean_ctor_set(v_reuseFailAlloc_1733_, 9, v_traceState_1720_);
lean_ctor_set(v_reuseFailAlloc_1733_, 10, v___x_1726_);
lean_ctor_set(v_reuseFailAlloc_1733_, 11, v_prevLinterStates_1721_);
lean_ctor_set(v_reuseFailAlloc_1733_, 12, v_codeQualityEntryTasks_1722_);
v___x_1728_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
lean_object* v___x_1729_; lean_object* v___x_1731_; 
v___x_1729_ = lean_st_ref_put(v_a_1685_, v___x_1728_);
if (v_isShared_1703_ == 0)
{
lean_ctor_set(v___x_1702_, 0, v___x_1709_);
v___x_1731_ = v___x_1702_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v___x_1709_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
}
}
}
else
{
lean_object* v_a_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1753_; 
v_a_1746_ = lean_ctor_get(v___x_1700_, 0);
v_isSharedCheck_1753_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1753_ == 0)
{
v___x_1748_ = v___x_1700_;
v_isShared_1749_ = v_isSharedCheck_1753_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_a_1746_);
lean_dec(v___x_1700_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1753_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
lean_object* v___x_1751_; 
if (v_isShared_1749_ == 0)
{
v___x_1751_ = v___x_1748_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v_a_1746_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
return v___x_1751_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___boxed(lean_object* v_cmd_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_){
_start:
{
lean_object* v_res_1758_; 
v_res_1758_ = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v_cmd_1754_, v_a_1755_, v_a_1756_);
lean_dec(v_a_1756_);
lean_dec_ref(v_a_1755_);
return v_res_1758_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(lean_object* v_opts_1759_, lean_object* v_opt_1760_){
_start:
{
lean_object* v_name_1761_; lean_object* v_defValue_1762_; lean_object* v_map_1763_; lean_object* v___x_1764_; 
v_name_1761_ = lean_ctor_get(v_opt_1760_, 0);
v_defValue_1762_ = lean_ctor_get(v_opt_1760_, 1);
v_map_1763_ = lean_ctor_get(v_opts_1759_, 0);
v___x_1764_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1763_, v_name_1761_);
if (!lean_is_scalar(v___x_1764_))
{
lean_object* v_val_1766_; 
v_val_1766_ = lean_ctor_get(v___x_1764_, 0);
lean_inc(v_val_1766_);
lean_dec_ref_known(v___x_1764_, 1);
if (lean_obj_tag(v_val_1766_) == 1)
{
uint8_t v_v_1767_; 
v_v_1767_ = lean_ctor_get_uint8(v_val_1766_, 0);
lean_dec_ref_known(v_val_1766_, 0);
return v_v_1767_;
}
else
{
uint8_t v___x_1768_; 
lean_dec(v_val_1766_);
v___x_1768_ = lean_unbox(v_defValue_1762_);
return v___x_1768_;
}
}
else
{
uint8_t v___x_1765_; 
v___x_1765_ = lean_unbox(v_defValue_1762_);
return v___x_1765_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4___boxed(lean_object* v_opts_1769_, lean_object* v_opt_1770_){
_start:
{
uint8_t v_res_1771_; lean_object* v_r_1772_; 
v_res_1771_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_1769_, v_opt_1770_);
lean_dec_ref(v_opt_1770_);
lean_dec_ref(v_opts_1769_);
v_r_1772_ = lean_box(v_res_1771_);
return v_r_1772_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg(){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___closed__0));
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___boxed(lean_object* v___dummy_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg();
return v_res_1778_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg();
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5(lean_object* v_s_1780_){
_start:
{
lean_object* v___x_1781_; 
v___x_1781_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0);
return v___x_1781_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___boxed(lean_object* v_s_1782_){
_start:
{
lean_object* v_res_1783_; 
v_res_1783_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5(v_s_1782_);
lean_dec_ref(v_s_1782_);
return v_res_1783_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0(void){
_start:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; 
v___x_1784_ = lean_box(1);
v___x_1785_ = l_Lean_MessageData_ofFormat(v___x_1784_);
return v___x_1785_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3(void){
_start:
{
lean_object* v___x_1789_; lean_object* v___x_1790_; 
v___x_1789_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2));
v___x_1790_ = l_Lean_MessageData_ofFormat(v___x_1789_);
return v___x_1790_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46(lean_object* v_x_1791_, lean_object* v_x_1792_){
_start:
{
if (!lean_is_scalar(v_x_1792_))
{
lean_object* v_head_1793_; lean_object* v_tail_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1816_; 
v_head_1793_ = lean_ctor_get(v_x_1792_, 0);
v_tail_1794_ = lean_ctor_get(v_x_1792_, 1);
v_isSharedCheck_1816_ = !lean_is_exclusive(v_x_1792_);
if (v_isSharedCheck_1816_ == 0)
{
v___x_1796_ = v_x_1792_;
v_isShared_1797_ = v_isSharedCheck_1816_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_tail_1794_);
lean_inc(v_head_1793_);
lean_dec(v_x_1792_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1816_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
lean_object* v_before_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1814_; 
v_before_1798_ = lean_ctor_get(v_head_1793_, 0);
v_isSharedCheck_1814_ = !lean_is_exclusive(v_head_1793_);
if (v_isSharedCheck_1814_ == 0)
{
lean_object* v_unused_1815_; 
v_unused_1815_ = lean_ctor_get(v_head_1793_, 1);
lean_dec(v_unused_1815_);
v___x_1800_ = v_head_1793_;
v_isShared_1801_ = v_isSharedCheck_1814_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_before_1798_);
lean_dec(v_head_1793_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1814_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___x_1802_; lean_object* v___x_1804_; 
v___x_1802_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0);
if (v_isShared_1801_ == 0)
{
lean_ctor_set_tag(v___x_1800_, 7);
lean_ctor_set(v___x_1800_, 1, v___x_1802_);
lean_ctor_set(v___x_1800_, 0, v_x_1791_);
v___x_1804_ = v___x_1800_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v_x_1791_);
lean_ctor_set(v_reuseFailAlloc_1813_, 1, v___x_1802_);
v___x_1804_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1805_; lean_object* v___x_1807_; 
v___x_1805_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3);
if (v_isShared_1797_ == 0)
{
lean_ctor_set_tag(v___x_1796_, 7);
lean_ctor_set(v___x_1796_, 1, v___x_1805_);
lean_ctor_set(v___x_1796_, 0, v___x_1804_);
v___x_1807_ = v___x_1796_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v___x_1804_);
lean_ctor_set(v_reuseFailAlloc_1812_, 1, v___x_1805_);
v___x_1807_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v___x_1808_ = l_Lean_MessageData_ofSyntax(v_before_1798_);
v___x_1809_ = l_Lean_indentD(v___x_1808_);
v___x_1810_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1810_, 0, v___x_1807_);
lean_ctor_set(v___x_1810_, 1, v___x_1809_);
v_x_1791_ = v___x_1810_;
v_x_1792_ = v_tail_1794_;
goto _start;
}
}
}
}
}
else
{
return v_x_1791_;
}
}
}
static lean_object* _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2(void){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1820_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1));
v___x_1821_ = l_Lean_MessageData_ofFormat(v___x_1820_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(lean_object* v_msgData_1822_, lean_object* v_macroStack_1823_, lean_object* v___y_1824_){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v_scopes_1828_; lean_object* v___x_1829_; lean_object* v_opts_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1826_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1827_ = lean_st_ref_get(v___y_1824_);
v_scopes_1828_ = lean_ctor_get(v___x_1827_, 2);
lean_inc(v_scopes_1828_);
lean_dec(v___x_1827_);
v___x_1829_ = l_List_head_x21___redArg(v___x_1826_, v_scopes_1828_);
lean_dec(v_scopes_1828_);
v_opts_1830_ = lean_ctor_get(v___x_1829_, 1);
lean_inc_ref(v_opts_1830_);
lean_dec(v___x_1829_);
v___x_1831_ = l_Lean_Elab_pp_macroStack;
v___x_1832_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_1830_, v___x_1831_);
lean_dec_ref(v_opts_1830_);
if (v___x_1832_ == 0)
{
lean_object* v___x_1833_; 
lean_dec(v_macroStack_1823_);
v___x_1833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1833_, 0, v_msgData_1822_);
return v___x_1833_;
}
else
{
if (!lean_is_scalar(v_macroStack_1823_))
{
lean_object* v_head_1835_; lean_object* v_after_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1851_; 
v_head_1835_ = lean_ctor_get(v_macroStack_1823_, 0);
lean_inc(v_head_1835_);
v_after_1836_ = lean_ctor_get(v_head_1835_, 1);
v_isSharedCheck_1851_ = !lean_is_exclusive(v_head_1835_);
if (v_isSharedCheck_1851_ == 0)
{
lean_object* v_unused_1852_; 
v_unused_1852_ = lean_ctor_get(v_head_1835_, 0);
lean_dec(v_unused_1852_);
v___x_1838_ = v_head_1835_;
v_isShared_1839_ = v_isSharedCheck_1851_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_after_1836_);
lean_dec(v_head_1835_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1851_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; lean_object* v___x_1842_; 
v___x_1840_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0);
if (v_isShared_1839_ == 0)
{
lean_ctor_set_tag(v___x_1838_, 7);
lean_ctor_set(v___x_1838_, 1, v___x_1840_);
lean_ctor_set(v___x_1838_, 0, v_msgData_1822_);
v___x_1842_ = v___x_1838_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v_msgData_1822_);
lean_ctor_set(v_reuseFailAlloc_1850_, 1, v___x_1840_);
v___x_1842_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v_msgData_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1843_ = lean_obj_once(&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2, &l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2_once, _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2);
v___x_1844_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1842_);
lean_ctor_set(v___x_1844_, 1, v___x_1843_);
v___x_1845_ = l_Lean_MessageData_ofSyntax(v_after_1836_);
v___x_1846_ = l_Lean_indentD(v___x_1845_);
v_msgData_1847_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_msgData_1847_, 0, v___x_1844_);
lean_ctor_set(v_msgData_1847_, 1, v___x_1846_);
v___x_1848_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46(v_msgData_1847_, v_macroStack_1823_);
v___x_1849_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1848_);
return v___x_1849_;
}
}
}
else
{
lean_object* v___x_1834_; 
v___x_1834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1834_, 0, v_msgData_1822_);
return v___x_1834_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___boxed(lean_object* v_msgData_1853_, lean_object* v_macroStack_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_){
_start:
{
lean_object* v_res_1857_; 
v_res_1857_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v_msgData_1853_, v_macroStack_1854_, v___y_1855_);
lean_dec(v___y_1855_);
return v_res_1857_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1858_; 
v___x_1858_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1858_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1859_; lean_object* v___x_1860_; 
v___x_1859_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0);
v___x_1860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1860_, 0, v___x_1859_);
return v___x_1860_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1861_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1);
v___x_1862_ = lean_unsigned_to_nat(0u);
v___x_1863_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1862_);
lean_ctor_set(v___x_1863_, 1, v___x_1862_);
lean_ctor_set(v___x_1863_, 2, v___x_1862_);
lean_ctor_set(v___x_1863_, 3, v___x_1862_);
lean_ctor_set(v___x_1863_, 4, v___x_1861_);
lean_ctor_set(v___x_1863_, 5, v___x_1861_);
lean_ctor_set(v___x_1863_, 6, v___x_1861_);
lean_ctor_set(v___x_1863_, 7, v___x_1861_);
lean_ctor_set(v___x_1863_, 8, v___x_1861_);
lean_ctor_set(v___x_1863_, 9, v___x_1861_);
lean_ctor_set(v___x_1863_, 10, v___x_1861_);
return v___x_1863_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1864_ = lean_unsigned_to_nat(32u);
v___x_1865_ = lean_mk_empty_array_with_capacity(v___x_1864_);
v___x_1866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1865_);
return v___x_1866_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; 
v___x_1867_ = ((size_t)5ULL);
v___x_1868_ = lean_unsigned_to_nat(0u);
v___x_1869_ = lean_unsigned_to_nat(32u);
v___x_1870_ = lean_mk_empty_array_with_capacity(v___x_1869_);
v___x_1871_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3);
v___x_1872_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1872_, 0, v___x_1871_);
lean_ctor_set(v___x_1872_, 1, v___x_1870_);
lean_ctor_set(v___x_1872_, 2, v___x_1868_);
lean_ctor_set(v___x_1872_, 3, v___x_1868_);
lean_ctor_set_usize(v___x_1872_, 4, v___x_1867_);
return v___x_1872_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1873_ = lean_box(1);
v___x_1874_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4);
v___x_1875_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1);
v___x_1876_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v___x_1874_);
lean_ctor_set(v___x_1876_, 2, v___x_1873_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(lean_object* v_msgData_1877_, lean_object* v___y_1878_){
_start:
{
lean_object* v___x_1880_; lean_object* v_env_1881_; uint8_t v___x_1882_; lean_object* v_env_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v_scopes_1886_; lean_object* v___x_1887_; lean_object* v_opts_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
v___x_1880_ = lean_st_ref_get(v___y_1878_);
v_env_1881_ = lean_ctor_get(v___x_1880_, 0);
lean_inc_ref(v_env_1881_);
lean_dec(v___x_1880_);
v___x_1882_ = 0;
v_env_1883_ = l_Lean_Environment_setRecordingDeps(v_env_1881_, v___x_1882_);
v___x_1884_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1885_ = lean_st_ref_get(v___y_1878_);
v_scopes_1886_ = lean_ctor_get(v___x_1885_, 2);
lean_inc(v_scopes_1886_);
lean_dec(v___x_1885_);
v___x_1887_ = l_List_head_x21___redArg(v___x_1884_, v_scopes_1886_);
lean_dec(v_scopes_1886_);
v_opts_1888_ = lean_ctor_get(v___x_1887_, 1);
lean_inc_ref(v_opts_1888_);
lean_dec(v___x_1887_);
v___x_1889_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2);
v___x_1890_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5);
v___x_1891_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1891_, 0, v_env_1883_);
lean_ctor_set(v___x_1891_, 1, v___x_1889_);
lean_ctor_set(v___x_1891_, 2, v___x_1890_);
lean_ctor_set(v___x_1891_, 3, v_opts_1888_);
v___x_1892_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1891_);
lean_ctor_set(v___x_1892_, 1, v_msgData_1877_);
v___x_1893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1892_);
return v___x_1893_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_msgData_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_){
_start:
{
lean_object* v_res_1897_; 
v_res_1897_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msgData_1894_, v___y_1895_);
lean_dec(v___y_1895_);
return v_res_1897_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(lean_object* v_msg_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_){
_start:
{
lean_object* v___x_1902_; 
v___x_1902_ = l_Lean_Elab_Command_getRef___redArg(v___y_1899_);
if (lean_ptr_tag(v___x_1902_) == 0)
{
lean_object* v_a_1903_; lean_object* v_macroStack_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v_a_1907_; lean_object* v___x_1908_; lean_object* v_a_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1917_; 
v_a_1903_ = lean_ctor_get(v___x_1902_, 0);
lean_inc(v_a_1903_);
lean_dec_ref_known(v___x_1902_, 1);
v_macroStack_1904_ = lean_ctor_get(v___y_1899_, 4);
v___x_1905_ = l_Lean_Elab_getBetterRef(v_a_1903_, v_macroStack_1904_);
lean_dec(v_a_1903_);
v___x_1906_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msg_1898_, v___y_1900_);
v_a_1907_ = lean_ctor_get(v___x_1906_, 0);
lean_inc(v_a_1907_);
lean_dec_ref(v___x_1906_);
lean_inc(v_macroStack_1904_);
v___x_1908_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v_a_1907_, v_macroStack_1904_, v___y_1900_);
v_a_1909_ = lean_ctor_get(v___x_1908_, 0);
v_isSharedCheck_1917_ = !lean_is_exclusive(v___x_1908_);
if (v_isSharedCheck_1917_ == 0)
{
v___x_1911_ = v___x_1908_;
v_isShared_1912_ = v_isSharedCheck_1917_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_a_1909_);
lean_dec(v___x_1908_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1917_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1913_; lean_object* v___x_1915_; 
v___x_1913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1905_);
lean_ctor_set(v___x_1913_, 1, v_a_1909_);
if (v_isShared_1912_ == 0)
{
lean_ctor_set_tag(v___x_1911_, 1);
lean_ctor_set(v___x_1911_, 0, v___x_1913_);
v___x_1915_ = v___x_1911_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v___x_1913_);
v___x_1915_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
return v___x_1915_;
}
}
}
else
{
lean_object* v_a_1918_; lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1925_; 
lean_dec_ref(v_msg_1898_);
v_a_1918_ = lean_ctor_get(v___x_1902_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1920_ = v___x_1902_;
v_isShared_1921_ = v_isSharedCheck_1925_;
goto v_resetjp_1919_;
}
else
{
lean_inc(v_a_1918_);
lean_dec(v___x_1902_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1925_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
lean_object* v___x_1923_; 
if (v_isShared_1921_ == 0)
{
v___x_1923_ = v___x_1920_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_a_1918_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg___boxed(lean_object* v_msg_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_1926_, v___y_1927_, v___y_1928_);
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(lean_object* v_ref_1931_, lean_object* v_msg_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v___x_1936_; 
v___x_1936_ = l_Lean_Elab_Command_getRef___redArg(v___y_1933_);
if (lean_ptr_tag(v___x_1936_) == 0)
{
lean_object* v_a_1937_; lean_object* v_fileName_1938_; lean_object* v_fileMap_1939_; lean_object* v_currRecDepth_1940_; lean_object* v_cmdPos_1941_; lean_object* v_macroStack_1942_; lean_object* v_quotContext_x3f_1943_; lean_object* v_currMacroScope_1944_; lean_object* v_snap_x3f_1945_; lean_object* v_cancelTk_x3f_1946_; uint8_t v_suppressElabErrors_1947_; uint8_t v_checkDeprecated_1948_; lean_object* v_ref_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
v_a_1937_ = lean_ctor_get(v___x_1936_, 0);
lean_inc(v_a_1937_);
lean_dec_ref_known(v___x_1936_, 1);
v_fileName_1938_ = lean_ctor_get(v___y_1933_, 0);
v_fileMap_1939_ = lean_ctor_get(v___y_1933_, 1);
v_currRecDepth_1940_ = lean_ctor_get(v___y_1933_, 2);
v_cmdPos_1941_ = lean_ctor_get(v___y_1933_, 3);
v_macroStack_1942_ = lean_ctor_get(v___y_1933_, 4);
v_quotContext_x3f_1943_ = lean_ctor_get(v___y_1933_, 5);
v_currMacroScope_1944_ = lean_ctor_get(v___y_1933_, 6);
v_snap_x3f_1945_ = lean_ctor_get(v___y_1933_, 8);
v_cancelTk_x3f_1946_ = lean_ctor_get(v___y_1933_, 9);
v_suppressElabErrors_1947_ = lean_ctor_get_uint8(v___y_1933_, sizeof(void*)*10);
v_checkDeprecated_1948_ = lean_ctor_get_uint8(v___y_1933_, sizeof(void*)*10 + 1);
v_ref_1949_ = l_Lean_replaceRef(v_ref_1931_, v_a_1937_);
lean_dec(v_a_1937_);
lean_inc(v_cancelTk_x3f_1946_);
lean_inc(v_snap_x3f_1945_);
lean_inc(v_currMacroScope_1944_);
lean_inc(v_quotContext_x3f_1943_);
lean_inc(v_macroStack_1942_);
lean_inc(v_cmdPos_1941_);
lean_inc(v_currRecDepth_1940_);
lean_inc_ref(v_fileMap_1939_);
lean_inc_ref(v_fileName_1938_);
v___x_1950_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1950_, 0, v_fileName_1938_);
lean_ctor_set(v___x_1950_, 1, v_fileMap_1939_);
lean_ctor_set(v___x_1950_, 2, v_currRecDepth_1940_);
lean_ctor_set(v___x_1950_, 3, v_cmdPos_1941_);
lean_ctor_set(v___x_1950_, 4, v_macroStack_1942_);
lean_ctor_set(v___x_1950_, 5, v_quotContext_x3f_1943_);
lean_ctor_set(v___x_1950_, 6, v_currMacroScope_1944_);
lean_ctor_set(v___x_1950_, 7, v_ref_1949_);
lean_ctor_set(v___x_1950_, 8, v_snap_x3f_1945_);
lean_ctor_set(v___x_1950_, 9, v_cancelTk_x3f_1946_);
lean_ctor_set_uint8(v___x_1950_, sizeof(void*)*10, v_suppressElabErrors_1947_);
lean_ctor_set_uint8(v___x_1950_, sizeof(void*)*10 + 1, v_checkDeprecated_1948_);
v___x_1951_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_1932_, v___x_1950_, v___y_1934_);
lean_dec_ref_known(v___x_1950_, 10);
return v___x_1951_;
}
else
{
lean_object* v_a_1952_; lean_object* v___x_1954_; uint8_t v_isShared_1955_; uint8_t v_isSharedCheck_1959_; 
lean_dec_ref(v_msg_1932_);
v_a_1952_ = lean_ctor_get(v___x_1936_, 0);
v_isSharedCheck_1959_ = !lean_is_exclusive(v___x_1936_);
if (v_isSharedCheck_1959_ == 0)
{
v___x_1954_ = v___x_1936_;
v_isShared_1955_ = v_isSharedCheck_1959_;
goto v_resetjp_1953_;
}
else
{
lean_inc(v_a_1952_);
lean_dec(v___x_1936_);
v___x_1954_ = lean_box(0);
v_isShared_1955_ = v_isSharedCheck_1959_;
goto v_resetjp_1953_;
}
v_resetjp_1953_:
{
lean_object* v___x_1957_; 
if (v_isShared_1955_ == 0)
{
v___x_1957_ = v___x_1954_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v_a_1952_);
v___x_1957_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
return v___x_1957_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg___boxed(lean_object* v_ref_1960_, lean_object* v_msg_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_){
_start:
{
lean_object* v_res_1965_; 
v_res_1965_ = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_ref_1960_, v_msg_1961_, v___y_1962_, v___y_1963_);
lean_dec(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec(v_ref_1960_);
return v_res_1965_;
}
}
static lean_object* _init_l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1(void){
_start:
{
lean_object* v___x_1967_; lean_object* v___x_1968_; 
v___x_1967_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__0));
v___x_1968_ = l_Lean_stringToMessageData(v___x_1967_);
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(lean_object* v_stx_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_){
_start:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1982_ = lean_unsigned_to_nat(1u);
v___x_1983_ = l_Lean_Syntax_getArg(v_stx_1972_, v___x_1982_);
if (lean_obj_tag(v___x_1983_) == 1)
{
lean_object* v_kind_1984_; 
v_kind_1984_ = lean_ctor_get(v___x_1983_, 1);
lean_inc(v_kind_1984_);
if (lean_obj_tag(v_kind_1984_) == 1)
{
lean_object* v_pre_1985_; 
v_pre_1985_ = lean_ctor_get(v_kind_1984_, 0);
lean_inc(v_pre_1985_);
if (lean_obj_tag(v_pre_1985_) == 1)
{
lean_object* v_pre_1986_; 
v_pre_1986_ = lean_ctor_get(v_pre_1985_, 0);
lean_inc(v_pre_1986_);
if (lean_obj_tag(v_pre_1986_) == 1)
{
lean_object* v_pre_1987_; 
v_pre_1987_ = lean_ctor_get(v_pre_1986_, 0);
lean_inc(v_pre_1987_);
if (lean_obj_tag(v_pre_1987_) == 1)
{
lean_object* v_pre_1988_; 
v_pre_1988_ = lean_ctor_get(v_pre_1987_, 0);
if (lean_obj_tag(v_pre_1988_) == 0)
{
lean_object* v_args_1989_; lean_object* v_str_1990_; lean_object* v_str_1991_; lean_object* v_str_1992_; lean_object* v_str_1993_; lean_object* v___x_1994_; uint8_t v___x_1995_; 
v_args_1989_ = lean_ctor_get(v___x_1983_, 2);
lean_inc_ref(v_args_1989_);
lean_dec_ref_known(v___x_1983_, 3);
v_str_1990_ = lean_ctor_get(v_kind_1984_, 1);
lean_inc_ref(v_str_1990_);
lean_dec_ref_known(v_kind_1984_, 2);
v_str_1991_ = lean_ctor_get(v_pre_1985_, 1);
lean_inc_ref(v_str_1991_);
lean_dec_ref_known(v_pre_1985_, 2);
v_str_1992_ = lean_ctor_get(v_pre_1986_, 1);
lean_inc_ref(v_str_1992_);
lean_dec_ref_known(v_pre_1986_, 2);
v_str_1993_ = lean_ctor_get(v_pre_1987_, 1);
lean_inc_ref(v_str_1993_);
lean_dec_ref_known(v_pre_1987_, 2);
v___x_1994_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
v___x_1995_ = lean_string_dec_eq(v_str_1993_, v___x_1994_);
lean_dec_ref(v_str_1993_);
if (v___x_1995_ == 0)
{
lean_dec_ref(v_str_1992_);
lean_dec_ref(v_str_1991_);
lean_dec_ref(v_str_1990_);
lean_dec_ref(v_args_1989_);
goto v___jp_1976_;
}
else
{
lean_object* v___x_1996_; uint8_t v___x_1997_; 
v___x_1996_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__2));
v___x_1997_ = lean_string_dec_eq(v_str_1992_, v___x_1996_);
lean_dec_ref(v_str_1992_);
if (v___x_1997_ == 0)
{
lean_dec_ref(v_str_1991_);
lean_dec_ref(v_str_1990_);
lean_dec_ref(v_args_1989_);
goto v___jp_1976_;
}
else
{
lean_object* v___x_1998_; uint8_t v___x_1999_; 
v___x_1998_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__3));
v___x_1999_ = lean_string_dec_eq(v_str_1991_, v___x_1998_);
lean_dec_ref(v_str_1991_);
if (v___x_1999_ == 0)
{
lean_dec_ref(v_str_1990_);
lean_dec_ref(v_args_1989_);
goto v___jp_1976_;
}
else
{
lean_object* v___x_2000_; uint8_t v___x_2001_; 
v___x_2000_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__4));
v___x_2001_ = lean_string_dec_eq(v_str_1990_, v___x_2000_);
lean_dec_ref(v_str_1990_);
if (v___x_2001_ == 0)
{
lean_dec_ref(v_args_1989_);
goto v___jp_1976_;
}
else
{
lean_object* v___x_2002_; lean_object* v___x_2003_; uint8_t v___x_2004_; 
v___x_2002_ = lean_array_get_size(v_args_1989_);
v___x_2003_ = lean_unsigned_to_nat(2u);
v___x_2004_ = lean_nat_dec_eq(v___x_2002_, v___x_2003_);
if (v___x_2004_ == 0)
{
lean_dec_ref(v_args_1989_);
goto v___jp_1976_;
}
else
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
v___x_2005_ = lean_unsigned_to_nat(0u);
v___x_2006_ = lean_array_fget(v_args_1989_, v___x_2005_);
lean_dec_ref(v_args_1989_);
if (lean_obj_tag(v___x_2006_) == 2)
{
lean_object* v_val_2007_; lean_object* v___x_2008_; 
lean_dec(v_stx_1972_);
v_val_2007_ = lean_ctor_get(v___x_2006_, 1);
lean_inc_ref(v_val_2007_);
lean_dec_ref_known(v___x_2006_, 2);
v___x_2008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2008_, 0, v_val_2007_);
return v___x_2008_;
}
else
{
lean_dec(v___x_2006_);
goto v___jp_1976_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1987_, 2);
lean_dec_ref_known(v_pre_1986_, 2);
lean_dec_ref_known(v_pre_1985_, 2);
lean_dec_ref_known(v_kind_1984_, 2);
lean_dec_ref_known(v___x_1983_, 3);
goto v___jp_1976_;
}
}
else
{
lean_dec(v_pre_1987_);
lean_dec_ref_known(v_pre_1986_, 2);
lean_dec_ref_known(v_pre_1985_, 2);
lean_dec_ref_known(v_kind_1984_, 2);
lean_dec_ref_known(v___x_1983_, 3);
goto v___jp_1976_;
}
}
else
{
lean_dec(v_pre_1986_);
lean_dec_ref_known(v_pre_1985_, 2);
lean_dec_ref_known(v_kind_1984_, 2);
lean_dec_ref_known(v___x_1983_, 3);
goto v___jp_1976_;
}
}
else
{
lean_dec_ref_known(v_kind_1984_, 2);
lean_dec(v_pre_1985_);
lean_dec_ref_known(v___x_1983_, 3);
goto v___jp_1976_;
}
}
else
{
lean_dec(v_kind_1984_);
lean_dec_ref_known(v___x_1983_, 3);
goto v___jp_1976_;
}
}
else
{
lean_dec(v___x_1983_);
goto v___jp_1976_;
}
v___jp_1976_:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1977_ = lean_obj_once(&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1, &l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1_once, _init_l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1);
lean_inc(v_stx_1972_);
v___x_1978_ = l_Lean_MessageData_ofSyntax(v_stx_1972_);
v___x_1979_ = l_Lean_indentD(v___x_1978_);
v___x_1980_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1980_, 0, v___x_1977_);
lean_ctor_set(v___x_1980_, 1, v___x_1979_);
v___x_1981_ = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_stx_1972_, v___x_1980_, v___y_1973_, v___y_1974_);
lean_dec(v_stx_1972_);
return v___x_1981_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___boxed(lean_object* v_stx_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_){
_start:
{
lean_object* v_res_2013_; 
v_res_2013_ = l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(v_stx_2009_, v___y_2010_, v___y_2011_);
lean_dec(v___y_2011_);
lean_dec_ref(v___y_2010_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(lean_object* v_as_2014_, size_t v_sz_2015_, size_t v_i_2016_, lean_object* v_b_2017_){
_start:
{
lean_object* v_a_2019_; uint8_t v___x_2023_; 
v___x_2023_ = lean_usize_dec_lt(v_i_2016_, v_sz_2015_);
if (v___x_2023_ == 0)
{
return v_b_2017_;
}
else
{
lean_object* v_a_2024_; lean_object* v_fst_2025_; lean_object* v_snd_2026_; lean_object* v_out_2027_; uint8_t v___x_2028_; 
v_a_2024_ = lean_array_uget_borrowed(v_as_2014_, v_i_2016_);
v_fst_2025_ = lean_ctor_get(v_a_2024_, 0);
v_snd_2026_ = lean_ctor_get(v_a_2024_, 1);
v_out_2027_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_2028_ = lean_string_dec_eq(v_snd_2026_, v_out_2027_);
if (v___x_2028_ == 0)
{
uint8_t v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; 
v___x_2029_ = lean_unbox(v_fst_2025_);
v___x_2030_ = l_Lean_Diff_Action_linePrefix(v___x_2029_);
v___x_2031_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8));
v___x_2032_ = lean_string_append(v___x_2030_, v___x_2031_);
v___x_2033_ = lean_string_append(v___x_2032_, v_snd_2026_);
v___x_2034_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_2035_ = lean_string_append(v___x_2033_, v___x_2034_);
v___x_2036_ = lean_string_append(v_b_2017_, v___x_2035_);
lean_dec_ref(v___x_2035_);
v_a_2019_ = v___x_2036_;
goto v___jp_2018_;
}
else
{
uint8_t v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; 
v___x_2037_ = lean_unbox(v_fst_2025_);
v___x_2038_ = l_Lean_Diff_Action_linePrefix(v___x_2037_);
v___x_2039_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_2040_ = lean_string_append(v___x_2038_, v___x_2039_);
v___x_2041_ = lean_string_append(v_b_2017_, v___x_2040_);
lean_dec_ref(v___x_2040_);
v_a_2019_ = v___x_2041_;
goto v___jp_2018_;
}
}
v___jp_2018_:
{
size_t v___x_2020_; size_t v___x_2021_; 
v___x_2020_ = ((size_t)1ULL);
v___x_2021_ = lean_usize_add(v_i_2016_, v___x_2020_);
v_i_2016_ = v___x_2021_;
v_b_2017_ = v_a_2019_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19___boxed(lean_object* v_as_2042_, lean_object* v_sz_2043_, lean_object* v_i_2044_, lean_object* v_b_2045_){
_start:
{
size_t v_sz_boxed_2046_; size_t v_i_boxed_2047_; lean_object* v_res_2048_; 
v_sz_boxed_2046_ = lean_unbox_usize(v_sz_2043_);
lean_dec(v_sz_2043_);
v_i_boxed_2047_ = lean_unbox_usize(v_i_2044_);
lean_dec(v_i_2044_);
v_res_2048_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(v_as_2042_, v_sz_boxed_2046_, v_i_boxed_2047_, v_b_2045_);
lean_dec_ref(v_as_2042_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(lean_object* v_lines_2049_){
_start:
{
lean_object* v_out_2050_; size_t v_sz_2051_; size_t v___x_2052_; lean_object* v___x_2053_; 
v_out_2050_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v_sz_2051_ = lean_array_size(v_lines_2049_);
v___x_2052_ = ((size_t)0ULL);
v___x_2053_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(v_lines_2049_, v_sz_2051_, v___x_2052_, v_out_2050_);
return v___x_2053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8___boxed(lean_object* v_lines_2054_){
_start:
{
lean_object* v_res_2055_; 
v_res_2055_ = l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(v_lines_2054_);
lean_dec_ref(v_lines_2054_);
return v_res_2055_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(lean_object* v_filterFn_2056_, lean_object* v_as_x27_2057_, lean_object* v_b_2058_){
_start:
{
if (!lean_is_scalar(v_as_x27_2057_))
{
lean_object* v_head_2061_; uint8_t v_isSilent_2062_; 
v_head_2061_ = lean_ctor_get(v_as_x27_2057_, 0);
v_isSilent_2062_ = lean_ctor_get_uint8(v_head_2061_, sizeof(void*)*5 + 2);
if (v_isSilent_2062_ == 0)
{
lean_object* v_tail_2063_; lean_object* v_fst_2064_; lean_object* v_snd_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2085_; 
v_tail_2063_ = lean_ctor_get(v_as_x27_2057_, 1);
v_fst_2064_ = lean_ctor_get(v_b_2058_, 0);
v_snd_2065_ = lean_ctor_get(v_b_2058_, 1);
v_isSharedCheck_2085_ = !lean_is_exclusive(v_b_2058_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2067_ = v_b_2058_;
v_isShared_2068_ = v_isSharedCheck_2085_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_snd_2065_);
lean_inc(v_fst_2064_);
lean_dec(v_b_2058_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2085_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v___x_2069_; uint8_t v___x_2070_; 
lean_inc_ref(v_filterFn_2056_);
lean_inc(v_head_2061_);
v___x_2069_ = lean_apply_1(v_filterFn_2056_, v_head_2061_);
v___x_2070_ = lean_unbox(v___x_2069_);
switch(v___x_2070_)
{
case 0:
{
lean_object* v___x_2071_; lean_object* v___x_2073_; 
lean_inc(v_head_2061_);
v___x_2071_ = l_Lean_MessageLog_add(v_head_2061_, v_fst_2064_);
if (v_isShared_2068_ == 0)
{
lean_ctor_set(v___x_2067_, 0, v___x_2071_);
v___x_2073_ = v___x_2067_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2071_);
lean_ctor_set(v_reuseFailAlloc_2075_, 1, v_snd_2065_);
v___x_2073_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
v_as_x27_2057_ = v_tail_2063_;
v_b_2058_ = v___x_2073_;
goto _start;
}
}
case 1:
{
lean_object* v___x_2077_; 
if (v_isShared_2068_ == 0)
{
v___x_2077_ = v___x_2067_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2079_; 
v_reuseFailAlloc_2079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2079_, 0, v_fst_2064_);
lean_ctor_set(v_reuseFailAlloc_2079_, 1, v_snd_2065_);
v___x_2077_ = v_reuseFailAlloc_2079_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
v_as_x27_2057_ = v_tail_2063_;
v_b_2058_ = v___x_2077_;
goto _start;
}
}
case 2:
{
lean_object* v___x_2080_; lean_object* v___x_2082_; 
lean_inc(v_head_2061_);
v___x_2080_ = l_Lean_MessageLog_add(v_head_2061_, v_snd_2065_);
if (v_isShared_2068_ == 0)
{
lean_ctor_set(v___x_2067_, 1, v___x_2080_);
v___x_2082_ = v___x_2067_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v_fst_2064_);
lean_ctor_set(v_reuseFailAlloc_2084_, 1, v___x_2080_);
v___x_2082_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
v_as_x27_2057_ = v_tail_2063_;
v_b_2058_ = v___x_2082_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_tail_2086_; lean_object* v_fst_2087_; lean_object* v_snd_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2096_; 
v_tail_2086_ = lean_ctor_get(v_as_x27_2057_, 1);
v_fst_2087_ = lean_ctor_get(v_b_2058_, 0);
v_snd_2088_ = lean_ctor_get(v_b_2058_, 1);
v_isSharedCheck_2096_ = !lean_is_exclusive(v_b_2058_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2090_ = v_b_2058_;
v_isShared_2091_ = v_isSharedCheck_2096_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_snd_2088_);
lean_inc(v_fst_2087_);
lean_dec(v_b_2058_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2096_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2093_; 
if (v_isShared_2091_ == 0)
{
v___x_2093_ = v___x_2090_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v_fst_2087_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v_snd_2088_);
v___x_2093_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
v_as_x27_2057_ = v_tail_2086_;
v_b_2058_ = v___x_2093_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2060_; 
lean_dec_ref(v_filterFn_2056_);
v___x_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2060_, 0, v_b_2058_);
return v___x_2060_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg___boxed(lean_object* v_filterFn_2097_, lean_object* v_as_x27_2098_, lean_object* v_b_2099_, lean_object* v___y_2100_){
_start:
{
lean_object* v_res_2101_; 
v_res_2101_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_2097_, v_as_x27_2098_, v_b_2099_);
lean_dec(v_as_x27_2098_);
return v_res_2101_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(lean_object* v_s_2102_, lean_object* v_a_2103_, uint8_t v_b_2104_){
_start:
{
uint8_t v___x_2105_; 
v___x_2105_ = 0;
switch(lean_obj_tag(v_a_2103_))
{
case 0:
{
lean_object* v_pos_2106_; lean_object* v_startInclusive_2107_; lean_object* v_endExclusive_2108_; lean_object* v___x_2109_; uint8_t v_decide_2110_; 
v_pos_2106_ = lean_ctor_get(v_a_2103_, 0);
lean_inc(v_pos_2106_);
lean_dec_ref_known(v_a_2103_, 1);
v_startInclusive_2107_ = lean_ctor_get(v_s_2102_, 1);
v_endExclusive_2108_ = lean_ctor_get(v_s_2102_, 2);
v___x_2109_ = lean_nat_sub(v_endExclusive_2108_, v_startInclusive_2107_);
v_decide_2110_ = lean_nat_dec_eq(v_pos_2106_, v___x_2109_);
lean_dec(v___x_2109_);
lean_dec(v_pos_2106_);
if (v_decide_2110_ == 0)
{
uint8_t v___x_2111_; 
v___x_2111_ = 1;
return v___x_2111_;
}
else
{
return v_decide_2110_;
}
}
case 1:
{
lean_object* v_pos_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2125_; 
v_pos_2112_ = lean_ctor_get(v_a_2103_, 0);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_a_2103_);
if (v_isSharedCheck_2125_ == 0)
{
v___x_2114_ = v_a_2103_;
v_isShared_2115_ = v_isSharedCheck_2125_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_pos_2112_);
lean_dec(v_a_2103_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2125_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
lean_object* v_str_2116_; lean_object* v_startInclusive_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2122_; 
v_str_2116_ = lean_ctor_get(v_s_2102_, 0);
v_startInclusive_2117_ = lean_ctor_get(v_s_2102_, 1);
v___x_2118_ = lean_nat_add(v_startInclusive_2117_, v_pos_2112_);
lean_dec(v_pos_2112_);
v___x_2119_ = lean_string_utf8_next_fast(v_str_2116_, v___x_2118_);
lean_dec(v___x_2118_);
v___x_2120_ = lean_nat_sub(v___x_2119_, v_startInclusive_2117_);
if (v_isShared_2115_ == 0)
{
lean_ctor_set_tag(v___x_2114_, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2120_);
v___x_2122_ = v___x_2114_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2120_);
v___x_2122_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
v_a_2103_ = v___x_2122_;
v_b_2104_ = v___x_2105_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_2126_; lean_object* v_table_2127_; lean_object* v_stackPos_2128_; lean_object* v_needlePos_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2182_; 
v_needle_2126_ = lean_ctor_get(v_a_2103_, 0);
v_table_2127_ = lean_ctor_get(v_a_2103_, 1);
v_stackPos_2128_ = lean_ctor_get(v_a_2103_, 2);
v_needlePos_2129_ = lean_ctor_get(v_a_2103_, 3);
v_isSharedCheck_2182_ = !lean_is_exclusive(v_a_2103_);
if (v_isSharedCheck_2182_ == 0)
{
v___x_2131_ = v_a_2103_;
v_isShared_2132_ = v_isSharedCheck_2182_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_needlePos_2129_);
lean_inc(v_stackPos_2128_);
lean_inc(v_table_2127_);
lean_inc(v_needle_2126_);
lean_dec(v_a_2103_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2182_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v_str_2133_; lean_object* v_startInclusive_2134_; lean_object* v_endExclusive_2135_; lean_object* v_str_2136_; lean_object* v_startInclusive_2137_; lean_object* v_endExclusive_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; uint8_t v___x_2143_; 
v_str_2133_ = lean_ctor_get(v_needle_2126_, 0);
v_startInclusive_2134_ = lean_ctor_get(v_needle_2126_, 1);
v_endExclusive_2135_ = lean_ctor_get(v_needle_2126_, 2);
v_str_2136_ = lean_ctor_get(v_s_2102_, 0);
v_startInclusive_2137_ = lean_ctor_get(v_s_2102_, 1);
v_endExclusive_2138_ = lean_ctor_get(v_s_2102_, 2);
v___x_2139_ = lean_nat_sub(v_stackPos_2128_, v_needlePos_2129_);
v___x_2140_ = lean_nat_sub(v_endExclusive_2135_, v_startInclusive_2134_);
v___x_2141_ = lean_nat_add(v___x_2139_, v___x_2140_);
v___x_2142_ = lean_nat_sub(v_endExclusive_2138_, v_startInclusive_2137_);
v___x_2143_ = lean_nat_dec_le(v___x_2141_, v___x_2142_);
lean_dec(v___x_2141_);
if (v___x_2143_ == 0)
{
uint8_t v___x_2144_; 
lean_dec(v___x_2140_);
lean_del_object(v___x_2131_);
lean_dec(v_needlePos_2129_);
lean_dec(v_stackPos_2128_);
lean_dec_ref(v_table_2127_);
lean_dec_ref(v_needle_2126_);
v___x_2144_ = lean_nat_dec_lt(v___x_2139_, v___x_2142_);
lean_dec(v___x_2142_);
lean_dec(v___x_2139_);
if (v___x_2144_ == 0)
{
return v_b_2104_;
}
else
{
lean_object* v___x_2145_; 
v___x_2145_ = lean_box(3);
v_a_2103_ = v___x_2145_;
v_b_2104_ = v___x_2105_;
goto _start;
}
}
else
{
lean_object* v___x_2147_; uint8_t v_stackByte_2148_; lean_object* v___x_2149_; uint8_t v_patByte_2150_; uint8_t v___x_2151_; 
lean_dec(v___x_2142_);
lean_dec(v___x_2139_);
v___x_2147_ = lean_nat_add(v_startInclusive_2137_, v_stackPos_2128_);
v_stackByte_2148_ = lean_string_get_byte_fast(v_str_2136_, v___x_2147_);
v___x_2149_ = lean_nat_add(v_startInclusive_2134_, v_needlePos_2129_);
v_patByte_2150_ = lean_string_get_byte_fast(v_str_2133_, v___x_2149_);
v___x_2151_ = lean_uint8_dec_eq(v_stackByte_2148_, v_patByte_2150_);
if (v___x_2151_ == 0)
{
lean_object* v___x_2152_; uint8_t v_decide_2153_; 
lean_dec(v___x_2140_);
v___x_2152_ = lean_unsigned_to_nat(0u);
v_decide_2153_ = lean_nat_dec_eq(v_needlePos_2129_, v___x_2152_);
if (v_decide_2153_ == 0)
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v_newNeedlePos_2156_; uint8_t v___x_2157_; 
v___x_2154_ = lean_unsigned_to_nat(1u);
v___x_2155_ = lean_nat_sub(v_needlePos_2129_, v___x_2154_);
lean_dec(v_needlePos_2129_);
v_newNeedlePos_2156_ = lean_array_fget_borrowed(v_table_2127_, v___x_2155_);
lean_dec(v___x_2155_);
v___x_2157_ = lean_nat_dec_eq(v_newNeedlePos_2156_, v___x_2152_);
if (v___x_2157_ == 0)
{
lean_object* v___x_2159_; 
lean_inc(v_newNeedlePos_2156_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 3, v_newNeedlePos_2156_);
v___x_2159_ = v___x_2131_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v_needle_2126_);
lean_ctor_set(v_reuseFailAlloc_2161_, 1, v_table_2127_);
lean_ctor_set(v_reuseFailAlloc_2161_, 2, v_stackPos_2128_);
lean_ctor_set(v_reuseFailAlloc_2161_, 3, v_newNeedlePos_2156_);
v___x_2159_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
v_a_2103_ = v___x_2159_;
v_b_2104_ = v___x_2105_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_2162_; lean_object* v___x_2164_; 
v_nextStackPos_2162_ = l_String_Slice_posGE___redArg(v_s_2102_, v_stackPos_2128_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 3, v___x_2152_);
lean_ctor_set(v___x_2131_, 2, v_nextStackPos_2162_);
v___x_2164_ = v___x_2131_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v_needle_2126_);
lean_ctor_set(v_reuseFailAlloc_2166_, 1, v_table_2127_);
lean_ctor_set(v_reuseFailAlloc_2166_, 2, v_nextStackPos_2162_);
lean_ctor_set(v_reuseFailAlloc_2166_, 3, v___x_2152_);
v___x_2164_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
v_a_2103_ = v___x_2164_;
v_b_2104_ = v___x_2105_;
goto _start;
}
}
}
else
{
lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v_nextStackPos_2169_; lean_object* v___x_2171_; 
lean_dec(v_needlePos_2129_);
v___x_2167_ = lean_unsigned_to_nat(1u);
v___x_2168_ = lean_nat_add(v_stackPos_2128_, v___x_2167_);
lean_dec(v_stackPos_2128_);
v_nextStackPos_2169_ = l_String_Slice_posGE___redArg(v_s_2102_, v___x_2168_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 3, v___x_2152_);
lean_ctor_set(v___x_2131_, 2, v_nextStackPos_2169_);
v___x_2171_ = v___x_2131_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2173_; 
v_reuseFailAlloc_2173_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2173_, 0, v_needle_2126_);
lean_ctor_set(v_reuseFailAlloc_2173_, 1, v_table_2127_);
lean_ctor_set(v_reuseFailAlloc_2173_, 2, v_nextStackPos_2169_);
lean_ctor_set(v_reuseFailAlloc_2173_, 3, v___x_2152_);
v___x_2171_ = v_reuseFailAlloc_2173_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
v_a_2103_ = v___x_2171_;
v_b_2104_ = v___x_2105_;
goto _start;
}
}
}
else
{
lean_object* v___x_2174_; lean_object* v_nextNeedlePos_2175_; uint8_t v_decide_2176_; 
v___x_2174_ = lean_unsigned_to_nat(1u);
v_nextNeedlePos_2175_ = lean_nat_add(v_needlePos_2129_, v___x_2174_);
lean_dec(v_needlePos_2129_);
v_decide_2176_ = lean_nat_dec_eq(v_nextNeedlePos_2175_, v___x_2140_);
lean_dec(v___x_2140_);
if (v_decide_2176_ == 0)
{
lean_object* v_nextStackPos_2177_; lean_object* v___x_2179_; 
v_nextStackPos_2177_ = lean_nat_add(v_stackPos_2128_, v___x_2174_);
lean_dec(v_stackPos_2128_);
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 3, v_nextNeedlePos_2175_);
lean_ctor_set(v___x_2131_, 2, v_nextStackPos_2177_);
v___x_2179_ = v___x_2131_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2181_; 
v_reuseFailAlloc_2181_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2181_, 0, v_needle_2126_);
lean_ctor_set(v_reuseFailAlloc_2181_, 1, v_table_2127_);
lean_ctor_set(v_reuseFailAlloc_2181_, 2, v_nextStackPos_2177_);
lean_ctor_set(v_reuseFailAlloc_2181_, 3, v_nextNeedlePos_2175_);
v___x_2179_ = v_reuseFailAlloc_2181_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
v_a_2103_ = v___x_2179_;
goto _start;
}
}
else
{
lean_dec(v_nextNeedlePos_2175_);
lean_del_object(v___x_2131_);
lean_dec(v_stackPos_2128_);
lean_dec_ref(v_table_2127_);
lean_dec_ref(v_needle_2126_);
return v_decide_2176_;
}
}
}
}
}
case 3:
{
return v_b_2104_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg___boxed(lean_object* v_s_2183_, lean_object* v_a_2184_, lean_object* v_b_2185_){
_start:
{
uint8_t v_b_boxed_2186_; uint8_t v_res_2187_; lean_object* v_r_2188_; 
v_b_boxed_2186_ = lean_unbox(v_b_2185_);
v_res_2187_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_2183_, v_a_2184_, v_b_boxed_2186_);
lean_dec_ref(v_s_2183_);
v_r_2188_ = lean_box(v_res_2187_);
return v_r_2188_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(lean_object* v___x_2191_, lean_object* v_s_2192_){
_start:
{
lean_object* v___y_2194_; lean_object* v___x_2197_; lean_object* v___x_2198_; uint8_t v___x_2199_; 
v___x_2197_ = lean_unsigned_to_nat(0u);
v___x_2198_ = lean_string_utf8_byte_size(v___x_2191_);
v___x_2199_ = lean_nat_dec_eq(v___x_2198_, v___x_2197_);
if (v___x_2199_ == 0)
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
v___x_2200_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2191_);
lean_ctor_set(v___x_2200_, 1, v___x_2197_);
lean_ctor_set(v___x_2200_, 2, v___x_2198_);
v___x_2201_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_2200_);
v___x_2202_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_2202_, 0, v___x_2200_);
lean_ctor_set(v___x_2202_, 1, v___x_2201_);
lean_ctor_set(v___x_2202_, 2, v___x_2197_);
lean_ctor_set(v___x_2202_, 3, v___x_2197_);
v___y_2194_ = v___x_2202_;
goto v___jp_2193_;
}
else
{
lean_object* v___x_2203_; 
lean_dec_ref(v___x_2191_);
v___x_2203_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0));
v___y_2194_ = v___x_2203_;
goto v___jp_2193_;
}
v___jp_2193_:
{
uint8_t v___x_2195_; uint8_t v___x_2196_; 
v___x_2195_ = 0;
v___x_2196_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_2192_, v___y_2194_, v___x_2195_);
return v___x_2196_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___boxed(lean_object* v___x_2204_, lean_object* v_s_2205_){
_start:
{
uint8_t v_res_2206_; lean_object* v_r_2207_; 
v_res_2206_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(v___x_2204_, v_s_2205_);
lean_dec_ref(v_s_2205_);
v_r_2207_ = lean_box(v_res_2206_);
return v_r_2207_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0(uint8_t v_suppressElabErrors_2208_, lean_object* v_x_2209_){
_start:
{
if (lean_obj_tag(v_x_2209_) == 1)
{
lean_object* v_pre_2210_; 
v_pre_2210_ = lean_ctor_get(v_x_2209_, 0);
if (lean_obj_tag(v_pre_2210_) == 0)
{
lean_object* v_str_2211_; lean_object* v___x_2212_; uint8_t v___x_2213_; 
v_str_2211_ = lean_ctor_get(v_x_2209_, 1);
v___x_2212_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__2));
v___x_2213_ = lean_string_dec_eq(v_str_2211_, v___x_2212_);
if (v___x_2213_ == 0)
{
return v___x_2213_;
}
else
{
return v_suppressElabErrors_2208_;
}
}
else
{
uint8_t v___x_2214_; 
v___x_2214_ = 0;
return v___x_2214_;
}
}
else
{
uint8_t v___x_2215_; 
v___x_2215_ = 0;
return v___x_2215_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0___boxed(lean_object* v_suppressElabErrors_2216_, lean_object* v_x_2217_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2218_; uint8_t v_res_2219_; lean_object* v_r_2220_; 
v_suppressElabErrors_boxed_2218_ = lean_unbox(v_suppressElabErrors_2216_);
v_res_2219_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0(v_suppressElabErrors_boxed_2218_, v_x_2217_);
lean_dec(v_x_2217_);
v_r_2220_ = lean_box(v_res_2219_);
return v_r_2220_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(lean_object* v_ref_2221_, lean_object* v_msgData_2222_, uint8_t v_severity_2223_, uint8_t v_isSilent_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_){
_start:
{
uint8_t v___y_2229_; uint8_t v___y_2230_; lean_object* v___y_2231_; lean_object* v___y_2232_; lean_object* v___y_2233_; lean_object* v___y_2234_; lean_object* v___y_2235_; lean_object* v___y_2236_; uint8_t v___y_2294_; lean_object* v___y_2295_; uint8_t v___y_2296_; lean_object* v___y_2297_; uint8_t v___y_2320_; uint8_t v___y_2321_; lean_object* v___y_2322_; lean_object* v___y_2323_; uint8_t v___y_2327_; uint8_t v___y_2328_; uint8_t v___x_2343_; uint8_t v___y_2345_; uint8_t v___x_2355_; 
v___x_2343_ = 2;
v___x_2355_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2223_, v___x_2343_);
if (v___x_2355_ == 0)
{
v___y_2345_ = v___x_2355_;
goto v___jp_2344_;
}
else
{
uint8_t v___x_2356_; 
lean_inc_ref(v_msgData_2222_);
v___x_2356_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2222_);
if (v___x_2356_ == 0)
{
v___y_2345_ = v___x_2356_;
goto v___jp_2344_;
}
else
{
lean_object* v___x_2357_; lean_object* v___x_2358_; 
lean_dec_ref(v_msgData_2222_);
v___x_2357_ = lean_box(0);
v___x_2358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2358_, 0, v___x_2357_);
return v___x_2358_;
}
}
v___jp_2228_:
{
lean_object* v___x_2237_; 
v___x_2237_ = l_Lean_Elab_Command_getScope___redArg(v___y_2236_);
if (lean_ptr_tag(v___x_2237_) == 0)
{
lean_object* v_a_2238_; lean_object* v_currNamespace_2239_; lean_object* v___x_2240_; 
v_a_2238_ = lean_ctor_get(v___x_2237_, 0);
lean_inc(v_a_2238_);
lean_dec_ref_known(v___x_2237_, 1);
v_currNamespace_2239_ = lean_ctor_get(v_a_2238_, 2);
lean_inc(v_currNamespace_2239_);
lean_dec(v_a_2238_);
v___x_2240_ = l_Lean_Elab_Command_getScope___redArg(v___y_2236_);
if (lean_ptr_tag(v___x_2240_) == 0)
{
lean_object* v_a_2241_; lean_object* v___x_2243_; uint8_t v_isShared_2244_; uint8_t v_isSharedCheck_2276_; 
v_a_2241_ = lean_ctor_get(v___x_2240_, 0);
v_isSharedCheck_2276_ = !lean_is_exclusive(v___x_2240_);
if (v_isSharedCheck_2276_ == 0)
{
v___x_2243_ = v___x_2240_;
v_isShared_2244_ = v_isSharedCheck_2276_;
goto v_resetjp_2242_;
}
else
{
lean_inc(v_a_2241_);
lean_dec(v___x_2240_);
v___x_2243_ = lean_box(0);
v_isShared_2244_ = v_isSharedCheck_2276_;
goto v_resetjp_2242_;
}
v_resetjp_2242_:
{
lean_object* v_openDecls_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v_env_2250_; lean_object* v_messages_2251_; lean_object* v_scopes_2252_; lean_object* v_usedQuotCtxts_2253_; lean_object* v_nextMacroScope_2254_; lean_object* v_maxRecDepth_2255_; lean_object* v_ngen_2256_; lean_object* v_auxDeclNGen_2257_; lean_object* v_infoState_2258_; lean_object* v_traceState_2259_; lean_object* v_snapshotTasks_2260_; lean_object* v_prevLinterStates_2261_; lean_object* v_codeQualityEntryTasks_2262_; lean_object* v___x_2264_; uint8_t v_isShared_2265_; uint8_t v_isSharedCheck_2275_; 
v_openDecls_2245_ = lean_ctor_get(v_a_2241_, 3);
lean_inc(v_openDecls_2245_);
lean_dec(v_a_2241_);
v___x_2246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2246_, 0, v_currNamespace_2239_);
lean_ctor_set(v___x_2246_, 1, v_openDecls_2245_);
v___x_2247_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2246_);
lean_ctor_set(v___x_2247_, 1, v___y_2231_);
lean_inc_ref(v___y_2234_);
lean_inc_ref(v___y_2233_);
v___x_2248_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2248_, 0, v___y_2233_);
lean_ctor_set(v___x_2248_, 1, v___y_2232_);
lean_ctor_set(v___x_2248_, 2, v___y_2235_);
lean_ctor_set(v___x_2248_, 3, v___y_2234_);
lean_ctor_set(v___x_2248_, 4, v___x_2247_);
lean_ctor_set_uint8(v___x_2248_, sizeof(void*)*5, v___y_2230_);
lean_ctor_set_uint8(v___x_2248_, sizeof(void*)*5 + 1, v___y_2229_);
lean_ctor_set_uint8(v___x_2248_, sizeof(void*)*5 + 2, v_isSilent_2224_);
v___x_2249_ = lean_st_ref_take(v___y_2236_);
v_env_2250_ = lean_ctor_get(v___x_2249_, 0);
v_messages_2251_ = lean_ctor_get(v___x_2249_, 1);
v_scopes_2252_ = lean_ctor_get(v___x_2249_, 2);
v_usedQuotCtxts_2253_ = lean_ctor_get(v___x_2249_, 3);
v_nextMacroScope_2254_ = lean_ctor_get(v___x_2249_, 4);
v_maxRecDepth_2255_ = lean_ctor_get(v___x_2249_, 5);
v_ngen_2256_ = lean_ctor_get(v___x_2249_, 6);
v_auxDeclNGen_2257_ = lean_ctor_get(v___x_2249_, 7);
v_infoState_2258_ = lean_ctor_get(v___x_2249_, 8);
v_traceState_2259_ = lean_ctor_get(v___x_2249_, 9);
v_snapshotTasks_2260_ = lean_ctor_get(v___x_2249_, 10);
v_prevLinterStates_2261_ = lean_ctor_get(v___x_2249_, 11);
v_codeQualityEntryTasks_2262_ = lean_ctor_get(v___x_2249_, 12);
v_isSharedCheck_2275_ = !lean_is_exclusive(v___x_2249_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2264_ = v___x_2249_;
v_isShared_2265_ = v_isSharedCheck_2275_;
goto v_resetjp_2263_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2262_);
lean_inc(v_prevLinterStates_2261_);
lean_inc(v_snapshotTasks_2260_);
lean_inc(v_traceState_2259_);
lean_inc(v_infoState_2258_);
lean_inc(v_auxDeclNGen_2257_);
lean_inc(v_ngen_2256_);
lean_inc(v_maxRecDepth_2255_);
lean_inc(v_nextMacroScope_2254_);
lean_inc(v_usedQuotCtxts_2253_);
lean_inc(v_scopes_2252_);
lean_inc(v_messages_2251_);
lean_inc(v_env_2250_);
lean_dec(v___x_2249_);
v___x_2264_ = lean_box(0);
v_isShared_2265_ = v_isSharedCheck_2275_;
goto v_resetjp_2263_;
}
v_resetjp_2263_:
{
lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2269_; 
v___x_2266_ = lean_box(0);
v___x_2267_ = l_Lean_MessageLog_add(v___x_2248_, v_messages_2251_);
if (v_isShared_2265_ == 0)
{
lean_ctor_set(v___x_2264_, 1, v___x_2267_);
v___x_2269_ = v___x_2264_;
goto v_reusejp_2268_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v_env_2250_);
lean_ctor_set(v_reuseFailAlloc_2274_, 1, v___x_2267_);
lean_ctor_set(v_reuseFailAlloc_2274_, 2, v_scopes_2252_);
lean_ctor_set(v_reuseFailAlloc_2274_, 3, v_usedQuotCtxts_2253_);
lean_ctor_set(v_reuseFailAlloc_2274_, 4, v_nextMacroScope_2254_);
lean_ctor_set(v_reuseFailAlloc_2274_, 5, v_maxRecDepth_2255_);
lean_ctor_set(v_reuseFailAlloc_2274_, 6, v_ngen_2256_);
lean_ctor_set(v_reuseFailAlloc_2274_, 7, v_auxDeclNGen_2257_);
lean_ctor_set(v_reuseFailAlloc_2274_, 8, v_infoState_2258_);
lean_ctor_set(v_reuseFailAlloc_2274_, 9, v_traceState_2259_);
lean_ctor_set(v_reuseFailAlloc_2274_, 10, v_snapshotTasks_2260_);
lean_ctor_set(v_reuseFailAlloc_2274_, 11, v_prevLinterStates_2261_);
lean_ctor_set(v_reuseFailAlloc_2274_, 12, v_codeQualityEntryTasks_2262_);
v___x_2269_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2268_;
}
v_reusejp_2268_:
{
lean_object* v___x_2270_; lean_object* v___x_2272_; 
v___x_2270_ = lean_st_ref_put(v___y_2236_, v___x_2269_);
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 0, v___x_2266_);
v___x_2272_ = v___x_2243_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v___x_2266_);
v___x_2272_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
return v___x_2272_;
}
}
}
}
}
else
{
lean_object* v_a_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2284_; 
lean_dec(v_currNamespace_2239_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2232_);
lean_dec_ref(v___y_2231_);
v_a_2277_ = lean_ctor_get(v___x_2240_, 0);
v_isSharedCheck_2284_ = !lean_is_exclusive(v___x_2240_);
if (v_isSharedCheck_2284_ == 0)
{
v___x_2279_ = v___x_2240_;
v_isShared_2280_ = v_isSharedCheck_2284_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_a_2277_);
lean_dec(v___x_2240_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2284_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
lean_object* v___x_2282_; 
if (v_isShared_2280_ == 0)
{
v___x_2282_ = v___x_2279_;
goto v_reusejp_2281_;
}
else
{
lean_object* v_reuseFailAlloc_2283_; 
v_reuseFailAlloc_2283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2283_, 0, v_a_2277_);
v___x_2282_ = v_reuseFailAlloc_2283_;
goto v_reusejp_2281_;
}
v_reusejp_2281_:
{
return v___x_2282_;
}
}
}
}
else
{
lean_object* v_a_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2292_; 
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2232_);
lean_dec_ref(v___y_2231_);
v_a_2285_ = lean_ctor_get(v___x_2237_, 0);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___x_2237_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2287_ = v___x_2237_;
v_isShared_2288_ = v_isSharedCheck_2292_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_a_2285_);
lean_dec(v___x_2237_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2292_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
lean_object* v___x_2290_; 
if (v_isShared_2288_ == 0)
{
v___x_2290_ = v___x_2287_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_a_2285_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
}
v___jp_2293_:
{
lean_object* v_fileName_2298_; lean_object* v_fileMap_2299_; uint8_t v_suppressElabErrors_2300_; lean_object* v___x_2301_; lean_object* v___f_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v_a_2305_; lean_object* v___x_2307_; uint8_t v_isShared_2308_; uint8_t v_isSharedCheck_2318_; 
v_fileName_2298_ = lean_ctor_get(v___y_2225_, 0);
v_fileMap_2299_ = lean_ctor_get(v___y_2225_, 1);
v_suppressElabErrors_2300_ = lean_ctor_get_uint8(v___y_2225_, sizeof(void*)*10);
v___x_2301_ = lean_box(v_suppressElabErrors_2300_);
v___f_2302_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2302_, 0, v___x_2301_);
v___x_2303_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2222_);
v___x_2304_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v___x_2303_, v___y_2226_);
v_a_2305_ = lean_ctor_get(v___x_2304_, 0);
v_isSharedCheck_2318_ = !lean_is_exclusive(v___x_2304_);
if (v_isSharedCheck_2318_ == 0)
{
v___x_2307_ = v___x_2304_;
v_isShared_2308_ = v_isSharedCheck_2318_;
goto v_resetjp_2306_;
}
else
{
lean_inc(v_a_2305_);
lean_dec(v___x_2304_);
v___x_2307_ = lean_box(0);
v_isShared_2308_ = v_isSharedCheck_2318_;
goto v_resetjp_2306_;
}
v_resetjp_2306_:
{
lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
lean_inc_ref_n(v_fileMap_2299_, 2);
v___x_2309_ = l_Lean_FileMap_toPosition(v_fileMap_2299_, v___y_2295_);
lean_dec(v___y_2295_);
v___x_2310_ = l_Lean_FileMap_toPosition(v_fileMap_2299_, v___y_2297_);
lean_dec(v___y_2297_);
v___x_2311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2311_, 0, v___x_2310_);
v___x_2312_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
if (v_suppressElabErrors_2300_ == 0)
{
lean_del_object(v___x_2307_);
lean_dec_ref(v___f_2302_);
v___y_2229_ = v___y_2294_;
v___y_2230_ = v___y_2296_;
v___y_2231_ = v_a_2305_;
v___y_2232_ = v___x_2309_;
v___y_2233_ = v_fileName_2298_;
v___y_2234_ = v___x_2312_;
v___y_2235_ = v___x_2311_;
v___y_2236_ = v___y_2226_;
goto v___jp_2228_;
}
else
{
uint8_t v___x_2313_; 
lean_inc(v_a_2305_);
v___x_2313_ = l_Lean_MessageData_hasTag(v___f_2302_, v_a_2305_);
if (v___x_2313_ == 0)
{
lean_object* v___x_2314_; lean_object* v___x_2316_; 
lean_dec_ref_known(v___x_2311_, 1);
lean_dec_ref(v___x_2309_);
lean_dec(v_a_2305_);
v___x_2314_ = lean_box(0);
if (v_isShared_2308_ == 0)
{
lean_ctor_set(v___x_2307_, 0, v___x_2314_);
v___x_2316_ = v___x_2307_;
goto v_reusejp_2315_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v___x_2314_);
v___x_2316_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2315_;
}
v_reusejp_2315_:
{
return v___x_2316_;
}
}
else
{
lean_del_object(v___x_2307_);
v___y_2229_ = v___y_2294_;
v___y_2230_ = v___y_2296_;
v___y_2231_ = v_a_2305_;
v___y_2232_ = v___x_2309_;
v___y_2233_ = v_fileName_2298_;
v___y_2234_ = v___x_2312_;
v___y_2235_ = v___x_2311_;
v___y_2236_ = v___y_2226_;
goto v___jp_2228_;
}
}
}
}
v___jp_2319_:
{
lean_object* v___x_2324_; 
v___x_2324_ = l_Lean_Syntax_getTailPos_x3f(v___y_2322_, v___y_2321_);
lean_dec(v___y_2322_);
if (!lean_is_scalar(v___x_2324_))
{
lean_object* v_val_2325_; 
v_val_2325_ = lean_ctor_get(v___x_2324_, 0);
lean_inc(v_val_2325_);
lean_dec_ref_known(v___x_2324_, 1);
v___y_2294_ = v___y_2320_;
v___y_2295_ = v___y_2323_;
v___y_2296_ = v___y_2321_;
v___y_2297_ = v_val_2325_;
goto v___jp_2293_;
}
else
{
lean_inc(v___y_2323_);
v___y_2294_ = v___y_2320_;
v___y_2295_ = v___y_2323_;
v___y_2296_ = v___y_2321_;
v___y_2297_ = v___y_2323_;
goto v___jp_2293_;
}
}
v___jp_2326_:
{
lean_object* v___x_2329_; 
v___x_2329_ = l_Lean_Elab_Command_getRef___redArg(v___y_2225_);
if (lean_ptr_tag(v___x_2329_) == 0)
{
lean_object* v_a_2330_; lean_object* v_ref_2331_; lean_object* v___x_2332_; 
v_a_2330_ = lean_ctor_get(v___x_2329_, 0);
lean_inc(v_a_2330_);
lean_dec_ref_known(v___x_2329_, 1);
v_ref_2331_ = l_Lean_replaceRef(v_ref_2221_, v_a_2330_);
lean_dec(v_a_2330_);
v___x_2332_ = l_Lean_Syntax_getPos_x3f(v_ref_2331_, v___y_2327_);
if (!lean_is_scalar(v___x_2332_))
{
lean_object* v_val_2334_; 
v_val_2334_ = lean_ctor_get(v___x_2332_, 0);
lean_inc(v_val_2334_);
lean_dec_ref_known(v___x_2332_, 1);
v___y_2320_ = v___y_2328_;
v___y_2321_ = v___y_2327_;
v___y_2322_ = v_ref_2331_;
v___y_2323_ = v_val_2334_;
goto v___jp_2319_;
}
else
{
lean_object* v___x_2333_; 
v___x_2333_ = lean_unsigned_to_nat(0u);
v___y_2320_ = v___y_2328_;
v___y_2321_ = v___y_2327_;
v___y_2322_ = v_ref_2331_;
v___y_2323_ = v___x_2333_;
goto v___jp_2319_;
}
}
else
{
lean_object* v_a_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2342_; 
lean_dec_ref(v_msgData_2222_);
v_a_2335_ = lean_ctor_get(v___x_2329_, 0);
v_isSharedCheck_2342_ = !lean_is_exclusive(v___x_2329_);
if (v_isSharedCheck_2342_ == 0)
{
v___x_2337_ = v___x_2329_;
v_isShared_2338_ = v_isSharedCheck_2342_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_a_2335_);
lean_dec(v___x_2329_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2342_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
lean_object* v___x_2340_; 
if (v_isShared_2338_ == 0)
{
v___x_2340_ = v___x_2337_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2341_; 
v_reuseFailAlloc_2341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2341_, 0, v_a_2335_);
v___x_2340_ = v_reuseFailAlloc_2341_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
return v___x_2340_;
}
}
}
}
v___jp_2344_:
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v_scopes_2348_; lean_object* v___x_2349_; lean_object* v_opts_2350_; uint8_t v___x_2351_; uint8_t v___x_2352_; 
v___x_2346_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2347_ = lean_st_ref_get(v___y_2226_);
v_scopes_2348_ = lean_ctor_get(v___x_2347_, 2);
lean_inc(v_scopes_2348_);
lean_dec(v___x_2347_);
v___x_2349_ = l_List_head_x21___redArg(v___x_2346_, v_scopes_2348_);
lean_dec(v_scopes_2348_);
v_opts_2350_ = lean_ctor_get(v___x_2349_, 1);
lean_inc_ref(v_opts_2350_);
lean_dec(v___x_2349_);
v___x_2351_ = 1;
v___x_2352_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2223_, v___x_2351_);
if (v___x_2352_ == 0)
{
lean_dec_ref(v_opts_2350_);
v___y_2327_ = v___y_2345_;
v___y_2328_ = v_severity_2223_;
goto v___jp_2326_;
}
else
{
lean_object* v___x_2353_; uint8_t v___x_2354_; 
v___x_2353_ = l_Lean_warningAsError;
v___x_2354_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_2350_, v___x_2353_);
lean_dec_ref(v_opts_2350_);
if (v___x_2354_ == 0)
{
v___y_2327_ = v___y_2345_;
v___y_2328_ = v_severity_2223_;
goto v___jp_2326_;
}
else
{
v___y_2327_ = v___y_2345_;
v___y_2328_ = v___x_2343_;
goto v___jp_2326_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___boxed(lean_object* v_ref_2359_, lean_object* v_msgData_2360_, lean_object* v_severity_2361_, lean_object* v_isSilent_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
uint8_t v_severity_boxed_2366_; uint8_t v_isSilent_boxed_2367_; lean_object* v_res_2368_; 
v_severity_boxed_2366_ = lean_unbox(v_severity_2361_);
v_isSilent_boxed_2367_ = lean_unbox(v_isSilent_2362_);
v_res_2368_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v_ref_2359_, v_msgData_2360_, v_severity_boxed_2366_, v_isSilent_boxed_2367_, v___y_2363_, v___y_2364_);
lean_dec(v___y_2364_);
lean_dec_ref(v___y_2363_);
lean_dec(v_ref_2359_);
return v_res_2368_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(lean_object* v_ref_2369_, lean_object* v_msgData_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
uint8_t v___x_2374_; uint8_t v___x_2375_; lean_object* v___x_2376_; 
v___x_2374_ = 2;
v___x_2375_ = 0;
v___x_2376_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v_ref_2369_, v_msgData_2370_, v___x_2374_, v___x_2375_, v___y_2371_, v___y_2372_);
return v___x_2376_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2___boxed(lean_object* v_ref_2377_, lean_object* v_msgData_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_){
_start:
{
lean_object* v_res_2382_; 
v_res_2382_ = l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(v_ref_2377_, v_msgData_2378_, v___y_2379_, v___y_2380_);
lean_dec(v___y_2380_);
lean_dec_ref(v___y_2379_);
lean_dec(v_ref_2377_);
return v_res_2382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(lean_object* v___x_2383_, lean_object* v___x_2384_, lean_object* v___x_2385_, lean_object* v_a_2386_, lean_object* v_b_2387_){
_start:
{
lean_object* v_it_2389_; lean_object* v_startInclusive_2390_; lean_object* v_endExclusive_2391_; 
if (!lean_is_scalar(v_a_2386_))
{
lean_object* v_currPos_2396_; lean_object* v_searcher_2397_; lean_object* v___x_2399_; uint8_t v_isShared_2400_; uint8_t v_isSharedCheck_2426_; 
v_currPos_2396_ = lean_ctor_get(v_a_2386_, 0);
v_searcher_2397_ = lean_ctor_get(v_a_2386_, 1);
v_isSharedCheck_2426_ = !lean_is_exclusive(v_a_2386_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2399_ = v_a_2386_;
v_isShared_2400_ = v_isSharedCheck_2426_;
goto v_resetjp_2398_;
}
else
{
lean_inc(v_searcher_2397_);
lean_inc(v_currPos_2396_);
lean_dec(v_a_2386_);
v___x_2399_ = lean_box(0);
v_isShared_2400_ = v_isSharedCheck_2426_;
goto v_resetjp_2398_;
}
v_resetjp_2398_:
{
lean_object* v_str_2401_; lean_object* v_startInclusive_2402_; lean_object* v_endExclusive_2403_; lean_object* v___x_2404_; uint8_t v_decide_2405_; 
v_str_2401_ = lean_ctor_get(v___x_2384_, 0);
v_startInclusive_2402_ = lean_ctor_get(v___x_2384_, 1);
v_endExclusive_2403_ = lean_ctor_get(v___x_2384_, 2);
v___x_2404_ = lean_nat_sub(v_endExclusive_2403_, v_startInclusive_2402_);
v_decide_2405_ = lean_nat_dec_eq(v_searcher_2397_, v___x_2404_);
lean_dec(v___x_2404_);
if (v_decide_2405_ == 0)
{
uint32_t v___x_2406_; lean_object* v___x_2407_; uint32_t v___x_2408_; uint8_t v___x_2409_; 
v___x_2406_ = 10;
v___x_2407_ = lean_nat_add(v_startInclusive_2402_, v_searcher_2397_);
v___x_2408_ = lean_string_utf8_get_fast(v_str_2401_, v___x_2407_);
v___x_2409_ = lean_uint32_dec_eq(v___x_2408_, v___x_2406_);
if (v___x_2409_ == 0)
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2413_; 
lean_dec(v_searcher_2397_);
v___x_2410_ = lean_string_utf8_next_fast(v_str_2401_, v___x_2407_);
lean_dec(v___x_2407_);
v___x_2411_ = lean_nat_sub(v___x_2410_, v_startInclusive_2402_);
if (v_isShared_2400_ == 0)
{
lean_ctor_set(v___x_2399_, 1, v___x_2411_);
v___x_2413_ = v___x_2399_;
goto v_reusejp_2412_;
}
else
{
lean_object* v_reuseFailAlloc_2415_; 
v_reuseFailAlloc_2415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2415_, 0, v_currPos_2396_);
lean_ctor_set(v_reuseFailAlloc_2415_, 1, v___x_2411_);
v___x_2413_ = v_reuseFailAlloc_2415_;
goto v_reusejp_2412_;
}
v_reusejp_2412_:
{
v_a_2386_ = v___x_2413_;
goto _start;
}
}
else
{
lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v_slice_2419_; lean_object* v_nextIt_2421_; 
v___x_2416_ = lean_string_utf8_next_fast(v_str_2401_, v___x_2407_);
v___x_2417_ = lean_nat_sub(v___x_2416_, v___x_2407_);
lean_dec(v___x_2407_);
v___x_2418_ = lean_nat_add(v_searcher_2397_, v___x_2417_);
lean_dec(v___x_2417_);
v_slice_2419_ = l_String_Slice_subslice_x21(v___x_2384_, v_currPos_2396_, v_searcher_2397_);
lean_inc(v___x_2418_);
if (v_isShared_2400_ == 0)
{
lean_ctor_set(v___x_2399_, 1, v___x_2418_);
lean_ctor_set(v___x_2399_, 0, v___x_2418_);
v_nextIt_2421_ = v___x_2399_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2424_; 
v_reuseFailAlloc_2424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2424_, 0, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2424_, 1, v___x_2418_);
v_nextIt_2421_ = v_reuseFailAlloc_2424_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
lean_object* v_startInclusive_2422_; lean_object* v_endExclusive_2423_; 
v_startInclusive_2422_ = lean_ctor_get(v_slice_2419_, 0);
lean_inc(v_startInclusive_2422_);
v_endExclusive_2423_ = lean_ctor_get(v_slice_2419_, 1);
lean_inc(v_endExclusive_2423_);
lean_dec_ref(v_slice_2419_);
v_it_2389_ = v_nextIt_2421_;
v_startInclusive_2390_ = v_startInclusive_2422_;
v_endExclusive_2391_ = v_endExclusive_2423_;
goto v___jp_2388_;
}
}
}
else
{
lean_object* v___x_2425_; 
lean_del_object(v___x_2399_);
lean_dec(v_searcher_2397_);
v___x_2425_ = lean_box(1);
lean_inc(v___x_2385_);
v_it_2389_ = v___x_2425_;
v_startInclusive_2390_ = v_currPos_2396_;
v_endExclusive_2391_ = v___x_2385_;
goto v___jp_2388_;
}
}
}
else
{
lean_dec(v___x_2385_);
lean_dec_ref(v___x_2383_);
return v_b_2387_;
}
v___jp_2388_:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; 
lean_inc_ref(v___x_2383_);
v___x_2392_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2392_, 0, v___x_2383_);
lean_ctor_set(v___x_2392_, 1, v_startInclusive_2390_);
lean_ctor_set(v___x_2392_, 2, v_endExclusive_2391_);
v___x_2393_ = l_String_Slice_toString(v___x_2392_);
lean_dec_ref_known(v___x_2392_, 3);
v___x_2394_ = lean_array_push(v_b_2387_, v___x_2393_);
v_a_2386_ = v_it_2389_;
v_b_2387_ = v___x_2394_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg___boxed(lean_object* v___x_2427_, lean_object* v___x_2428_, lean_object* v___x_2429_, lean_object* v_a_2430_, lean_object* v_b_2431_){
_start:
{
lean_object* v_res_2432_; 
v_res_2432_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2427_, v___x_2428_, v___x_2429_, v_a_2430_, v_b_2431_);
lean_dec_ref(v___x_2428_);
return v_res_2432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(lean_object* v___x_2433_, lean_object* v___x_2434_, lean_object* v___x_2435_, lean_object* v_a_2436_, lean_object* v_b_2437_){
_start:
{
lean_object* v_it_2439_; lean_object* v_startInclusive_2440_; lean_object* v_endExclusive_2441_; 
if (!lean_is_scalar(v_a_2436_))
{
lean_object* v_currPos_2446_; lean_object* v_searcher_2447_; lean_object* v___x_2449_; uint8_t v_isShared_2450_; uint8_t v_isSharedCheck_2476_; 
v_currPos_2446_ = lean_ctor_get(v_a_2436_, 0);
v_searcher_2447_ = lean_ctor_get(v_a_2436_, 1);
v_isSharedCheck_2476_ = !lean_is_exclusive(v_a_2436_);
if (v_isSharedCheck_2476_ == 0)
{
v___x_2449_ = v_a_2436_;
v_isShared_2450_ = v_isSharedCheck_2476_;
goto v_resetjp_2448_;
}
else
{
lean_inc(v_searcher_2447_);
lean_inc(v_currPos_2446_);
lean_dec(v_a_2436_);
v___x_2449_ = lean_box(0);
v_isShared_2450_ = v_isSharedCheck_2476_;
goto v_resetjp_2448_;
}
v_resetjp_2448_:
{
lean_object* v_str_2451_; lean_object* v_startInclusive_2452_; lean_object* v_endExclusive_2453_; lean_object* v___x_2454_; uint8_t v_decide_2455_; 
v_str_2451_ = lean_ctor_get(v___x_2434_, 0);
v_startInclusive_2452_ = lean_ctor_get(v___x_2434_, 1);
v_endExclusive_2453_ = lean_ctor_get(v___x_2434_, 2);
v___x_2454_ = lean_nat_sub(v_endExclusive_2453_, v_startInclusive_2452_);
v_decide_2455_ = lean_nat_dec_eq(v_searcher_2447_, v___x_2454_);
lean_dec(v___x_2454_);
if (v_decide_2455_ == 0)
{
lean_object* v___x_2456_; uint32_t v___x_2457_; uint32_t v___x_2458_; uint8_t v___x_2459_; 
v___x_2456_ = lean_nat_add(v_startInclusive_2452_, v_searcher_2447_);
v___x_2457_ = lean_string_utf8_get_fast(v_str_2451_, v___x_2456_);
v___x_2458_ = 10;
v___x_2459_ = lean_uint32_dec_eq(v___x_2457_, v___x_2458_);
if (v___x_2459_ == 0)
{
lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2463_; 
lean_dec(v_searcher_2447_);
v___x_2460_ = lean_string_utf8_next_fast(v_str_2451_, v___x_2456_);
lean_dec(v___x_2456_);
v___x_2461_ = lean_nat_sub(v___x_2460_, v_startInclusive_2452_);
if (v_isShared_2450_ == 0)
{
lean_ctor_set(v___x_2449_, 1, v___x_2461_);
v___x_2463_ = v___x_2449_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v_currPos_2446_);
lean_ctor_set(v_reuseFailAlloc_2465_, 1, v___x_2461_);
v___x_2463_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
lean_object* v___x_2464_; 
v___x_2464_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2433_, v___x_2434_, v___x_2435_, v___x_2463_, v_b_2437_);
return v___x_2464_;
}
}
else
{
lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v_slice_2469_; lean_object* v_nextIt_2471_; 
v___x_2466_ = lean_string_utf8_next_fast(v_str_2451_, v___x_2456_);
v___x_2467_ = lean_nat_sub(v___x_2466_, v___x_2456_);
lean_dec(v___x_2456_);
v___x_2468_ = lean_nat_add(v_searcher_2447_, v___x_2467_);
lean_dec(v___x_2467_);
v_slice_2469_ = l_String_Slice_subslice_x21(v___x_2434_, v_currPos_2446_, v_searcher_2447_);
lean_inc(v___x_2468_);
if (v_isShared_2450_ == 0)
{
lean_ctor_set(v___x_2449_, 1, v___x_2468_);
lean_ctor_set(v___x_2449_, 0, v___x_2468_);
v_nextIt_2471_ = v___x_2449_;
goto v_reusejp_2470_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v___x_2468_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v___x_2468_);
v_nextIt_2471_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2470_;
}
v_reusejp_2470_:
{
lean_object* v_startInclusive_2472_; lean_object* v_endExclusive_2473_; 
v_startInclusive_2472_ = lean_ctor_get(v_slice_2469_, 0);
lean_inc(v_startInclusive_2472_);
v_endExclusive_2473_ = lean_ctor_get(v_slice_2469_, 1);
lean_inc(v_endExclusive_2473_);
lean_dec_ref(v_slice_2469_);
v_it_2439_ = v_nextIt_2471_;
v_startInclusive_2440_ = v_startInclusive_2472_;
v_endExclusive_2441_ = v_endExclusive_2473_;
goto v___jp_2438_;
}
}
}
else
{
lean_object* v___x_2475_; 
lean_del_object(v___x_2449_);
lean_dec(v_searcher_2447_);
v___x_2475_ = lean_box(1);
lean_inc(v___x_2435_);
v_it_2439_ = v___x_2475_;
v_startInclusive_2440_ = v_currPos_2446_;
v_endExclusive_2441_ = v___x_2435_;
goto v___jp_2438_;
}
}
}
else
{
lean_dec(v___x_2435_);
lean_dec_ref(v___x_2433_);
return v_b_2437_;
}
v___jp_2438_:
{
lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; 
lean_inc_ref(v___x_2433_);
v___x_2442_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2442_, 0, v___x_2433_);
lean_ctor_set(v___x_2442_, 1, v_startInclusive_2440_);
lean_ctor_set(v___x_2442_, 2, v_endExclusive_2441_);
v___x_2443_ = l_String_Slice_toString(v___x_2442_);
lean_dec_ref_known(v___x_2442_, 3);
v___x_2444_ = lean_array_push(v_b_2437_, v___x_2443_);
v___x_2445_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2433_, v___x_2434_, v___x_2435_, v_it_2439_, v___x_2444_);
return v___x_2445_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg___boxed(lean_object* v___x_2477_, lean_object* v___x_2478_, lean_object* v___x_2479_, lean_object* v_a_2480_, lean_object* v_b_2481_){
_start:
{
lean_object* v_res_2482_; 
v_res_2482_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___x_2477_, v___x_2478_, v___x_2479_, v_a_2480_, v_b_2481_);
lean_dec_ref(v___x_2478_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(lean_object* v_t_2483_, lean_object* v___y_2484_){
_start:
{
lean_object* v___x_2486_; lean_object* v_infoState_2487_; uint8_t v_enabled_2488_; 
v___x_2486_ = lean_st_ref_get(v___y_2484_);
v_infoState_2487_ = lean_ctor_get(v___x_2486_, 8);
lean_inc_ref(v_infoState_2487_);
lean_dec(v___x_2486_);
v_enabled_2488_ = lean_ctor_get_uint8(v_infoState_2487_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2487_);
if (v_enabled_2488_ == 0)
{
lean_object* v___x_2489_; lean_object* v___x_2490_; 
lean_dec_ref(v_t_2483_);
v___x_2489_ = lean_box(0);
v___x_2490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2490_, 0, v___x_2489_);
return v___x_2490_;
}
else
{
lean_object* v___x_2491_; lean_object* v_infoState_2492_; lean_object* v_env_2493_; lean_object* v_messages_2494_; lean_object* v_scopes_2495_; lean_object* v_usedQuotCtxts_2496_; lean_object* v_nextMacroScope_2497_; lean_object* v_maxRecDepth_2498_; lean_object* v_ngen_2499_; lean_object* v_auxDeclNGen_2500_; lean_object* v_traceState_2501_; lean_object* v_snapshotTasks_2502_; lean_object* v_prevLinterStates_2503_; lean_object* v_codeQualityEntryTasks_2504_; lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2526_; 
v___x_2491_ = lean_st_ref_take(v___y_2484_);
v_infoState_2492_ = lean_ctor_get(v___x_2491_, 8);
v_env_2493_ = lean_ctor_get(v___x_2491_, 0);
v_messages_2494_ = lean_ctor_get(v___x_2491_, 1);
v_scopes_2495_ = lean_ctor_get(v___x_2491_, 2);
v_usedQuotCtxts_2496_ = lean_ctor_get(v___x_2491_, 3);
v_nextMacroScope_2497_ = lean_ctor_get(v___x_2491_, 4);
v_maxRecDepth_2498_ = lean_ctor_get(v___x_2491_, 5);
v_ngen_2499_ = lean_ctor_get(v___x_2491_, 6);
v_auxDeclNGen_2500_ = lean_ctor_get(v___x_2491_, 7);
v_traceState_2501_ = lean_ctor_get(v___x_2491_, 9);
v_snapshotTasks_2502_ = lean_ctor_get(v___x_2491_, 10);
v_prevLinterStates_2503_ = lean_ctor_get(v___x_2491_, 11);
v_codeQualityEntryTasks_2504_ = lean_ctor_get(v___x_2491_, 12);
v_isSharedCheck_2526_ = !lean_is_exclusive(v___x_2491_);
if (v_isSharedCheck_2526_ == 0)
{
v___x_2506_ = v___x_2491_;
v_isShared_2507_ = v_isSharedCheck_2526_;
goto v_resetjp_2505_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2504_);
lean_inc(v_prevLinterStates_2503_);
lean_inc(v_snapshotTasks_2502_);
lean_inc(v_traceState_2501_);
lean_inc(v_infoState_2492_);
lean_inc(v_auxDeclNGen_2500_);
lean_inc(v_ngen_2499_);
lean_inc(v_maxRecDepth_2498_);
lean_inc(v_nextMacroScope_2497_);
lean_inc(v_usedQuotCtxts_2496_);
lean_inc(v_scopes_2495_);
lean_inc(v_messages_2494_);
lean_inc(v_env_2493_);
lean_dec(v___x_2491_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2526_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
uint8_t v_enabled_2508_; lean_object* v_assignment_2509_; lean_object* v_lazyAssignment_2510_; lean_object* v_trees_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2525_; 
v_enabled_2508_ = lean_ctor_get_uint8(v_infoState_2492_, sizeof(void*)*3);
v_assignment_2509_ = lean_ctor_get(v_infoState_2492_, 0);
v_lazyAssignment_2510_ = lean_ctor_get(v_infoState_2492_, 1);
v_trees_2511_ = lean_ctor_get(v_infoState_2492_, 2);
v_isSharedCheck_2525_ = !lean_is_exclusive(v_infoState_2492_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2513_ = v_infoState_2492_;
v_isShared_2514_ = v_isSharedCheck_2525_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_trees_2511_);
lean_inc(v_lazyAssignment_2510_);
lean_inc(v_assignment_2509_);
lean_dec(v_infoState_2492_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2525_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2518_; 
v___x_2515_ = lean_box(0);
v___x_2516_ = l_Lean_PersistentArray_push___redArg(v_trees_2511_, v_t_2483_);
if (v_isShared_2514_ == 0)
{
lean_ctor_set(v___x_2513_, 2, v___x_2516_);
v___x_2518_ = v___x_2513_;
goto v_reusejp_2517_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v_assignment_2509_);
lean_ctor_set(v_reuseFailAlloc_2524_, 1, v_lazyAssignment_2510_);
lean_ctor_set(v_reuseFailAlloc_2524_, 2, v___x_2516_);
lean_ctor_set_uint8(v_reuseFailAlloc_2524_, sizeof(void*)*3, v_enabled_2508_);
v___x_2518_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2517_;
}
v_reusejp_2517_:
{
lean_object* v___x_2520_; 
if (v_isShared_2507_ == 0)
{
lean_ctor_set(v___x_2506_, 8, v___x_2518_);
v___x_2520_ = v___x_2506_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v_env_2493_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v_messages_2494_);
lean_ctor_set(v_reuseFailAlloc_2523_, 2, v_scopes_2495_);
lean_ctor_set(v_reuseFailAlloc_2523_, 3, v_usedQuotCtxts_2496_);
lean_ctor_set(v_reuseFailAlloc_2523_, 4, v_nextMacroScope_2497_);
lean_ctor_set(v_reuseFailAlloc_2523_, 5, v_maxRecDepth_2498_);
lean_ctor_set(v_reuseFailAlloc_2523_, 6, v_ngen_2499_);
lean_ctor_set(v_reuseFailAlloc_2523_, 7, v_auxDeclNGen_2500_);
lean_ctor_set(v_reuseFailAlloc_2523_, 8, v___x_2518_);
lean_ctor_set(v_reuseFailAlloc_2523_, 9, v_traceState_2501_);
lean_ctor_set(v_reuseFailAlloc_2523_, 10, v_snapshotTasks_2502_);
lean_ctor_set(v_reuseFailAlloc_2523_, 11, v_prevLinterStates_2503_);
lean_ctor_set(v_reuseFailAlloc_2523_, 12, v_codeQualityEntryTasks_2504_);
v___x_2520_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2521_ = lean_st_ref_put(v___y_2484_, v___x_2520_);
v___x_2522_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2515_);
return v___x_2522_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg___boxed(lean_object* v_t_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_){
_start:
{
lean_object* v_res_2530_; 
v_res_2530_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v_t_2527_, v___y_2528_);
lean_dec(v___y_2528_);
return v_res_2530_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2531_ = lean_unsigned_to_nat(32u);
v___x_2532_ = lean_mk_empty_array_with_capacity(v___x_2531_);
v___x_2533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2532_);
return v___x_2533_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1(void){
_start:
{
size_t v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; 
v___x_2534_ = ((size_t)5ULL);
v___x_2535_ = lean_unsigned_to_nat(0u);
v___x_2536_ = lean_unsigned_to_nat(32u);
v___x_2537_ = lean_mk_empty_array_with_capacity(v___x_2536_);
v___x_2538_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0);
v___x_2539_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2539_, 0, v___x_2538_);
lean_ctor_set(v___x_2539_, 1, v___x_2537_);
lean_ctor_set(v___x_2539_, 2, v___x_2535_);
lean_ctor_set(v___x_2539_, 3, v___x_2535_);
lean_ctor_set_usize(v___x_2539_, 4, v___x_2534_);
return v___x_2539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(lean_object* v_t_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_){
_start:
{
lean_object* v___x_2544_; lean_object* v_infoState_2545_; uint8_t v_enabled_2546_; 
v___x_2544_ = lean_st_ref_get(v___y_2542_);
v_infoState_2545_ = lean_ctor_get(v___x_2544_, 8);
lean_inc_ref(v_infoState_2545_);
lean_dec(v___x_2544_);
v_enabled_2546_ = lean_ctor_get_uint8(v_infoState_2545_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2545_);
if (v_enabled_2546_ == 0)
{
lean_object* v___x_2547_; lean_object* v___x_2548_; 
lean_dec_ref(v_t_2540_);
v___x_2547_ = lean_box(0);
v___x_2548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2547_);
return v___x_2548_;
}
else
{
lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2549_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1);
v___x_2550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2550_, 0, v_t_2540_);
lean_ctor_set(v___x_2550_, 1, v___x_2549_);
v___x_2551_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v___x_2550_, v___y_2542_);
return v___x_2551_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___boxed(lean_object* v_t_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
lean_object* v_res_2556_; 
v_res_2556_ = l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(v_t_2552_, v___y_2553_, v___y_2554_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
return v_res_2556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(lean_object* v___x_2557_, lean_object* v_edited_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_){
_start:
{
lean_object* v_fst_2561_; lean_object* v_snd_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2586_; 
v_fst_2561_ = lean_ctor_get(v_a_2560_, 0);
v_snd_2562_ = lean_ctor_get(v_a_2560_, 1);
v_isSharedCheck_2586_ = !lean_is_exclusive(v_a_2560_);
if (v_isSharedCheck_2586_ == 0)
{
v___x_2564_ = v_a_2560_;
v_isShared_2565_ = v_isSharedCheck_2586_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_snd_2562_);
lean_inc(v_fst_2561_);
lean_dec(v_a_2560_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2586_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
uint8_t v___x_2566_; 
v___x_2566_ = lean_nat_dec_lt(v_snd_2562_, v___x_2557_);
if (v___x_2566_ == 0)
{
lean_object* v___x_2568_; 
if (v_isShared_2565_ == 0)
{
v___x_2568_ = v___x_2564_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v_fst_2561_);
lean_ctor_set(v_reuseFailAlloc_2569_, 1, v_snd_2562_);
v___x_2568_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
return v___x_2568_;
}
}
else
{
lean_object* v___x_2570_; lean_object* v___x_2571_; uint8_t v___x_2572_; 
v___x_2570_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_2571_ = lean_array_get_borrowed(v___x_2570_, v_edited_2558_, v_snd_2562_);
v___x_2572_ = lean_string_dec_eq(v___x_2571_, v_a_2559_);
if (v___x_2572_ == 0)
{
uint8_t v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2576_; 
v___x_2573_ = 0;
v___x_2574_ = lean_box(v___x_2573_);
lean_inc(v___x_2571_);
if (v_isShared_2565_ == 0)
{
lean_ctor_set(v___x_2564_, 1, v___x_2571_);
lean_ctor_set(v___x_2564_, 0, v___x_2574_);
v___x_2576_ = v___x_2564_;
goto v_reusejp_2575_;
}
else
{
lean_object* v_reuseFailAlloc_2582_; 
v_reuseFailAlloc_2582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2582_, 0, v___x_2574_);
lean_ctor_set(v_reuseFailAlloc_2582_, 1, v___x_2571_);
v___x_2576_ = v_reuseFailAlloc_2582_;
goto v_reusejp_2575_;
}
v_reusejp_2575_:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; 
v___x_2577_ = lean_array_push(v_fst_2561_, v___x_2576_);
v___x_2578_ = lean_unsigned_to_nat(1u);
v___x_2579_ = lean_nat_add(v_snd_2562_, v___x_2578_);
lean_dec(v_snd_2562_);
v___x_2580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2580_, 0, v___x_2577_);
lean_ctor_set(v___x_2580_, 1, v___x_2579_);
v_a_2560_ = v___x_2580_;
goto _start;
}
}
else
{
lean_object* v___x_2584_; 
if (v_isShared_2565_ == 0)
{
v___x_2584_ = v___x_2564_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v_fst_2561_);
lean_ctor_set(v_reuseFailAlloc_2585_, 1, v_snd_2562_);
v___x_2584_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
return v___x_2584_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg___boxed(lean_object* v___x_2587_, lean_object* v_edited_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_){
_start:
{
lean_object* v_res_2591_; 
v_res_2591_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2587_, v_edited_2588_, v_a_2589_, v_a_2590_);
lean_dec_ref(v_a_2589_);
lean_dec_ref(v_edited_2588_);
lean_dec(v___x_2587_);
return v_res_2591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(lean_object* v___x_2592_, lean_object* v_original_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_){
_start:
{
lean_object* v_fst_2596_; lean_object* v_snd_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2621_; 
v_fst_2596_ = lean_ctor_get(v_a_2595_, 0);
v_snd_2597_ = lean_ctor_get(v_a_2595_, 1);
v_isSharedCheck_2621_ = !lean_is_exclusive(v_a_2595_);
if (v_isSharedCheck_2621_ == 0)
{
v___x_2599_ = v_a_2595_;
v_isShared_2600_ = v_isSharedCheck_2621_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_snd_2597_);
lean_inc(v_fst_2596_);
lean_dec(v_a_2595_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2621_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
uint8_t v___x_2601_; 
v___x_2601_ = lean_nat_dec_lt(v_snd_2597_, v___x_2592_);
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
lean_object* v___x_2605_; lean_object* v___x_2606_; uint8_t v___x_2607_; 
v___x_2605_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_2606_ = lean_array_get_borrowed(v___x_2605_, v_original_2593_, v_snd_2597_);
v___x_2607_ = lean_string_dec_eq(v___x_2606_, v_a_2594_);
if (v___x_2607_ == 0)
{
uint8_t v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2611_; 
v___x_2608_ = 1;
v___x_2609_ = lean_box(v___x_2608_);
lean_inc(v___x_2606_);
if (v_isShared_2600_ == 0)
{
lean_ctor_set(v___x_2599_, 1, v___x_2606_);
lean_ctor_set(v___x_2599_, 0, v___x_2609_);
v___x_2611_ = v___x_2599_;
goto v_reusejp_2610_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v___x_2609_);
lean_ctor_set(v_reuseFailAlloc_2617_, 1, v___x_2606_);
v___x_2611_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2610_;
}
v_reusejp_2610_:
{
lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2612_ = lean_array_push(v_fst_2596_, v___x_2611_);
v___x_2613_ = lean_unsigned_to_nat(1u);
v___x_2614_ = lean_nat_add(v_snd_2597_, v___x_2613_);
lean_dec(v_snd_2597_);
v___x_2615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2612_);
lean_ctor_set(v___x_2615_, 1, v___x_2614_);
v_a_2595_ = v___x_2615_;
goto _start;
}
}
else
{
lean_object* v___x_2619_; 
if (v_isShared_2600_ == 0)
{
v___x_2619_ = v___x_2599_;
goto v_reusejp_2618_;
}
else
{
lean_object* v_reuseFailAlloc_2620_; 
v_reuseFailAlloc_2620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2620_, 0, v_fst_2596_);
lean_ctor_set(v_reuseFailAlloc_2620_, 1, v_snd_2597_);
v___x_2619_ = v_reuseFailAlloc_2620_;
goto v_reusejp_2618_;
}
v_reusejp_2618_:
{
return v___x_2619_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg___boxed(lean_object* v___x_2622_, lean_object* v_original_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_){
_start:
{
lean_object* v_res_2626_; 
v_res_2626_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2622_, v_original_2623_, v_a_2624_, v_a_2625_);
lean_dec_ref(v_a_2624_);
lean_dec_ref(v_original_2623_);
lean_dec(v___x_2622_);
return v_res_2626_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(lean_object* v___x_2627_, lean_object* v_original_2628_, lean_object* v___x_2629_, lean_object* v_edited_2630_, lean_object* v_as_2631_, size_t v_sz_2632_, size_t v_i_2633_, lean_object* v_b_2634_){
_start:
{
uint8_t v___x_2635_; 
v___x_2635_ = lean_usize_dec_lt(v_i_2633_, v_sz_2632_);
if (v___x_2635_ == 0)
{
return v_b_2634_;
}
else
{
lean_object* v_snd_2636_; lean_object* v_fst_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2684_; 
v_snd_2636_ = lean_ctor_get(v_b_2634_, 1);
v_fst_2637_ = lean_ctor_get(v_b_2634_, 0);
v_isSharedCheck_2684_ = !lean_is_exclusive(v_b_2634_);
if (v_isSharedCheck_2684_ == 0)
{
v___x_2639_ = v_b_2634_;
v_isShared_2640_ = v_isSharedCheck_2684_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_snd_2636_);
lean_inc(v_fst_2637_);
lean_dec(v_b_2634_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2684_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v_fst_2641_; lean_object* v_snd_2642_; lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2683_; 
v_fst_2641_ = lean_ctor_get(v_snd_2636_, 0);
v_snd_2642_ = lean_ctor_get(v_snd_2636_, 1);
v_isSharedCheck_2683_ = !lean_is_exclusive(v_snd_2636_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2644_ = v_snd_2636_;
v_isShared_2645_ = v_isSharedCheck_2683_;
goto v_resetjp_2643_;
}
else
{
lean_inc(v_snd_2642_);
lean_inc(v_fst_2641_);
lean_dec(v_snd_2636_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2683_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v_a_2646_; lean_object* v___x_2648_; 
v_a_2646_ = lean_array_uget_borrowed(v_as_2631_, v_i_2633_);
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 1, v_fst_2641_);
lean_ctor_set(v___x_2644_, 0, v_fst_2637_);
v___x_2648_ = v___x_2644_;
goto v_reusejp_2647_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v_fst_2637_);
lean_ctor_set(v_reuseFailAlloc_2682_, 1, v_fst_2641_);
v___x_2648_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2647_;
}
v_reusejp_2647_:
{
lean_object* v___x_2649_; lean_object* v_fst_2650_; lean_object* v_snd_2651_; lean_object* v___x_2653_; uint8_t v_isShared_2654_; uint8_t v_isSharedCheck_2681_; 
v___x_2649_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2627_, v_original_2628_, v_a_2646_, v___x_2648_);
v_fst_2650_ = lean_ctor_get(v___x_2649_, 0);
v_snd_2651_ = lean_ctor_get(v___x_2649_, 1);
v_isSharedCheck_2681_ = !lean_is_exclusive(v___x_2649_);
if (v_isSharedCheck_2681_ == 0)
{
v___x_2653_ = v___x_2649_;
v_isShared_2654_ = v_isSharedCheck_2681_;
goto v_resetjp_2652_;
}
else
{
lean_inc(v_snd_2651_);
lean_inc(v_fst_2650_);
lean_dec(v___x_2649_);
v___x_2653_ = lean_box(0);
v_isShared_2654_ = v_isSharedCheck_2681_;
goto v_resetjp_2652_;
}
v_resetjp_2652_:
{
lean_object* v___x_2656_; 
if (v_isShared_2654_ == 0)
{
lean_ctor_set(v___x_2653_, 1, v_snd_2642_);
v___x_2656_ = v___x_2653_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v_fst_2650_);
lean_ctor_set(v_reuseFailAlloc_2680_, 1, v_snd_2642_);
v___x_2656_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
lean_object* v___x_2657_; lean_object* v_fst_2658_; lean_object* v_snd_2659_; lean_object* v___x_2661_; uint8_t v_isShared_2662_; uint8_t v_isSharedCheck_2679_; 
v___x_2657_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2629_, v_edited_2630_, v_a_2646_, v___x_2656_);
v_fst_2658_ = lean_ctor_get(v___x_2657_, 0);
v_snd_2659_ = lean_ctor_get(v___x_2657_, 1);
v_isSharedCheck_2679_ = !lean_is_exclusive(v___x_2657_);
if (v_isSharedCheck_2679_ == 0)
{
v___x_2661_ = v___x_2657_;
v_isShared_2662_ = v_isSharedCheck_2679_;
goto v_resetjp_2660_;
}
else
{
lean_inc(v_snd_2659_);
lean_inc(v_fst_2658_);
lean_dec(v___x_2657_);
v___x_2661_ = lean_box(0);
v_isShared_2662_ = v_isSharedCheck_2679_;
goto v_resetjp_2660_;
}
v_resetjp_2660_:
{
uint8_t v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2666_; 
v___x_2663_ = 2;
v___x_2664_ = lean_box(v___x_2663_);
lean_inc(v_a_2646_);
if (v_isShared_2662_ == 0)
{
lean_ctor_set(v___x_2661_, 1, v_a_2646_);
lean_ctor_set(v___x_2661_, 0, v___x_2664_);
v___x_2666_ = v___x_2661_;
goto v_reusejp_2665_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v___x_2664_);
lean_ctor_set(v_reuseFailAlloc_2678_, 1, v_a_2646_);
v___x_2666_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2665_;
}
v_reusejp_2665_:
{
lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2672_; 
v___x_2667_ = lean_array_push(v_fst_2658_, v___x_2666_);
v___x_2668_ = lean_unsigned_to_nat(1u);
v___x_2669_ = lean_nat_add(v_snd_2651_, v___x_2668_);
lean_dec(v_snd_2651_);
v___x_2670_ = lean_nat_add(v_snd_2659_, v___x_2668_);
lean_dec(v_snd_2659_);
if (v_isShared_2640_ == 0)
{
lean_ctor_set(v___x_2639_, 1, v___x_2670_);
lean_ctor_set(v___x_2639_, 0, v___x_2669_);
v___x_2672_ = v___x_2639_;
goto v_reusejp_2671_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v___x_2669_);
lean_ctor_set(v_reuseFailAlloc_2677_, 1, v___x_2670_);
v___x_2672_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2671_;
}
v_reusejp_2671_:
{
lean_object* v___x_2673_; size_t v___x_2674_; size_t v___x_2675_; 
v___x_2673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2673_, 0, v___x_2667_);
lean_ctor_set(v___x_2673_, 1, v___x_2672_);
v___x_2674_ = ((size_t)1ULL);
v___x_2675_ = lean_usize_add(v_i_2633_, v___x_2674_);
v_i_2633_ = v___x_2675_;
v_b_2634_ = v___x_2673_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24___boxed(lean_object* v___x_2685_, lean_object* v_original_2686_, lean_object* v___x_2687_, lean_object* v_edited_2688_, lean_object* v_as_2689_, lean_object* v_sz_2690_, lean_object* v_i_2691_, lean_object* v_b_2692_){
_start:
{
size_t v_sz_boxed_2693_; size_t v_i_boxed_2694_; lean_object* v_res_2695_; 
v_sz_boxed_2693_ = lean_unbox_usize(v_sz_2690_);
lean_dec(v_sz_2690_);
v_i_boxed_2694_ = lean_unbox_usize(v_i_2691_);
lean_dec(v_i_2691_);
v_res_2695_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(v___x_2685_, v_original_2686_, v___x_2687_, v_edited_2688_, v_as_2689_, v_sz_boxed_2693_, v_i_boxed_2694_, v_b_2692_);
lean_dec_ref(v_as_2689_);
lean_dec_ref(v_edited_2688_);
lean_dec(v___x_2687_);
lean_dec_ref(v_original_2686_);
lean_dec(v___x_2685_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(lean_object* v___x_2696_, lean_object* v_edited_2697_, lean_object* v___x_2698_, lean_object* v_original_2699_, lean_object* v_as_2700_, size_t v_sz_2701_, size_t v_i_2702_, lean_object* v_b_2703_){
_start:
{
uint8_t v___x_2704_; 
v___x_2704_ = lean_usize_dec_lt(v_i_2702_, v_sz_2701_);
if (v___x_2704_ == 0)
{
return v_b_2703_;
}
else
{
lean_object* v_snd_2705_; lean_object* v_fst_2706_; lean_object* v___x_2708_; uint8_t v_isShared_2709_; uint8_t v_isSharedCheck_2753_; 
v_snd_2705_ = lean_ctor_get(v_b_2703_, 1);
v_fst_2706_ = lean_ctor_get(v_b_2703_, 0);
v_isSharedCheck_2753_ = !lean_is_exclusive(v_b_2703_);
if (v_isSharedCheck_2753_ == 0)
{
v___x_2708_ = v_b_2703_;
v_isShared_2709_ = v_isSharedCheck_2753_;
goto v_resetjp_2707_;
}
else
{
lean_inc(v_snd_2705_);
lean_inc(v_fst_2706_);
lean_dec(v_b_2703_);
v___x_2708_ = lean_box(0);
v_isShared_2709_ = v_isSharedCheck_2753_;
goto v_resetjp_2707_;
}
v_resetjp_2707_:
{
lean_object* v_fst_2710_; lean_object* v_snd_2711_; lean_object* v___x_2713_; uint8_t v_isShared_2714_; uint8_t v_isSharedCheck_2752_; 
v_fst_2710_ = lean_ctor_get(v_snd_2705_, 0);
v_snd_2711_ = lean_ctor_get(v_snd_2705_, 1);
v_isSharedCheck_2752_ = !lean_is_exclusive(v_snd_2705_);
if (v_isSharedCheck_2752_ == 0)
{
v___x_2713_ = v_snd_2705_;
v_isShared_2714_ = v_isSharedCheck_2752_;
goto v_resetjp_2712_;
}
else
{
lean_inc(v_snd_2711_);
lean_inc(v_fst_2710_);
lean_dec(v_snd_2705_);
v___x_2713_ = lean_box(0);
v_isShared_2714_ = v_isSharedCheck_2752_;
goto v_resetjp_2712_;
}
v_resetjp_2712_:
{
lean_object* v_a_2715_; lean_object* v___x_2717_; 
v_a_2715_ = lean_array_uget_borrowed(v_as_2700_, v_i_2702_);
if (v_isShared_2714_ == 0)
{
lean_ctor_set(v___x_2713_, 1, v_fst_2710_);
lean_ctor_set(v___x_2713_, 0, v_fst_2706_);
v___x_2717_ = v___x_2713_;
goto v_reusejp_2716_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v_fst_2706_);
lean_ctor_set(v_reuseFailAlloc_2751_, 1, v_fst_2710_);
v___x_2717_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2716_;
}
v_reusejp_2716_:
{
lean_object* v___x_2718_; lean_object* v_fst_2719_; lean_object* v_snd_2720_; lean_object* v___x_2722_; uint8_t v_isShared_2723_; uint8_t v_isSharedCheck_2750_; 
v___x_2718_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2698_, v_original_2699_, v_a_2715_, v___x_2717_);
v_fst_2719_ = lean_ctor_get(v___x_2718_, 0);
v_snd_2720_ = lean_ctor_get(v___x_2718_, 1);
v_isSharedCheck_2750_ = !lean_is_exclusive(v___x_2718_);
if (v_isSharedCheck_2750_ == 0)
{
v___x_2722_ = v___x_2718_;
v_isShared_2723_ = v_isSharedCheck_2750_;
goto v_resetjp_2721_;
}
else
{
lean_inc(v_snd_2720_);
lean_inc(v_fst_2719_);
lean_dec(v___x_2718_);
v___x_2722_ = lean_box(0);
v_isShared_2723_ = v_isSharedCheck_2750_;
goto v_resetjp_2721_;
}
v_resetjp_2721_:
{
lean_object* v___x_2725_; 
if (v_isShared_2723_ == 0)
{
lean_ctor_set(v___x_2722_, 1, v_snd_2711_);
v___x_2725_ = v___x_2722_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2749_; 
v_reuseFailAlloc_2749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2749_, 0, v_fst_2719_);
lean_ctor_set(v_reuseFailAlloc_2749_, 1, v_snd_2711_);
v___x_2725_ = v_reuseFailAlloc_2749_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
lean_object* v___x_2726_; lean_object* v_fst_2727_; lean_object* v_snd_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2748_; 
v___x_2726_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2696_, v_edited_2697_, v_a_2715_, v___x_2725_);
v_fst_2727_ = lean_ctor_get(v___x_2726_, 0);
v_snd_2728_ = lean_ctor_get(v___x_2726_, 1);
v_isSharedCheck_2748_ = !lean_is_exclusive(v___x_2726_);
if (v_isSharedCheck_2748_ == 0)
{
v___x_2730_ = v___x_2726_;
v_isShared_2731_ = v_isSharedCheck_2748_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_snd_2728_);
lean_inc(v_fst_2727_);
lean_dec(v___x_2726_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2748_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
uint8_t v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2735_; 
v___x_2732_ = 2;
v___x_2733_ = lean_box(v___x_2732_);
lean_inc(v_a_2715_);
if (v_isShared_2731_ == 0)
{
lean_ctor_set(v___x_2730_, 1, v_a_2715_);
lean_ctor_set(v___x_2730_, 0, v___x_2733_);
v___x_2735_ = v___x_2730_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v___x_2733_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v_a_2715_);
v___x_2735_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
lean_object* v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2741_; 
v___x_2736_ = lean_array_push(v_fst_2727_, v___x_2735_);
v___x_2737_ = lean_unsigned_to_nat(1u);
v___x_2738_ = lean_nat_add(v_snd_2720_, v___x_2737_);
lean_dec(v_snd_2720_);
v___x_2739_ = lean_nat_add(v_snd_2728_, v___x_2737_);
lean_dec(v_snd_2728_);
if (v_isShared_2709_ == 0)
{
lean_ctor_set(v___x_2708_, 1, v___x_2739_);
lean_ctor_set(v___x_2708_, 0, v___x_2738_);
v___x_2741_ = v___x_2708_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2746_; 
v_reuseFailAlloc_2746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2746_, 0, v___x_2738_);
lean_ctor_set(v_reuseFailAlloc_2746_, 1, v___x_2739_);
v___x_2741_ = v_reuseFailAlloc_2746_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
lean_object* v___x_2742_; size_t v___x_2743_; size_t v___x_2744_; lean_object* v___x_2745_; 
v___x_2742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2736_);
lean_ctor_set(v___x_2742_, 1, v___x_2741_);
v___x_2743_ = ((size_t)1ULL);
v___x_2744_ = lean_usize_add(v_i_2702_, v___x_2743_);
v___x_2745_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(v___x_2698_, v_original_2699_, v___x_2696_, v_edited_2697_, v_as_2700_, v_sz_2701_, v___x_2744_, v___x_2742_);
return v___x_2745_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13___boxed(lean_object* v___x_2754_, lean_object* v_edited_2755_, lean_object* v___x_2756_, lean_object* v_original_2757_, lean_object* v_as_2758_, lean_object* v_sz_2759_, lean_object* v_i_2760_, lean_object* v_b_2761_){
_start:
{
size_t v_sz_boxed_2762_; size_t v_i_boxed_2763_; lean_object* v_res_2764_; 
v_sz_boxed_2762_ = lean_unbox_usize(v_sz_2759_);
lean_dec(v_sz_2759_);
v_i_boxed_2763_ = lean_unbox_usize(v_i_2760_);
lean_dec(v_i_2760_);
v_res_2764_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(v___x_2754_, v_edited_2755_, v___x_2756_, v_original_2757_, v_as_2758_, v_sz_boxed_2762_, v_i_boxed_2763_, v_b_2761_);
lean_dec_ref(v_as_2758_);
lean_dec_ref(v_original_2757_);
lean_dec(v___x_2756_);
lean_dec_ref(v_edited_2755_);
lean_dec(v___x_2754_);
return v_res_2764_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(lean_object* v___x_2765_, lean_object* v_original_2766_, lean_object* v_a_2767_){
_start:
{
lean_object* v_fst_2768_; lean_object* v_snd_2769_; lean_object* v___x_2771_; uint8_t v_isShared_2772_; uint8_t v_isSharedCheck_2788_; 
v_fst_2768_ = lean_ctor_get(v_a_2767_, 0);
v_snd_2769_ = lean_ctor_get(v_a_2767_, 1);
v_isSharedCheck_2788_ = !lean_is_exclusive(v_a_2767_);
if (v_isSharedCheck_2788_ == 0)
{
v___x_2771_ = v_a_2767_;
v_isShared_2772_ = v_isSharedCheck_2788_;
goto v_resetjp_2770_;
}
else
{
lean_inc(v_snd_2769_);
lean_inc(v_fst_2768_);
lean_dec(v_a_2767_);
v___x_2771_ = lean_box(0);
v_isShared_2772_ = v_isSharedCheck_2788_;
goto v_resetjp_2770_;
}
v_resetjp_2770_:
{
uint8_t v___x_2773_; 
v___x_2773_ = lean_nat_dec_lt(v_snd_2769_, v___x_2765_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2775_; 
if (v_isShared_2772_ == 0)
{
v___x_2775_ = v___x_2771_;
goto v_reusejp_2774_;
}
else
{
lean_object* v_reuseFailAlloc_2776_; 
v_reuseFailAlloc_2776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2776_, 0, v_fst_2768_);
lean_ctor_set(v_reuseFailAlloc_2776_, 1, v_snd_2769_);
v___x_2775_ = v_reuseFailAlloc_2776_;
goto v_reusejp_2774_;
}
v_reusejp_2774_:
{
return v___x_2775_;
}
}
else
{
uint8_t v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2781_; 
v___x_2777_ = 1;
v___x_2778_ = lean_array_fget_borrowed(v_original_2766_, v_snd_2769_);
v___x_2779_ = lean_box(v___x_2777_);
lean_inc(v___x_2778_);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 1, v___x_2778_);
lean_ctor_set(v___x_2771_, 0, v___x_2779_);
v___x_2781_ = v___x_2771_;
goto v_reusejp_2780_;
}
else
{
lean_object* v_reuseFailAlloc_2787_; 
v_reuseFailAlloc_2787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2787_, 0, v___x_2779_);
lean_ctor_set(v_reuseFailAlloc_2787_, 1, v___x_2778_);
v___x_2781_ = v_reuseFailAlloc_2787_;
goto v_reusejp_2780_;
}
v_reusejp_2780_:
{
lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2782_ = lean_array_push(v_fst_2768_, v___x_2781_);
v___x_2783_ = lean_unsigned_to_nat(1u);
v___x_2784_ = lean_nat_add(v_snd_2769_, v___x_2783_);
lean_dec(v_snd_2769_);
v___x_2785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2782_);
lean_ctor_set(v___x_2785_, 1, v___x_2784_);
v_a_2767_ = v___x_2785_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg___boxed(lean_object* v___x_2789_, lean_object* v_original_2790_, lean_object* v_a_2791_){
_start:
{
lean_object* v_res_2792_; 
v_res_2792_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_2789_, v_original_2790_, v_a_2791_);
lean_dec_ref(v_original_2790_);
lean_dec(v___x_2789_);
return v_res_2792_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(size_t v_sz_2793_, size_t v_i_2794_, lean_object* v_bs_2795_){
_start:
{
uint8_t v___x_2796_; 
v___x_2796_ = lean_usize_dec_lt(v_i_2794_, v_sz_2793_);
if (v___x_2796_ == 0)
{
return v_bs_2795_;
}
else
{
lean_object* v_v_2797_; lean_object* v___x_2798_; lean_object* v_bs_x27_2799_; uint8_t v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; size_t v___x_2803_; size_t v___x_2804_; lean_object* v___x_2805_; 
v_v_2797_ = lean_array_uget(v_bs_2795_, v_i_2794_);
v___x_2798_ = lean_unsigned_to_nat(0u);
v_bs_x27_2799_ = lean_array_uset(v_bs_2795_, v_i_2794_, v___x_2798_);
v___x_2800_ = 0;
v___x_2801_ = lean_box(v___x_2800_);
v___x_2802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2802_, 0, v___x_2801_);
lean_ctor_set(v___x_2802_, 1, v_v_2797_);
v___x_2803_ = ((size_t)1ULL);
v___x_2804_ = lean_usize_add(v_i_2794_, v___x_2803_);
v___x_2805_ = lean_array_uset(v_bs_x27_2799_, v_i_2794_, v___x_2802_);
v_i_2794_ = v___x_2804_;
v_bs_2795_ = v___x_2805_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17___boxed(lean_object* v_sz_2807_, lean_object* v_i_2808_, lean_object* v_bs_2809_){
_start:
{
size_t v_sz_boxed_2810_; size_t v_i_boxed_2811_; lean_object* v_res_2812_; 
v_sz_boxed_2810_ = lean_unbox_usize(v_sz_2807_);
lean_dec(v_sz_2807_);
v_i_boxed_2811_ = lean_unbox_usize(v_i_2808_);
lean_dec(v_i_2808_);
v_res_2812_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(v_sz_boxed_2810_, v_i_boxed_2811_, v_bs_2809_);
return v_res_2812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(lean_object* v___x_2813_, lean_object* v_edited_2814_, lean_object* v_a_2815_){
_start:
{
lean_object* v_fst_2816_; lean_object* v_snd_2817_; lean_object* v___x_2819_; uint8_t v_isShared_2820_; uint8_t v_isSharedCheck_2836_; 
v_fst_2816_ = lean_ctor_get(v_a_2815_, 0);
v_snd_2817_ = lean_ctor_get(v_a_2815_, 1);
v_isSharedCheck_2836_ = !lean_is_exclusive(v_a_2815_);
if (v_isSharedCheck_2836_ == 0)
{
v___x_2819_ = v_a_2815_;
v_isShared_2820_ = v_isSharedCheck_2836_;
goto v_resetjp_2818_;
}
else
{
lean_inc(v_snd_2817_);
lean_inc(v_fst_2816_);
lean_dec(v_a_2815_);
v___x_2819_ = lean_box(0);
v_isShared_2820_ = v_isSharedCheck_2836_;
goto v_resetjp_2818_;
}
v_resetjp_2818_:
{
uint8_t v___x_2821_; 
v___x_2821_ = lean_nat_dec_lt(v_snd_2817_, v___x_2813_);
if (v___x_2821_ == 0)
{
lean_object* v___x_2823_; 
if (v_isShared_2820_ == 0)
{
v___x_2823_ = v___x_2819_;
goto v_reusejp_2822_;
}
else
{
lean_object* v_reuseFailAlloc_2824_; 
v_reuseFailAlloc_2824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2824_, 0, v_fst_2816_);
lean_ctor_set(v_reuseFailAlloc_2824_, 1, v_snd_2817_);
v___x_2823_ = v_reuseFailAlloc_2824_;
goto v_reusejp_2822_;
}
v_reusejp_2822_:
{
return v___x_2823_;
}
}
else
{
uint8_t v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2829_; 
v___x_2825_ = 0;
v___x_2826_ = lean_array_fget_borrowed(v_edited_2814_, v_snd_2817_);
v___x_2827_ = lean_box(v___x_2825_);
lean_inc(v___x_2826_);
if (v_isShared_2820_ == 0)
{
lean_ctor_set(v___x_2819_, 1, v___x_2826_);
lean_ctor_set(v___x_2819_, 0, v___x_2827_);
v___x_2829_ = v___x_2819_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2835_; 
v_reuseFailAlloc_2835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2835_, 0, v___x_2827_);
lean_ctor_set(v_reuseFailAlloc_2835_, 1, v___x_2826_);
v___x_2829_ = v_reuseFailAlloc_2835_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___x_2830_ = lean_array_push(v_fst_2816_, v___x_2829_);
v___x_2831_ = lean_unsigned_to_nat(1u);
v___x_2832_ = lean_nat_add(v_snd_2817_, v___x_2831_);
lean_dec(v_snd_2817_);
v___x_2833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2833_, 0, v___x_2830_);
lean_ctor_set(v___x_2833_, 1, v___x_2832_);
v_a_2815_ = v___x_2833_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg___boxed(lean_object* v___x_2837_, lean_object* v_edited_2838_, lean_object* v_a_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_2837_, v_edited_2838_, v_a_2839_);
lean_dec_ref(v_edited_2838_);
lean_dec(v___x_2837_);
return v_res_2840_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(lean_object* v_x_2841_, lean_object* v_x_2842_){
_start:
{
if (!lean_is_scalar(v_x_2842_))
{
lean_object* v_key_2843_; lean_object* v_value_2844_; lean_object* v_tail_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; 
v_key_2843_ = lean_ctor_get(v_x_2842_, 0);
v_value_2844_ = lean_ctor_get(v_x_2842_, 1);
v_tail_2845_ = lean_ctor_get(v_x_2842_, 2);
v___x_2846_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_x_2841_, v_tail_2845_);
lean_inc(v_value_2844_);
lean_inc(v_key_2843_);
v___x_2847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2847_, 0, v_key_2843_);
lean_ctor_set(v___x_2847_, 1, v_value_2844_);
v___x_2848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2848_, 0, v___x_2847_);
lean_ctor_set(v___x_2848_, 1, v___x_2846_);
return v___x_2848_;
}
else
{
lean_inc(v_x_2841_);
return v_x_2841_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17___boxed(lean_object* v_x_2849_, lean_object* v_x_2850_){
_start:
{
lean_object* v_res_2851_; 
v_res_2851_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_x_2849_, v_x_2850_);
lean_dec(v_x_2850_);
lean_dec(v_x_2849_);
return v_res_2851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(lean_object* v_as_2852_, size_t v_i_2853_, size_t v_stop_2854_, lean_object* v_b_2855_){
_start:
{
uint8_t v___x_2856_; 
v___x_2856_ = lean_usize_dec_eq(v_i_2853_, v_stop_2854_);
if (v___x_2856_ == 0)
{
size_t v___x_2857_; size_t v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; 
v___x_2857_ = ((size_t)1ULL);
v___x_2858_ = lean_usize_sub(v_i_2853_, v___x_2857_);
v___x_2859_ = lean_array_uget_borrowed(v_as_2852_, v___x_2858_);
v___x_2860_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_b_2855_, v___x_2859_);
lean_dec(v_b_2855_);
v_i_2853_ = v___x_2858_;
v_b_2855_ = v___x_2860_;
goto _start;
}
else
{
return v_b_2855_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18___boxed(lean_object* v_as_2862_, lean_object* v_i_2863_, lean_object* v_stop_2864_, lean_object* v_b_2865_){
_start:
{
size_t v_i_boxed_2866_; size_t v_stop_boxed_2867_; lean_object* v_res_2868_; 
v_i_boxed_2866_ = lean_unbox_usize(v_i_2863_);
lean_dec(v_i_2863_);
v_stop_boxed_2867_ = lean_unbox_usize(v_stop_2864_);
lean_dec(v_stop_2864_);
v_res_2868_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(v_as_2862_, v_i_boxed_2866_, v_stop_boxed_2867_, v_b_2865_);
lean_dec_ref(v_as_2862_);
return v_res_2868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Diff_0__Lean_Diff_matchPrefix_go___at___00Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14_spec__18(lean_object* v_left_2869_, lean_object* v_right_2870_, lean_object* v_pref_2871_){
_start:
{
lean_object* v_start_2872_; lean_object* v_stop_2873_; lean_object* v_i_2874_; lean_object* v___x_2880_; uint8_t v___x_2881_; 
v_start_2872_ = lean_ctor_get(v_left_2869_, 1);
v_stop_2873_ = lean_ctor_get(v_left_2869_, 2);
v_i_2874_ = lean_array_get_size(v_pref_2871_);
v___x_2880_ = lean_nat_sub(v_stop_2873_, v_start_2872_);
v___x_2881_ = lean_nat_dec_lt(v_i_2874_, v___x_2880_);
lean_dec(v___x_2880_);
if (v___x_2881_ == 0)
{
goto v___jp_2875_;
}
else
{
lean_object* v_start_2882_; lean_object* v_stop_2883_; lean_object* v___x_2884_; uint8_t v___x_2885_; 
v_start_2882_ = lean_ctor_get(v_right_2870_, 1);
v_stop_2883_ = lean_ctor_get(v_right_2870_, 2);
v___x_2884_ = lean_nat_sub(v_stop_2883_, v_start_2882_);
v___x_2885_ = lean_nat_dec_lt(v_i_2874_, v___x_2884_);
lean_dec(v___x_2884_);
if (v___x_2885_ == 0)
{
goto v___jp_2875_;
}
else
{
lean_object* v___x_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; 
v___x_2886_ = l_Subarray_get___redArg(v_left_2869_, v_i_2874_);
v___x_2887_ = l_Subarray_get___redArg(v_right_2870_, v_i_2874_);
v___x_2888_ = lean_string_dec_eq(v___x_2886_, v___x_2887_);
lean_dec(v___x_2887_);
if (v___x_2888_ == 0)
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; 
lean_dec(v___x_2886_);
v___x_2889_ = l_Subarray_drop___redArg(v_left_2869_, v_i_2874_);
v___x_2890_ = l_Subarray_drop___redArg(v_right_2870_, v_i_2874_);
v___x_2891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2891_, 0, v___x_2889_);
lean_ctor_set(v___x_2891_, 1, v___x_2890_);
v___x_2892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2892_, 0, v_pref_2871_);
lean_ctor_set(v___x_2892_, 1, v___x_2891_);
return v___x_2892_;
}
else
{
lean_object* v___x_2893_; 
v___x_2893_ = lean_array_push(v_pref_2871_, v___x_2886_);
v_pref_2871_ = v___x_2893_;
goto _start;
}
}
}
v___jp_2875_:
{
lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; 
v___x_2876_ = l_Subarray_drop___redArg(v_left_2869_, v_i_2874_);
v___x_2877_ = l_Subarray_drop___redArg(v_right_2870_, v_i_2874_);
v___x_2878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2876_);
lean_ctor_set(v___x_2878_, 1, v___x_2877_);
v___x_2879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2879_, 0, v_pref_2871_);
lean_ctor_set(v___x_2879_, 1, v___x_2878_);
return v___x_2879_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14(lean_object* v_left_2897_, lean_object* v_right_2898_){
_start:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; 
v___x_2899_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_2900_ = l___private_Lean_Util_Diff_0__Lean_Diff_matchPrefix_go___at___00Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14_spec__18(v_left_2897_, v_right_2898_, v___x_2899_);
return v___x_2900_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(lean_object* v_a_2901_, lean_object* v_b_2902_, lean_object* v_x_2903_){
_start:
{
if (!lean_is_scalar(v_x_2903_))
{
lean_object* v_key_2904_; lean_object* v_value_2905_; lean_object* v_tail_2906_; lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2918_; 
v_key_2904_ = lean_ctor_get(v_x_2903_, 0);
v_value_2905_ = lean_ctor_get(v_x_2903_, 1);
v_tail_2906_ = lean_ctor_get(v_x_2903_, 2);
v_isSharedCheck_2918_ = !lean_is_exclusive(v_x_2903_);
if (v_isSharedCheck_2918_ == 0)
{
v___x_2908_ = v_x_2903_;
v_isShared_2909_ = v_isSharedCheck_2918_;
goto v_resetjp_2907_;
}
else
{
lean_inc(v_tail_2906_);
lean_inc(v_value_2905_);
lean_inc(v_key_2904_);
lean_dec(v_x_2903_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2918_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
uint8_t v___x_2910_; 
v___x_2910_ = lean_string_dec_eq(v_key_2904_, v_a_2901_);
if (v___x_2910_ == 0)
{
lean_object* v___x_2911_; lean_object* v___x_2913_; 
v___x_2911_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_2901_, v_b_2902_, v_tail_2906_);
if (v_isShared_2909_ == 0)
{
lean_ctor_set(v___x_2908_, 2, v___x_2911_);
v___x_2913_ = v___x_2908_;
goto v_reusejp_2912_;
}
else
{
lean_object* v_reuseFailAlloc_2914_; 
v_reuseFailAlloc_2914_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2914_, 0, v_key_2904_);
lean_ctor_set(v_reuseFailAlloc_2914_, 1, v_value_2905_);
lean_ctor_set(v_reuseFailAlloc_2914_, 2, v___x_2911_);
v___x_2913_ = v_reuseFailAlloc_2914_;
goto v_reusejp_2912_;
}
v_reusejp_2912_:
{
return v___x_2913_;
}
}
else
{
lean_object* v___x_2916_; 
lean_dec(v_value_2905_);
lean_dec(v_key_2904_);
if (v_isShared_2909_ == 0)
{
lean_ctor_set(v___x_2908_, 1, v_b_2902_);
lean_ctor_set(v___x_2908_, 0, v_a_2901_);
v___x_2916_ = v___x_2908_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v_a_2901_);
lean_ctor_set(v_reuseFailAlloc_2917_, 1, v_b_2902_);
lean_ctor_set(v_reuseFailAlloc_2917_, 2, v_tail_2906_);
v___x_2916_ = v_reuseFailAlloc_2917_;
goto v_reusejp_2915_;
}
v_reusejp_2915_:
{
return v___x_2916_;
}
}
}
}
else
{
lean_dec(v_b_2902_);
lean_dec_ref(v_a_2901_);
return v_x_2903_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(lean_object* v_x_2919_, lean_object* v_x_2920_){
_start:
{
if (!lean_is_scalar(v_x_2920_))
{
lean_object* v_key_2921_; lean_object* v_value_2922_; lean_object* v_tail_2923_; lean_object* v___x_2925_; uint8_t v_isShared_2926_; uint8_t v_isSharedCheck_2946_; 
v_key_2921_ = lean_ctor_get(v_x_2920_, 0);
v_value_2922_ = lean_ctor_get(v_x_2920_, 1);
v_tail_2923_ = lean_ctor_get(v_x_2920_, 2);
v_isSharedCheck_2946_ = !lean_is_exclusive(v_x_2920_);
if (v_isSharedCheck_2946_ == 0)
{
v___x_2925_ = v_x_2920_;
v_isShared_2926_ = v_isSharedCheck_2946_;
goto v_resetjp_2924_;
}
else
{
lean_inc(v_tail_2923_);
lean_inc(v_value_2922_);
lean_inc(v_key_2921_);
lean_dec(v_x_2920_);
v___x_2925_ = lean_box(0);
v_isShared_2926_ = v_isSharedCheck_2946_;
goto v_resetjp_2924_;
}
v_resetjp_2924_:
{
lean_object* v___x_2927_; uint64_t v___x_2928_; uint64_t v___x_2929_; uint64_t v___x_2930_; uint64_t v_fold_2931_; uint64_t v___x_2932_; uint64_t v___x_2933_; uint64_t v___x_2934_; size_t v___x_2935_; size_t v___x_2936_; size_t v___x_2937_; size_t v___x_2938_; size_t v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2942_; 
v___x_2927_ = lean_array_get_size(v_x_2919_);
v___x_2928_ = lean_string_hash(v_key_2921_);
v___x_2929_ = 32ULL;
v___x_2930_ = lean_uint64_shift_right(v___x_2928_, v___x_2929_);
v_fold_2931_ = lean_uint64_xor(v___x_2928_, v___x_2930_);
v___x_2932_ = 16ULL;
v___x_2933_ = lean_uint64_shift_right(v_fold_2931_, v___x_2932_);
v___x_2934_ = lean_uint64_xor(v_fold_2931_, v___x_2933_);
v___x_2935_ = lean_uint64_to_usize(v___x_2934_);
v___x_2936_ = lean_usize_of_nat(v___x_2927_);
v___x_2937_ = ((size_t)1ULL);
v___x_2938_ = lean_usize_sub(v___x_2936_, v___x_2937_);
v___x_2939_ = lean_usize_land(v___x_2935_, v___x_2938_);
v___x_2940_ = lean_array_uget_borrowed(v_x_2919_, v___x_2939_);
lean_inc(v___x_2940_);
if (v_isShared_2926_ == 0)
{
lean_ctor_set(v___x_2925_, 2, v___x_2940_);
v___x_2942_ = v___x_2925_;
goto v_reusejp_2941_;
}
else
{
lean_object* v_reuseFailAlloc_2945_; 
v_reuseFailAlloc_2945_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2945_, 0, v_key_2921_);
lean_ctor_set(v_reuseFailAlloc_2945_, 1, v_value_2922_);
lean_ctor_set(v_reuseFailAlloc_2945_, 2, v___x_2940_);
v___x_2942_ = v_reuseFailAlloc_2945_;
goto v_reusejp_2941_;
}
v_reusejp_2941_:
{
lean_object* v___x_2943_; 
v___x_2943_ = lean_array_uset(v_x_2919_, v___x_2939_, v___x_2942_);
v_x_2919_ = v___x_2943_;
v_x_2920_ = v_tail_2923_;
goto _start;
}
}
}
else
{
return v_x_2919_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(lean_object* v_i_2947_, lean_object* v_source_2948_, lean_object* v_target_2949_){
_start:
{
lean_object* v___x_2950_; uint8_t v___x_2951_; 
v___x_2950_ = lean_array_get_size(v_source_2948_);
v___x_2951_ = lean_nat_dec_lt(v_i_2947_, v___x_2950_);
if (v___x_2951_ == 0)
{
lean_dec_ref(v_source_2948_);
lean_dec(v_i_2947_);
return v_target_2949_;
}
else
{
lean_object* v_xs_2952_; lean_object* v_es_2953_; lean_object* v___x_2954_; lean_object* v_source_2955_; lean_object* v_target_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; 
v_xs_2952_ = lean_ensure_exclusive_array(v_source_2948_);
v_es_2953_ = lean_array_fget_borrowed(v_xs_2952_, v_i_2947_);
v___x_2954_ = lean_box(0);
v_source_2955_ = lean_array_fset_exclusive_no_dec(v_xs_2952_, v_i_2947_, v___x_2954_);
v_target_2956_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(v_target_2949_, v_es_2953_);
v___x_2957_ = lean_unsigned_to_nat(1u);
v___x_2958_ = lean_nat_add(v_i_2947_, v___x_2957_);
lean_dec(v_i_2947_);
v_i_2947_ = v___x_2958_;
v_source_2948_ = v_source_2955_;
v_target_2949_ = v_target_2956_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(lean_object* v_data_2960_){
_start:
{
lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v_nbuckets_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; 
v___x_2961_ = lean_array_get_size(v_data_2960_);
v___x_2962_ = lean_unsigned_to_nat(2u);
v_nbuckets_2963_ = lean_nat_mul(v___x_2961_, v___x_2962_);
v___x_2964_ = lean_unsigned_to_nat(0u);
v___x_2965_ = lean_box(0);
v___x_2966_ = lean_mk_array(v_nbuckets_2963_, v___x_2965_);
v___x_2967_ = lean_array_propagate_mark(v_data_2960_, v___x_2966_);
v___x_2968_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(v___x_2964_, v_data_2960_, v___x_2967_);
return v___x_2968_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(lean_object* v_a_2969_, lean_object* v_x_2970_){
_start:
{
if (!lean_is_scalar(v_x_2970_))
{
lean_object* v_key_2972_; lean_object* v_tail_2973_; uint8_t v___x_2974_; 
v_key_2972_ = lean_ctor_get(v_x_2970_, 0);
v_tail_2973_ = lean_ctor_get(v_x_2970_, 2);
v___x_2974_ = lean_string_dec_eq(v_key_2972_, v_a_2969_);
if (v___x_2974_ == 0)
{
v_x_2970_ = v_tail_2973_;
goto _start;
}
else
{
return v___x_2974_;
}
}
else
{
uint8_t v___x_2971_; 
v___x_2971_ = 0;
return v___x_2971_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg___boxed(lean_object* v_a_2976_, lean_object* v_x_2977_){
_start:
{
uint8_t v_res_2978_; lean_object* v_r_2979_; 
v_res_2978_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_2976_, v_x_2977_);
lean_dec(v_x_2977_);
lean_dec_ref(v_a_2976_);
v_r_2979_ = lean_box(v_res_2978_);
return v_r_2979_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(lean_object* v_m_2980_, lean_object* v_a_2981_, lean_object* v_b_2982_){
_start:
{
lean_object* v_size_2983_; lean_object* v_buckets_2984_; lean_object* v___x_2986_; uint8_t v_isShared_2987_; uint8_t v_isSharedCheck_3027_; 
v_size_2983_ = lean_ctor_get(v_m_2980_, 0);
v_buckets_2984_ = lean_ctor_get(v_m_2980_, 1);
v_isSharedCheck_3027_ = !lean_is_exclusive(v_m_2980_);
if (v_isSharedCheck_3027_ == 0)
{
v___x_2986_ = v_m_2980_;
v_isShared_2987_ = v_isSharedCheck_3027_;
goto v_resetjp_2985_;
}
else
{
lean_inc(v_buckets_2984_);
lean_inc(v_size_2983_);
lean_dec(v_m_2980_);
v___x_2986_ = lean_box(0);
v_isShared_2987_ = v_isSharedCheck_3027_;
goto v_resetjp_2985_;
}
v_resetjp_2985_:
{
lean_object* v___x_2988_; uint64_t v___x_2989_; uint64_t v___x_2990_; uint64_t v___x_2991_; uint64_t v_fold_2992_; uint64_t v___x_2993_; uint64_t v___x_2994_; uint64_t v___x_2995_; size_t v___x_2996_; size_t v___x_2997_; size_t v___x_2998_; size_t v___x_2999_; size_t v___x_3000_; lean_object* v_bkt_3001_; uint8_t v___x_3002_; 
v___x_2988_ = lean_array_get_size(v_buckets_2984_);
v___x_2989_ = lean_string_hash(v_a_2981_);
v___x_2990_ = 32ULL;
v___x_2991_ = lean_uint64_shift_right(v___x_2989_, v___x_2990_);
v_fold_2992_ = lean_uint64_xor(v___x_2989_, v___x_2991_);
v___x_2993_ = 16ULL;
v___x_2994_ = lean_uint64_shift_right(v_fold_2992_, v___x_2993_);
v___x_2995_ = lean_uint64_xor(v_fold_2992_, v___x_2994_);
v___x_2996_ = lean_uint64_to_usize(v___x_2995_);
v___x_2997_ = lean_usize_of_nat(v___x_2988_);
v___x_2998_ = ((size_t)1ULL);
v___x_2999_ = lean_usize_sub(v___x_2997_, v___x_2998_);
v___x_3000_ = lean_usize_land(v___x_2996_, v___x_2999_);
v_bkt_3001_ = lean_array_uget_borrowed(v_buckets_2984_, v___x_3000_);
v___x_3002_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_2981_, v_bkt_3001_);
if (v___x_3002_ == 0)
{
lean_object* v___x_3003_; lean_object* v_size_x27_3004_; lean_object* v___x_3005_; lean_object* v_buckets_x27_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; uint8_t v___x_3012_; 
v___x_3003_ = lean_unsigned_to_nat(1u);
v_size_x27_3004_ = lean_nat_add(v_size_2983_, v___x_3003_);
lean_dec(v_size_2983_);
lean_inc(v_bkt_3001_);
v___x_3005_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3005_, 0, v_a_2981_);
lean_ctor_set(v___x_3005_, 1, v_b_2982_);
lean_ctor_set(v___x_3005_, 2, v_bkt_3001_);
v_buckets_x27_3006_ = lean_array_uset(v_buckets_2984_, v___x_3000_, v___x_3005_);
v___x_3007_ = lean_unsigned_to_nat(4u);
v___x_3008_ = lean_nat_mul(v_size_x27_3004_, v___x_3007_);
v___x_3009_ = lean_unsigned_to_nat(3u);
v___x_3010_ = lean_nat_div(v___x_3008_, v___x_3009_);
lean_dec(v___x_3008_);
v___x_3011_ = lean_array_get_size(v_buckets_x27_3006_);
v___x_3012_ = lean_nat_dec_le(v___x_3010_, v___x_3011_);
lean_dec(v___x_3010_);
if (v___x_3012_ == 0)
{
lean_object* v_val_3013_; lean_object* v___x_3015_; 
v_val_3013_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(v_buckets_x27_3006_);
if (v_isShared_2987_ == 0)
{
lean_ctor_set(v___x_2986_, 1, v_val_3013_);
lean_ctor_set(v___x_2986_, 0, v_size_x27_3004_);
v___x_3015_ = v___x_2986_;
goto v_reusejp_3014_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v_size_x27_3004_);
lean_ctor_set(v_reuseFailAlloc_3016_, 1, v_val_3013_);
v___x_3015_ = v_reuseFailAlloc_3016_;
goto v_reusejp_3014_;
}
v_reusejp_3014_:
{
return v___x_3015_;
}
}
else
{
lean_object* v___x_3018_; 
if (v_isShared_2987_ == 0)
{
lean_ctor_set(v___x_2986_, 1, v_buckets_x27_3006_);
lean_ctor_set(v___x_2986_, 0, v_size_x27_3004_);
v___x_3018_ = v___x_2986_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3019_; 
v_reuseFailAlloc_3019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3019_, 0, v_size_x27_3004_);
lean_ctor_set(v_reuseFailAlloc_3019_, 1, v_buckets_x27_3006_);
v___x_3018_ = v_reuseFailAlloc_3019_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
return v___x_3018_;
}
}
}
else
{
lean_object* v___x_3020_; lean_object* v_buckets_x27_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3025_; 
lean_inc(v_bkt_3001_);
v___x_3020_ = lean_box(0);
v_buckets_x27_3021_ = lean_array_uset(v_buckets_2984_, v___x_3000_, v___x_3020_);
v___x_3022_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_2981_, v_b_2982_, v_bkt_3001_);
v___x_3023_ = lean_array_uset(v_buckets_x27_3021_, v___x_3000_, v___x_3022_);
if (v_isShared_2987_ == 0)
{
lean_ctor_set(v___x_2986_, 1, v___x_3023_);
v___x_3025_ = v___x_2986_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3026_; 
v_reuseFailAlloc_3026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3026_, 0, v_size_2983_);
lean_ctor_set(v_reuseFailAlloc_3026_, 1, v___x_3023_);
v___x_3025_ = v_reuseFailAlloc_3026_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
return v___x_3025_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(lean_object* v_a_3028_, lean_object* v_x_3029_){
_start:
{
if (!lean_is_scalar(v_x_3029_))
{
lean_object* v_key_3031_; lean_object* v_value_3032_; lean_object* v_tail_3033_; uint8_t v___x_3034_; 
v_key_3031_ = lean_ctor_get(v_x_3029_, 0);
v_value_3032_ = lean_ctor_get(v_x_3029_, 1);
v_tail_3033_ = lean_ctor_get(v_x_3029_, 2);
v___x_3034_ = lean_string_dec_eq(v_key_3031_, v_a_3028_);
if (v___x_3034_ == 0)
{
v_x_3029_ = v_tail_3033_;
goto _start;
}
else
{
lean_object* v___x_3036_; 
lean_inc(v_value_3032_);
v___x_3036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3036_, 0, v_value_3032_);
return v___x_3036_;
}
}
else
{
lean_object* v___x_3030_; 
v___x_3030_ = lean_box(0);
return v___x_3030_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg___boxed(lean_object* v_a_3037_, lean_object* v_x_3038_){
_start:
{
lean_object* v_res_3039_; 
v_res_3039_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_3037_, v_x_3038_);
lean_dec(v_x_3038_);
lean_dec_ref(v_a_3037_);
return v_res_3039_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(lean_object* v_m_3040_, lean_object* v_a_3041_){
_start:
{
lean_object* v_buckets_3042_; lean_object* v___x_3043_; uint64_t v___x_3044_; uint64_t v___x_3045_; uint64_t v___x_3046_; uint64_t v_fold_3047_; uint64_t v___x_3048_; uint64_t v___x_3049_; uint64_t v___x_3050_; size_t v___x_3051_; size_t v___x_3052_; size_t v___x_3053_; size_t v___x_3054_; size_t v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v_buckets_3042_ = lean_ctor_get(v_m_3040_, 1);
v___x_3043_ = lean_array_get_size(v_buckets_3042_);
v___x_3044_ = lean_string_hash(v_a_3041_);
v___x_3045_ = 32ULL;
v___x_3046_ = lean_uint64_shift_right(v___x_3044_, v___x_3045_);
v_fold_3047_ = lean_uint64_xor(v___x_3044_, v___x_3046_);
v___x_3048_ = 16ULL;
v___x_3049_ = lean_uint64_shift_right(v_fold_3047_, v___x_3048_);
v___x_3050_ = lean_uint64_xor(v_fold_3047_, v___x_3049_);
v___x_3051_ = lean_uint64_to_usize(v___x_3050_);
v___x_3052_ = lean_usize_of_nat(v___x_3043_);
v___x_3053_ = ((size_t)1ULL);
v___x_3054_ = lean_usize_sub(v___x_3052_, v___x_3053_);
v___x_3055_ = lean_usize_land(v___x_3051_, v___x_3054_);
v___x_3056_ = lean_array_uget_borrowed(v_buckets_3042_, v___x_3055_);
v___x_3057_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_3041_, v___x_3056_);
return v___x_3057_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg___boxed(lean_object* v_m_3058_, lean_object* v_a_3059_){
_start:
{
lean_object* v_res_3060_; 
v_res_3060_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_m_3058_, v_a_3059_);
lean_dec_ref(v_a_3059_);
lean_dec_ref(v_m_3058_);
return v_res_3060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(lean_object* v_histogram_3061_, lean_object* v_index_3062_, lean_object* v_val_3063_){
_start:
{
lean_object* v___x_3064_; 
v___x_3064_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_histogram_3061_, v_val_3063_);
if (!lean_is_scalar(v___x_3064_))
{
lean_object* v_val_3071_; lean_object* v___x_3073_; uint8_t v_isShared_3074_; uint8_t v_isSharedCheck_3092_; 
v_val_3071_ = lean_ctor_get(v___x_3064_, 0);
v_isSharedCheck_3092_ = !lean_is_exclusive(v___x_3064_);
if (v_isSharedCheck_3092_ == 0)
{
v___x_3073_ = v___x_3064_;
v_isShared_3074_ = v_isSharedCheck_3092_;
goto v_resetjp_3072_;
}
else
{
lean_inc(v_val_3071_);
lean_dec(v___x_3064_);
v___x_3073_ = lean_box(0);
v_isShared_3074_ = v_isSharedCheck_3092_;
goto v_resetjp_3072_;
}
v_resetjp_3072_:
{
lean_object* v_leftCount_3075_; lean_object* v_rightCount_3076_; lean_object* v_rightIndex_3077_; lean_object* v___x_3079_; uint8_t v_isShared_3080_; uint8_t v_isSharedCheck_3090_; 
v_leftCount_3075_ = lean_ctor_get(v_val_3071_, 0);
v_rightCount_3076_ = lean_ctor_get(v_val_3071_, 2);
v_rightIndex_3077_ = lean_ctor_get(v_val_3071_, 3);
v_isSharedCheck_3090_ = !lean_is_exclusive(v_val_3071_);
if (v_isSharedCheck_3090_ == 0)
{
lean_object* v_unused_3091_; 
v_unused_3091_ = lean_ctor_get(v_val_3071_, 1);
lean_dec(v_unused_3091_);
v___x_3079_ = v_val_3071_;
v_isShared_3080_ = v_isSharedCheck_3090_;
goto v_resetjp_3078_;
}
else
{
lean_inc(v_rightIndex_3077_);
lean_inc(v_rightCount_3076_);
lean_inc(v_leftCount_3075_);
lean_dec(v_val_3071_);
v___x_3079_ = lean_box(0);
v_isShared_3080_ = v_isSharedCheck_3090_;
goto v_resetjp_3078_;
}
v_resetjp_3078_:
{
lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3084_; 
v___x_3081_ = lean_unsigned_to_nat(1u);
v___x_3082_ = lean_nat_add(v_leftCount_3075_, v___x_3081_);
lean_dec(v_leftCount_3075_);
if (v_isShared_3074_ == 0)
{
lean_ctor_set(v___x_3073_, 0, v_index_3062_);
v___x_3084_ = v___x_3073_;
goto v_reusejp_3083_;
}
else
{
lean_object* v_reuseFailAlloc_3089_; 
v_reuseFailAlloc_3089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3089_, 0, v_index_3062_);
v___x_3084_ = v_reuseFailAlloc_3089_;
goto v_reusejp_3083_;
}
v_reusejp_3083_:
{
lean_object* v___x_3086_; 
if (v_isShared_3080_ == 0)
{
lean_ctor_set(v___x_3079_, 1, v___x_3084_);
lean_ctor_set(v___x_3079_, 0, v___x_3082_);
v___x_3086_ = v___x_3079_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3088_; 
v_reuseFailAlloc_3088_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3088_, 0, v___x_3082_);
lean_ctor_set(v_reuseFailAlloc_3088_, 1, v___x_3084_);
lean_ctor_set(v_reuseFailAlloc_3088_, 2, v_rightCount_3076_);
lean_ctor_set(v_reuseFailAlloc_3088_, 3, v_rightIndex_3077_);
v___x_3086_ = v_reuseFailAlloc_3088_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
lean_object* v___x_3087_; 
v___x_3087_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_3061_, v_val_3063_, v___x_3086_);
return v___x_3087_;
}
}
}
}
}
else
{
lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; 
v___x_3065_ = lean_unsigned_to_nat(1u);
v___x_3066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3066_, 0, v_index_3062_);
v___x_3067_ = lean_unsigned_to_nat(0u);
v___x_3068_ = lean_box(0);
v___x_3069_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3069_, 0, v___x_3065_);
lean_ctor_set(v___x_3069_, 1, v___x_3066_);
lean_ctor_set(v___x_3069_, 2, v___x_3067_);
lean_ctor_set(v___x_3069_, 3, v___x_3068_);
v___x_3070_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_3061_, v_val_3063_, v___x_3069_);
return v___x_3070_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(lean_object* v_upperBound_3093_, lean_object* v_fst_3094_, lean_object* v___x_3095_, lean_object* v_fst_3096_, lean_object* v_a_3097_, lean_object* v_b_3098_){
_start:
{
uint8_t v___x_3099_; 
v___x_3099_ = lean_nat_dec_lt(v_a_3097_, v_upperBound_3093_);
if (v___x_3099_ == 0)
{
lean_dec(v_a_3097_);
return v_b_3098_;
}
else
{
lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; 
v___x_3100_ = l_Subarray_get___redArg(v_fst_3096_, v_a_3097_);
lean_inc(v_a_3097_);
v___x_3101_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(v_b_3098_, v_a_3097_, v___x_3100_);
v___x_3102_ = lean_unsigned_to_nat(1u);
v___x_3103_ = lean_nat_add(v_a_3097_, v___x_3102_);
lean_dec(v_a_3097_);
v_a_3097_ = v___x_3103_;
v_b_3098_ = v___x_3101_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg___boxed(lean_object* v_upperBound_3105_, lean_object* v_fst_3106_, lean_object* v___x_3107_, lean_object* v_fst_3108_, lean_object* v_a_3109_, lean_object* v_b_3110_){
_start:
{
lean_object* v_res_3111_; 
v_res_3111_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v_upperBound_3105_, v_fst_3106_, v___x_3107_, v_fst_3108_, v_a_3109_, v_b_3110_);
lean_dec_ref(v_fst_3108_);
lean_dec(v___x_3107_);
lean_dec_ref(v_fst_3106_);
lean_dec(v_upperBound_3105_);
return v_res_3111_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(lean_object* v_as_x27_3112_, lean_object* v_b_3113_){
_start:
{
if (!lean_is_scalar(v_as_x27_3112_))
{
lean_object* v_head_3114_; lean_object* v_snd_3115_; lean_object* v_leftIndex_3116_; 
v_head_3114_ = lean_ctor_get(v_as_x27_3112_, 0);
v_snd_3115_ = lean_ctor_get(v_head_3114_, 1);
v_leftIndex_3116_ = lean_ctor_get(v_snd_3115_, 1);
if (lean_obj_tag(v_leftIndex_3116_) == 1)
{
lean_object* v_rightIndex_3117_; 
v_rightIndex_3117_ = lean_ctor_get(v_snd_3115_, 3);
if (lean_obj_tag(v_rightIndex_3117_) == 1)
{
if (!lean_is_scalar(v_b_3113_))
{
lean_object* v_val_3130_; lean_object* v_tail_3131_; lean_object* v_fst_3132_; lean_object* v_leftCount_3133_; lean_object* v_rightCount_3134_; lean_object* v_val_3135_; lean_object* v_val_3136_; lean_object* v_fst_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3158_; 
v_val_3130_ = lean_ctor_get(v_b_3113_, 0);
lean_inc(v_val_3130_);
v_tail_3131_ = lean_ctor_get(v_as_x27_3112_, 1);
v_fst_3132_ = lean_ctor_get(v_head_3114_, 0);
v_leftCount_3133_ = lean_ctor_get(v_snd_3115_, 0);
v_rightCount_3134_ = lean_ctor_get(v_snd_3115_, 2);
v_val_3135_ = lean_ctor_get(v_leftIndex_3116_, 0);
v_val_3136_ = lean_ctor_get(v_rightIndex_3117_, 0);
v_fst_3137_ = lean_ctor_get(v_val_3130_, 0);
v_isSharedCheck_3158_ = !lean_is_exclusive(v_val_3130_);
if (v_isSharedCheck_3158_ == 0)
{
lean_object* v_unused_3159_; 
v_unused_3159_ = lean_ctor_get(v_val_3130_, 1);
lean_dec(v_unused_3159_);
v___x_3139_ = v_val_3130_;
v_isShared_3140_ = v_isSharedCheck_3158_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_fst_3137_);
lean_dec(v_val_3130_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3158_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
lean_object* v___x_3141_; uint8_t v___x_3142_; 
v___x_3141_ = lean_nat_add(v_leftCount_3133_, v_rightCount_3134_);
v___x_3142_ = lean_nat_dec_lt(v___x_3141_, v_fst_3137_);
lean_dec(v_fst_3137_);
if (v___x_3142_ == 0)
{
lean_dec(v___x_3141_);
lean_del_object(v___x_3139_);
v_as_x27_3112_ = v_tail_3131_;
goto _start;
}
else
{
lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3156_; 
v_isSharedCheck_3156_ = !lean_is_exclusive(v_b_3113_);
if (v_isSharedCheck_3156_ == 0)
{
lean_object* v_unused_3157_; 
v_unused_3157_ = lean_ctor_get(v_b_3113_, 0);
lean_dec(v_unused_3157_);
v___x_3145_ = v_b_3113_;
v_isShared_3146_ = v_isSharedCheck_3156_;
goto v_resetjp_3144_;
}
else
{
lean_dec(v_b_3113_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3156_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v___x_3148_; 
lean_inc(v_val_3136_);
lean_inc(v_val_3135_);
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 1, v_val_3136_);
lean_ctor_set(v___x_3139_, 0, v_val_3135_);
v___x_3148_ = v___x_3139_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v_val_3135_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_val_3136_);
v___x_3148_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3152_; 
lean_inc(v_fst_3132_);
v___x_3149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3149_, 0, v_fst_3132_);
lean_ctor_set(v___x_3149_, 1, v___x_3148_);
v___x_3150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3150_, 0, v___x_3141_);
lean_ctor_set(v___x_3150_, 1, v___x_3149_);
if (v_isShared_3146_ == 0)
{
lean_ctor_set(v___x_3145_, 0, v___x_3150_);
v___x_3152_ = v___x_3145_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v___x_3150_);
v___x_3152_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
v_as_x27_3112_ = v_tail_3131_;
v_b_3113_ = v___x_3152_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_tail_3118_; lean_object* v_fst_3119_; lean_object* v_leftCount_3120_; lean_object* v_rightCount_3121_; lean_object* v_val_3122_; lean_object* v_val_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; 
v_tail_3118_ = lean_ctor_get(v_as_x27_3112_, 1);
v_fst_3119_ = lean_ctor_get(v_head_3114_, 0);
v_leftCount_3120_ = lean_ctor_get(v_snd_3115_, 0);
v_rightCount_3121_ = lean_ctor_get(v_snd_3115_, 2);
v_val_3122_ = lean_ctor_get(v_leftIndex_3116_, 0);
v_val_3123_ = lean_ctor_get(v_rightIndex_3117_, 0);
v___x_3124_ = lean_nat_add(v_leftCount_3120_, v_rightCount_3121_);
lean_inc(v_val_3123_);
lean_inc(v_val_3122_);
v___x_3125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3125_, 0, v_val_3122_);
lean_ctor_set(v___x_3125_, 1, v_val_3123_);
lean_inc(v_fst_3119_);
v___x_3126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3126_, 0, v_fst_3119_);
lean_ctor_set(v___x_3126_, 1, v___x_3125_);
v___x_3127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3127_, 0, v___x_3124_);
lean_ctor_set(v___x_3127_, 1, v___x_3126_);
v___x_3128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3128_, 0, v___x_3127_);
v_as_x27_3112_ = v_tail_3118_;
v_b_3113_ = v___x_3128_;
goto _start;
}
}
else
{
lean_object* v_tail_3160_; 
v_tail_3160_ = lean_ctor_get(v_as_x27_3112_, 1);
v_as_x27_3112_ = v_tail_3160_;
goto _start;
}
}
else
{
lean_object* v_tail_3162_; 
v_tail_3162_ = lean_ctor_get(v_as_x27_3112_, 1);
v_as_x27_3112_ = v_tail_3162_;
goto _start;
}
}
else
{
return v_b_3113_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg___boxed(lean_object* v_as_x27_3164_, lean_object* v_b_3165_){
_start:
{
lean_object* v_res_3166_; 
v_res_3166_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v_as_x27_3164_, v_b_3165_);
lean_dec(v_as_x27_3164_);
return v_res_3166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(lean_object* v_histogram_3167_, lean_object* v_index_3168_, lean_object* v_val_3169_){
_start:
{
lean_object* v___x_3170_; 
v___x_3170_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_histogram_3167_, v_val_3169_);
if (!lean_is_scalar(v___x_3170_))
{
lean_object* v_val_3177_; lean_object* v___x_3179_; uint8_t v_isShared_3180_; uint8_t v_isSharedCheck_3198_; 
v_val_3177_ = lean_ctor_get(v___x_3170_, 0);
v_isSharedCheck_3198_ = !lean_is_exclusive(v___x_3170_);
if (v_isSharedCheck_3198_ == 0)
{
v___x_3179_ = v___x_3170_;
v_isShared_3180_ = v_isSharedCheck_3198_;
goto v_resetjp_3178_;
}
else
{
lean_inc(v_val_3177_);
lean_dec(v___x_3170_);
v___x_3179_ = lean_box(0);
v_isShared_3180_ = v_isSharedCheck_3198_;
goto v_resetjp_3178_;
}
v_resetjp_3178_:
{
lean_object* v_leftCount_3181_; lean_object* v_leftIndex_3182_; lean_object* v___x_3184_; uint8_t v_isShared_3185_; uint8_t v_isSharedCheck_3195_; 
v_leftCount_3181_ = lean_ctor_get(v_val_3177_, 0);
v_leftIndex_3182_ = lean_ctor_get(v_val_3177_, 1);
v_isSharedCheck_3195_ = !lean_is_exclusive(v_val_3177_);
if (v_isSharedCheck_3195_ == 0)
{
lean_object* v_unused_3196_; lean_object* v_unused_3197_; 
v_unused_3196_ = lean_ctor_get(v_val_3177_, 3);
lean_dec(v_unused_3196_);
v_unused_3197_ = lean_ctor_get(v_val_3177_, 2);
lean_dec(v_unused_3197_);
v___x_3184_ = v_val_3177_;
v_isShared_3185_ = v_isSharedCheck_3195_;
goto v_resetjp_3183_;
}
else
{
lean_inc(v_leftIndex_3182_);
lean_inc(v_leftCount_3181_);
lean_dec(v_val_3177_);
v___x_3184_ = lean_box(0);
v_isShared_3185_ = v_isSharedCheck_3195_;
goto v_resetjp_3183_;
}
v_resetjp_3183_:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3189_; 
v___x_3186_ = lean_unsigned_to_nat(1u);
v___x_3187_ = lean_nat_add(v_leftCount_3181_, v___x_3186_);
if (v_isShared_3180_ == 0)
{
lean_ctor_set(v___x_3179_, 0, v_index_3168_);
v___x_3189_ = v___x_3179_;
goto v_reusejp_3188_;
}
else
{
lean_object* v_reuseFailAlloc_3194_; 
v_reuseFailAlloc_3194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3194_, 0, v_index_3168_);
v___x_3189_ = v_reuseFailAlloc_3194_;
goto v_reusejp_3188_;
}
v_reusejp_3188_:
{
lean_object* v___x_3191_; 
if (v_isShared_3185_ == 0)
{
lean_ctor_set(v___x_3184_, 3, v___x_3189_);
lean_ctor_set(v___x_3184_, 2, v___x_3187_);
v___x_3191_ = v___x_3184_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v_leftCount_3181_);
lean_ctor_set(v_reuseFailAlloc_3193_, 1, v_leftIndex_3182_);
lean_ctor_set(v_reuseFailAlloc_3193_, 2, v___x_3187_);
lean_ctor_set(v_reuseFailAlloc_3193_, 3, v___x_3189_);
v___x_3191_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
lean_object* v___x_3192_; 
v___x_3192_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_3167_, v_val_3169_, v___x_3191_);
return v___x_3192_;
}
}
}
}
}
else
{
lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; 
v___x_3171_ = lean_unsigned_to_nat(0u);
v___x_3172_ = lean_box(0);
v___x_3173_ = lean_unsigned_to_nat(1u);
v___x_3174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3174_, 0, v_index_3168_);
v___x_3175_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3175_, 0, v___x_3171_);
lean_ctor_set(v___x_3175_, 1, v___x_3172_);
lean_ctor_set(v___x_3175_, 2, v___x_3173_);
lean_ctor_set(v___x_3175_, 3, v___x_3174_);
v___x_3176_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_3167_, v_val_3169_, v___x_3175_);
return v___x_3176_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(lean_object* v_upperBound_3199_, lean_object* v___x_3200_, lean_object* v_fst_3201_, lean_object* v___x_3202_, lean_object* v_a_3203_, lean_object* v_b_3204_){
_start:
{
uint8_t v___x_3205_; 
v___x_3205_ = lean_nat_dec_lt(v_a_3203_, v_upperBound_3199_);
if (v___x_3205_ == 0)
{
lean_dec(v_a_3203_);
return v_b_3204_;
}
else
{
lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; 
v___x_3206_ = l_Subarray_get___redArg(v_fst_3201_, v_a_3203_);
lean_inc(v_a_3203_);
v___x_3207_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(v_b_3204_, v_a_3203_, v___x_3206_);
v___x_3208_ = lean_unsigned_to_nat(1u);
v___x_3209_ = lean_nat_add(v_a_3203_, v___x_3208_);
lean_dec(v_a_3203_);
v_a_3203_ = v___x_3209_;
v_b_3204_ = v___x_3207_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg___boxed(lean_object* v_upperBound_3211_, lean_object* v___x_3212_, lean_object* v_fst_3213_, lean_object* v___x_3214_, lean_object* v_a_3215_, lean_object* v_b_3216_){
_start:
{
lean_object* v_res_3217_; 
v_res_3217_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v_upperBound_3211_, v___x_3212_, v_fst_3213_, v___x_3214_, v_a_3215_, v_b_3216_);
lean_dec(v___x_3214_);
lean_dec_ref(v_fst_3213_);
lean_dec(v___x_3212_);
lean_dec(v_upperBound_3211_);
return v_res_3217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(lean_object* v_a_3218_, lean_object* v_b_3219_){
_start:
{
lean_object* v_array_3220_; lean_object* v_start_3221_; lean_object* v_stop_3222_; lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3235_; 
v_array_3220_ = lean_ctor_get(v_a_3218_, 0);
v_start_3221_ = lean_ctor_get(v_a_3218_, 1);
v_stop_3222_ = lean_ctor_get(v_a_3218_, 2);
v_isSharedCheck_3235_ = !lean_is_exclusive(v_a_3218_);
if (v_isSharedCheck_3235_ == 0)
{
v___x_3224_ = v_a_3218_;
v_isShared_3225_ = v_isSharedCheck_3235_;
goto v_resetjp_3223_;
}
else
{
lean_inc(v_stop_3222_);
lean_inc(v_start_3221_);
lean_inc(v_array_3220_);
lean_dec(v_a_3218_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3235_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
uint8_t v___x_3226_; 
v___x_3226_ = lean_nat_dec_lt(v_start_3221_, v_stop_3222_);
if (v___x_3226_ == 0)
{
lean_del_object(v___x_3224_);
lean_dec(v_stop_3222_);
lean_dec(v_start_3221_);
lean_dec_ref(v_array_3220_);
return v_b_3219_;
}
else
{
lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3230_; 
v___x_3227_ = lean_unsigned_to_nat(1u);
v___x_3228_ = lean_nat_add(v_start_3221_, v___x_3227_);
lean_inc_ref(v_array_3220_);
if (v_isShared_3225_ == 0)
{
lean_ctor_set(v___x_3224_, 1, v___x_3228_);
v___x_3230_ = v___x_3224_;
goto v_reusejp_3229_;
}
else
{
lean_object* v_reuseFailAlloc_3234_; 
v_reuseFailAlloc_3234_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3234_, 0, v_array_3220_);
lean_ctor_set(v_reuseFailAlloc_3234_, 1, v___x_3228_);
lean_ctor_set(v_reuseFailAlloc_3234_, 2, v_stop_3222_);
v___x_3230_ = v_reuseFailAlloc_3234_;
goto v_reusejp_3229_;
}
v_reusejp_3229_:
{
lean_object* v___x_3231_; lean_object* v___x_3232_; 
v___x_3231_ = lean_array_fget(v_array_3220_, v_start_3221_);
lean_dec(v_start_3221_);
lean_dec_ref(v_array_3220_);
v___x_3232_ = lean_array_push(v_b_3219_, v___x_3231_);
v_a_3218_ = v___x_3230_;
v_b_3219_ = v___x_3232_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20(lean_object* v_left_3236_, lean_object* v_right_3237_, lean_object* v_i_3238_){
_start:
{
lean_object* v_start_3239_; lean_object* v_stop_3240_; lean_object* v___x_3241_; uint8_t v___x_3255_; 
v_start_3239_ = lean_ctor_get(v_left_3236_, 1);
v_stop_3240_ = lean_ctor_get(v_left_3236_, 2);
v___x_3241_ = lean_nat_sub(v_stop_3240_, v_start_3239_);
v___x_3255_ = lean_nat_dec_lt(v_i_3238_, v___x_3241_);
if (v___x_3255_ == 0)
{
goto v___jp_3242_;
}
else
{
lean_object* v_start_3256_; lean_object* v_stop_3257_; lean_object* v___x_3258_; uint8_t v___x_3259_; 
v_start_3256_ = lean_ctor_get(v_right_3237_, 1);
v_stop_3257_ = lean_ctor_get(v_right_3237_, 2);
v___x_3258_ = lean_nat_sub(v_stop_3257_, v_start_3256_);
v___x_3259_ = lean_nat_dec_lt(v_i_3238_, v___x_3258_);
if (v___x_3259_ == 0)
{
lean_dec(v___x_3258_);
goto v___jp_3242_;
}
else
{
lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; uint8_t v___x_3267_; 
v___x_3260_ = lean_nat_sub(v___x_3241_, v_i_3238_);
lean_dec(v___x_3241_);
v___x_3261_ = lean_unsigned_to_nat(1u);
v___x_3262_ = lean_nat_sub(v___x_3260_, v___x_3261_);
v___x_3263_ = l_Subarray_get___redArg(v_left_3236_, v___x_3262_);
lean_dec(v___x_3262_);
v___x_3264_ = lean_nat_sub(v___x_3258_, v_i_3238_);
lean_dec(v___x_3258_);
v___x_3265_ = lean_nat_sub(v___x_3264_, v___x_3261_);
v___x_3266_ = l_Subarray_get___redArg(v_right_3237_, v___x_3265_);
lean_dec(v___x_3265_);
v___x_3267_ = lean_string_dec_eq(v___x_3263_, v___x_3266_);
lean_dec(v___x_3266_);
lean_dec(v___x_3263_);
if (v___x_3267_ == 0)
{
lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; 
lean_dec(v_i_3238_);
lean_inc_ref(v_left_3236_);
v___x_3268_ = l_Subarray_take___redArg(v_left_3236_, v___x_3260_);
v___x_3269_ = l_Subarray_take___redArg(v_right_3237_, v___x_3264_);
lean_dec(v___x_3264_);
v___x_3270_ = l_Subarray_drop___redArg(v_left_3236_, v___x_3260_);
lean_dec(v___x_3260_);
v___x_3271_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_3272_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v___x_3270_, v___x_3271_);
v___x_3273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3273_, 0, v___x_3269_);
lean_ctor_set(v___x_3273_, 1, v___x_3272_);
v___x_3274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3274_, 0, v___x_3268_);
lean_ctor_set(v___x_3274_, 1, v___x_3273_);
return v___x_3274_;
}
else
{
lean_object* v___x_3275_; 
lean_dec(v___x_3264_);
lean_dec(v___x_3260_);
v___x_3275_ = lean_nat_add(v_i_3238_, v___x_3261_);
lean_dec(v_i_3238_);
v_i_3238_ = v___x_3275_;
goto _start;
}
}
}
v___jp_3242_:
{
lean_object* v_start_3243_; lean_object* v_stop_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; 
v_start_3243_ = lean_ctor_get(v_right_3237_, 1);
v_stop_3244_ = lean_ctor_get(v_right_3237_, 2);
v___x_3245_ = lean_nat_sub(v___x_3241_, v_i_3238_);
lean_dec(v___x_3241_);
lean_inc_ref(v_left_3236_);
v___x_3246_ = l_Subarray_take___redArg(v_left_3236_, v___x_3245_);
v___x_3247_ = lean_nat_sub(v_stop_3244_, v_start_3243_);
v___x_3248_ = lean_nat_sub(v___x_3247_, v_i_3238_);
lean_dec(v_i_3238_);
lean_dec(v___x_3247_);
v___x_3249_ = l_Subarray_take___redArg(v_right_3237_, v___x_3248_);
lean_dec(v___x_3248_);
v___x_3250_ = l_Subarray_drop___redArg(v_left_3236_, v___x_3245_);
lean_dec(v___x_3245_);
v___x_3251_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_3252_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v___x_3250_, v___x_3251_);
v___x_3253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3253_, 0, v___x_3249_);
lean_ctor_set(v___x_3253_, 1, v___x_3252_);
v___x_3254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3254_, 0, v___x_3246_);
lean_ctor_set(v___x_3254_, 1, v___x_3253_);
return v___x_3254_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15(lean_object* v_left_3277_, lean_object* v_right_3278_){
_start:
{
lean_object* v___x_3279_; lean_object* v___x_3280_; 
v___x_3279_ = lean_unsigned_to_nat(0u);
v___x_3280_ = l___private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20(v_left_3277_, v_right_3278_, v___x_3279_);
return v___x_3280_;
}
}
static lean_object* _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0(void){
_start:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; 
v___x_3281_ = lean_box(0);
v___x_3282_ = lean_unsigned_to_nat(16u);
v___x_3283_ = lean_mk_array(v___x_3282_, v___x_3281_);
return v___x_3283_;
}
}
static lean_object* _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1(void){
_start:
{
lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v_hist_3286_; 
v___x_3284_ = lean_obj_once(&l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0, &l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0_once, _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0);
v___x_3285_ = lean_unsigned_to_nat(0u);
v_hist_3286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_hist_3286_, 0, v___x_3285_);
lean_ctor_set(v_hist_3286_, 1, v___x_3284_);
return v_hist_3286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(lean_object* v_left_3287_, lean_object* v_right_3288_){
_start:
{
lean_object* v___x_3289_; lean_object* v_snd_3290_; lean_object* v_fst_3291_; lean_object* v_fst_3292_; lean_object* v_snd_3293_; lean_object* v___x_3294_; lean_object* v_snd_3295_; lean_object* v_fst_3296_; lean_object* v_fst_3297_; lean_object* v_snd_3298_; lean_object* v_start_3299_; lean_object* v_stop_3300_; lean_object* v___x_3301_; lean_object* v_hist_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v_start_3305_; lean_object* v_stop_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v_buckets_3309_; lean_object* v___x_3310_; lean_object* v___y_3312_; lean_object* v___x_3338_; lean_object* v___x_3339_; uint8_t v___x_3340_; 
v___x_3289_ = l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14(v_left_3287_, v_right_3288_);
v_snd_3290_ = lean_ctor_get(v___x_3289_, 1);
lean_inc(v_snd_3290_);
v_fst_3291_ = lean_ctor_get(v___x_3289_, 0);
lean_inc(v_fst_3291_);
lean_dec_ref(v___x_3289_);
v_fst_3292_ = lean_ctor_get(v_snd_3290_, 0);
lean_inc(v_fst_3292_);
v_snd_3293_ = lean_ctor_get(v_snd_3290_, 1);
lean_inc(v_snd_3293_);
lean_dec(v_snd_3290_);
v___x_3294_ = l_Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15(v_fst_3292_, v_snd_3293_);
v_snd_3295_ = lean_ctor_get(v___x_3294_, 1);
lean_inc(v_snd_3295_);
v_fst_3296_ = lean_ctor_get(v___x_3294_, 0);
lean_inc(v_fst_3296_);
lean_dec_ref(v___x_3294_);
v_fst_3297_ = lean_ctor_get(v_snd_3295_, 0);
lean_inc(v_fst_3297_);
v_snd_3298_ = lean_ctor_get(v_snd_3295_, 1);
lean_inc(v_snd_3298_);
lean_dec(v_snd_3295_);
v_start_3299_ = lean_ctor_get(v_fst_3296_, 1);
v_stop_3300_ = lean_ctor_get(v_fst_3296_, 2);
v___x_3301_ = lean_unsigned_to_nat(0u);
v_hist_3302_ = lean_obj_once(&l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1, &l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1_once, _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1);
v___x_3303_ = lean_nat_sub(v_stop_3300_, v_start_3299_);
v___x_3304_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v___x_3303_, v_fst_3297_, v___x_3303_, v_fst_3296_, v___x_3301_, v_hist_3302_);
v_start_3305_ = lean_ctor_get(v_fst_3297_, 1);
v_stop_3306_ = lean_ctor_get(v_fst_3297_, 2);
v___x_3307_ = lean_nat_sub(v_stop_3306_, v_start_3305_);
v___x_3308_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v___x_3307_, v___x_3307_, v_fst_3297_, v___x_3303_, v___x_3301_, v___x_3304_);
lean_dec(v___x_3303_);
lean_dec(v___x_3307_);
v_buckets_3309_ = lean_ctor_get(v___x_3308_, 1);
lean_inc_ref(v_buckets_3309_);
lean_dec_ref(v___x_3308_);
v___x_3310_ = lean_box(0);
v___x_3338_ = lean_box(0);
v___x_3339_ = lean_array_get_size(v_buckets_3309_);
v___x_3340_ = lean_nat_dec_lt(v___x_3301_, v___x_3339_);
if (v___x_3340_ == 0)
{
lean_dec_ref(v_buckets_3309_);
v___y_3312_ = v___x_3338_;
goto v___jp_3311_;
}
else
{
size_t v___x_3341_; size_t v___x_3342_; lean_object* v___x_3343_; 
v___x_3341_ = lean_usize_of_nat(v___x_3339_);
v___x_3342_ = ((size_t)0ULL);
v___x_3343_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(v_buckets_3309_, v___x_3341_, v___x_3342_, v___x_3338_);
lean_dec_ref(v_buckets_3309_);
v___y_3312_ = v___x_3343_;
goto v___jp_3311_;
}
v___jp_3311_:
{
lean_object* v___x_3313_; 
v___x_3313_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v___y_3312_, v___x_3310_);
lean_dec(v___y_3312_);
if (lean_obj_tag(v___x_3313_) == 1)
{
lean_object* v_val_3314_; lean_object* v_snd_3315_; lean_object* v_snd_3316_; lean_object* v_fst_3317_; lean_object* v_fst_3318_; lean_object* v_snd_3319_; lean_object* v___x_3320_; lean_object* v_fst_3321_; lean_object* v_snd_3322_; lean_object* v___x_3323_; lean_object* v_fst_3324_; lean_object* v_snd_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; 
v_val_3314_ = lean_ctor_get(v___x_3313_, 0);
lean_inc(v_val_3314_);
lean_dec_ref_known(v___x_3313_, 1);
v_snd_3315_ = lean_ctor_get(v_val_3314_, 1);
lean_inc(v_snd_3315_);
lean_dec(v_val_3314_);
v_snd_3316_ = lean_ctor_get(v_snd_3315_, 1);
lean_inc(v_snd_3316_);
v_fst_3317_ = lean_ctor_get(v_snd_3315_, 0);
lean_inc(v_fst_3317_);
lean_dec(v_snd_3315_);
v_fst_3318_ = lean_ctor_get(v_snd_3316_, 0);
lean_inc(v_fst_3318_);
v_snd_3319_ = lean_ctor_get(v_snd_3316_, 1);
lean_inc(v_snd_3319_);
lean_dec(v_snd_3316_);
v___x_3320_ = l_Subarray_split___redArg(v_fst_3296_, v_fst_3318_);
lean_dec(v_fst_3318_);
v_fst_3321_ = lean_ctor_get(v___x_3320_, 0);
lean_inc(v_fst_3321_);
v_snd_3322_ = lean_ctor_get(v___x_3320_, 1);
lean_inc(v_snd_3322_);
lean_dec_ref(v___x_3320_);
v___x_3323_ = l_Subarray_split___redArg(v_fst_3297_, v_snd_3319_);
lean_dec(v_snd_3319_);
v_fst_3324_ = lean_ctor_get(v___x_3323_, 0);
lean_inc(v_fst_3324_);
v_snd_3325_ = lean_ctor_get(v___x_3323_, 1);
lean_inc(v_snd_3325_);
lean_dec_ref(v___x_3323_);
v___x_3326_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v_fst_3321_, v_fst_3324_);
v___x_3327_ = l_Array_append___redArg(v_fst_3291_, v___x_3326_);
lean_dec_ref(v___x_3326_);
v___x_3328_ = lean_unsigned_to_nat(1u);
v___x_3329_ = lean_mk_empty_array_with_capacity(v___x_3328_);
v___x_3330_ = lean_array_push(v___x_3329_, v_fst_3317_);
v___x_3331_ = l_Array_append___redArg(v___x_3327_, v___x_3330_);
lean_dec_ref(v___x_3330_);
v___x_3332_ = l_Subarray_drop___redArg(v_snd_3322_, v___x_3328_);
v___x_3333_ = l_Subarray_drop___redArg(v_snd_3325_, v___x_3328_);
v___x_3334_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v___x_3332_, v___x_3333_);
v___x_3335_ = l_Array_append___redArg(v___x_3331_, v___x_3334_);
lean_dec_ref(v___x_3334_);
v___x_3336_ = l_Array_append___redArg(v___x_3335_, v_snd_3298_);
lean_dec(v_snd_3298_);
return v___x_3336_;
}
else
{
lean_object* v___x_3337_; 
lean_dec(v___x_3313_);
lean_dec(v_fst_3297_);
lean_dec(v_fst_3296_);
v___x_3337_ = l_Array_append___redArg(v_fst_3291_, v_snd_3298_);
lean_dec(v_snd_3298_);
return v___x_3337_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(size_t v_sz_3344_, size_t v_i_3345_, lean_object* v_bs_3346_){
_start:
{
uint8_t v___x_3347_; 
v___x_3347_ = lean_usize_dec_lt(v_i_3345_, v_sz_3344_);
if (v___x_3347_ == 0)
{
return v_bs_3346_;
}
else
{
lean_object* v_v_3348_; lean_object* v___x_3349_; lean_object* v_bs_x27_3350_; uint8_t v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; size_t v___x_3354_; size_t v___x_3355_; lean_object* v___x_3356_; 
v_v_3348_ = lean_array_uget(v_bs_3346_, v_i_3345_);
v___x_3349_ = lean_unsigned_to_nat(0u);
v_bs_x27_3350_ = lean_array_uset(v_bs_3346_, v_i_3345_, v___x_3349_);
v___x_3351_ = 1;
v___x_3352_ = lean_box(v___x_3351_);
v___x_3353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3353_, 0, v___x_3352_);
lean_ctor_set(v___x_3353_, 1, v_v_3348_);
v___x_3354_ = ((size_t)1ULL);
v___x_3355_ = lean_usize_add(v_i_3345_, v___x_3354_);
v___x_3356_ = lean_array_uset(v_bs_x27_3350_, v_i_3345_, v___x_3353_);
v_i_3345_ = v___x_3355_;
v_bs_3346_ = v___x_3356_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16___boxed(lean_object* v_sz_3358_, lean_object* v_i_3359_, lean_object* v_bs_3360_){
_start:
{
size_t v_sz_boxed_3361_; size_t v_i_boxed_3362_; lean_object* v_res_3363_; 
v_sz_boxed_3361_ = lean_unbox_usize(v_sz_3358_);
lean_dec(v_sz_3358_);
v_i_boxed_3362_ = lean_unbox_usize(v_i_3359_);
lean_dec(v_i_3359_);
v_res_3363_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(v_sz_boxed_3361_, v_i_boxed_3362_, v_bs_3360_);
return v_res_3363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7(lean_object* v_original_3371_, lean_object* v_edited_3372_){
_start:
{
lean_object* v_i_3373_; lean_object* v___x_3374_; uint8_t v___x_3375_; 
v_i_3373_ = lean_unsigned_to_nat(0u);
v___x_3374_ = lean_array_get_size(v_original_3371_);
v___x_3375_ = lean_nat_dec_lt(v_i_3373_, v___x_3374_);
if (v___x_3375_ == 0)
{
size_t v_sz_3376_; size_t v___x_3377_; lean_object* v___x_3378_; 
lean_dec_ref(v_original_3371_);
v_sz_3376_ = lean_array_size(v_edited_3372_);
v___x_3377_ = ((size_t)0ULL);
v___x_3378_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(v_sz_3376_, v___x_3377_, v_edited_3372_);
return v___x_3378_;
}
else
{
lean_object* v___x_3379_; uint8_t v___x_3380_; 
v___x_3379_ = lean_array_get_size(v_edited_3372_);
v___x_3380_ = lean_nat_dec_lt(v_i_3373_, v___x_3379_);
if (v___x_3380_ == 0)
{
size_t v_sz_3381_; size_t v___x_3382_; lean_object* v___x_3383_; 
lean_dec_ref(v_edited_3372_);
v_sz_3381_ = lean_array_size(v_original_3371_);
v___x_3382_ = ((size_t)0ULL);
v___x_3383_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(v_sz_3381_, v___x_3382_, v_original_3371_);
return v___x_3383_;
}
else
{
lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v_ds_3386_; lean_object* v___x_3387_; size_t v_sz_3388_; size_t v___x_3389_; lean_object* v___x_3390_; lean_object* v_snd_3391_; lean_object* v_fst_3392_; lean_object* v_fst_3393_; lean_object* v_snd_3394_; lean_object* v___x_3396_; uint8_t v_isShared_3397_; uint8_t v_isSharedCheck_3413_; 
lean_inc_ref(v_original_3371_);
v___x_3384_ = l_Array_toSubarray___redArg(v_original_3371_, v_i_3373_, v___x_3374_);
lean_inc_ref(v_edited_3372_);
v___x_3385_ = l_Array_toSubarray___redArg(v_edited_3372_, v_i_3373_, v___x_3379_);
v_ds_3386_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v___x_3384_, v___x_3385_);
v___x_3387_ = ((lean_object*)(l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__2));
v_sz_3388_ = lean_array_size(v_ds_3386_);
v___x_3389_ = ((size_t)0ULL);
v___x_3390_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(v___x_3379_, v_edited_3372_, v___x_3374_, v_original_3371_, v_ds_3386_, v_sz_3388_, v___x_3389_, v___x_3387_);
lean_dec_ref(v_ds_3386_);
v_snd_3391_ = lean_ctor_get(v___x_3390_, 1);
lean_inc(v_snd_3391_);
v_fst_3392_ = lean_ctor_get(v___x_3390_, 0);
lean_inc(v_fst_3392_);
lean_dec_ref(v___x_3390_);
v_fst_3393_ = lean_ctor_get(v_snd_3391_, 0);
v_snd_3394_ = lean_ctor_get(v_snd_3391_, 1);
v_isSharedCheck_3413_ = !lean_is_exclusive(v_snd_3391_);
if (v_isSharedCheck_3413_ == 0)
{
v___x_3396_ = v_snd_3391_;
v_isShared_3397_ = v_isSharedCheck_3413_;
goto v_resetjp_3395_;
}
else
{
lean_inc(v_snd_3394_);
lean_inc(v_fst_3393_);
lean_dec(v_snd_3391_);
v___x_3396_ = lean_box(0);
v_isShared_3397_ = v_isSharedCheck_3413_;
goto v_resetjp_3395_;
}
v_resetjp_3395_:
{
lean_object* v___x_3399_; 
if (v_isShared_3397_ == 0)
{
lean_ctor_set(v___x_3396_, 1, v_fst_3393_);
lean_ctor_set(v___x_3396_, 0, v_fst_3392_);
v___x_3399_ = v___x_3396_;
goto v_reusejp_3398_;
}
else
{
lean_object* v_reuseFailAlloc_3412_; 
v_reuseFailAlloc_3412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3412_, 0, v_fst_3392_);
lean_ctor_set(v_reuseFailAlloc_3412_, 1, v_fst_3393_);
v___x_3399_ = v_reuseFailAlloc_3412_;
goto v_reusejp_3398_;
}
v_reusejp_3398_:
{
lean_object* v___x_3400_; lean_object* v_fst_3401_; lean_object* v___x_3403_; uint8_t v_isShared_3404_; uint8_t v_isSharedCheck_3410_; 
v___x_3400_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_3374_, v_original_3371_, v___x_3399_);
lean_dec_ref(v_original_3371_);
v_fst_3401_ = lean_ctor_get(v___x_3400_, 0);
v_isSharedCheck_3410_ = !lean_is_exclusive(v___x_3400_);
if (v_isSharedCheck_3410_ == 0)
{
lean_object* v_unused_3411_; 
v_unused_3411_ = lean_ctor_get(v___x_3400_, 1);
lean_dec(v_unused_3411_);
v___x_3403_ = v___x_3400_;
v_isShared_3404_ = v_isSharedCheck_3410_;
goto v_resetjp_3402_;
}
else
{
lean_inc(v_fst_3401_);
lean_dec(v___x_3400_);
v___x_3403_ = lean_box(0);
v_isShared_3404_ = v_isSharedCheck_3410_;
goto v_resetjp_3402_;
}
v_resetjp_3402_:
{
lean_object* v___x_3406_; 
if (v_isShared_3404_ == 0)
{
lean_ctor_set(v___x_3403_, 1, v_snd_3394_);
v___x_3406_ = v___x_3403_;
goto v_reusejp_3405_;
}
else
{
lean_object* v_reuseFailAlloc_3409_; 
v_reuseFailAlloc_3409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3409_, 0, v_fst_3401_);
lean_ctor_set(v_reuseFailAlloc_3409_, 1, v_snd_3394_);
v___x_3406_ = v_reuseFailAlloc_3409_;
goto v_reusejp_3405_;
}
v_reusejp_3405_:
{
lean_object* v___x_3407_; lean_object* v_fst_3408_; 
v___x_3407_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_3379_, v_edited_3372_, v___x_3406_);
lean_dec_ref(v_edited_3372_);
v_fst_3408_ = lean_ctor_get(v___x_3407_, 0);
lean_inc(v_fst_3408_);
lean_dec_ref(v___x_3407_);
return v_fst_3408_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(lean_object* v___y_3414_, lean_object* v_x_3415_, lean_object* v_x_3416_){
_start:
{
if (!lean_is_scalar(v_x_3415_))
{
lean_object* v_head_3420_; lean_object* v_tail_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3430_; 
v_head_3420_ = lean_ctor_get(v_x_3415_, 0);
v_tail_3421_ = lean_ctor_get(v_x_3415_, 1);
v_isSharedCheck_3430_ = !lean_is_exclusive(v_x_3415_);
if (v_isSharedCheck_3430_ == 0)
{
v___x_3423_ = v_x_3415_;
v_isShared_3424_ = v_isSharedCheck_3430_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_tail_3421_);
lean_inc(v_head_3420_);
lean_dec(v_x_3415_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3430_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3425_; lean_object* v___x_3427_; 
v___x_3425_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString(v_head_3420_, v___y_3414_);
if (v_isShared_3424_ == 0)
{
lean_ctor_set(v___x_3423_, 1, v_x_3416_);
lean_ctor_set(v___x_3423_, 0, v___x_3425_);
v___x_3427_ = v___x_3423_;
goto v_reusejp_3426_;
}
else
{
lean_object* v_reuseFailAlloc_3429_; 
v_reuseFailAlloc_3429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3429_, 0, v___x_3425_);
lean_ctor_set(v_reuseFailAlloc_3429_, 1, v_x_3416_);
v___x_3427_ = v_reuseFailAlloc_3429_;
goto v_reusejp_3426_;
}
v_reusejp_3426_:
{
v_x_3415_ = v_tail_3421_;
v_x_3416_ = v___x_3427_;
goto _start;
}
}
}
else
{
lean_object* v___x_3418_; lean_object* v___x_3419_; 
v___x_3418_ = l_List_reverse___redArg(v_x_3416_);
v___x_3419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3418_);
return v___x_3419_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg___boxed(lean_object* v___y_3431_, lean_object* v_x_3432_, lean_object* v_x_3433_, lean_object* v___y_3434_){
_start:
{
lean_object* v_res_3435_; 
v_res_3435_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3431_, v_x_3432_, v_x_3433_);
lean_dec(v___y_3431_);
return v_res_3435_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3(void){
_start:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; 
v___x_3441_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__2));
v___x_3442_ = l_Lean_stringToMessageData(v___x_3441_);
return v___x_3442_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5(void){
_start:
{
lean_object* v___x_3444_; lean_object* v___x_3445_; 
v___x_3444_ = l_Lean_MessageLog_empty;
v___x_3445_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3445_, 0, v___x_3444_);
lean_ctor_set(v___x_3445_, 1, v___x_3444_);
return v___x_3445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs(lean_object* v_x_3452_, lean_object* v_a_3453_, lean_object* v_a_3454_){
_start:
{
lean_object* v___x_3456_; uint8_t v___x_3457_; 
v___x_3456_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1));
lean_inc(v_x_3452_);
v___x_3457_ = l_Lean_Syntax_isOfKind(v_x_3452_, v___x_3456_);
if (v___x_3457_ == 0)
{
lean_object* v___x_3458_; 
lean_dec(v_x_3452_);
v___x_3458_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_3458_;
}
else
{
lean_object* v___x_3459_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3492_; lean_object* v___y_3493_; lean_object* v___y_3494_; lean_object* v___y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; uint8_t v___y_3500_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; uint8_t v___y_3569_; uint8_t v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; uint8_t v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3610_; lean_object* v___y_3611_; lean_object* v___y_3670_; lean_object* v___y_3671_; lean_object* v___y_3672_; lean_object* v___y_3673_; lean_object* v___y_3674_; lean_object* v___y_3675_; lean_object* v_dc_x3f_3689_; lean_object* v___y_3690_; lean_object* v___y_3691_; lean_object* v___x_3708_; lean_object* v___x_3709_; uint8_t v___x_3710_; 
v___x_3459_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_3708_ = lean_unsigned_to_nat(0u);
v___x_3709_ = l_Lean_Syntax_getArg(v_x_3452_, v___x_3708_);
v___x_3710_ = l_Lean_Syntax_isNone(v___x_3709_);
if (v___x_3710_ == 0)
{
lean_object* v___x_3711_; uint8_t v___x_3712_; 
v___x_3711_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3709_);
v___x_3712_ = l_Lean_Syntax_matchesNull(v___x_3709_, v___x_3711_);
if (v___x_3712_ == 0)
{
lean_object* v___x_3713_; 
lean_dec(v___x_3709_);
lean_dec(v_x_3452_);
v___x_3713_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_3713_;
}
else
{
lean_object* v_dc_x3f_3714_; lean_object* v___x_3715_; uint8_t v___x_3716_; 
v_dc_x3f_3714_ = l_Lean_Syntax_getArg(v___x_3709_, v___x_3708_);
lean_dec(v___x_3709_);
v___x_3715_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7));
lean_inc(v_dc_x3f_3714_);
v___x_3716_ = l_Lean_Syntax_isOfKind(v_dc_x3f_3714_, v___x_3715_);
if (v___x_3716_ == 0)
{
lean_object* v___x_3717_; 
lean_dec(v_dc_x3f_3714_);
lean_dec(v_x_3452_);
v___x_3717_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_3717_;
}
else
{
lean_object* v___x_3718_; 
v___x_3718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3718_, 0, v_dc_x3f_3714_);
v_dc_x3f_3689_ = v___x_3718_;
v___y_3690_ = v_a_3453_;
v___y_3691_ = v_a_3454_;
goto v___jp_3688_;
}
}
}
else
{
lean_object* v___x_3719_; 
lean_dec(v___x_3709_);
v___x_3719_ = lean_box(0);
v_dc_x3f_3689_ = v___x_3719_;
v___y_3690_ = v_a_3453_;
v___y_3691_ = v_a_3454_;
goto v___jp_3688_;
}
v___jp_3460_:
{
lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; 
v___x_3466_ = lean_obj_once(&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3, &l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3_once, _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3);
v___x_3467_ = l_Lean_stringToMessageData(v___y_3465_);
v___x_3468_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3468_, 0, v___x_3466_);
lean_ctor_set(v___x_3468_, 1, v___x_3467_);
v___x_3469_ = l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(v___y_3463_, v___x_3468_, v___y_3462_, v___y_3461_);
lean_dec(v___y_3463_);
if (lean_ptr_tag(v___x_3469_) == 0)
{
lean_object* v___x_3471_; uint8_t v_isShared_3472_; uint8_t v_isSharedCheck_3489_; 
v_isSharedCheck_3489_ = !lean_is_exclusive(v___x_3469_);
if (v_isSharedCheck_3489_ == 0)
{
lean_object* v_unused_3490_; 
v_unused_3490_ = lean_ctor_get(v___x_3469_, 0);
lean_dec(v_unused_3490_);
v___x_3471_ = v___x_3469_;
v_isShared_3472_ = v_isSharedCheck_3489_;
goto v_resetjp_3470_;
}
else
{
lean_dec(v___x_3469_);
v___x_3471_ = lean_box(0);
v_isShared_3472_ = v_isSharedCheck_3489_;
goto v_resetjp_3470_;
}
v_resetjp_3470_:
{
lean_object* v___x_3473_; 
v___x_3473_ = l_Lean_Elab_Command_getRef___redArg(v___y_3462_);
if (lean_ptr_tag(v___x_3473_) == 0)
{
lean_object* v_a_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3478_; 
v_a_3474_ = lean_ctor_get(v___x_3473_, 0);
lean_inc(v_a_3474_);
lean_dec_ref_known(v___x_3473_, 1);
v___x_3475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3475_, 0, v___x_3459_);
lean_ctor_set(v___x_3475_, 1, v___y_3464_);
v___x_3476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3476_, 0, v_a_3474_);
lean_ctor_set(v___x_3476_, 1, v___x_3475_);
if (v_isShared_3472_ == 0)
{
lean_ctor_set_tag(v___x_3471_, 10);
lean_ctor_set(v___x_3471_, 0, v___x_3476_);
v___x_3478_ = v___x_3471_;
goto v_reusejp_3477_;
}
else
{
lean_object* v_reuseFailAlloc_3480_; 
v_reuseFailAlloc_3480_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3480_, 0, v___x_3476_);
v___x_3478_ = v_reuseFailAlloc_3480_;
goto v_reusejp_3477_;
}
v_reusejp_3477_:
{
lean_object* v___x_3479_; 
v___x_3479_ = l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(v___x_3478_, v___y_3462_, v___y_3461_);
return v___x_3479_;
}
}
else
{
lean_object* v_a_3481_; lean_object* v___x_3483_; uint8_t v_isShared_3484_; uint8_t v_isSharedCheck_3488_; 
lean_del_object(v___x_3471_);
lean_dec_ref(v___y_3464_);
v_a_3481_ = lean_ctor_get(v___x_3473_, 0);
v_isSharedCheck_3488_ = !lean_is_exclusive(v___x_3473_);
if (v_isSharedCheck_3488_ == 0)
{
v___x_3483_ = v___x_3473_;
v_isShared_3484_ = v_isSharedCheck_3488_;
goto v_resetjp_3482_;
}
else
{
lean_inc(v_a_3481_);
lean_dec(v___x_3473_);
v___x_3483_ = lean_box(0);
v_isShared_3484_ = v_isSharedCheck_3488_;
goto v_resetjp_3482_;
}
v_resetjp_3482_:
{
lean_object* v___x_3486_; 
if (v_isShared_3484_ == 0)
{
v___x_3486_ = v___x_3483_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3487_; 
v_reuseFailAlloc_3487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3487_, 0, v_a_3481_);
v___x_3486_ = v_reuseFailAlloc_3487_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
return v___x_3486_;
}
}
}
}
}
else
{
lean_dec_ref(v___y_3464_);
return v___x_3469_;
}
}
v___jp_3491_:
{
if (v___y_3500_ == 0)
{
lean_object* v___x_3501_; lean_object* v_env_3502_; lean_object* v_scopes_3503_; lean_object* v_usedQuotCtxts_3504_; lean_object* v_nextMacroScope_3505_; lean_object* v_maxRecDepth_3506_; lean_object* v_ngen_3507_; lean_object* v_auxDeclNGen_3508_; lean_object* v_infoState_3509_; lean_object* v_traceState_3510_; lean_object* v_snapshotTasks_3511_; lean_object* v_prevLinterStates_3512_; lean_object* v_codeQualityEntryTasks_3513_; lean_object* v___x_3515_; uint8_t v_isShared_3516_; uint8_t v_isSharedCheck_3538_; 
lean_dec(v___y_3493_);
v___x_3501_ = lean_st_ref_take(v___y_3492_);
v_env_3502_ = lean_ctor_get(v___x_3501_, 0);
v_scopes_3503_ = lean_ctor_get(v___x_3501_, 2);
v_usedQuotCtxts_3504_ = lean_ctor_get(v___x_3501_, 3);
v_nextMacroScope_3505_ = lean_ctor_get(v___x_3501_, 4);
v_maxRecDepth_3506_ = lean_ctor_get(v___x_3501_, 5);
v_ngen_3507_ = lean_ctor_get(v___x_3501_, 6);
v_auxDeclNGen_3508_ = lean_ctor_get(v___x_3501_, 7);
v_infoState_3509_ = lean_ctor_get(v___x_3501_, 8);
v_traceState_3510_ = lean_ctor_get(v___x_3501_, 9);
v_snapshotTasks_3511_ = lean_ctor_get(v___x_3501_, 10);
v_prevLinterStates_3512_ = lean_ctor_get(v___x_3501_, 11);
v_codeQualityEntryTasks_3513_ = lean_ctor_get(v___x_3501_, 12);
v_isSharedCheck_3538_ = !lean_is_exclusive(v___x_3501_);
if (v_isSharedCheck_3538_ == 0)
{
lean_object* v_unused_3539_; 
v_unused_3539_ = lean_ctor_get(v___x_3501_, 1);
lean_dec(v_unused_3539_);
v___x_3515_ = v___x_3501_;
v_isShared_3516_ = v_isSharedCheck_3538_;
goto v_resetjp_3514_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3513_);
lean_inc(v_prevLinterStates_3512_);
lean_inc(v_snapshotTasks_3511_);
lean_inc(v_traceState_3510_);
lean_inc(v_infoState_3509_);
lean_inc(v_auxDeclNGen_3508_);
lean_inc(v_ngen_3507_);
lean_inc(v_maxRecDepth_3506_);
lean_inc(v_nextMacroScope_3505_);
lean_inc(v_usedQuotCtxts_3504_);
lean_inc(v_scopes_3503_);
lean_inc(v_env_3502_);
lean_dec(v___x_3501_);
v___x_3515_ = lean_box(0);
v_isShared_3516_ = v_isSharedCheck_3538_;
goto v_resetjp_3514_;
}
v_resetjp_3514_:
{
lean_object* v___x_3518_; 
if (v_isShared_3516_ == 0)
{
lean_ctor_set(v___x_3515_, 1, v___y_3498_);
v___x_3518_ = v___x_3515_;
goto v_reusejp_3517_;
}
else
{
lean_object* v_reuseFailAlloc_3537_; 
v_reuseFailAlloc_3537_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3537_, 0, v_env_3502_);
lean_ctor_set(v_reuseFailAlloc_3537_, 1, v___y_3498_);
lean_ctor_set(v_reuseFailAlloc_3537_, 2, v_scopes_3503_);
lean_ctor_set(v_reuseFailAlloc_3537_, 3, v_usedQuotCtxts_3504_);
lean_ctor_set(v_reuseFailAlloc_3537_, 4, v_nextMacroScope_3505_);
lean_ctor_set(v_reuseFailAlloc_3537_, 5, v_maxRecDepth_3506_);
lean_ctor_set(v_reuseFailAlloc_3537_, 6, v_ngen_3507_);
lean_ctor_set(v_reuseFailAlloc_3537_, 7, v_auxDeclNGen_3508_);
lean_ctor_set(v_reuseFailAlloc_3537_, 8, v_infoState_3509_);
lean_ctor_set(v_reuseFailAlloc_3537_, 9, v_traceState_3510_);
lean_ctor_set(v_reuseFailAlloc_3537_, 10, v_snapshotTasks_3511_);
lean_ctor_set(v_reuseFailAlloc_3537_, 11, v_prevLinterStates_3512_);
lean_ctor_set(v_reuseFailAlloc_3537_, 12, v_codeQualityEntryTasks_3513_);
v___x_3518_ = v_reuseFailAlloc_3537_;
goto v_reusejp_3517_;
}
v_reusejp_3517_:
{
lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v_scopes_3522_; lean_object* v___x_3523_; lean_object* v_opts_3524_; lean_object* v___x_3525_; uint8_t v___x_3526_; 
v___x_3519_ = lean_st_ref_put(v___y_3492_, v___x_3518_);
v___x_3520_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3521_ = lean_st_ref_get(v___y_3492_);
v_scopes_3522_ = lean_ctor_get(v___x_3521_, 2);
lean_inc(v_scopes_3522_);
lean_dec(v___x_3521_);
v___x_3523_ = l_List_head_x21___redArg(v___x_3520_, v_scopes_3522_);
lean_dec(v_scopes_3522_);
v_opts_3524_ = lean_ctor_get(v___x_3523_, 1);
lean_inc_ref(v_opts_3524_);
lean_dec(v___x_3523_);
v___x_3525_ = l_Lean_guard__msgs_diff;
v___x_3526_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_3524_, v___x_3525_);
lean_dec_ref(v_opts_3524_);
if (v___x_3526_ == 0)
{
lean_dec(v___y_3497_);
lean_dec_ref(v___y_3494_);
lean_inc_ref(v___y_3499_);
v___y_3461_ = v___y_3492_;
v___y_3462_ = v___y_3495_;
v___y_3463_ = v___y_3496_;
v___y_3464_ = v___y_3499_;
v___y_3465_ = v___y_3499_;
goto v___jp_3460_;
}
else
{
lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3527_ = lean_string_utf8_byte_size(v___y_3494_);
lean_inc(v___y_3497_);
lean_inc_ref(v___y_3494_);
v___x_3528_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3528_, 0, v___y_3494_);
lean_ctor_set(v___x_3528_, 1, v___y_3497_);
lean_ctor_set(v___x_3528_, 2, v___x_3527_);
v___x_3529_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0);
v___x_3530_ = lean_mk_empty_array_with_capacity(v___y_3497_);
lean_inc_ref(v___x_3530_);
v___x_3531_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___y_3494_, v___x_3528_, v___x_3527_, v___x_3529_, v___x_3530_);
lean_dec_ref_known(v___x_3528_, 3);
v___x_3532_ = lean_string_utf8_byte_size(v___y_3499_);
lean_inc_ref_n(v___y_3499_, 2);
v___x_3533_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3533_, 0, v___y_3499_);
lean_ctor_set(v___x_3533_, 1, v___y_3497_);
lean_ctor_set(v___x_3533_, 2, v___x_3532_);
v___x_3534_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___y_3499_, v___x_3533_, v___x_3532_, v___x_3529_, v___x_3530_);
lean_dec_ref_known(v___x_3533_, 3);
v___x_3535_ = l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7(v___x_3531_, v___x_3534_);
v___x_3536_ = l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(v___x_3535_);
lean_dec_ref(v___x_3535_);
v___y_3461_ = v___y_3492_;
v___y_3462_ = v___y_3495_;
v___y_3463_ = v___y_3496_;
v___y_3464_ = v___y_3499_;
v___y_3465_ = v___x_3536_;
goto v___jp_3460_;
}
}
}
}
else
{
lean_object* v___x_3540_; lean_object* v_env_3541_; lean_object* v_scopes_3542_; lean_object* v_usedQuotCtxts_3543_; lean_object* v_nextMacroScope_3544_; lean_object* v_maxRecDepth_3545_; lean_object* v_ngen_3546_; lean_object* v_auxDeclNGen_3547_; lean_object* v_infoState_3548_; lean_object* v_traceState_3549_; lean_object* v_snapshotTasks_3550_; lean_object* v_prevLinterStates_3551_; lean_object* v_codeQualityEntryTasks_3552_; lean_object* v___x_3554_; uint8_t v_isShared_3555_; uint8_t v_isSharedCheck_3562_; 
lean_dec_ref(v___y_3499_);
lean_dec_ref(v___y_3498_);
lean_dec(v___y_3497_);
lean_dec(v___y_3496_);
lean_dec_ref(v___y_3494_);
v___x_3540_ = lean_st_ref_take(v___y_3492_);
v_env_3541_ = lean_ctor_get(v___x_3540_, 0);
v_scopes_3542_ = lean_ctor_get(v___x_3540_, 2);
v_usedQuotCtxts_3543_ = lean_ctor_get(v___x_3540_, 3);
v_nextMacroScope_3544_ = lean_ctor_get(v___x_3540_, 4);
v_maxRecDepth_3545_ = lean_ctor_get(v___x_3540_, 5);
v_ngen_3546_ = lean_ctor_get(v___x_3540_, 6);
v_auxDeclNGen_3547_ = lean_ctor_get(v___x_3540_, 7);
v_infoState_3548_ = lean_ctor_get(v___x_3540_, 8);
v_traceState_3549_ = lean_ctor_get(v___x_3540_, 9);
v_snapshotTasks_3550_ = lean_ctor_get(v___x_3540_, 10);
v_prevLinterStates_3551_ = lean_ctor_get(v___x_3540_, 11);
v_codeQualityEntryTasks_3552_ = lean_ctor_get(v___x_3540_, 12);
v_isSharedCheck_3562_ = !lean_is_exclusive(v___x_3540_);
if (v_isSharedCheck_3562_ == 0)
{
lean_object* v_unused_3563_; 
v_unused_3563_ = lean_ctor_get(v___x_3540_, 1);
lean_dec(v_unused_3563_);
v___x_3554_ = v___x_3540_;
v_isShared_3555_ = v_isSharedCheck_3562_;
goto v_resetjp_3553_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3552_);
lean_inc(v_prevLinterStates_3551_);
lean_inc(v_snapshotTasks_3550_);
lean_inc(v_traceState_3549_);
lean_inc(v_infoState_3548_);
lean_inc(v_auxDeclNGen_3547_);
lean_inc(v_ngen_3546_);
lean_inc(v_maxRecDepth_3545_);
lean_inc(v_nextMacroScope_3544_);
lean_inc(v_usedQuotCtxts_3543_);
lean_inc(v_scopes_3542_);
lean_inc(v_env_3541_);
lean_dec(v___x_3540_);
v___x_3554_ = lean_box(0);
v_isShared_3555_ = v_isSharedCheck_3562_;
goto v_resetjp_3553_;
}
v_resetjp_3553_:
{
lean_object* v___x_3556_; lean_object* v___x_3558_; 
v___x_3556_ = lean_box(0);
if (v_isShared_3555_ == 0)
{
lean_ctor_set(v___x_3554_, 1, v___y_3493_);
v___x_3558_ = v___x_3554_;
goto v_reusejp_3557_;
}
else
{
lean_object* v_reuseFailAlloc_3561_; 
v_reuseFailAlloc_3561_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3561_, 0, v_env_3541_);
lean_ctor_set(v_reuseFailAlloc_3561_, 1, v___y_3493_);
lean_ctor_set(v_reuseFailAlloc_3561_, 2, v_scopes_3542_);
lean_ctor_set(v_reuseFailAlloc_3561_, 3, v_usedQuotCtxts_3543_);
lean_ctor_set(v_reuseFailAlloc_3561_, 4, v_nextMacroScope_3544_);
lean_ctor_set(v_reuseFailAlloc_3561_, 5, v_maxRecDepth_3545_);
lean_ctor_set(v_reuseFailAlloc_3561_, 6, v_ngen_3546_);
lean_ctor_set(v_reuseFailAlloc_3561_, 7, v_auxDeclNGen_3547_);
lean_ctor_set(v_reuseFailAlloc_3561_, 8, v_infoState_3548_);
lean_ctor_set(v_reuseFailAlloc_3561_, 9, v_traceState_3549_);
lean_ctor_set(v_reuseFailAlloc_3561_, 10, v_snapshotTasks_3550_);
lean_ctor_set(v_reuseFailAlloc_3561_, 11, v_prevLinterStates_3551_);
lean_ctor_set(v_reuseFailAlloc_3561_, 12, v_codeQualityEntryTasks_3552_);
v___x_3558_ = v_reuseFailAlloc_3561_;
goto v_reusejp_3557_;
}
v_reusejp_3557_:
{
lean_object* v___x_3559_; lean_object* v___x_3560_; 
v___x_3559_ = lean_st_ref_put(v___y_3492_, v___x_3558_);
v___x_3560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3560_, 0, v___x_3556_);
return v___x_3560_;
}
}
}
}
v___jp_3564_:
{
lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v_a_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v_str_3587_; lean_object* v_startInclusive_3588_; lean_object* v_endExclusive_3589_; lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3604_; 
v___x_3577_ = l_Lean_MessageLog_toList(v___y_3575_);
lean_dec(v___y_3575_);
v___x_3578_ = lean_box(0);
v___x_3579_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3576_, v___x_3577_, v___x_3578_);
lean_dec(v___y_3576_);
v_a_3580_ = lean_ctor_get(v___x_3579_, 0);
lean_inc(v_a_3580_);
lean_dec_ref(v___x_3579_);
v___x_3581_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(v___y_3569_, v_a_3580_);
v___x_3582_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__4));
v___x_3583_ = l_String_intercalate(v___x_3582_, v___x_3581_);
v___x_3584_ = lean_string_utf8_byte_size(v___x_3583_);
lean_inc(v___y_3572_);
v___x_3585_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3585_, 0, v___x_3583_);
lean_ctor_set(v___x_3585_, 1, v___y_3572_);
lean_ctor_set(v___x_3585_, 2, v___x_3584_);
v___x_3586_ = l_String_Slice_trimAscii(v___x_3585_);
v_str_3587_ = lean_ctor_get(v___x_3586_, 0);
v_startInclusive_3588_ = lean_ctor_get(v___x_3586_, 1);
v_endExclusive_3589_ = lean_ctor_get(v___x_3586_, 2);
v_isSharedCheck_3604_ = !lean_is_exclusive(v___x_3586_);
if (v_isSharedCheck_3604_ == 0)
{
v___x_3591_ = v___x_3586_;
v_isShared_3592_ = v_isSharedCheck_3604_;
goto v_resetjp_3590_;
}
else
{
lean_inc(v_endExclusive_3589_);
lean_inc(v_startInclusive_3588_);
lean_inc(v_str_3587_);
lean_dec(v___x_3586_);
v___x_3591_ = lean_box(0);
v_isShared_3592_ = v_isSharedCheck_3604_;
goto v_resetjp_3590_;
}
v_resetjp_3590_:
{
lean_object* v___x_3593_; 
v___x_3593_ = lean_string_utf8_extract_fast(v_str_3587_, v_startInclusive_3588_, v_endExclusive_3589_);
lean_dec(v_endExclusive_3589_);
lean_dec(v_startInclusive_3588_);
lean_dec_ref(v_str_3587_);
if (v___y_3570_ == 0)
{
lean_object* v___x_3594_; lean_object* v___x_3595_; uint8_t v___x_3596_; 
lean_del_object(v___x_3591_);
lean_inc_ref(v___y_3567_);
v___x_3594_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3573_, v___y_3567_);
lean_inc_ref(v___x_3593_);
v___x_3595_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3573_, v___x_3593_);
v___x_3596_ = lean_string_dec_eq(v___x_3594_, v___x_3595_);
lean_dec_ref(v___x_3595_);
lean_dec_ref(v___x_3594_);
v___y_3492_ = v___y_3565_;
v___y_3493_ = v___y_3566_;
v___y_3494_ = v___y_3567_;
v___y_3495_ = v___y_3568_;
v___y_3496_ = v___y_3571_;
v___y_3497_ = v___y_3572_;
v___y_3498_ = v___y_3574_;
v___y_3499_ = v___x_3593_;
v___y_3500_ = v___x_3596_;
goto v___jp_3491_;
}
else
{
lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3601_; 
lean_inc_ref(v___x_3593_);
v___x_3597_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3573_, v___x_3593_);
lean_inc_ref(v___y_3567_);
v___x_3598_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3573_, v___y_3567_);
v___x_3599_ = lean_string_utf8_byte_size(v___x_3597_);
lean_inc(v___y_3572_);
if (v_isShared_3592_ == 0)
{
lean_ctor_set(v___x_3591_, 2, v___x_3599_);
lean_ctor_set(v___x_3591_, 1, v___y_3572_);
lean_ctor_set(v___x_3591_, 0, v___x_3597_);
v___x_3601_ = v___x_3591_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v___x_3597_);
lean_ctor_set(v_reuseFailAlloc_3603_, 1, v___y_3572_);
lean_ctor_set(v_reuseFailAlloc_3603_, 2, v___x_3599_);
v___x_3601_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
uint8_t v___x_3602_; 
v___x_3602_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(v___x_3598_, v___x_3601_);
lean_dec_ref(v___x_3601_);
v___y_3492_ = v___y_3565_;
v___y_3493_ = v___y_3566_;
v___y_3494_ = v___y_3567_;
v___y_3495_ = v___y_3568_;
v___y_3496_ = v___y_3571_;
v___y_3497_ = v___y_3572_;
v___y_3498_ = v___y_3574_;
v___y_3499_ = v___x_3593_;
v___y_3500_ = v___x_3602_;
goto v___jp_3491_;
}
}
}
}
v___jp_3605_:
{
lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v_str_3616_; lean_object* v_startInclusive_3617_; lean_object* v_endExclusive_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3612_ = lean_unsigned_to_nat(0u);
v___x_3613_ = lean_string_utf8_byte_size(v___y_3611_);
v___x_3614_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3614_, 0, v___y_3611_);
lean_ctor_set(v___x_3614_, 1, v___x_3612_);
lean_ctor_set(v___x_3614_, 2, v___x_3613_);
v___x_3615_ = l_String_Slice_trimAscii(v___x_3614_);
v_str_3616_ = lean_ctor_get(v___x_3615_, 0);
lean_inc_ref(v_str_3616_);
v_startInclusive_3617_ = lean_ctor_get(v___x_3615_, 1);
lean_inc(v_startInclusive_3617_);
v_endExclusive_3618_ = lean_ctor_get(v___x_3615_, 2);
lean_inc(v_endExclusive_3618_);
lean_dec_ref(v___x_3615_);
v___x_3619_ = lean_string_utf8_extract_fast(v_str_3616_, v_startInclusive_3617_, v_endExclusive_3618_);
lean_dec(v_endExclusive_3618_);
lean_dec(v_startInclusive_3617_);
lean_dec_ref(v_str_3616_);
v___x_3620_ = l_Lean_Elab_Tactic_GuardMsgs_removeTrailingWhitespaceMarker(v___x_3619_);
v___x_3621_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(v___y_3606_, v___y_3609_, v___y_3607_);
if (lean_ptr_tag(v___x_3621_) == 0)
{
lean_object* v_a_3622_; lean_object* v_filterFn_3623_; uint8_t v_whitespace_3624_; uint8_t v_ordering_3625_; uint8_t v_reportPositions_3626_; uint8_t v_substring_3627_; lean_object* v___x_3628_; 
v_a_3622_ = lean_ctor_get(v___x_3621_, 0);
lean_inc(v_a_3622_);
lean_dec_ref_known(v___x_3621_, 1);
v_filterFn_3623_ = lean_ctor_get(v_a_3622_, 0);
lean_inc_ref(v_filterFn_3623_);
v_whitespace_3624_ = lean_ctor_get_uint8(v_a_3622_, sizeof(void*)*1);
v_ordering_3625_ = lean_ctor_get_uint8(v_a_3622_, sizeof(void*)*1 + 1);
v_reportPositions_3626_ = lean_ctor_get_uint8(v_a_3622_, sizeof(void*)*1 + 2);
v_substring_3627_ = lean_ctor_get_uint8(v_a_3622_, sizeof(void*)*1 + 3);
lean_dec(v_a_3622_);
v___x_3628_ = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v___y_3608_, v___y_3609_, v___y_3607_);
if (lean_ptr_tag(v___x_3628_) == 0)
{
lean_object* v_a_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v_a_3633_; 
v_a_3629_ = lean_ctor_get(v___x_3628_, 0);
lean_inc(v_a_3629_);
lean_dec_ref_known(v___x_3628_, 1);
v___x_3630_ = l_Lean_MessageLog_toList(v_a_3629_);
v___x_3631_ = lean_obj_once(&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5, &l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5_once, _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5);
v___x_3632_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_3623_, v___x_3630_, v___x_3631_);
lean_dec(v___x_3630_);
v_a_3633_ = lean_ctor_get(v___x_3632_, 0);
lean_inc(v_a_3633_);
lean_dec_ref(v___x_3632_);
if (v_reportPositions_3626_ == 0)
{
lean_object* v_fst_3634_; lean_object* v_snd_3635_; lean_object* v___x_3636_; 
v_fst_3634_ = lean_ctor_get(v_a_3633_, 0);
lean_inc(v_fst_3634_);
v_snd_3635_ = lean_ctor_get(v_a_3633_, 1);
lean_inc(v_snd_3635_);
lean_dec(v_a_3633_);
v___x_3636_ = lean_box(0);
v___y_3565_ = v___y_3607_;
v___y_3566_ = v_snd_3635_;
v___y_3567_ = v___x_3620_;
v___y_3568_ = v___y_3609_;
v___y_3569_ = v_ordering_3625_;
v___y_3570_ = v_substring_3627_;
v___y_3571_ = v___y_3610_;
v___y_3572_ = v___x_3612_;
v___y_3573_ = v_whitespace_3624_;
v___y_3574_ = v_a_3629_;
v___y_3575_ = v_fst_3634_;
v___y_3576_ = v___x_3636_;
goto v___jp_3564_;
}
else
{
lean_object* v_fst_3637_; lean_object* v_snd_3638_; uint8_t v___x_3639_; lean_object* v___x_3640_; 
v_fst_3637_ = lean_ctor_get(v_a_3633_, 0);
lean_inc(v_fst_3637_);
v_snd_3638_ = lean_ctor_get(v_a_3633_, 1);
lean_inc(v_snd_3638_);
lean_dec(v_a_3633_);
v___x_3639_ = 0;
v___x_3640_ = l_Lean_Syntax_getPos_x3f(v___y_3610_, v___x_3639_);
if (!lean_is_scalar(v___x_3640_))
{
lean_object* v_val_3642_; lean_object* v___x_3644_; uint8_t v_isShared_3645_; uint8_t v_isSharedCheck_3652_; 
v_val_3642_ = lean_ctor_get(v___x_3640_, 0);
v_isSharedCheck_3652_ = !lean_is_exclusive(v___x_3640_);
if (v_isSharedCheck_3652_ == 0)
{
v___x_3644_ = v___x_3640_;
v_isShared_3645_ = v_isSharedCheck_3652_;
goto v_resetjp_3643_;
}
else
{
lean_inc(v_val_3642_);
lean_dec(v___x_3640_);
v___x_3644_ = lean_box(0);
v_isShared_3645_ = v_isSharedCheck_3652_;
goto v_resetjp_3643_;
}
v_resetjp_3643_:
{
lean_object* v_fileMap_3646_; lean_object* v___x_3647_; lean_object* v_line_3648_; lean_object* v___x_3650_; 
v_fileMap_3646_ = lean_ctor_get(v___y_3609_, 1);
lean_inc_ref(v_fileMap_3646_);
v___x_3647_ = l_Lean_FileMap_toPosition(v_fileMap_3646_, v_val_3642_);
lean_dec(v_val_3642_);
v_line_3648_ = lean_ctor_get(v___x_3647_, 0);
lean_inc(v_line_3648_);
lean_dec_ref(v___x_3647_);
if (v_isShared_3645_ == 0)
{
lean_ctor_set(v___x_3644_, 0, v_line_3648_);
v___x_3650_ = v___x_3644_;
goto v_reusejp_3649_;
}
else
{
lean_object* v_reuseFailAlloc_3651_; 
v_reuseFailAlloc_3651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3651_, 0, v_line_3648_);
v___x_3650_ = v_reuseFailAlloc_3651_;
goto v_reusejp_3649_;
}
v_reusejp_3649_:
{
v___y_3565_ = v___y_3607_;
v___y_3566_ = v_snd_3638_;
v___y_3567_ = v___x_3620_;
v___y_3568_ = v___y_3609_;
v___y_3569_ = v_ordering_3625_;
v___y_3570_ = v_substring_3627_;
v___y_3571_ = v___y_3610_;
v___y_3572_ = v___x_3612_;
v___y_3573_ = v_whitespace_3624_;
v___y_3574_ = v_a_3629_;
v___y_3575_ = v_fst_3637_;
v___y_3576_ = v___x_3650_;
goto v___jp_3564_;
}
}
}
else
{
lean_object* v___x_3641_; 
v___x_3641_ = lean_box(0);
v___y_3565_ = v___y_3607_;
v___y_3566_ = v_snd_3638_;
v___y_3567_ = v___x_3620_;
v___y_3568_ = v___y_3609_;
v___y_3569_ = v_ordering_3625_;
v___y_3570_ = v_substring_3627_;
v___y_3571_ = v___y_3610_;
v___y_3572_ = v___x_3612_;
v___y_3573_ = v_whitespace_3624_;
v___y_3574_ = v_a_3629_;
v___y_3575_ = v_fst_3637_;
v___y_3576_ = v___x_3641_;
goto v___jp_3564_;
}
}
}
else
{
lean_object* v_a_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3660_; 
lean_dec_ref(v_filterFn_3623_);
lean_dec_ref(v___x_3620_);
lean_dec(v___y_3610_);
v_a_3653_ = lean_ctor_get(v___x_3628_, 0);
v_isSharedCheck_3660_ = !lean_is_exclusive(v___x_3628_);
if (v_isSharedCheck_3660_ == 0)
{
v___x_3655_ = v___x_3628_;
v_isShared_3656_ = v_isSharedCheck_3660_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_a_3653_);
lean_dec(v___x_3628_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3660_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
lean_object* v___x_3658_; 
if (v_isShared_3656_ == 0)
{
v___x_3658_ = v___x_3655_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3659_; 
v_reuseFailAlloc_3659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3659_, 0, v_a_3653_);
v___x_3658_ = v_reuseFailAlloc_3659_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
return v___x_3658_;
}
}
}
}
else
{
lean_object* v_a_3661_; lean_object* v___x_3663_; uint8_t v_isShared_3664_; uint8_t v_isSharedCheck_3668_; 
lean_dec_ref(v___x_3620_);
lean_dec(v___y_3610_);
lean_dec(v___y_3608_);
v_a_3661_ = lean_ctor_get(v___x_3621_, 0);
v_isSharedCheck_3668_ = !lean_is_exclusive(v___x_3621_);
if (v_isSharedCheck_3668_ == 0)
{
v___x_3663_ = v___x_3621_;
v_isShared_3664_ = v_isSharedCheck_3668_;
goto v_resetjp_3662_;
}
else
{
lean_inc(v_a_3661_);
lean_dec(v___x_3621_);
v___x_3663_ = lean_box(0);
v_isShared_3664_ = v_isSharedCheck_3668_;
goto v_resetjp_3662_;
}
v_resetjp_3662_:
{
lean_object* v___x_3666_; 
if (v_isShared_3664_ == 0)
{
v___x_3666_ = v___x_3663_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v_a_3661_);
v___x_3666_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
return v___x_3666_;
}
}
}
}
v___jp_3669_:
{
if (!lean_is_scalar(v___y_3674_))
{
lean_object* v_val_3677_; lean_object* v___x_3678_; 
v_val_3677_ = lean_ctor_get(v___y_3674_, 0);
lean_inc(v_val_3677_);
lean_dec_ref_known(v___y_3674_, 1);
v___x_3678_ = l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(v_val_3677_, v___y_3672_, v___y_3670_);
if (lean_ptr_tag(v___x_3678_) == 0)
{
lean_object* v_a_3679_; 
v_a_3679_ = lean_ctor_get(v___x_3678_, 0);
lean_inc(v_a_3679_);
lean_dec_ref_known(v___x_3678_, 1);
v___y_3606_ = v___y_3675_;
v___y_3607_ = v___y_3670_;
v___y_3608_ = v___y_3671_;
v___y_3609_ = v___y_3672_;
v___y_3610_ = v___y_3673_;
v___y_3611_ = v_a_3679_;
goto v___jp_3605_;
}
else
{
lean_object* v_a_3680_; lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3687_; 
lean_dec(v___y_3675_);
lean_dec(v___y_3673_);
lean_dec(v___y_3671_);
v_a_3680_ = lean_ctor_get(v___x_3678_, 0);
v_isSharedCheck_3687_ = !lean_is_exclusive(v___x_3678_);
if (v_isSharedCheck_3687_ == 0)
{
v___x_3682_ = v___x_3678_;
v_isShared_3683_ = v_isSharedCheck_3687_;
goto v_resetjp_3681_;
}
else
{
lean_inc(v_a_3680_);
lean_dec(v___x_3678_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3687_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v___x_3685_; 
if (v_isShared_3683_ == 0)
{
v___x_3685_ = v___x_3682_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3686_; 
v_reuseFailAlloc_3686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3686_, 0, v_a_3680_);
v___x_3685_ = v_reuseFailAlloc_3686_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
return v___x_3685_;
}
}
}
}
else
{
lean_object* v___x_3676_; 
v___x_3676_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___y_3606_ = v___y_3675_;
v___y_3607_ = v___y_3670_;
v___y_3608_ = v___y_3671_;
v___y_3609_ = v___y_3672_;
v___y_3610_ = v___y_3673_;
v___y_3611_ = v___x_3676_;
goto v___jp_3605_;
}
}
v___jp_3688_:
{
lean_object* v___x_3692_; lean_object* v_tk_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; 
v___x_3692_ = lean_unsigned_to_nat(1u);
v_tk_3693_ = l_Lean_Syntax_getArg(v_x_3452_, v___x_3692_);
v___x_3694_ = lean_unsigned_to_nat(2u);
v___x_3695_ = l_Lean_Syntax_getArg(v_x_3452_, v___x_3694_);
v___x_3696_ = lean_unsigned_to_nat(4u);
v___x_3697_ = l_Lean_Syntax_getArg(v_x_3452_, v___x_3696_);
lean_dec(v_x_3452_);
v___x_3698_ = l_Lean_Syntax_getOptional_x3f(v___x_3695_);
lean_dec(v___x_3695_);
if (!lean_is_scalar(v___x_3698_))
{
lean_object* v_val_3700_; lean_object* v___x_3702_; uint8_t v_isShared_3703_; uint8_t v_isSharedCheck_3707_; 
v_val_3700_ = lean_ctor_get(v___x_3698_, 0);
v_isSharedCheck_3707_ = !lean_is_exclusive(v___x_3698_);
if (v_isSharedCheck_3707_ == 0)
{
v___x_3702_ = v___x_3698_;
v_isShared_3703_ = v_isSharedCheck_3707_;
goto v_resetjp_3701_;
}
else
{
lean_inc(v_val_3700_);
lean_dec(v___x_3698_);
v___x_3702_ = lean_box(0);
v_isShared_3703_ = v_isSharedCheck_3707_;
goto v_resetjp_3701_;
}
v_resetjp_3701_:
{
lean_object* v___x_3705_; 
if (v_isShared_3703_ == 0)
{
v___x_3705_ = v___x_3702_;
goto v_reusejp_3704_;
}
else
{
lean_object* v_reuseFailAlloc_3706_; 
v_reuseFailAlloc_3706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3706_, 0, v_val_3700_);
v___x_3705_ = v_reuseFailAlloc_3706_;
goto v_reusejp_3704_;
}
v_reusejp_3704_:
{
v___y_3670_ = v___y_3691_;
v___y_3671_ = v___x_3697_;
v___y_3672_ = v___y_3690_;
v___y_3673_ = v_tk_3693_;
v___y_3674_ = v_dc_x3f_3689_;
v___y_3675_ = v___x_3705_;
goto v___jp_3669_;
}
}
}
else
{
lean_object* v___x_3699_; 
v___x_3699_ = lean_box(0);
v___y_3670_ = v___y_3691_;
v___y_3671_ = v___x_3697_;
v___y_3672_ = v___y_3690_;
v___y_3673_ = v_tk_3693_;
v___y_3674_ = v_dc_x3f_3689_;
v___y_3675_ = v___x_3699_;
goto v___jp_3669_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___boxed(lean_object* v_x_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_){
_start:
{
lean_object* v_res_3724_; 
v_res_3724_ = l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs(v_x_3720_, v_a_3721_, v_a_3722_);
lean_dec(v_a_3722_);
lean_dec_ref(v_a_3721_);
return v_res_3724_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0(lean_object* v_filterFn_3725_, lean_object* v_as_3726_, lean_object* v_as_x27_3727_, lean_object* v_b_3728_, lean_object* v_a_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_){
_start:
{
lean_object* v___x_3733_; 
v___x_3733_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_3725_, v_as_x27_3727_, v_b_3728_);
return v___x_3733_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___boxed(lean_object* v_filterFn_3734_, lean_object* v_as_3735_, lean_object* v_as_x27_3736_, lean_object* v_b_3737_, lean_object* v_a_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_){
_start:
{
lean_object* v_res_3742_; 
v_res_3742_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0(v_filterFn_3734_, v_as_3735_, v_as_x27_3736_, v_b_3737_, v_a_3738_, v___y_3739_, v___y_3740_);
lean_dec(v___y_3740_);
lean_dec_ref(v___y_3739_);
lean_dec(v_as_x27_3736_);
lean_dec(v_as_3735_);
return v_res_3742_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1(lean_object* v___y_3743_, lean_object* v_x_3744_, lean_object* v_x_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_){
_start:
{
lean_object* v___x_3749_; 
v___x_3749_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3743_, v_x_3744_, v_x_3745_);
return v___x_3749_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___boxed(lean_object* v___y_3750_, lean_object* v_x_3751_, lean_object* v_x_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_){
_start:
{
lean_object* v_res_3756_; 
v_res_3756_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1(v___y_3750_, v_x_3751_, v_x_3752_, v___y_3753_, v___y_3754_);
lean_dec(v___y_3754_);
lean_dec_ref(v___y_3753_);
lean_dec(v___y_3750_);
return v_res_3756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4(lean_object* v_t_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
lean_object* v___x_3761_; 
v___x_3761_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v_t_3757_, v___y_3759_);
return v___x_3761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___boxed(lean_object* v_t_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_){
_start:
{
lean_object* v_res_3766_; 
v_res_3766_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4(v_t_3762_, v___y_3763_, v___y_3764_);
lean_dec(v___y_3764_);
lean_dec_ref(v___y_3763_);
return v_res_3766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6(lean_object* v___x_3767_, lean_object* v___x_3768_, lean_object* v___x_3769_, lean_object* v_inst_3770_, lean_object* v_R_3771_, lean_object* v_a_3772_, lean_object* v_b_3773_){
_start:
{
lean_object* v___x_3774_; 
v___x_3774_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___x_3767_, v___x_3768_, v___x_3769_, v_a_3772_, v_b_3773_);
return v___x_3774_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___boxed(lean_object* v___x_3775_, lean_object* v___x_3776_, lean_object* v___x_3777_, lean_object* v_inst_3778_, lean_object* v_R_3779_, lean_object* v_a_3780_, lean_object* v_b_3781_){
_start:
{
lean_object* v_res_3782_; 
v_res_3782_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6(v___x_3775_, v___x_3776_, v___x_3777_, v_inst_3778_, v_R_3779_, v_a_3780_, v_b_3781_);
lean_dec_ref(v___x_3776_);
return v_res_3782_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5(lean_object* v_msgData_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_){
_start:
{
lean_object* v___x_3787_; 
v___x_3787_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msgData_3783_, v___y_3785_);
return v___x_3787_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_){
_start:
{
lean_object* v_res_3792_; 
v_res_3792_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5(v_msgData_3788_, v___y_3789_, v___y_3790_);
lean_dec(v___y_3790_);
lean_dec_ref(v___y_3789_);
return v_res_3792_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8(lean_object* v___x_3793_, lean_object* v___x_3794_, lean_object* v___x_3795_, lean_object* v_inst_3796_, lean_object* v_R_3797_, lean_object* v_a_3798_, lean_object* v_b_3799_){
_start:
{
lean_object* v___x_3800_; 
v___x_3800_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_3793_, v___x_3794_, v___x_3795_, v_a_3798_, v_b_3799_);
return v___x_3800_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___boxed(lean_object* v___x_3801_, lean_object* v___x_3802_, lean_object* v___x_3803_, lean_object* v_inst_3804_, lean_object* v_R_3805_, lean_object* v_a_3806_, lean_object* v_b_3807_){
_start:
{
lean_object* v_res_3808_; 
v_res_3808_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8(v___x_3801_, v___x_3802_, v___x_3803_, v_inst_3804_, v_R_3805_, v_a_3806_, v_b_3807_);
lean_dec_ref(v___x_3802_);
return v_res_3808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10(lean_object* v___x_3809_, lean_object* v_original_3810_, lean_object* v_a_3811_, lean_object* v_inst_3812_, lean_object* v_a_3813_){
_start:
{
lean_object* v___x_3814_; 
v___x_3814_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_3809_, v_original_3810_, v_a_3811_, v_a_3813_);
return v___x_3814_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___boxed(lean_object* v___x_3815_, lean_object* v_original_3816_, lean_object* v_a_3817_, lean_object* v_inst_3818_, lean_object* v_a_3819_){
_start:
{
lean_object* v_res_3820_; 
v_res_3820_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10(v___x_3815_, v_original_3816_, v_a_3817_, v_inst_3818_, v_a_3819_);
lean_dec_ref(v_a_3817_);
lean_dec_ref(v_original_3816_);
lean_dec(v___x_3815_);
return v_res_3820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11(lean_object* v___x_3821_, lean_object* v_edited_3822_, lean_object* v_a_3823_, lean_object* v_inst_3824_, lean_object* v_a_3825_){
_start:
{
lean_object* v___x_3826_; 
v___x_3826_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_3821_, v_edited_3822_, v_a_3823_, v_a_3825_);
return v___x_3826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___boxed(lean_object* v___x_3827_, lean_object* v_edited_3828_, lean_object* v_a_3829_, lean_object* v_inst_3830_, lean_object* v_a_3831_){
_start:
{
lean_object* v_res_3832_; 
v_res_3832_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11(v___x_3827_, v_edited_3828_, v_a_3829_, v_inst_3830_, v_a_3831_);
lean_dec_ref(v_a_3829_);
lean_dec_ref(v_edited_3828_);
lean_dec(v___x_3827_);
return v_res_3832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14(lean_object* v___x_3833_, lean_object* v_original_3834_, lean_object* v_inst_3835_, lean_object* v_a_3836_){
_start:
{
lean_object* v___x_3837_; 
v___x_3837_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_3833_, v_original_3834_, v_a_3836_);
return v___x_3837_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___boxed(lean_object* v___x_3838_, lean_object* v_original_3839_, lean_object* v_inst_3840_, lean_object* v_a_3841_){
_start:
{
lean_object* v_res_3842_; 
v_res_3842_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14(v___x_3838_, v_original_3839_, v_inst_3840_, v_a_3841_);
lean_dec_ref(v_original_3839_);
lean_dec(v___x_3838_);
return v_res_3842_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15(lean_object* v___x_3843_, lean_object* v_edited_3844_, lean_object* v_inst_3845_, lean_object* v_a_3846_){
_start:
{
lean_object* v___x_3847_; 
v___x_3847_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_3843_, v_edited_3844_, v_a_3846_);
return v___x_3847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___boxed(lean_object* v___x_3848_, lean_object* v_edited_3849_, lean_object* v_inst_3850_, lean_object* v_a_3851_){
_start:
{
lean_object* v_res_3852_; 
v_res_3852_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15(v___x_3848_, v_edited_3849_, v_inst_3850_, v_a_3851_);
lean_dec_ref(v_edited_3849_);
lean_dec(v___x_3848_);
return v_res_3852_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21(lean_object* v_s_3853_, lean_object* v_inst_3854_, lean_object* v_R_3855_, lean_object* v_a_3856_, uint8_t v_b_3857_, lean_object* v_c_3858_){
_start:
{
uint8_t v___x_3859_; 
v___x_3859_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_3853_, v_a_3856_, v_b_3857_);
return v___x_3859_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___boxed(lean_object* v_s_3860_, lean_object* v_inst_3861_, lean_object* v_R_3862_, lean_object* v_a_3863_, lean_object* v_b_3864_, lean_object* v_c_3865_){
_start:
{
uint8_t v_b_boxed_3866_; uint8_t v_res_3867_; lean_object* v_r_3868_; 
v_b_boxed_3866_ = lean_unbox(v_b_3864_);
v_res_3867_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21(v_s_3860_, v_inst_3861_, v_R_3862_, v_a_3863_, v_b_boxed_3866_, v_c_3865_);
lean_dec_ref(v_s_3860_);
v_r_3868_ = lean_box(v_res_3867_);
return v_r_3868_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23(lean_object* v_00_u03b1_3869_, lean_object* v_ref_3870_, lean_object* v_msg_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_){
_start:
{
lean_object* v___x_3875_; 
v___x_3875_ = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_ref_3870_, v_msg_3871_, v___y_3872_, v___y_3873_);
return v___x_3875_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___boxed(lean_object* v_00_u03b1_3876_, lean_object* v_ref_3877_, lean_object* v_msg_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_){
_start:
{
lean_object* v_res_3882_; 
v_res_3882_ = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23(v_00_u03b1_3876_, v_ref_3877_, v_msg_3878_, v___y_3879_, v___y_3880_);
lean_dec(v___y_3880_);
lean_dec_ref(v___y_3879_);
lean_dec(v_ref_3877_);
return v_res_3882_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16(lean_object* v_as_3883_, lean_object* v_as_x27_3884_, lean_object* v_b_3885_, lean_object* v_a_3886_){
_start:
{
lean_object* v___x_3887_; 
v___x_3887_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v_as_x27_3884_, v_b_3885_);
return v___x_3887_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___boxed(lean_object* v_as_3888_, lean_object* v_as_x27_3889_, lean_object* v_b_3890_, lean_object* v_a_3891_){
_start:
{
lean_object* v_res_3892_; 
v_res_3892_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16(v_as_3888_, v_as_x27_3889_, v_b_3890_, v_a_3891_);
lean_dec(v_as_x27_3889_);
lean_dec(v_as_3888_);
return v_res_3892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19(lean_object* v_lsize_3893_, lean_object* v_rsize_3894_, lean_object* v_histogram_3895_, lean_object* v_index_3896_, lean_object* v_val_3897_){
_start:
{
lean_object* v___x_3898_; 
v___x_3898_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(v_histogram_3895_, v_index_3896_, v_val_3897_);
return v___x_3898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___boxed(lean_object* v_lsize_3899_, lean_object* v_rsize_3900_, lean_object* v_histogram_3901_, lean_object* v_index_3902_, lean_object* v_val_3903_){
_start:
{
lean_object* v_res_3904_; 
v_res_3904_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19(v_lsize_3899_, v_rsize_3900_, v_histogram_3901_, v_index_3902_, v_val_3903_);
lean_dec(v_rsize_3900_);
lean_dec(v_lsize_3899_);
return v_res_3904_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20(lean_object* v_upperBound_3905_, lean_object* v___x_3906_, lean_object* v_fst_3907_, lean_object* v___x_3908_, lean_object* v_inst_3909_, lean_object* v_R_3910_, lean_object* v_a_3911_, lean_object* v_b_3912_, lean_object* v_c_3913_){
_start:
{
lean_object* v___x_3914_; 
v___x_3914_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v_upperBound_3905_, v___x_3906_, v_fst_3907_, v___x_3908_, v_a_3911_, v_b_3912_);
return v___x_3914_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___boxed(lean_object* v_upperBound_3915_, lean_object* v___x_3916_, lean_object* v_fst_3917_, lean_object* v___x_3918_, lean_object* v_inst_3919_, lean_object* v_R_3920_, lean_object* v_a_3921_, lean_object* v_b_3922_, lean_object* v_c_3923_){
_start:
{
lean_object* v_res_3924_; 
v_res_3924_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20(v_upperBound_3915_, v___x_3916_, v_fst_3917_, v___x_3918_, v_inst_3919_, v_R_3920_, v_a_3921_, v_b_3922_, v_c_3923_);
lean_dec(v___x_3918_);
lean_dec_ref(v_fst_3917_);
lean_dec(v___x_3916_);
lean_dec(v_upperBound_3915_);
return v_res_3924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21(lean_object* v_lsize_3925_, lean_object* v_rsize_3926_, lean_object* v_histogram_3927_, lean_object* v_index_3928_, lean_object* v_val_3929_){
_start:
{
lean_object* v___x_3930_; 
v___x_3930_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(v_histogram_3927_, v_index_3928_, v_val_3929_);
return v___x_3930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___boxed(lean_object* v_lsize_3931_, lean_object* v_rsize_3932_, lean_object* v_histogram_3933_, lean_object* v_index_3934_, lean_object* v_val_3935_){
_start:
{
lean_object* v_res_3936_; 
v_res_3936_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21(v_lsize_3931_, v_rsize_3932_, v_histogram_3933_, v_index_3934_, v_val_3935_);
lean_dec(v_rsize_3932_);
lean_dec(v_lsize_3931_);
return v_res_3936_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22(lean_object* v_upperBound_3937_, lean_object* v_fst_3938_, lean_object* v___x_3939_, lean_object* v_fst_3940_, lean_object* v_inst_3941_, lean_object* v_R_3942_, lean_object* v_a_3943_, lean_object* v_b_3944_, lean_object* v_c_3945_){
_start:
{
lean_object* v___x_3946_; 
v___x_3946_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v_upperBound_3937_, v_fst_3938_, v___x_3939_, v_fst_3940_, v_a_3943_, v_b_3944_);
return v___x_3946_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___boxed(lean_object* v_upperBound_3947_, lean_object* v_fst_3948_, lean_object* v___x_3949_, lean_object* v_fst_3950_, lean_object* v_inst_3951_, lean_object* v_R_3952_, lean_object* v_a_3953_, lean_object* v_b_3954_, lean_object* v_c_3955_){
_start:
{
lean_object* v_res_3956_; 
v_res_3956_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22(v_upperBound_3947_, v_fst_3948_, v___x_3949_, v_fst_3950_, v_inst_3951_, v_R_3952_, v_a_3953_, v_b_3954_, v_c_3955_);
lean_dec_ref(v_fst_3950_);
lean_dec(v___x_3949_);
lean_dec_ref(v_fst_3948_);
lean_dec(v_upperBound_3947_);
return v_res_3956_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35(lean_object* v_00_u03b1_3957_, lean_object* v_msg_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_){
_start:
{
lean_object* v___x_3962_; 
v___x_3962_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_3958_, v___y_3959_, v___y_3960_);
return v___x_3962_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___boxed(lean_object* v_00_u03b1_3963_, lean_object* v_msg_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_){
_start:
{
lean_object* v_res_3968_; 
v_res_3968_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35(v_00_u03b1_3963_, v_msg_3964_, v___y_3965_, v___y_3966_);
lean_dec(v___y_3966_);
lean_dec_ref(v___y_3965_);
return v_res_3968_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25(lean_object* v_00_u03b2_3969_, lean_object* v_m_3970_, lean_object* v_a_3971_){
_start:
{
lean_object* v___x_3972_; 
v___x_3972_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_m_3970_, v_a_3971_);
return v___x_3972_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___boxed(lean_object* v_00_u03b2_3973_, lean_object* v_m_3974_, lean_object* v_a_3975_){
_start:
{
lean_object* v_res_3976_; 
v_res_3976_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25(v_00_u03b2_3973_, v_m_3974_, v_a_3975_);
lean_dec_ref(v_a_3975_);
lean_dec_ref(v_m_3974_);
return v_res_3976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26(lean_object* v_00_u03b2_3977_, lean_object* v_m_3978_, lean_object* v_a_3979_, lean_object* v_b_3980_){
_start:
{
lean_object* v___x_3981_; 
v___x_3981_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_m_3978_, v_a_3979_, v_b_3980_);
return v___x_3981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40(lean_object* v_msgData_3982_, lean_object* v_macroStack_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_){
_start:
{
lean_object* v___x_3987_; 
v___x_3987_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v_msgData_3982_, v_macroStack_3983_, v___y_3985_);
return v___x_3987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___boxed(lean_object* v_msgData_3988_, lean_object* v_macroStack_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_){
_start:
{
lean_object* v_res_3993_; 
v_res_3993_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40(v_msgData_3988_, v_macroStack_3989_, v___y_3990_, v___y_3991_);
lean_dec(v___y_3991_);
lean_dec_ref(v___y_3990_);
return v_res_3993_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29(lean_object* v_inst_3994_, lean_object* v_R_3995_, lean_object* v_a_3996_, lean_object* v_b_3997_){
_start:
{
lean_object* v___x_3998_; 
v___x_3998_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v_a_3996_, v_b_3997_);
return v___x_3998_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35(lean_object* v_00_u03b2_3999_, lean_object* v_a_4000_, lean_object* v_x_4001_){
_start:
{
lean_object* v___x_4002_; 
v___x_4002_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_4000_, v_x_4001_);
return v___x_4002_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___boxed(lean_object* v_00_u03b2_4003_, lean_object* v_a_4004_, lean_object* v_x_4005_){
_start:
{
lean_object* v_res_4006_; 
v_res_4006_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35(v_00_u03b2_4003_, v_a_4004_, v_x_4005_);
lean_dec(v_x_4005_);
lean_dec_ref(v_a_4004_);
return v_res_4006_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37(lean_object* v_00_u03b2_4007_, lean_object* v_a_4008_, lean_object* v_x_4009_){
_start:
{
uint8_t v___x_4010_; 
v___x_4010_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_4008_, v_x_4009_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___boxed(lean_object* v_00_u03b2_4011_, lean_object* v_a_4012_, lean_object* v_x_4013_){
_start:
{
uint8_t v_res_4014_; lean_object* v_r_4015_; 
v_res_4014_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37(v_00_u03b2_4011_, v_a_4012_, v_x_4013_);
lean_dec(v_x_4013_);
lean_dec_ref(v_a_4012_);
v_r_4015_ = lean_box(v_res_4014_);
return v_r_4015_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38(lean_object* v_00_u03b2_4016_, lean_object* v_data_4017_){
_start:
{
lean_object* v___x_4018_; 
v___x_4018_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(v_data_4017_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39(lean_object* v_00_u03b2_4019_, lean_object* v_a_4020_, lean_object* v_b_4021_, lean_object* v_x_4022_){
_start:
{
lean_object* v___x_4023_; 
v___x_4023_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_4020_, v_b_4021_, v_x_4022_);
return v___x_4023_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44(lean_object* v_00_u03b2_4024_, lean_object* v_i_4025_, lean_object* v_source_4026_, lean_object* v_target_4027_){
_start:
{
lean_object* v___x_4028_; 
v___x_4028_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(v_i_4025_, v_source_4026_, v_target_4027_);
return v___x_4028_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46(lean_object* v_00_u03b2_4029_, lean_object* v_x_4030_, lean_object* v_x_4031_){
_start:
{
lean_object* v___x_4032_; 
v___x_4032_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(v_x_4030_, v_x_4031_);
return v___x_4032_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1(){
_start:
{
lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; 
v___x_4041_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_4042_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1));
v___x_4043_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1));
v___x_4044_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___boxed), 4, 0);
v___x_4045_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4041_, v___x_4042_, v___x_4043_, v___x_4044_);
return v___x_4045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___boxed(lean_object* v_a_4046_){
_start:
{
lean_object* v_res_4047_; 
v_res_4047_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1();
return v_res_4047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3(){
_start:
{
lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; 
v___x_4074_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1));
v___x_4075_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__6));
v___x_4076_ = l_Lean_addBuiltinDeclarationRanges(v___x_4074_, v___x_4075_);
return v___x_4076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___boxed(lean_object* v_a_4077_){
_start:
{
lean_object* v_res_4078_; 
v_res_4078_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3();
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(lean_object* v___y_4079_){
_start:
{
lean_object* v_doc_4081_; lean_object* v___x_4082_; 
v_doc_4081_ = lean_ctor_get(v___y_4079_, 1);
lean_inc_ref(v_doc_4081_);
v___x_4082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4082_, 0, v_doc_4081_);
return v___x_4082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1___boxed(lean_object* v___y_4083_, lean_object* v___y_4084_){
_start:
{
lean_object* v_res_4085_; 
v_res_4085_ = l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(v___y_4083_);
lean_dec_ref(v___y_4083_);
return v_res_4085_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(lean_object* v_s_4086_, lean_object* v_a_4087_, uint8_t v_b_4088_){
_start:
{
lean_object* v_str_4089_; lean_object* v_startInclusive_4090_; lean_object* v_endExclusive_4091_; lean_object* v___x_4092_; uint8_t v_decide_4093_; 
v_str_4089_ = lean_ctor_get(v_s_4086_, 0);
v_startInclusive_4090_ = lean_ctor_get(v_s_4086_, 1);
v_endExclusive_4091_ = lean_ctor_get(v_s_4086_, 2);
v___x_4092_ = lean_nat_sub(v_endExclusive_4091_, v_startInclusive_4090_);
v_decide_4093_ = lean_nat_dec_eq(v_a_4087_, v___x_4092_);
lean_dec(v___x_4092_);
if (v_decide_4093_ == 0)
{
lean_object* v___x_4094_; uint32_t v___x_4095_; uint32_t v___x_4096_; uint8_t v___x_4097_; 
v___x_4094_ = lean_nat_add(v_startInclusive_4090_, v_a_4087_);
lean_dec(v_a_4087_);
v___x_4095_ = lean_string_utf8_get_fast(v_str_4089_, v___x_4094_);
v___x_4096_ = 10;
v___x_4097_ = lean_uint32_dec_eq(v___x_4095_, v___x_4096_);
if (v___x_4097_ == 0)
{
lean_object* v___x_4098_; lean_object* v___x_4099_; 
v___x_4098_ = lean_string_utf8_next_fast(v_str_4089_, v___x_4094_);
lean_dec(v___x_4094_);
v___x_4099_ = lean_nat_sub(v___x_4098_, v_startInclusive_4090_);
v_a_4087_ = v___x_4099_;
v_b_4088_ = v___x_4097_;
goto _start;
}
else
{
lean_dec(v___x_4094_);
return v___x_4097_;
}
}
else
{
lean_dec(v_a_4087_);
return v_b_4088_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg___boxed(lean_object* v_s_4101_, lean_object* v_a_4102_, lean_object* v_b_4103_){
_start:
{
uint8_t v_b_boxed_4104_; uint8_t v_res_4105_; lean_object* v_r_4106_; 
v_b_boxed_4104_ = lean_unbox(v_b_4103_);
v_res_4105_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_4101_, v_a_4102_, v_b_boxed_4104_);
lean_dec_ref(v_s_4101_);
v_r_4106_ = lean_box(v_res_4105_);
return v_r_4106_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(lean_object* v_s_4107_){
_start:
{
lean_object* v_searcher_4108_; uint8_t v___x_4109_; uint8_t v___x_4110_; 
v_searcher_4108_ = lean_unsigned_to_nat(0u);
v___x_4109_ = 0;
v___x_4110_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_4107_, v_searcher_4108_, v___x_4109_);
return v___x_4110_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2___boxed(lean_object* v_s_4111_){
_start:
{
uint8_t v_res_4112_; lean_object* v_r_4113_; 
v_res_4112_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(v_s_4111_);
lean_dec_ref(v_s_4111_);
v_r_4113_ = lean_box(v_res_4112_);
return v_r_4113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0(lean_object* v___x_4125_, lean_object* v_fst_4126_, uint8_t v___x_4127_, lean_object* v_a_4128_, lean_object* v___x_4129_, lean_object* v___x_4130_, lean_object* v___x_4131_, lean_object* v___x_4132_, lean_object* v___x_4133_, lean_object* v___x_4134_, lean_object* v___x_4135_, lean_object* v___x_4136_, lean_object* v_snd_4137_, lean_object* v___x_4138_){
_start:
{
if (lean_obj_tag(v___x_4125_) == 1)
{
lean_object* v_val_4140_; lean_object* v___x_4142_; uint8_t v_isShared_4143_; uint8_t v_isSharedCheck_4201_; 
v_val_4140_ = lean_ctor_get(v___x_4125_, 0);
v_isSharedCheck_4201_ = !lean_is_exclusive(v___x_4125_);
if (v_isSharedCheck_4201_ == 0)
{
v___x_4142_ = v___x_4125_;
v_isShared_4143_ = v_isSharedCheck_4201_;
goto v_resetjp_4141_;
}
else
{
lean_inc(v_val_4140_);
lean_dec(v___x_4125_);
v___x_4142_ = lean_box(0);
v_isShared_4143_ = v_isSharedCheck_4201_;
goto v_resetjp_4141_;
}
v_resetjp_4141_:
{
lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; 
v___x_4144_ = lean_unsigned_to_nat(0u);
v___x_4145_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__2));
v___x_4146_ = l_Lean_Syntax_setArg(v_fst_4126_, v___x_4144_, v___x_4145_);
v___x_4147_ = l_Lean_Syntax_getPos_x3f(v___x_4146_, v___x_4127_);
lean_dec(v___x_4146_);
if (lean_obj_tag(v___x_4147_) == 1)
{
lean_object* v_val_4148_; lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4197_; 
lean_dec_ref(v___x_4138_);
v_val_4148_ = lean_ctor_get(v___x_4147_, 0);
v_isSharedCheck_4197_ = !lean_is_exclusive(v___x_4147_);
if (v_isSharedCheck_4197_ == 0)
{
v___x_4150_ = v___x_4147_;
v_isShared_4151_ = v_isSharedCheck_4197_;
goto v_resetjp_4149_;
}
else
{
lean_inc(v_val_4148_);
lean_dec(v___x_4147_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4197_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
lean_object* v___y_4153_; lean_object* v___x_4179_; lean_object* v___x_4185_; uint8_t v___x_4186_; 
v___x_4179_ = l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace(v_snd_4137_);
v___x_4185_ = lean_string_utf8_byte_size(v___x_4179_);
v___x_4186_ = lean_nat_dec_eq(v___x_4185_, v___x_4144_);
if (v___x_4186_ == 0)
{
lean_object* v___x_4187_; lean_object* v___x_4188_; uint8_t v___x_4189_; 
v___x_4187_ = lean_string_length(v___x_4179_);
v___x_4188_ = lean_unsigned_to_nat(93u);
v___x_4189_ = lean_nat_dec_le(v___x_4187_, v___x_4188_);
if (v___x_4189_ == 0)
{
goto v___jp_4180_;
}
else
{
lean_object* v___x_4190_; uint8_t v___x_4191_; 
lean_inc_ref(v___x_4179_);
v___x_4190_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4190_, 0, v___x_4179_);
lean_ctor_set(v___x_4190_, 1, v___x_4144_);
lean_ctor_set(v___x_4190_, 2, v___x_4185_);
v___x_4191_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(v___x_4190_);
lean_dec_ref_known(v___x_4190_, 3);
if (v___x_4191_ == 0)
{
lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; 
v___x_4192_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__5));
v___x_4193_ = lean_string_append(v___x_4192_, v___x_4179_);
lean_dec_ref(v___x_4179_);
v___x_4194_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__6));
v___x_4195_ = lean_string_append(v___x_4193_, v___x_4194_);
v___y_4153_ = v___x_4195_;
goto v___jp_4152_;
}
else
{
goto v___jp_4180_;
}
}
}
else
{
lean_object* v___x_4196_; 
lean_dec_ref(v___x_4179_);
v___x_4196_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___y_4153_ = v___x_4196_;
goto v___jp_4152_;
}
v___jp_4152_:
{
lean_object* v_toEditableDocumentCore_4154_; lean_object* v_meta_4155_; lean_object* v___x_4157_; uint8_t v_isShared_4158_; uint8_t v_isSharedCheck_4175_; 
v_toEditableDocumentCore_4154_ = lean_ctor_get(v_a_4128_, 0);
lean_inc_ref(v_toEditableDocumentCore_4154_);
v_meta_4155_ = lean_ctor_get(v_toEditableDocumentCore_4154_, 0);
v_isSharedCheck_4175_ = !lean_is_exclusive(v_toEditableDocumentCore_4154_);
if (v_isSharedCheck_4175_ == 0)
{
lean_object* v_unused_4176_; lean_object* v_unused_4177_; lean_object* v_unused_4178_; 
v_unused_4176_ = lean_ctor_get(v_toEditableDocumentCore_4154_, 3);
lean_dec(v_unused_4176_);
v_unused_4177_ = lean_ctor_get(v_toEditableDocumentCore_4154_, 2);
lean_dec(v_unused_4177_);
v_unused_4178_ = lean_ctor_get(v_toEditableDocumentCore_4154_, 1);
lean_dec(v_unused_4178_);
v___x_4157_ = v_toEditableDocumentCore_4154_;
v_isShared_4158_ = v_isSharedCheck_4175_;
goto v_resetjp_4156_;
}
else
{
lean_inc(v_meta_4155_);
lean_dec(v_toEditableDocumentCore_4154_);
v___x_4157_ = lean_box(0);
v_isShared_4158_ = v_isSharedCheck_4175_;
goto v_resetjp_4156_;
}
v_resetjp_4156_:
{
lean_object* v_text_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4165_; 
v_text_4159_ = lean_ctor_get(v_meta_4155_, 3);
lean_inc_ref(v_text_4159_);
lean_dec_ref(v_meta_4155_);
v___x_4160_ = l_Lean_Server_FileWorker_EditableDocument_versionedIdentifier(v_a_4128_);
v___x_4161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4161_, 0, v_val_4140_);
lean_ctor_set(v___x_4161_, 1, v_val_4148_);
v___x_4162_ = l_Lean_FileMap_utf8RangeToLspRange(v_text_4159_, v___x_4161_);
v___x_4163_ = lean_box(0);
lean_inc(v___x_4129_);
if (v_isShared_4158_ == 0)
{
lean_ctor_set(v___x_4157_, 3, v___x_4129_);
lean_ctor_set(v___x_4157_, 2, v___x_4163_);
lean_ctor_set(v___x_4157_, 1, v___y_4153_);
lean_ctor_set(v___x_4157_, 0, v___x_4162_);
v___x_4165_ = v___x_4157_;
goto v_reusejp_4164_;
}
else
{
lean_object* v_reuseFailAlloc_4174_; 
v_reuseFailAlloc_4174_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4174_, 0, v___x_4162_);
lean_ctor_set(v_reuseFailAlloc_4174_, 1, v___y_4153_);
lean_ctor_set(v_reuseFailAlloc_4174_, 2, v___x_4163_);
lean_ctor_set(v_reuseFailAlloc_4174_, 3, v___x_4129_);
v___x_4165_ = v_reuseFailAlloc_4174_;
goto v_reusejp_4164_;
}
v_reusejp_4164_:
{
lean_object* v___x_4166_; lean_object* v___x_4168_; 
v___x_4166_ = l_Lean_Lsp_WorkspaceEdit_ofTextEdit(v___x_4160_, v___x_4165_);
if (v_isShared_4151_ == 0)
{
lean_ctor_set(v___x_4150_, 0, v___x_4166_);
v___x_4168_ = v___x_4150_;
goto v_reusejp_4167_;
}
else
{
lean_object* v_reuseFailAlloc_4173_; 
v_reuseFailAlloc_4173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4173_, 0, v___x_4166_);
v___x_4168_ = v_reuseFailAlloc_4173_;
goto v_reusejp_4167_;
}
v_reusejp_4167_:
{
lean_object* v___x_4169_; lean_object* v___x_4171_; 
lean_inc(v___x_4129_);
v___x_4169_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4169_, 0, v___x_4129_);
lean_ctor_set(v___x_4169_, 1, v___x_4129_);
lean_ctor_set(v___x_4169_, 2, v___x_4130_);
lean_ctor_set(v___x_4169_, 3, v___x_4131_);
lean_ctor_set(v___x_4169_, 4, v___x_4132_);
lean_ctor_set(v___x_4169_, 5, v___x_4133_);
lean_ctor_set(v___x_4169_, 6, v___x_4134_);
lean_ctor_set(v___x_4169_, 7, v___x_4168_);
lean_ctor_set(v___x_4169_, 8, v___x_4135_);
lean_ctor_set(v___x_4169_, 9, v___x_4136_);
if (v_isShared_4143_ == 0)
{
lean_ctor_set_tag(v___x_4142_, 0);
lean_ctor_set(v___x_4142_, 0, v___x_4169_);
v___x_4171_ = v___x_4142_;
goto v_reusejp_4170_;
}
else
{
lean_object* v_reuseFailAlloc_4172_; 
v_reuseFailAlloc_4172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4172_, 0, v___x_4169_);
v___x_4171_ = v_reuseFailAlloc_4172_;
goto v_reusejp_4170_;
}
v_reusejp_4170_:
{
return v___x_4171_;
}
}
}
}
}
v___jp_4180_:
{
lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; 
v___x_4181_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__3));
v___x_4182_ = lean_string_append(v___x_4181_, v___x_4179_);
lean_dec_ref(v___x_4179_);
v___x_4183_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__4));
v___x_4184_ = lean_string_append(v___x_4182_, v___x_4183_);
v___y_4153_ = v___x_4184_;
goto v___jp_4152_;
}
}
}
else
{
lean_object* v___x_4199_; 
lean_dec(v___x_4147_);
lean_dec(v_val_4140_);
lean_dec_ref(v_snd_4137_);
lean_dec(v___x_4136_);
lean_dec(v___x_4135_);
lean_dec(v___x_4134_);
lean_dec(v___x_4133_);
lean_dec(v___x_4132_);
lean_dec(v___x_4131_);
lean_dec_ref(v___x_4130_);
lean_dec(v___x_4129_);
lean_dec_ref(v_a_4128_);
if (v_isShared_4143_ == 0)
{
lean_ctor_set_tag(v___x_4142_, 0);
lean_ctor_set(v___x_4142_, 0, v___x_4138_);
v___x_4199_ = v___x_4142_;
goto v_reusejp_4198_;
}
else
{
lean_object* v_reuseFailAlloc_4200_; 
v_reuseFailAlloc_4200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4200_, 0, v___x_4138_);
v___x_4199_ = v_reuseFailAlloc_4200_;
goto v_reusejp_4198_;
}
v_reusejp_4198_:
{
return v___x_4199_;
}
}
}
}
else
{
lean_object* v___x_4202_; 
lean_dec_ref(v_snd_4137_);
lean_dec(v___x_4136_);
lean_dec(v___x_4135_);
lean_dec(v___x_4134_);
lean_dec(v___x_4133_);
lean_dec(v___x_4132_);
lean_dec(v___x_4131_);
lean_dec_ref(v___x_4130_);
lean_dec(v___x_4129_);
lean_dec_ref(v_a_4128_);
lean_dec(v_fst_4126_);
lean_dec(v___x_4125_);
v___x_4202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4202_, 0, v___x_4138_);
return v___x_4202_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___boxed(lean_object* v___x_4203_, lean_object* v_fst_4204_, lean_object* v___x_4205_, lean_object* v_a_4206_, lean_object* v___x_4207_, lean_object* v___x_4208_, lean_object* v___x_4209_, lean_object* v___x_4210_, lean_object* v___x_4211_, lean_object* v___x_4212_, lean_object* v___x_4213_, lean_object* v___x_4214_, lean_object* v_snd_4215_, lean_object* v___x_4216_, lean_object* v___y_4217_){
_start:
{
uint8_t v___x_3310__boxed_4218_; lean_object* v_res_4219_; 
v___x_3310__boxed_4218_ = lean_unbox(v___x_4205_);
v_res_4219_ = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0(v___x_4203_, v_fst_4204_, v___x_3310__boxed_4218_, v_a_4206_, v___x_4207_, v___x_4208_, v___x_4209_, v___x_4210_, v___x_4211_, v___x_4212_, v___x_4213_, v___x_4214_, v_snd_4215_, v___x_4216_);
return v_res_4219_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(lean_object* v_as_4223_, size_t v_sz_4224_, size_t v_i_4225_, lean_object* v_b_4226_){
_start:
{
lean_object* v_a_4228_; uint8_t v___x_4232_; 
v___x_4232_ = lean_usize_dec_lt(v_i_4225_, v_sz_4224_);
if (v___x_4232_ == 0)
{
lean_inc_ref(v_b_4226_);
return v_b_4226_;
}
else
{
lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v_a_4235_; 
v___x_4233_ = lean_box(0);
v___x_4234_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_a_4235_ = lean_array_uget(v_as_4223_, v_i_4225_);
if (lean_obj_tag(v_a_4235_) == 1)
{
lean_object* v_i_4236_; lean_object* v___x_4238_; uint8_t v_isShared_4239_; uint8_t v_isSharedCheck_4270_; 
v_i_4236_ = lean_ctor_get(v_a_4235_, 0);
v_isSharedCheck_4270_ = !lean_is_exclusive(v_a_4235_);
if (v_isSharedCheck_4270_ == 0)
{
lean_object* v_unused_4271_; 
v_unused_4271_ = lean_ctor_get(v_a_4235_, 1);
lean_dec(v_unused_4271_);
v___x_4238_ = v_a_4235_;
v_isShared_4239_ = v_isSharedCheck_4270_;
goto v_resetjp_4237_;
}
else
{
lean_inc(v_i_4236_);
lean_dec(v_a_4235_);
v___x_4238_ = lean_box(0);
v_isShared_4239_ = v_isSharedCheck_4270_;
goto v_resetjp_4237_;
}
v_resetjp_4237_:
{
if (lean_ptr_tag(v_i_4236_) == 10)
{
lean_object* v_i_4240_; lean_object* v___x_4242_; uint8_t v_isShared_4243_; uint8_t v_isSharedCheck_4269_; 
v_i_4240_ = lean_ctor_get(v_i_4236_, 0);
v_isSharedCheck_4269_ = !lean_is_exclusive(v_i_4236_);
if (v_isSharedCheck_4269_ == 0)
{
v___x_4242_ = v_i_4236_;
v_isShared_4243_ = v_isSharedCheck_4269_;
goto v_resetjp_4241_;
}
else
{
lean_inc(v_i_4240_);
lean_dec(v_i_4236_);
v___x_4242_ = lean_box(0);
v_isShared_4243_ = v_isSharedCheck_4269_;
goto v_resetjp_4241_;
}
v_resetjp_4241_:
{
lean_object* v_stx_4244_; lean_object* v_value_4245_; lean_object* v___x_4247_; uint8_t v_isShared_4248_; uint8_t v_isSharedCheck_4268_; 
v_stx_4244_ = lean_ctor_get(v_i_4240_, 0);
v_value_4245_ = lean_ctor_get(v_i_4240_, 1);
v_isSharedCheck_4268_ = !lean_is_exclusive(v_i_4240_);
if (v_isSharedCheck_4268_ == 0)
{
v___x_4247_ = v_i_4240_;
v_isShared_4248_ = v_isSharedCheck_4268_;
goto v_resetjp_4246_;
}
else
{
lean_inc(v_value_4245_);
lean_inc(v_stx_4244_);
lean_dec(v_i_4240_);
v___x_4247_ = lean_box(0);
v_isShared_4248_ = v_isSharedCheck_4268_;
goto v_resetjp_4246_;
}
v_resetjp_4246_:
{
lean_object* v___x_4249_; lean_object* v___x_4250_; 
v___x_4249_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_4250_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_4245_, v___x_4249_);
lean_dec(v_value_4245_);
if (!lean_is_scalar(v___x_4250_))
{
lean_object* v_val_4251_; lean_object* v___x_4253_; uint8_t v_isShared_4254_; uint8_t v_isSharedCheck_4267_; 
v_val_4251_ = lean_ctor_get(v___x_4250_, 0);
v_isSharedCheck_4267_ = !lean_is_exclusive(v___x_4250_);
if (v_isSharedCheck_4267_ == 0)
{
v___x_4253_ = v___x_4250_;
v_isShared_4254_ = v_isSharedCheck_4267_;
goto v_resetjp_4252_;
}
else
{
lean_inc(v_val_4251_);
lean_dec(v___x_4250_);
v___x_4253_ = lean_box(0);
v_isShared_4254_ = v_isSharedCheck_4267_;
goto v_resetjp_4252_;
}
v_resetjp_4252_:
{
lean_object* v___x_4256_; 
if (v_isShared_4248_ == 0)
{
lean_ctor_set(v___x_4247_, 1, v_val_4251_);
v___x_4256_ = v___x_4247_;
goto v_reusejp_4255_;
}
else
{
lean_object* v_reuseFailAlloc_4266_; 
v_reuseFailAlloc_4266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4266_, 0, v_stx_4244_);
lean_ctor_set(v_reuseFailAlloc_4266_, 1, v_val_4251_);
v___x_4256_ = v_reuseFailAlloc_4266_;
goto v_reusejp_4255_;
}
v_reusejp_4255_:
{
lean_object* v___x_4258_; 
if (v_isShared_4254_ == 0)
{
lean_ctor_set(v___x_4253_, 0, v___x_4256_);
v___x_4258_ = v___x_4253_;
goto v_reusejp_4257_;
}
else
{
lean_object* v_reuseFailAlloc_4265_; 
v_reuseFailAlloc_4265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4265_, 0, v___x_4256_);
v___x_4258_ = v_reuseFailAlloc_4265_;
goto v_reusejp_4257_;
}
v_reusejp_4257_:
{
lean_object* v___x_4260_; 
if (v_isShared_4243_ == 0)
{
lean_ctor_set_tag(v___x_4242_, 1);
lean_ctor_set(v___x_4242_, 0, v___x_4258_);
v___x_4260_ = v___x_4242_;
goto v_reusejp_4259_;
}
else
{
lean_object* v_reuseFailAlloc_4264_; 
v_reuseFailAlloc_4264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4264_, 0, v___x_4258_);
v___x_4260_ = v_reuseFailAlloc_4264_;
goto v_reusejp_4259_;
}
v_reusejp_4259_:
{
lean_object* v___x_4262_; 
if (v_isShared_4239_ == 0)
{
lean_ctor_set_tag(v___x_4238_, 0);
lean_ctor_set(v___x_4238_, 1, v___x_4233_);
lean_ctor_set(v___x_4238_, 0, v___x_4260_);
v___x_4262_ = v___x_4238_;
goto v_reusejp_4261_;
}
else
{
lean_object* v_reuseFailAlloc_4263_; 
v_reuseFailAlloc_4263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4263_, 0, v___x_4260_);
lean_ctor_set(v_reuseFailAlloc_4263_, 1, v___x_4233_);
v___x_4262_ = v_reuseFailAlloc_4263_;
goto v_reusejp_4261_;
}
v_reusejp_4261_:
{
return v___x_4262_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_4247_);
lean_dec(v_stx_4244_);
lean_del_object(v___x_4242_);
lean_del_object(v___x_4238_);
v_a_4228_ = v___x_4234_;
goto v___jp_4227_;
}
}
}
}
else
{
lean_del_object(v___x_4238_);
lean_dec_ref(v_i_4236_);
v_a_4228_ = v___x_4234_;
goto v___jp_4227_;
}
}
}
else
{
lean_dec(v_a_4235_);
v_a_4228_ = v___x_4234_;
goto v___jp_4227_;
}
}
v___jp_4227_:
{
size_t v___x_4229_; size_t v___x_4230_; 
v___x_4229_ = ((size_t)1ULL);
v___x_4230_ = lean_usize_add(v_i_4225_, v___x_4229_);
v_i_4225_ = v___x_4230_;
v_b_4226_ = v_a_4228_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___boxed(lean_object* v_as_4272_, lean_object* v_sz_4273_, lean_object* v_i_4274_, lean_object* v_b_4275_){
_start:
{
size_t v_sz_boxed_4276_; size_t v_i_boxed_4277_; lean_object* v_res_4278_; 
v_sz_boxed_4276_ = lean_unbox_usize(v_sz_4273_);
lean_dec(v_sz_4273_);
v_i_boxed_4277_ = lean_unbox_usize(v_i_4274_);
lean_dec(v_i_4274_);
v_res_4278_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(v_as_4272_, v_sz_boxed_4276_, v_i_boxed_4277_, v_b_4275_);
lean_dec_ref(v_b_4275_);
lean_dec_ref(v_as_4272_);
return v_res_4278_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(lean_object* v_as_4279_, size_t v_sz_4280_, size_t v_i_4281_, lean_object* v_b_4282_){
_start:
{
lean_object* v_a_4284_; uint8_t v___x_4288_; 
v___x_4288_ = lean_usize_dec_lt(v_i_4281_, v_sz_4280_);
if (v___x_4288_ == 0)
{
lean_inc_ref(v_b_4282_);
return v_b_4282_;
}
else
{
lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v_a_4291_; 
v___x_4289_ = lean_box(0);
v___x_4290_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_a_4291_ = lean_array_uget(v_as_4279_, v_i_4281_);
if (lean_obj_tag(v_a_4291_) == 1)
{
lean_object* v_i_4292_; lean_object* v___x_4294_; uint8_t v_isShared_4295_; uint8_t v_isSharedCheck_4326_; 
v_i_4292_ = lean_ctor_get(v_a_4291_, 0);
v_isSharedCheck_4326_ = !lean_is_exclusive(v_a_4291_);
if (v_isSharedCheck_4326_ == 0)
{
lean_object* v_unused_4327_; 
v_unused_4327_ = lean_ctor_get(v_a_4291_, 1);
lean_dec(v_unused_4327_);
v___x_4294_ = v_a_4291_;
v_isShared_4295_ = v_isSharedCheck_4326_;
goto v_resetjp_4293_;
}
else
{
lean_inc(v_i_4292_);
lean_dec(v_a_4291_);
v___x_4294_ = lean_box(0);
v_isShared_4295_ = v_isSharedCheck_4326_;
goto v_resetjp_4293_;
}
v_resetjp_4293_:
{
if (lean_ptr_tag(v_i_4292_) == 10)
{
lean_object* v_i_4296_; lean_object* v___x_4298_; uint8_t v_isShared_4299_; uint8_t v_isSharedCheck_4325_; 
v_i_4296_ = lean_ctor_get(v_i_4292_, 0);
v_isSharedCheck_4325_ = !lean_is_exclusive(v_i_4292_);
if (v_isSharedCheck_4325_ == 0)
{
v___x_4298_ = v_i_4292_;
v_isShared_4299_ = v_isSharedCheck_4325_;
goto v_resetjp_4297_;
}
else
{
lean_inc(v_i_4296_);
lean_dec(v_i_4292_);
v___x_4298_ = lean_box(0);
v_isShared_4299_ = v_isSharedCheck_4325_;
goto v_resetjp_4297_;
}
v_resetjp_4297_:
{
lean_object* v_stx_4300_; lean_object* v_value_4301_; lean_object* v___x_4303_; uint8_t v_isShared_4304_; uint8_t v_isSharedCheck_4324_; 
v_stx_4300_ = lean_ctor_get(v_i_4296_, 0);
v_value_4301_ = lean_ctor_get(v_i_4296_, 1);
v_isSharedCheck_4324_ = !lean_is_exclusive(v_i_4296_);
if (v_isSharedCheck_4324_ == 0)
{
v___x_4303_ = v_i_4296_;
v_isShared_4304_ = v_isSharedCheck_4324_;
goto v_resetjp_4302_;
}
else
{
lean_inc(v_value_4301_);
lean_inc(v_stx_4300_);
lean_dec(v_i_4296_);
v___x_4303_ = lean_box(0);
v_isShared_4304_ = v_isSharedCheck_4324_;
goto v_resetjp_4302_;
}
v_resetjp_4302_:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; 
v___x_4305_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_4306_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_4301_, v___x_4305_);
lean_dec(v_value_4301_);
if (!lean_is_scalar(v___x_4306_))
{
lean_object* v_val_4307_; lean_object* v___x_4309_; uint8_t v_isShared_4310_; uint8_t v_isSharedCheck_4323_; 
v_val_4307_ = lean_ctor_get(v___x_4306_, 0);
v_isSharedCheck_4323_ = !lean_is_exclusive(v___x_4306_);
if (v_isSharedCheck_4323_ == 0)
{
v___x_4309_ = v___x_4306_;
v_isShared_4310_ = v_isSharedCheck_4323_;
goto v_resetjp_4308_;
}
else
{
lean_inc(v_val_4307_);
lean_dec(v___x_4306_);
v___x_4309_ = lean_box(0);
v_isShared_4310_ = v_isSharedCheck_4323_;
goto v_resetjp_4308_;
}
v_resetjp_4308_:
{
lean_object* v___x_4312_; 
if (v_isShared_4304_ == 0)
{
lean_ctor_set(v___x_4303_, 1, v_val_4307_);
v___x_4312_ = v___x_4303_;
goto v_reusejp_4311_;
}
else
{
lean_object* v_reuseFailAlloc_4322_; 
v_reuseFailAlloc_4322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4322_, 0, v_stx_4300_);
lean_ctor_set(v_reuseFailAlloc_4322_, 1, v_val_4307_);
v___x_4312_ = v_reuseFailAlloc_4322_;
goto v_reusejp_4311_;
}
v_reusejp_4311_:
{
lean_object* v___x_4314_; 
if (v_isShared_4310_ == 0)
{
lean_ctor_set(v___x_4309_, 0, v___x_4312_);
v___x_4314_ = v___x_4309_;
goto v_reusejp_4313_;
}
else
{
lean_object* v_reuseFailAlloc_4321_; 
v_reuseFailAlloc_4321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4321_, 0, v___x_4312_);
v___x_4314_ = v_reuseFailAlloc_4321_;
goto v_reusejp_4313_;
}
v_reusejp_4313_:
{
lean_object* v___x_4316_; 
if (v_isShared_4299_ == 0)
{
lean_ctor_set_tag(v___x_4298_, 1);
lean_ctor_set(v___x_4298_, 0, v___x_4314_);
v___x_4316_ = v___x_4298_;
goto v_reusejp_4315_;
}
else
{
lean_object* v_reuseFailAlloc_4320_; 
v_reuseFailAlloc_4320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4320_, 0, v___x_4314_);
v___x_4316_ = v_reuseFailAlloc_4320_;
goto v_reusejp_4315_;
}
v_reusejp_4315_:
{
lean_object* v___x_4318_; 
if (v_isShared_4295_ == 0)
{
lean_ctor_set_tag(v___x_4294_, 0);
lean_ctor_set(v___x_4294_, 1, v___x_4289_);
lean_ctor_set(v___x_4294_, 0, v___x_4316_);
v___x_4318_ = v___x_4294_;
goto v_reusejp_4317_;
}
else
{
lean_object* v_reuseFailAlloc_4319_; 
v_reuseFailAlloc_4319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4319_, 0, v___x_4316_);
lean_ctor_set(v_reuseFailAlloc_4319_, 1, v___x_4289_);
v___x_4318_ = v_reuseFailAlloc_4319_;
goto v_reusejp_4317_;
}
v_reusejp_4317_:
{
return v___x_4318_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_4303_);
lean_dec(v_stx_4300_);
lean_del_object(v___x_4298_);
lean_del_object(v___x_4294_);
v_a_4284_ = v___x_4290_;
goto v___jp_4283_;
}
}
}
}
else
{
lean_del_object(v___x_4294_);
lean_dec_ref(v_i_4292_);
v_a_4284_ = v___x_4290_;
goto v___jp_4283_;
}
}
}
else
{
lean_dec(v_a_4291_);
v_a_4284_ = v___x_4290_;
goto v___jp_4283_;
}
}
v___jp_4283_:
{
size_t v___x_4285_; size_t v___x_4286_; lean_object* v___x_4287_; 
v___x_4285_ = ((size_t)1ULL);
v___x_4286_ = lean_usize_add(v_i_4281_, v___x_4285_);
v___x_4287_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(v_as_4279_, v_sz_4280_, v___x_4286_, v_a_4284_);
return v___x_4287_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1___boxed(lean_object* v_as_4328_, lean_object* v_sz_4329_, lean_object* v_i_4330_, lean_object* v_b_4331_){
_start:
{
size_t v_sz_boxed_4332_; size_t v_i_boxed_4333_; lean_object* v_res_4334_; 
v_sz_boxed_4332_ = lean_unbox_usize(v_sz_4329_);
lean_dec(v_sz_4329_);
v_i_boxed_4333_ = lean_unbox_usize(v_i_4330_);
lean_dec(v_i_4330_);
v_res_4334_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_as_4328_, v_sz_boxed_4332_, v_i_boxed_4333_, v_b_4331_);
lean_dec_ref(v_b_4331_);
lean_dec_ref(v_as_4328_);
return v_res_4334_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(lean_object* v_x_4335_){
_start:
{
if (lean_ptr_tag(v_x_4335_) == 0)
{
lean_object* v_cs_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; size_t v_sz_4339_; size_t v___x_4340_; lean_object* v___x_4341_; lean_object* v_fst_4342_; 
v_cs_4336_ = lean_ctor_get(v_x_4335_, 0);
v___x_4337_ = lean_box(0);
v___x_4338_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4339_ = lean_array_size(v_cs_4336_);
v___x_4340_ = ((size_t)0ULL);
v___x_4341_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(v_cs_4336_, v_sz_4339_, v___x_4340_, v___x_4338_);
v_fst_4342_ = lean_ctor_get(v___x_4341_, 0);
lean_inc(v_fst_4342_);
lean_dec_ref(v___x_4341_);
if (!lean_is_scalar(v_fst_4342_))
{
lean_object* v_val_4343_; 
v_val_4343_ = lean_ctor_get(v_fst_4342_, 0);
lean_inc(v_val_4343_);
lean_dec_ref_known(v_fst_4342_, 1);
return v_val_4343_;
}
else
{
return v___x_4337_;
}
}
else
{
lean_object* v_vs_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; size_t v_sz_4347_; size_t v___x_4348_; lean_object* v___x_4349_; lean_object* v_fst_4350_; 
v_vs_4344_ = lean_ctor_get(v_x_4335_, 0);
v___x_4345_ = lean_box(0);
v___x_4346_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4347_ = lean_array_size(v_vs_4344_);
v___x_4348_ = ((size_t)0ULL);
v___x_4349_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_vs_4344_, v_sz_4347_, v___x_4348_, v___x_4346_);
v_fst_4350_ = lean_ctor_get(v___x_4349_, 0);
lean_inc(v_fst_4350_);
lean_dec_ref(v___x_4349_);
if (!lean_is_scalar(v_fst_4350_))
{
lean_object* v_val_4351_; 
v_val_4351_ = lean_ctor_get(v_fst_4350_, 0);
lean_inc(v_val_4351_);
lean_dec_ref_known(v_fst_4350_, 1);
return v_val_4351_;
}
else
{
return v___x_4345_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(lean_object* v_as_4352_, size_t v_sz_4353_, size_t v_i_4354_, lean_object* v_b_4355_){
_start:
{
uint8_t v___x_4356_; 
v___x_4356_ = lean_usize_dec_lt(v_i_4354_, v_sz_4353_);
if (v___x_4356_ == 0)
{
lean_inc_ref(v_b_4355_);
return v_b_4355_;
}
else
{
lean_object* v___x_4357_; lean_object* v_a_4358_; lean_object* v___x_4359_; 
v___x_4357_ = lean_box(0);
v_a_4358_ = lean_array_uget_borrowed(v_as_4352_, v_i_4354_);
v___x_4359_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_a_4358_);
if (!lean_is_scalar(v___x_4359_))
{
lean_object* v___x_4364_; lean_object* v___x_4365_; 
v___x_4364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4364_, 0, v___x_4359_);
v___x_4365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4365_, 0, v___x_4364_);
lean_ctor_set(v___x_4365_, 1, v___x_4357_);
return v___x_4365_;
}
else
{
lean_object* v___x_4360_; size_t v___x_4361_; size_t v___x_4362_; 
v___x_4360_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v___x_4361_ = ((size_t)1ULL);
v___x_4362_ = lean_usize_add(v_i_4354_, v___x_4361_);
v_i_4354_ = v___x_4362_;
v_b_4355_ = v___x_4360_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2___boxed(lean_object* v_as_4366_, lean_object* v_sz_4367_, lean_object* v_i_4368_, lean_object* v_b_4369_){
_start:
{
size_t v_sz_boxed_4370_; size_t v_i_boxed_4371_; lean_object* v_res_4372_; 
v_sz_boxed_4370_ = lean_unbox_usize(v_sz_4367_);
lean_dec(v_sz_4367_);
v_i_boxed_4371_ = lean_unbox_usize(v_i_4368_);
lean_dec(v_i_4368_);
v_res_4372_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(v_as_4366_, v_sz_boxed_4370_, v_i_boxed_4371_, v_b_4369_);
lean_dec_ref(v_b_4369_);
lean_dec_ref(v_as_4366_);
return v_res_4372_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0___boxed(lean_object* v_x_4373_){
_start:
{
lean_object* v_res_4374_; 
v_res_4374_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_x_4373_);
lean_dec_ref(v_x_4373_);
return v_res_4374_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(lean_object* v_t_4375_){
_start:
{
lean_object* v_root_4376_; lean_object* v_tail_4377_; lean_object* v___x_4378_; 
v_root_4376_ = lean_ctor_get(v_t_4375_, 0);
v_tail_4377_ = lean_ctor_get(v_t_4375_, 1);
v___x_4378_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_root_4376_);
if (!lean_is_scalar(v___x_4378_))
{
return v___x_4378_;
}
else
{
lean_object* v___x_4379_; size_t v_sz_4380_; size_t v___x_4381_; lean_object* v___x_4382_; lean_object* v_fst_4383_; 
v___x_4379_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4380_ = lean_array_size(v_tail_4377_);
v___x_4381_ = ((size_t)0ULL);
v___x_4382_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_tail_4377_, v_sz_4380_, v___x_4381_, v___x_4379_);
v_fst_4383_ = lean_ctor_get(v___x_4382_, 0);
lean_inc(v_fst_4383_);
lean_dec_ref(v___x_4382_);
if (!lean_is_scalar(v_fst_4383_))
{
lean_object* v_val_4384_; 
v_val_4384_ = lean_ctor_get(v_fst_4383_, 0);
lean_inc(v_val_4384_);
lean_dec_ref_known(v_fst_4383_, 1);
return v_val_4384_;
}
else
{
return v___x_4378_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0___boxed(lean_object* v_t_4385_){
_start:
{
lean_object* v_res_4386_; 
v_res_4386_ = l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(v_t_4385_);
lean_dec_ref(v_t_4385_);
return v_res_4386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(lean_object* v_node_4401_, lean_object* v_a_4402_){
_start:
{
if (lean_ptr_tag(v_node_4401_) == 1)
{
lean_object* v_children_4404_; lean_object* v_res_4405_; 
v_children_4404_ = lean_ctor_get(v_node_4401_, 1);
v_res_4405_ = l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(v_children_4404_);
if (lean_obj_tag(v_res_4405_) == 1)
{
lean_object* v_val_4406_; lean_object* v___x_4408_; uint8_t v_isShared_4409_; uint8_t v_isSharedCheck_4443_; 
v_val_4406_ = lean_ctor_get(v_res_4405_, 0);
v_isSharedCheck_4443_ = !lean_is_exclusive(v_res_4405_);
if (v_isSharedCheck_4443_ == 0)
{
v___x_4408_ = v_res_4405_;
v_isShared_4409_ = v_isSharedCheck_4443_;
goto v_resetjp_4407_;
}
else
{
lean_inc(v_val_4406_);
lean_dec(v_res_4405_);
v___x_4408_ = lean_box(0);
v_isShared_4409_ = v_isSharedCheck_4443_;
goto v_resetjp_4407_;
}
v_resetjp_4407_:
{
lean_object* v_fst_4410_; lean_object* v_snd_4411_; lean_object* v___x_4413_; uint8_t v_isShared_4414_; uint8_t v_isSharedCheck_4442_; 
v_fst_4410_ = lean_ctor_get(v_val_4406_, 0);
v_snd_4411_ = lean_ctor_get(v_val_4406_, 1);
v_isSharedCheck_4442_ = !lean_is_exclusive(v_val_4406_);
if (v_isSharedCheck_4442_ == 0)
{
v___x_4413_ = v_val_4406_;
v_isShared_4414_ = v_isSharedCheck_4442_;
goto v_resetjp_4412_;
}
else
{
lean_inc(v_snd_4411_);
lean_inc(v_fst_4410_);
lean_dec(v_val_4406_);
v___x_4413_ = lean_box(0);
v_isShared_4414_ = v_isSharedCheck_4442_;
goto v_resetjp_4412_;
}
v_resetjp_4412_:
{
lean_object* v___x_4415_; lean_object* v_a_4416_; lean_object* v___x_4418_; uint8_t v_isShared_4419_; uint8_t v_isSharedCheck_4441_; 
v___x_4415_ = l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(v_a_4402_);
v_a_4416_ = lean_ctor_get(v___x_4415_, 0);
v_isSharedCheck_4441_ = !lean_is_exclusive(v___x_4415_);
if (v_isSharedCheck_4441_ == 0)
{
v___x_4418_ = v___x_4415_;
v_isShared_4419_ = v_isSharedCheck_4441_;
goto v_resetjp_4417_;
}
else
{
lean_inc(v_a_4416_);
lean_dec(v___x_4415_);
v___x_4418_ = lean_box(0);
v_isShared_4419_ = v_isSharedCheck_4441_;
goto v_resetjp_4417_;
}
v_resetjp_4417_:
{
lean_object* v___x_4420_; lean_object* v___x_4421_; lean_object* v___x_4422_; uint8_t v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___y_4428_; lean_object* v___x_4430_; 
v___x_4420_ = lean_box(0);
v___x_4421_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__0));
v___x_4422_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__2));
v___x_4423_ = 1;
v___x_4424_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__3));
v___x_4425_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__4));
v___x_4426_ = l_Lean_Syntax_getPos_x3f(v_fst_4410_, v___x_4423_);
v___x_4427_ = lean_box(v___x_4423_);
v___y_4428_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___boxed), 15, 14);
lean_closure_set(v___y_4428_, 0, v___x_4426_);
lean_closure_set(v___y_4428_, 1, v_fst_4410_);
lean_closure_set(v___y_4428_, 2, v___x_4427_);
lean_closure_set(v___y_4428_, 3, v_a_4416_);
lean_closure_set(v___y_4428_, 4, v___x_4420_);
lean_closure_set(v___y_4428_, 5, v___x_4421_);
lean_closure_set(v___y_4428_, 6, v___x_4422_);
lean_closure_set(v___y_4428_, 7, v___x_4420_);
lean_closure_set(v___y_4428_, 8, v___x_4424_);
lean_closure_set(v___y_4428_, 9, v___x_4420_);
lean_closure_set(v___y_4428_, 10, v___x_4420_);
lean_closure_set(v___y_4428_, 11, v___x_4420_);
lean_closure_set(v___y_4428_, 12, v_snd_4411_);
lean_closure_set(v___y_4428_, 13, v___x_4425_);
if (v_isShared_4409_ == 0)
{
lean_ctor_set(v___x_4408_, 0, v___y_4428_);
v___x_4430_ = v___x_4408_;
goto v_reusejp_4429_;
}
else
{
lean_object* v_reuseFailAlloc_4440_; 
v_reuseFailAlloc_4440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4440_, 0, v___y_4428_);
v___x_4430_ = v_reuseFailAlloc_4440_;
goto v_reusejp_4429_;
}
v_reusejp_4429_:
{
lean_object* v___x_4432_; 
if (v_isShared_4414_ == 0)
{
lean_ctor_set(v___x_4413_, 1, v___x_4430_);
lean_ctor_set(v___x_4413_, 0, v___x_4425_);
v___x_4432_ = v___x_4413_;
goto v_reusejp_4431_;
}
else
{
lean_object* v_reuseFailAlloc_4439_; 
v_reuseFailAlloc_4439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4439_, 0, v___x_4425_);
lean_ctor_set(v_reuseFailAlloc_4439_, 1, v___x_4430_);
v___x_4432_ = v_reuseFailAlloc_4439_;
goto v_reusejp_4431_;
}
v_reusejp_4431_:
{
lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4437_; 
v___x_4433_ = lean_unsigned_to_nat(1u);
v___x_4434_ = lean_mk_empty_array_with_capacity(v___x_4433_);
v___x_4435_ = lean_array_push(v___x_4434_, v___x_4432_);
if (v_isShared_4419_ == 0)
{
lean_ctor_set(v___x_4418_, 0, v___x_4435_);
v___x_4437_ = v___x_4418_;
goto v_reusejp_4436_;
}
else
{
lean_object* v_reuseFailAlloc_4438_; 
v_reuseFailAlloc_4438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4438_, 0, v___x_4435_);
v___x_4437_ = v_reuseFailAlloc_4438_;
goto v_reusejp_4436_;
}
v_reusejp_4436_:
{
return v___x_4437_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_4444_; lean_object* v___x_4445_; 
lean_dec(v_res_4405_);
v___x_4444_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5));
v___x_4445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4445_, 0, v___x_4444_);
return v___x_4445_;
}
}
else
{
lean_object* v___x_4446_; lean_object* v___x_4447_; 
v___x_4446_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5));
v___x_4447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4447_, 0, v___x_4446_);
return v___x_4447_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___boxed(lean_object* v_node_4448_, lean_object* v_a_4449_, lean_object* v_a_4450_){
_start:
{
lean_object* v_res_4451_; 
v_res_4451_ = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(v_node_4448_, v_a_4449_);
lean_dec_ref(v_a_4449_);
lean_dec_ref(v_node_4448_);
return v_res_4451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction(lean_object* v_x_4452_, lean_object* v_x_4453_, lean_object* v_x_4454_, lean_object* v_node_4455_, lean_object* v_a_4456_){
_start:
{
lean_object* v___x_4458_; 
v___x_4458_ = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(v_node_4455_, v_a_4456_);
return v___x_4458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed(lean_object* v_x_4459_, lean_object* v_x_4460_, lean_object* v_x_4461_, lean_object* v_node_4462_, lean_object* v_a_4463_, lean_object* v_a_4464_){
_start:
{
lean_object* v_res_4465_; 
v_res_4465_ = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction(v_x_4459_, v_x_4460_, v_x_4461_, v_node_4462_, v_a_4463_);
lean_dec_ref(v_a_4463_);
lean_dec_ref(v_node_4462_);
lean_dec_ref(v_x_4461_);
lean_dec_ref(v_x_4460_);
lean_dec_ref(v_x_4459_);
return v_res_4465_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4(lean_object* v_s_4466_, lean_object* v_inst_4467_, lean_object* v_R_4468_, lean_object* v_a_4469_, uint8_t v_b_4470_, lean_object* v_c_4471_){
_start:
{
uint8_t v___x_4472_; 
v___x_4472_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_4466_, v_a_4469_, v_b_4470_);
return v___x_4472_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___boxed(lean_object* v_s_4473_, lean_object* v_inst_4474_, lean_object* v_R_4475_, lean_object* v_a_4476_, lean_object* v_b_4477_, lean_object* v_c_4478_){
_start:
{
uint8_t v_b_boxed_4479_; uint8_t v_res_4480_; lean_object* v_r_4481_; 
v_b_boxed_4479_ = lean_unbox(v_b_4477_);
v_res_4480_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4(v_s_4473_, v_inst_4474_, v_R_4475_, v_a_4476_, v_b_boxed_4479_, v_c_4478_);
lean_dec_ref(v_s_4473_);
v_r_4481_ = lean_box(v_res_4480_);
return v_r_4481_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_(){
_start:
{
lean_object* v___x_4487_; lean_object* v___x_4488_; lean_object* v___x_4489_; 
v___x_4487_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_));
v___x_4488_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed), 6, 0);
v___x_4489_ = l_Lean_CodeAction_insertBuiltin(v___x_4487_, v___x_4488_);
return v___x_4489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354____boxed(lean_object* v_a_4490_){
_start:
{
lean_object* v_res_4491_; 
v_res_4491_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_();
return v_res_4491_;
}
}
static lean_object* _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2(void){
_start:
{
lean_object* v___x_4497_; lean_object* v___x_4498_; 
v___x_4497_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1));
v___x_4498_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_4497_);
return v___x_4498_;
}
}
static lean_object* _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3(void){
_start:
{
lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; 
v___x_4499_ = lean_unsigned_to_nat(0u);
v___x_4500_ = lean_obj_once(&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2, &l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2_once, _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2);
v___x_4501_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1));
v___x_4502_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_4502_, 0, v___x_4501_);
lean_ctor_set(v___x_4502_, 1, v___x_4500_);
lean_ctor_set(v___x_4502_, 2, v___x_4499_);
lean_ctor_set(v___x_4502_, 3, v___x_4499_);
return v___x_4502_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(lean_object* v_s_4503_){
_start:
{
lean_object* v___x_4504_; uint8_t v___x_4505_; uint8_t v___x_4506_; 
v___x_4504_ = lean_obj_once(&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3, &l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3_once, _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3);
v___x_4505_ = 0;
v___x_4506_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_4503_, v___x_4504_, v___x_4505_);
return v___x_4506_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___boxed(lean_object* v_s_4507_){
_start:
{
uint8_t v_res_4508_; lean_object* v_r_4509_; 
v_res_4508_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(v_s_4507_);
lean_dec_ref(v_s_4507_);
v_r_4509_ = lean_box(v_res_4508_);
return v_r_4509_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(uint8_t v_foundPanic_4510_, lean_object* v_as_x27_4511_, uint8_t v_b_4512_){
_start:
{
if (!lean_is_scalar(v_as_x27_4511_))
{
lean_object* v_head_4516_; uint8_t v_isSilent_4517_; 
v_head_4516_ = lean_ctor_get(v_as_x27_4511_, 0);
v_isSilent_4517_ = lean_ctor_get_uint8(v_head_4516_, sizeof(void*)*5 + 2);
if (v_isSilent_4517_ == 0)
{
lean_object* v_tail_4518_; lean_object* v_data_4519_; lean_object* v___x_4520_; lean_object* v___x_4521_; lean_object* v___x_4522_; lean_object* v___x_4523_; uint8_t v___x_4524_; 
v_tail_4518_ = lean_ctor_get(v_as_x27_4511_, 1);
v_data_4519_ = lean_ctor_get(v_head_4516_, 4);
lean_inc(v_data_4519_);
v___x_4520_ = l_Lean_MessageData_toString(v_data_4519_);
v___x_4521_ = lean_unsigned_to_nat(0u);
v___x_4522_ = lean_string_utf8_byte_size(v___x_4520_);
v___x_4523_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4523_, 0, v___x_4520_);
lean_ctor_set(v___x_4523_, 1, v___x_4521_);
lean_ctor_set(v___x_4523_, 2, v___x_4522_);
v___x_4524_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(v___x_4523_);
lean_dec_ref_known(v___x_4523_, 3);
if (v___x_4524_ == 0)
{
v_as_x27_4511_ = v_tail_4518_;
goto _start;
}
else
{
lean_object* v___x_4526_; lean_object* v___x_4527_; 
v___x_4526_ = lean_box(v_foundPanic_4510_);
v___x_4527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4527_, 0, v___x_4526_);
return v___x_4527_;
}
}
else
{
lean_object* v_tail_4528_; 
v_tail_4528_ = lean_ctor_get(v_as_x27_4511_, 1);
v_as_x27_4511_ = v_tail_4528_;
goto _start;
}
}
else
{
lean_object* v___x_4514_; lean_object* v___x_4515_; 
v___x_4514_ = lean_box(v_b_4512_);
v___x_4515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4515_, 0, v___x_4514_);
return v___x_4515_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg___boxed(lean_object* v_foundPanic_4530_, lean_object* v_as_x27_4531_, lean_object* v_b_4532_, lean_object* v___y_4533_){
_start:
{
uint8_t v_foundPanic_boxed_4534_; uint8_t v_b_boxed_4535_; lean_object* v_res_4536_; 
v_foundPanic_boxed_4534_ = lean_unbox(v_foundPanic_4530_);
v_b_boxed_4535_ = lean_unbox(v_b_4532_);
v_res_4536_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_boxed_4534_, v_as_x27_4531_, v_b_boxed_4535_);
lean_dec(v_as_x27_4531_);
return v_res_4536_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(lean_object* v_msgData_4537_, uint8_t v_severity_4538_, uint8_t v_isSilent_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_){
_start:
{
lean_object* v___x_4543_; 
v___x_4543_ = l_Lean_Elab_Command_getRef___redArg(v___y_4540_);
if (lean_ptr_tag(v___x_4543_) == 0)
{
lean_object* v_a_4544_; lean_object* v___x_4545_; 
v_a_4544_ = lean_ctor_get(v___x_4543_, 0);
lean_inc(v_a_4544_);
lean_dec_ref_known(v___x_4543_, 1);
v___x_4545_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v_a_4544_, v_msgData_4537_, v_severity_4538_, v_isSilent_4539_, v___y_4540_, v___y_4541_);
lean_dec(v_a_4544_);
return v___x_4545_;
}
else
{
lean_object* v_a_4546_; lean_object* v___x_4548_; uint8_t v_isShared_4549_; uint8_t v_isSharedCheck_4553_; 
lean_dec_ref(v_msgData_4537_);
v_a_4546_ = lean_ctor_get(v___x_4543_, 0);
v_isSharedCheck_4553_ = !lean_is_exclusive(v___x_4543_);
if (v_isSharedCheck_4553_ == 0)
{
v___x_4548_ = v___x_4543_;
v_isShared_4549_ = v_isSharedCheck_4553_;
goto v_resetjp_4547_;
}
else
{
lean_inc(v_a_4546_);
lean_dec(v___x_4543_);
v___x_4548_ = lean_box(0);
v_isShared_4549_ = v_isSharedCheck_4553_;
goto v_resetjp_4547_;
}
v_resetjp_4547_:
{
lean_object* v___x_4551_; 
if (v_isShared_4549_ == 0)
{
v___x_4551_ = v___x_4548_;
goto v_reusejp_4550_;
}
else
{
lean_object* v_reuseFailAlloc_4552_; 
v_reuseFailAlloc_4552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4552_, 0, v_a_4546_);
v___x_4551_ = v_reuseFailAlloc_4552_;
goto v_reusejp_4550_;
}
v_reusejp_4550_:
{
return v___x_4551_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2___boxed(lean_object* v_msgData_4554_, lean_object* v_severity_4555_, lean_object* v_isSilent_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_, lean_object* v___y_4559_){
_start:
{
uint8_t v_severity_boxed_4560_; uint8_t v_isSilent_boxed_4561_; lean_object* v_res_4562_; 
v_severity_boxed_4560_ = lean_unbox(v_severity_4555_);
v_isSilent_boxed_4561_ = lean_unbox(v_isSilent_4556_);
v_res_4562_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(v_msgData_4554_, v_severity_boxed_4560_, v_isSilent_boxed_4561_, v___y_4557_, v___y_4558_);
lean_dec(v___y_4558_);
lean_dec_ref(v___y_4557_);
return v_res_4562_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(lean_object* v_msgData_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_){
_start:
{
uint8_t v___x_4567_; uint8_t v___x_4568_; lean_object* v___x_4569_; 
v___x_4567_ = 2;
v___x_4568_ = 0;
v___x_4569_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(v_msgData_4563_, v___x_4567_, v___x_4568_, v___y_4564_, v___y_4565_);
return v___x_4569_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2___boxed(lean_object* v_msgData_4570_, lean_object* v___y_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_){
_start:
{
lean_object* v_res_4574_; 
v_res_4574_ = l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(v_msgData_4570_, v___y_4571_, v___y_4572_);
lean_dec(v___y_4572_);
lean_dec_ref(v___y_4571_);
return v_res_4574_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4(void){
_start:
{
lean_object* v___x_4582_; lean_object* v___x_4583_; 
v___x_4582_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__3));
v___x_4583_ = l_Lean_MessageData_ofFormat(v___x_4582_);
return v___x_4583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic(lean_object* v_x_4584_, lean_object* v_a_4585_, lean_object* v_a_4586_){
_start:
{
lean_object* v___x_4588_; uint8_t v_foundPanic_4589_; 
v___x_4588_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1));
lean_inc(v_x_4584_);
v_foundPanic_4589_ = l_Lean_Syntax_isOfKind(v_x_4584_, v___x_4588_);
if (v_foundPanic_4589_ == 0)
{
lean_object* v___x_4590_; 
lean_dec(v_x_4584_);
v___x_4590_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_4590_;
}
else
{
lean_object* v___x_4591_; lean_object* v___x_4592_; lean_object* v___x_4593_; 
v___x_4591_ = lean_unsigned_to_nat(2u);
v___x_4592_ = l_Lean_Syntax_getArg(v_x_4584_, v___x_4591_);
lean_dec(v_x_4584_);
v___x_4593_ = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v___x_4592_, v_a_4585_, v_a_4586_);
if (lean_ptr_tag(v___x_4593_) == 0)
{
lean_object* v_a_4594_; uint8_t v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v_a_4598_; lean_object* v___x_4600_; uint8_t v_isShared_4601_; uint8_t v_isSharedCheck_4654_; 
v_a_4594_ = lean_ctor_get(v___x_4593_, 0);
lean_inc(v_a_4594_);
lean_dec_ref_known(v___x_4593_, 1);
v___x_4595_ = 0;
v___x_4596_ = l_Lean_MessageLog_toList(v_a_4594_);
v___x_4597_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_4589_, v___x_4596_, v___x_4595_);
lean_dec(v___x_4596_);
v_a_4598_ = lean_ctor_get(v___x_4597_, 0);
v_isSharedCheck_4654_ = !lean_is_exclusive(v___x_4597_);
if (v_isSharedCheck_4654_ == 0)
{
v___x_4600_ = v___x_4597_;
v_isShared_4601_ = v_isSharedCheck_4654_;
goto v_resetjp_4599_;
}
else
{
lean_inc(v_a_4598_);
lean_dec(v___x_4597_);
v___x_4600_ = lean_box(0);
v_isShared_4601_ = v_isSharedCheck_4654_;
goto v_resetjp_4599_;
}
v_resetjp_4599_:
{
uint8_t v___x_4602_; 
v___x_4602_ = lean_unbox(v_a_4598_);
lean_dec(v_a_4598_);
if (v___x_4602_ == 0)
{
lean_object* v___x_4603_; lean_object* v_env_4604_; lean_object* v_scopes_4605_; lean_object* v_usedQuotCtxts_4606_; lean_object* v_nextMacroScope_4607_; lean_object* v_maxRecDepth_4608_; lean_object* v_ngen_4609_; lean_object* v_auxDeclNGen_4610_; lean_object* v_infoState_4611_; lean_object* v_traceState_4612_; lean_object* v_snapshotTasks_4613_; lean_object* v_prevLinterStates_4614_; lean_object* v_codeQualityEntryTasks_4615_; lean_object* v___x_4617_; uint8_t v_isShared_4618_; uint8_t v_isSharedCheck_4625_; 
lean_del_object(v___x_4600_);
v___x_4603_ = lean_st_ref_take(v_a_4586_);
v_env_4604_ = lean_ctor_get(v___x_4603_, 0);
v_scopes_4605_ = lean_ctor_get(v___x_4603_, 2);
v_usedQuotCtxts_4606_ = lean_ctor_get(v___x_4603_, 3);
v_nextMacroScope_4607_ = lean_ctor_get(v___x_4603_, 4);
v_maxRecDepth_4608_ = lean_ctor_get(v___x_4603_, 5);
v_ngen_4609_ = lean_ctor_get(v___x_4603_, 6);
v_auxDeclNGen_4610_ = lean_ctor_get(v___x_4603_, 7);
v_infoState_4611_ = lean_ctor_get(v___x_4603_, 8);
v_traceState_4612_ = lean_ctor_get(v___x_4603_, 9);
v_snapshotTasks_4613_ = lean_ctor_get(v___x_4603_, 10);
v_prevLinterStates_4614_ = lean_ctor_get(v___x_4603_, 11);
v_codeQualityEntryTasks_4615_ = lean_ctor_get(v___x_4603_, 12);
v_isSharedCheck_4625_ = !lean_is_exclusive(v___x_4603_);
if (v_isSharedCheck_4625_ == 0)
{
lean_object* v_unused_4626_; 
v_unused_4626_ = lean_ctor_get(v___x_4603_, 1);
lean_dec(v_unused_4626_);
v___x_4617_ = v___x_4603_;
v_isShared_4618_ = v_isSharedCheck_4625_;
goto v_resetjp_4616_;
}
else
{
lean_inc(v_codeQualityEntryTasks_4615_);
lean_inc(v_prevLinterStates_4614_);
lean_inc(v_snapshotTasks_4613_);
lean_inc(v_traceState_4612_);
lean_inc(v_infoState_4611_);
lean_inc(v_auxDeclNGen_4610_);
lean_inc(v_ngen_4609_);
lean_inc(v_maxRecDepth_4608_);
lean_inc(v_nextMacroScope_4607_);
lean_inc(v_usedQuotCtxts_4606_);
lean_inc(v_scopes_4605_);
lean_inc(v_env_4604_);
lean_dec(v___x_4603_);
v___x_4617_ = lean_box(0);
v_isShared_4618_ = v_isSharedCheck_4625_;
goto v_resetjp_4616_;
}
v_resetjp_4616_:
{
lean_object* v___x_4620_; 
if (v_isShared_4618_ == 0)
{
lean_ctor_set(v___x_4617_, 1, v_a_4594_);
v___x_4620_ = v___x_4617_;
goto v_reusejp_4619_;
}
else
{
lean_object* v_reuseFailAlloc_4624_; 
v_reuseFailAlloc_4624_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_4624_, 0, v_env_4604_);
lean_ctor_set(v_reuseFailAlloc_4624_, 1, v_a_4594_);
lean_ctor_set(v_reuseFailAlloc_4624_, 2, v_scopes_4605_);
lean_ctor_set(v_reuseFailAlloc_4624_, 3, v_usedQuotCtxts_4606_);
lean_ctor_set(v_reuseFailAlloc_4624_, 4, v_nextMacroScope_4607_);
lean_ctor_set(v_reuseFailAlloc_4624_, 5, v_maxRecDepth_4608_);
lean_ctor_set(v_reuseFailAlloc_4624_, 6, v_ngen_4609_);
lean_ctor_set(v_reuseFailAlloc_4624_, 7, v_auxDeclNGen_4610_);
lean_ctor_set(v_reuseFailAlloc_4624_, 8, v_infoState_4611_);
lean_ctor_set(v_reuseFailAlloc_4624_, 9, v_traceState_4612_);
lean_ctor_set(v_reuseFailAlloc_4624_, 10, v_snapshotTasks_4613_);
lean_ctor_set(v_reuseFailAlloc_4624_, 11, v_prevLinterStates_4614_);
lean_ctor_set(v_reuseFailAlloc_4624_, 12, v_codeQualityEntryTasks_4615_);
v___x_4620_ = v_reuseFailAlloc_4624_;
goto v_reusejp_4619_;
}
v_reusejp_4619_:
{
lean_object* v___x_4621_; lean_object* v___x_4622_; lean_object* v___x_4623_; 
v___x_4621_ = lean_st_ref_put(v_a_4586_, v___x_4620_);
v___x_4622_ = lean_obj_once(&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4, &l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4_once, _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4);
v___x_4623_ = l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(v___x_4622_, v_a_4585_, v_a_4586_);
return v___x_4623_;
}
}
}
else
{
lean_object* v___x_4627_; lean_object* v_env_4628_; lean_object* v_scopes_4629_; lean_object* v_usedQuotCtxts_4630_; lean_object* v_nextMacroScope_4631_; lean_object* v_maxRecDepth_4632_; lean_object* v_ngen_4633_; lean_object* v_auxDeclNGen_4634_; lean_object* v_infoState_4635_; lean_object* v_traceState_4636_; lean_object* v_snapshotTasks_4637_; lean_object* v_prevLinterStates_4638_; lean_object* v_codeQualityEntryTasks_4639_; lean_object* v___x_4641_; uint8_t v_isShared_4642_; uint8_t v_isSharedCheck_4652_; 
lean_dec(v_a_4594_);
v___x_4627_ = lean_st_ref_take(v_a_4586_);
v_env_4628_ = lean_ctor_get(v___x_4627_, 0);
v_scopes_4629_ = lean_ctor_get(v___x_4627_, 2);
v_usedQuotCtxts_4630_ = lean_ctor_get(v___x_4627_, 3);
v_nextMacroScope_4631_ = lean_ctor_get(v___x_4627_, 4);
v_maxRecDepth_4632_ = lean_ctor_get(v___x_4627_, 5);
v_ngen_4633_ = lean_ctor_get(v___x_4627_, 6);
v_auxDeclNGen_4634_ = lean_ctor_get(v___x_4627_, 7);
v_infoState_4635_ = lean_ctor_get(v___x_4627_, 8);
v_traceState_4636_ = lean_ctor_get(v___x_4627_, 9);
v_snapshotTasks_4637_ = lean_ctor_get(v___x_4627_, 10);
v_prevLinterStates_4638_ = lean_ctor_get(v___x_4627_, 11);
v_codeQualityEntryTasks_4639_ = lean_ctor_get(v___x_4627_, 12);
v_isSharedCheck_4652_ = !lean_is_exclusive(v___x_4627_);
if (v_isSharedCheck_4652_ == 0)
{
lean_object* v_unused_4653_; 
v_unused_4653_ = lean_ctor_get(v___x_4627_, 1);
lean_dec(v_unused_4653_);
v___x_4641_ = v___x_4627_;
v_isShared_4642_ = v_isSharedCheck_4652_;
goto v_resetjp_4640_;
}
else
{
lean_inc(v_codeQualityEntryTasks_4639_);
lean_inc(v_prevLinterStates_4638_);
lean_inc(v_snapshotTasks_4637_);
lean_inc(v_traceState_4636_);
lean_inc(v_infoState_4635_);
lean_inc(v_auxDeclNGen_4634_);
lean_inc(v_ngen_4633_);
lean_inc(v_maxRecDepth_4632_);
lean_inc(v_nextMacroScope_4631_);
lean_inc(v_usedQuotCtxts_4630_);
lean_inc(v_scopes_4629_);
lean_inc(v_env_4628_);
lean_dec(v___x_4627_);
v___x_4641_ = lean_box(0);
v_isShared_4642_ = v_isSharedCheck_4652_;
goto v_resetjp_4640_;
}
v_resetjp_4640_:
{
lean_object* v___x_4643_; lean_object* v___x_4644_; lean_object* v___x_4646_; 
v___x_4643_ = lean_box(0);
v___x_4644_ = l_Lean_MessageLog_empty;
if (v_isShared_4642_ == 0)
{
lean_ctor_set(v___x_4641_, 1, v___x_4644_);
v___x_4646_ = v___x_4641_;
goto v_reusejp_4645_;
}
else
{
lean_object* v_reuseFailAlloc_4651_; 
v_reuseFailAlloc_4651_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_4651_, 0, v_env_4628_);
lean_ctor_set(v_reuseFailAlloc_4651_, 1, v___x_4644_);
lean_ctor_set(v_reuseFailAlloc_4651_, 2, v_scopes_4629_);
lean_ctor_set(v_reuseFailAlloc_4651_, 3, v_usedQuotCtxts_4630_);
lean_ctor_set(v_reuseFailAlloc_4651_, 4, v_nextMacroScope_4631_);
lean_ctor_set(v_reuseFailAlloc_4651_, 5, v_maxRecDepth_4632_);
lean_ctor_set(v_reuseFailAlloc_4651_, 6, v_ngen_4633_);
lean_ctor_set(v_reuseFailAlloc_4651_, 7, v_auxDeclNGen_4634_);
lean_ctor_set(v_reuseFailAlloc_4651_, 8, v_infoState_4635_);
lean_ctor_set(v_reuseFailAlloc_4651_, 9, v_traceState_4636_);
lean_ctor_set(v_reuseFailAlloc_4651_, 10, v_snapshotTasks_4637_);
lean_ctor_set(v_reuseFailAlloc_4651_, 11, v_prevLinterStates_4638_);
lean_ctor_set(v_reuseFailAlloc_4651_, 12, v_codeQualityEntryTasks_4639_);
v___x_4646_ = v_reuseFailAlloc_4651_;
goto v_reusejp_4645_;
}
v_reusejp_4645_:
{
lean_object* v___x_4647_; lean_object* v___x_4649_; 
v___x_4647_ = lean_st_ref_put(v_a_4586_, v___x_4646_);
if (v_isShared_4601_ == 0)
{
lean_ctor_set(v___x_4600_, 0, v___x_4643_);
v___x_4649_ = v___x_4600_;
goto v_reusejp_4648_;
}
else
{
lean_object* v_reuseFailAlloc_4650_; 
v_reuseFailAlloc_4650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4650_, 0, v___x_4643_);
v___x_4649_ = v_reuseFailAlloc_4650_;
goto v_reusejp_4648_;
}
v_reusejp_4648_:
{
return v___x_4649_;
}
}
}
}
}
}
else
{
lean_object* v_a_4655_; lean_object* v___x_4657_; uint8_t v_isShared_4658_; uint8_t v_isSharedCheck_4662_; 
v_a_4655_ = lean_ctor_get(v___x_4593_, 0);
v_isSharedCheck_4662_ = !lean_is_exclusive(v___x_4593_);
if (v_isSharedCheck_4662_ == 0)
{
v___x_4657_ = v___x_4593_;
v_isShared_4658_ = v_isSharedCheck_4662_;
goto v_resetjp_4656_;
}
else
{
lean_inc(v_a_4655_);
lean_dec(v___x_4593_);
v___x_4657_ = lean_box(0);
v_isShared_4658_ = v_isSharedCheck_4662_;
goto v_resetjp_4656_;
}
v_resetjp_4656_:
{
lean_object* v___x_4660_; 
if (v_isShared_4658_ == 0)
{
v___x_4660_ = v___x_4657_;
goto v_reusejp_4659_;
}
else
{
lean_object* v_reuseFailAlloc_4661_; 
v_reuseFailAlloc_4661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4661_, 0, v_a_4655_);
v___x_4660_ = v_reuseFailAlloc_4661_;
goto v_reusejp_4659_;
}
v_reusejp_4659_:
{
return v___x_4660_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___boxed(lean_object* v_x_4663_, lean_object* v_a_4664_, lean_object* v_a_4665_, lean_object* v_a_4666_){
_start:
{
lean_object* v_res_4667_; 
v_res_4667_ = l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic(v_x_4663_, v_a_4664_, v_a_4665_);
lean_dec(v_a_4665_);
lean_dec_ref(v_a_4664_);
return v_res_4667_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1(uint8_t v_foundPanic_4668_, lean_object* v_as_4669_, lean_object* v_as_x27_4670_, uint8_t v_b_4671_, lean_object* v_a_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_){
_start:
{
lean_object* v___x_4676_; 
v___x_4676_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_4668_, v_as_x27_4670_, v_b_4671_);
return v___x_4676_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___boxed(lean_object* v_foundPanic_4677_, lean_object* v_as_4678_, lean_object* v_as_x27_4679_, lean_object* v_b_4680_, lean_object* v_a_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_){
_start:
{
uint8_t v_foundPanic_boxed_4685_; uint8_t v_b_boxed_4686_; lean_object* v_res_4687_; 
v_foundPanic_boxed_4685_ = lean_unbox(v_foundPanic_4677_);
v_b_boxed_4686_ = lean_unbox(v_b_4680_);
v_res_4687_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1(v_foundPanic_boxed_4685_, v_as_4678_, v_as_x27_4679_, v_b_boxed_4686_, v_a_4681_, v___y_4682_, v___y_4683_);
lean_dec(v___y_4683_);
lean_dec_ref(v___y_4682_);
lean_dec(v_as_x27_4679_);
lean_dec(v_as_4678_);
return v_res_4687_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1(){
_start:
{
lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; 
v___x_4696_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_4697_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1));
v___x_4698_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1));
v___x_4699_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___boxed), 4, 0);
v___x_4700_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4696_, v___x_4697_, v___x_4698_, v___x_4699_);
return v___x_4700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___boxed(lean_object* v_a_4701_){
_start:
{
lean_object* v_res_4702_; 
v_res_4702_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1();
return v_res_4702_;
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
res = l___private_Lean_Elab_GuardMsgs_0__Lean_initFn_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_guard__msgs_diff = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_guard__msgs_diff);
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1();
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
